import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_133866__k13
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
def w6 : Nat := 12731870419501494448
def w7 : Nat := 17072280789786094828
def w8 : Nat := 3038287259199220266
def w9 : Nat := 12153149036796881064
def w10 : Nat := 3617008641903833650
def w11 : Nat := 723401728380766730
def w12 : Nat := 5787213827046133840
def w13 : Nat := 2459565876494606882
def w14 : Nat := 11574427654092267680
def w15 : Nat := 18085043209519168250
def w16 : Nat := 3472328296227680304
def w17 : Nat := 3675556330426479362
def w18 : Nat := 12249977906276641280
def w19 : Nat := 15923845361072659708
def w20 : Nat := 18374966859414961920
def w21 : Nat := 2531624570060940066
def w22 : Nat := 18014673391583296000
def w23 : Nat := 360293467831665920
def w24 : Nat := 720586935663331840
def w25 : Nat := 18377781652132396810
def w26 : Nat := 17654379923751630080
def w27 : Nat := 1080880403494997760
def w28 : Nat := 18082228416801733360
def w29 : Nat := 5832250510525092080
def w30 : Nat := 6124988953138320640
def w31 : Nat := 17721934948970067440
def w32 : Nat := 12658122850304700330
def w33 : Nat := 11577242446809702570
def w34 : Nat := 16204198715729174752
def w35 : Nat := 15914838024376868060
def w36 : Nat := 12288259087233755784
def w37 : Nat := 6144129543616877892
def w38 : Nat := 18432388630850633676
def w39 : Nat := 18422818335611355050
def w40 : Nat := 47851476196393130
def w41 : Nat := 3674993371882992384
def w42 : Nat := 16927600444109941482
def w43 : Nat := 4919131752989213764
def w44 : Nat := 13889313184910721216
def w45 : Nat := 18442521884633399280
def w46 : Nat := 6148820867675914240
def w47 : Nat := 18360329937284300492
def w48 : Nat := 71777192819753210
def w49 : Nat := 6193857894752256240
def w50 : Nat := 6510527250899274250
def w51 : Nat := 18374961361856821760
def w52 : Nat := 12319033764867342320
def w53 : Nat := 68962400102318320
def w54 : Nat := 6196672687469691130
def w55 : Nat := 12320435685142756090
def w56 : Nat := 18430071925490631876
def w57 : Nat := 18446462603027742720
def w58 : Nat := 12320347724212513530
def w59 : Nat := 17723336826295808240
def w60 : Nat := 18374873400926579200
def w61 : Nat := 18432369939152957132
def w62 : Nat := 18442516387075259120
def w63 : Nat := 18446650250148948650
def w64 : Nat := 58340971746641102
def w65 : Nat := 67642986148679920
def w66 : Nat := 12295108391841366000
def w67 : Nat := 13455272147882261178
def w68 : Nat := 15987159432502824140
def w69 : Nat := 69230698119427316
def w70 : Nat := 18446650593746332410
def w71 : Nat := 14974412466062085324
def w72 : Nat := 18442505391958978800
def w73 : Nat := 27021185453653920
def w74 : Nat := 1085102528146640640
def w75 : Nat := 18419899089289257120
def w76 : Nat := 26844576398401280
def w77 : Nat := 70369817935872250
def w78 : Nat := 12321754025354570240
def w79 : Nat := 6182392032876315852
def w80 : Nat := 6848302720588844810
def w81 : Nat := 6872228093614821130
def w82 : Nat := 1083695196212432650
def w83 : Nat := 18376093858833694720
def w84 : Nat := 12321754755499010730
def w85 : Nat := 11574521456178034160
def w86 : Nat := 12297917687000660730
def w87 : Nat := 6849704597914585610
def w88 : Nat := 17723248865365565680
def w89 : Nat := 1085097073538173450
def w90 : Nat := 6124895494649937920
def w91 : Nat := 18376374234298842880
def w92 : Nat := 18379095568527895050
def w93 : Nat := 18376280775810460160
def w94 : Nat := 12250071364765024000
def w95 : Nat := 17699416950827972080
def w96 : Nat := 6126302869533818880
def w97 : Nat := 1085099281151364108
def w98 : Nat := 12317626389983461360
def w99 : Nat := 18446738554676574970
def w100 : Nat := 12321847483842952960
def w101 : Nat := 18376374251478712068
def w102 : Nat := 6129117619301580800
def w103 : Nat := 12321755099096394490
def w104 : Nat := 6195358771074192890
def w105 : Nat := 18446463676769566970
def w106 : Nat := 67555025218437360
def w107 : Nat := 71776849222369450
def w108 : Nat := 18379189027016277770
def w109 : Nat := 18433214372673220302
def w110 : Nat := 18432651414129733324
def w111 : Nat := 18443923761959140080
def w112 : Nat := 18374686483949813760
def w113 : Nat := 18422724877122972330
def w114 : Nat := 6870820718730940170
def w115 : Nat := 427848493050103280
def w116 : Nat := 11574515958619894000
def w117 : Nat := 11574532451294314480
def w118 : Nat := 71776995251257548
def w119 : Nat := 17578658688232845552
def w120 : Nat := 14829734327999122636
def w121 : Nat := 18432332555757604044
def w122 : Nat := 67835400683585520
def w123 : Nat := 18446742978492890880
def w124 : Nat := 280375465148160
def w125 : Nat := 18379183529458137610
def w126 : Nat := 18432387531339005644
def w127 : Nat := 57426169482183884
def w128 : Nat := 940421143088401420
def w129 : Nat := 62206846040867020
def w130 : Nat := 15983500206265126080
def w131 : Nat := 17433980550169882864
def w132 : Nat := 18379751934020157184
def w133 : Nat := 17149987760484974336
def w134 : Nat := 17213039186074992624
def w135 : Nat := 6124900992208078080
def w136 : Nat := 18443929259517280240
def w137 : Nat := 12288352837779914700
def w138 : Nat := 18398892232440938240
def w139 : Nat := 18420003886491303920
def w140 : Nat := 18400299650274492170
def w141 : Nat := 11934809426451559920
def w142 : Nat := 18082233914359873520
def w143 : Nat := 15982374357897628876
def w144 : Nat := 12273996737791000320
def w145 : Nat := 18040006182442826250
def w146 : Nat := 17363048856022282480
def w147 : Nat := 23925373025976320
def w148 : Nat := 6196672704649560318
def w149 : Nat := 18070969245931993800
def w150 : Nat := 18445336677350834170
def w151 : Nat := 18401701527600232970
def w152 : Nat := 18017488184300730890
def w153 : Nat := 430663285767538170
def w154 : Nat := 364510137874841610
def w155 : Nat := 1084258154755919628
def w156 : Nat := 12321755047556786926
def w157 : Nat := 12680641192044179450
def w158 : Nat := 18376368736740702720
def w159 : Nat := 18432614030734380236
def w160 : Nat := 18443912766842859760
def w161 : Nat := 12299236757356915370
def w162 : Nat := 57646071807790284
def w163 : Nat := 12321848213987393450
def w164 : Nat := 6148914326164296960
def w165 : Nat := 6510615211829516810
def w166 : Nat := 724809103264647690
def w167 : Nat := 1085102571096313610
def w168 : Nat := 18377501233717575680
def w169 : Nat := 69241787724988170
def w170 : Nat := 1085091533030360320
def w171 : Nat := 14251012945294509252
def w172 : Nat := 18377512271783528970
def w173 : Nat := 18432897713324347086
def w174 : Nat := 18445331179792694010
def w175 : Nat := 1082287778378878720
def w176 : Nat := 6872222596056680970
def w177 : Nat := 14974414673675275982
def w178 : Nat := 16126491745030295244
def w179 : Nat := 6848297223030704650
def w180 : Nat := 16127054703573782222
def w181 : Nat := 6126396328022201600
def w182 : Nat := 14178673876263027908
def w183 : Nat := 69230749659034880
def w184 : Nat := 17709495984943580356
def w185 : Nat := 17723059766545413364
def w186 : Nat := 723671108729634570
def w187 : Nat := 18433176980687932620
def w188 : Nat := 18378908608601456640
def w189 : Nat := 14830297277952675020
def w190 : Nat := 18379095525578222080
def w191 : Nat := 18433214364083285708
def w192 : Nat := 6172840429334713770
def w193 : Nat := 18423944604885647360
def w194 : Nat := 6894729556132823040
def w195 : Nat := 18379188984066604800
def w196 : Nat := 12317532931495078640
def w197 : Nat := 6195358427476809130
def w198 : Nat := 6183236457806644428
def w199 : Nat := 12297922840961417130
def w200 : Nat := 12614488001201809920
def w201 : Nat := 5030314952931361996
def w202 : Nat := 12273903279302617600
def w203 : Nat := 6849693559848632320
def w204 : Nat := 18422537230001766400
def w205 : Nat := 1106213537951911770
def w206 : Nat := 18424132252006853290
def w207 : Nat := 12659524727630441130
def w208 : Nat := 12321473641299487486
def w209 : Nat := 18422818704978542592
def w210 : Nat := 18375530908880142336
def w211 : Nat := 1083976671189208842
def w212 : Nat := 45317101893779370
def w213 : Nat := 54268372086475980
def w214 : Nat := 281105609588650
def w215 : Nat := 17339123139398922400
def w216 : Nat := 48131851661541290
def w217 : Nat := 18422537960146206890
def w218 : Nat := 49539226545422250
def w219 : Nat := 18378908651551129610
def w220 : Nat := 18433176989277867214
def w221 : Nat := 18398611856975790080
def w222 : Nat := 18216212550151634124
def w223 : Nat := 1148435428713435120
def w224 : Nat := 18423945335030087850
def w225 : Nat := 18062524867779689130
def w226 : Nat := 15910334356028972236
def w227 : Nat := 11957239463663412720
def w228 : Nat := 6148895926524396612
def w229 : Nat := 8444378152304670000
def w230 : Nat := 17723341241522189556
def w231 : Nat := 18394388924870295364
def w232 : Nat := 1106214182197006320
def w233 : Nat := 13889317600137102532
def w234 : Nat := 17294086455919964160
def w235 : Nat := 54118804145325252
def w236 : Nat := 6869413300897386240
def w237 : Nat := 17294091953478104320
def w238 : Nat := 12252886157482458890
def w239 : Nat := 71776119077928960
def w240 : Nat := 57496538226377932
def w241 : Nat := 17294102948594384640
def w242 : Nat := 58340963156706508
def w243 : Nat := 13889326430589865164
def w244 : Nat := 1139204873977283788
def w245 : Nat := 58492704351309518
def w246 : Nat := 18378919646667409930
def w247 : Nat := 14758241891511160526
def w248 : Nat := 14758239683897969868
def w249 : Nat := 18229723555195321596
def w250 : Nat := 1139215877683498702
def w251 : Nat := 14758239692487904462
def w252 : Nat := 69242775567466480
def w253 : Nat := 18422799643913678506
def w254 : Nat := 1127324805455220720
def w255 : Nat := 18388477864458649392
def w256 : Nat := 18446687779573189836
def w257 : Nat := 58266196366000332
def w258 : Nat := 14916146269696084992
def w259 : Nat := 17723055351319032048
def w260 : Nat := 5782715673436247364
def w261 : Nat := 18442518586098515184
def w262 : Nat := 67607801776582896
def w263 : Nat := 17361657973812822000
def w264 : Nat := 18422812838053214890
def w265 : Nat := 18432385332315749580
def w266 : Nat := 17269878139038396074
def w267 : Nat := 17578379420869260018
def w268 : Nat := 14974133198698499790
def w269 : Nat := 14902357079620570830
def w270 : Nat := 12177167129576865020
def w271 : Nat := 12312278210805891020
def w272 : Nat := 1084539629732695820
def w273 : Nat := 71214251456135420
def w274 : Nat := 18298403397989104880
def w275 : Nat := 2373450811527147760
def w276 : Nat := 18084955248588925690
def w277 : Nat := 18288270144206339276
def w278 : Nat := 788147458439909360
def w279 : Nat := 57703246412447948
def w280 : Nat := 14772031081586674688
def w281 : Nat := 17721929451411927280
def w282 : Nat := 12297917343403276970
def w283 : Nat := 17063291045276351692
def w284 : Nat := 6552754982816321520
def w285 : Nat := 18350759642045021866
def w286 : Nat := 4991190446555546948
def w287 : Nat := 17723060866057041396
def w288 : Nat := 52355144544288954
def w289 : Nat := 18388250265551646768
def w290 : Nat := 12273922263058070340
def w291 : Nat := 18398892524498714436
def w292 : Nat := 12249996597974317824
def w293 : Nat := 24000431874458692
def w294 : Nat := 67818908009165040
def w295 : Nat := 6129774027743515904
def w296 : Nat := 6151635617443676160
def w297 : Nat := 18443647853259980800
def w298 : Nat := 17680850666196500480
def w299 : Nat := 6914432804507156480
def w300 : Nat := 6148909172203540560
def w301 : Nat := 12299330215845298090
def w302 : Nat := 6148821211273298000
def w303 : Nat := 723407225938906890
def w304 : Nat := 15982655832874405068
def w305 : Nat := 72056494543077120
def w306 : Nat := 12252792698994076170
def w307 : Nat := 6869396808222965760
def w308 : Nat := 12659618186118823850
def w309 : Nat := 11574515615022510240
def w310 : Nat := 11574532150646603690
def w311 : Nat := 11574438692158220970
def w312 : Nat := 18413680148441893000
def w313 : Nat := 13402918102849600256
def w314 : Nat := 6171433054450832810
def w315 : Nat := 17651002172490708212
def w316 : Nat := 24018831514359040
def w317 : Nat := 1083689698654292490
def w318 : Nat := 1106296001324014170
def w319 : Nat := 12250065867206883840
def w320 : Nat := 18378925101275877120
def w321 : Nat := 4238617326063360
def w322 : Nat := 12252616777133591050
def w323 : Nat := 4955301837260768452
def w324 : Nat := 69231780451186160
def w325 : Nat := 12320435341545372330
def w326 : Nat := 12252617464328358570
def w327 : Nat := 11936128840405198320
def w328 : Nat := 6510533092054798170
def w329 : Nat := 724814600822787850
def w330 : Nat := 14970193588405718976
def w331 : Nat := 18302908165848628736
def w332 : Nat := 71495735022846206
def w333 : Nat := 18374967958926589952
def w334 : Nat := 1085086035472220160
def w335 : Nat := 18378626034113052416
def w336 : Nat := 17438218136703794944
def w337 : Nat := 940407897409257472
def w338 : Nat := 18443070549525721842
def w339 : Nat := 68384065575908082
def w340 : Nat := 18433462870891090128
def w341 : Nat := 18388196329352331042
def w342 : Nat := 17303110293880110882
def w343 : Nat := 18384537154654240546
def w344 : Nat := 18443068341912531184
def w345 : Nat := 16073308590920686848
def w346 : Nat := 3399973773903864354
def w347 : Nat := 15928630452857724160
def w348 : Nat := 17447788431943073570
def w349 : Nat := 18384294162584445474
def w350 : Nat := 58776386941276368
def w351 : Nat := 62205969867538432
def w352 : Nat := 15983504673031114960
def w353 : Nat := 2518342263435883250
def w354 : Nat := 18420003542893920160
def w355 : Nat := 18419722480234004480
def w356 : Nat := 18446743665687658400
def w357 : Nat := 281062659915680
def w358 : Nat := 26740122793738240
def w359 : Nat := 18401706982208700160
def w360 : Nat := 11529495424217972480
def w361 : Nat := 6872316011595390720
def w362 : Nat := 11574532107696930720
def w363 : Nat := 6196671613727866880
def w364 : Nat := 6192543978356758000
def w365 : Nat := 6196765072216249600
def w366 : Nat := 6147507294877799760
def w367 : Nat := 18014678889141436160
def w368 : Nat := 18424225710495236010
def w369 : Nat := 18062530365337829290
def w370 : Nat := 11596945995831746800
def w371 : Nat := 12321567108377804800
def w372 : Nat := 361695345157406720
def w373 : Nat := 17361553176610775200
def w374 : Nat := 18084954904991541930
def w375 : Nat := 940140767623253260
def w376 : Nat := 17433700174704734704
def w377 : Nat := 18157101903085501434
def w378 : Nat := 6488097213687421450
def w379 : Nat := 18446556061516125440
def w380 : Nat := 17361646978696541680
def w381 : Nat := 18085048707077308410
def w382 : Nat := 18374403900871474942
def w383 : Nat := 17577817561837401072
def w384 : Nat := 14482108531202509050
def w385 : Nat := 6124970261440644096
def w386 : Nat := 12321717518132545740
def w387 : Nat := 18084988019189401800
def w388 : Nat := 361699760383788036
def w389 : Nat := 6849787018337015040
def w390 : Nat := 5764700982864794880
def w391 : Nat := 6125176943856910330
def w392 : Nat := 70644695842880250
def w393 : Nat := 18084768331612160250
def w394 : Nat := 6125175870115086080
def w395 : Nat := 17721945944086347760
def w396 : Nat := 11596770073971261680
def w397 : Nat := 18422818679208738810
def w398 : Nat := 18398886734882798080
def w399 : Nat := 5832162549594849520
def w400 : Nat := 3689292520605548544
def w401 : Nat := 18446727516610621680
def w402 : Nat := 18374910784321932288
def w403 : Nat := 18389322083230547712
def w404 : Nat := 14700029562624999168
def w405 : Nat := 18374967933156786170
def w406 : Nat := 18374691981507953920
def w407 : Nat := 12297922110816976640
def w408 : Nat := 6149101243141062400
def w409 : Nat := 18086450584403049210
def w410 : Nat := 15924952586461957120
def w411 : Nat := 1229764173535182848
def w412 : Nat := 45037027076342000
def w413 : Nat := 12297922102227042046
def w414 : Nat := 8608404405076046386
def w415 : Nat := 18389040823002136370
def w416 : Nat := 14772032181098302720
def w417 : Nat := 361419384918639876
def w418 : Nat := 8598835140628919040
def w419 : Nat := 6147413492792033280
def w420 : Nat := 3688504376926679856
def w421 : Nat := 12297923184558800890
def w422 : Nat := 6148826365234054400
def w423 : Nat := 14826076201273052608
def w424 : Nat := 18084767257870336000
def w425 : Nat := 18070974760670003148
def w426 : Nat := 3964631122985693952
def w427 : Nat := 18376318176385682436
def w428 : Nat := 429250370375844080
def w429 : Nat := 361700842715546880
def w430 : Nat := 18374950366740541440
def w431 : Nat := 71777149870080240
def w432 : Nat := 3689067335470166834
def w433 : Nat := 70650193401020410
def w434 : Nat := 56520171900685516
def w435 : Nat := 14771469222554815742
def w436 : Nat := 1407374883880960
def w437 : Nat := 12249978636421081770
def w438 : Nat := 14829453952533974476
def w439 : Nat := 361971296806238970
def w440 : Nat := 6124983455580180480
def w441 : Nat := 11574427997689651440
def w442 : Nat := 11596945652234363040
def w443 : Nat := 14902075604643794638
def w444 : Nat := 18432895505711156428
def w445 : Nat := 18445320141726740720
def w446 : Nat := 18446743021442563850
def w447 : Nat := 280418414821130
def w448 : Nat := 68961369310167040
def w449 : Nat := 6848390681519087370
def w450 : Nat := 723495186869149450
def w451 : Nat := 792363097690933770
def w452 : Nat := 6845482430313269760
def w453 : Nat := 18401707025158373130
def w454 : Nat := 26740165743411210
def w455 : Nat := 11529484429101692160
def w456 : Nat := 17316604454062059520
def w457 : Nat := 747327101406743050
def w458 : Nat := 18377776154574256650
def w459 : Nat := 17655787298635511040
def w460 : Nat := 18017493681858871050
def w461 : Nat := 17723341293061797120
def w462 : Nat := 5787213483448750080
def w463 : Nat := 18397485201154441040
def w464 : Nat := 18397391399068674560
def w465 : Nat := 12250071708362407760
def w466 : Nat := 18398804271510695680
def w467 : Nat := 18424038063374030080
def w468 : Nat := 18424224980350795520
def w469 : Nat := 12659337080509235200
def w470 : Nat := 18442428082547632800
def w471 : Nat := 12655308057587265440
def w472 : Nat := 18442240478376099840
def w473 : Nat := 12659529495044140800
def w474 : Nat := 17207390840222969548
def w475 : Nat := 18446463633819894000
def w476 : Nat := 364510094925168640
def w477 : Nat := 18446649520004508160
def w478 : Nat := 6196672644520018160
def w479 : Nat := 22518341739479120
def w480 : Nat := 5809732168785612960
def w481 : Nat := 17724749741687502330
def w482 : Nat := 363108260549100810
def w483 : Nat := 11551909312352788560
def w484 : Nat := 6172746240701890560
def w485 : Nat := 12273716362325852160
def w486 : Nat := 17361376567555522560
def w487 : Nat := 12272496248016120400
def w488 : Nat := 18445336333753450410
def w489 : Nat := 1083959766197927850
def w490 : Nat := 18445242875265067690
def w491 : Nat := 4991470822020695108
def w492 : Nat := 6129211077789963520
def w493 : Nat := 6172746970846331050
def w494 : Nat := 6192538480798617840
def w495 : Nat := 12317620892425321200
def w496 : Nat := 18427322003959250874
def w497 : Nat := 14954993707731570570
def w498 : Nat := 17339139675023015850
def w499 : Nat := 17339128636957062560
def w500 : Nat := 18446743708637331370
def w501 : Nat := 18422553765625859850
def w502 : Nat := 17361641137541017760
def w503 : Nat := 18397484857557057280
def w504 : Nat := 12610359335038549760
def w505 : Nat := 12658210811234942890
def w506 : Nat := 5787125522518507520
def w507 : Nat := 11597033956761989360
def w508 : Nat := 93458488382720
def w509 : Nat := 23644258826453076
def w510 : Nat := 70932776479359228
def w511 : Nat := 6148633211964773716
def w512 : Nat := 18230289820863627264
def w513 : Nat := 18229726870910074880
def w514 : Nat := 18423099810588131242
def w515 : Nat := 18206082603493687210
def w516 : Nat := 6129492621486216464
def w517 : Nat := 14974187289516638208
def w518 : Nat := 4556023492440112954
def w519 : Nat := 3684563667122271010
def w520 : Nat := 18422762114489437320
def w521 : Nat := 12302614457078229674
def w522 : Nat := 17577814263302516976
def w523 : Nat := 17578377213256069360
def w524 : Nat := 23925665083752516
def w525 : Nat := 18427603410216550314
def w526 : Nat := 6127803745855755530
def w527 : Nat := 17341937932116357290
def w528 : Nat := 18422801799987261600
def w529 : Nat := 14770906264011328764
def w530 : Nat := 1151250221430870010
def w531 : Nat := 14973568041131756748
def w532 : Nat := 17341954424790777770
def w533 : Nat := 1104805776520974080
def w534 : Nat := 1107604033614315520
def w535 : Nat := 1107620569238408970
def w536 : Nat := 17361658016762494970
def w537 : Nat := 22799447349067770
def w538 : Nat := 14757676733944417484
def w539 : Nat := 14761898927315537116
def w540 : Nat := 14974130991085309132
def w541 : Nat := 6147506951280416000
def w542 : Nat := 14954990400606751880
def w543 : Nat := 19422065455333444
def w544 : Nat := 72057224687517610
def w545 : Nat := 3689348595698578176
def w546 : Nat := 24205748491124480
def w547 : Nat := 24206478635564970
def w548 : Nat := 3689348741727466274
def w549 : Nat := 17364456273855836410
def w550 : Nat := 11599760788549181690
def w551 : Nat := 18446463333172183210
def w552 : Nat := 264913582878960
def w553 : Nat := 18374967890207113200
def w554 : Nat := 18374702976624234240
def w555 : Nat := 45300909867069680
def w556 : Nat := 45317402541490160
def w557 : Nat := 18443648884052132080
def w558 : Nat := 18398628349650210560
def w559 : Nat := 17364192047467724970
def w560 : Nat := 48115702584504570
def w561 : Nat := 18398612200573173840
def w562 : Nat := 1130122761900851370
def w563 : Nat := 14935568335151418436
def w564 : Nat := 15982393049595305420
def w565 : Nat := 795460421947099914
def w566 : Nat := 5764695485306654720
def w567 : Nat := 11597039454320129520
def w568 : Nat := 13527330841448594362
def w569 : Nat := 14902354872007380172
def w570 : Nat := 14249606652742387136
def w571 : Nat := 14973571339666640844
def w572 : Nat := 3689345503322124336
def w573 : Nat := 14757448241684217084
def w574 : Nat := 16127333970937367756
def w575 : Nat := 9277640411088735436
def w576 : Nat := 12321660566866187520
def w577 : Nat := 3689311212303225088
def w578 : Nat := 8589302374813881600
def w579 : Nat := 6849798056402968330
def w580 : Nat := 17721757996317431040
def w581 : Nat := 360381428761908480
def w582 : Nat := 6125165905790957040
def w583 : Nat := 6269855107689676800
def w584 : Nat := 6269948566178059520
def w585 : Nat := 17721933849458439408
def w586 : Nat := 18379002067089839360
def w587 : Nat := 70369474338488490
def w588 : Nat := 10002363709496723660
def w589 : Nat := 4972048756565361664
def w590 : Nat := 9982941644041390216
def w591 : Nat := 2825787833715210
def w592 : Nat := 18422817605466914560
def w593 : Nat := 1083695153262759680
def w594 : Nat := 17339122452204154880
def w595 : Nat := 18445336634401161200
def w596 : Nat := 22519028934246640
def w597 : Nat := 18062513142518968320
def w598 : Nat := 12297641735351828480
def w599 : Nat := 12657946198299774720
def w600 : Nat := 17678299799219466240
def w601 : Nat := 1152651755159227050
def w602 : Nat := 17365775344212091050
def w603 : Nat := 3689330050029789730
def w604 : Nat := 4222167601315850
def w605 : Nat := 4222124651642880
def w606 : Nat := 12252792656044403200
def w607 : Nat := 4233162717596170
def w608 : Nat := 71963766199134890
def w609 : Nat := 12320347380615129770
def w610 : Nat := 18375717834446842370
def w611 : Nat := 18374967589559402410
def w612 : Nat := 18374779942438196480
def w613 : Nat := 18384256633160204288
def w614 : Nat := 6845487927871409920
def w615 : Nat := 6872228050665148160
def w616 : Nat := 14916149568230969088
def w617 : Nat := 18407899637856206640
def w618 : Nat := 14935571341628526336
def w619 : Nat := 17352634075723133120
def w620 : Nat := 6149085781258793200
def w621 : Nat := 12250072395557175280
def w622 : Nat := 13416503874683993904
def w623 : Nat := 13489405687510597376
def w624 : Nat := 12614581459690192640
def w625 : Nat := 18254773745796643840
def w626 : Nat := 6196109746106073340
def w627 : Nat := 8463724059399893040
def w628 : Nat := 12259078770180292400
def w629 : Nat := 16092996446132227840
def w630 : Nat := 6144035793070718976
def w631 : Nat := 12302426809957023744
def w632 : Nat := 17348147020308742092
def w633 : Nat := 4543906625191097088
def w634 : Nat := 18442465603381939392
def w635 : Nat := 17365810674613076172
def w636 : Nat := 795740797412248074
def w637 : Nat := 13527593556008217258
def w638 : Nat := 18446738211079191210
def w639 : Nat := 1152656522572926720
def w640 : Nat := 12297906648934707440
def w641 : Nat := 18442256971050520320
def w642 : Nat := 18422818636259065840
def w643 : Nat := 6124911987324358400
def w644 : Nat := 6124989296735704400
def w645 : Nat := 18422730374681112490
def w646 : Nat := 17289300204493729518
def w647 : Nat := 12252886114532785920
def w648 : Nat := 18441940234392235758
def w649 : Nat := 3684544975424594466
def w650 : Nat := 6144110851919201348
def w651 : Nat := 2464350951099802146
def w652 : Nat := 18302062624226802940
def w653 : Nat := 18437173705455828940
def w654 : Nat := 17207409531920646092
def w655 : Nat := 18230848372770667520
def w656 : Nat := 15050397515652120780
def w657 : Nat := 13479835538300206848
def w658 : Nat := 2238586982975475456
def w659 : Nat := 3544667365259161648
def w660 : Nat := 18388759339435425584
def w661 : Nat := 14844091974176263936
def w662 : Nat := 17654374426193489920
def w663 : Nat := 720592433221472000
def w664 : Nat := 12611766709922430720
def w665 : Nat := 17072298450691620092
def w666 : Nat := 6868005926013505280
def w667 : Nat := 3679778446488187648
def w668 : Nat := 12153241756550888700
def w669 : Nat := 6148914618222073156
def w670 : Nat := 18085042865921784490
def w671 : Nat := 12297829726070418170
def w672 : Nat := 14762180333572836556
def w673 : Nat := 4919150444686890308
def w674 : Nat := 11529478931543552000
def w675 : Nat := 9944175578456313600
def w676 : Nat := 18422255737845121020
def w677 : Nat := 6269013981294232320
def w678 : Nat := 18158790778715962368
def w679 : Nat := 12297360243195183100
def w680 : Nat := 6292939354320208640
def w681 : Nat := 4972049856076989696
def w682 : Nat := 8607842546044187440
def w683 : Nat := 9982457051471204300
def w684 : Nat := 6076574518398440532
def w685 : Nat := 18446650610926201598
def w686 : Nat := 6125176969626714112
def w687 : Nat := 18423006352099748522
def w688 : Nat := 6125270428115096832
def w689 : Nat := 18350760741556649898
def w690 : Nat := 71209853409623292
def w691 : Nat := 4990064529468572992
def w692 : Nat := 18427246137656916666
def w693 : Nat := 18388197282835070976
def w694 : Nat := 17269879238550024106
def w695 : Nat := 17287893911941607402
def w696 : Nat := 14973008381123153866
def w697 : Nat := 3476550420879323184
def w698 : Nat := 14954917841429236362
def w699 : Nat := 10002365625052138122
def w700 : Nat := 6867801708908467524
def w701 : Nat := 18080545055909281774
def w702 : Nat := 13522827173100698538
def w703 : Nat := 17651014318658224128
def w704 : Nat := 13812464924203400106
def w705 : Nat := 12727378888731179946
def w706 : Nat := 1514635541730365696
def w707 : Nat := 68962417282187508
def w708 : Nat := 6147488534460646464
def w709 : Nat := 12295033350172752816
def w710 : Nat := 6869483961699356484
def w711 : Nat := 5788603558204358724
def w712 : Nat := 4222176191250444
def w713 : Nat := 4235370330786828
def w714 : Nat := 72001295623376076
def w715 : Nat := 18378063127109173002
def w716 : Nat := 18154286010856438512
def w717 : Nat := 52636550801588394
def w718 : Nat := 18393826782370594816
def w719 : Nat := 13524497288314006176
def w720 : Nat := 12734949026290180266
def w721 : Nat := 1081724828425326336
def w722 : Nat := 12295014589755599520
def w723 : Nat := 18059710075062254240
def w724 : Nat := 382811809571145040
def w725 : Nat := 384218840857642240
def w726 : Nat := 2814792717434890
def w727 : Nat := 1152640029898506240
def w728 : Nat := 17296901248637399050
def w729 : Nat := 765623619142290080
def w730 : Nat := 11532205763330744330
def w731 : Nat := 1148417905246863360
def w732 : Nat := 17298044697780879360
def w733 : Nat := 17298308580571607040
def w734 : Nat := 281406257299440
def w735 : Nat := 6150322087595234650
def w736 : Nat := 12295102894283225840
def w737 : Nat := 6147418990350173440
def w738 : Nat := 22611800227861840
def w739 : Nat := 67571517892857840
def w740 : Nat := 47851819793776890
def w741 : Nat := 12320441182700896250
def w742 : Nat := 72057525335228400
def w743 : Nat := 4502500116791040
def w744 : Nat := 4503530908942320
def w745 : Nat := 9856352963340586188
def w746 : Nat := 18445335603609009920
def w747 : Nat := 18445243218862451450
def w748 : Nat := 18398892576038322000
def w749 : Nat := 49258851080274090
def w750 : Nat := 18420003585843593130
def w751 : Nat := 12659530225188581290
def w752 : Nat := 11937535914641368490
def w753 : Nat := 18446479095702163200
def w754 : Nat := 17365615184881585920
def w755 : Nat := 17365598692207165440
def w756 : Nat := 72041032660807920
def w757 : Nat := 24013677553602640
def w758 : Nat := 57434965575208140
def w759 : Nat := 47862471312673450
def w760 : Nat := 1085366410937368320
def w761 : Nat := 6845564893685372160
def w762 : Nat := 12317251447928367854
def w763 : Nat := 18413810990325628808
def w764 : Nat := 8430869346284238592
def w765 : Nat := 17207953790176521932
def w766 : Nat := 18085043166569495280
def w767 : Nat := 45036726428631210
def w768 : Nat := 12288822037187308168
def w769 : Nat := 6144411018593654084
def w770 : Nat := 12288221703838402696
def w771 : Nat := 14771750482783227084
def w772 : Nat := 17365863605790044400
def w773 : Nat := 13893834445444665552
def w774 : Nat := 17339035178468679840
def w775 : Nat := 22606302669721680
def w776 : Nat := 17364467268972116730
def w777 : Nat := 48038393173158570
def w778 : Nat := 18398705315464172800
def w779 : Nat := 1084254856221035532
def w780 : Nat := 14757960416534384334
def w781 : Nat := 13527329741936966330
def w782 : Nat := 868082074056920076
def w783 : Nat := 14703140132560309260
def w784 : Nat := 17207918614394359502
def w785 : Nat := 14770959040569474300
def w786 : Nat := 18446473641093696010
def w787 : Nat := 4923916827594409028
def w788 : Nat := 17723342323853948400
def w789 : Nat := 48037663028718080
def w790 : Nat := 67817877217013760
def w791 : Nat := 5787125866115891280
def w792 : Nat := 5788621201930014800
def w793 : Nat := 1080863910820577280
def w794 : Nat := 18443084843176886258
def w795 : Nat := 936763016362331392
def w796 : Nat := 15046755950319947984
def w797 : Nat := 1081443362038484738
def w798 : Nat := 15924971278159633664
def w799 : Nat := 18298404497500732912
def w800 : Nat := 18446500132451983906
def w801 : Nat := 15986934255957377024
def w802 : Nat := 15983518966682279376
def w803 : Nat := 3396328892856938274
def w804 : Nat := 2521771846362145314
def w805 : Nat := 6872211557990727680
def w806 : Nat := 11601167776886005920
def w807 : Nat := 5835065303242526970
def w808 : Nat := 1224997790627664128
def w809 : Nat := 275951648832250
def w810 : Nat := 5787401474167339770
def w811 : Nat := 14829509151453675520
def w812 : Nat := 18432107379212156928
def w813 : Nat := 14771525306237779968
def w814 : Nat := 432064089351454720
def w815 : Nat := 345656545701004492
def w816 : Nat := 360568345738673920
def w817 : Nat := 18085042135777344000
def w818 : Nat := 18014674465325120250
def w819 : Nat := 17723071912712929280
def w820 : Nat := 18443928228725128960
def w821 : Nat := 720856316012199680
def w822 : Nat := 18397204482091909120
def w823 : Nat := 280719062531920
def w824 : Nat := 12610271374108307200
def w825 : Nat := 5764887899841560320
def w826 : Nat := 18397292786619535440
def w827 : Nat := 5787406241581039440
def w828 : Nat := 5836471947981967440
def w829 : Nat := 18081952508102574080
def w830 : Nat := 18446738511726902000
def w831 : Nat := 275908699159280
def w832 : Nat := 17726151576063570160
def w833 : Nat := 11529479962335703280
def w834 : Nat := 18082139425079339520
def w835 : Nat := 18442520853841248000
def w836 : Nat := 6196760605450260720
def w837 : Nat := 12250066897999035120
def w838 : Nat := 18441958926089912302
def w839 : Nat := 18445899635894321148
def w840 : Nat := 216176080698999552
def w841 : Nat := 18206079296368868520
def w842 : Nat := 18446462594437808126
def w843 : Nat := 216739039242486530
def w844 : Nat := 18229445395933298688
def w845 : Nat := 217017207094444032
def w846 : Nat := 14355223815585792
def w847 : Nat := 3674937296789962752
def w848 : Nat := 1084821113299406606
def w849 : Nat := 18441677528422547456
def w850 : Nat := 4785074605195264
def w851 : Nat := 17578380520380888050
def w852 : Nat := 3684507446000353280
def w853 : Nat := 14761955157027389440
def w854 : Nat := 14738310889611001770
def w855 : Nat := 1128731879691390890
def w856 : Nat := 18225219886847425772
def w857 : Nat := 18445055228143861760
def w858 : Nat := 18446462946625126480
def w859 : Nat := 14974134298210127822
def w860 : Nat := 1083678660588339200
def w861 : Nat := 17362783942439403520
def w862 : Nat := 18229670572478745804
def w863 : Nat := 1081144286285725440
def w864 : Nat := 23925716623360080
def w865 : Nat := 14757451334060670924
def w866 : Nat := 18441902704967994572
def w867 : Nat := 14757451480089559022
def w868 : Nat := 18398876083363901520
def w869 : Nat := 18301782248761654780
def w870 : Nat := 15982149181352181760
def w871 : Nat := 2464313421675560960
def w872 : Nat := 3544386989794013488
def w873 : Nat := 17721664537829048320
def w874 : Nat := 724798065198694400
def w875 : Nat := 17076784458133990652
def w876 : Nat := 18446639555680379120
def w877 : Nat := 14757413950665317836
def w878 : Nat := 18086439546337095920
def w879 : Nat := 12176793295623334140
def w880 : Nat := 12321744061030441200
def w881 : Nat := 18085032171453214960
def w882 : Nat := 18014662396467015680
def w883 : Nat := 70369774986199280
def w884 : Nat := 360304462947946240
def w885 : Nat := 6147694899049332720
def w886 : Nat := 12320160764286075120
def w887 : Nat := 1080874905936857600
def w888 : Nat := 17361564214676728490
def w889 : Nat := 18374874131071019690
def w890 : Nat := 67554681621053600
def w891 : Nat := 17365863648739717370
def w892 : Nat := 18442521541036015520
def w893 : Nat := 1080968364425240320
def w894 : Nat := 17361652519204354810
def w895 : Nat := 17294097451036244480
def w896 : Nat := 18442521927583072250
def w897 : Nat := 67555068168110330
def w898 : Nat := 1080869408378717440
def w899 : Nat := 67554338023669840
def w900 : Nat := 1080880446444670730
def w901 : Nat := 18442510889517118960
def w902 : Nat := 67730947078922480
def w903 : Nat := 17294098181180684970
def w904 : Nat := 18442334280461866320
def w905 : Nat := 67741985144875770
def w906 : Nat := 187647121205930
def w907 : Nat := 1081057055499923370
def w908 : Nat := 5788532897402388480
def w909 : Nat := 2450014272953004800
def w910 : Nat := 15914820363471342796
def w911 : Nat := 4923841768745926656
def w912 : Nat := 18398611118241414996
def w913 : Nat := 12322036599842974464
def w914 : Nat := 12369888076039367594
def w915 : Nat := 12370168451504515754
def w916 : Nat := 18375811284345290496
def w917 : Nat := 18158794077250846464
def w918 : Nat := 13402917003337972224
def w919 : Nat := 4991395763172212736
def w920 : Nat := 58265320192671744
def w921 : Nat := 3530593616420352048
def w922 : Nat := 13522620834281816064
def w923 : Nat := 13522808481403021994
def w924 : Nat := 1080877104960113664
def w925 : Nat := 17365863657329651964
def w926 : Nat := 13474957005206628864
def w927 : Nat := 17197839236681367466
def w928 : Nat := 18226349102469283824
def w929 : Nat := 14754073788958179312
def w930 : Nat := 4554000141936430848
def w931 : Nat := 384213343299502080
def w932 : Nat := 12682042725772536490
def w933 : Nat := 17365862574997893120
def w934 : Nat := 18446650207199275680
def w935 : Nat := 14757958217511128270
def w936 : Nat := 18446462645977415690
def w937 : Nat := 1229501458975559952
def w938 : Nat := 93802085766480
def w939 : Nat := 14758014507352522752
def w940 : Nat := 18446744009285042160
def w941 : Nat := 18442241509168251120
def w942 : Nat := 12320159733493923840
def w943 : Nat := 187990718589690
def w944 : Nat := 45223643405396650
def w945 : Nat := 14901512646100307660
def w946 : Nat := 18446473598144023040
def w947 : Nat := 17725886662480691200
def w948 : Nat := 17289019829028581358
def w949 : Nat := 18446655747707088810
def w950 : Nat := 18446639255032668330
def w951 : Nat := 14973342864586309632
def w952 : Nat := 18446465901562626816
def w953 : Nat := 12658117352746560170
def w954 : Nat := 14757170082422194176
def w955 : Nat := 16492674420480
def w956 : Nat := 18086362279875422890
def w957 : Nat := 18014585430653053440
def w958 : Nat := 12295013902560832000
def w959 : Nat := 11577066524949217450
def w960 : Nat := 12249983403834781440
def w961 : Nat := 47850789001625610
def w962 : Nat := 48027398056878250
def w963 : Nat := 12610265876550167040
def w964 : Nat := 18433233055780962252
def w965 : Nat := 3675837796813320960
def w966 : Nat := 768427416743444650
def w967 : Nat := 18216215848686518220
def w968 : Nat := 6147501797319659600
def w969 : Nat := 18445896337359437052
def w970 : Nat := 12295003594639319200
def w971 : Nat := 3688501078391795760
def w972 : Nat := 5787219324604274000
def w973 : Nat := 18082228459751406330
def w974 : Nat := 868926498987248652
def w975 : Nat := 18062525211377072890
def w976 : Nat := 6845575888801652480
def w977 : Nat := 18446639212082995360
def w978 : Nat := 12297652773417781770
def w979 : Nat := 17294087486712115440
def w980 : Nat := 18446744069414584320

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w3,w6,w4],[w3,w7,w2],[w8,w4,w2],[w9,w4,w2],[w10,w3,w2],[w11,w12,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w13,w3,w4,w2],[w14,w3,w4,w2],[w3,w4,w2,w15],[w11,w3,w4,w2],[w16,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [451118976617130256]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 10995706271387654296
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,16,128]
def s1_QM : List Nat := [1,2,4,32,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,2,1]]
def s1_d_1 : List (List Nat) := [[w10,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w3,w4,w15],[w16,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 4485090715960753726
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[1,0,3,2]]
def s2_d_1 : List (List Nat) := [[w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w4,w1,w2],[w11,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [801]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9919329536240552360
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[2,0,1],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(2,[(1,0,1)]),(0,[(2,0,1)]),(0,[(2,0,1),(3,3,2)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,3,1)]),(1,[(3,0,2)]),(0,[(3,0,2)]),(1,[(1,0,2),(2,3,1)]),(1,[(1,0,2)]),(0,[(3,1,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,5,7,8,11,15],[0,1,2,4,6,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,32,128,256,2048,32768]
def s3_QM : List Nat := [1,2,4,16,64,512,1024,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 14 14 1023 6 10 1024 1127000493261825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,2,0,4,6,14,16,3,5,7,10,9,17,27,13,8],[15,18,22,28,11,12,19,20,21,23,24,25,26,29,30,31]]
def s3_d_3 : List (List Nat) := [[w11,w17,w3,w2],[w18,w3,w19,w20],[w21,w3,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 3 [635059]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 3 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w11,w3,w4,w15,w20],[w3,w4,w2,w22,w20],[w23,w3,w4,w2,w20],[w24,w3,w4,w2,w20],[w11,w3,w4,w2,w25],[w11,w3,w4,w2,w26],[w3,w4,w2,w26,w20],[w3,w4,w2,w26],[w11,w27,w3,w4,w20],[w18,w3,w4,w28,w20],[w3,w4,w2,w28,w20],[w3,w4,w28,w20],[w29,w18,w3,w4,w20],[w30,w18,w3,w4,w2],[w27,w18,w3,w4,w2],[w3,w4,w2,w31,w20],[w3,w32,w4,w2,w20],[w33,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 3) (nx := s3_x_3) (decHints s3_P 30 [12686954891213807154,3132189513036980,179312164]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 18 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w3,w4,w2,w15,w20],[w11,w3,w4,w2,w20],[w18,w3,w4,w2,w20],[w30,w3,w4,w2,w20],[w27,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 18) (nx := s3_x_4) (decHints s3_P 112 [5768674006778381568,12705367169887722243,22759666199959217,16934265916276901896,12817573293944671483,13847058200535832978,13410207729399804002,1313708745439320848,1169546374236582368,224]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 5 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 5) (nx := s3_x_5) (decHints s3_P 16 [11394583240367210978,438288]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 858511778817641450
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,6,7,8,9,11],[0,2,4,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,64,128,256,512,2048]
def s4_QM : List Nat := [1,4,16,1024,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [36832]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 3182967604875373612
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32]
def s5_QM : List Nat := [1,2,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w4,w34],[w35,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w4,w1,w2],[w13,w4,w2],[w14,w4,w2],[w12,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3327647950551526958
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 12442509728149187756
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128]
def s7_QM : List Nat := [1,2,16,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 7378697629483820646
def s8_R : List Nat := [0,1]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4]
def s8_QM : List Nat := [1,8]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 3 2 2 4 5 15 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_1 : List (List Nat) := [[w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 2 := lowSearch s8_B s8_l_1 (by decide +kernel)

def s9_T : Nat := 11076772301649779128
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (3689348814741910323,3,[2,3,0],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (18374966859414961920,2,[0,1],true) := mkSlice (w := 8) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[3,1,0],true),(3689348814741910323,3,[2,3,0],false),(71777214294589695,3,[0,2,1],false),(18374966859414961920,2,[0,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_4
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,7,8,11,12,15],[0,1,2,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,128,256,2048,4096,32768]
def s9_QM : List Nat := [1,2,4,64,512,1024,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 5 5 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,4,2,3,1,5,6,7,8,9,10,11]]
def s9_d_3 : List (List Nat) := [[w36,w4,w2,w20],[w37,w4,w2,w20],[w36,w4,w2,w38],[w37,w4,w2,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [481]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 4 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w3,w4,w1,w2,w20],[w13,w3,w4,w2,w20],[w3,w4,w2,w20,w39],[w40,w3,w4,w2,w20],[w3,w4,w2,w20,w38],[w3,w4,w2,w38],[w41,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 4) (nx := s9_x_3) (decHints s9_P 22 [1373079398987818257,35861041]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 7 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 7) (nx := s9_x_4) (decHints s9_P 26 [16158919342197581394,3945047908329760]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 1880844493789993498
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16]
def s10_QM : List Nat := [1,4,32,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 31 3 5 32 1057 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1 : List (List Nat) := [[w3,w6],[w42,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w3,w1,w2],[w43,w3,w2],[w3,w44,w2],[w16,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [16]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [12816]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 572528838726256626
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (6148914691236517205,2,[2,3],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[2,0,3],false),(12297829382473034410,3,[3,1,2],true),(1085102592571150095,3,[3,0,1],false),(6148914691236517205,2,[2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_4
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,16,32,64,128,256,512,1024]
def s11_QM : List Nat := [1,4,8,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 5 5 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,4,2,3,1,5,6,7,8,9,10,11]]
def s11_d_3 : List (List Nat) := [[w3,w4,w2,w25],[w3,w4,w2,w26],[w11,w4,w2,w25],[w11,w4,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [481]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 4 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w4,w2,w15,w20],[w11,w3,w4,w2,w20],[w11,w4,w2,w20],[w18,w3,w4,w2,w20],[w40,w3,w4,w2,w20],[w3,w4,w2,w20,w45],[w27,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 4) (nx := s11_x_3) (decHints s11_P 23 [2382986279397827123,18036850]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 7 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 7) (nx := s11_x_4) (decHints s11_P 23 [185353979372257760,48221184064]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 16928163402653428460
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,512,2048,8192,16384,32768]
def s12_QM : List Nat := [1,2,16,256,1024,4096]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 254457261656114056
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s10_B s10_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,128,256,512]
def s13_QM : List Nat := [1,2,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1504]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 9852337469565601978
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,128,2048,32768]
def s14_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 12465028069888666876
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s15_QM : List Nat := [1,2,256,512,4096,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := [[w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 12305521677491896004
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,7,[3,0,2,4],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (1085102592571150095,6,[3,0,1,4],false) := mkSlice (w := 0) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18446462603027742720,6,[2,1,3,0],true) := mkSlice (w := 16) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (1229782938247303441,5,[2,3,4],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (281470681808895,5,[3,1,2,0],false) := mkSlice (w := 0) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (14757395258967641292,5,[4,3,2,0],true) := mkSlice (w := 2) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (868082074056920076,4,[4,0,3],true) := mkSlice (w := 2) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (3689292520605548544,4,[2,0,3],true) := mkSlice (w := 16) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (14757170082422194176,4,[3,2,0],true) := mkSlice (w := 18) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (71777214294589695,4,[1,2,4,0],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (16557098929935,3,[3,1,0],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SliceProp true s16_R s16_T (71776119077928960,3,[0,2,1],true) := mkSlice (w := 16) s16_B s6_B s6_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,7,[3,0,2,4],false),(6148914691236517205,6,[1,2,3,4],false),(1085102592571150095,6,[3,0,1,4],false),(18446462603027742720,6,[2,1,3,0],true),(1229782938247303441,5,[2,3,4],false),(281470681808895,5,[3,1,2,0],false),(14757395258967641292,5,[4,3,2,0],true),(217020518514230019,4,[0,3,4],false),(868082074056920076,4,[4,0,3],true),(3689292520605548544,4,[2,0,3],true),(14757170082422194176,4,[3,2,0],true),(71777214294589695,4,[1,2,4,0],false),(17361641481138401520,4,[0,1,3,4],false),(361700864190383365,3,[1,4,3],false),(5787213827046133840,3,[1,3,4],false),(16557098929935,3,[3,1,0],false),(17361376567555522560,3,[0,1,3],false),(71776119077928960,3,[0,2,1],true)]
set_option maxRecDepth 16384 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_17
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(4,[(1,0,1)]),(0,[(1,0,2)]),(4,[(0,0,1)]),(4,[(2,0,1)]),(4,[(1,1,2)]),(4,[(2,1,2)]),(10,[(1,0,1)]),(4,[(3,0,1)]),(4,[(3,0,2)]),(0,[(0,0,3)]),(4,[(0,1,2)]),(0,[(0,0,3),(1,4,2)]),(4,[(0,1,2),(1,3,0)]),(4,[(0,1,2),(3,3,0)]),(4,[(3,1,2)]),(2,[(1,0,3)]),(3,[(2,0,2)]),(2,[(2,0,3)]),(0,[(3,2,3)]),(3,[(1,0,2)]),(0,[(3,0,3)]),(3,[(0,0,3)]),(2,[(2,0,1)]),(2,[(1,0,1)]),(3,[(1,2,3)]),(2,[(3,1,3)]),(2,[(1,1,3)]),(3,[(2,0,2),(1,4,3)]),(8,[(2,0,1)]),(4,[(2,0,1),(3,3,2)]),(4,[(1,0,2)]),(3,[(3,2,3)]),(4,[(2,0,2)]),(4,[(2,0,1),(1,3,2)]),(4,[(0,0,2)]),(9,[(1,0,1)]),(7,[(3,0,2)]),(0,[(2,0,2)]),(0,[(1,0,2),(2,4,2)]),(9,[(1,0,2)]),(4,[(0,0,1),(1,0,1)]),(0,[(3,0,3),(3,4,3)]),(3,[(2,0,3)]),(0,[(3,2,3),(1,4,0)]),(0,[(3,2,3),(3,4,0)]),(0,[(3,2,3),(0,0,3)]),(9,[(2,0,1)]),(8,[(1,0,1)]),(2,[(1,1,3),(0,4,0)]),(2,[(1,1,3),(2,4,0)]),(8,[(0,0,2)]),(8,[(3,0,2)]),(0,[(1,0,2),(0,4,3)]),(8,[(1,0,1),(0,3,2)]),(9,[(2,0,2)]),(4,[(1,0,2),(0,3,1)]),(10,[(0,1,2)]),(3,[(2,0,1),(2,0,2)]),(10,[(3,0,1),(3,3,2)]),(3,[(2,0,2),(3,4,3)]),(10,[(3,0,1)]),(8,[(3,0,2),(1,3,1)]),(0,[(2,0,2),(3,4,3)]),(4,[(3,0,1),(3,3,2)]),(0,[(3,2,3),(2,4,0)]),(7,[(3,1,2)]),(7,[(1,0,2)]),(9,[(2,0,2),(1,3,1)]),(10,[(3,1,2)]),(4,[(1,1,2),(2,3,0)]),(4,[(2,1,2),(3,1,2)]),(4,[(3,0,1),(1,3,2)]),(0,[(3,2,3),(0,4,0)]),(0,[(0,0,3),(3,4,2)]),(2,[(2,2,3),(1,0,3)]),(7,[(1,1,2)]),(7,[(1,0,2),(2,3,1)]),(0,[(3,0,3),(1,4,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,6,7,9,10,11,12,13,14,15,16,18,22,23,25,27,29,31],[0,1,3,4,5,8,17,19,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,64,128,512,1024,2048,4096,8192,16384,32768,65536,262144,4194304,8388608,33554432,134217728,536870912,2147483648]
def s16_QM : List Nat := [1,2,8,16,32,256,131072,524288,1048576,2097152,16777216,67108864,268435456,1073741824]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 96 96 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[5,1,4,14,3,2,13,10,15,11,8,12,17,6,16,7],[0,9,28,43,41,23,42,32,22,34,40,44,46,18,24,25],[37,45,21,49,65,29,20,33,47,35,26,60,30,54,68,27],[139,48,31,186,84,66,19,216,50,215,36,78,39,67,52,108],[55,69,140,51,61,103,242,321,620,71,187,210,213,110,136,204],[228,333,105,106,132,141,179,194,198,199,224,243,310,72,127,135],[138,142,164,171,188,195,311,318,325,88,62,38,97,98,93,115],[161,189,190,218,225,233,250,320,324,328,368,372,403,455,486,488],[584,621,63,872,1061,2472,96,100,113,114,182,191,196,197,257,277],[305,316,319,326,327,355,360,371,373,380,412,428,454,459,487,490],[525,535,573,976,1016,1090,1112,1207,99,101,102,104,116,128,149,157],[158,167,172,200,206,221,226,241,246,248,253,256,259,278,283,289],[335,340,347,364,388,404,405,410,422,430,441,444,447,448,471,57],[508,536,557,581,804,871,914,1074,1455,1456,107,118,120,126,147,148],[150,166,169,207,209,214,217,220,237,251,252,255,258,263,272,273],[280,284,292,298,313,314,317,322,323,331,357,361,362,370,383,385],[396,401,413,414,416,420,421,433,438,439,467]]
def s16_d_3 : List (List Nat) := [[w46,w47,w39,w45],[w48,w49,w4,w15],[w46,w50,w4,w51],[w49,w4,w15,w51],[w52,w4,w15,w20],[w53,w54,w4,w15],[w55,w20,w56,w57],[w58,w4,w59,w60],[w58,w61,w62,w57],[w58,w61,w62,w63],[w64,w65,w3,w20],[w66,w67,w68,w20],[w69,w16,w3,w20],[w58,w61,w62,w70],[w69,w3,w71,w20],[w48,w55,w4,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 16 = s16_d_3.length := rfl
def s16_d_4_0 : List (List Nat) := [[w73,w3,w4,w2,w20],[w74,w3,w4,w20,w75],[w76,w3,w4,w2,w20],[w77,w78,w4,w2,w57],[w79,w2,w15,w20,w57],[w46,w80,w4,w15,w20],[w46,w4,w22,w39,w45],[w49,w4,w15,w20,w39],[w46,w81,w4,w15,w20],[w46,w2,w47,w20,w39],[w3,w47,w39,w45,w57],[w82,w3,w4,w20,w83],[w77,w84,w4,w2,w57],[w46,w85,w4,w15,w20],[w46,w86,w4,w31,w20],[w30,w87,w4,w15,w20],[w30,w4,w88,w15,w20],[w89,w90,w4,w15,w20],[w77,w90,w4,w2,w63],[w30,w4,w2,w91,w63],[w77,w84,w4,w2,w63],[w30,w4,w15,w20,w92],[w89,w30,w4,w15,w60],[w30,w4,w2,w93,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 2 [60239]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w30,w94,w4,w59,w15],[w46,w4,w95,w15,w20],[w30,w49,w4,w15,w20],[w96,w4,w31,w15,w20],[w97,w90,w4,w15,w20],[w98,w4,w15,w20,w57],[w77,w90,w4,w2,w99],[w48,w90,w4,w2,w15],[w100,w4,w2,w15,w20],[w30,w4,w2,w101,w57],[w102,w4,w15,w20,w45],[w30,w15,w47,w45,w57],[w77,w103,w4,w2,w57],[w104,w4,w2,w20,w105],[w104,w4,w2,w20,w83],[w94,w4,w59,w15,w20],[w46,w66,w4,w15,w20],[w89,w94,w4,w15,w20],[w49,w4,w15,w20,w63],[w46,w4,w15,w20,w92],[w106,w107,w46,w4,w15],[w46,w4,w15,w20,w108],[w77,w46,w4,w2,w60],[w96,w4,w15,w20,w92]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 7 [3697485418]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 : List (List Nat) := [[w3,w15,w20,w92,w109],[w3,w2,w20,w93,w110],[w3,w4,w20,w93,w111],[w77,w3,w4,w59,w112],[w46,w4,w2,w22,w113],[w77,w46,w4,w2,w113],[w77,w46,w84,w4,w2],[w77,w90,w3,w4,w59],[w46,w114,w3,w4,w20],[w46,w3,w47,w20,w45],[w115,w46,w3,w4,w20],[w49,w4,w15,w20,w70],[w46,w50,w4,w20,w99],[w46,w116,w4,w15,w51],[w48,w46,w116,w4,w15],[w46,w117,w4,w15,w20],[w97,w94,w4,w15,w20],[w118,w94,w4,w2,w15],[w94,w4,w119,w15,w20],[w94,w71,w2,w15,w20],[w94,w120,w2,w15,w20],[w46,w15,w20,w121,w45],[w122,w46,w4,w15,w20],[w49,w4,w15,w20,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LevelN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 6 [18261854537357982543,19]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_3 : List (List Nat) := [[w49,w4,w15,w20,w123],[w124,w49,w4,w15,w20],[w46,w4,w15,w20,w125],[w106,w46,w4,w15,w51],[w106,w48,w46,w4,w15],[w54,w4,w2,w15,w112],[w77,w46,w4,w2,w51],[w46,w2,w15,w51,w126],[w127,w46,w2,w15,w51],[w48,w54,w4,w2,w15],[w128,w90,w4,w15,w20],[w128,w94,w4,w15,w20],[w129,w94,w4,w2,w15],[w46,w4,w130,w15,w20],[w94,w4,w131,w15,w20],[w46,w4,w15,w132,w45],[w46,w4,w133,w15,w45],[w46,w4,w134,w15,w20],[w135,w4,w59,w15,w20],[w90,w4,w15,w20,w136],[w90,w4,w59,w22,w15],[w77,w90,w4,w59,w15],[w94,w4,w15,w20,w136],[w49,w94,w4,w15,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_3 : LevelN true s16_T 4 s16_d_4_3 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 8 [30486584440483622]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_4 : List (List Nat) := [[w53,w94,w4,w15,w20],[w137,w4,w59,w15,w20],[w53,w46,w4,w22,w15],[w53,w77,w46,w4,w15],[w46,w59,w15,w47,w20],[w54,w4,w59,w15,w20],[w46,w4,w15,w138,w139],[w46,w94,w4,w15,w139],[w46,w4,w15,w20,w140],[w23,w46,w50,w4,w20],[w46,w114,w4,w15,w20],[w46,w141,w4,w15,w20],[w46,w86,w4,w142,w20],[w46,w143,w15,w20,w45],[w144,w4,w2,w15,w20],[w46,w98,w4,w15,w20],[w90,w54,w4,w2,w15],[w66,w4,w15,w20,w138],[w49,w4,w15,w20,w138],[w46,w4,w145,w20,w138],[w94,w4,w146,w15,w20],[w147,w66,w4,w15,w20],[w148,w4,w2,w15,w20],[w46,w4,w149,w20,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_4 : LevelN true s16_T 4 s16_d_4_4 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 6 [55440567280532559]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_5 : List (List Nat) := [[w46,w15,w47,w20,w45],[w115,w46,w4,w15,w20],[w54,w4,w15,w20,w45],[w49,w4,w15,w20,w136],[w49,w4,w15,w20,w150],[w23,w49,w4,w15,w20],[w46,w4,w15,w20,w151],[w46,w4,w152,w20,w150],[w46,w2,w47,w20,w150],[w153,w46,w4,w2,w20],[w154,w54,w4,w15,w20],[w37,w4,w2,w20,w83],[w155,w3,w4,w20,w83],[w77,w156,w4,w2,w57],[w77,w3,w4,w119,w112],[w115,w157,w4,w20,w57],[w3,w71,w2,w22,w112],[w77,w3,w71,w2,w112],[w3,w120,w2,w22,w112],[w3,w4,w2,w112,w158],[w3,w4,w2,w51,w83],[w48,w3,w4,w2,w83],[w77,w3,w120,w2,w112],[w77,w58,w4,w72,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_5 : LevelN true s16_T 4 s16_d_4_5 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 3 [528230]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_6 : List (List Nat) := [[w77,w84,w4,w2,w105],[w77,w103,w4,w2,w105],[w77,w3,w2,w112,w159],[w77,w3,w4,w112,w160],[w77,w3,w4,w83,w72],[w77,w84,w4,w2,w83],[w77,w161,w4,w2,w83],[w77,w84,w4,w2,w112],[w77,w3,w121,w72,w57],[w162,w77,w3,w72,w57],[w77,w90,w84,w4,w2],[w163,w4,w2,w15,w20],[w164,w165,w4,w20,w57],[w166,w90,w4,w15,w20],[w167,w3,w4,w20,w168],[w169,w3,w4,w2,w20],[w11,w170,w90,w4,w20],[w11,w100,w4,w2,w20],[w11,w74,w90,w4,w20],[w30,w171,w2,w20,w57],[w11,w74,w94,w4,w20],[w11,w94,w71,w2,w20],[w46,w2,w20,w172,w173],[w46,w4,w20,w172,w174]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_6 : LevelN true s16_T 4 s16_d_4_6 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 1 [29]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_7 : List (List Nat) := [[w175,w46,w176,w4,w20],[w46,w176,w177,w2,w20],[w46,w176,w178,w2,w20],[w46,w176,w4,w20,w62],[w11,w94,w120,w2,w20],[w46,w179,w180,w2,w20],[w46,w179,w4,w20,w174],[w11,w144,w4,w2,w20],[w11,w175,w90,w4,w20],[w11,w175,w94,w4,w20],[w3,w171,w2,w112,w20],[w3,w71,w2,w20,w172],[w181,w182,w2,w20,w57],[w55,w4,w20,w172,w57],[w84,w4,w2,w20,w172],[w164,w4,w2,w20,w172],[w74,w3,w4,w20,w172],[w183,w3,w4,w2,w20],[w3,w184,w20,w72,w57],[w3,w184,w185,w20,w57],[w55,w182,w112,w20,w57],[w11,w163,w4,w2,w20],[w186,w84,w4,w2,w20],[w179,w84,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_7 : LevelN true s16_T 4 s16_d_4_7 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 5 [326265778643]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_8 : List (List Nat) := [[w3,w28,w20,w187,w57],[w3,w28,w20,w188,w187],[w3,w71,w28,w112,w20],[w3,w189,w28,w112,w20],[w3,w2,w20,w190,w191],[w192,w4,w2,w20,w193],[w192,w194,w4,w2,w20],[w192,w4,w2,w20,w188],[w192,w71,w2,w20,w57],[w192,w4,w2,w195,w57],[w82,w196,w4,w20,w57],[w82,w18,w4,w20,w188],[w197,w4,w2,w20,w57],[w198,w3,w2,w20,w57],[w3,w2,w20,w190,w187],[w198,w3,w2,w20,w188],[w199,w200,w4,w2,w20],[w201,w3,w2,w112,w20],[w124,w201,w3,w2,w20],[w18,w71,w2,w20,w113],[w18,w199,w71,w2,w20],[w202,w4,w2,w20,w113],[w164,w94,w4,w2,w39],[w30,w199,w4,w2,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_8 : LevelN true s16_T 4 s16_d_4_8 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 3 [15223]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_9 : List (List Nat) := [[w82,w30,w203,w4,w20],[w82,w30,w4,w20,w188],[w82,w30,w71,w20,w57],[w46,w177,w2,w20,w39],[w46,w2,w20,w39,w61],[w46,w4,w20,w39,w62],[w3,w71,w2,w60,w39],[w3,w177,w2,w20,w204],[w3,w39,w61,w62,w57],[w82,w58,w4,w20,w63],[w82,w3,w4,w20,w92],[w205,w3,w4,w20,w63],[w82,w3,w4,w20,w206],[w3,w177,w2,w60,w39],[w3,w177,w2,w20,w113],[w3,w39,w61,w62,w63],[w94,w207,w4,w2,w39],[w94,w3,w71,w2,w39],[w167,w94,w3,w4,w39],[w144,w3,w4,w2,w39],[w94,w3,w120,w2,w39],[w82,w96,w3,w4,w20],[w82,w46,w58,w4,w20],[w205,w46,w3,w4,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_9 : LevelN true s16_T 4 s16_d_4_9 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 4 [60395942763]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_10 : List (List Nat) := [[w82,w208,w4,w20,w57],[w82,w3,w4,w20,w209],[w82,w3,w4,w20,w210],[w211,w3,w4,w20,w204],[w82,w58,w4,w20,w70],[w82,w96,w58,w4,w20],[w82,w3,w20,w187,w57],[w82,w3,w20,w188,w187],[w212,w3,w2,w20,w187],[w213,w82,w3,w20,w188],[w214,w3,w71,w215,w20],[w167,w3,w4,w20,w193],[w82,w3,w71,w20,w204],[w82,w181,w4,w20,w57],[w82,w3,w71,w112,w20],[w216,w3,w71,w2,w20],[w3,w71,w2,w20,w217],[w218,w3,w4,w2,w20],[w3,w2,w20,w219,w220],[w86,w4,w20,w221,w45],[w3,w222,w20,w221,w45],[w223,w3,w4,w20,w221],[w192,w203,w4,w2,w20],[w3,w2,w20,w224,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_10 : LevelN true s16_T 4 s16_d_4_10 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 1 [559]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_11 : List (List Nat) := [[w46,w4,w31,w225,w20],[w46,w3,w226,w31,w20],[w46,w227,w3,w4,w20],[w46,w3,w31,w222,w20],[w30,w4,w2,w138,w113],[w30,w71,w2,w20,w113],[w30,w94,w3,w71,w2],[w30,w144,w3,w4,w2],[w90,w3,w177,w2,w20],[w30,w199,w71,w2,w20],[w30,w3,w71,w2,w60],[w30,w3,w177,w2,w60],[w30,w94,w3,w120,w2],[w167,w30,w46,w4,w138],[w228,w229,w2,w20,w57],[w16,w30,w230,w20,w57],[w30,w4,w2,w231,w57],[w30,w71,w230,w20,w57],[w30,w71,w2,w231,w57],[w232,w3,w4,w20,w57],[w58,w4,w59,w20,w63],[w3,w4,w59,w20,w92],[w106,w3,w4,w59,w60],[w53,w3,w4,w2,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_11 : LevelN true s16_T 4 s16_d_4_11 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 3 [168790543]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_12 : List (List Nat) := [[w94,w3,w177,w2,w20],[w89,w46,w4,w225,w20],[w107,w46,w4,w2,w225],[w49,w3,w4,w2,w60],[w46,w58,w4,w2,w60],[w46,w2,w20,w113,w61],[w46,w4,w20,w113,w62],[w46,w3,w20,w61,w62],[w89,w94,w4,w59,w20],[w89,w46,w116,w177,w20],[w89,w46,w116,w233,w20],[w89,w46,w177,w234,w20],[w89,w46,w233,w234,w20],[w46,w2,w20,w92,w109],[w235,w46,w2,w20,w92],[w89,w46,w236,w4,w20],[w46,w177,w2,w20,w108],[w46,w233,w237,w2,w20],[w89,w238,w4,w2,w20],[w96,w58,w4,w2,w60],[w58,w4,w20,w72,w63],[w239,w58,w4,w2,w60],[w58,w4,w20,w62,w57],[w58,w2,w60,w61,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_12 : LevelN true s16_T 4 s16_d_4_12 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 13 [8881343673681973099,17585983421239226927,2141257231]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_13 : List (List Nat) := [[w240,w58,w2,w60,w57],[w58,w4,w60,w62,w57],[w3,w4,w20,w188,w62],[w3,w4,w20,w92,w72],[w106,w3,w61,w62,w57],[w240,w106,w3,w62,w57],[w181,w71,w2,w20,w63],[w3,w71,w2,w60,w195],[w3,w71,w2,w20,w190],[w3,w71,w241,w2,w60],[w242,w3,w2,w60,w20],[w3,w71,w60,w20,w62],[w65,w3,w71,w60,w20],[w181,w243,w2,w20,w63],[w3,w2,w20,w190,w61],[w3,w4,w20,w190,w62],[w244,w3,w2,w60,w20],[w245,w3,w2,w112,w20],[w3,w177,w112,w20,w72],[w181,w233,w2,w20,w57],[w3,w4,w20,w246,w72],[w89,w55,w4,w112,w20],[w55,w4,w20,w72,w63],[w3,w247,w112,w20,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_13 : LevelN true s16_T 4 s16_d_4_13 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 7 [3822979187372191871,644669]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_14 : List (List Nat) := [[w55,w4,w112,w20,w246],[w55,w4,w20,w62,w57],[w3,w248,w60,w20,w62],[w65,w3,w60,w20,w187],[w96,w4,w249,w20,w92],[w89,w3,w4,w225,w60],[w89,w3,w177,w234,w60],[w89,w3,w233,w234,w60],[w58,w4,w20,w62,w63],[w107,w58,w4,w2,w60],[w58,w2,w60,w61,w63],[w240,w58,w2,w60,w63],[w58,w4,w60,w62,w63],[w96,w2,w20,w109,w63],[w235,w96,w2,w20,w63],[w3,w4,w20,w92,w62],[w96,w2,w20,w92,w109],[w235,w96,w2,w20,w92],[w27,w96,w4,w20,w92],[w27,w3,w20,w92,w109],[w235,w27,w3,w20,w92],[w3,w32,w4,w20,w92],[w181,w4,w2,w20,w92],[w106,w3,w61,w62,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_14 : LevelN true s16_T 4 s16_d_4_14 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 18 [17848906561861164444,5827548134685931298,17451260599597908405,113]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_15 : List (List Nat) := [[w240,w106,w3,w62,w63],[w181,w177,w2,w20,w63],[w3,w177,w2,w60,w108],[w3,w177,w237,w2,w60],[w64,w3,w2,w60,w20],[w3,w177,w60,w20,w62],[w65,w3,w177,w60,w20],[w181,w233,w2,w20,w63],[w89,w181,w4,w2,w60],[w250,w3,w2,w60,w20],[w89,w55,w4,w60,w20],[w55,w4,w20,w62,w63],[w3,w251,w60,w20,w62],[w55,w4,w60,w20,w92],[w65,w3,w60,w20,w109],[w122,w3,w4,w59,w20],[w58,w4,w59,w20,w70],[w124,w58,w4,w59,w20],[w252,w3,w4,w2,w20],[w46,w4,w2,w138,w253],[w254,w3,w4,w20,w57],[w46,w94,w4,w2,w253],[w94,w3,w2,w255,w256],[w257,w94,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_15 : LevelN true s16_T 4 s16_d_4_15 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 8 [9365756361004152863,2575]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_16 : List (List Nat) := [[w94,w3,w258,w71,w2],[w257,w94,w3,w71,w2],[w66,w67,w4,w20,w57],[w16,w66,w3,w20,w256],[w37,w46,w4,w259,w20],[w260,w46,w4,w2,w20],[w37,w46,w4,w20,w72],[w46,w2,w20,w253,w38],[w46,w3,w20,w38,w261],[w46,w2,w20,w253,w121],[w46,w4,w20,w253,w261],[w262,w46,w4,w20,w253],[w46,w3,w20,w121,w261],[w46,w4,w2,w225,w51],[w46,w4,w263,w225,w20],[w46,w4,w20,w264,w45],[w46,w3,w20,w265,w45],[w74,w49,w3,w4,w20],[w48,w46,w58,w4,w2],[w46,w4,w266,w2,w20],[w46,w71,w266,w2,w20],[w46,w4,w267,w20,w113],[w46,w268,w2,w20,w113],[w46,w3,w185,w20,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_16 : LevelN true s16_T 4 s16_d_4_16 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 0 []) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_17 : List (List Nat) := [[w46,w84,w269,w2,w20],[w270,w3,w4,w2,w20],[w3,w271,w4,w2,w20],[w272,w90,w3,w4,w20],[w272,w94,w3,w4,w20],[w94,w3,w68,w2,w255],[w273,w94,w3,w4,w2],[w129,w3,w271,w4,w2],[w94,w3,w271,w4,w2],[w46,w67,w68,w20,w45],[w16,w66,w3,w68,w20],[w46,w3,w274,w20,w38],[w46,w143,w2,w20,w253],[w46,w4,w274,w20,w253],[w275,w46,w4,w20,w253],[w46,w3,w143,w274,w20],[w3,w98,w4,w59,w20],[w3,w52,w4,w2,w20],[w94,w4,w59,w276,w20],[w94,w67,w4,w59,w20],[w94,w3,w4,w59,w255],[w94,w58,w4,w59,w20],[w46,w67,w4,w20,w136],[w46,w3,w277,w20,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_17 : LevelN true s16_T 4 s16_d_4_17 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 4 [465198251935]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_18 : List (List Nat) := [[w278,w46,w3,w4,w20],[w279,w94,w3,w4,w2],[w94,w3,w280,w120,w2],[w279,w94,w3,w120,w2],[w46,w120,w266,w2,w20],[w46,w3,w143,w185,w20],[w37,w46,w4,w281,w20],[w175,w49,w3,w4,w20],[w254,w46,w3,w4,w20],[w46,w282,w4,w142,w20],[w46,w3,w283,w142,w20],[w46,w284,w3,w4,w20],[w46,w67,w4,w142,w20],[w46,w4,w225,w142,w20],[w46,w3,w142,w222,w20],[w46,w2,w285,w20,w38],[w46,w4,w285,w20,w45],[w46,w66,w67,w4,w20],[w286,w46,w4,w20,w45],[w48,w49,w3,w4,w2],[w286,w46,w4,w287,w20],[w288,w84,w4,w2,w57],[w3,w230,w20,w255,w57],[w16,w3,w230,w112,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_18 : LevelN true s16_T 4 s16_d_4_18 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 3 [17432838047]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_19 : List (List Nat) := [[w228,w3,w2,w20,w289],[w16,w228,w2,w20,w113],[w3,w20,w289,w45,w256],[w228,w2,w20,w113,w38],[w69,w3,w4,w2,w20],[w290,w3,w4,w2,w57],[w228,w4,w2,w291,w113],[w228,w292,w4,w2,w113],[w293,w3,w2,w20,w121],[w293,w294,w3,w4,w20],[w228,w2,w20,w113,w121],[w228,w4,w20,w113,w72],[w294,w228,w4,w20,w113],[w295,w4,w2,w20,w113],[w296,w4,w225,w20,w45],[w296,w3,w222,w20,w45],[w3,w222,w20,w45,w297],[w223,w296,w3,w4,w20],[w223,w3,w4,w20,w297],[w223,w3,w4,w298,w20],[w223,w299,w3,w4,w20],[w296,w86,w4,w20,w45],[w300,w4,w20,w113,w45],[w3,w301,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_19 : LevelN true s16_T 4 s16_d_4_19 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 2 [266091]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_20 : List (List Nat) := [[w199,w161,w4,w2,w20],[w48,w96,w3,w4,w2],[w302,w58,w4,w2,w60],[w48,w302,w58,w4,w2],[w58,w4,w59,w20,w206],[w303,w58,w4,w20,w57],[w48,w96,w58,w4,w2],[w58,w4,w20,w72,w70],[w48,w58,w4,w2,w112],[w58,w4,w20,w62,w70],[w48,w58,w4,w2,w60],[w58,w2,w60,w61,w70],[w240,w58,w2,w60,w70],[w58,w4,w60,w62,w70],[w94,w58,w304,w2,w20],[w305,w58,w4,w2,w20],[w74,w306,w4,w112,w20],[w305,w306,w4,w2,w20],[w164,w4,w2,w20,w206],[w199,w4,w2,w20,w206],[w303,w3,w4,w20,w188],[w181,w4,w2,w20,w206],[w3,w4,w20,w206,w62],[w167,w3,w4,w20,w206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_20 : LevelN true s16_T 4 s16_d_4_20 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 4 [15424262891324373519]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_21 : List (List Nat) := [[w223,w307,w3,w4,w20],[w199,w207,w71,w2,w20],[w199,w207,w243,w2,w20],[w3,w308,w243,w2,w20],[w309,w199,w207,w4,w20],[w303,w199,w207,w4,w20],[w310,w3,w71,w2,w20],[w311,w199,w71,w2,w20],[w3,w71,w2,w20,w312],[w257,w3,w230,w20,w57],[w3,w71,w230,w112,w20],[w3,w71,w2,w112,w231],[w3,w313,w71,w2,w112],[w257,w3,w20,w261,w57],[w3,w71,w112,w20,w261],[w309,w3,w199,w71,w20],[w303,w3,w199,w71,w20],[w314,w4,w2,w20,w57],[w181,w199,w4,w2,w20],[w181,w4,w315,w20,w57],[w181,w4,w2,w20,w113],[w164,w2,w20,w113,w121],[w316,w3,w2,w20,w121],[w162,w164,w2,w20,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_21 : LevelN true s16_T 4 s16_d_4_21 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 2 [307743]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_22 : List (List Nat) := [[w316,w162,w3,w2,w20],[w164,w4,w20,w113,w72],[w316,w3,w4,w20,w72],[w317,w55,w4,w20,w57],[w294,w164,w4,w20,w113],[w316,w294,w3,w4,w20],[w318,w3,w4,w20,w57],[w162,w294,w164,w3,w20],[w319,w55,w4,w72,w57],[w77,w55,w4,w72,w57],[w55,w4,w20,w72,w99],[w55,w4,w20,w72,w123],[w3,w4,w20,w320,w72],[w321,w294,w3,w4,w20],[w48,w55,w4,w2,w112],[w305,w55,w4,w2,w20],[w74,w322,w4,w112,w20],[w305,w322,w4,w2,w20],[w323,w55,w112,w20,w57],[w294,w319,w4,w174,w57],[w294,w48,w55,w4,w112],[w294,w305,w55,w4,w20],[w294,w322,w20,w56,w57],[w322,w4,w112,w20,w320]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_22 : LevelN true s16_T 4 s16_d_4_22 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 10 [6980549795729432395,16505129000910976767,3407727]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_23 : List (List Nat) := [[w294,w305,w322,w4,w20],[w324,w3,w4,w2,w20],[w305,w325,w4,w2,w20],[w305,w326,w4,w2,w20],[w327,w3,w4,w20,w57],[w328,w3,w4,w20,w57],[w329,w3,w199,w4,w20],[w90,w3,w269,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_23 : LevelN true s16_T 4 s16_d_4_23 := levelStep_fast (nl := 16) (nx := s16_x_3) (decHints s16_P 0 []) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_4 : List (List Nat) := ((((s16_d_4_0 ++ (s16_d_4_1 ++ s16_d_4_2)) ++ (s16_d_4_3 ++ (s16_d_4_4 ++ s16_d_4_5))) ++ ((s16_d_4_6 ++ (s16_d_4_7 ++ s16_d_4_8)) ++ (s16_d_4_9 ++ (s16_d_4_10 ++ s16_d_4_11)))) ++ (((s16_d_4_12 ++ (s16_d_4_13 ++ s16_d_4_14)) ++ (s16_d_4_15 ++ (s16_d_4_16 ++ s16_d_4_17))) ++ ((s16_d_4_18 ++ (s16_d_4_19 ++ s16_d_4_20)) ++ (s16_d_4_21 ++ (s16_d_4_22 ++ s16_d_4_23)))))
set_option maxRecDepth 16384 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_4_0 (LevelN_append s16_l_4_1 s16_l_4_2)) (LevelN_append s16_l_4_3 (LevelN_append s16_l_4_4 s16_l_4_5))) (LevelN_append (LevelN_append s16_l_4_6 (LevelN_append s16_l_4_7 s16_l_4_8)) (LevelN_append s16_l_4_9 (LevelN_append s16_l_4_10 s16_l_4_11)))) (LevelN_append (LevelN_append (LevelN_append s16_l_4_12 (LevelN_append s16_l_4_13 s16_l_4_14)) (LevelN_append s16_l_4_15 (LevelN_append s16_l_4_16 s16_l_4_17))) (LevelN_append (LevelN_append s16_l_4_18 (LevelN_append s16_l_4_19 s16_l_4_20)) (LevelN_append s16_l_4_21 (LevelN_append s16_l_4_22 s16_l_4_23)))))
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 560 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w3,w330,w1,w20,w45,w57],[w3,w4,w331,w45,w57],[w332,w3,w4,w2,w20,w333],[w3,w4,w5,w20,w195,w57],[w3,w4,w241,w5,w20,w57],[w334,w3,w4,w5,w112,w20],[w3,w4,w5,w20,w335,w57],[w3,w4,w336,w5,w20,w57],[w337,w3,w4,w5,w112,w20],[w3,w4,w112,w20,w338,w57],[w3,w4,w20,w338,w57],[w339,w3,w4,w112,w20,w57],[w239,w3,w4,w5,w112,w20],[w3,w4,w20,w340,w57],[w3,w4,w2,w20,w341,w57],[w3,w4,w342,w2,w20,w57],[w3,w4,w20,w343,w72,w57],[w3,w4,w20,w343,w344,w57],[w3,w4,w345,w2,w20,w57],[w346,w3,w4,w2,w112,w20],[w3,w4,w347,w2,w20,w57],[w3,w4,w2,w348,w20,w57],[w334,w3,w4,w2,w20,w349],[w3,w4,w20,w349,w72,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 33 [4370643059418503731,6133394158161967645,14238656266]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w294,w3,w4,w20,w349,w57],[w239,w3,w4,w2,w20,w349],[w3,w4,w20,w349,w338,w57],[w350,w3,w4,w20,w349,w57],[w351,w3,w4,w2,w20,w349],[w3,w4,w352,w20,w57],[w353,w3,w4,w112,w20,w57],[w3,w4,w20,w354,w72,w57],[w74,w3,w4,w20,w354,w57],[w3,w4,w2,w20,w355,w356],[w357,w358,w3,w4,w2,w20],[w124,w3,w4,w2,w20,w359],[w360,w3,w4,w2,w20,w359],[w3,w4,w2,w20,w75,w123],[w361,w3,w4,w2,w112,w20],[w74,w14,w3,w4,w112,w20],[w305,w14,w3,w4,w2,w20],[w239,w362,w3,w4,w2,w20],[w30,w4,w31,w15,w20,w57],[w30,w4,w2,w20,w150,w57],[w30,w4,w15,w20,w45,w57],[w77,w30,w4,w2,w20,w57],[w94,w4,w2,w15,w20,w57],[w363,w4,w15,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 35 [11869812090637780235,13041104332375399985,1951169416581431057,91105636927]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w363,w4,w2,w15,w20,w123],[w124,w363,w4,w2,w15,w20],[w363,w94,w4,w2,w15,w20],[w363,w4,w15,w20,w45],[w106,w363,w4,w15,w20],[w364,w4,w15,w20,w57],[w196,w4,w15,w20,w57],[w104,w4,w2,w20,w57],[w77,w18,w4,w2,w112,w57],[w77,w239,w18,w4,w2,w57],[w18,w2,w15,w20,w121,w57],[w365,w4,w2,w15,w20,w57],[w78,w4,w2,w15,w20,w57],[w82,w30,w4,w15,w20,w57],[w77,w30,w4,w2,w39,w57],[w46,w4,w59,w15,w20,w39],[w46,w116,w4,w15,w20,w39],[w46,w86,w4,w2,w20,w39],[w46,w4,w2,w15,w138,w39],[w46,w94,w4,w2,w15,w39],[w46,w199,w4,w2,w15,w20],[w46,w4,w15,w20,w39,w45],[w106,w46,w4,w15,w20,w39],[w46,w4,w215,w15,w20,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 48 [7071185852350751587,18074899013292856078,16641710510838847684,1085802877948279572,13850]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w82,w46,w4,w15,w20,w39],[w82,w46,w4,w15,w20],[w46,w4,w2,w22,w20,w39],[w23,w46,w4,w2,w20,w39],[w46,w4,w2,w225,w20,w39],[w3,w4,w22,w39,w45,w57],[w77,w82,w3,w4,w39,w57],[w77,w82,w3,w4,w20,w57],[w3,w2,w47,w20,w39,w57],[w3,w4,w2,w22,w204,w57],[w147,w3,w4,w2,w22,w57],[w366,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w83,w39],[w77,w3,w4,w2,w204,w57],[w147,w77,w3,w4,w2,w57],[w3,w120,w2,w20,w39,w57],[w3,w4,w2,w91,w39,w57],[w3,w4,w2,w367,w39,w57],[w3,w4,w2,w20,w368,w57],[w3,w4,w2,w369,w20,w57],[w84,w4,w2,w15,w20,w57],[w30,w4,w31,w15,w20,w63],[w30,w46,w4,w31,w15,w20],[w46,w4,w31,w15,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 47 [2262579639914475647,17994167456712584983,17652411087338283001,7210075286354836032,7138524413579103731,14]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w30,w370,w4,w15,w20,w63],[w30,w46,w370,w4,w15,w20],[w30,w4,w2,w20,w150,w63],[w30,w46,w4,w2,w20,w150],[w30,w58,w4,w2,w20,w63],[w30,w46,w58,w4,w2,w20],[w30,w96,w3,w4,w2,w20],[w90,w4,w2,w15,w20,w63],[w77,w90,w3,w4,w2,w57],[w77,w3,w371,w4,w2,w57],[w89,w30,w4,w15,w20,w57],[w77,w30,w4,w2,w57,w63],[w372,w30,w4,w2,w20,w63],[w30,w4,w2,w15,w60,w57],[w84,w4,w2,w15,w20,w63],[w30,w4,w15,w20,w45,w63],[w106,w30,w4,w15,w20,w63],[w30,w4,w373,w15,w20,w63],[w89,w30,w4,w15,w20,w63],[w77,w30,w4,w2,w20,w63],[w77,w30,w4,w2,w63],[w30,w4,w2,w374,w20,w63],[w30,w4,w2,w15,w60,w63],[w107,w30,w4,w2,w15,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 40 [5705603815823073503,15344398341396751613,9153219069355294287,3508256772052611937,1728906679710443062,7449095400544]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w30,w4,w59,w15,w20,w57],[w30,w94,w4,w2,w15,w57],[w46,w164,w4,w2,w15,w20],[w30,w46,w4,w59,w15,w20],[w30,w46,w116,w4,w15,w20],[w30,w46,w86,w4,w2,w20],[w30,w46,w4,w2,w15,w138],[w30,w46,w94,w4,w2,w15],[w30,w46,w4,w15,w20,w45],[w106,w30,w46,w4,w15,w20],[w77,w30,w46,w4,w2,w20],[w30,w3,w4,w2,w20,w83],[w181,w3,w4,w2,w20,w57],[w30,w3,w120,w2,w20,w57],[w30,w3,w4,w2,w91,w57],[w375,w30,w4,w15,w20,w57],[w30,w4,w376,w15,w20,w57],[w30,w4,w2,w377,w20,w57],[w58,w4,w31,w15,w20,w57],[w90,w4,w31,w15,w20,w57],[w371,w4,w31,w15,w20,w57],[w30,w4,w31,w22,w15,w57],[w77,w30,w4,w31,w15,w57],[w30,w378,w4,w15,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 36 [8133249106715108232,16084072743235962473,16094250946611133040,160788011888]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w30,w4,w2,w22,w150,w57],[w77,w30,w4,w2,w150,w57],[w82,w30,w4,w2,w20,w57],[w82,w30,w4,w20,w150,w57],[w30,w4,w2,w15,w20,w70],[w30,w96,w4,w2,w15,w20],[w30,w58,w4,w2,w20,w70],[w30,w96,w58,w4,w2,w20],[w30,w143,w2,w15,w20,w57],[w30,w4,w281,w15,w20,w57],[w30,w4,w2,w20,w174,w57],[w90,w4,w2,w15,w20,w379],[w90,w4,w2,w15,w20,w256],[w90,w4,w15,w20,w45,w57],[w90,w4,w2,w22,w15,w57],[w77,w90,w4,w2,w15,w57],[w90,w4,w2,w15,w20,w99],[w90,w4,w2,w15,w20,w123],[w30,w4,w380,w15,w20,w57],[w30,w4,w2,w381,w20,w57],[w371,w4,w15,w20,w45,w57],[w371,w4,w2,w22,w15,w57],[w77,w371,w4,w2,w15,w57],[w124,w371,w4,w2,w15,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 21 [9622519408448464539,17738268743577661663,179953216387198932]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w77,w30,w4,w2,w382,w57],[w30,w4,w2,w15,w331,w57],[w332,w30,w4,w2,w15,w57],[w30,w4,w15,w38,w45,w57],[w155,w30,w4,w15,w20,w57],[w77,w30,w4,w2,w38,w57],[w30,w4,w383,w15,w20,w57],[w30,w384,w4,w2,w20,w57],[w41,w30,w4,w15,w45,w57],[w77,w41,w30,w4,w2,w57],[w385,w4,w2,w15,w20,w57],[w386,w4,w2,w15,w20,w57],[w97,w30,w4,w15,w20,w57],[w30,w4,w2,w387,w20,w57],[w388,w30,w4,w2,w20,w57],[w30,w4,w119,w15,w20,w57],[w77,w30,w4,w2,w45,w57],[w30,w196,w4,w15,w20,w57],[w196,w4,w15,w20,w45,w57],[w30,w4,w22,w15,w45,w57],[w77,w30,w4,w15,w45,w57],[w30,w364,w4,w15,w20,w57],[w30,w4,w152,w15,w20,w57],[w77,w27,w30,w4,w2,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 17 [1733317164447124262,1601045018415331403,1573]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w389,w4,w2,w15,w20,w57],[w390,w4,w2,w15,w20,w57],[w30,w71,w2,w15,w20,w57],[w30,w2,w15,w47,w20,w57],[w30,w4,w2,w15,w20,w105],[w30,w4,w2,w15,w20,w83],[w77,w30,w4,w2,w57,w99],[w77,w104,w4,w2,w20,w57],[w30,w104,w4,w2,w20,w57],[w77,w30,w4,w2,w20,w105],[w77,w30,w4,w2,w20,w83],[w77,w30,w4,w2,w57,w123],[w124,w77,w30,w4,w2,w57],[w103,w4,w2,w15,w20,w57],[w30,w4,w2,w15,w51,w57],[w48,w30,w4,w2,w15,w57],[w391,w4,w2,w15,w20,w57],[w181,w4,w2,w15,w20,w57],[w30,w120,w2,w15,w20,w57],[w30,w4,w2,w15,w91,w57],[w30,w4,w2,w367,w15,w57],[w30,w2,w15,w20,w121,w57],[w30,w4,w15,w20,w72,w57],[w392,w30,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 27 [12614129011470650197,16098132216116122098,14492404858970043776,1841176868222662]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_9 : List (List Nat) := [[w30,w4,w263,w15,w20,w57],[w30,w4,w2,w393,w20,w57],[w394,w4,w395,w15,w20,w57],[w394,w396,w4,w15,w20,w57],[w394,w4,w15,w20,w45,w57],[w106,w394,w4,w15,w20,w57],[w46,w4,w59,w15,w20],[w46,w4,w2,w15,w20,w138],[w46,w94,w4,w2,w15,w20],[w46,w4,w15,w20,w45],[w46,w116,w4,w15,w20,w63],[w94,w4,w2,w15,w20,w63],[w106,w46,w4,w15,w20,w63],[w89,w46,w4,w15,w20],[w77,w46,w4,w2,w20,w63],[w46,w4,w2,w15,w60,w20],[w107,w46,w4,w2,w15,w20],[w3,w4,w15,w20,w92,w57],[w106,w3,w4,w15,w60,w57],[w106,w107,w3,w4,w15,w57],[w3,w4,w15,w20,w108,w57],[w89,w3,w4,w15,w112,w20],[w3,w4,w2,w20,w93,w57],[w77,w3,w4,w2,w112,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_9 : LevelN true s16_T 5 s16_d_5_9 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 99 [4049037486607951414,7071530155673600758,3429506446592991510,2536196276290610645,15345527975020938258,18324935991069606111,1095243526409690210,8138486230097400247,385949591607353841,255217]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_10 : List (List Nat) := [[w77,w239,w3,w4,w2,w63],[w77,w3,w4,w2,w60,w57],[w77,w107,w3,w4,w2,w57],[w3,w4,w2,w20,w91,w63],[w372,w3,w4,w2,w60,w20],[w3,w2,w15,w20,w121,w63],[w3,w4,w15,w20,w92,w63],[w3,w4,w15,w20,w92],[w106,w3,w4,w15,w60,w63],[w106,w107,w3,w4,w15,w63],[w3,w4,w15,w20,w108,w63],[w89,w3,w4,w15,w60,w20],[w3,w4,w2,w20,w93,w63],[w3,w4,w2,w20,w93],[w77,w3,w4,w2,w60,w63],[w77,w107,w3,w4,w2,w63],[w3,w2,w15,w20,w61,w63],[w53,w3,w4,w15,w20,w57],[w77,w3,w4,w59,w20,w57],[w3,w4,w59,w15,w112,w20],[w66,w3,w4,w15,w20,w57],[w49,w3,w4,w15,w20,w57],[w46,w3,w4,w2,w22,w112],[w239,w46,w3,w4,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_10 : LevelN true s16_T 5 s16_d_5_10 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 79 [4680378432380213236,1973241946137084991,15922491834242036198,1973053510698733046,12731628826407147279,16068859286414364145,5712471056996745616,9804830616783643390,3414064915213204208,7319779429]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_11 : List (List Nat) := [[w77,w46,w3,w4,w2,w112],[w77,w239,w46,w3,w4,w2],[w46,w4,w2,w15,w20,w113],[w46,w3,w2,w15,w20,w121],[w46,w84,w4,w2,w15,w20],[w90,w3,w4,w59,w15,w20],[w94,w3,w4,w59,w15,w20],[w53,w46,w3,w4,w15,w20],[w77,w46,w3,w4,w59,w20],[w46,w3,w4,w15,w20,w139],[w46,w116,w3,w4,w20,w150],[w46,w3,w4,w2,w20,w397],[w135,w46,w3,w4,w2,w20],[w46,w3,w86,w4,w20,w45],[w46,w3,w143,w2,w15,w20],[w90,w46,w3,w4,w2,w22],[w77,w90,w46,w3,w4,w2],[w147,w46,w3,w4,w2,w22],[w147,w77,w46,w3,w4,w2],[w46,w66,w3,w4,w15,w20],[w46,w3,w4,w22,w20,w45],[w46,w49,w3,w4,w15,w20],[w49,w3,w4,w15,w20],[w106,w23,w46,w3,w4,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_11 : LevelN true s16_T 5 s16_d_5_11 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 66 [12625189833639440155,6553215760333813748,222394876463484406,12947999621668998648,16133287186751834871,18406083127337400208,16096237779324737805,17358703608272948112,12181663170029287072]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_12 : List (List Nat) := [[w46,w3,w4,w2,w20,w398],[w46,w3,w2,w47,w20],[w46,w54,w3,w4,w2,w20],[w54,w3,w4,w2,w20],[w94,w4,w59,w15,w20,w57],[w46,w50,w4,w15,w20,w57],[w46,w4,w15,w20,w139,w57],[w46,w116,w4,w15,w20,w99],[w46,w116,w4,w15,w20,w123],[w124,w46,w116,w4,w15,w20],[w94,w4,w142,w15,w20,w57],[w399,w94,w4,w15,w20,w57],[w94,w4,w2,w15,w20,w123],[w94,w4,w2,w15,w20,w256],[w400,w94,w4,w2,w15,w20],[w94,w4,w15,w20,w45,w57],[w106,w94,w4,w15,w20,w57],[w94,w4,w2,w15,w20,w401],[w334,w94,w4,w2,w15,w20],[w94,w4,w2,w15,w20,w99],[w372,w94,w4,w2,w15,w20],[w239,w94,w4,w2,w15,w20],[w137,w4,w2,w15,w20,w57],[w46,w4,w2,w149,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_12 : LevelN true s16_T 5 s16_d_5_12 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 58 [10439175846112950084,4043776931246906217,9159355032989988232,12832502941527005172,4047062562121584122,7373413896275456223,1332894169680150751,1212]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_13 : List (List Nat) := [[w97,w46,w4,w15,w20],[w46,w4,w2,w15,w402,w20],[w118,w46,w4,w2,w15,w20],[w46,w4,w119,w15,w20],[w46,w4,w2,w15,w20,w403],[w46,w404,w4,w2,w15,w20],[w400,w46,w4,w15,w20,w45],[w46,w66,w4,w15,w20,w57],[w46,w4,w15,w112,w20,w45],[w239,w46,w4,w15,w20,w45],[w49,w4,w15,w20,w57],[w46,w4,w152,w15,w20,w57],[w106,w46,w4,w15,w20,w99],[w106,w46,w4,w15,w20,w123],[w124,w106,w46,w4,w15,w20],[w46,w71,w2,w15,w20],[w46,w4,w2,w15,w20,w195],[w46,w4,w241,w2,w15,w20],[w46,w2,w15,w47,w20,w57],[w46,w4,w2,w22,w15,w112],[w239,w46,w4,w2,w22,w15],[w54,w4,w2,w15,w20,w57],[w77,w46,w4,w2,w20,w99],[w77,w46,w4,w2,w15,w112]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_13 : LevelN true s16_T 5 s16_d_5_13 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 109 [1005502404636127458,7174165775503122375,2495239961075201571,3521589935585374482,6139368309689814517,7385736816932447880,17897965154304319368,16102611875222576999,17903699917963720864,8819001794156313101,3652288292938928611,57011630678239]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_14 : List (List Nat) := [[w77,w239,w46,w4,w2,w15],[w46,w4,w2,w15,w51,w20],[w46,w4,w2,w15,w51],[w48,w46,w4,w2,w15,w20],[w48,w46,w4,w2,w15],[w46,w4,w2,w15,w20,w405],[w46,w4,w2,w15,w406,w20],[w46,w120,w2,w15,w20],[w46,w4,w2,w15,w20,w91],[w46,w4,w2,w367,w15,w20],[w46,w2,w15,w20,w121],[w46,w4,w15,w20,w72],[w46,w4,w2,w20,w174],[w46,w407,w4,w2,w15,w20],[w46,w408,w4,w2,w15,w20],[w46,w4,w263,w15,w20],[w46,w4,w2,w409,w20],[w46,w4,w68,w59,w15,w20],[w90,w4,w68,w2,w15,w20],[w94,w4,w68,w2,w15,w20],[w128,w46,w4,w15,w20],[w46,w4,w410,w2,w15,w20],[w129,w46,w4,w2,w15,w20],[w46,w4,w68,w15,w20,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_14 : LevelN true s16_T 5 s16_d_5_14 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 158 [11592045741298818099,13164957455131901758,3390701105686646262,17524336515161841464,3998971007764208503,8310001080217842099,16395125227349478967,13292014224678270593,2477968378553830903,9455382748759929139,2616469196887011811,2171641078980423954,12745101160770899448,16102393697990282788,3907149874800489136,3868837428590491174]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_15 : List (List Nat) := [[w46,w4,w131,w15,w20],[w46,w4,w2,w15,w20,w132],[w46,w4,w133,w2,w15,w20],[w411,w94,w4,w2,w15,w20],[w411,w46,w4,w15,w20,w45],[w94,w4,w2,w59,w15,w20],[w46,w86,w4,w59,w15,w20],[w86,w4,w59,w15,w20],[w90,w4,w59,w15,w20],[w46,w4,w59,w15,w20,w138],[w46,w94,w4,w59,w15,w20],[w94,w4,w59,w15,w20],[w10,w46,w4,w59,w15,w20],[w46,w4,w59,w15,w20,w38],[w41,w46,w4,w59,w15,w20],[w46,w4,w15,w20,w136],[w53,w46,w4,w15,w20],[w46,w4,w59,w22,w15,w20],[w77,w46,w4,w59,w15,w20],[w46,w116,w4,w15,w20,w138],[w46,w116,w94,w4,w15,w20],[w46,w50,w4,w15,w20],[w46,w4,w15,w20,w139],[w46,w116,w4,w15,w20,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_15 : LevelN true s16_T 5 s16_d_5_15 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 159 [1005009776481204323,12967262665652265851,12744967802796576248,4094025181979418217,17909523268415927142,9524941658807799618,10052139319952947299,9442937879437305958,1117798850138964518,9815614226438255615,1004558024358135435,1583348861865041676,4567046009483395949,7142501159387767542,17753795326012104223,18239468599655908999,17574772099987403745,44045]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_16 : List (List Nat) := [[w23,w46,w116,w4,w15,w20],[w46,w4,w2,w15,w20,w397],[w135,w46,w4,w2,w15,w20],[w46,w86,w4,w15,w20,w45],[w46,w86,w4,w2,w20,w150],[w23,w46,w86,w4,w2,w20],[w46,w86,w4,w2,w20,w138],[w46,w94,w86,w4,w2,w20],[w46,w86,w4,w2,w20,w397],[w135,w46,w86,w4,w2,w20],[w46,w86,w4,w20,w45],[w46,w143,w2,w15,w20],[w46,w4,w281,w15,w20],[w90,w4,w2,w15,w20,w138],[w90,w46,w4,w15,w20,w45],[w90,w46,w4,w2,w22,w15],[w77,w90,w46,w4,w2,w15],[w94,w4,w2,w15,w20,w138],[w46,w4,w15,w20,w138,w45],[w106,w46,w4,w15,w20,w138],[w46,w4,w15,w20,w138,w136],[w412,w46,w4,w15,w20,w138],[w46,w4,w146,w15,w20],[w147,w94,w4,w2,w15,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_16 : LevelN true s16_T 5 s16_d_5_16 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 94 [7365134284488425695,17744730222686725005,13266627554047112737,3680048058862407159,15856610305480275505,3390716905445176108,17377972863462346233,17816067510978064243,4404306090664093850,3711829356902742115,1292761471]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_17 : List (List Nat) := [[w147,w46,w4,w15,w20,w45],[w147,w46,w4,w2,w22,w15],[w147,w77,w46,w4,w2,w15],[w46,w94,w4,w142,w15,w20],[w46,w4,w142,w15,w20],[w399,w46,w94,w4,w15,w20],[w46,w94,w4,w15,w20,w45],[w106,w46,w94,w4,w15,w20],[w46,w413,w4,w2,w15,w20],[w77,w46,w4,w2,w382,w20],[w46,w4,w2,w15,w331,w20],[w332,w46,w4,w2,w15,w20],[w46,w414,w4,w2,w15,w20],[w46,w4,w2,w15,w20,w415],[w46,w4,w416,w2,w15,w20],[w10,w46,w4,w15,w20,w45],[w10,w46,w4,w2,w20,w150],[w46,w137,w4,w2,w15,w20],[w46,w4,w15,w20,w38,w45],[w155,w46,w4,w15,w20],[w46,w4,w2,w149,w20],[w417,w46,w4,w2,w20],[w46,w418,w4,w2,w15,w20],[w46,w4,w383,w15,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_17 : LevelN true s16_T 5 s16_d_5_17 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 111 [7439715897956841651,6873356295130526195,2757200161880358704,12624212243227880916,2531916078409524874,2021540933684055090,1306919250276009782,17082468291399762465,8582794600183116870,425489865762]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_18 : List (List Nat) := [[w41,w46,w4,w15,w20,w45],[w46,w66,w4,w2,w15,w20],[w419,w46,w4,w15,w20,w45],[w46,w66,w4,w15,w20,w45],[w46,w66,w4,w15,w20],[w420,w46,w4,w15,w20,w45],[w46,w4,w22,w15,w20,w45],[w46,w4,w22,w15,w45],[w77,w46,w4,w15,w20,w45],[w77,w46,w4,w15,w45],[w46,w49,w4,w15,w20],[w49,w4,w15,w20],[w46,w4,w152,w15,w20],[w106,w46,w4,w15,w20,w150],[w106,w23,w46,w4,w15,w20],[w46,w236,w4,w2,w15,w20],[w46,w4,w2,w15,w20,w398],[w46,w2,w15,w47,w20],[w46,w4,w2,w22,w20,w150],[w46,w421,w4,w2,w15,w20],[w46,w54,w4,w2,w15,w20],[w54,w4,w2,w15,w20],[w77,w23,w46,w4,w2,w20],[w46,w422,w4,w2,w15,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_18 : LevelN true s16_T 5 s16_d_5_18 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 160 [12618579415722582908,3228278888050332153,10053146036339108783,7365183518334662166,2271650943819809224,17878314387909926784,17923497452559136384,1088887006130456069,17081584386877383112,17370637458536278118,12619034340516887821,7016384345987590139,17436748553140627063,2734870537593680374,16120624095301537270,4568480666518155472,4824376098664]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_19 : List (List Nat) := [[w3,w4,w2,w249,w20,w83],[w3,w4,w2,w382,w20,w83],[w3,w4,w2,w15,w20,w333],[w3,w4,w423,w20,w45,w57],[w37,w4,w287,w15,w20,w57],[w37,w4,w15,w20,w45,w57],[w37,w4,w2,w20,w150,w57],[w77,w37,w4,w2,w20,w57],[w37,w4,w2,w424,w20,w57],[w372,w37,w4,w2,w20,w57],[w3,w4,w149,w20,w45,w57],[w77,w155,w3,w4,w20,w57],[w3,w4,w2,w20,w83,w38],[w3,w4,w2,w425,w20,w57],[w41,w3,w4,w2,w20,w83],[w426,w3,w4,w2,w20,w57],[w292,w4,w2,w15,w20,w57],[w228,w4,w2,w15,w112,w20],[w97,w3,w4,w15,w112,w20],[w3,w4,w2,w20,w427,w57],[w77,w3,w4,w2,w112,w256],[w77,w3,w4,w2,w402,w57],[w77,w118,w3,w4,w2,w57],[w3,w4,w2,w20,w101,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_19 : LevelN true s16_T 5 s16_d_5_19 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 33 [5453527868805960232,13093406005484545311,125098993195135317,1733311777774547973,10]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_20 : List (List Nat) := [[w388,w3,w4,w2,w112,w20],[w156,w4,w2,w15,w20,w57],[w77,w3,w4,w119,w20,w57],[w3,w4,w119,w15,w112,w20],[w295,w4,w2,w15,w20,w57],[w400,w3,w4,w2,w22,w112],[w77,w400,w3,w4,w2,w112],[w400,w199,w4,w2,w15,w20],[w77,w366,w4,w2,w20,w57],[w3,w4,w2,w20,w83,w45],[w296,w4,w15,w20,w45],[w3,w15,w47,w20,w45,w57],[w115,w3,w4,w15,w20,w57],[w3,w47,w20,w45,w57],[w115,w3,w4,w20,w45,w57],[w115,w3,w4,w20,w57],[w3,w4,w15,w20,w83,w45],[w3,w15,w20,w121,w45,w57],[w392,w3,w4,w20,w45,w57],[w122,w3,w4,w15,w20,w57],[w84,w4,w15,w20,w45,w57],[w3,w4,w152,w20,w150,w57],[w372,w3,w4,w152,w20,w57],[w3,w4,w15,w20,w125,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_20 : LevelN true s16_T 5 s16_d_5_20 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 61 [9719013207189806928,4282375648881074399,4039155337668993899,16076610556876920525,18121937282429528464,6489113567777840923,11515949556038179161,108482517893562]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_21 : List (List Nat) := [[w106,w3,w4,w15,w51,w57],[w106,w48,w3,w4,w15,w57],[w428,w3,w4,w15,w20,w57],[w106,w3,w4,w20,w174,w57],[w106,w164,w4,w15,w20,w57],[w106,w429,w3,w4,w20,w57],[w106,w199,w4,w15,w20,w57],[w106,w84,w4,w15,w20,w57],[w27,w3,w4,w2,w20,w83],[w77,w3,w4,w2,w112,w401],[w77,w3,w4,w2,w430,w57],[w77,w431,w3,w4,w2,w57],[w207,w4,w2,w15,w112,w20],[w3,w71,w2,w22,w20,w57],[w77,w3,w71,w2,w20,w57],[w3,w71,w2,w15,w112,w20],[w334,w3,w4,w2,w22,w112],[w77,w334,w3,w4,w2,w112],[w3,w2,w47,w20,w150,w57],[w372,w3,w2,w47,w20,w57],[w77,w3,w4,w2,w112,w57],[w77,w239,w3,w4,w2,w57],[w153,w3,w4,w2,w20,w57],[w153,w3,w4,w2,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_21 : LevelN true s16_T 5 s16_d_5_21 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 46 [3907298743807083251,13155564315733616043,17324023465102065602,10236112678956169379,4662558411164630811,1720972303]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_22 : List (List Nat) := [[w3,w120,w2,w22,w20,w57],[w3,w4,w2,w20,w158,w57],[w372,w3,w4,w2,w22,w112],[w84,w4,w2,w22,w15,w57],[w3,w28,w47,w20,w57],[w3,w4,w2,w22,w113,w57],[w3,w4,w2,w20,w83,w150],[w82,w432,w3,w4,w20,w57],[w3,w2,w20,w121,w150,w57],[w433,w3,w4,w2,w20,w57],[w84,w4,w2,w20,w150,w57],[w3,w4,w2,w20,w83,w99],[w3,w2,w15,w20,w83,w159],[w434,w3,w2,w15,w20,w83],[w3,w4,w15,w20,w83,w160],[w23,w3,w4,w2,w20,w83],[w77,w3,w4,w2,w112,w99],[w77,w3,w4,w2,w51,w57],[w77,w48,w3,w4,w2,w57],[w77,w3,w120,w2,w20,w57],[w77,w372,w3,w4,w2,w112],[w77,w84,w4,w2,w15,w57],[w58,w4,w2,w20,w105],[w58,w4,w2,w20,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_22 : LevelN true s16_T 5 s16_d_5_22 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 63 [13092732541696998443,1007364715252342592,12617848820531990462,16203784612500339188,12663574528281598716,13736224939570403010,1004437484348589760,7810995470089526254,1625843308]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_23 : List (List Nat) := [[w77,w58,w4,w2,w112,w57],[w77,w239,w58,w4,w2,w57],[w3,w4,w435,w2,w20,w83],[w3,w4,w2,w20,w83,w105],[w77,w3,w4,w2,w112,w105],[w77,w239,w3,w4,w2,w105],[w77,w48,w3,w4,w2,w105],[w77,w3,w2,w20,w159,w57],[w77,w3,w4,w20,w160,w57],[w77,w3,w4,w2,w112,w83],[w77,w239,w3,w4,w2,w83],[w77,w3,w2,w20,w83,w159],[w434,w77,w3,w2,w20,w83],[w77,w3,w4,w20,w83,w160],[w436,w77,w3,w4,w2,w83],[w77,w3,w2,w20,w121,w57],[w77,w3,w4,w20,w72,w57],[w77,w239,w3,w4,w2,w112],[w77,w3,w4,w2,w113,w57],[w77,w3,w2,w112,w121,w57],[w162,w77,w3,w2,w112,w57],[w77,w3,w4,w112,w72,w57],[w77,w3,w4,w72,w57],[w294,w77,w3,w4,w112,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_23 : LevelN true s16_T 5 s16_d_5_23 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 64 [7401545001842302828,7786457623367047924,3389153266494864815,17307138814473356208,9707703573947670490,4287545238175281199,16714744427206014000,17356846522891820907,3697189159442451961,6923]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_24 : List (List Nat) := [[w77,w164,w4,w2,w20,w57],[w77,w84,w4,w2,w20,w57],[w77,w239,w84,w4,w2,w57],[w77,w3,w84,w4,w2,w57],[w77,w84,w4,w2,w57],[w77,w239,w437,w4,w2,w57],[w3,w4,w438,w31,w20,w57],[w439,w3,w4,w2,w20],[w48,w3,w4,w2,w15,w112],[w440,w4,w2,w15,w51,w57],[w3,w2,w15,w51,w126,w57],[w127,w3,w2,w15,w51,w57],[w48,w103,w4,w2,w15,w57],[w372,w3,w4,w2,w406,w20],[w3,w120,w2,w15,w112,w20],[w124,w3,w4,w2,w20,w91],[w372,w3,w199,w4,w2,w20],[w3,w15,w20,w121,w72,w57],[w3,w2,w20,w121,w174,w57],[w392,w3,w2,w20,w121,w57],[w162,w3,w15,w20,w72,w57],[w162,w3,w2,w20,w174,w57],[w162,w392,w3,w2,w20,w57],[w392,w3,w4,w20,w72,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_24 : LevelN true s16_T 5 s16_d_5_24 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 51 [17401767183153946372,6849395525628272474,7796564814552363391,17782778735989072095,940936623469492274,17980622228329234311,5816399242675265293,128]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_25 : List (List Nat) := [[w294,w3,w4,w20,w174,w57],[w84,w4,w2,w15,w112,w20],[w164,w4,w2,w15,w112,w20],[w429,w3,w4,w2,w112,w20],[w305,w3,w4,w2,w15,w20],[w164,w441,w4,w15,w20,w57],[w309,w199,w4,w15,w20,w57],[w239,w199,w4,w2,w15,w20],[w124,w84,w4,w2,w15,w20],[w442,w84,w4,w15,w20,w57],[w166,w84,w4,w15,w20,w57],[w90,w84,w4,w2,w15,w20],[w3,w443,w2,w20,w195,w57],[w3,w443,w241,w2,w20,w57],[w334,w3,w443,w2,w112,w20],[w3,w443,w112,w20,w72,w57],[w3,w443,w20,w72,w57],[w294,w3,w443,w112,w20,w57],[w239,w3,w443,w2,w112,w20],[w30,w4,w2,w25,w45,w57],[w27,w30,w4,w2,w25,w57],[w366,w4,w2,w20,w25,w57],[w3,w71,w2,w20,w25,w57],[w3,w2,w20,w25,w121,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_25 : LevelN true s16_T 5 s16_d_5_25 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 33 [18083899704371800451,17870142360226348719,3696080063988808511,750694538952563211]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_26 : List (List Nat) := [[w3,w4,w20,w25,w72,w57],[w164,w4,w2,w20,w25,w57],[w74,w3,w4,w20,w25,w57],[w84,w4,w2,w20,w25,w57],[w3,w2,w20,w25,w444,w57],[w3,w4,w20,w25,w445,w57],[w3,w4,w2,w20,w168,w446],[w167,w3,w4,w20,w25,w57],[w447,w448,w3,w4,w2,w20],[w3,w71,w2,w26,w20,w57],[w449,w4,w2,w31,w20,w57],[w23,w449,w4,w2,w20,w57],[w30,w179,w4,w2,w20,w57],[w11,w30,w143,w2,w20,w57],[w11,w30,w4,w281,w20,w57],[w11,w90,w4,w2,w20,w379],[w11,w90,w4,w2,w20,w123],[w11,w170,w30,w4,w20,w57],[w450,w30,w4,w2,w20,w57],[w124,w11,w371,w4,w2,w20],[w11,w389,w4,w2,w20,w57],[w11,w390,w4,w2,w20,w57],[w11,w30,w71,w2,w20,w57],[w30,w4,w2,w20,w172,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_26 : LevelN true s16_T 5 s16_d_5_26 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 25 [3512789077573321491,645539772551327967,1798402933513778015,24]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_27 : List (List Nat) := [[w11,w30,w2,w20,w121,w57],[w11,w30,w4,w20,w72,w57],[w11,w74,w30,w4,w20,w57],[w186,w30,w4,w2,w20,w57],[w11,w94,w4,w2,w20,w123],[w11,w94,w4,w2,w20,w401],[w11,w334,w94,w4,w2,w20],[w239,w11,w94,w4,w2,w20],[w11,w46,w71,w2,w20],[w11,w46,w4,w2,w20,w195],[w11,w46,w4,w241,w2,w20],[w46,w4,w2,w20,w172],[w11,w46,w2,w20,w121],[w11,w46,w4,w20,w72],[w11,w74,w46,w4,w20],[w451,w46,w4,w2,w20],[w176,w4,w2,w59,w20],[w372,w176,w4,w2,w20],[w46,w176,w4,w2,w20,w138],[w46,w176,w94,w4,w2,w20],[w89,w46,w176,w4,w2,w20],[w46,w452,w176,w4,w2,w20],[w46,w176,w4,w2,w20,w453],[w454,w46,w176,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_27 : LevelN true s16_T 5 s16_d_5_27 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 89 [17654637634890174911,9462095770290455349,6925965009424496184,8901286027883967355,1084866468844674171,1243026421286290225,7386153540956252211,2157567819396973027,134872701377720976,284732299]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_28 : List (List Nat) := [[w46,w176,w455,w4,w2,w20],[w46,w176,w4,w2,w20,w45],[w27,w46,w176,w4,w2,w20],[w11,w94,w4,w2,w59,w20],[w11,w46,w120,w2,w20],[w11,w46,w4,w2,w20,w91],[w11,w46,w4,w2,w367,w20],[w372,w11,w94,w4,w2,w20],[w46,w179,w4,w2,w20],[w11,w46,w143,w2,w20],[w11,w46,w4,w281,w20],[w11,w90,w4,w2,w20,w138],[w11,w94,w4,w2,w20,w138],[w11,w46,w4,w456,w20,w138],[w11,w175,w46,w4,w20,w138],[w11,w175,w46,w4,w20],[w457,w46,w4,w2,w20],[w147,w11,w94,w4,w2,w20],[w11,w46,w66,w4,w2,w20],[w11,w46,w236,w4,w2,w20],[w3,w4,w2,w20,w172,w401],[w3,w4,w2,w20,w458,w57],[w11,w103,w4,w2,w20,w57],[w11,w207,w4,w2,w112,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_28 : LevelN true s16_T 5 s16_d_5_28 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 81 [9812842443789362139,13843488438419718623,134962647630211089,14415595280105440062,4323176226784248705,16378455172271000561,17563811780583497200,17302258896474411339,4662829492880290591,8]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_29 : List (List Nat) := [[w3,w171,w2,w20,w57],[w11,w3,w71,w2,w112,w20],[w3,w4,w2,w459,w20,w57],[w11,w181,w4,w2,w20,w57],[w3,w4,w2,w460,w20,w57],[w334,w3,w4,w2,w20,w172],[w3,w2,w20,w172,w121,w57],[w3,w4,w20,w172,w72,w57],[w294,w3,w4,w20,w172,w57],[w239,w3,w4,w2,w20,w172],[w3,w2,w20,w172,w173,w57],[w3,w4,w20,w172,w174,w57],[w3,w4,w2,w20,w172,w123],[w448,w3,w4,w2,w20,w172],[w3,w2,w184,w112,w20,w57],[w11,w3,w20,w121,w72,w57],[w3,w2,w184,w20,w57],[w11,w55,w4,w112,w20,w57],[w11,w84,w4,w2,w112,w20],[w3,w4,w2,w461,w112,w20],[w11,w164,w4,w2,w112,w20],[w11,w74,w3,w4,w112,w20],[w305,w11,w3,w4,w2,w20],[w11,w462,w164,w4,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_29 : LevelN true s16_T 5 s16_d_5_29 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 96 [12734667587834558987,17442968519784390560,1615737963163955485,3942253520138473951,5451700116121109448,3988964421943765238,16094729349471785663,13167013610543184145,12085411458177692613,11981253686632348539,1287866289468116811,1287777825352280903,4674730875786698233,0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_30 : List (List Nat) := [[w239,w186,w3,w4,w2,w20],[w239,w11,w199,w4,w2,w20],[w124,w11,w84,w4,w2,w20],[w11,w90,w84,w4,w2,w20],[w30,w4,w2,w463,w39,w57],[w46,w4,w2,w20,w463,w63],[w3,w4,w2,w20,w464,w57],[w3,w4,w2,w20,w464,w63],[w46,w465,w3,w4,w2,w20],[w46,w3,w4,w2,w20,w466],[w3,w4,w2,w20,w467,w57],[w3,w4,w2,w20,w468,w63],[w3,w469,w4,w2,w60,w20],[w124,w3,w4,w2,w20,w468],[w3,w199,w469,w4,w2,w20],[w12,w46,w4,w20,w45,w63],[w12,w3,w4,w20,w470,w57],[w12,w3,w4,w20,w108,w57],[w89,w12,w3,w4,w112,w20],[w3,w4,w2,w20,w368,w63],[w3,w207,w4,w2,w60,w20],[w12,w3,w4,w20,w470,w63],[w12,w3,w4,w20,w108,w63],[w89,w12,w3,w4,w60,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_30 : LevelN true s16_T 5 s16_d_5_30 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 31 [17857086921613893403,1869308293099282717,7810248016738544723,7354920964]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_31 : List (List Nat) := [[w124,w12,w3,w4,w59,w20],[w12,w66,w3,w4,w20,w57],[w300,w94,w3,w4,w2,w20],[w12,w94,w3,w4,w59,w20],[w12,w46,w66,w3,w4,w20],[w3,w471,w4,w20,w472,w57],[w3,w473,w4,w2,w112,w20],[w305,w12,w3,w4,w2,w20],[w3,w474,w2,w20,w472,w57],[w3,w474,w2,w20,w195,w57],[w334,w3,w474,w2,w112,w20],[w3,w474,w20,w72,w57],[w3,w28,w222,w20,w57],[w58,w4,w28,w20,w57],[w3,w4,w28,w20,w475],[w3,w4,w28,w20,w188,w57],[w3,w4,w28,w20,w188],[w106,w3,w4,w28,w112,w57],[w106,w239,w3,w4,w28,w57],[w32,w4,w28,w20,w57],[w431,w3,w4,w28,w57],[w86,w4,w28,w20,w57],[w3,w71,w28,w20,w57],[w3,w4,w28,w20,w195,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_31 : LevelN true s16_T 5 s16_d_5_31 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 48 [3722129791519043398,152545915509822822,4278909772895755154,7373912334575274763,428190326579]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_32 : List (List Nat) := [[w334,w3,w4,w28,w112,w20],[w3,w2,w28,w20,w121,w57],[w3,w4,w28,w51,w57],[w3,w189,w28,w20,w57],[w476,w3,w4,w28,w112,w20],[w3,w28,w20,w121,w57],[w199,w4,w28,w20,w57],[w389,w3,w4,w2,w20,w57],[w30,w3,w71,w2,w20,w57],[w58,w4,w2,w20,w477],[w3,w4,w2,w20,w190],[w363,w86,w4,w2,w20],[w363,w4,w2,w225,w20],[w363,w3,w2,w222,w20],[w478,w3,w4,w2,w20],[w363,w58,w4,w2,w20],[w192,w4,w215,w2,w20,w57],[w192,w4,w2,w20,w150,w57],[w479,w192,w4,w2,w20,w57],[w82,w192,w4,w2,w20,w57],[w192,w4,w2,w20,w204,w57],[w147,w192,w4,w2,w20,w57],[w480,w192,w4,w2,w20,w57],[w192,w4,w2,w481,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_32 : LevelN true s16_T 5 s16_d_5_32 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 62 [2158123524099809759,4286049582957148978,7711738416625040299,7043005015437110374,7456150182217999940,2157702582592883094,82]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_33 : List (List Nat) := [[w482,w192,w4,w2,w20,w57],[w192,w483,w4,w2,w20,w57],[w484,w192,w4,w2,w20,w57],[w192,w485,w4,w2,w20,w57],[w192,w4,w2,w20,w45,w57],[w106,w192,w4,w2,w20,w57],[w192,w4,w486,w2,w20,w57],[w334,w192,w4,w2,w20,w57],[w364,w4,w2,w20,w39,w57],[w196,w4,w2,w20,w39,w57],[w18,w4,w2,w20,w188,w39],[w106,w82,w18,w4,w20,w57],[w104,w4,w2,w20,w39,w57],[w487,w4,w2,w20,w39,w57],[w18,w4,w2,w20,w39,w193],[w82,w18,w4,w486,w20,w57],[w18,w4,w2,w20,w488,w57],[w489,w18,w4,w2,w20,w57],[w18,w71,w2,w20,w39,w57],[w18,w4,w2,w195,w39,w57],[w202,w4,w2,w20,w39,w57],[w18,w4,w2,w20,w490,w57],[w18,w58,w4,w2,w112,w57],[w239,w18,w58,w4,w2,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_33 : LevelN true s16_T 5 s16_d_5_33 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 31 [8222994238068088603,17379840807756374495,17924240883727851403,2440759811612193309,7782662288410025468,1731]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_34 : List (List Nat) := [[w18,w3,w2,w20,w187,w57],[w3,w4,w2,w20,w188,w190],[w18,w3,w2,w20,w188,w187],[w106,w18,w4,w2,w113,w57],[w3,w200,w4,w2,w112,w20],[w124,w3,w200,w4,w2,w20],[w201,w3,w71,w2,w20,w57],[w201,w3,w2,w20,w57],[w491,w18,w71,w2,w20,w57],[w18,w3,w71,w2,w112,w20],[w124,w18,w3,w71,w2,w20],[w492,w3,w4,w2,w20,w57],[w334,w18,w4,w2,w20,w113],[w334,w18,w199,w4,w2,w20],[w493,w4,w2,w20,w113,w57],[w147,w18,w4,w2,w20,w113],[w79,w3,w2,w20,w121,w57],[w79,w3,w2,w20,w57],[w494,w3,w4,w20,w57],[w3,w495,w4,w20,w57],[w46,w4,w2,w31,w20,w39],[w3,w143,w2,w20,w39,w57],[w3,w4,w281,w20,w39,w57],[w82,w30,w4,w2,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_34 : LevelN true s16_T 5 s16_d_5_34 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 67 [563545831625466335,5887923574685966815,2440846416083727503,6193354399091683775,2440764043128091103,3593708689130719106,2157330821293399924,12949893049390063411,4013190762376404465,1313833838110]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_35 : List (List Nat) := [[w30,w4,w2,w138,w39,w57],[w46,w164,w4,w2,w20,w39],[w30,w46,w4,w2,w138,w39],[w30,w46,w94,w4,w2,w39],[w30,w46,w199,w4,w2,w20],[w82,w30,w46,w4,w2,w20],[w82,w30,w4,w31,w20,w57],[w30,w203,w4,w2,w20,w39],[w82,w30,w370,w4,w20,w57],[w82,w30,w4,w249,w20,w57],[w30,w4,w2,w20,w496,w57],[w30,w4,w497,w2,w20,w57],[w82,w16,w30,w4,w20,w57],[w82,w30,w4,w20,w45,w57],[w30,w4,w2,w20,w188,w39],[w106,w82,w30,w4,w20,w57],[w30,w4,w2,w20,w39,w193],[w82,w30,w4,w486,w20,w57],[w82,w334,w30,w4,w20,w57],[w30,w4,w2,w20,w488,w57],[w489,w30,w4,w2,w20,w57],[w30,w71,w2,w20,w39,w57],[w46,w4,w2,w138,w39,w63],[w46,w94,w4,w2,w39,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_35 : LevelN true s16_T 5 s16_d_5_35 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 27 [12894158881259864367,13787825095242020145,17319365709187891032,427]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_36 : List (List Nat) := [[w89,w46,w4,w2,w20,w39],[w46,w4,w2,w60,w20,w39],[w46,w4,w2,w20,w113,w39],[w3,w71,w2,w20,w39,w63],[w3,w4,w498,w2,w20,w63],[w334,w3,w4,w2,w60,w39],[w3,w177,w2,w20,w39,w57],[w3,w4,w499,w2,w20,w57],[w89,w3,w4,w2,w20,w204],[w3,w2,w20,w39,w121,w63],[w3,w4,w20,w39,w72,w63],[w294,w3,w4,w20,w39,w63],[w107,w3,w4,w2,w112,w39],[w239,w3,w4,w2,w60,w39],[w3,w2,w20,w39,w61,w57],[w3,w4,w20,w39,w62,w57],[w147,w3,w4,w2,w60,w20],[w3,w2,w60,w39,w61,w57],[w3,w4,w60,w39,w62,w57],[w65,w3,w4,w60,w39,w57],[w147,w3,w4,w2,w60,w39],[w107,w3,w4,w2,w20,w204],[w107,w3,w4,w2,w204,w39],[w3,w2,w222,w20,w39,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_36 : LevelN true s16_T 5 s16_d_5_36 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 32 [13528643902214189535,18076375141170756042,7448790462988202781,14122231919934828982,4379]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_37 : List (List Nat) := [[w366,w4,w2,w20,w39,w63],[w58,w4,w2,w20,w39,w63],[w3,w4,w2,w20,w92,w39],[w106,w82,w3,w4,w20,w63],[w3,w4,w215,w20,w150,w63],[w3,w4,w2,w20,w39,w206],[w479,w82,w3,w4,w20,w63],[w3,w177,w2,w20,w39,w63],[w3,w4,w499,w2,w20,w63],[w89,w3,w4,w2,w60,w39],[w89,w3,w4,w2,w20,w113],[w3,w2,w20,w39,w61,w63],[w3,w4,w20,w39,w62,w63],[w65,w3,w4,w20,w39,w63],[w107,w3,w4,w2,w60,w39],[w3,w2,w60,w39,w61,w63],[w3,w4,w60,w39,w62,w63],[w65,w3,w4,w60,w39,w63],[w107,w3,w4,w2,w20,w113],[w107,w3,w4,w2,w113,w39],[w3,w4,w2,w112,w138,w39],[w124,w3,w4,w2,w138,w39],[w164,w4,w2,w138,w39,w57],[w3,w4,w2,w138,w204,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_37 : LevelN true s16_T 5 s16_d_5_37 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 34 [18212487609885396753,18248516411206137563,17778064888679936797,13167388823570591186,7629581672486385]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_38 : List (List Nat) := [[w214,w3,w4,w2,w138,w39],[w94,w3,w4,w2,w39,w123],[w239,w94,w3,w4,w2,w39],[w493,w94,w3,w4,w2,w57],[w94,w3,w4,w2,w39,w401],[w334,w94,w3,w4,w2,w39],[w94,w3,w4,w2,w39,w500],[w147,w94,w3,w4,w2,w39],[w147,w3,w199,w4,w2,w20],[w82,w46,w3,w4,w486,w20],[w46,w4,w2,w374,w20,w39],[w46,w3,w4,w2,w20,w488],[w489,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w20,w501],[w46,w207,w4,w2,w20,w39],[w46,w3,w71,w2,w20,w39],[w46,w3,w4,w2,w20,w368],[w46,w3,w4,w498,w2,w20],[w46,w3,w2,w20,w39,w121],[w46,w3,w4,w20,w39,w72],[w294,w46,w3,w4,w20,w39],[w46,w84,w4,w2,w20,w39],[w46,w3,w4,w502,w20,w39],[w167,w46,w3,w4,w20,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_38 : LevelN true s16_T 5 s16_d_5_38 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 36 [3393816224058159407,7183489615031180785,16084607023694561339,16073823931773421889,457292353]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_39 : List (List Nat) := [[w46,w3,w4,w2,w503,w39],[w46,w3,w504,w4,w2,w39],[w46,w3,w505,w4,w2,w20],[w82,w506,w46,w3,w4,w20],[w94,w3,w4,w2,w59,w39],[w3,w199,w4,w2,w59,w20],[w46,w3,w120,w2,w20,w39],[w46,w3,w4,w2,w91,w39],[w46,w3,w4,w2,w367,w39],[w46,w3,w4,w2,w369,w20],[w372,w94,w3,w4,w2,w39],[w46,w80,w3,w4,w2,w20],[w46,w3,w143,w2,w20,w39],[w46,w3,w4,w281,w20,w39],[w46,w507,w3,w4,w20,w39],[w90,w3,w4,w2,w138,w39],[w94,w3,w4,w2,w138,w39],[w3,w199,w4,w2,w20,w138],[w3,w199,w4,w2,w138,w39],[w46,w164,w4,w2,w138,w39],[w508,w46,w94,w4,w2,w39],[w46,w493,w94,w3,w4,w2],[w46,w3,w2,w222,w20,w39],[w366,w46,w4,w2,w20,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_39 : LevelN true s16_T 5 s16_d_5_39 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 29 [4746587553464389105,127259667290359564,3392533168277683823,3367274222331]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_40 : List (List Nat) := [[w49,w3,w4,w2,w20,w39],[w96,w3,w4,w2,w20,w39],[w46,w58,w4,w2,w20,w39],[w106,w82,w46,w3,w4,w20],[w46,w3,w4,w215,w20,w150],[w302,w3,w4,w2,w20,w39],[w479,w82,w46,w3,w4,w20],[w46,w81,w3,w4,w2,w20],[w3,w249,w39,w38,w45,w57],[w82,w3,w249,w20,w38,w57],[w509,w82,w3,w4,w20,w57],[w510,w82,w3,w4,w20,w57],[w511,w4,w2,w20,w39,w57],[w208,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w210,w39],[w3,w4,w2,w512,w20,w39],[w3,w4,w2,w20,w39,w209],[w3,w4,w2,w513,w20,w39],[w3,w71,w2,w20,w39,w57],[w3,w4,w2,w20,w514,w57],[w3,w4,w2,w515,w20,w57],[w516,w4,w2,w20,w39,w57],[w82,w3,w4,w20,w255,w57],[w82,w3,w4,w20,w496,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_40 : LevelN true s16_T 5 s16_d_5_40 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 36 [7061153692168186383,16096416539221049823,5899615121423212097,2674557988153662960,2674562791852956507,7740281160635375435,374192]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_41 : List (List Nat) := [[w516,w4,w2,w20,w496,w57],[w3,w4,w497,w20,w45,w57],[w82,w3,w4,w517,w20,w57],[w82,w518,w3,w4,w20,w57],[w519,w37,w2,w20,w39,w57],[w82,w37,w4,w2,w20,w57],[w37,w4,w2,w20,w204,w57],[w147,w37,w4,w2,w20,w57],[w3,w2,w20,w204,w38,w256],[w3,w2,w20,w520,w38,w57],[w3,w2,w20,w39,w121,w57],[w521,w4,w2,w20,w39,w57],[w3,w4,w522,w20,w39,w57],[w3,w4,w523,w20,w39,w57],[w97,w3,w4,w2,w20,w204],[w524,w3,w4,w2,w112,w20],[w3,w4,w20,w39,w261,w57],[w118,w3,w4,w2,w20,w204],[w524,w3,w4,w2,w20,w204],[w524,w3,w4,w2,w291,w57],[w295,w4,w2,w20,w39,w57],[w211,w3,w4,w20,w39,w57],[w3,w4,w2,w20,w204,w525],[w3,w222,w20,w39,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_41 : LevelN true s16_T 5 s16_d_5_41 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 12 [2157758249249803099,495294835509]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_42 : List (List Nat) := [[w223,w3,w4,w20,w39,w57],[w526,w4,w2,w20,w45,w57],[w366,w4,w215,w20,w39,w57],[w82,w366,w4,w20,w39,w57],[w82,w420,w3,w4,w20,w57],[w3,w4,w527,w20,w45,w57],[w3,w4,w20,w204,w45,w401],[w3,w4,w20,w528,w45,w57],[w3,w4,w20,w39,w72,w57],[w86,w4,w20,w39,w45,w57],[w3,w4,w20,w501,w45,w57],[w161,w4,w2,w20,w39,w57],[w3,w248,w2,w20,w39,w57],[w82,w3,w58,w4,w20,w57],[w58,w4,w2,w20,w39,w70],[w96,w58,w4,w2,w20,w39],[w82,w58,w4,w20,w39,w57],[w82,w58,w4,w20,w57],[w82,w3,w4,w529,w20,w57],[w3,w2,w20,w39,w187,w57],[w82,w3,w4,w20,w188,w57],[w3,w4,w20,w188,w39,w401],[w3,w2,w20,w188,w39,w187],[w213,w3,w2,w20,w188,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_42 : LevelN true s16_T 5 s16_d_5_42 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 30 [16437571358206698933,7563041167568225823,1977191415749628383,5899516618468351771,41972708431486727]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_43 : List (List Nat) := [[w82,w3,w4,w20,w188,w39],[w82,w3,w4,w20,w188],[w3,w4,w2,w20,w188,w368],[w212,w3,w4,w2,w20,w188],[w82,w530,w3,w4,w20,w57],[w3,w531,w2,w20,w39,w57],[w3,w4,w532,w2,w20,w57],[w533,w3,w4,w2,w20,w57],[w3,w4,w498,w2,w20,w57],[w214,w534,w3,w4,w2,w20],[w205,w3,w4,w20,w39,w57],[w366,w4,w215,w20,w150,w57],[w205,w3,w4,w20,w150,w57],[w205,w3,w4,w20,w57],[w3,w71,w215,w20,w39,w57],[w3,w4,w215,w20,w368,w57],[w214,w334,w3,w4,w215,w20],[w535,w3,w4,w2,w20,w57],[w167,w3,w4,w215,w20,w57],[w3,w4,w215,w536,w20,w57],[w77,w366,w4,w2,w39,w57],[w537,w3,w4,w2,w20,w57],[w3,w538,w2,w20,w39,w57],[w82,w3,w4,w539,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_43 : LevelN true s16_T 5 s16_d_5_43 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 29 [11239614537163054069,10745016216988024127,10366151997842480821,11897935490132705461,117488212]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_44 : List (List Nat) := [[w82,w3,w4,w20,w193,w57],[w3,w4,w2,w20,w193,w500],[w214,w3,w4,w2,w20,w193],[w82,w3,w4,w20,w39,w193],[w82,w3,w4,w20,w193],[w3,w4,w2,w20,w193,w368],[w82,w205,w3,w4,w20,w57],[w479,w167,w3,w4,w20,w57],[w3,w540,w2,w20,w39,w57],[w82,w3,w71,w20,w39,w57],[w82,w3,w4,w20,w368,w57],[w82,w334,w3,w4,w20,w204],[w82,w84,w4,w2,w20,w57],[w82,w3,w4,w71,w20,w57],[w82,w3,w71,w20,w57],[w82,w3,w4,w20,w195,w57],[w82,w334,w3,w4,w112,w20],[w82,w3,w2,w20,w121,w57],[w541,w4,w2,w20,w39,w57],[w3,w2,w20,w39,w265,w57],[w3,w71,w2,w20,w368,w57],[w3,w71,w498,w2,w20,w57],[w3,w4,w542,w2,w20,w57],[w543,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_44 : LevelN true s16_T 5 s16_d_5_44 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 42 [14379806829917337845,13569873081882087238,14203785574960193411,17563565615877976987,6601121595662259485,13091971489994926923,5]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_45 : List (List Nat) := [[w3,w542,w71,w2,w20,w57],[w543,w3,w71,w2,w20,w57],[w3,w71,w2,w112,w20,w39],[w124,w3,w71,w2,w20,w39],[w3,w71,w2,w20,w204,w39],[w214,w3,w71,w2,w20,w39],[w3,w243,w2,w20,w368,w57],[w3,w243,w498,w2,w20,w57],[w181,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w204,w368],[w214,w3,w4,w2,w20,w368],[w181,w4,w2,w20,w368,w57],[w167,w3,w4,w20,w368,w57],[w3,w4,w2,w112,w20,w368],[w124,w3,w4,w2,w20,w368],[w216,w334,w3,w4,w2,w20],[w334,w3,w4,w2,w20,w217],[w3,w20,w39,w121,w72,w57],[w294,w3,w20,w39,w121,w57],[w216,w3,w2,w20,w121,w57],[w162,w3,w20,w39,w72,w57],[w162,w294,w3,w20,w39,w57],[w216,w3,w4,w20,w72,w57],[w216,w294,w3,w4,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_45 : LevelN true s16_T 5 s16_d_5_45 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 40 [2161254891556391691,2159541308859998197,12712319953541295045,7807910501833580021,16088571036735868780,63080107469569873]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_46 : List (List Nat) := [[w216,w239,w3,w4,w2,w20],[w147,w216,w3,w4,w2,w20],[w164,w4,w2,w112,w20,w39],[w305,w3,w4,w2,w20,w39],[w167,w3,w4,w112,w20,w39],[w544,w3,w4,w2,w20,w39],[w164,w3,w4,w2,w20,w204],[w164,w4,w2,w20,w204,w39],[w545,w3,w4,w2,w20,w204],[w74,w3,w4,w2,w20,w204],[w546,w3,w4,w2,w20,w39],[w546,w3,w4,w2,w20],[w147,w3,w4,w2,w20,w217],[w239,w3,w4,w2,w20,w217],[w84,w4,w2,w20,w204,w39],[w167,w3,w4,w20,w204,w39],[w547,w3,w4,w2,w20,w39],[w548,w3,w4,w2,w20,w204],[w167,w3,w4,w2,w20,w204],[w167,w3,w4,w20,w204],[w547,w3,w4,w2,w20,w204],[w547,w3,w4,w2,w20],[w147,w547,w3,w4,w2,w20],[w214,w147,w3,w4,w2,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_46 : LevelN true s16_T 5 s16_d_5_46 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 21 [1998397071989359028,12988869182378548155,2993]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_47 : List (List Nat) := [[w84,w4,w2,w138,w39,w57],[w30,w4,w549,w31,w20,w57],[w30,w370,w4,w549,w20,w57],[w30,w4,w2,w481,w20,w57],[w30,w550,w4,w2,w20,w57],[w30,w4,w549,w20,w45,w57],[w106,w30,w4,w549,w20,w57],[w3,w2,w549,w20,w121,w57],[w84,w4,w2,w549,w20,w57],[w58,w4,w2,w20,w551],[w3,w4,w2,w20,w219],[w552,w3,w4,w20,w221,w45],[w86,w4,w2,w20,w221],[w3,w4,w2,w20,w553,w221],[w3,w4,w2,w554,w20,w221],[w3,w2,w222,w20,w221],[w3,w4,w234,w20,w221,w45],[w555,w3,w4,w20,w221,w45],[w556,w3,w4,w2,w20,w221],[w58,w4,w2,w20,w221],[w3,w4,w2,w20,w557],[w106,w27,w3,w4,w20,w221],[w3,w4,w2,w20,w221,w558],[w3,w4,w2,w20,w221,w139]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_47 : LevelN true s16_T 5 s16_d_5_47 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 39 [2159154964438716214,17602986966729022502,16097098580531144357,4676573054505841761,264201140]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_48 : List (List Nat) := [[w192,w4,w2,w31,w20,w57],[w192,w370,w4,w2,w20,w57],[w482,w30,w4,w2,w20,w57],[w40,w30,w203,w4,w2,w20],[w40,w30,w4,w2,w20,w188],[w30,w4,w2,w559,w20,w57],[w40,w30,w71,w2,w20,w57],[w40,w30,w4,w2,w195,w57],[w40,w3,w222,w20,w45,w57],[w40,w3,w2,w222,w112,w57],[w40,w239,w3,w2,w222,w57],[w40,w223,w3,w4,w20,w57],[w560,w3,w4,w20,w45,w57],[w40,w86,w4,w20,w45,w57],[w3,w4,w2,w20,w561],[w3,w4,w2,w20,w224,w57],[w40,w3,w2,w20,w187,w57],[w40,w3,w4,w20,w188,w401],[w3,w4,w2,w20,w188,w224],[w3,w4,w2,w20,w224],[w40,w3,w2,w20,w188,w187],[w40,w106,w3,w4,w112,w401],[w40,w106,w3,w4,w430,w57],[w40,w106,w84,w4,w2,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_48 : LevelN true s16_T 5 s16_d_5_48 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 33 [16097586840719978929,17417990277676529441,4278348294171084317,15885917654126709343,18280138707693574]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_49 : List (List Nat) := [[w40,w541,w4,w2,w20,w57],[w40,w431,w3,w4,w2,w112],[w40,w3,w2,w20,w265,w57],[w40,w3,w2,w430,w265,w57],[w562,w3,w4,w2,w112,w20],[w124,w562,w3,w4,w2,w20],[w3,w563,w71,w2,w20,w57],[w40,w3,w71,w2,w112,w20],[w124,w40,w3,w71,w2,w20],[w40,w181,w4,w2,w20,w57],[w3,w2,w20,w217,w121,w57],[w3,w4,w20,w217,w72,w57],[w294,w3,w4,w20,w217,w57],[w40,w3,w20,w121,w72,w57],[w40,w294,w3,w20,w121,w57],[w40,w164,w4,w2,w112,w20],[w40,w305,w3,w4,w2,w20],[w3,w564,w31,w249,w20,w57],[w3,w4,w564,w281,w20,w57],[w565,w30,w4,w2,w20,w57],[w3,w4,w31,w225,w20,w57],[w30,w46,w4,w2,w225,w20],[w3,w4,w226,w31,w20,w57],[w3,w226,w31,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_49 : LevelN true s16_T 5 s16_d_5_49 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 31 [5407528719848579551,7163939432287986143,18113241326601482267,5844630181557]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_50 : List (List Nat) := [[w30,w46,w3,w226,w2,w20],[w227,w3,w4,w31,w20,w57],[w227,w3,w4,w20,w57],[w566,w46,w3,w4,w31,w20],[w3,w143,w2,w31,w20,w57],[w567,w3,w4,w2,w20,w57],[w30,w67,w4,w31,w20,w57],[w30,w568,w4,w2,w20,w57],[w30,w4,w2,w20,w490,w57],[w30,w3,w569,w2,w20,w57],[w552,w46,w3,w4,w31,w20],[w46,w116,w3,w4,w31,w20],[w46,w85,w3,w4,w2,w20],[w46,w3,w4,w234,w31,w20],[w3,w31,w249,w20,w38,w57],[w3,w570,w4,w31,w20,w57],[w3,w4,w31,w222,w20,w57],[w3,w31,w222,w20,w57],[w115,w3,w4,w31,w20,w57],[w3,w4,w571,w31,w20,w57],[w572,w3,w4,w31,w20,w57],[w3,w86,w4,w31,w20,w57],[w86,w4,w31,w20,w57],[w3,w4,w573,w31,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_50 : LevelN true s16_T 5 s16_d_5_50 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 33 [17352287939448234191,2446052114940253468,16120104881701129713,13068146354614024848,365641802227]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_51 : List (List Nat) := [[w3,w2,w31,w20,w121,w57],[w30,w46,w32,w4,w2,w20],[w23,w46,w370,w3,w4,w20],[w203,w3,w4,w2,w20,w379],[w170,w370,w3,w4,w20,w57],[w508,w203,w3,w4,w2,w20],[w30,w302,w3,w4,w2,w20],[w30,w3,w574,w2,w20,w57],[w203,w389,w3,w4,w2,w20],[w30,w3,w4,w2,w20,w206],[w30,w203,w3,w574,w2,w20],[w30,w203,w575,w3,w2,w20],[w30,w87,w3,w4,w2,w20],[w30,w3,w4,w2,w88,w20],[w30,w46,w4,w2,w20,w113],[w400,w30,w4,w2,w20,w113],[w317,w30,w4,w2,w20,w57],[w334,w30,w4,w2,w20,w113],[w147,w30,w4,w2,w20,w113],[w30,w46,w3,w143,w2,w20],[w30,w4,w281,w20,w174,w57],[w30,w46,w3,w4,w281,w20],[w30,w46,w507,w3,w4,w20],[w334,w30,w94,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_51 : LevelN true s16_T 5 s16_d_5_51 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 21 [16076556572183239921,16107389852870115168,64772197930745185]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_52 : List (List Nat) := [[w3,w576,w4,w2,w20],[w90,w164,w3,w4,w2,w20],[w577,w90,w3,w4,w2,w20],[w170,w90,w3,w4,w2,w20],[w90,w30,w3,w4,w2,w138],[w90,w578,w3,w4,w2,w20],[w90,w389,w3,w4,w2,w20],[w90,w30,w3,w71,w2,w20],[w3,w4,w281,w20,w63],[w3,w4,w281,w20,w38,w57],[w89,w90,w3,w4,w2,w20],[w97,w90,w3,w4,w2,w20],[w3,w98,w4,w2,w20,w57],[w3,w100,w4,w2,w20],[w545,w90,w3,w4,w2,w20],[w74,w90,w3,w4,w2,w20],[w3,w199,w371,w4,w2,w20],[w303,w30,w4,w2,w20,w57],[w400,w30,w199,w4,w2,w20],[w334,w30,w199,w4,w2,w20],[w334,w30,w3,w4,w2,w60],[w508,w30,w3,w4,w2,w138],[w508,w389,w3,w4,w2,w20],[w508,w30,w3,w71,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_52 : LevelN true s16_T 5 s16_d_5_52 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 37 [7052506108259121947,16581687999850036095,18190284143218390528,17473890804312692493,14922428814220967733,202405925608338162]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_53 : List (List Nat) := [[w30,w4,w2,w59,w20,w63],[w30,w46,w4,w2,w138,w63],[w89,w30,w46,w4,w2,w20],[w389,w3,w4,w2,w20,w63],[w30,w3,w71,w2,w20,w63],[w579,w3,w4,w2,w20,w57],[w30,w3,w177,w2,w20,w57],[w30,w3,w4,w2,w20,w92],[w579,w3,w4,w2,w20,w63],[w30,w3,w177,w2,w20,w63],[w89,w30,w3,w4,w2,w60],[w30,w3,w4,w2,w112,w138],[w124,w30,w3,w4,w2,w138],[w202,w3,w4,w2,w138,w57],[w46,w3,w4,w2,w580,w20],[w581,w46,w3,w4,w2,w20],[w30,w46,w4,w2,w374,w20],[w582,w46,w3,w4,w2,w20],[w46,w389,w3,w4,w2,w20],[w390,w46,w3,w4,w2,w20],[w30,w46,w207,w4,w2,w20],[w30,w46,w3,w71,w2,w20],[w30,w46,w3,w2,w20,w121],[w30,w46,w3,w4,w20,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_53 : LevelN true s16_T 5 s16_d_5_53 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 36 [6065494035391521544,7810773232283729727,17418902762615160676,7714104318541467402,942559]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_54 : List (List Nat) := [[w294,w30,w46,w3,w4,w20],[w30,w164,w94,w3,w4,w2],[w164,w94,w3,w4,w2,w20],[w147,w30,w94,w3,w4,w2],[w541,w46,w3,w4,w2,w20],[w30,w46,w3,w4,w2,w503],[w30,w46,w3,w504,w4,w2],[w30,w94,w3,w4,w2,w59],[w181,w46,w3,w4,w2,w20],[w30,w46,w3,w120,w2,w20],[w30,w46,w3,w4,w2,w91],[w30,w46,w3,w4,w2,w367],[w372,w30,w94,w3,w4,w2],[w46,w3,w4,w2,w95,w20],[w30,w94,w3,w4,w2,w138],[w46,w202,w3,w4,w2,w138],[w30,w46,w4,w2,w138,w500],[w30,w46,w94,w199,w4,w2],[w30,w46,w3,w2,w222,w20],[w30,w49,w3,w4,w2,w20],[w30,w583,w3,w4,w2,w20],[w30,w3,w249,w38,w45,w57],[w30,w3,w4,w2,w20,w210],[w584,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_54 : LevelN true s16_T 5 s16_d_5_54 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 28 [12618912291639005487,356140544942959617,6895837910283153631,3058189799281111805,0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_55 : List (List Nat) := [[w229,w3,w2,w20,w57,w256],[w288,w30,w4,w2,w20,w57],[w30,w67,w4,w20,w45,w57],[w16,w30,w228,w2,w20,w57],[w3,w4,w585,w20,w57],[w30,w4,w2,w230,w20,w57],[w30,w228,w4,w2,w291,w57],[w30,w102,w3,w4,w2,w20],[w196,w4,w2,w20,w150,w57],[w102,w3,w4,w2,w20,w45],[w30,w3,w248,w2,w20,w57],[w30,w3,w2,w20,w187,w57],[w3,w4,w2,w20,w188,w586],[w30,w3,w2,w20,w188,w187],[w213,w30,w3,w2,w20,w188],[w587,w30,w4,w2,w20,w57],[w372,w30,w4,w2,w374,w20],[w389,w3,w71,w2,w20,w57],[w389,w3,w243,w2,w20,w57],[w389,w3,w4,w2,w112,w20],[w124,w389,w3,w4,w2,w20],[w390,w3,w71,w2,w20,w57],[w390,w3,w243,w2,w20,w57],[w588,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_55 : LevelN true s16_T 5 s16_d_5_55 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 31 [7739187427803602416,15814141574288732639,17800203759538637809,6559129172431651357]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_56 : List (List Nat) := [[w491,w30,w4,w2,w20,w57],[w589,w3,w71,w2,w20,w57],[w588,w3,w71,w2,w20,w57],[w30,w590,w71,w2,w20,w57],[w491,w30,w71,w2,w20,w57],[w30,w3,w71,w2,w112,w20],[w124,w30,w3,w71,w2,w20],[w30,w4,w20,w72,w174,w57],[w591,w30,w4,w20,w72,w57],[w3,w2,w222,w20,w592,w57],[w58,w4,w2,w20,w592,w57],[w106,w593,w3,w4,w20,w57],[w3,w4,w594,w20,w595,w57],[w596,w593,w3,w4,w20,w57],[w394,w58,w4,w2,w20,w57],[w66,w3,w4,w2,w20,w57],[w236,w3,w4,w2,w20,w57],[w94,w3,w4,w2,w59,w20],[w94,w3,w4,w2,w20,w138],[w46,w66,w3,w4,w2,w20],[w46,w236,w3,w4,w2,w20],[w3,w4,w597,w20,w45,w57],[w598,w4,w225,w20,w45,w57],[w598,w3,w222,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_56 : LevelN true s16_T 5 s16_d_5_56 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 27 [3099801114639458091,2159107303179645407,8205426678960253910,3598731201872338427,35723]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_57 : List (List Nat) := [[w223,w598,w3,w4,w20,w57],[w106,w3,w599,w4,w20,w57],[w106,w3,w4,w59,w20,w63],[w53,w3,w4,w2,w20,w63],[w3,w4,w2,w59,w60,w20],[w89,w46,w116,w3,w4,w20],[w46,w3,w4,w2,w60,w138],[w107,w46,w3,w4,w2,w138],[w3,w4,w2,w60,w20,w138],[w46,w94,w3,w4,w2,w60],[w107,w46,w94,w3,w4,w2],[w89,w94,w3,w4,w2,w20],[w3,w4,w2,w600,w20,w63],[w46,w4,w2,w225,w20,w63],[w601,w46,w3,w4,w2,w20],[w89,w46,w3,w4,w234,w20],[w46,w3,w4,w234,w2,w60],[w107,w46,w3,w4,w234,w2],[w66,w3,w4,w2,w20,w63],[w366,w46,w4,w2,w20,w63],[w46,w3,w4,w2,w20,w470],[w49,w3,w4,w2,w20,w63],[w46,w58,w4,w2,w20,w63],[w46,w3,w4,w2,w20,w92]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_57 : LevelN true s16_T 5 s16_d_5_57 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 73 [16653740599890829195,274692218164147009,584887416852055068,17583406873910447604,17615633124242303005,4689425958372321309,17586098324352398639,8077308256826023832,98]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_58 : List (List Nat) := [[w106,w46,w3,w4,w2,w60],[w106,w107,w46,w3,w4,w2],[w236,w3,w4,w2,w20,w63],[w46,w32,w4,w2,w20,w63],[w46,w3,w4,w2,w602,w20],[w46,w3,w177,w2,w20],[w46,w3,w4,w2,w20,w108],[w46,w3,w4,w237,w2,w20],[w46,w4,w2,w60,w20,w113],[w46,w3,w2,w60,w20,w61],[w46,w3,w2,w20,w61],[w46,w3,w4,w60,w20,w62],[w46,w3,w4,w20,w62],[w65,w46,w3,w4,w60,w20],[w94,w4,w2,w59,w20,w63],[w89,w46,w4,w59,w20],[w46,w4,w2,w20,w139,w63],[w46,w116,w4,w20,w45,w63],[w89,w46,w116,w4,w20],[w89,w46,w4,w2,w20,w138],[w89,w46,w94,w4,w2,w20],[w601,w46,w4,w2,w20],[w89,w46,w4,w234,w20],[w46,w66,w4,w2,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_58 : LevelN true s16_T 5 s16_d_5_58 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 115 [17599629598968218079,17420885890921927792,12906739526550020083,17849315493267775235,16103561778326693917,6880124103423018881,9358258482122815414,4484387986111947223,2177640082138012806,15220046367200655428,8589393761019223936,4904763626452386232,9457199588541432287,863533176]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_59 : List (List Nat) := [[w49,w4,w2,w20,w63],[w46,w4,w2,w20,w92],[w46,w236,w4,w2,w20,w63],[w27,w89,w46,w4,w20],[w89,w46,w177,w2,w20],[w89,w46,w233,w2,w20],[w89,w46,w4,w2,w20,w108],[w89,w46,w4,w237,w2,w20],[w400,w3,w4,w2,w20,w470],[w400,w3,w4,w60,w20,w62],[w65,w400,w3,w4,w60,w20],[w603,w3,w4,w112,w20,w72],[w89,w3,w4,w225,w20,w57],[w3,w4,w2,w225,w60,w57],[w107,w3,w4,w2,w225,w57],[w89,w3,w177,w234,w20,w57],[w89,w3,w233,w234,w20,w57],[w3,w2,w20,w121,w45,w63],[w604,w3,w4,w2,w112,w20],[w239,w3,w4,w2,w20,w470],[w605,w3,w4,w2,w60,w20],[w107,w3,w4,w2,w20,w472],[w3,w58,w4,w2,w60,w57],[w107,w3,w58,w4,w2,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_59 : LevelN true s16_T 5 s16_d_5_59 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 94 [4674470933780436609,9227700886759017981,1964054219585323487,8356462043729092424,2191908323846928439,17828510804277760479,7850634430076139549,16083989704498224627,14936243766275715217,5544446502234109062,8899640303081914847,17780606150024950319,443544]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_60 : List (List Nat) := [[w96,w58,w4,w2,w20,w63],[w58,w4,w2,w112,w20,w63],[w239,w58,w4,w2,w20,w63],[w58,w4,w2,w60,w20,w57],[w58,w4,w2,w60,w57],[w107,w58,w4,w2,w20,w57],[w3,w4,w2,w60,w20,w188],[w107,w3,w4,w2,w20,w188],[w3,w2,w20,w92,w109,w57],[w235,w3,w2,w20,w92,w57],[w3,w4,w2,w112,w20,w92],[w239,w3,w4,w2,w20,w92],[w106,w3,w4,w20,w72,w63],[w106,w107,w3,w4,w2,w112],[w106,w239,w3,w4,w2,w60],[w106,w3,w4,w20,w62,w57],[w106,w3,w2,w60,w61,w57],[w240,w106,w3,w2,w60,w57],[w106,w3,w4,w60,w62,w57],[w106,w3,w4,w62,w57],[w541,w3,w4,w2,w20,w63],[w3,w505,w4,w2,w20,w63],[w3,w71,w2,w20,w195,w63],[w3,w71,w241,w2,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_60 : LevelN true s16_T 5 s16_d_5_60 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 103 [14537988485154831516,7574479231111309559,17839284880124120933,7825318804550617373,10337092015852662124,11241260476039566940,3408072758350543451,10511258360807629554,10511185178000759659,4266758084408964171,2014787676604963983,10511150278835212767,10641191421072503737,18415746147763803065,1794749721500]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_61 : List (List Nat) := [[w334,w3,w71,w2,w60,w20],[w3,w71,w2,w60,w20],[w3,w243,w2,w20,w195,w63],[w3,w243,w241,w2,w20,w63],[w334,w3,w243,w2,w60,w20],[w334,w181,w4,w2,w20,w63],[w334,w3,w4,w2,w60,w195],[w334,w3,w4,w2,w20,w190],[w606,w4,w2,w20,w195,w63],[w181,w3,w4,w2,w20,w63],[w181,w4,w2,w20,w195,w63],[w181,w4,w2,w20,w63],[w3,w4,w2,w60,w20,w195],[w3,w4,w2,w20,w190,w195],[w334,w3,w4,w241,w2,w60],[w3,w4,w2,w369,w20,w63],[w3,w4,w2,w60,w20,w190],[w334,w3,w2,w60,w20,w61],[w240,w334,w3,w2,w60,w20],[w334,w3,w4,w60,w20,w62],[w65,w334,w3,w4,w60,w20],[w3,w177,w2,w20,w108,w57],[w3,w177,w237,w2,w20,w57],[w89,w3,w177,w2,w112,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_61 : LevelN true s16_T 5 s16_d_5_61 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 57 [17294282027408685519,2159320585911586754,17777605554499931962,2160548650714389692,1010708187270028281,15913734960850889836,9952383262778858999,14950294845239806940,13166954147472886634,2502]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_62 : List (List Nat) := [[w3,w177,w2,w112,w20],[w3,w233,w2,w20,w108,w57],[w3,w233,w237,w2,w20,w57],[w89,w3,w233,w2,w112,w20],[w89,w181,w4,w2,w20,w57],[w306,w4,w2,w20,w108,w57],[w181,w4,w2,w20,w108,w57],[w3,w4,w2,w112,w20,w108],[w3,w4,w2,w20,w188,w108],[w3,w4,w2,w112,w20,w246],[w607,w3,w4,w2,w112,w20],[w89,w3,w2,w112,w20,w121],[w162,w89,w3,w2,w112,w20],[w89,w3,w4,w112,w20,w72],[w294,w89,w3,w4,w112,w20],[w3,w2,w20,w113,w121,w63],[w3,w4,w20,w113,w72,w63],[w294,w3,w4,w20,w113,w63],[w608,w3,w4,w2,w20,w113],[w3,w2,w20,w121,w72,w63],[w3,w20,w121,w72,w63],[w294,w3,w20,w121,w63],[w162,w3,w2,w20,w72,w63],[w162,w3,w20,w72,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_62 : LevelN true s16_T 5 s16_d_5_62 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 59 [11664211013417564255,13167295915347063770,4065829201583238388,17860322756780125205,16113277198395667974,11341151973950290593,43940455812960736,7451]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_63 : List (List Nat) := [[w162,w294,w3,w20,w63],[w294,w3,w4,w20,w72,w63],[w607,w3,w4,w112,w20,w72],[w55,w4,w2,w112,w20,w63],[w294,w55,w4,w112,w20,w63],[w294,w322,w4,w112,w20,w63],[w294,w3,w4,w112,w20,w246],[w3,w2,w20,w113,w61,w57],[w3,w4,w20,w113,w62,w57],[w65,w3,w4,w20,w113,w57],[w3,w2,w20,w61,w62,w57],[w3,w20,w61,w62,w57],[w240,w3,w2,w20,w62,w57],[w240,w3,w20,w62,w57],[w65,w3,w4,w20,w62,w57],[w605,w3,w4,w60,w20,w62],[w55,w4,w2,w60,w20,w57],[w65,w55,w4,w60,w20,w57],[w65,w306,w4,w60,w20,w57],[w65,w3,w4,w60,w20,w188],[w107,w609,w4,w2,w20,w57],[w3,w4,w249,w20,w92],[w3,w4,w2,w20,w610],[w3,w4,w330,w20,w45,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_63 : LevelN true s16_T 5 s16_d_5_63 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 102 [1945727780421205275,8068794624904171291,10365630438654466496,16104200043288534526,9358266297836040369,7779394975600342709,18401593186508839999,10507374919946103676,16098619279146809295,7335506974829572785,12434267847130852559,17351751191288209227,2007652005231086365,11322891418113993486]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_64 : List (List Nat) := [[w603,w3,w4,w2,w20,w470],[w603,w3,w4,w60,w20,w62],[w65,w603,w3,w4,w60,w20],[w3,w4,w225,w20,w45,w63],[w89,w3,w4,w225,w20,w63],[w3,w4,w2,w225,w60,w63],[w107,w3,w4,w2,w225,w63],[w3,w222,w20,w45,w63],[w223,w3,w4,w20,w45,w63],[w223,w3,w4,w20,w63],[w89,w3,w177,w234,w20,w63],[w89,w3,w233,w234,w20,w63],[w89,w3,w4,w234,w60],[w3,w2,w20,w61,w45,w63],[w604,w3,w4,w2,w60,w20],[w107,w3,w4,w2,w20,w470],[w3,w58,w4,w2,w60,w63],[w107,w3,w58,w4,w2,w63],[w58,w4,w2,w20,w150,w63],[w58,w4,w2,w60,w20,w63],[w58,w4,w2,w60,w63],[w107,w58,w4,w2,w20,w63],[w107,w58,w4,w2,w63],[w96,w4,w2,w20,w92,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_64 : LevelN true s16_T 5 s16_d_5_64 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 78 [12817047695639695826,7041574288261586421,16119524298102792630,14949082287320300417,12807869823091465470,13194264564563910129,5300485049327829425,17939679126504459279,14677758586611912556,17940888214707364086,12817070185181581164,578896469501]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_65 : List (List Nat) := [[w3,w2,w20,w92,w109,w63],[w235,w3,w2,w20,w92,w63],[w3,w4,w2,w60,w20,w92],[w107,w3,w4,w2,w20,w92],[w96,w3,w4,w2,w20,w92],[w96,w4,w2,w20,w92],[w3,w2,w20,w92,w109],[w235,w3,w2,w20,w92],[w27,w3,w4,w20,w92],[w3,w4,w2,w20,w92,w108],[w604,w3,w4,w2,w20,w92],[w106,w3,w32,w4,w20,w63],[w106,w3,w4,w20,w62,w63],[w106,w107,w3,w4,w2,w60],[w106,w3,w2,w60,w61,w63],[w240,w106,w3,w2,w60,w63],[w106,w3,w4,w60,w62,w63],[w106,w3,w4,w62,w63],[w3,w32,w4,w373,w20,w63],[w3,w177,w2,w20,w108,w63],[w3,w177,w237,w2,w20,w63],[w89,w3,w177,w2,w60,w20],[w3,w177,w2,w60,w20],[w3,w233,w2,w20,w108,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_65 : LevelN true s16_T 5 s16_d_5_65 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 153 [1125011630257725340,16725804631030442432,1871206733355036541,2161105229949546934,7908813977710098135,16080656946011988456,16107243376144777665,1052762531198255248,15886182273766375903,18001382349884660846,1971483695691811869,13969897883179555740,7020941127930617330,6637727572519853291,10322727118361375199,17416070032846090687,716556958545197853,12947034792371834683,17996910999100013361,13166777919620188445,14926893725553272566,16103851727400175101,18357199692627410113,13817570489117052896,3526]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_66 : List (List Nat) := [[w3,w233,w237,w2,w20,w63],[w89,w3,w233,w2,w60,w20],[w89,w181,w4,w2,w20,w63],[w89,w3,w4,w2,w60,w108],[w306,w4,w2,w20,w108,w63],[w181,w4,w2,w20,w108,w63],[w3,w4,w2,w60,w20,w108],[w89,w3,w4,w237,w2,w60],[w89,w3,w2,w60,w20,w61],[w240,w89,w3,w2,w60,w20],[w89,w3,w4,w60,w20,w62],[w65,w89,w3,w4,w60,w20],[w3,w2,w20,w113,w61,w63],[w3,w4,w20,w113,w62,w63],[w65,w3,w4,w20,w113,w63],[w3,w2,w20,w61,w62,w63],[w3,w20,w61,w62,w63],[w65,w3,w20,w61,w63],[w240,w3,w2,w20,w62,w63],[w240,w3,w20,w62,w63],[w240,w65,w3,w20,w63],[w65,w3,w4,w20,w62,w63],[w604,w3,w4,w60,w20,w62],[w55,w4,w2,w60,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_66 : LevelN true s16_T 5 s16_d_5_66 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 91 [16112786547071022799,1994001655168733121,8028816660128387551,1979826483320537521,15861099243260465631,7980905492759134623,2663993657471917981,1953286933400084331,17415923067901297231,2097862805216267293,15110060366398167835,17357356585016875479,17641126826071766012,16099365705435847449,721]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_67 : List (List Nat) := [[w65,w55,w4,w60,w20,w63],[w65,w306,w4,w60,w20,w63],[w65,w3,w4,w60,w20,w92],[w107,w609,w4,w2,w20,w63],[w58,w4,w2,w20,w611,w57],[w3,w4,w2,w20,w611,w188],[w58,w4,w2,w612,w20,w57],[w3,w4,w2,w612,w20,w188],[w3,w4,w410,w2,w138,w57],[w129,w3,w4,w2,w138,w57],[w129,w94,w3,w4,w2,w57],[w46,w3,w4,w274,w20,w57],[w3,w4,w274,w20,w57],[w129,w3,w4,w2,w20,w613],[w129,w3,w4,w2,w112,w20],[w3,w407,w4,w2,w59,w20],[w53,w3,w4,w249,w20,w57],[w510,w3,w4,w59,w20,w57],[w3,w4,w59,w249,w112,w20],[w3,w4,w59,w20,w255,w57],[w16,w3,w4,w20,w136,w57],[w37,w4,w2,w59,w20,w57],[w3,w4,w59,w112,w20,w45],[w3,w58,w4,w59,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_67 : LevelN true s16_T 5 s16_d_5_67 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 34 [14095594332488126415,15691017874755680217,11111289968141344249,2833009550070887003,149287839]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_68 : List (List Nat) := [[w58,w4,w59,w20,w57],[w124,w106,w3,w4,w59,w20],[w3,w4,w2,w112,w20,w136],[w124,w53,w3,w4,w2,w20],[w3,w4,w2,w59,w20,w113],[w3,w4,w2,w138,w139,w57],[w614,w3,w4,w2,w138,w57],[w175,w116,w3,w4,w20,w57],[w94,w3,w4,w2,w139,w57],[w116,w3,w4,w142,w20,w57],[w46,w615,w3,w4,w2,w20],[w74,w46,w116,w3,w4,w20],[w46,w117,w3,w4,w2,w20],[w46,w116,w3,w4,w263,w20],[w46,w3,w4,w2,w402,w138],[w118,w46,w3,w4,w2,w138],[w46,w3,w4,w2,w553,w138],[w46,w3,w4,w2,w554,w138],[w46,w3,w4,w2,w20,w558],[w3,w407,w4,w2,w20,w138],[w3,w4,w2,w255,w138,w57],[w3,w4,w616,w2,w138,w57],[w3,w4,w2,w20,w617,w57],[w3,w4,w618,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_68 : LevelN true s16_T 5 s16_d_5_68 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 25 [11501381976117006815,12474402322192866803,2158623959727954792,6259127464381]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_69 : List (List Nat) := [[w37,w4,w2,w20,w138,w57],[w3,w4,w2,w112,w138,w38],[w41,w3,w4,w2,w112,w138],[w3,w4,w619,w20,w138,w57],[w272,w3,w4,w20,w138,w57],[w3,w2,w222,w20,w138,w57],[w58,w4,w2,w20,w138,w57],[w106,w175,w3,w4,w20,w57],[w3,w4,w456,w20,w136,w57],[w412,w175,w3,w4,w20,w57],[w175,w3,w4,w2,w112,w20],[w3,w4,w2,w20,w138,w113],[w546,w3,w4,w2,w20,w138],[w552,w46,w3,w4,w142,w20],[w408,w94,w3,w4,w2,w20],[w46,w94,w3,w4,w2,w402],[w118,w46,w94,w3,w4,w2],[w620,w94,w3,w4,w2,w20],[w46,w621,w3,w4,w2,w20],[w46,w94,w3,w4,w2,w553],[w46,w94,w3,w4,w2,w554],[w16,w3,w4,w142,w20,w57],[w94,w4,w2,w276,w20,w57],[w545,w94,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_69 : LevelN true s16_T 5 s16_d_5_69 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 20 [15123031602254738274,16073701094504042300,6376913]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_70 : List (List Nat) := [[w74,w94,w3,w4,w2,w20],[w3,w622,w4,w2,w20,w57],[w94,w67,w4,w2,w20,w57],[w94,w3,w4,w2,w255,w57],[w16,w94,w3,w2,w20,w256],[w97,w94,w3,w4,w2,w20],[w118,w94,w3,w4,w2],[w94,w3,w623,w4,w2,w20],[w94,w3,w4,w2,w119,w20],[w94,w3,w4,w2,w20,w403],[w94,w58,w4,w2,w20,w57],[w572,w94,w3,w4,w2,w20],[w94,w3,w624,w4,w2,w20],[w94,w3,w207,w4,w2,w20],[w94,w3,w4,w71,w2,w20],[w94,w3,w71,w2,w20],[w94,w3,w4,w2,w20,w195],[w66,w3,w4,w249,w20,w57],[w49,w3,w4,w249,w20,w57],[w3,w4,w2,w625,w20,w57],[w46,w4,w2,w285,w20,w57],[w626,w3,w4,w2,w20,w57],[w46,w4,w2,w249,w20,w113],[w46,w84,w4,w2,w249,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_70 : LevelN true s16_T 5 s16_d_5_70 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 40 [15123066786608841183,3390677299454061326,964379509798163454,1004310104199003711,7052518397870989114,1005712161408687614,13758644676]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_71 : List (List Nat) := [[w627,w3,w4,w20,w45,w57],[w46,w67,w4,w20,w45,w57],[w628,w3,w4,w2,w20,w57],[w46,w3,w2,w20,w255,w256],[w3,w4,w629,w2,w20,w57],[w16,w46,w3,w20,w45,w256],[w16,w66,w3,w4,w20,w57],[w334,w137,w3,w4,w2,w20],[w239,w137,w3,w4,w2,w20],[w630,w37,w46,w4,w2,w20],[w37,w46,w631,w4,w2,w20],[w334,w37,w46,w4,w2,w20],[w37,w46,w4,w2,w112,w20],[w239,w37,w46,w4,w2,w20],[w46,w3,w2,w402,w20,w38],[w46,w207,w4,w2,w20,w38],[w46,w3,w4,w632,w2,w20],[w46,w4,w2,w20,w113,w38],[w46,w3,w4,w20,w38,w72],[w46,w84,w4,w2,w20,w38],[w418,w3,w4,w2,w112,w20],[w633,w46,w3,w4,w2,w20],[w41,w46,w207,w4,w2,w20],[w41,w46,w4,w2,w20,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_71 : LevelN true s16_T 5 s16_d_5_71 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 46 [17432622654538259957,13204024086505668125,16275852668757288769,17445877272432820853,17547679871930748726,8224504440920628765,540]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_72 : List (List Nat) := [[w41,w46,w3,w4,w20,w72],[w66,w3,w4,w2,w20,w256],[w46,w3,w4,w2,w20,w634],[w46,w3,w4,w2,w635,w20],[w46,w4,w2,w402,w20,w253],[w46,w4,w2,w20,w253],[w46,w3,w2,w402,w20,w121],[w46,w3,w4,w402,w20,w261],[w46,w3,w4,w20,w261],[w262,w46,w3,w4,w402,w20],[w636,w46,w4,w2,w20],[w46,w637,w4,w2,w20,w45],[w27,w46,w637,w4,w2,w20],[w400,w66,w3,w4,w2,w20],[w3,w4,w600,w20,w45,w57],[w124,w3,w4,w2,w600,w20],[w46,w4,w225,w20,w45,w57],[w46,w4,w2,w225,w20,w638],[w46,w4,w2,w225,w20,w123],[w124,w46,w4,w2,w225,w20],[w46,w3,w222,w20,w45,w57],[w223,w46,w3,w4,w20,w57],[w639,w46,w3,w4,w2,w20],[w46,w3,w4,w234,w263,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_72 : LevelN true s16_T 5 s16_d_5_72 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 61 [11393530068039769586,18145530381291777915,2158129890246057245,16083602820122508190,2109075384260746465,9443603327255191027,14944134682839116651,17158136794972036596,4142883006427574]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_73 : List (List Nat) := [[w296,w66,w3,w4,w2,w20],[w66,w3,w4,w2,w20,w123],[w239,w66,w3,w4,w2,w20],[w236,w3,w4,w20,w45,w57],[w46,w3,w640,w4,w20,w45],[w572,w46,w3,w4,w20,w45],[w46,w3,w4,w430,w20,w45],[w46,w3,w4,w573,w20,w45],[w46,w3,w4,w554,w20,w45],[w46,w3,w4,w20,w641,w45],[w46,w4,w2,w20,w113,w45],[w46,w3,w2,w20,w121,w45],[w122,w46,w3,w4,w2,w20],[w46,w84,w4,w2,w20,w45],[w49,w3,w4,w2,w20,w123],[w124,w49,w3,w4,w2,w20],[w46,w58,w4,w2,w20,w70],[w46,w58,w4,w2,w20,w123],[w124,w46,w58,w4,w2,w20],[w106,w236,w3,w4,w20,w57],[w106,w74,w46,w3,w4,w20],[w307,w236,w3,w4,w2,w20],[w236,w3,w4,w2,w112,w20],[w124,w236,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_73 : LevelN true s16_T 5 s16_d_5_73 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 31 [16140371051025275697,11457256467989442801,2242221559321422579,2159915332556588975,1005181355439546159,5013]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_74 : List (List Nat) := [[w27,w46,w4,w2,w20,w113],[w27,w46,w3,w2,w20,w121],[w46,w3,w4,w2,w20,w642],[w643,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w20,w264],[w46,w4,w2,w20,w264],[w46,w3,w2,w20,w265],[w46,w3,w103,w4,w2,w20],[w46,w103,w4,w2,w20],[w644,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w20,w645],[w46,w207,w4,w646,w2,w20],[w46,w207,w4,w2,w20,w368],[w390,w46,w207,w4,w2,w20],[w46,w3,w4,w258,w2,w20],[w257,w46,w3,w4,w2,w20],[w491,w46,w3,w71,w2,w20],[w46,w3,w258,w71,w2,w20],[w257,w46,w3,w71,w2,w20],[w647,w3,w4,w2,w20,w195],[w46,w4,w2,w20,w113,w648],[w649,w46,w4,w2,w20,w113],[w46,w4,w2,w20,w113,w174],[w317,w46,w4,w2,w20,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_74 : LevelN true s16_T 5 s16_d_5_74 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 58 [12914351336090797104,3783289629359958843,17546252962856730852,9510790905279299357,1137215320808808927,18136987398226174431,239292505911]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_75 : List (List Nat) := [[w317,w46,w4,w2,w20],[w650,w46,w3,w2,w20,w121],[w46,w4,w20,w72,w174],[w591,w46,w4,w20,w72],[w651,w46,w84,w4,w2,w20],[w166,w46,w84,w4,w2,w20],[w166,w46,w4,w2,w20],[w90,w3,w68,w2,w20,w38],[w90,w3,w4,w2,w652,w20],[w128,w90,w3,w4,w2,w20],[w90,w3,w4,w2,w20,w653],[w129,w90,w3,w4,w2,w20],[w46,w3,w4,w410,w2,w138],[w129,w46,w3,w4,w2,w138],[w46,w94,w3,w4,w410,w2],[w129,w46,w94,w3,w4,w2],[w94,w3,w68,w654,w2,w20],[w94,w3,w4,w2,w20,w653],[w16,w94,w3,w68,w2,w20],[w94,w3,w68,w2,w20,w38],[w94,w3,w4,w2,w652,w20],[w128,w94,w3,w4,w2,w20],[w94,w3,w4,w410,w68,w2],[w129,w94,w3,w4,w68,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_75 : LevelN true s16_T 5 s16_d_5_75 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 60 [9476567513824420625,17428792996612244280,12337755777360018616,12618508572432134623,13627327526047178523,6481158001522762481,9293101681071820335,249568185741791]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_76 : List (List Nat) := [[w129,w94,w3,w4,w2,w20],[w129,w94,w3,w4,w2],[w46,w67,w68,w2,w20],[w46,w3,w68,w2,w20,w255],[w16,w46,w3,w68,w20,w45],[w37,w46,w68,w2,w20],[w46,w3,w410,w2,w20,w38],[w46,w3,w4,w2,w655,w20],[w273,w46,w3,w4,w2,w20],[w46,w4,w68,w2,w20,w253],[w46,w3,w4,w68,w274,w20],[w46,w4,w410,w2,w20,w253],[w46,w3,w410,w143,w2,w20],[w46,w3,w4,w410,w274,w20],[w46,w3,w4,w274,w20],[w275,w46,w3,w4,w410,w20],[w272,w46,w3,w4,w20],[w66,w3,w4,w68,w2,w20],[w46,w3,w4,w130,w2,w20],[w46,w3,w4,w656,w2,w20],[w94,w3,w4,w2,w131,w20],[w94,w3,w4,w2,w20,w132],[w46,w3,w4,w2,w132,w45],[w27,w46,w3,w4,w2,w132]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_76 : LevelN true s16_T 5 s16_d_5_76 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 73 [12682945787441377759,2513840582519874289,17428790932286153352,8007998469107277581,9291895507040349683,3312313975381619167,17848894380346367824,8083384431894097965,3590216484983649821,13771435309808354015,12744927125755078047,8456240058165]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_77 : List (List Nat) := [[w46,w3,w4,w133,w2,w45],[w27,w46,w3,w4,w133,w2],[w94,w3,w657,w4,w2,w20],[w46,w3,w4,w134,w2,w20],[w411,w66,w3,w4,w2,w20],[w658,w46,w3,w4,w2,w20],[w90,w3,w4,w59,w249,w20],[w90,w3,w4,w59,w20,w45],[w90,w3,w4,w2,w20,w136],[w94,w3,w4,w59,w142,w20],[w399,w94,w3,w4,w59,w20],[w94,w3,w4,w2,w20,w136],[w49,w94,w3,w4,w2,w20],[w94,w4,w2,w59,w20,w99],[w94,w3,w4,w59,w249,w20],[w16,w94,w3,w4,w59,w20],[w659,w94,w3,w4,w2,w20],[w94,w3,w4,w59,w20,w45],[w106,w94,w3,w4,w59,w20],[w53,w94,w3,w4,w2,w20],[w46,w3,w59,w249,w20,w38],[w53,w46,w3,w4,w249,w20],[w510,w46,w3,w4,w59,w20],[w46,w67,w4,w59,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_77 : LevelN true s16_T 5 s16_d_5_77 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 37 [3310948029750096095,7638914144036642688,17922224379417458495,9236311553595125805,10025224836955895151,17429687219364726786,581677]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_78 : List (List Nat) := [[w46,w3,w4,w59,w20,w255],[w16,w46,w3,w4,w20,w136],[w46,w3,w4,w2,w20,w660],[w46,w3,w4,w661,w2,w20],[w659,w46,w3,w4,w20,w45],[w137,w3,w4,w2,w59,w20],[w37,w46,w4,w2,w59,w20],[w420,w46,w3,w4,w59,w20],[w46,w3,w4,w662,w20,w45],[w46,w3,w58,w4,w59,w20],[w46,w58,w4,w59,w20],[w46,w3,w4,w529,w59,w20],[w106,w663,w46,w3,w4,w20],[w46,w3,w2,w277,w20],[w94,w3,w4,w120,w2,w20],[w46,w3,w4,w280,w2,w20],[w279,w46,w3,w4,w2,w20],[w94,w3,w120,w2,w20],[w491,w46,w3,w120,w2,w20],[w46,w3,w280,w120,w2,w20],[w279,w46,w3,w120,w2,w20],[w94,w3,w4,w2,w20,w91],[w94,w3,w664,w4,w2,w20],[w46,w3,w4,w2,w425,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_78 : LevelN true s16_T 5 s16_d_5_78 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 62 [2833010319553200863,2158406317003721202,1035547736382038014,1359901237361299935,1237919183043856240,1237909502222922207,4746723767205429367,9453387610549323004,1137215260947780319,666432643994335]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_79 : List (List Nat) := [[w372,w137,w3,w4,w2,w20],[w372,w37,w46,w4,w2,w20],[w426,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w138,w139],[w46,w614,w3,w4,w2,w138],[w175,w46,w116,w3,w4,w20],[w46,w94,w3,w4,w2,w139],[w46,w614,w94,w3,w4,w2],[w46,w116,w3,w4,w142,w20],[w46,w3,w4,w665,w20,w45],[w46,w3,w4,w249,w20,w139],[w46,w614,w3,w4,w20,w45],[w46,w666,w3,w4,w20,w45],[w366,w46,w116,w3,w4,w20],[w650,w46,w3,w143,w2,w20],[w46,w3,w143,w2,w20,w45],[w27,w46,w3,w143,w2,w20],[w46,w4,w281,w20,w174],[w46,w3,w4,w281,w20,w38],[w41,w46,w3,w4,w281,w20],[w144,w3,w4,w2,w20,w138],[w144,w3,w4,w2,w20],[w90,w3,w4,w2,w138,w38],[w41,w90,w3,w4,w2,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_79 : LevelN true s16_T 5 s16_d_5_79 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 34 [17518192358408183671,17893133303809176033,17501976855639743501,17302259670422610221,4129160895]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_80 : List (List Nat) := [[w667,w90,w3,w4,w2,w20],[w175,w90,w3,w4,w2,w20],[w90,w37,w46,w4,w2,w20],[w90,w418,w3,w4,w2,w20],[w46,w3,w98,w4,w2,w20],[w90,w236,w3,w4,w2,w20],[w667,w94,w3,w4,w2,w20],[w175,w94,w3,w4,w2,w20],[w46,w3,w4,w502,w20,w138],[w167,w46,w3,w4,w20,w138],[w668,w3,w4,w2,w20,w138],[w46,w67,w4,w2,w20,w138],[w46,w3,w4,w2,w255,w138],[w46,w3,w4,w616,w2,w138],[w46,w3,w4,w2,w20,w617],[w46,w3,w4,w618,w2,w20],[w137,w3,w4,w2,w20,w138],[w37,w46,w4,w2,w20,w138],[w46,w669,w4,w2,w20,w138],[w46,w3,w4,w619,w20,w138],[w272,w46,w3,w4,w20,w138],[w46,w4,w2,w225,w20,w138],[w46,w3,w2,w222,w20,w138],[w533,w46,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_80 : LevelN true s16_T 5 s16_d_5_80 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 29 [1953543188341240767,1004455514708312519,16101562046445515669,11464777570356063746,5]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_81 : List (List Nat) := [[w66,w3,w4,w2,w20,w138],[w49,w3,w4,w2,w20,w138],[w46,w58,w4,w2,w20,w138],[w106,w175,w46,w3,w4,w20],[w46,w4,w2,w670,w20,w138],[w46,w3,w4,w456,w20,w136],[w46,w671,w4,w2,w20,w138],[w412,w175,w46,w3,w4,w20],[w94,w3,w4,w672,w2,w20],[w94,w3,w4,w2,w146,w20],[w94,w144,w3,w4,w2,w20],[w147,w668,w3,w4,w2,w20],[w147,w137,w3,w4,w2,w20],[w147,w37,w46,w4,w2,w20],[w147,w66,w3,w4,w2,w20],[w673,w46,w94,w4,w2,w20],[w418,w94,w3,w4,w2,w20],[w94,w3,w4,w2,w600,w20],[w46,w94,w282,w4,w2,w20],[w46,w94,w3,w283,w2,w20],[w46,w674,w3,w4,w142,w20],[w16,w46,w3,w4,w142,w20],[w46,w3,w4,w234,w142,w20],[w236,w94,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_81 : LevelN true s16_T 5 s16_d_5_81 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 40 [3922466981962554097,17538976963378787899,17428824033957306338,1274834873629176394,3312011794759888369,1360000423516364689,85003325007801852,1]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_82 : List (List Nat) := [[w663,w399,w46,w3,w4,w20],[w46,w94,w4,w2,w276,w20],[w627,w94,w3,w4,w2,w20],[w46,w3,w622,w4,w2,w20],[w46,w675,w3,w4,w2,w20],[w46,w94,w67,w4,w2,w20],[w46,w94,w3,w4,w2,w255],[w46,w94,w3,w4,w616,w2],[w37,w46,w94,w4,w2,w20],[w46,w94,w4,w2,w225,w20],[w46,w94,w3,w2,w222,w20],[w46,w94,w58,w4,w2,w20],[w46,w3,w4,w2,w20,w676],[w46,w677,w3,w4,w2,w20],[w46,w668,w3,w2,w20,w38],[w46,w668,w3,w4,w20,w45],[w46,w3,w249,w20,w38,w45],[w46,w3,w2,w678,w20,w38],[w46,w66,w3,w4,w249,w20],[w46,w3,w4,w678,w20,w45],[w46,w49,w3,w4,w249,w20],[w49,w3,w4,w249,w20],[w46,w3,w4,w2,w625,w20],[w46,w4,w2,w285,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_82 : LevelN true s16_T 5 s16_d_5_82 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 51 [206927676802011871,207129427669233147,7931647553313905420,1359850349524620655,1004804850705189935,1088895343787897540,1359880467342542440,49487384030159]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_83 : List (List Nat) := [[w46,w679,w3,w4,w2,w20],[w511,w46,w4,w2,w20],[w46,w626,w3,w4,w2,w20],[w626,w3,w4,w2,w20],[w46,w680,w3,w4,w2,w20],[w680,w3,w4,w2,w20],[w46,w627,w3,w4,w20,w45],[w46,w67,w4,w2,w20,w496],[w681,w46,w67,w4,w2,w20],[w46,w67,w4,w20,w45],[w46,w628,w3,w4,w2,w20],[w46,w3,w4,w629,w2,w20],[w46,w3,w4,w616,w20,w45],[w46,w3,w4,w330,w20,w45],[w16,w46,w66,w3,w4,w20],[w46,w3,w4,w259,w20,w38],[w37,w46,w137,w4,w2,w20],[w37,w46,w669,w4,w2,w20],[w37,w46,w4,w2,w287,w20],[w46,w4,w2,w287,w20],[w417,w37,w46,w4,w2,w20],[w37,w46,w4,w2,w20,w45],[w27,w37,w46,w4,w2,w20],[w46,w418,w3,w2,w20,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_83 : LevelN true s16_T 5 s16_d_5_83 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 62 [9291722360092823105,2572051907157111620,3175088270869670988,2765740213891105503,5628922428818268895,1094871079701344583,248276536327875633]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_84 : List (List Nat) := [[w46,w3,w4,w600,w20,w45],[w46,w3,w4,w225,w20,w45],[w46,w4,w225,w20,w45],[w23,w46,w4,w2,w225,w20],[w46,w3,w4,w222,w20,w45],[w46,w3,w222,w20,w45],[w223,w46,w3,w4,w20,w45],[w223,w46,w3,w4,w20],[w46,w682,w3,w4,w2,w20],[w46,w236,w3,w4,w20,w45],[w46,w3,w4,w571,w20,w45],[w49,w3,w4,w2,w20,w70],[w49,w4,w2,w20,w70],[w49,w3,w4,w2,w20,w136],[w46,w58,w4,w2,w20,w150],[w27,w223,w46,w3,w4,w20],[w106,w46,w236,w3,w4,w20],[w106,w46,w3,w32,w4,w20],[w27,w286,w46,w4,w2,w20],[w46,w683,w3,w4,w2,w20],[w286,w46,w4,w2,w20],[w684,w3,w20,w38,w45,w57],[w3,w2,w285,w20,w38,w57],[w3,w4,w285,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_84 : LevelN true s16_T 5 s16_d_5_84 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 44 [7039613710970403643,10439172559230579126,1006100568188919291,18248831791965202628,2512977934435728653,8413625853234004274,16136729456212631372,40994]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_85 : List (List Nat) := [[w3,w208,w4,w2,w20,w685],[w686,w3,w208,w4,w2,w20],[w3,w4,w2,w20,w687],[w510,w3,w4,w20,w72,w57],[w688,w3,w4,w2,w20,w57],[w3,w4,w2,w689,w20,w57],[w690,w3,w4,w20,w72,w57],[w288,w3,w4,w2,w112,w57],[w288,w239,w3,w4,w2,w57],[w366,w67,w4,w20,w45,w57],[w691,w3,w4,w20,w45,w57],[w3,w4,w2,w20,w692,w57],[w3,w67,w4,w20,w72,w57],[w84,w67,w4,w2,w20,w57],[w228,w3,w2,w20,w255,w57],[w3,w2,w112,w20,w255,w256],[w3,w2,w20,w693,w255,w256],[w3,w4,w20,w255,w72,w57],[w3,w4,w694,w20,w45,w57],[w16,w228,w3,w230,w20,w57],[w16,w3,w230,w20,w57],[w16,w228,w3,w20,w45,w57],[w16,w228,w3,w2,w112,w20],[w16,w3,w112,w20,w45,w256]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_85 : LevelN true s16_T 5 s16_d_5_85 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 48 [4634450560576770093,5945391115234586100,11795903112575001311,3708465750464454411,16085489763554888459,3312717343996377122,397218]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_86 : List (List Nat) := [[w3,w2,w20,w289,w256],[w16,w3,w2,w20,w113,w256],[w3,w4,w695,w20,w45,w57],[w3,w4,w330,w20,w150,w57],[w366,w3,w4,w330,w20,w57],[w3,w4,w330,w20,w472,w57],[w605,w3,w4,w330,w20,w57],[w3,w4,w696,w20,w45,w57],[w3,w4,w20,w289,w45,w57],[w697,w3,w4,w20,w45,w57],[w3,w4,w698,w2,w20,w57],[w317,w16,w3,w4,w20,w57],[w699,w3,w4,w2,w20,w57],[w166,w16,w3,w4,w20,w57],[w37,w3,w4,w259,w20,w57],[w37,w32,w4,w2,w20,w57],[w700,w3,w4,w2,w20,w57],[w260,w3,w4,w2,w20,w57],[w37,w4,w2,w20,w113,w57],[w37,w3,w4,w20,w72,w57],[w228,w3,w2,w112,w20,w38],[w3,w2,w20,w113,w38,w256],[w3,w2,w20,w253,w38,w57],[w3,w20,w38,w261,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_86 : LevelN true s16_T 5 s16_d_5_86 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 45 [16763011306786615768,11906155269631903600,3136108227470172895,17666314354359294849,1995708107910241821,5700210186696974187,2708]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_87 : List (List Nat) := [[w155,w3,w4,w20,w195,w57],[w155,w334,w3,w4,w112,w20],[w3,w4,w2,w701,w20,w57],[w3,w702,w4,w2,w703,w20],[w366,w702,w4,w2,w20,w57],[w3,w704,w4,w2,w20,w57],[w3,w705,w4,w2,w20,w57],[w3,w702,w4,w20,w72,w57],[w706,w3,w4,w2,w20,w57],[w633,w3,w4,w2,w112,w20],[w707,w3,w4,w2,w20,w57],[w3,w4,w2,w230,w112,w20],[w228,w3,w4,w585,w20,w57],[w385,w3,w4,w2,w291,w57],[w228,w3,w4,w2,w112,w291],[w3,w4,w2,w112,w20,w291],[w524,w292,w3,w4,w2,w57],[w228,w292,w3,w4,w2,w112],[w708,w3,w4,w2,w20,w57],[w709,w3,w4,w2,w20,w57],[w366,w228,w4,w2,w20,w57],[w228,w3,w4,w2,w20,w472],[w710,w3,w4,w2,w20,w57],[w711,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_87 : LevelN true s16_T 5 s16_d_5_87 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 28 [16087239698903512139,16103169896022406946,3311521179188809250,86893664754]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_88 : List (List Nat) := [[w293,w3,w4,w2,w112,w20],[w228,w4,w2,w112,w20,w113],[w228,w4,w2,w20,w113],[w228,w3,w2,w112,w20,w121],[w228,w3,w4,w112,w20,w72],[w294,w228,w3,w4,w112,w20],[w712,w3,w4,w2,w112,w20],[w118,w3,w4,w2,w20,w472],[w713,w3,w4,w2,w112,w20],[w97,w3,w4,w2,w20,w113],[w97,w3,w4,w112,w20,w72],[w3,w2,w20,w113,w121,w256],[w3,w4,w20,w113,w72,w256],[w294,w3,w4,w20,w113,w256],[w714,w3,w4,w2,w20,w113],[w118,w3,w4,w2,w20,w113],[w293,w3,w4,w2,w20,w113],[w714,w3,w2,w20,w121],[w713,w3,w4,w112,w20,w72],[w294,w714,w3,w4,w20],[w3,w2,w20,w253,w121,w57],[w3,w4,w20,w253,w261,w57],[w262,w3,w4,w20,w253,w57],[w3,w20,w121,w261,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_88 : LevelN true s16_T 5 s16_d_5_88 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 64 [12840570761054794463,16297951125853908471,2512887843223708383,2464277150873962427,3665669709754479327,17568546339792029652,16083249203939058477,12804889443621008434,15110654067078278641,1945576127073911011,13538347450785455899,2597199345]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_89 : List (List Nat) := [[w3,w4,w2,w20,w715,w57],[w636,w3,w4,w2,w112,w20],[w3,w4,w716,w20,w57],[w717,w3,w4,w2,w20,w718],[w717,w3,w4,w2,w112,w20],[w3,w719,w4,w2,w20,w57],[w3,w720,w4,w2,w20,w57],[w3,w4,w119,w112,w20,w45],[w3,w4,w2,w119,w20,w113],[w295,w3,w4,w2,w112,w20],[w721,w3,w4,w2,w112,w20],[w3,w4,w2,w20,w403,w113],[w722,w4,w225,w20,w45,w57],[w366,w4,w225,w20,w45,w57],[w3,w4,w723,w20,w45,w57],[w724,w3,w4,w20,w45,w57],[w3,w4,w2,w225,w51,w57],[w3,w4,w225,w20,w72,w57],[w164,w4,w2,w225,w20,w57],[w725,w3,w4,w2,w20,w57],[w199,w4,w2,w225,w20,w57],[w3,w4,w263,w225,w20,w57],[w722,w3,w222,w20,w45,w57],[w3,w222,w20,w45,w150,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_89 : LevelN true s16_T 5 s16_d_5_89 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 29 [1085809596511487665,3312207507806674806,16088641670050078563,7091761823457]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_90 : List (List Nat) := [[w726,w3,w222,w20,w45,w57],[w366,w3,w222,w20,w45,w57],[w3,w222,w20,w472,w45,w57],[w605,w3,w222,w20,w45,w57],[w3,w2,w222,w20,w113,w57],[w3,w222,w20,w72,w57],[w727,w3,w199,w4,w2,w20],[w296,w3,w4,w234,w20,w45],[w223,w722,w3,w4,w20,w57],[w223,w3,w4,w20,w150,w57],[w530,w3,w4,w20,w45,w57],[w3,w4,w728,w20,w45,w57],[w3,w4,w234,w20,w45,w297],[w726,w223,w3,w4,w20,w57],[w223,w366,w3,w4,w20,w57],[w3,w157,w4,w20,w45,w57],[w223,w3,w4,w20,w472,w57],[w605,w223,w3,w4,w20,w57],[w729,w223,w3,w4,w20,w57],[w223,w3,w157,w4,w20,w57],[w724,w223,w3,w4,w20,w57],[w223,w730,w3,w4,w20,w57],[w731,w223,w3,w4,w20,w57],[w223,w3,w4,w732,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_90 : LevelN true s16_T 5 s16_d_5_90 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 43 [14175787010454303930,7146633944876414860,3310626844830020319,12264110489788065171,1966847469096475467,12408225231685759711,75]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_91 : List (List Nat) := [[w3,w4,w733,w20,w45,w57],[w552,w296,w3,w4,w20,w45],[w734,w296,w3,w4,w2,w20],[w296,w116,w3,w4,w20,w45],[w735,w4,w2,w20,w57],[w736,w3,w4,w20,w45,w57],[w722,w86,w4,w20,w45,w57],[w722,w3,w4,w20,w641,w57],[w722,w421,w4,w2,w20,w57],[w366,w568,w4,w2,w20,w57],[w737,w3,w4,w20,w45,w57],[w366,w86,w4,w20,w45,w57],[w366,w421,w4,w2,w20,w57],[w738,w3,w4,w2,w20,w57],[w366,w4,w2,w20,w113,w57],[w366,w3,w2,w20,w121,w57],[w366,w199,w4,w2,w20,w57],[w565,w3,w568,w4,w20,w57],[w286,w3,w4,w20,w45,w57],[w300,w3,w4,w112,w20,w45],[w572,w3,w4,w112,w20,w45],[w572,w3,w4,w20,w472,w45],[w3,w4,w20,w113,w45,w401],[w122,w3,w4,w20,w45,w401]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_91 : LevelN true s16_T 5 s16_d_5_91 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 21 [13075906528827371354,2512763288058288963,1023126269734366706]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_92 : List (List Nat) := [[w3,w4,w20,w264,w45,w57],[w3,w20,w265,w45,w57],[w739,w3,w4,w20,w45,w57],[w86,w4,w20,w397,w45,w57],[w740,w86,w4,w20,w45,w57],[w736,w86,w4,w20,w45,w57],[w737,w86,w4,w20,w45,w57],[w3,w4,w20,w645,w45,w57],[w3,w71,w2,w112,w20,w45],[w3,w4,w2,w112,w195,w45],[w3,w20,w121,w72,w45,w57],[w122,w3,w2,w20,w121,w57],[w162,w3,w20,w72,w45,w57],[w162,w122,w3,w2,w20,w57],[w122,w3,w4,w20,w72,w57],[w55,w4,w112,w20,w45,w57],[w122,w239,w3,w4,w2,w20],[w605,w122,w3,w4,w2,w20],[w3,w741,w4,w2,w20,w57],[w74,w3,w4,w112,w20,w45],[w305,w3,w4,w2,w20,w45],[w742,w3,w4,w2,w20,w45],[w3,w248,w2,w112,w20,w45],[w164,w3,w4,w2,w20,w472]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_92 : LevelN true s16_T 5 s16_d_5_92 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 35 [13448014427871764959,121603853428958707,4734668917852623280,4278699679325206031,59]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_93 : List (List Nat) := [[w743,w3,w4,w2,w20],[w605,w3,w199,w4,w2,w20],[w124,w3,w161,w4,w2,w20],[w744,w3,w4,w2,w20],[w96,w3,w4,w2,w20,w150],[w96,w3,w4,w2,w20,w70],[w48,w3,w58,w4,w2,w57],[w302,w58,w4,w2,w20,w70],[w3,w58,w4,w2,w60,w70],[w48,w3,w58,w4,w2,w70],[w96,w58,w4,w2,w20,w206],[w96,w3,w58,w304,w2,w20],[w96,w745,w3,w58,w2,w20],[w96,w3,w58,w4,w59,w20],[w58,w4,w2,w20,w113,w57],[w3,w58,w4,w20,w72,w57],[w164,w58,w4,w2,w20,w57],[w199,w58,w4,w2,w20,w57],[w58,w84,w4,w2,w20,w57],[w58,w4,w2,w20,w150,w70],[w96,w58,w4,w2,w20,w150],[w82,w58,w4,w20,w150,w57],[w58,w4,w2,w20,w746,w57],[w96,w58,w4,w2,w20,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_93 : LevelN true s16_T 5 s16_d_5_93 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 68 [3665653217112306399,2248408017618001791,17428767916873378678,16108564378152001346,3310782202491302466,4912857482176683828,3312038911665305606,12734113709744479044,4680724946068202755,18003637954755858272,1762375757106461]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_94 : List (List Nat) := [[w96,w4,w2,w20,w70],[w58,w4,w2,w112,w20,w70],[w239,w58,w4,w2,w20,w70],[w48,w58,w4,w2,w20,w57],[w48,w58,w4,w2,w57],[w58,w4,w2,w60,w20,w70],[w58,w4,w2,w60,w70],[w48,w58,w4,w2,w20,w70],[w48,w58,w4,w2,w70],[w58,w4,w2,w20,w405,w57],[w58,w4,w2,w20,w91,w57],[w96,w58,w4,w2,w20,w123],[w124,w96,w58,w4,w2,w20],[w96,w58,w304,w2,w20],[w96,w745,w58,w2,w20],[w96,w58,w4,w59,w20],[w96,w58,w4,w2,w20,w91],[w96,w94,w58,w4,w2,w20],[w58,w4,w2,w20,w747,w57],[w58,w4,w20,w72,w57],[w58,w4,w2,w112,w20,w123],[w181,w58,w4,w2,w20,w57],[w58,w741,w4,w2,w20,w57],[w124,w239,w58,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_94 : LevelN true s16_T 5 s16_d_5_94 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 85 [18003639542460342760,14217700811981878317,18003638975908828406,17780580370399794221,16132165222396834861,7828432607645191490,4818689578711532255,9928358130546075334,9349728893142099996,17899143908704839837,7406265237254408278,4818718847605280243,17594990391594871919]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_95 : List (List Nat) := [[w58,w103,w4,w2,w20,w57],[w306,w4,w20,w72,w57],[w306,w4,w2,w112,w20,w123],[w74,w306,w4,w20,w57],[w124,w239,w306,w4,w2,w20],[w302,w3,w4,w2,w20,w748],[w302,w94,w3,w4,w2,w20],[w3,w4,w2,w20,w206,w123],[w124,w3,w4,w2,w20,w206],[w164,w3,w4,w2,w20,w188],[w3,w199,w4,w2,w20,w188],[w3,w2,w20,w206,w187],[w213,w3,w2,w20,w206],[w3,w4,w2,w20,w195,w206],[w749,w3,w4,w2,w20,w188],[w3,w4,w2,w60,w20,w206],[w3,w4,w2,w20,w206,w368],[w508,w3,w4,w2,w20,w206],[w749,w3,w4,w2,w20,w206],[w3,w4,w2,w20,w188,w750],[w181,w3,w4,w2,w20,w188],[w223,w3,w32,w4,w20,w57],[w223,w33,w3,w4,w20,w57],[w106,w27,w307,w3,w4,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_95 : LevelN true s16_T 5 s16_d_5_95 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 62 [5971678815094343967,3310677521234996720,5971514918183165701,16079308555078000482,14537627312303592274,17296828418149889913,7373201678568674605,3831990793269498591,9596592142078116277,545503]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_96 : List (List Nat) := [[w106,w3,w4,w20,w113,w401],[w106,w3,w4,w20,w264,w57],[w106,w74,w3,w4,w112,w20],[w106,w305,w3,w4,w2,w20],[w106,w3,w751,w4,w20,w57],[w106,w303,w3,w4,w20,w57],[w752,w4,w2,w20,w57],[w286,w32,w4,w2,w20,w57],[w422,w32,w4,w2,w20,w57],[w3,w32,w2,w20,w121,w57],[w164,w32,w4,w2,w20,w57],[w307,w3,w4,w2,w20,w753],[w422,w33,w4,w2,w20,w57],[w286,w3,w4,w287,w20,w57],[w3,w4,w2,w754,w20],[w3,w199,w4,w2,w755,w20],[w27,w3,w71,w2,w112,w20],[w27,w3,w4,w2,w112,w195],[w3,w4,w2,w112,w20,w748],[w300,w3,w4,w2,w20,w113],[w300,w4,w2,w20,w113],[w572,w3,w4,w2,w20,w113],[w3,w2,w20,w113,w121,w401],[w162,w3,w2,w20,w113,w401]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_96 : LevelN true s16_T 5 s16_d_5_96 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 26 [304843094795335707,16107672814558855903,3756810622204228690,537537403401139]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_97 : List (List Nat) := [[w3,w4,w20,w113,w72,w401],[w294,w3,w4,w20,w113,w401],[w756,w3,w4,w2,w20,w113],[w431,w3,w4,w2,w20,w113],[w757,w3,w4,w2,w20,w113],[w162,w756,w3,w2,w20],[w756,w3,w4,w20,w72],[w3,w2,w20,w264,w265,w57],[w758,w3,w2,w20,w264,w57],[w3,w4,w20,w264,w72,w57],[w759,w3,w2,w20,w265,w57],[w3,w20,w265,w72,w57],[w491,w207,w4,w2,w20,w57],[w491,w207,w71,w2,w20,w57],[w124,w3,w207,w71,w2,w20],[w124,w3,w207,w243,w2,w20],[w181,w207,w4,w2,w20,w57],[w207,w4,w2,w369,w20,w57],[w760,w3,w207,w4,w2,w20],[w334,w199,w207,w4,w2,w20],[w334,w3,w308,w4,w2,w20],[w749,w3,w4,w2,w112,w20],[w124,w749,w3,w4,w2,w20],[w3,w207,w4,w2,w20,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_97 : LevelN true s16_T 5 s16_d_5_97 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 49 [7717834628234174696,7748473402708990827,6605234433026524856,3313051595420544496,10749515847383931829,1593701101179917023,0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_98 : List (List Nat) := [[w3,w199,w207,w4,w2,w20],[w199,w207,w4,w2,w20],[w3,w207,w308,w4,w2,w20],[w3,w71,w2,w20,w750,w57],[w761,w3,w71,w2,w20,w57],[w491,w311,w71,w2,w20,w57],[w124,w311,w3,w71,w2,w20],[w3,w4,w2,w195,w750,w57],[w761,w3,w4,w2,w195,w57],[w181,w311,w4,w2,w20,w57],[w3,w4,w241,w2,w750,w57],[w311,w4,w2,w369,w20,w57],[w334,w310,w3,w4,w2,w20],[w334,w311,w199,w4,w2,w20],[w3,w4,w258,w2,w195,w57],[w257,w3,w4,w2,w195,w57],[w257,w3,w4,w241,w2,w57],[w181,w3,w71,w2,w20,w57],[w3,w258,w71,w2,w195,w57],[w257,w3,w71,w2,w195,w57],[w124,w3,w71,w2,w20,w195],[w3,w71,w2,w369,w20,w57],[w3,w258,w71,w241,w2,w57],[w257,w3,w71,w241,w2,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_98 : LevelN true s16_T 5 s16_d_5_98 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 34 [4270670104137323231,13714269055429816395,16020112481002532342,10157499914669862384,459750965259]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_99 : List (List Nat) := [[w124,w3,w71,w241,w2,w20],[w334,w3,w199,w71,w2,w20],[w491,w3,w4,w230,w20,w57],[w3,w4,w2,w20,w231,w57],[w491,w3,w4,w2,w112,w20],[w3,w4,w266,w2,w20,w57],[w3,w762,w4,w2,w20,w57],[w257,w3,w4,w2,w20,w693],[w257,w3,w4,w2,w112,w20],[w3,w4,w71,w2,w20,w113],[w3,w71,w2,w20,w763,w57],[w764,w3,w71,w2,w20,w57],[w590,w3,w71,w2,w112,w20],[w491,w3,w71,w230,w20,w57],[w3,w71,w230,w20,w57],[w3,w71,w2,w20,w231,w57],[w3,w313,w71,w2,w20,w57],[w257,w491,w3,w2,w20,w57],[w491,w3,w71,w2,w112,w20],[w3,w71,w266,w2,w20,w57],[w257,w3,w258,w2,w20,w57],[w3,w258,w71,w20,w261,w57],[w3,w71,w20,w261,w57],[w3,w258,w71,w2,w112,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_99 : LevelN true s16_T 5 s16_d_5_99 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 66 [16514136140040973808,17428649269897590202,12685315424733474883,2158151111471491846,12732066334323192727,17490417306430746096,16083588880081630765,16084093663015989602,16093100828597810274,3311661813656237410,37826356981742438]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_100 : List (List Nat) := [[w3,w762,w71,w2,w20,w57],[w257,w3,w71,w2,w20,w693],[w257,w3,w71,w2,w112,w20],[w3,w71,w2,w20,w113],[w3,w199,w71,w2,w20],[w181,w3,w243,w2,w20,w57],[w124,w3,w243,w2,w20,w195],[w3,w243,w2,w369,w20,w57],[w760,w3,w243,w2,w20],[w334,w3,w199,w243,w2,w20],[w3,w765,w2,w20,w195,w57],[w3,w4,w766,w20,w195,w57],[w606,w4,w2,w20,w368,w57],[w767,w181,w4,w2,w20,w57],[w124,w181,w3,w4,w2,w20],[w96,w181,w3,w4,w2,w20],[w508,w181,w3,w4,w2,w20],[w181,w0,w4,w2,w20,w57],[w43,w181,w4,w2,w20,w57],[w181,w3,w4,w2,w112,w20],[w768,w4,w2,w20,w195,w57],[w769,w4,w2,w20,w195,w57],[w3,w4,w2,w20,w195,w113],[w743,w3,w4,w2,w20,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_100 : LevelN true s16_T 5 s16_d_5_100 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 49 [7052411745238036587,16085515876612927501,3312224761259357233,4302395531007680646,3312018972579877599,11974491333414744982,17489388728937173727,13623242281522542125,3]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_101 : List (List Nat) := [[w3,w199,w4,w2,w20,w195],[w760,w3,w4,w241,w2,w20],[w3,w4,w2,w20,w113,w206],[w3,w199,w308,w4,w2,w20],[w334,w309,w3,w199,w4,w20],[w303,w334,w3,w199,w4,w20],[w650,w4,w2,w20,w113,w57],[w770,w2,w20,w113,w121,w57],[w650,w2,w20,w113,w121,w57],[w317,w3,w2,w20,w121,w57],[w3,w2,w20,w113,w121,w123],[w162,w317,w3,w2,w20,w57],[w162,w3,w2,w20,w113,w123],[w3,w4,w20,w113,w72,w123],[w55,w4,w2,w20,w113,w57],[w294,w317,w3,w4,w20,w57],[w294,w55,w4,w20,w113,w57],[w294,w322,w4,w20,w113,w57],[w294,w3,w4,w20,w113,w123],[w3,w84,w4,w2,w20,w113],[w84,w4,w2,w20,w113],[w3,w4,w771,w2,w20,w113],[w3,w4,w2,w772,w20,w113],[w164,w4,w2,w112,w20,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_101 : LevelN true s16_T 5 s16_d_5_101 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 51 [18181840127457387231,13286427957388408365,3311922015953399813,3314476562835159782,17319479870261223175,6873823677431297837,3311397929741583764,1670271836944134487,291551]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_102 : List (List Nat) := [[w305,w3,w4,w2,w20,w113],[w316,w3,w4,w2,w112,w20],[w3,w4,w267,w20,w113,w57],[w3,w773,w4,w20,w113,w57],[w3,w4,w774,w20,w174,w57],[w775,w317,w3,w4,w20,w57],[w3,w268,w2,w20,w113,w57],[w164,w3,w4,w2,w20,w113],[w164,w4,w2,w20,w113],[w545,w3,w4,w2,w20,w113],[w74,w3,w4,w2,w20,w113],[w316,w3,w4,w2,w20,w113],[w316,w3,w4,w2,w20],[w3,w4,w672,w2,w20,w113],[w3,w4,w2,w146,w20,w113],[w3,w2,w776,w20,w121,w57],[w777,w650,w2,w20,w121,w57],[w3,w4,w2,w112,w20,w778],[w777,w164,w4,w2,w112,w20],[w777,w305,w3,w4,w2,w20],[w3,w4,w185,w112,w20,w57],[w650,w3,w4,w20,w72,w57],[w650,w3,w4,w185,w20,w57],[w3,w4,w185,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_102 : LevelN true s16_T 5 s16_d_5_102 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 41 [16070864365898677019,13291795816796516978,16097885929571579058,16265796167050507122,5407448400897227648,8349739407532208]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_103 : List (List Nat) := [[w770,w3,w20,w121,w72,w57],[w3,w185,w112,w20,w121,w57],[w650,w3,w20,w121,w72,w57],[w779,w3,w20,w121,w72,w57],[w3,w20,w121,w72,w174,w57],[w591,w3,w20,w121,w72,w57],[w164,w3,w2,w112,w20,w121],[w74,w3,w2,w112,w20,w121],[w305,w3,w2,w20,w121],[w650,w3,w185,w20,w121,w57],[w3,w185,w20,w121,w57],[w162,w3,w20,w72,w174,w57],[w162,w294,w3,w20,w123],[w162,w164,w3,w2,w112,w20],[w162,w74,w3,w2,w112,w20],[w162,w305,w3,w2,w20],[w3,w55,w4,w20,w72,w57],[w55,w4,w20,w72,w57],[w322,w4,w20,w72,w57],[w294,w3,w4,w20,w72,w123],[w74,w3,w4,w112,w20,w72],[w305,w3,w4,w2,w20,w72],[w321,w3,w4,w2,w112,w20],[w3,w780,w112,w20,w72,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_103 : LevelN true s16_T 5 s16_d_5_103 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 83 [624907111758479387,17870770146528696347,18079188270294492717,2137583610706748685,17527766696351293336,33546038346193715,17830560123138896607,517335299269017395,16106893101141387510,15327078460018813298,11809298639986054531,15505326662416281082,728805609591042783]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_104 : List (List Nat) := [[w164,w3,w4,w112,w20,w72],[w545,w3,w4,w112,w20,w72],[w305,w3,w4,w20,w72],[w321,w3,w4,w112,w20,w72],[w3,w780,w20,w72,w57],[w3,w781,w4,w20,w72,w57],[w55,w4,w2,w20,w174,w57],[w319,w55,w4,w2,w112,w57],[w77,w55,w4,w2,w112,w57],[w55,w4,w2,w112,w20,w99],[w782,w55,w4,w112,w20,w57],[w55,w4,w2,w112,w20,w123],[w322,w4,w2,w112,w20,w123],[w3,w4,w2,w112,w20,w320],[w294,w74,w3,w4,w112,w20],[w294,w305,w3,w4,w2,w20],[w322,w55,w4,w112,w20,w57],[w55,w783,w4,w112,w20,w57],[w294,w55,w4,w20,w174,w57],[w294,w319,w55,w4,w112,w57],[w294,w77,w55,w4,w112,w57],[w294,w55,w4,w112,w20,w99],[w294,w55,w4,w112,w20,w123],[w294,w3,w784,w112,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_104 : LevelN true s16_T 5 s16_d_5_104 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 74 [8277364426499322591,2198668606676872690,14443852611604148959,7670438983395388918,5450686951096951263,3314494155944489791,18190847259091066632,3311328789671118893,9430492737062494199,5450686283099031026,3311953888069764595,7824773401475509383,16113206613363028703,6354002104271369346,32163]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_105 : List (List Nat) := [[w322,w4,w785,w112,w20,w57],[w294,w322,w784,w112,w20,w57],[w294,w323,w322,w112,w20,w57],[w294,w322,w4,w20,w172,w57],[w294,w322,w4,w112,w20,w786],[w294,w322,w4,w112,w20,w123],[w294,w3,w4,w112,w20,w320],[w294,w164,w3,w4,w112,w20],[w294,w305,w3,w4,w20],[w166,w3,w4,w2,w112,w20],[w787,w3,w4,w2,w112,w20],[w3,w4,w2,w788,w112,w20],[w316,w164,w3,w4,w2,w20],[w3,w751,w4,w2,w112,w20],[w789,w305,w3,w4,w2,w20],[w3,w163,w4,w2,w20],[w316,w305,w3,w4,w2,w20],[w790,w305,w3,w4,w2,w20],[w321,w305,w3,w4,w2,w20],[w462,w3,w4,w788,w20,w57],[w429,w441,w3,w4,w20,w57],[w309,w3,w4,w381,w20,w57],[w303,w791,w3,w4,w20,w57],[w3,w199,w4,w281,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_105 : LevelN true s16_T 5 s16_d_5_105 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 56 [3639717179572331706,7258258085942559455,3311059936447289795,17527947274989264776,16088878726021895981,17690948401546508146,3311963712207423533,16134974403618544536,9430441060005428497,15577384325174799867,62751455]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_106 : List (List Nat) := [[w507,w3,w199,w4,w20,w57],[w3,w199,w84,w4,w2,w20],[w199,w84,w4,w2,w20],[w3,w199,w163,w4,w2,w20],[w3,w199,w4,w2,w772,w20],[w316,w239,w3,w4,w2,w20],[w124,w792,w3,w4,w2,w20],[w651,w90,w3,w4,w2,w20],[w3,w84,w269,w2,w20,w57],[w166,w90,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_106 : LevelN true s16_T 5 s16_d_5_106 := levelStep_fast (nl := 560) (nx := s16_x_4) (decHints s16_P 19 [3313439535319330843,16102886408308669416,272676784402306]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_5 : List (List Nat) := ((((((s16_d_5_0 ++ (s16_d_5_1 ++ s16_d_5_2)) ++ (s16_d_5_3 ++ (s16_d_5_4 ++ s16_d_5_5))) ++ ((s16_d_5_6 ++ (s16_d_5_7 ++ s16_d_5_8)) ++ ((s16_d_5_9 ++ s16_d_5_10) ++ (s16_d_5_11 ++ s16_d_5_12)))) ++ (((s16_d_5_13 ++ (s16_d_5_14 ++ s16_d_5_15)) ++ (s16_d_5_16 ++ (s16_d_5_17 ++ s16_d_5_18))) ++ ((s16_d_5_19 ++ (s16_d_5_20 ++ s16_d_5_21)) ++ ((s16_d_5_22 ++ s16_d_5_23) ++ (s16_d_5_24 ++ s16_d_5_25))))) ++ ((((s16_d_5_26 ++ (s16_d_5_27 ++ s16_d_5_28)) ++ (s16_d_5_29 ++ (s16_d_5_30 ++ s16_d_5_31))) ++ ((s16_d_5_32 ++ (s16_d_5_33 ++ s16_d_5_34)) ++ ((s16_d_5_35 ++ s16_d_5_36) ++ (s16_d_5_37 ++ s16_d_5_38)))) ++ (((s16_d_5_39 ++ (s16_d_5_40 ++ s16_d_5_41)) ++ ((s16_d_5_42 ++ s16_d_5_43) ++ (s16_d_5_44 ++ s16_d_5_45))) ++ ((s16_d_5_46 ++ (s16_d_5_47 ++ s16_d_5_48)) ++ ((s16_d_5_49 ++ s16_d_5_50) ++ (s16_d_5_51 ++ s16_d_5_52)))))) ++ (((((s16_d_5_53 ++ (s16_d_5_54 ++ s16_d_5_55)) ++ (s16_d_5_56 ++ (s16_d_5_57 ++ s16_d_5_58))) ++ ((s16_d_5_59 ++ (s16_d_5_60 ++ s16_d_5_61)) ++ ((s16_d_5_62 ++ s16_d_5_63) ++ (s16_d_5_64 ++ s16_d_5_65)))) ++ (((s16_d_5_66 ++ (s16_d_5_67 ++ s16_d_5_68)) ++ ((s16_d_5_69 ++ s16_d_5_70) ++ (s16_d_5_71 ++ s16_d_5_72))) ++ ((s16_d_5_73 ++ (s16_d_5_74 ++ s16_d_5_75)) ++ ((s16_d_5_76 ++ s16_d_5_77) ++ (s16_d_5_78 ++ s16_d_5_79))))) ++ ((((s16_d_5_80 ++ (s16_d_5_81 ++ s16_d_5_82)) ++ (s16_d_5_83 ++ (s16_d_5_84 ++ s16_d_5_85))) ++ ((s16_d_5_86 ++ (s16_d_5_87 ++ s16_d_5_88)) ++ ((s16_d_5_89 ++ s16_d_5_90) ++ (s16_d_5_91 ++ s16_d_5_92)))) ++ (((s16_d_5_93 ++ (s16_d_5_94 ++ s16_d_5_95)) ++ ((s16_d_5_96 ++ s16_d_5_97) ++ (s16_d_5_98 ++ s16_d_5_99))) ++ ((s16_d_5_100 ++ (s16_d_5_101 ++ s16_d_5_102)) ++ ((s16_d_5_103 ++ s16_d_5_104) ++ (s16_d_5_105 ++ s16_d_5_106)))))))
set_option maxRecDepth 16384 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 (LevelN_append s16_l_5_1 s16_l_5_2)) (LevelN_append s16_l_5_3 (LevelN_append s16_l_5_4 s16_l_5_5))) (LevelN_append (LevelN_append s16_l_5_6 (LevelN_append s16_l_5_7 s16_l_5_8)) (LevelN_append (LevelN_append s16_l_5_9 s16_l_5_10) (LevelN_append s16_l_5_11 s16_l_5_12)))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_13 (LevelN_append s16_l_5_14 s16_l_5_15)) (LevelN_append s16_l_5_16 (LevelN_append s16_l_5_17 s16_l_5_18))) (LevelN_append (LevelN_append s16_l_5_19 (LevelN_append s16_l_5_20 s16_l_5_21)) (LevelN_append (LevelN_append s16_l_5_22 s16_l_5_23) (LevelN_append s16_l_5_24 s16_l_5_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_26 (LevelN_append s16_l_5_27 s16_l_5_28)) (LevelN_append s16_l_5_29 (LevelN_append s16_l_5_30 s16_l_5_31))) (LevelN_append (LevelN_append s16_l_5_32 (LevelN_append s16_l_5_33 s16_l_5_34)) (LevelN_append (LevelN_append s16_l_5_35 s16_l_5_36) (LevelN_append s16_l_5_37 s16_l_5_38)))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_39 (LevelN_append s16_l_5_40 s16_l_5_41)) (LevelN_append (LevelN_append s16_l_5_42 s16_l_5_43) (LevelN_append s16_l_5_44 s16_l_5_45))) (LevelN_append (LevelN_append s16_l_5_46 (LevelN_append s16_l_5_47 s16_l_5_48)) (LevelN_append (LevelN_append s16_l_5_49 s16_l_5_50) (LevelN_append s16_l_5_51 s16_l_5_52)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_53 (LevelN_append s16_l_5_54 s16_l_5_55)) (LevelN_append s16_l_5_56 (LevelN_append s16_l_5_57 s16_l_5_58))) (LevelN_append (LevelN_append s16_l_5_59 (LevelN_append s16_l_5_60 s16_l_5_61)) (LevelN_append (LevelN_append s16_l_5_62 s16_l_5_63) (LevelN_append s16_l_5_64 s16_l_5_65)))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_66 (LevelN_append s16_l_5_67 s16_l_5_68)) (LevelN_append (LevelN_append s16_l_5_69 s16_l_5_70) (LevelN_append s16_l_5_71 s16_l_5_72))) (LevelN_append (LevelN_append s16_l_5_73 (LevelN_append s16_l_5_74 s16_l_5_75)) (LevelN_append (LevelN_append s16_l_5_76 s16_l_5_77) (LevelN_append s16_l_5_78 s16_l_5_79))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_5_80 (LevelN_append s16_l_5_81 s16_l_5_82)) (LevelN_append s16_l_5_83 (LevelN_append s16_l_5_84 s16_l_5_85))) (LevelN_append (LevelN_append s16_l_5_86 (LevelN_append s16_l_5_87 s16_l_5_88)) (LevelN_append (LevelN_append s16_l_5_89 s16_l_5_90) (LevelN_append s16_l_5_91 s16_l_5_92)))) (LevelN_append (LevelN_append (LevelN_append s16_l_5_93 (LevelN_append s16_l_5_94 s16_l_5_95)) (LevelN_append (LevelN_append s16_l_5_96 s16_l_5_97) (LevelN_append s16_l_5_98 s16_l_5_99))) (LevelN_append (LevelN_append s16_l_5_100 (LevelN_append s16_l_5_101 s16_l_5_102)) (LevelN_append (LevelN_append s16_l_5_103 s16_l_5_104) (LevelN_append s16_l_5_105 s16_l_5_106)))))))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 2554 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w3,w1,w2,w20,w255,w57],[w16,w3,w1,w20,w45,w57],[w3,w4,w382,w20,w45,w57],[w3,w4,w2,w331,w20,w57],[w332,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w132,w57],[w3,w4,w133,w2,w20,w57],[w27,w3,w4,w1,w20,w45,w57],[w3,w4,w1,w2,w20,w472,w57],[w605,w3,w4,w1,w2,w20,w57],[w793,w3,w4,w1,w2,w20,w57],[w3,w4,w1,w2,w755,w20,w57],[w3,w4,w1,w2,w20,w195,w57],[w3,w4,w1,w241,w2,w20,w57],[w334,w3,w4,w1,w2,w112,w20],[w3,w4,w1,w2,w20,w72,w57],[w3,w4,w1,w112,w20,w72,w57],[w3,w4,w1,w20,w72,w57],[w294,w3,w4,w1,w112,w20,w57],[w239,w3,w4,w1,w2,w112,w20],[w3,w4,w1,w2,w772,w20,w57],[w3,w4,w5,w20,w45,w57],[w27,w3,w4,w5,w20,w57],[w334,w3,w4,w5,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 384 [3108225581566733131,3360444765479154871,11683114522447756111,2504258898154638139,2453101294078566923,13567961054088739754,16337189239678286969,1439360386165189520,13020318857844960170,3121598565217688340,8970044712180543531,2143070735041738695,12877395190070292843,2307846363865064117,547951177800763202,25514228179479387,3109085636849181762,2317987882662378242,156257928250284843,13020665371067331504,12415024986973742514,2500202239636495164,12689738384028744747,3590428603579579444,9880119762980881347,5450411334674418443,3124190852162813344,11593128219605934770,1880843345030425386,1204558645308296090,1054037075389714611,13417133097343470353,804784933480635040,853133822779867426,16642107544985451599,7]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w3,w4,w2,w20,w794,w57],[w795,w3,w4,w2,w20,w57],[w3,w4,w2,w5,w112,w20,w57],[w239,w3,w4,w2,w5,w20,w57],[w3,w4,w5,w20,w794,w57],[w795,w3,w4,w5,w20,w57],[w337,w3,w4,w5,w20,w57],[w3,w4,w5,w112,w20,w57],[w239,w3,w4,w5,w20,w57],[w3,w4,w796,w112,w20,w57],[w239,w3,w4,w796,w20,w57],[w3,w4,w2,w20,w343,w45,w57],[w27,w3,w4,w2,w20,w343,w57],[w3,w4,w2,w20,w343,w794,w57],[w797,w3,w4,w2,w20,w343,w57],[w797,w3,w4,w2,w20,w57],[w334,w3,w4,w2,w20,w343,w57],[w3,w4,w2,w112,w20,w343,w57],[w239,w3,w4,w2,w20,w343,w57],[w3,w4,w2,w20,w613,w343,w57],[w351,w3,w4,w2,w20,w343,w57],[w3,w4,w798,w2,w799,w20,w57],[w3,w4,w2,w799,w20,w57],[w3,w4,w798,w2,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 350 [6605107427253008907,16864586014565030699,12877398516610122752,13444142381262345650,12747147423194499874,793953707316232352,12874118088594426784,16864586014409763618,12876372645871317936,11759944746626845474,12745954546496416267,12254026266327020064,12788840889886155642,3109649967400254327,12655018330943437431,1089435769640580875,838279944894925588,8363126746101807627,13198687629198064414,15424257207330088994,14634480491890685317,8680498294460428824,5881995030432349367,10599797135366574266,5842752793830667697,2445492780109333568,508328600550116848,15344374434555298938,12799429815900243786,11724473698518885136,10737777871866083753,10]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w334,w3,w4,w798,w2,w20,w57],[w3,w4,w2,w20,w45,w800],[w27,w3,w4,w2,w20,w800],[w3,w4,w801,w2,w20,w45,w57],[w27,w3,w4,w801,w2,w20,w57],[w3,w4,w801,w2,w20,w45],[w27,w3,w4,w801,w2,w20],[w3,w4,w802,w2,w20,w57],[w13,w3,w4,w2,w20,w472,w57],[w803,w3,w4,w2,w20,w57],[w13,w3,w4,w2,w755,w20,w57],[w346,w3,w4,w2,w20,w57],[w13,w3,w4,w2,w20,w195,w57],[w13,w3,w4,w241,w2,w20,w57],[w334,w13,w3,w4,w2,w112,w20],[w3,w4,w2,w112,w20,w349,w57],[w3,w4,w2,w20,w349,w57],[w13,w3,w4,w112,w20,w72,w57],[w13,w3,w4,w20,w72,w57],[w294,w13,w3,w4,w112,w20,w57],[w239,w13,w3,w4,w2,w112,w20],[w804,w3,w4,w2,w20,w57],[w3,w4,w2,w112,w20,w354,w57],[w3,w4,w2,w20,w354,w57,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 408 [1376469849614516779,11749507363968295139,12831653863852403251,11759941252095877810,13164201414119963299,11593117247488880646,8116378381478146353,12831654370499160688,4193711771379311282,12914691347563884778,1889841748192375477,1746168750110938449,6583017300192592187,1247797169794788139,4258219014173508613,3145119682402466561,17947306615261999915,11777939560903054113,2445961296282385063,1544979952148617201,5435919448775902457,8133227934626319983,330748428640262903,3124226489005225911,16072035845388350903,8121598773613951600,1659982042642858159,249683628994387726,1023648365224363807,2236938346491148604,6645959375325442232,4047314618750795827,12689819526067002096,12683738088379793653,1516318162238485941,2002817720799134020,179950791915926183,5140]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w124,w3,w4,w2,w20,w354,w57],[w239,w3,w4,w2,w20,w354,w57],[w3,w4,w2,w20,w355,w354,w57],[w3,w4,w2,w20,w354,w57,w356],[w357,w3,w4,w2,w20,w354,w57],[w358,w3,w4,w2,w20,w354,w57],[w3,w4,w2,w20,w359,w57],[w360,w3,w4,w2,w20,w57],[w805,w3,w4,w2,w20,w123],[w124,w805,w3,w4,w2,w20],[w805,w3,w4,w2,w20,w359],[w805,w360,w3,w4,w2,w20],[w3,w4,w2,w20,w75,w57],[w14,w3,w4,w20,w72,w57],[w14,w3,w4,w2,w112,w20,w123],[w361,w3,w4,w2,w20,w57],[w74,w14,w3,w4,w20,w57],[w362,w3,w4,w2,w20,w57],[w124,w239,w14,w3,w4,w2,w20],[w806,w3,w4,w2,w20,w57],[w807,w4,w2,w15,w20,w57],[w30,w4,w2,w15,w20,w57],[w363,w4,w2,w15,w20,w57],[w363,w4,w2,w15,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 451 [16088321267421417544,295001135066186112,2886227152712294208,5959866175320703297,4688251064126669908,12877393615441330399,1226185331708286386,648548040404872172,15786158691906552896,1220479155547286961,374734084664699664,12947910561273771072,13603438273486523827,239634342382525213,17294298292594220814,3831052668717039761,12686667069747101779,9778077520132340615,1004655971529984005,14054339191363864664,14425086313776131123,396562688952501045,1459502679081881076,1153295636442590043,15797285075301962203,13448279624299634651,3522997055246479536,3124113036201438990,1220758143639051051,5668689683435072324,17518888261140868332,3124108363021195277,16249009726300707627,6146870025555312768,18109806665549292086,1234698855891295573,7373978044390684431,17874207563802829560,17334600721150206824,7149010542582569229,2009213523733319160,3906367654686832142]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4 : List (List Nat) := [[w18,w4,w15,w20,w45,w57],[w106,w18,w4,w15,w20,w57],[w18,w4,w2,w20,w150,w57],[w77,w18,w4,w2,w20,w57],[w18,w4,w2,w15,w112,w20,w57],[w18,w4,w2,w15,w20,w57,w123],[w124,w18,w4,w2,w15,w20,w57],[w239,w18,w4,w2,w15,w20,w57],[w30,w4,w2,w15,w20,w39,w57],[w46,w4,w2,w15,w20,w39,w57],[w46,w4,w2,w15,w20,w39],[w3,w4,w15,w20,w39,w45,w57],[w106,w3,w4,w15,w20,w39,w57],[w3,w4,w215,w15,w20,w39,w57],[w82,w3,w4,w15,w20,w39,w57],[w82,w3,w4,w15,w20,w57],[w3,w4,w2,w22,w20,w39,w57],[w3,w4,w2,w22,w39,w57],[w3,w4,w2,w20,w39,w150,w57],[w77,w3,w4,w2,w20,w39,w57],[w77,w3,w4,w2,w39,w57],[w23,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w225,w20,w39,w57],[w3,w4,w2,w20,w150,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 269 [16072840741548782307,17430638538142711680,1040248939701740122,8722895465783446264,2255849731976487395,1772463289580592746,10439171738835148680,7132453722475330760,10439090009167771185,17962591289380567180,10067862093886249303,12727418807723244347,13274938187360195579,17699391801253113731,12648937842419431018,13222401583844745063,1004708372675507768,12680797454457691994,17660192353484248422,11172280646349414215,6561938931906031793,12626701598898303761,4321782120628666551,1300148287518511371,810201054790394079,6713475001231554059,5814456860714580767,17771755532079652795,7327744382409505293,11591996107989024526,17979202520837983742,13092862088617465463,306257284570461618]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5 : List (List Nat) := [[w23,w3,w4,w2,w20,w57],[w3,w4,w2,w424,w20,w39,w57],[w372,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w15,w20,w204,w57],[w147,w3,w4,w2,w15,w20,w57],[w30,w3,w4,w31,w15,w20,w57],[w3,w4,w31,w15,w20,w57],[w30,w370,w3,w4,w15,w20,w57],[w30,w3,w4,w2,w20,w150,w57],[w30,w3,w58,w4,w2,w20,w57],[w90,w3,w4,w2,w15,w20,w57],[w3,w371,w4,w2,w15,w20,w57],[w30,w4,w2,w15,w20,w57,w63],[w30,w4,w2,w15,w20,w63],[w30,w46,w4,w2,w15,w20,w57],[w30,w46,w4,w2,w15,w20],[w30,w3,w4,w15,w20,w45,w57],[w106,w30,w3,w4,w15,w20,w57],[w30,w3,w4,w2,w22,w57],[w77,w30,w3,w4,w2,w20,w57],[w77,w30,w3,w4,w2,w57],[w30,w3,w4,w2,w424,w20,w57],[w372,w30,w3,w4,w2,w20,w57],[w30,w4,w564,w2,w15,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 323 [689254544205110073,4274954240525545540,11172859689117921503,9805374377406957776,12709352053561995487,16106280421103841035,4567761738299404976,5977133434207410455,805030674149126371,12734222137512007089,13897840229191602355,6969802709463414161,12874981112176570719,9194347093286761808,6920634922821550520,10590462948054982427,18425386868028391647,17753401796781857805,10952225501894238145,17991613390026379554,15050815609879262721,12950362046999761396,13470755597334548099,8355899316778563611,3416180548969891315,13622809536303067962,1008473025591491759,3416332100701381373,17435878455271718762,10660249975903294233,13337792452330493593,18091837759434593889,4399442338496175899,13139241336061520767,2190941573960167600,10643525775493152991,17464411768173301680,18424969479567535629,32269]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_6 : List (List Nat) := [[w808,w30,w4,w2,w15,w20,w57],[w30,w4,w2,w31,w15,w20,w57],[w30,w4,w31,w15,w20,w57],[w23,w30,w4,w2,w15,w20,w57],[w30,w370,w4,w15,w20,w57],[w30,w4,w2,w15,w20,w150,w57],[w30,w4,w2,w20,w150,w57],[w30,w58,w4,w2,w15,w20,w57],[w30,w58,w4,w2,w20,w57],[w90,w30,w4,w2,w15,w20,w57],[w90,w4,w2,w15,w20,w57],[w30,w4,w2,w15,w20,w57,w379],[w508,w30,w4,w2,w15,w20,w57],[w30,w371,w4,w2,w15,w20,w57],[w371,w4,w2,w15,w20,w57],[w30,w4,w2,w15,w249,w20,w57],[w30,w4,w2,w15,w382,w20,w57],[w10,w30,w4,w2,w15,w20,w57],[w30,w4,w2,w15,w20,w38,w57],[w41,w30,w4,w2,w15,w20,w57],[w30,w4,w2,w15,w20,w57,w256],[w400,w30,w4,w2,w15,w20,w57],[w30,w4,w2,w15,w20,w45,w57],[w30,w4,w15,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_6 : LevelN true s16_T 6 s16_d_6_6 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 242 [18132331731535585503,16203686455868896763,1309668843228885818,17721116966979858673,7374076298785086802,18118262642207040136,17361622063669536270,214782285372929735,13381701789674895903,6849399923677405119,13814030626813861222,7338071913405113951,17503231090718407199,16121478995823533837,6163265051361315808,18084117340868859272,18370428133674285960,10281555785808908043,15856611001131277304,1253783067250712428,16106000228088066280,13021362243376116993,9231799664872459812,2471105792124191199,135103247679628470,11817372862502673916,17632928705292468703,18424843030211190778,13191570150536462621,5862943443740099775,6555571859501216565,4322050325757165439,70926271398514466]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_7 : List (List Nat) := [[w106,w30,w4,w15,w20,w57],[w27,w30,w4,w2,w15,w20,w57],[w30,w4,w2,w15,w20,w57,w401],[w334,w30,w4,w2,w15,w20,w57],[w30,w4,w2,w22,w15,w20,w57],[w30,w4,w2,w22,w15,w57],[w77,w30,w4,w2,w15,w20,w57],[w77,w30,w4,w2,w15,w57],[w77,w30,w4,w2,w20,w57],[w30,w4,w2,w424,w15,w20,w57],[w30,w4,w2,w15,w20,w57,w99],[w809,w30,w4,w2,w15,w20,w57],[w372,w30,w4,w2,w15,w20,w57],[w30,w4,w2,w15,w112,w20,w57],[w30,w4,w2,w15,w20,w57,w123],[w124,w30,w4,w2,w15,w20,w57],[w239,w30,w4,w2,w15,w20,w57],[w810,w4,w2,w15,w20,w57],[w394,w4,w2,w15,w20,w57],[w46,w4,w2,w15,w20,w57],[w46,w4,w2,w15,w20],[w598,w4,w15,w20,w45,w57],[w106,w598,w4,w15,w20,w57],[w46,w4,w2,w15,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_7 : LevelN true s16_T 6 s16_d_6_7 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 328 [16139531313476657147,7374077022240226833,16092792856897480328,17622306194543107857,3611313048512504349,1084798097987468050,1006008119317682934,18101627974108438511,17755089022035655665,14408965801512416967,134963291404307446,17807760031347576424,6757634849409827357,18231098398100496863,18095991004434120523,2159485851537883677,2440777403958616018,17757605584002227710,2160832969499250517,3593732995731808051,18215705567965556517,16105349584314752821,3170193010310756401,7053068819823862239,18068251928408761683,17370991247613080349,4923991681393213285,9489387751521581141,4268149409679029814,4857332567725448744,16266487555474556003,2176987087092380512,1612900060478977631,3342531163077360433,7836047188214442943,2386274354764973152,12926240695881765246,28068741847438067,4556300963181519939,14]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_8 : List (List Nat) := [[w106,w3,w4,w15,w20,w57,w63],[w89,w3,w4,w15,w20,w57],[w77,w3,w4,w2,w20,w57,w63],[w3,w4,w2,w424,w20,w63],[w372,w3,w4,w2,w20,w63],[w3,w4,w2,w15,w112,w20,w63],[w239,w3,w4,w2,w15,w20,w63],[w3,w4,w2,w15,w60,w20,w57],[w107,w3,w4,w2,w15,w20,w57],[w3,w4,w15,w20,w45,w63],[w106,w3,w4,w15,w20,w63],[w3,w4,w373,w15,w20,w63],[w89,w3,w4,w15,w20,w63],[w3,w4,w2,w22,w20,w63],[w3,w4,w2,w20,w150,w63],[w77,w3,w4,w2,w20,w63],[w23,w3,w4,w2,w20,w63],[w3,w4,w2,w374,w20,w63],[w3,w4,w2,w15,w60,w20,w63],[w107,w3,w4,w2,w15,w20,w63],[w46,w3,w4,w59,w15,w20,w57],[w3,w4,w59,w15,w20,w57],[w46,w116,w3,w4,w15,w20,w57],[w3,w4,w2,w15,w20,w138,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_8 : LevelN true s16_T 6 s16_d_6_8 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 498 [1973061332324441937,2381009054687567349,4746612674822015755,16405502880119840956,12973475364173181872,6079934267024351040,6410979330855158239,1320081447585862111,12732029365343281174,535966851510844160,6925132502181020192,17561381465231585507,3486338282598299873,216621315305446150,15856602612018125702,836053108218046815,10588359596460341510,17005098606731332433,1376042161670315803,7040852640821885747,7004142384815608595,5899449855484502294,17729842636337257974,2158942875868236755,11164957933816635269,13129791398715990966,4693369979357512803,2237785866449580308,5063789495173724976,7431416461909014415,7040839674942137895,2247544378446191374,4280165062497996348,7095176460123902020,14203779340967306769,1005376798272082399,2161254891124029005,12988493695227671541,17726280505540950835,1036181163126874129,6893601589010085435,10341705062564634105,7562921591033586535,18320622806648625535,3530926913098585373,3509160700968702779,491088262228665293,1011926859122804145,4298105349442003423,17559816889161549067,1148440611701]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_9 : List (List Nat) := [[w94,w3,w4,w2,w15,w20,w57],[w46,w3,w4,w15,w20,w45,w57],[w106,w46,w3,w4,w15,w20,w57],[w46,w3,w4,w2,w22,w20,w57],[w46,w3,w4,w2,w20,w150,w57],[w77,w46,w3,w4,w2,w20,w57],[w23,w46,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w15,w112,w20],[w46,w3,w4,w2,w15,w20,w123],[w124,w46,w3,w4,w2,w15,w20],[w239,w46,w3,w4,w2,w15,w20],[w46,w3,w4,w59,w15,w20],[w46,w116,w3,w4,w15,w20],[w46,w3,w86,w4,w2,w20],[w90,w46,w3,w4,w2,w15,w20],[w46,w3,w4,w2,w15,w20,w138],[w147,w46,w3,w4,w2,w15,w20],[w46,w94,w3,w4,w2,w15,w20],[w46,w3,w4,w15,w20,w45],[w106,w46,w3,w4,w15,w20],[w46,w3,w4,w2,w22,w20],[w46,w3,w4,w2,w20,w150],[w77,w46,w3,w4,w2,w20],[w23,w46,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_9 : LevelN true s16_T 6 s16_d_6_9 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 492 [12658235644897702833,17344781641968507899,18155631960178902557,10112528867754580757,4616877603818437008,11172153171682385668,9250874139457830976,17651998800004187200,4899991164854597727,1283270467878515632,2157333099782217208,5081170040640462694,13133418115607228724,6931066802962411587,460276513797955531,7871836812688094726,10439095657895761619,76681255916199743,14697003974849060657,7359463494538102278,17358805225755996639,5056687085154863629,17502795162466936366,17726467369920362067,2157733765139723973,7052603988214428263,9736210037897626045,1419176001759403995,3486781115457747007,13810039739549469536,1420655953692728829,1005324024347375203,4283450175289244669,2248880468817789740,6873094203060073247,15500810363935593326,2454759081910366687,14302419677958058214,17755381330074340967,2158913629163232060,13141898147052773239,17758369161239651864,6872886751395996236,4629749839992917614,3707151009381999404,7365670117962637414,1596370033497760000,8205399364217026145,7401652683866054136,4280164740374922304,17155921238248499]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_10 : List (List Nat) := [[w46,w4,w68,w2,w15,w20,w57],[w46,w4,w59,w15,w20,w57],[w46,w116,w4,w15,w20,w57],[w46,w86,w4,w2,w15,w20,w57],[w46,w4,w2,w15,w20,w138,w57],[w46,w94,w4,w2,w15,w20,w57],[w94,w4,w2,w15,w20,w57],[w10,w46,w4,w2,w15,w20,w57],[w46,w4,w2,w15,w20,w38,w57],[w41,w46,w4,w2,w15,w20,w57],[w46,w4,w2,w15,w20,w256],[w400,w46,w4,w2,w15,w20],[w46,w4,w15,w20,w45,w57],[w106,w46,w4,w15,w20,w57],[w46,w4,w2,w15,w20,w401],[w334,w46,w4,w2,w15,w20],[w46,w4,w2,w22,w15,w20,w57],[w77,w46,w4,w2,w15,w20,w57],[w46,w4,w2,w424,w15,w20],[w46,w4,w2,w15,w20,w99],[w809,w46,w4,w2,w15,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_10 : LevelN true s16_T 6 s16_d_6_10 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 519 [1046718723328082474,9490131296833828923,13273149904219814673,2159513844233175987,15116480061609467736,9808268819907344013,3537723008905478623,9856193080767038566,9491366558379490072,12114108537615135665,17712402824976630239,18267127491993872653,2161589143818987549,12173598305774128905,13286663580864699640,2779248206165457700,9706303459056910876,5441390379858934587,15572884214744103787,4261111278974698466,10511185159371601436,10320908499868148584,4292457353124647212,17899191042091420520,2159551372909672693,6150856442589078248,10511185184057851775,10156659164993237951,12949471478131276603,1881928172552816691,2919073489924371259,9621525244093259650,8943170709373289816,18144737396339167080,7852119702301268184,3545319046300973158,7281780978631262532,1383206757402090546,2158220507677471796,10511266652293182874,16136131341807903618,17417781193188911777,7028107040634419741,2161322354950964795,7386239180179890170,7185037326469542459,9689527529474767646,3951452715144733750,14919917325665089387,17357973519657530170,3725003777671820236,6995820973461385695,4927991115735490334,1672897462]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_11 : List (List Nat) := [[w372,w46,w4,w2,w15,w20],[w46,w4,w2,w15,w112,w20],[w46,w4,w2,w15,w20,w123],[w124,w46,w4,w2,w15,w20],[w239,w46,w4,w2,w15,w20],[w46,w4,w68,w2,w15,w20],[w411,w46,w4,w2,w15,w20],[w46,w4,w2,w59,w15,w20],[w46,w4,w59,w15,w20],[w46,w116,w4,w15,w20],[w46,w86,w4,w2,w15,w20],[w46,w86,w4,w2,w20],[w90,w46,w4,w2,w15,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_11 : LevelN true s16_T 6 s16_d_6_11 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 509 [17524107852721697382,8038706196484731842,16396075210736100995,2860040953564237441,7473867079349565468,9930218068107190147,16121230747889170486,17602461939349032865,4313106880423907125,7164047292291097522,14045352795494900579,13131143698365948849,4942733523649180520,9803800435102727083,3647696234793304514,10056272454256670824,16070805111374133451,2025526852839415985,2892368549964019563,14090463345481885726,13969993654396378929,2432593756652237253,10045341374174749314,13970034886596834998,8554730601217908617,13152987140719781624,17909522902404524088,9359467604067539997,17886107566627414915,4087170093217750045,15122964136581668339,10362550874342759920,7875984253775258418,16362541846629831135,16084836827069888528,10070884648266709457,17899688789075132872,13153649799078657309,2159677082131019304,14832285536877065965,16275850525526838737,16644211269215057456,13142174150810945088,2158946185332003176,2159026782622045742,5035551482756163134,7545934585104132878,7380123716744131832,7754668551934730593,5114037997878867639,13699371483506718902,13151581964887007880,14121189911228790888,1045065869501317599,8867180717588512911,16140371069526472632,241]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_12 : List (List Nat) := [[w46,w4,w2,w15,w20,w138],[w147,w46,w4,w2,w15,w20],[w46,w94,w4,w2,w15,w20],[w46,w4,w2,w15,w249,w20],[w46,w4,w2,w15,w382,w20],[w10,w46,w4,w2,w15,w20],[w46,w4,w2,w15,w20,w38],[w41,w46,w4,w2,w15,w20],[w46,w4,w2,w15,w20,w45],[w46,w4,w15,w20,w45],[w106,w46,w4,w15,w20],[w27,w46,w4,w2,w15,w20],[w46,w4,w2,w22,w15,w20],[w46,w4,w2,w15,w20,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_12 : LevelN true s16_T 6 s16_d_6_12 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 498 [9461936086007796191,16123997112056537567,13668919770328445425,2158178536923274749,3907072727183499087,2158216153269397558,7508238593403814767,13294377562730264715,18010422164097846156,13969918782691323677,14977879389467780851,10310131240235149567,9159750029671937786,6481734424120639938,13296371474695658995,10034004438896472554,7089336387483436907,15216855143907910172,2306651371575821106,14073223020505081374,17519053063629779489,16314399613650153517,16097275601565650448,7095250590499980802,3311957918628340194,8552834672535651968,13898702362486211016,11542147646824914465,206915127087318556,8006333868932013163,7069668236876284453,3930342593986949916,16318425767306273379,4085257524286988736,3175369734921861299,13153716202028305203,3199298673528682680,3874093128988095055,2161413220268761567,1360068524498870063,4696677248796958514,11542148356581045036,3310764900415102764,16098665966553194321,9659811294182848786,9851256045946724235,3312597807881987723,7478258569130511297,9507626066627181263,13963347406040855007,4472883039493382599,1095257738222441183,3803487295808549660,7394099107368154638,18438263960198193887,1309973667488636701,1780717773719495266,7146762287241359590,16086807150611014367,17524283654593021153,1359821219363455021,1024043546077492029,102]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_13 : List (List Nat) := [[w77,w46,w4,w2,w15,w20],[w23,w46,w4,w2,w15,w20],[w3,w4,w2,w22,w249,w20,w57],[w77,w3,w4,w2,w249,w20,w57],[w3,w4,w2,w22,w382,w20,w57],[w77,w3,w4,w2,w382,w20,w57],[w3,w4,w2,w15,w331,w20,w57],[w332,w3,w4,w2,w15,w20,w57],[w3,w4,w2,w15,w20,w415,w57],[w3,w4,w416,w2,w15,w20,w57],[w3,w4,w811,w2,w15,w20,w57],[w10,w3,w4,w15,w20,w45,w57],[w10,w3,w4,w2,w20,w150,w57],[w23,w10,w3,w4,w2,w20,w57],[w372,w10,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w415,w57],[w3,w4,w416,w2,w20,w57],[w10,w3,w4,w20,w45,w57],[w37,w4,w2,w15,w20,w57],[w3,w4,w15,w20,w38,w45,w57],[w155,w3,w4,w15,w20,w57],[w3,w4,w2,w22,w20,w38,w57],[w3,w4,w2,w20,w38,w150,w57],[w77,w3,w4,w2,w20,w38,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_13 : LevelN true s16_T 6 s16_d_6_13 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 345 [13287398107926159206,16578138954669628456,17428770645198626609,16577800770564333040,2512778145919101425,3684819879168499510,16082602618146467935,16225890991024162273,5427500742823769654,12764523312180448018,12836016185873921716,16103678520695502788,819939766108551458,5954324816556061873,7084526773726488843,11537652848074134962,207160157790208735,12732351593312334533,2957557982508015509,17636297360073795689,206967718588084269,7864048769371915464,14351946358589238027,3124138437077869234,4900675858003769131,12877397478838945200,13093566013229818549,12181855850469786290,13988966197134286606,3311635887495979714,2918637478442523330,17450883556865187646,4251924796682547935,12840570861755692959,1347334217614304544,1025696873307222561,3310342206828764987,16083693866066852659,12877393021149494818,12876554076597564085,16099526301335811765,13738405666]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_14 : List (List Nat) := [[w23,w3,w4,w2,w20,w38,w57],[w3,w4,w2,w149,w20,w57],[w417,w3,w4,w2,w20,w57],[w3,w4,w2,w424,w20,w38,w57],[w372,w3,w4,w2,w20,w38,w57],[w3,w4,w2,w15,w20,w812,w57],[w3,w4,w383,w15,w20,w57],[w3,w4,w2,w377,w20,w57],[w3,w384,w4,w2,w20,w57],[w3,w4,w813,w2,w15,w20,w57],[w41,w3,w4,w15,w20,w45,w57],[w41,w3,w4,w2,w20,w150,w57],[w77,w41,w3,w4,w2,w20,w57],[w41,w3,w4,w2,w424,w20,w57],[w372,w41,w3,w4,w2,w20,w57],[w228,w4,w2,w15,w20,w57],[w97,w3,w4,w15,w20,w57],[w77,w3,w4,w2,w20,w57,w256],[w3,w4,w2,w387,w20,w57],[w388,w3,w4,w2,w20,w57],[w3,w4,w2,w15,w112,w20,w256],[w3,w4,w2,w15,w402,w20,w57],[w118,w3,w4,w2,w15,w20,w57],[w3,w4,w119,w15,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_14 : LevelN true s16_T 6 s16_d_6_14 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 393 [17358651223871073115,11724482452874295581,16074778344896748331,12250987898097738290,6583024653896985435,11580284316284896265,3099521471240941046,5993710746669855664,12142050944641871347,3797865006887536496,6846279828291584479,5848787418200847029,13092872584937568661,6968670312084977074,17302256172539330651,6580064011875474278,12713785444266259979,8944169609950706342,12703517872285764396,3100502801830838963,16092843978087815979,2171052858763244049,4259177861311237674,12272777461249531716,16083678840375821333,12734088334344598545,3311342758195274418,17601760777885924259,3665779447260230445,6558848974548440350,411429100265230672,11100065809623047082,17511602496047362783,4252574524621075240,16079939173044060079,301165869230307890,10739864180373921265,13047283123010246155,3310634524098628448,8150938405327446499,194417138824347875,10183611098271761,62079711]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_15 : List (List Nat) := [[w3,w4,w2,w15,w20,w403,w57],[w3,w404,w4,w2,w15,w20,w57],[w400,w3,w4,w15,w20,w45,w57],[w400,w3,w4,w2,w22,w20,w57],[w400,w3,w4,w2,w20,w150,w57],[w77,w400,w3,w4,w2,w20,w57],[w23,w400,w3,w4,w2,w20,w57],[w400,w3,w4,w2,w15,w112,w20],[w124,w400,w3,w4,w2,w15,w20],[w366,w4,w2,w15,w20,w57],[w3,w4,w2,w22,w20,w45,w57],[w3,w4,w2,w22,w45,w57],[w77,w3,w4,w2,w20,w45,w57],[w77,w3,w4,w2,w45,w57],[w722,w4,w15,w20,w45,w57],[w366,w4,w15,w20,w45,w57],[w420,w3,w4,w15,w20,w45,w57],[w3,w4,w22,w15,w20,w45,w57],[w3,w4,w22,w15,w45,w57],[w3,w4,w22,w20,w45,w57],[w77,w3,w4,w15,w20,w45,w57],[w77,w3,w4,w15,w45,w57],[w23,w3,w4,w20,w45,w57],[w3,w4,w28,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_15 : LevelN true s16_T 6 s16_d_6_15 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 313 [13165799343531503089,7713376781227466934,10157078269129257142,13303393273775155970,7740284811342449072,7218696412994749616,9369373174581868208,12949892780753025183,1250614259779416326,5696503751839001656,819865935093779365,13157658885707837926,1203957213899197280,7300165393770012475,6581460366771185163,821356491951180646,1094571570273247414,2496170618138069815,3706732220326677259,11583173444761762571,4104559561607929642,4818619278686556895,4255445216068540780,795836094146831983,6853244572241562473,11749321510684064174,10646301573500498153,5971556594768525673,801184120296619872,16085466303333197397,11142914890109335826,1535931104105663246,805054385121800459,12948049293395005625,46000]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_16 : List (List Nat) := [[w3,w4,w15,w112,w20,w45,w57],[w239,w3,w4,w15,w20,w45,w57],[w3,w4,w152,w15,w20,w57],[w3,w4,w15,w20,w45,w57],[w106,w3,w4,w22,w20,w57],[w106,w3,w4,w15,w20,w150,w57],[w106,w23,w3,w4,w15,w20,w57],[w106,w23,w3,w4,w20,w57],[w106,w3,w4,w15,w20,w57,w99],[w106,w372,w3,w4,w15,w20,w57],[w106,w3,w4,w15,w112,w20,w57],[w106,w3,w4,w15,w20,w57,w123],[w124,w106,w3,w4,w15,w20,w57],[w106,w239,w3,w4,w15,w20,w57],[w32,w4,w2,w15,w20,w57],[w27,w3,w4,w2,w22,w57],[w77,w27,w3,w4,w2,w20,w57],[w77,w27,w3,w4,w2,w57],[w300,w4,w2,w15,w20,w57],[w77,w3,w4,w2,w20,w57,w401],[w3,w4,w2,w424,w20,w401],[w3,w4,w2,w15,w112,w20,w401],[w3,w4,w2,w15,w430,w20,w57],[w431,w3,w4,w2,w15,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_16 : LevelN true s16_T 6 s16_d_6_16 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 326 [805041720601343987,16083812160447337183,12804193195194528850,16636611441122678033,2748933082122427888,3311945982581757354,16360188425643709797,10428378655674659760,10441126498190561457,12225485635075860833,12778170039896972185,11185889102556900863,18155186549528859359,11072833744027585531,14948905060849006875,3312770120873277066,9346299689100506021,7733489026191473531,17781669241498218937,10873147398446634285,8021719949738834617,10786456506164020763,10428561990816904529,6438903966978185483,13067679587198460857,13117843450630647283,7366514648329573984,1239481318854701233,4662366956821723158,3310348123771327416,816618478405607190,6379543143121814870,12121456270085397344,17465768116087247026,829601317425107485,56811291]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_17 : List (List Nat) := [[w207,w4,w2,w15,w20,w57],[w3,w71,w2,w15,w20,w57],[w3,w4,w2,w15,w20,w195,w57],[w3,w4,w241,w2,w15,w20,w57],[w334,w3,w4,w2,w22,w20,w57],[w77,w334,w3,w4,w2,w20,w57],[w334,w3,w4,w2,w15,w112,w20],[w3,w2,w15,w47,w20,w57],[w77,w3,w4,w2,w20,w57],[w814,w3,w4,w2,w15,w20,w57],[w3,w4,w2,w22,w20,w150,w57],[w3,w4,w2,w22,w150,w57],[w23,w3,w4,w2,w22,w57],[w372,w3,w4,w2,w22,w20,w57],[w3,w4,w2,w22,w15,w112,w57],[w239,w3,w4,w2,w22,w15,w57],[w3,w4,w2,w22,w47,w20,w57],[w3,w2,w22,w47,w20,w57],[w3,w2,w47,w20,w57],[w815,w3,w2,w22,w20,w57],[w3,w4,w22,w28,w20,w57],[w3,w4,w2,w22,w112,w57],[w239,w3,w4,w2,w22,w57],[w77,w3,w4,w2,w20,w150,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_17 : LevelN true s16_T 6 s16_d_6_17 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 402 [6093142721369803539,63244741529027939,12733006810226487307,2159491629803581668,11578959338545408634,12685345122917114591,17680872340438582966,10310159447754508829,16097003702901677556,5449559581189195106,439972201530133259,16071952324119883845,5784700957475338594,12292062777788293208,2157477324435893926,12983308894353940394,7595992434017512362,6563449269928517495,6920637695263451947,821522038064701668,9656844653734727435,3310747017496359776,6969010558478265510,819849428103203598,11028073660781912799,13867391525092309339,18209792655239884283,17225690724949822219,13333764113780416991,17343559470955310577,10789142753353027334,11849779407695211114,8578958973832096169,1006869162240358683,12258282845241841163,13972239909036835551,5433195249951452059,13165908375626887826,11223646018230885265,4255504282476114655,10768914966566187449,10997538633248005915,16472024347478757561,3102401463953148304,7052385886423157515,8277399759153652151,4399005714644838]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_18 : List (List Nat) := [[w77,w3,w4,w2,w150,w57],[w366,w3,w4,w2,w20,w57],[w366,w4,w2,w20,w150,w57],[w432,w3,w4,w2,w20,w150,w57],[w82,w3,w4,w2,w20,w57],[w82,w3,w4,w20,w150,w57],[w3,w4,w2,w112,w20,w150,w57],[w239,w3,w4,w2,w20,w150,w57],[w3,w4,w2,w22,w20,w57],[w3,w4,w2,w15,w20,w105],[w3,w4,w2,w15,w20,w83,w57],[w3,w4,w2,w15,w20,w83],[w77,w23,w3,w4,w2,w20,w57],[w77,w23,w3,w4,w2,w57],[w77,w3,w4,w2,w20,w57,w99],[w77,w372,w3,w4,w2,w20,w57],[w77,w3,w4,w2,w15,w112,w57],[w77,w239,w3,w4,w2,w15,w57],[w77,w58,w4,w2,w20,w57],[w77,w3,w4,w435,w2,w20,w57],[w77,w3,w4,w2,w20,w57,w105],[w77,w3,w4,w2,w20,w105],[w77,w3,w4,w2,w20,w83,w57],[w77,w3,w4,w2,w20,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_18 : LevelN true s16_T 6 s16_d_6_18 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 373 [821356138505220326,6569392151527635723,12731750919089262769,13092161160485253616,16071987365233881264,13092723560157484914,17523699956287885488,809411030865884080,17344260135340694286,17344400927018153773,17974674919789463341,5710634947285288144,10571556264105808902,1824399108483930923,17646822496328149259,13216722852326205051,4279464437166597750,5814895233802155078,17646799573717354048,16099742545384722973,15505326662411471138,17757256684487761766,13199471027311503149,8277400197410250502,7124425645523918703,14295464121377431151,16075367952909550000,3310289620606449185,3310211154349055768,3310340006310018104,16194840764397893960,17415618233222311408,13141699284188223533,7811101463531535012,1037942135676371679,10965693908689775135,5074615795516648298,15577384325162435295,7506921025203731727,17742826175655751910,2191319935595100205,3310225888158450399,6958870102073538232,7102984861554621711,7674942036671389454,13271534599943677660,16084938080472993380,1814377087783822482,430815]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_19 : List (List Nat) := [[w3,w4,w2,w20,w83],[w77,w3,w4,w2,w112,w20,w57],[w77,w3,w4,w2,w112,w57],[w77,w3,w4,w2,w20,w57,w123],[w124,w77,w3,w4,w2,w20,w57],[w77,w239,w3,w4,w2,w20,w57],[w77,w239,w3,w4,w2,w57],[w23,w32,w4,w2,w20,w57],[w3,w32,w4,w2,w20,w57],[w23,w3,w4,w438,w2,w20,w57],[w23,w3,w4,w31,w20,w57],[w3,w4,w2,w31,w20,w57],[w3,w4,w2,w424,w20,w99],[w3,w4,w2,w20,w746,w57],[w816,w3,w4,w2,w20,w57],[w3,w4,w2,w15,w112,w20,w99],[w3,w4,w2,w15,w51,w20,w57],[w3,w4,w2,w15,w51,w57],[w48,w3,w4,w2,w15,w20,w57],[w48,w3,w4,w2,w15,w57],[w3,w4,w2,w15,w20,w405,w57],[w3,w4,w2,w15,w406,w20,w57],[w809,w372,w3,w4,w2,w20],[w3,w120,w2,w15,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_19 : LevelN true s16_T 6 s16_d_6_19 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 422 [17747294093490023878,2512833632486309389,3314020623597727176,7124528871460036707,16107420867846766080,11037749330797119378,16085515953914807007,12190665379471576194,16120966898809108607,17345124543683755154,862771375027247405,17983682098152694495,7719696445636660324,15058193132886729439,324333992069235948,11037752662373278431,17979177900993315551,2967296343252375821,17627897332453515999,11037742903507214324,10787124751300951311,13092871835298818315,365162152666182322,7651041489939279940,13372788979689250617,1022610766816686995,12819825484856241163,796680029287551920,11736111676834646852,6558296250302640311,4818864042551237419,6175194532516835588,265777267469211915,16076555865762598670,2440731201520992386,9596591041363496190,12939267098895474873,12746200892530438368,8552534913883774451,16193715966657296235,13337460808385637872,13117668302533997635,12948376634644457728,12863088724523953648,5971558301149310448,4259010015155581113,1022513988312277727,7713350106207084347,12757365389836121783,18093493737716653567,16088715359381667279,7545332174930275746,2164930413479288838,2530445809803763894,11725731921874878691,9430268270201146123,16864506654687411]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_20 : List (List Nat) := [[w3,w4,w2,w15,w20,w91,w57],[w3,w4,w2,w367,w15,w20,w57],[w372,w3,w4,w2,w15,w112,w20],[w3,w207,w4,w2,w20,w57],[w3,w120,w2,w20,w57],[w3,w4,w2,w59,w20,w57],[w3,w4,w2,w20,w91,w57],[w3,w4,w2,w367,w20,w57],[w124,w372,w3,w4,w2,w20],[w3,w4,w2,w15,w20,w113,w57],[w3,w2,w15,w112,w20,w121,w57],[w3,w2,w15,w20,w121,w57],[w162,w3,w2,w15,w112,w20,w57],[w3,w4,w15,w112,w20,w72,w57],[w3,w4,w15,w20,w72,w57],[w294,w3,w4,w15,w112,w20,w57],[w3,w4,w2,w112,w20,w174,w57],[w3,w4,w2,w20,w174,w57],[w392,w3,w4,w2,w112,w20,w57],[w392,w3,w4,w2,w20,w57],[w239,w3,w4,w2,w15,w112,w20],[w239,w3,w4,w2,w15,w20,w57],[w3,w4,w2,w15,w112,w20,w123],[w164,w3,w4,w2,w15,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_20 : LevelN true s16_T 6 s16_d_6_20 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 460 [831791495879274975,10310440923463464203,13333839905433001460,16874412084321891904,16079871529244314207,6561185008624600194,6429127149090450219,11665080393858551315,26473987203527454,16149523298821803527,13261697106524024949,792775027865268917,12688059967984896912,17405593289935752691,3124138436409286481,3310673540297329419,1085455071145222394,3124092663193532703,4674895538807974747,7366493907426414084,3311184629163151584,17686443926347546874,1045129440422897965,12889068134868300511,12086150704057415939,17918225455669894926,12299857847061009693,9740715410303672187,13164200599322333919,16070168050712193542,13588168837096666546,338578229834580742,12743267168220798731,797331828989703425,13884803035208581347,17911623906537550371,12682331211748206893,5451754732803916720,2015692855804898800,818298277704206384,3509153830151959263,12812916315782855487,13055355545160168880,4614892242664164107,17908006263779428356,1619939028556004141,6222614775354232406,451591716596946453,16104142253683838560,9295915283766993490,9655911223301582329,16089869290487303963,5815366527983942578,2213786545]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_21 : List (List Nat) := [[w164,w4,w2,w15,w20,w57],[w3,w4,w2,w817,w20,w57],[w429,w3,w4,w2,w20,w57],[w3,w199,w4,w2,w15,w20,w57],[w199,w4,w2,w15,w20,w57],[w3,w4,w263,w15,w20,w57],[w3,w4,w2,w381,w20,w57],[w3,w4,w2,w393,w20,w57],[w3,w4,w2,w15,w112,w20,w57],[w124,w239,w3,w4,w2,w15,w20],[w239,w84,w4,w2,w15,w20,w57],[w3,w84,w4,w2,w15,w20,w57],[w84,w4,w2,w15,w20,w57],[w239,w437,w4,w2,w15,w20,w57],[w3,w4,w2,w409,w20,w57],[w3,w4,w2,w818,w20,w57],[w3,w443,w2,w20,w45,w57],[w27,w3,w443,w2,w20,w57],[w334,w3,w443,w2,w20,w57],[w3,w443,w2,w112,w20,w57],[w239,w3,w443,w2,w20,w57],[w30,w4,w2,w20,w25,w57],[w3,w4,w2,w20,w25,w45,w57],[w3,w4,w2,w25,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_21 : LevelN true s16_T 6 s16_d_6_21 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 506 [1248979607205311413,7740346196680579135,733510304501009979,7283752589931503428,1519168119876827918,12948887159875606075,651627057279359792,5984706870332637328,4304084434922965771,4662645458294487979,4278053367083562005,8283159329542264133,13205362503900179217,4294528848108581091,1203018750265372900,4255400484760761099,11048759325269041567,12877395734972904260,306251418987180725,6569444977711403345,5044137893398123819,5814895341886703118,14640622177415618736,4568523124749023,9208500240012391135,17415789243547355385,5963574398846712365,4336396342249456976,18398012915978464440,16093663822100772653,17992688653636071842,3864897171240193069,13092726845504283403,10682736849672265906,9288200690824053824,10816262110726269787,16361772749947144516,813925245070813856,826194251223183546,5449551447595223857,5407498461001485131,2480091600362976026,6642229684595526567,14042123270312381259,13198686801937019254,3310344426113628962,13446673116516507516,16693768459628240752,12876385881365949937,14042073327356037922,3319407652063983482,1107265581272456994,15865602438709850395,17523705233387359131,3173686485030386733,5862368654301813173]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_22 : List (List Nat) := [[w27,w3,w4,w2,w20,w25,w57],[w27,w3,w4,w2,w25,w57],[w3,w4,w2,w20,w25,w150,w57],[w82,w3,w4,w2,w20,w25,w57],[w3,w4,w2,w20,w25,w57,w401],[w334,w3,w4,w2,w20,w25,w57],[w3,w4,w2,w112,w20,w25,w57],[w3,w4,w2,w20,w25,w57,w123],[w124,w3,w4,w2,w20,w25,w57],[w239,w3,w4,w2,w20,w25,w57],[w3,w4,w2,w20,w168,w25,w57],[w3,w4,w2,w20,w25,w57,w446],[w447,w3,w4,w2,w20,w25,w57],[w448,w3,w4,w2,w20,w25,w57],[w3,w4,w2,w26,w31,w20,w57],[w3,w4,w2,w26,w20,w45,w57],[w3,w4,w2,w26,w45,w57],[w27,w3,w4,w2,w26,w57],[w334,w3,w4,w2,w26,w20,w57],[w3,w4,w2,w20,w45,w786],[w27,w3,w4,w2,w20,w786],[w3,w4,w2,w819,w20,w401],[w3,w4,w2,w20,w820,w57],[w821,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_22 : LevelN true s16_T 6 s16_d_6_22 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 285 [16190745273918742326,17713595440335549280,12750624079146114093,9531939326718053131,50976720683975391,13380426348938583940,17992393842040352835,12370116046823107885,9513872084511678212,16089591061049299679,16112504175016478418,5381806421677225938,595514452065440479,7608005515332342495,1204318541458387729,10751026187100459417,12972916351396142997,2504198969418101040,820696235235129127,12859783592930919483,12948098772374348000,3533940600727515360,265959221417746610,12698815323888990219,2161926881374745269,12773353425611063355,10448449040716837557,10377331733903249476,0]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_23 : List (List Nat) := [[w3,w4,w2,w819,w20,w123],[w124,w3,w4,w2,w819,w20],[w3,w4,w2,w819,w59,w20],[w3,w4,w2,w819,w20,w45],[w27,w3,w4,w2,w819,w20],[w3,w4,w2,w819,w20,w820],[w821,w3,w4,w2,w819,w20],[w30,w449,w4,w2,w20,w57],[w11,w30,w4,w2,w31,w20,w57],[w23,w11,w30,w4,w2,w20,w57],[w11,w90,w30,w4,w2,w20,w57],[w11,w90,w4,w2,w20,w57],[w11,w30,w4,w2,w20,w57,w379],[w508,w11,w30,w4,w2,w20,w57],[w11,w30,w371,w4,w2,w20,w57],[w11,w371,w4,w2,w20,w57],[w11,w30,w4,w2,w20,w45,w57],[w11,w27,w30,w4,w2,w20,w57],[w11,w30,w4,w2,w20,w57,w401],[w11,w334,w30,w4,w2,w20,w57],[w11,w30,w4,w2,w112,w20,w57],[w11,w30,w4,w2,w20,w57,w123],[w124,w11,w30,w4,w2,w20,w57],[w239,w11,w30,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_23 : LevelN true s16_T 6 s16_d_6_23 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 281 [13176164385889169732,4299547877288446816,267413371395746593,3678037576117601294,36604013586746128,13275205084677988363,806437975432563584,10019166715186819628,12903013296947338763,12947861071111438864,268158656954370816,6968998419773461425,13452533815397376011,4278613942331945491,265716433454084320,15067868836423135504,5979323311078879477,18427554157242152285,13750298000219950381,1043576967257782975,9848111625411659704,16105121715126253691,3327581656419373010,6398349449810905016,1098365904661020949,1950053559277727223,16347801119140659935,3312440281782955508,16347830127255716222,16348062021913018297,15798115086335094266,8]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_24 : List (List Nat) := [[w46,w176,w4,w2,w20,w57],[w11,w46,w4,w2,w20,w138,w57],[w11,w46,w94,w4,w2,w20,w57],[w11,w94,w4,w2,w20,w57],[w11,w46,w4,w2,w20,w401],[w11,w334,w46,w4,w2,w20],[w11,w46,w4,w2,w112,w20],[w11,w46,w4,w2,w20,w123],[w124,w11,w46,w4,w2,w20],[w239,w11,w46,w4,w2,w20],[w46,w176,w4,w2,w20],[w11,w46,w4,w2,w59,w20],[w372,w11,w46,w4,w2,w20],[w11,w90,w46,w4,w2,w20],[w11,w46,w4,w2,w20,w138],[w147,w11,w46,w4,w2,w20],[w11,w46,w94,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_24 : LevelN true s16_T 6 s16_d_6_24 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 462 [16734853815283582993,9491524834632339698,1419673478134184728,9606717548354513800,17431940036087176984,18222372847079120429,4702937916743679533,2897624231439578499,1460037313722071075,14062015815199458100,3310395462142340607,3312494511379051295,12790477721259508718,9806606777552396167,9404166030763960443,4268149685009381430,3311185018308768015,3293173367152238350,17560488821696344635,15797241780430729005,1097620893886298802,9164258684420940721,7101247009878213000,2198016896584615475,9808313191560635103,3312549202156384991,4688108547986028719,17500952065517351647,17905784369486704126,17500850851486896189,1036786977207164472,9287410010029047288,4467503925029648440,17532581454165455680,3899618042644226109,17904966880716519528,9371569607325483069,16084713995390672763,2199932244769389059,17500948052948222943,2139733033600740794,12375959914332158171,7904621285491868639,18303718734536967135,9800182419644018749,13315978092685200562,12361449776130982124,14119324355584062175,18066959579976805291,10089153361218580541,9670181314344588255,703160]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_25 : List (List Nat) := [[w11,w46,w4,w2,w20,w45],[w11,w27,w46,w4,w2,w20],[w11,w366,w4,w2,w20,w57],[w11,w32,w4,w2,w20,w57],[w11,w300,w4,w2,w20,w57],[w11,w3,w4,w2,w112,w20,w401],[w11,w3,w4,w2,w430,w20,w57],[w431,w11,w3,w4,w2,w20,w57],[w11,w207,w4,w2,w20,w57],[w11,w3,w71,w2,w20,w57],[w11,w3,w4,w2,w20,w195,w57],[w11,w3,w4,w241,w2,w20,w57],[w11,w334,w3,w4,w2,w112,w20],[w3,w4,w2,w112,w20,w172,w57],[w3,w4,w2,w20,w172,w57],[w11,w3,w2,w112,w20,w121,w57],[w11,w3,w2,w20,w121,w57],[w11,w3,w4,w112,w20,w72,w57],[w11,w3,w4,w20,w72,w57],[w294,w11,w3,w4,w112,w20,w57],[w239,w11,w3,w4,w2,w112,w20],[w11,w3,w4,w2,w112,w20,w123],[w3,w4,w2,w461,w20,w57],[w11,w164,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_25 : LevelN true s16_T 6 s16_d_6_25 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 498 [3545389476799856115,3184629735867593521,3559548182912483890,3548261337773503281,14067193973252080259,3310674260691477348,12880492304687565788,6129692712269384496,1228091003789052803,13261706175082206008,8469023514830007155,1747600689204162923,16075628628396910648,9476711659569747475,1224991240548823819,16071952160092204531,12745955111981004563,14041954948075478944,7743570881907912894,16347843146036215819,12731933497493032502,1102306533604319136,16073606147846826777,6642234453557902099,17366365168360955695,7795150700381429293,16100718247338178383,13221408787260791059,4463348859781856758,8869807438778008594,4552568007578616065,12876393726017764219,16072036141690632117,1431875645354234659,4465775414111976948,17295269384907370514,9256625526678479165,17989552444306349838,12083407091570310189,555833276280349663,9991485222801800096,14042129420214893435,121598010611141319,806343471374661763,14609871498779769867,135302124309503898,17510007494636407566,17874277516622667309,3310349289844793133,12709197589314068380,11690764207747794433,1314482853591657969,18096553196258768768,16128021368710041133,12877407289053814307,1418915429355311797,17560585134788590401,4268123180163099408,16085466178024231647,1418948004001046307,4106590608187]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_26 : List (List Nat) := [[w11,w74,w3,w4,w20,w57],[w186,w3,w4,w2,w20,w57],[w11,w199,w4,w2,w20,w57],[w124,w239,w11,w3,w4,w2,w20],[w451,w3,w4,w2,w20,w57],[w239,w11,w84,w4,w2,w20,w57],[w11,w84,w4,w2,w20,w57],[w3,w4,w35,w20,w45,w57],[w3,w4,w2,w20,w463,w39,w57],[w3,w4,w2,w463,w39,w57],[w30,w3,w4,w2,w20,w463,w57],[w30,w3,w4,w2,w463,w57],[w3,w4,w2,w20,w463,w57,w63],[w3,w4,w2,w20,w463,w63],[w46,w3,w4,w2,w20,w463,w57],[w46,w3,w4,w2,w20,w463],[w3,w4,w2,w112,w20,w463,w57],[w3,w4,w2,w20,w463,w57,w123],[w124,w3,w4,w2,w20,w463,w57],[w239,w3,w4,w2,w20,w463,w57],[w3,w4,w2,w20,w822,w463,w57],[w823,w3,w4,w2,w20,w463,w57],[w3,w824,w4,w2,w20,w39,w57],[w3,w824,w4,w2,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_26 : LevelN true s16_T 6 s16_d_6_26 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 345 [795847616028009483,12988575607425035115,12550955648206713008,13628982565958562019,816755388059829267,1241661142734013707,13453303094975376187,233607616573717171,11028817470733487931,12948282915064702011,17357922669910274330,17582965531917357885,1636815738500748093,795823985151815936,13259073258822648853,1153398383195425969,10588222968499413983,6125119566175785695,18211633523402258449,2646510891060666941,11869840116080268082,3737764853765514418,3680304358795976468,6563210973194499039,4845294156982908437,4635116556204270931,3544629999396183812,3544727023447653875,12695738833555414886,3833652917174484465,3539328152595794099,13431477026921017905,324351892929824052,10462988059023528005,6153639173444711265]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_27 : List (List Nat) := [[w30,w3,w824,w4,w2,w57],[w3,w824,w4,w2,w20,w63],[w46,w3,w824,w4,w2,w20,w57],[w46,w3,w824,w4,w2,w20],[w3,w824,w4,w20,w45,w57],[w3,w469,w4,w2,w20,w39,w57],[w30,w3,w469,w4,w2,w20,w57],[w3,w469,w4,w2,w20,w63],[w3,w4,w2,w20,w468,w57],[w825,w3,w4,w2,w20,w57],[w124,w3,w469,w4,w2,w20],[w3,w32,w4,w2,w20,w39,w57],[w12,w30,w4,w2,w20,w39,w57],[w12,w3,w4,w20,w39,w45,w57],[w82,w12,w3,w4,w20,w39,w57],[w82,w12,w3,w4,w20,w57],[w30,w366,w3,w4,w2,w20,w57],[w12,w30,w3,w4,w31,w20,w57],[w12,w3,w4,w31,w20,w57],[w12,w30,w3,w4,w20,w45,w57],[w12,w46,w4,w2,w20,w63],[w12,w3,w4,w20,w45,w57,w63],[w89,w12,w3,w4,w20,w57],[w12,w3,w4,w2,w112,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_27 : LevelN true s16_T 6 s16_d_6_27 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 347 [10489263503965901113,8584340152604266979,3898784902766781202,4616674540266828214,1374452429667638020,1036129056236970723,1289624006807489379,937682966145227067,16146267574754295280,807233954759444256,10164866474323566619,6569444585123041777,59459329144997163,1869259191982355541,4972066645476059995,16374508665520843860,4268005965306006797,2256647617156957191,16227931351964401147,12759297060750013264,17658114658706141360,12733247553124130225,2535829727276641328,1027668891372424786,1983048245962727939,2454887548438242352,809294241788277727,1228972816396926453,12733421158468297522,4890684097266038640,16096755398842974418,579]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_28 : List (List Nat) := [[w239,w12,w3,w4,w2,w20,w63],[w12,w3,w4,w2,w60,w20,w57],[w107,w12,w3,w4,w2,w20,w57],[w3,w207,w4,w2,w20,w63],[w12,w3,w4,w20,w45,w63],[w89,w12,w3,w4,w20,w63],[w12,w3,w4,w2,w60,w20,w63],[w107,w12,w3,w4,w2,w20,w63],[w12,w3,w4,w59,w20,w57],[w12,w3,w4,w2,w20,w138,w57],[w12,w94,w3,w4,w2,w20,w57],[w12,w46,w3,w4,w20,w45,w57],[w12,w46,w3,w4,w2,w20,w123],[w124,w12,w46,w3,w4,w2,w20],[w46,w300,w3,w4,w2,w20],[w12,w46,w3,w4,w59,w20],[w12,w46,w3,w4,w2,w20,w138],[w12,w46,w94,w3,w4,w2,w20],[w12,w46,w3,w4,w20,w45],[w3,w471,w4,w20,w45,w57],[w12,w3,w4,w112,w20,w45,w57],[w12,w3,w4,w20,w45,w57,w123],[w124,w12,w3,w4,w20,w45,w57],[w239,w12,w3,w4,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_28 : LevelN true s16_T 6 s16_d_6_28 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 297 [3737788514112462896,12769203806027461292,8218509874725593329,122499055544975655,12880544580398610016,2518424730805673521,3684279975978196838,1979107075342720802,60591745271096419,3009605077302358883,12927075886710107491,1024622450686501105,9671535326506541160,10751522995602736095,6643853098752259631,4927992646788726259,9529040325003592515,8218588025371124452,6946835652026564903,7365778905220969264,6882382250234887672,7151896794294862695,3700892621961413619,17527430184879012879,4122590403251920691,16092955982483008030,6007455256560221507,5454729]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_29 : List (List Nat) := [[w12,w3,w4,w20,w472,w45,w57],[w734,w12,w3,w4,w20,w45,w57],[w3,w4,w2,w20,w826,w57],[w12,w3,w4,w2,w20,w113,w57],[w12,w3,w4,w20,w72,w57],[w12,w3,w4,w2,w112,w20,w123],[w3,w473,w4,w2,w20,w57],[w12,w164,w3,w4,w2,w20,w57],[w827,w3,w4,w2,w20,w57],[w12,w3,w199,w4,w2,w20,w57],[w12,w3,w4,w263,w20,w57],[w124,w239,w12,w3,w4,w2,w20],[w828,w3,w4,w2,w20,w57],[w12,w3,w84,w4,w2,w20,w57],[w3,w474,w2,w20,w45,w57],[w27,w3,w474,w2,w20,w57],[w334,w3,w474,w2,w20,w57],[w3,w474,w2,w112,w20,w57],[w239,w3,w474,w2,w20,w57],[w3,w4,w234,w28,w20,w57],[w106,w3,w4,w28,w20,w57],[w27,w3,w4,w28,w20,w57],[w3,w4,w486,w28,w20,w57],[w3,w4,w28,w20,w57,w401]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_29 : LevelN true s16_T 6 s16_d_6_29 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 471 [1202775789494591315,1743655784903049443,13043920218865471536,4038333668577226832,3679731373655472440,2252890410000340258,1563508514127809299,14068336233273119044,3724676200025832956,12877393532222823189,3838281108450186674,16011386584737069854,4943038652395230032,125893941074735889,6107455133135025,1983886420976419921,3720838985900841263,16873618579626275121,3994785086966045328,8723095494755227953,2392285142954095031,1530653944604320442,8238174066678672019,12838481273651009457,11111855796243606310,1810017652882405274,8805560002730380059,7390795178292508567,10851750013128645570,6043661466705935118,795898149731374693,8448179395371154278,12734396468892816351,1897105700135771024,1338908404471815993,4292969386116223157,4260658230009223475,12988628412183154274,6155612215384412976,12685251127831212043,4463262639036535729,46789]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_30 : List (List Nat) := [[w552,w3,w4,w28,w20,w57],[w334,w3,w4,w28,w20,w57],[w3,w4,w2,w28,w112,w20,w57],[w239,w3,w4,w2,w28,w20,w57],[w23,w3,w4,w28,w20,w57],[w3,w4,w829,w28,w20,w57],[w3,w4,w28,w20,w57,w830],[w831,w3,w4,w28,w20,w57],[w476,w3,w4,w28,w20,w57],[w3,w4,w28,w112,w20,w57],[w3,w4,w28,w20,w57,w123],[w124,w3,w4,w28,w20,w57],[w239,w3,w4,w28,w20,w57],[w29,w3,w4,w112,w20,w57],[w29,w3,w4,w20,w57,w123],[w124,w29,w3,w4,w20,w57],[w239,w29,w3,w4,w20,w57],[w30,w4,w2,w20,w39,w57],[w30,w3,w4,w2,w31,w20,w57],[w30,w3,w4,w2,w20,w45,w57],[w334,w30,w3,w4,w2,w20,w57],[w3,w4,w234,w2,w20,w477],[w3,w4,w2,w20,w45,w477]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_30 : LevelN true s16_T 6 s16_d_6_30 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 507 [7913406628605326945,6153618085239297634,18161646254252142768,12732821978096751583,6969615046267179328,17559644757631961907,13354263155615864381,13115766759754186225,1992066536964448432,10428411819274264377,7030323060204452622,10825405447430868577,3533939432538967563,809252768826859698,803397687641316126,7354579149760016825,7360813775163577311,13142548663995294137,18428925459993702576,17945449381029951037,1011959031789253949,1986504235208138555,13342236481945055867,16975857622076562327,16809190767612649369,1419156406618788272,13333857460237349595,16117135778783116179,10428412227124565603,4299595875874442902,1955067030410422587,13372229313043849931,13377166376452275377,9897035978798283667,2966352801628781336,15838202805407547834,11734992709626836277,12779304349130656162,12388306424393507226,9289143841751559195,1982333846882964277,6565712350418798745,1573215706568920925,17945330493422630549,2852791121746330244,2203979046760912681,8246702375854748443,3766054252733961878]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_31 : List (List Nat) := [[w106,w3,w4,w2,w20,w477],[w27,w3,w4,w2,w20,w477],[w3,w4,w2,w832,w20,w57],[w94,w3,w4,w2,w20,w57],[w363,w3,w4,w2,w20,w45,w57],[w363,w3,w4,w2,w20,w401],[w552,w363,w3,w4,w2,w20],[w363,w3,w4,w2,w20,w123],[w124,w363,w3,w4,w2,w20],[w363,w3,w4,w2,w832,w20],[w363,w833,w3,w4,w2,w20],[w363,w94,w3,w4,w2,w20],[w363,w3,w4,w234,w2,w20],[w363,w3,w4,w2,w20,w45],[w106,w363,w3,w4,w2,w20],[w27,w363,w3,w4,w2,w20],[w192,w4,w2,w20,w39,w57],[w192,w4,w2,w20,w57],[w18,w4,w2,w20,w39,w45,w57],[w106,w18,w4,w2,w20,w39,w57],[w18,w4,w215,w2,w20,w39,w57],[w18,w4,w2,w20,w39,w150,w57],[w479,w18,w4,w2,w20,w39,w57],[w82,w18,w4,w2,w20,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_31 : LevelN true s16_T 6 s16_d_6_31 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 516 [2842353447129183841,7196729530942633625,16961041521916517994,4677332529581732331,12696795348842263476,792775027865268917,4251768261819581584,10427340753215362113,13453992686948782085,12684669941458148250,122714353642258512,3891585412015325619,10633007757422433043,2384211129433198696,793840118388500189,17944889601753310720,15785592902121097485,12756727652352205234,4900032088812233114,264332550854425351,3616726071321691678,6919324084417527938,15136992755478585600,440058183492305517,12754352481637171641,16068959164691063194,7030260196496290448,11223645996762676729,16819139867956831199,4247793506331594288,10821062636875100467,7414681973490585238,13984071525749645568,5400069418085093991,3533385109838658662,11033319443086492185,4463194632844730774,16073689284262223639,17429589431436817523,16106910725324105533,17415906240845715827,4466572334641362749,8349422040825854423,9502532807637408671,4463543531924820784,8349454073064578856,16096788924033392432,8349506849425536387,53951986]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_32 : List (List Nat) := [[w82,w18,w4,w2,w20,w57],[w18,w4,w486,w2,w20,w39,w57],[w334,w18,w4,w2,w20,w39,w57],[w18,w4,w2,w20,w204,w39,w57],[w147,w18,w4,w2,w20,w39,w57],[w18,w4,w2,w225,w20,w57],[w18,w3,w2,w222,w20,w57],[w364,w3,w4,w2,w20,w57],[w18,w3,w4,w2,w20,w472,w57],[w3,w196,w4,w2,w20,w57],[w18,w58,w4,w2,w20,w57],[w18,w3,w4,w2,w20,w475],[w18,w3,w4,w2,w20,w188,w57],[w18,w3,w4,w2,w20,w188],[w106,w18,w3,w4,w2,w112,w57],[w106,w239,w18,w3,w4,w2,w57],[w18,w32,w4,w2,w20,w57],[w3,w4,w2,w834,w20,w57],[w18,w4,w2,w374,w20,w57],[w18,w3,w4,w2,w20,w835,w57],[w836,w3,w4,w2,w20,w57],[w18,w3,w4,w2,w430,w57],[w431,w18,w3,w4,w2,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_32 : LevelN true s16_T 6 s16_d_6_32 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 453 [5480382732941988323,8349453273693437427,8664355602916982270,8349563224855315423,16130706658777358143,9433186710870136179,7590413760974316511,1021073247142433759,4465478352862753977,1274775319086163670,3869351523294326963,3477906277115955985,3179031729913673715,13132741727019447193,2126788655980982659,17754789960043816217,6175194532505065533,6981810967006481942,11982687046437600256,7301425051498493454,7594159053354001750,16086404187803606918,1055614068288519811,6225755753845929142,16590689697335221093,17634437094210384102,17324978338826384701,1055614064586262845,6226318703799350454,11978996201285548901,17430663654283804774,16076698647648787641,16082832802751363411,12747783904501301123,1842274836256472560,7012867348926719253,1587894448031143505,18090508174936638990,16611595353955763808,9502317860689234848,1394755974812942616,1541657385105425153,1050343358482252515,1024925814363318539,12803983446230905065,4841576667833642545,189198]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_33 : List (List Nat) := [[w837,w3,w4,w2,w20,w57],[w18,w86,w4,w2,w20,w57],[w3,w200,w4,w2,w20,w57],[w18,w3,w71,w2,w20,w57],[w18,w3,w4,w2,w20,w195,w57],[w334,w18,w3,w4,w2,w112,w20],[w124,w334,w18,w3,w4,w2,w20],[w18,w4,w2,w20,w113,w57],[w18,w3,w2,w20,w121,w57],[w18,w3,w4,w20,w72,w57],[w294,w18,w3,w4,w20,w57],[w365,w3,w4,w2,w20,w57],[w18,w199,w4,w2,w20,w57],[w3,w78,w4,w2,w20,w57],[w3,w4,w2,w31,w20,w39,w57],[w90,w3,w4,w2,w20,w39,w57],[w3,w371,w4,w2,w20,w39,w57],[w30,w4,w2,w20,w39,w63],[w30,w46,w4,w2,w20,w39,w57],[w30,w46,w4,w2,w20,w39],[w82,w30,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w20,w204,w57],[w147,w30,w3,w4,w2,w20,w57],[w30,w4,w564,w2,w20,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_33 : LevelN true s16_T 6 s16_d_6_33 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 459 [6175194532513113441,1604514661327572502,7039660696436586081,17754679893098652854,1028617000645481789,1949603101994639238,16335500458616426726,40835055229819696,4463549050189124441,17513983409638334281,16071997658266298685,12900648244390968915,1024731502019308406,4465763092008698847,14939530202535157673,17778027634001264124,2683572091012270397,14501010567335901007,4463165353506365248,10655321687177213865,4124727140870560014,17418112585758087987,16075104062415698237,17946328975561823587,7743580026005555773,12747855991296356361,11039798178836879281,16085052198981577900,16802940748557779619,10752975201654873648,5445109873930004117,10808808340748015947,6569392151631848974,10669338766026518709,11362830064867663636,7196536258120223758,12329467318028742294,1160131637453499163,6614395990269562352,1459536474131868459,4466198197610353072,6502618765862894410,122077314055552498,1953205516898418971,13483244096273120287,11808187094251994033,3321456721099107257,11808187234706432991,1265825559936692780,8808463936663894293,15801173623534625759,2210736]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_34 : List (List Nat) := [[w30,w4,w2,w31,w20,w39,w57],[w30,w370,w4,w2,w20,w39,w57],[w30,w4,w2,w249,w20,w39,w57],[w16,w30,w4,w2,w20,w39,w57],[w30,w4,w2,w20,w39,w38,w57],[w30,w4,w2,w20,w39,w838,w57],[w519,w30,w4,w2,w20,w39,w57],[w400,w30,w4,w2,w20,w39,w57],[w30,w4,w2,w20,w39,w45,w57],[w106,w30,w4,w2,w20,w39,w57],[w30,w4,w215,w2,w20,w39,w57],[w30,w4,w2,w20,w39,w150,w57],[w479,w30,w4,w2,w20,w39,w57],[w82,w30,w4,w2,w20,w39,w57],[w82,w30,w4,w2,w20,w57],[w30,w4,w486,w2,w20,w39,w57],[w334,w30,w4,w2,w20,w39,w57],[w30,w4,w2,w20,w204,w39,w57],[w147,w30,w4,w2,w20,w39,w57],[w46,w4,w2,w20,w39,w63],[w3,w4,w486,w2,w20,w39,w63],[w334,w3,w4,w2,w20,w39,w63],[w89,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w112,w20,w39,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_34 : LevelN true s16_T 6 s16_d_6_34 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 146 [1951700303441288971,12961178356438508511,4464672190732385777,17402998944306453323,12780380379682790205,12751233426010095089,4466197918020246283,3389900674091932995,18348754572505444624,5421755281270049597,17992970656688747487,18209143713680436029,12339288130705136445,16950970313028271024,5454989562692482015,4466361059321831953,4463326379452076300,7183306278112067628,17308527369493143355,16086959290107841597,17400851163620517571,1966036600077683773,4466097343737093915,329703730108]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_35 : List (List Nat) := [[w239,w3,w4,w2,w20,w39,w63],[w3,w4,w2,w60,w20,w39,w57],[w3,w4,w2,w60,w39,w57],[w107,w3,w4,w2,w20,w39,w57],[w107,w3,w4,w2,w39,w57],[w3,w4,w2,w20,w204,w39,w63],[w3,w4,w2,w20,w204,w63],[w147,w3,w4,w2,w20,w39,w63],[w147,w3,w4,w2,w20,w63],[w3,w4,w2,w20,w113,w39,w57],[w3,w4,w2,w20,w113,w57],[w147,w3,w4,w2,w20,w39,w57],[w3,w4,w234,w2,w20,w39,w63],[w3,w4,w2,w20,w39,w45,w63],[w106,w3,w4,w2,w20,w39,w63],[w27,w3,w4,w2,w20,w39,w63],[w3,w4,w215,w2,w20,w39,w63],[w3,w4,w2,w20,w39,w150,w63],[w479,w3,w4,w2,w20,w39,w63],[w82,w3,w4,w2,w20,w39,w63],[w82,w3,w4,w2,w20,w63],[w3,w4,w373,w2,w20,w39,w63],[w89,w3,w4,w2,w20,w39,w63],[w3,w4,w2,w60,w20,w39,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_35 : LevelN true s16_T 6 s16_d_6_35 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 287 [10466607692603724059,18175950767602648031,9724639654173584283,8624907718194075921,15263788947494909879,8911370615487445722,1967296731682816991,13532259088619078673,1459467209125778399,13596844174306429787,13001115809133688700,8867793579169225547,445992131361902081,4466358349419765691,15266951282317635677,433192218810956548,13512751622038991067,11028103007344279033,3124138436588974304,1446794233872339067,5598449329627660475,15266942323588557744,3538091938638016712,13636326185429351190,10177567944827199286,12914586362908038111,4465016930974907899,2842355419978789754,16072840969449443555,13534406722885203875,18248009229174814259,4463317777696153394,4819941347197914124,2586155923432071601,16121667712357557215,141510371]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_36 : List (List Nat) := [[w3,w4,w2,w60,w39,w63],[w107,w3,w4,w2,w20,w39,w63],[w107,w3,w4,w2,w39,w63],[w3,w4,w2,w20,w113,w39,w63],[w3,w4,w2,w20,w113,w63],[w3,w4,w2,w59,w20,w39,w57],[w46,w3,w4,w2,w138,w39,w57],[w3,w4,w2,w20,w138,w39,w57],[w3,w4,w2,w138,w39,w57],[w46,w94,w3,w4,w2,w39,w57],[w94,w3,w4,w2,w20,w39,w57],[w94,w3,w4,w2,w39,w57],[w3,w199,w4,w2,w20,w39,w57],[w82,w46,w3,w4,w2,w20,w57],[w46,w3,w4,w486,w2,w20,w39],[w46,w3,w4,w2,w20,w39,w401],[w552,w46,w3,w4,w2,w20,w39],[w334,w46,w3,w4,w2,w20,w39],[w46,w3,w4,w2,w112,w20,w39],[w46,w3,w4,w2,w20,w39,w123],[w124,w46,w3,w4,w2,w20,w39],[w239,w46,w3,w4,w2,w20,w39],[w46,w3,w4,w2,w20,w204,w39],[w46,w3,w4,w2,w20,w39,w500]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_36 : LevelN true s16_T 6 s16_d_6_36 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 281 [16420048903608144305,16108881051299313591,10096575565992221155,4464276404525326251,16419872569262414669,1232608698652556214,12804217211726008644,13708378987577179068,1707642571726736308,3315126173336069087,16121538898730644082,49044797167583971,48197096691763211,1775508809806951391,1226349356368781243,16130748440175646912,18280398620471441571,68643678681292349,10482990217263251675,1160573272076836635,11146958693889687025,428931920965003961,12374643277305410527,72252272178839809,11474595378699546692,17347652391108075283,356874670524780349,5503189098573368244,18392136776624763871,4463354061525409538,16070196135800094815,16082439971659444931,4463419208628876292,5612575283145163162,16073418628617149104,16072135400720958195,16076515548860465859,916206406633126307]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_37 : List (List Nat) := [[w214,w46,w3,w4,w2,w20,w39],[w147,w46,w3,w4,w2,w20,w39],[w506,w46,w3,w4,w2,w20,w39],[w46,w3,w4,w2,w59,w20,w39],[w372,w46,w3,w4,w2,w20,w39],[w46,w116,w3,w4,w2,w20,w39],[w90,w46,w3,w4,w2,w20,w39],[w46,w3,w4,w2,w20,w138,w39],[w46,w3,w4,w2,w138,w39],[w46,w94,w3,w4,w2,w20,w39],[w46,w94,w3,w4,w2,w39],[w46,w3,w199,w4,w2,w20,w39],[w46,w3,w199,w4,w2,w20],[w46,w3,w4,w234,w2,w20,w39],[w46,w3,w4,w2,w20,w39,w45],[w106,w46,w3,w4,w2,w20,w39],[w27,w46,w3,w4,w2,w20,w39],[w46,w3,w4,w215,w2,w20,w39],[w46,w3,w4,w2,w20,w39,w150],[w479,w46,w3,w4,w2,w20,w39],[w82,w46,w3,w4,w2,w20,w39],[w82,w46,w3,w4,w2,w20],[w3,w2,w249,w20,w39,w38,w57],[w3,w4,w249,w20,w39,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_37 : LevelN true s16_T 6 s16_d_6_37 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 271 [5786557847009358011,17572930230694048987,17572774187557211642,5619090317677747979,1999476050522665152,16162854961078093955,350999385614601714,3310182344758189824,5617332295946942475,3187974784124247857,7011529664877565151,5616018908783948971,18282667110433087345,4463353766211594813,1503929686309985259,3030357115602788103,4466932103738405339,16105239442905698474,4466083997247715315,12392566935351450554,4463103849548537614,13929054941403279471,11592172718880017905,1504127209143188147,120412182620499786,17344171200711455460,12354208806651007309,446809052029378475,16083164944173363217,7003441288877905312,1307415061554275551,3392095486259172913,7216137928107851624,7364551834902329903,7147816099093805391,17915564956239406303,8236503598535793213,1023011049222247171,16378530836950267409,3802122470000130800,2656925328197493983,11869277358830826681,594]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_38 : List (List Nat) := [[w106,w3,w4,w249,w20,w39,w57],[w3,w4,w215,w249,w20,w39,w57],[w82,w3,w4,w249,w20,w39,w57],[w82,w3,w4,w249,w20,w57],[w3,w4,w2,w678,w20,w39,w57],[w3,w4,w2,w20,w39,w839,w57],[w510,w3,w4,w2,w20,w39,w57],[w840,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w841,w20,w39,w57],[w3,w4,w2,w20,w39,w842,w57],[w509,w3,w4,w2,w20,w39,w57],[w843,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w844,w20,w39,w57],[w845,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w249,w20,w204,w57],[w147,w3,w4,w2,w249,w20,w57],[w3,w4,w2,w20,w255,w39,w57],[w3,w4,w616,w2,w20,w39,w57],[w3,w4,w2,w20,w39,w496,w57],[w3,w4,w2,w20,w496,w57],[w3,w4,w497,w2,w20,w39,w57],[w3,w4,w497,w2,w20,w57],[w3,w4,w517,w2,w20,w39,w57],[w16,w3,w2,w20,w39,w57,w256]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_38 : LevelN true s16_T 6 s16_d_6_38 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 199 [16091964800026063442,818341912878559667,2475672523158477579,17344702683149185803,12950985693819867725,813957797685402512,12876104853831226033,5617316731247639316,5616761850377780402,3662075160455854786,11695272844989545259,505446256384916299,16069746027982161591,338526895626040372,1995177109845225659,1525618790112769247,16112563686097543010,17492741673763350324,3124138437094703949,3809776295439182939,14178804139055908455,14178373823536122900,12731875925733586356,11210389591783969109,7713035445667826847,461771160735]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_39 : List (List Nat) := [[w16,w3,w4,w20,w39,w45,w57],[w82,w16,w3,w4,w20,w39,w57],[w82,w16,w3,w4,w20,w57],[w37,w4,w2,w20,w39,w38,w57],[w37,w4,w2,w20,w39,w57],[w41,w3,w2,w20,w39,w38,w57],[w519,w3,w2,w20,w39,w38,w57],[w3,w2,w20,w39,w38,w57,w256],[w3,w4,w2,w39,w38,w45,w57],[w27,w3,w4,w2,w39,w38,w57],[w82,w3,w4,w2,w20,w38,w57],[w155,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w204,w38,w57],[w147,w3,w4,w2,w20,w38,w57],[w3,w4,w2,w20,w39,w812,w57],[w846,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w383,w20,w39,w57],[w847,w3,w4,w2,w20,w39,w57],[w3,w4,w813,w2,w20,w39,w57],[w41,w3,w4,w2,w39,w45,w57],[w27,w41,w3,w4,w2,w39,w57],[w82,w41,w3,w4,w2,w20,w57],[w41,w3,w4,w2,w20,w204,w57],[w147,w41,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_39 : LevelN true s16_T 6 s16_d_6_39 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 158 [13201421952395464181,13065728896900218361,5616183025772668341,17358221192231361379,12779873493463092029,1019415650543735330,3257474593022817503,1563082449815293426,16098966025787946207,2645905324077396292,16083674940422075570,12847532836006001972,12879790118777064357,3101773640237338101,17531946781698120539,16070732118449650608,813861809821913924,13381396120193880242,13052042096897295402,15783905315750196658]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_40 : List (List Nat) := [[w37,w4,w2,w20,w39,w838,w57],[w519,w3,w2,w20,w39,w838,w57],[w3,w4,w2,w20,w838,w150,w57],[w82,w3,w4,w2,w20,w838,w57],[w848,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w204,w838,w57],[w147,w3,w4,w2,w20,w838,w57],[w3,w4,w2,w20,w39,w849,w57],[w850,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w851,w20,w39,w57],[w852,w3,w4,w2,w20,w39,w57],[w3,w4,w853,w2,w20,w39,w57],[w519,w3,w4,w2,w20,w150,w57],[w82,w519,w3,w4,w2,w20,w57],[w519,w3,w4,w2,w20,w204,w57],[w147,w519,w3,w4,w2,w20,w57],[w97,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w112,w20,w39,w256],[w3,w4,w2,w402,w20,w39,w57],[w118,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w204,w39,w256],[w3,w4,w2,w20,w204,w256],[w3,w4,w2,w20,w520,w39,w57],[w3,w4,w2,w20,w520,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_40 : LevelN true s16_T 6 s16_d_6_40 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 164 [5616308432529437202,836309632960897731,12735393454919889586,13705825447325671609,3809799293492726710,3768932851502856975,17705069745271761883,13187107449588110413,2349483874303287988,849481249822848436,12846030711878820026,13277983509601115978,4962722471239334585,13236215250455082057,25714806791993479,10686474242511658939,13337323551460539568,409928150270474167,411428541256388789]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_41 : List (List Nat) := [[w524,w3,w4,w2,w20,w39,w57],[w524,w3,w4,w2,w20,w57],[w3,w4,w2,w119,w20,w39,w57],[w3,w4,w2,w20,w403,w39,w57],[w3,w404,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w39,w525,w57],[w3,w854,w4,w2,w20,w39,w57],[w82,w400,w3,w4,w2,w20,w57],[w400,w3,w4,w2,w112,w20,w39],[w124,w400,w3,w4,w2,w20,w39],[w400,w3,w4,w2,w20,w204,w39],[w214,w400,w3,w4,w2,w20,w39],[w3,w4,w2,w222,w20,w39,w57],[w3,w2,w222,w20,w39,w57],[w27,w3,w4,w2,w20,w39,w57],[w855,w3,w4,w2,w20,w39,w57],[w855,w3,w4,w2,w20,w57],[w727,w3,w4,w2,w20,w39,w57],[w3,w4,w234,w20,w39,w45,w57],[w722,w4,w2,w20,w39,w45,w57],[w366,w3,w4,w2,w20,w39,w57],[w366,w4,w2,w20,w39,w45,w57],[w366,w4,w2,w20,w39,w57],[w420,w3,w4,w2,w20,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_41 : LevelN true s16_T 6 s16_d_6_41 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 194 [13527200155784502043,17657219226689450417,5616241333914809421,8380632368971624612,13164140074638183355,7710743564233531165,13638271431691073465,7740280550967271180,484060751839934896,3119717666259226098,16819082815911701323,5618731006979554800,3119757976485469172,3572786650484714315,1202656105632324377,698308188583252245,5617101775865649924,3533931191488274181,1504076097777896209,12759596105655992255,16071951950051389744,5425477614752183124,283871]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_42 : List (List Nat) := [[w27,w3,w4,w20,w39,w45,w57],[w3,w4,w215,w20,w39,w45,w57],[w82,w3,w4,w20,w39,w45,w57],[w82,w3,w4,w20,w45,w57],[w3,w4,w20,w39,w45,w57,w401],[w552,w3,w4,w20,w39,w45,w57],[w3,w4,w2,w20,w204,w45,w57],[w147,w3,w4,w2,w20,w45,w57],[w3,w4,w2,w20,w39,w472,w57],[w605,w3,w4,w2,w20,w39,w57],[w3,w58,w4,w2,w20,w39,w57],[w58,w4,w2,w20,w39,w57],[w3,w4,w529,w2,w20,w39,w57],[w3,w4,w2,w20,w39,w45,w57],[w3,w4,w2,w20,w39,w475],[w3,w4,w2,w20,w188,w39,w57],[w3,w4,w2,w20,w188,w39],[w106,w27,w3,w4,w20,w39,w57],[w106,w82,w3,w4,w20,w39,w57],[w106,w82,w3,w4,w20,w57],[w106,w3,w4,w20,w39,w57,w401],[w3,w4,w571,w2,w20,w39,w57],[w27,w3,w4,w527,w2,w20,w57],[w3,w4,w527,w2,w20,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_42 : LevelN true s16_T 6 s16_d_6_42 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 262 [6462861542866375903,11172081909573607189,5814346477102017171,795830080789756763,836338356860432563,8452680040077790011,11911446611072085771,13541216529396135179,17561992377092362416,13064362231669698742,51809593806114289,2471906458887480891,16091683486906518369,18111707149626338644,5450691820279647729,16070618055207263066,5416467422985478500,12757390558467776338,10735368620237088016,5216922449071094347,5065975202524225412,16999692971836531935,4464953852596313952,16099029461363908573,16115210199908611684,16112570728378381668,11983498506901780580,7268634241246055920,8880523997427118256,16128883375500222363,836304272151392612,10830581392972094219,4052660985257437595,17520374454259528671,5416505558355695181,367418667615565234]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_43 : List (List Nat) := [[w3,w4,w527,w2,w20,w57],[w793,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w755,w20,w39,w57],[w27,w3,w4,w2,w20,w204,w57],[w147,w27,w3,w4,w2,w20,w57],[w3,w4,w2,w856,w20,w39,w57],[w82,w3,w4,w2,w20,w39,w57],[w534,w3,w4,w2,w20,w39,w57],[w3,w4,w215,w20,w39,w150,w57],[w3,w4,w215,w20,w150,w57],[w334,w3,w4,w215,w20,w39,w57],[w3,w4,w215,w2,w20,w57,w500],[w214,w3,w4,w215,w2,w20,w57],[w366,w4,w2,w20,w39,w150,w57],[w432,w3,w4,w2,w20,w39,w57],[w82,w3,w4,w20,w39,w150,w57],[w77,w3,w4,w2,w39,w150,w57],[w3,w4,w2,w20,w204,w150,w57],[w147,w3,w4,w2,w20,w150,w57],[w3,w4,w2,w20,w39,w857,w57],[w436,w3,w4,w2,w20,w39,w57],[w3,w4,w539,w2,w20,w39,w57],[w3,w4,w2,w20,w39,w858],[w3,w4,w2,w20,w39,w193,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_43 : LevelN true s16_T 6 s16_d_6_43 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 194 [3124138438074913105,6115611493277192469,16595196656851672933,842256350594707520,3124131116466791647,526340891742023925,5616184812920851952,14789244434654123559,16088913928777901279,8421563412785816948,6446022738895702919,6054893939238532319,8421475451785671903,5616186049871001048,14030319415471693621,5616040522829455266,18194279409553301301,12745162816075777869,839690367494737397,4290717636208117147,5619178276891476912,4251600966300594919,8421540311009545003,5446254586517396335,9531981016323171514,9574371645540814325,2641393]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_44 : List (List Nat) := [[w3,w4,w2,w20,w39,w193],[w479,w82,w3,w4,w20,w39,w57],[w479,w82,w3,w4,w20,w57],[w479,w3,w4,w2,w20,w57,w500],[w214,w479,w3,w4,w2,w20,w57],[w3,w4,w859,w2,w20,w39,w57],[w860,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w861,w20,w39,w57],[w82,w3,w4,w486,w20,w39,w57],[w82,w334,w3,w4,w20,w39,w57],[w82,w3,w4,w2,w20,w204,w57],[w147,w82,w3,w4,w2,w20,w57],[w82,w3,w4,w859,w2,w20,w57],[w82,w3,w4,w486,w20,w57],[w82,w334,w3,w4,w20,w57],[w82,w3,w4,w2,w112,w20,w57],[w239,w82,w3,w4,w2,w20,w57],[w3,w4,w2,w374,w20,w39,w57],[w3,w4,w2,w862,w20,w39,w57],[w3,w4,w2,w20,w39,w835,w57],[w863,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w39,w488,w57],[w3,w4,w2,w20,w488,w57],[w489,w3,w4,w2,w20,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_44 : LevelN true s16_T 6 s16_d_6_44 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 225 [16139646787855597046,11867307037006100659,9574542142414215755,16093698963311971827,12900083886387561092,16098202602918399472,17394273768040936820,9574387392561542989,7083597974861270512,16093847761145689196,16088772620671055748,5617496323658138244,4252436283689661064,5617602385608916469,16117043795606167448,12731882118628752260,14433466661157228025,5479485857818413979,17835344807124548411,13381243374921292605,4903024775168833971,9574609162075157259,4254507434068979902,265876064380337651,814053455181450139,5616182365619806107,13091750810180236232,3119652388466284131,4256945261801188171,13380921131511182929,13525399882171771315,6569445358386262975,460405878547526955,54557364292]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_45 : List (List Nat) := [[w489,w3,w4,w2,w20,w57],[w334,w3,w4,w2,w20,w39,w57],[w300,w3,w4,w2,w20,w39,w57],[w572,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w112,w20,w39,w401],[w3,w4,w2,w430,w20,w39,w57],[w431,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w204,w39,w401],[w3,w4,w2,w20,w204,w401],[w3,w4,w2,w20,w528,w39,w57],[w3,w4,w2,w20,w528,w57],[w864,w3,w4,w2,w20,w39,w57],[w864,w3,w4,w2,w20,w57],[w3,w86,w4,w2,w20,w39,w57],[w86,w4,w2,w20,w39,w57],[w3,w4,w573,w2,w20,w39,w57],[w3,w4,w2,w20,w553,w39,w57],[w3,w4,w2,w554,w20,w39,w57],[w3,w4,w2,w20,w39,w397,w57],[w3,w4,w2,w20,w397,w57],[w3,w4,w2,w20,w501,w39,w57],[w3,w4,w2,w20,w501,w57],[w3,w207,w4,w2,w20,w39,w57],[w334,w3,w71,w2,w20,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_45 : LevelN true s16_T 6 s16_d_6_45 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 289 [816755388059851185,10970188442277860619,4268232936852861919,815280033828449439,12877070828097319744,5618320566299046582,12791367650168468025,13514089426404526137,10066741458781949432,6596569607802405760,361844143664356139,11187815608950723720,6175194532518869891,13489134166603937024,13071227308972882824,13086151778705480025,5618886655885687697,7393673892368587669,1274847771371471944,13069922991458031003,3124138439675195873,1986373585283535029,12806295266006249909,16081047136239566331,12747914511874898516,4536214648084582747,17303058676181929219,504608050987944269]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_46 : List (List Nat) := [[w3,w4,w71,w2,w20,w39,w57],[w3,w71,w2,w20,w39,w57],[w334,w3,w243,w2,w20,w39,w57],[w3,w4,w2,w20,w195,w39,w57],[w3,w4,w241,w2,w20,w39,w57],[w334,w3,w4,w2,w20,w368,w57],[w3,w4,w2,w20,w39,w368,w57],[w3,w4,w2,w20,w368,w57],[w334,w3,w4,w498,w2,w20,w57],[w3,w4,w498,w2,w20,w39,w57],[w3,w4,w498,w2,w20,w57],[w334,w3,w4,w2,w112,w20,w39],[w124,w334,w3,w4,w2,w20,w39],[w334,w3,w4,w2,w20,w204,w39],[w214,w334,w3,w4,w2,w20,w39],[w3,w4,w2,w20,w39,w121,w57],[w3,w2,w112,w20,w39,w121,w57],[w3,w2,w20,w39,w121,w57],[w162,w3,w2,w112,w20,w39,w57],[w3,w4,w2,w20,w39,w72,w57],[w3,w4,w112,w20,w39,w72,w57],[w3,w4,w20,w39,w72,w57],[w294,w3,w4,w112,w20,w39,w57],[w294,w3,w4,w20,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_46 : LevelN true s16_T 6 s16_d_6_46 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 271 [17489329889164864331,7713967831329241421,17892760903693647347,16140687706691722045,16090002031148972180,17979740851966551668,13352603987530213453,7771328353915409631,10727308869979905799,16076588290425271487,12756676808917434532,16811361904281381641,16071743932006954207,11880218446544107380,4201283543502573041,6569444538315916255,5354204175629415723,5617858864390992692,10727385378093028696,1085443675233275381,13092250948846090527,4922453107034731954,17871871976585907701,16107772743262341453,5617042893887634324,13280543562130234313,16085497008539098884,2788491997981423732,16116779951107037995,16072950943020690340,18052448183644977603,7722313597840988493,16125787153753355952,13261835055597796772,16125787150361776304,16072946379730304676,4371936048512367299,7999434933794814003,18036350967257648635,6983312376044564507,12971738826319915369,29802885696420]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_47 : List (List Nat) := [[w216,w3,w4,w2,w112,w20,w57],[w216,w3,w4,w2,w20,w39,w57],[w216,w3,w4,w2,w20,w57],[w239,w3,w4,w2,w112,w20,w39],[w239,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w112,w20,w39,w123],[w3,w4,w2,w112,w20,w39,w500],[w147,w3,w4,w2,w112,w20,w39],[w164,w3,w4,w2,w20,w39,w57],[w164,w4,w2,w20,w39,w57],[w545,w3,w4,w2,w20,w39,w57],[w74,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w204,w39,w123],[w3,w4,w2,w20,w204,w123],[w3,w4,w865,w2,w20,w39,w57],[w3,w4,w2,w263,w20,w39,w57],[w3,w4,w2,w112,w20,w39,w57],[w3,w4,w2,w20,w217,w39,w57],[w3,w4,w2,w20,w217,w57],[w124,w239,w3,w4,w2,w20,w39],[w124,w147,w3,w4,w2,w20,w39],[w124,w147,w3,w4,w2,w20],[w3,w84,w4,w2,w20,w39,w57],[w84,w4,w2,w20,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_47 : LevelN true s16_T 6 s16_d_6_47 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 257 [16883426261913764929,10128948553742001375,12876554057561519327,4939344955723942741,11880368405382500779,5616060319740590279,3120418402037996299,16081032588779904908,919824332156880052,15788298632504930587,11114316247770137617,1286884068352767199,7740486655705198916,18136757522933693243,10037945255053735110,11190865342652534964,842379474739971828,13513980850352742331,13033341515509380319,859109299412186811,11220422320457059308,11291896160313738411,13092726867384864793,5619279251700692914,8866942114371736714,16085536190682231009,13033324197865176500,13033148718084125116,265837382513432315,12776797843498318016,1157901309186216012,5618929787656147035,1059717119862315976,27]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_48 : List (List Nat) := [[w3,w4,w771,w2,w20,w39,w57],[w3,w4,w2,w772,w20,w39,w57],[w239,w3,w4,w2,w20,w204,w39],[w214,w239,w3,w4,w2,w20,w39],[w3,w4,w2,w20,w39,w866,w57],[w3,w4,w2,w20,w39,w445,w57],[w147,w3,w4,w2,w20,w204,w39],[w3,w4,w2,w20,w204,w39,w500],[w3,w4,w2,w20,w204,w500],[w3,w4,w2,w20,w204,w39,w57],[w3,w4,w2,w20,w445,w57],[w548,w3,w4,w2,w20,w39,w57],[w3,w4,w502,w20,w39,w57],[w167,w3,w4,w2,w20,w39,w57],[w167,w3,w4,w20,w39,w57],[w3,w4,w867,w2,w20,w39,w57],[w3,w4,w2,w536,w20,w39,w57],[w214,w147,w3,w4,w2,w20,w39],[w214,w147,w3,w4,w2,w20],[w147,w84,w4,w2,w20,w39,w57],[w3,w4,w672,w2,w20,w39,w57],[w3,w4,w2,w146,w20,w39,w57],[w147,w3,w4,w2,w138,w39,w57],[w3,w84,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_48 : LevelN true s16_T 6 s16_d_6_48 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 247 [4251600660820314946,411198935107810527,9634369151392527387,16420101486475786251,16139579436213975839,16076648906806478547,13527437026998859444,16088050074507199711,14186263287640602067,9237745613250018117,2163991901792590603,13092081903375630516,16264217221080676018,13088791249946540976,5804308157528685395,16072071971348313311,5616187355540701892,351204965218366375,13495966415348004535,5455051354286306527,5616088957096213428,5616077454136249271,5619282937631584268,1945761296066862956,1785612240326194971,3106077378627552479,9536384787371285451,18320064444118577163,2002856018916466432,6569392151527010331,1013784992176713909,110816]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_49 : List (List Nat) := [[w3,w4,w2,w146,w20,w57],[w3,w4,w2,w20,w138,w57],[w30,w4,w2,w549,w20,w57],[w3,w4,w549,w20,w45,w57],[w106,w3,w4,w549,w20,w57],[w3,w4,w2,w549,w112,w20,w57],[w239,w3,w4,w2,w549,w20,w57],[w3,w4,w234,w2,w20,w551],[w3,w4,w2,w20,w45,w551],[w106,w3,w4,w2,w20,w551],[w27,w3,w4,w2,w20,w551],[w3,w4,w2,w20,w221,w45,w57],[w27,w3,w4,w2,w20,w221,w57],[w3,w4,w2,w20,w160,w57],[w3,w4,w2,w20,w221,w401],[w552,w3,w4,w2,w20,w221],[w3,w4,w2,w20,w221,w123],[w124,w3,w4,w2,w20,w221],[w3,w4,w234,w2,w20,w221],[w3,w4,w2,w20,w221,w45],[w106,w3,w4,w2,w20,w221],[w27,w3,w4,w2,w20,w221]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_49 : LevelN true s16_T 6 s16_d_6_49 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 499 [13094228024915333899,9274319560348186034,4702281220585706757,13045611685949583579,17386361938766470656,16121846505519684685,18285985651643980996,14186116012429929549,5814756949273676573,820693848911320331,6224168982402897505,7040633263333105509,1082565224611955935,5719583625906614349,7432671558908646934,1949603123467412238,8246702375854748430,3766054252714353078,2842353445100189281,15339237657228488934,16961033049288220258,4856625492676260331,5815056532683043764,10101833451892985331,4697448169133607936,12877395203082355521,4253720989901381760,3616726144235819280,6954464114304713602,7913406626324674145,7409792915387408386,12773335225842136128,4915176358313909021,12370017822696849632,4948236669666341730,1036216044248644359,3595603305018911682,1288986675442484864,15339087442052133651,217970732009730920,1615618947298284767,5618346298280672289,16077401802244384461,3684872625593945556,17741423874031874150,56653]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_50 : List (List Nat) := [[w3,w4,w2,w20,w221,w160],[w555,w3,w4,w2,w20,w221],[w3,w4,w2,w20,w221,w138],[w30,w192,w4,w2,w20,w57],[w40,w30,w4,w2,w31,w20,w57],[w40,w30,w370,w4,w2,w20,w57],[w40,w30,w4,w2,w20,w45,w57],[w40,w106,w30,w4,w2,w20,w57],[w40,w30,w4,w486,w2,w20,w57],[w40,w334,w30,w4,w2,w20,w57],[w40,w3,w2,w222,w20,w57],[w40,w727,w3,w4,w2,w20,w57],[w40,w3,w4,w234,w20,w45,w57],[w40,w3,w4,w234,w2,w112,w57],[w40,w239,w3,w4,w234,w2,w57],[w40,w366,w4,w2,w20,w57],[w552,w40,w3,w4,w20,w45,w57],[w40,w3,w4,w2,w20,w472,w57],[w40,w58,w4,w2,w20,w57],[w40,w3,w4,w2,w20,w475],[w40,w3,w4,w2,w20,w188,w57],[w40,w3,w4,w2,w20,w188],[w40,w106,w27,w3,w4,w20,w57],[w40,w106,w3,w4,w20,w57,w401]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_50 : LevelN true s16_T 6 s16_d_6_50 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 297 [9476192104988344547,7016752496976463360,175026932709936630,6946473531384586080,27137960766722062,12887945000558530267,1264418618314285933,1289401206742946274,16492107403407989649,11262923108910243346,14721688722241995999,4464163302547410417,17411468208166461383,16491930316858971965,8349416306921389556,5830330065852714495,7393613931923944806,7392211825275199719,12559969697202234591,17416920450708017585,1999121015986163021,4243762056403739871,3725025595574783475,17563445769802145553,13142352192376749389,7811101463531535012,6997420502547551455,7617370812804909854,1949617617979706950,12682697636370484326,7058512128252964974,6961269139213821110,16573359050800166111,18286009627362348528,16131135140909162317,16077654922744675300,1867380212]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_51 : List (List Nat) := [[w40,w106,w3,w4,w2,w112,w57],[w40,w106,w239,w3,w4,w2,w57],[w40,w3,w4,w2,w755,w20,w57],[w3,w4,w2,w559,w20,w57],[w40,w3,w4,w2,w20,w835,w57],[w40,w863,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w868,w57],[w40,w3,w4,w2,w112,w20,w401],[w40,w3,w4,w2,w430,w20,w57],[w40,w3,w4,w2,w430,w57],[w40,w431,w3,w4,w2,w20,w57],[w40,w431,w3,w4,w2,w57],[w560,w3,w4,w2,w20,w57],[w40,w86,w4,w2,w20,w57],[w40,w3,w4,w2,w20,w553,w57],[w40,w3,w4,w2,w554,w20,w57],[w562,w3,w4,w2,w20,w57],[w40,w3,w71,w2,w20,w57],[w40,w3,w4,w2,w20,w195,w57],[w40,w3,w4,w241,w2,w20,w57],[w40,w334,w3,w4,w2,w112,w20],[w124,w40,w334,w3,w4,w2,w20],[w3,w4,w2,w112,w20,w217,w57],[w40,w3,w2,w112,w20,w121,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_51 : LevelN true s16_T 6 s16_d_6_51 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 306 [7274990012654861583,265734031080813547,3124203321732518225,388353442928995163,17366923684249734678,12912968091530137421,5071070876535206581,5454235529942698051,9564413390839144296,11056141317140598265,16081845076198886155,4715073043436534772,4872699029539751041,3581281104603177742,1033034304170462222,13065247475288988438,17753671391884219753,7373723706451217997,5570381409159650149,1851276786980054681,5617285175870545733,12876554056420987245,6980919186767823893,4464439212090221365,12733012005408680718,246421116004807856,18396627469971951152,5616247127225140703,2010380002899390846,5618421813046730640,16072771885821982463,17511648446017040389,6768985948634038365,171240092786951968]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_52 : List (List Nat) := [[w40,w3,w2,w20,w121,w57],[w40,w3,w4,w112,w20,w72,w57],[w40,w3,w4,w20,w72,w57],[w40,w294,w3,w4,w112,w20,w57],[w40,w294,w3,w4,w20,w57],[w40,w239,w3,w4,w2,w112,w20],[w40,w3,w4,w2,w112,w20,w123],[w40,w164,w4,w2,w20,w57],[w124,w40,w239,w3,w4,w2,w20],[w40,w84,w4,w2,w20,w57],[w3,w4,w564,w2,w31,w20,w57],[w23,w3,w4,w564,w2,w20,w57],[w90,w3,w4,w564,w2,w20,w57],[w3,w371,w4,w564,w2,w20,w57],[w30,w3,w564,w2,w249,w20,w57],[w30,w3,w4,w2,w869,w20,w57],[w375,w30,w3,w4,w2,w20,w57],[w30,w3,w4,w870,w2,w20,w57],[w871,w30,w3,w4,w2,w20,w57],[w30,w702,w4,w2,w20,w57],[w30,w3,w4,w2,w376,w20,w57],[w808,w3,w4,w2,w31,w20,w57],[w30,w3,w4,w2,w225,w20,w57],[w30,w4,w2,w225,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_52 : LevelN true s16_T 6 s16_d_6_52 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 259 [12031289971220282009,7743578577146948459,16103600784145973371,11052349181736891141,3508501708075185091,16398513341210573616,15421977896708759025,11197279790200874583,7390941352892767072,5454171252441761385,12804217550954061296,1030686313175824054,17926303299470561755,13596842573390875469,12803764302713277937,17415908705394823180,3110023473466670925,13020665553821502459,12689766792103422754,423157061552200482,816755259268577705,7750824375204318714,18032182188172186224,11109301836213039197,10494505201406685362,1975269709064303801,13047303712456639967,388190168419989]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_53 : List (List Nat) := [[w30,w3,w4,w226,w2,w20,w57],[w30,w3,w226,w2,w20,w57],[w566,w3,w4,w31,w20,w57],[w566,w30,w46,w3,w4,w2,w20],[w90,w3,w4,w2,w31,w20,w57],[w3,w371,w4,w2,w31,w20,w57],[w30,w4,w2,w31,w20,w150,w57],[w30,w3,w4,w2,w31,w20,w63],[w30,w46,w3,w4,w2,w31,w20],[w30,w3,w4,w31,w249,w20,w57],[w16,w30,w3,w4,w31,w20,w57],[w872,w30,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w873,w20,w57],[w874,w30,w3,w4,w2,w20,w57],[w3,w4,w2,w31,w20,w63],[w46,w3,w4,w2,w31,w20,w57],[w46,w3,w4,w2,w31,w20],[w3,w4,w31,w249,w20,w57],[w16,w3,w4,w31,w20,w57],[w872,w3,w4,w2,w31,w20,w57],[w3,w4,w2,w31,w20,w38,w57],[w41,w3,w4,w2,w31,w20,w57],[w400,w3,w4,w2,w31,w20,w57],[w3,w4,w234,w31,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_53 : LevelN true s16_T 6 s16_d_6_53 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 305 [17704409121600252747,5416470580575985757,1050844627594115989,6769395578217412727,16167352841935055105,6769215762681759199,6138791059858888993,6769789943189364211,16139505974315447857,16069320352455324949,1946030324853738720,17744010024992366587,17740547405909979585,11048113862948302707,13054847172969732386,6069447958035783157,6771900436994453563,3725375404148195985,3547485323404669484,17296936045442775830,4902755192735349520,6768963778281419696,1382942661227496385,8246702466469327635,816583308171665203,17344137001543512291,6177068810502988125,13884794200759777685,3182984163815939572,6141567780407487573,16239400481627420972,2995547626813467483,482002875261956427,16127775033375350260,2728915915778265125,1505487404412402]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_54 : List (List Nat) := [[w27,w3,w4,w31,w20,w57],[w3,w4,w31,w20,w57,w401],[w552,w3,w4,w31,w20,w57],[w3,w4,w2,w31,w112,w20,w57],[w239,w3,w4,w2,w31,w20,w57],[w30,w3,w32,w4,w2,w20,w57],[w30,w32,w4,w2,w20,w57],[w30,w3,w4,w438,w2,w20,w57],[w23,w370,w3,w4,w20,w57],[w23,w30,w46,w3,w4,w2,w20],[w370,w3,w4,w2,w20,w57,w379],[w508,w370,w3,w4,w2,w20,w57],[w30,w3,w4,w875,w2,w20,w57],[w30,w3,w4,w2,w20,w876],[w30,w203,w3,w4,w2,w20,w57],[w30,w203,w3,w4,w2,w20],[w30,w370,w3,w4,w2,w20,w63],[w30,w46,w370,w3,w4,w2,w20],[w30,w370,w3,w4,w249,w20,w57],[w30,w3,w4,w2,w20,w113,w57],[w30,w4,w2,w20,w113,w57],[w30,w3,w4,w143,w2,w20,w57],[w30,w3,w143,w2,w20,w57],[w30,w3,w4,w2,w281,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_54 : LevelN true s16_T 6 s16_d_6_54 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 330 [12733182009990420793,12913239984300079509,792832907434462000,12950544594861293744,12949579419640263600,795898045566967283,9393928303541608251,296868895883201324,3826159843148110603,1265961358203763099,1851249728756094387,11736199564157315347,11144642305867102630,2016235606349943225,4048570201412347359,6078493762962204127,10759484322313362079,5416453567176535213,13449078560127069019,13814867200973683540,17357539206489316207,947409253804541097,17308985941363205599,12271073108784370269,17381043967692354891,18094112406479691729,7151238981466584590,1005487849158565659,2257251167201354508,13022733487616108029,16076579156376224420,10401908935141463605,3882019278158764809,13373352341904683448,4798500408674967025,12083917259341166939,16712989100303717855,3881851742284796639,11461086285067258779,7314789087]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_55 : List (List Nat) := [[w30,w3,w4,w281,w20,w57],[w30,w507,w3,w4,w20,w57],[w30,w94,w3,w4,w2,w57],[w90,w3,w4,w2,w20,w379],[w90,w30,w46,w3,w4,w2,w20],[w400,w90,w30,w3,w4,w2,w20],[w334,w90,w30,w3,w4,w2,w20],[w3,w143,w2,w20,w57],[w3,w4,w2,w281,w20,w57],[w3,w4,w281,w20,w57],[w90,w3,w4,w2,w20,w63],[w90,w3,w4,w2,w249,w20,w57],[w90,w3,w4,w2,w20,w38,w57],[w90,w3,w4,w2,w20,w256],[w90,w3,w4,w2,w20,w45,w57],[w90,w3,w4,w2,w20,w401],[w90,w3,w4,w2,w20,w123],[w30,w46,w3,w4,w2,w20,w379],[w30,w164,w3,w4,w2,w20,w57],[w577,w30,w3,w4,w2,w20,w57],[w170,w30,w3,w4,w2,w20,w57],[w30,w3,w199,w4,w2,w20,w57],[w30,w199,w4,w2,w20,w57],[w30,w3,w4,w877,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_55 : LevelN true s16_T 6 s16_d_6_55 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 406 [10509607530922655225,14077672527343749387,15230595292674839263,11046109752765816757,7610997332392317360,13335258560311718329,12374477329887435018,11472320935724034843,18351891808091695547,6769386628568579373,3881891786617985828,3882053804273917430,17457181341310122686,18427242267346490461,10618912277038916701,4465634186157307359,424095792925080410,12767899228018174494,12877401067112903440,6165956308480557749,795784541958591753,9538043508202659731,15656165523736723680,2861721556874289297,596127922983536496,13240054155368729696,11843888366316683697,12694245521006205723,13350322253066254260,12683745892129422004,8933718549513242037,16076443411255163675,6770330034284641093,5767897269101625284,1982059821526963456,10583664767807816120,1021740283393339824,2009834626356731675,13475254989317162463,482477873588946399,12247893529479293787,17596792981591886672,12362475394473139757,6575558996812619547,6769349581838302071,2002481092596799765,7753286911098246623,1526885163]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_56 : List (List Nat) := [[w30,w3,w4,w2,w380,w20,w57],[w30,w3,w4,w2,w60,w57],[w508,w3,w371,w4,w2,w20],[w508,w30,w46,w3,w4,w2,w20],[w508,w400,w30,w3,w4,w2,w20],[w508,w334,w30,w3,w4,w2,w20],[w30,w46,w3,w371,w4,w2,w20],[w3,w371,w4,w2,w20,w63],[w3,w4,w2,w878,w20,w57],[w3,w371,w4,w2,w249,w20,w57],[w3,w371,w4,w2,w20,w38,w57],[w3,w371,w4,w2,w20,w45,w57],[w124,w3,w371,w4,w2,w20],[w30,w46,w4,w2,w20,w63],[w30,w3,w4,w486,w2,w20,w63],[w334,w30,w3,w4,w2,w20,w63],[w89,w30,w3,w4,w2,w20,w57],[w107,w30,w3,w4,w2,w57],[w3,w84,w4,w2,w20,w63],[w30,w3,w4,w2,w20,w45,w63],[w106,w30,w3,w4,w2,w20,w63],[w30,w3,w4,w373,w2,w20,w63],[w89,w30,w3,w4,w2,w20,w63],[w30,w3,w4,w2,w60,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_56 : LevelN true s16_T 6 s16_d_6_56 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 340 [13335597321858101481,10685093973089687415,10930721288028537055,16808944477012472249,11026041080482455024,4463142251915623195,17317851277890452426,17534165947197891933,8457183639721952605,8218507585770820752,1842447323613900832,12203665767215371,4251491546531104779,2716428895988658379,4634401936695296516,16071535443738034608,4480504106484501829,121847994625571591,4907517422534885858,6187736947878723611,11915945936453427641,17298641744466812443,3194704985009993053,10429586728398741312,5034755119332548081,1953336686452727626,12830504064723589905,14670458248494324545,1599730556438846235,2272899651767107908,13183546776836502300,4280173620552863217,1959177846520746271,6769784495124988401,2764640992995964068,12772562229945400091,1950535258335196225,7340601428829674363,111026]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_57 : List (List Nat) := [[w107,w30,w3,w4,w2,w63],[w30,w3,w4,w2,w59,w20,w57],[w30,w46,w3,w4,w2,w138,w57],[w30,w3,w4,w2,w20,w138,w57],[w30,w3,w4,w2,w138,w57],[w30,w46,w94,w3,w4,w2,w57],[w30,w46,w3,w4,w486,w2,w20],[w30,w46,w3,w4,w2,w20,w401],[w552,w30,w46,w3,w4,w2,w20],[w334,w30,w46,w3,w4,w2,w20],[w30,w46,w3,w4,w2,w112,w20],[w30,w46,w3,w4,w2,w20,w123],[w124,w30,w46,w3,w4,w2,w20],[w239,w30,w46,w3,w4,w2,w20],[w30,w46,w164,w3,w4,w2,w20],[w46,w164,w3,w4,w2,w20],[w147,w30,w46,w3,w4,w2,w20],[w506,w30,w46,w3,w4,w2,w20],[w30,w46,w3,w4,w2,w59,w20],[w372,w30,w46,w3,w4,w2,w20],[w30,w46,w116,w3,w4,w2,w20],[w30,w46,w3,w4,w2,w20,w138],[w30,w46,w3,w4,w2,w138],[w30,w46,w94,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_57 : LevelN true s16_T 6 s16_d_6_57 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 259 [8632008620209409563,13600541138236870427,14788422875484303804,10763032591755206129,6769386922217881803,13670856847398395702,6187669111176584700,1154159413215039749,7340698471283546880,4938254172565664007,17316139794148995512,749250132597141927,15446779811415680479,17371527276123780098,3343323584878556765,13387864717674898911,17312340809958375869,5034905643423319645,12787372026633252929,8493529815983594929,12754218554664363074,5600687793467815606,17309406985639222043,17898957993529067357,4072163387006474077,15050879725177528196,13140923751924240827,12060062109098862047,14365906801353520607,7716319141318581748,16076667097197779583,13671419800891290693,16070345261679238929,6187936396074662563,16130728277118205369,16130504657517526736,8493761812905591413,48336996229856755]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_58 : List (List Nat) := [[w30,w46,w94,w3,w4,w2],[w30,w46,w3,w4,w234,w2,w20],[w30,w46,w3,w4,w2,w20,w45],[w106,w30,w46,w3,w4,w2,w20],[w27,w30,w46,w3,w4,w2,w20],[w30,w879,w3,w4,w2,w20,w57],[w30,w3,w2,w249,w20,w38,w57],[w30,w3,w4,w249,w20,w45,w57],[w106,w30,w3,w4,w249,w20,w57],[w30,w3,w4,w2,w20,w839,w57],[w510,w30,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w844,w20,w57],[w845,w30,w3,w4,w2,w20,w57],[w30,w229,w3,w4,w2,w20,w57],[w229,w3,w4,w2,w20,w57],[w681,w3,w4,w2,w20,w57],[w30,w67,w4,w2,w20,w57],[w30,w3,w4,w2,w20,w255,w57],[w30,w3,w4,w517,w2,w20,w57],[w16,w30,w3,w2,w20,w57,w256],[w16,w30,w3,w4,w20,w45,w57],[w30,w3,w4,w2,w38,w45,w57],[w27,w30,w3,w4,w2,w38,w57],[w155,w30,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_58 : LevelN true s16_T 6 s16_d_6_58 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 216 [72342873803546096,13724121574053395953,8493638667766247857,16117163822611291932,17785099693960380368,17742126618470633565,18239358992035491825,16096168069370437925,5214589693470120229,16072822279653692895,6769610236739884421,1961258587483419224,6768917594918782431,3115916357259989112,13092723560150739985,3171730497879118005,5517692970782751518,13371391095685720923,6454997128728647093,1576068715075777503,4464775951387090870,13440394002635290155,17775715907162857327,5421072754483257220,12132127142689318584,1019368084215029542,3379758268895785]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_59 : List (List Nat) := [[w30,w3,w4,w2,w20,w812,w57],[w846,w30,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w383,w20,w57],[w41,w30,w3,w4,w2,w45,w57],[w385,w3,w4,w2,w20,w57],[w3,w386,w4,w2,w20,w57],[w30,w228,w4,w2,w20,w57],[w97,w30,w3,w4,w2,w20,w57],[w30,w578,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w119,w20,w57],[w30,w3,w4,w2,w20,w403,w57],[w400,w30,w3,w4,w2,w112,w20],[w124,w400,w30,w3,w4,w2,w20],[w30,w3,w4,w2,w222,w20,w57],[w30,w3,w2,w222,w20,w57],[w30,w3,w196,w4,w2,w20,w57],[w3,w196,w4,w2,w20,w45,w57],[w30,w4,w2,w20,w45,w150,w57],[w726,w30,w4,w2,w20,w45,w57],[w420,w30,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w20,w472,w57],[w605,w30,w3,w4,w2,w20,w57],[w30,w364,w3,w4,w2,w20,w57],[w30,w3,w4,w529,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_59 : LevelN true s16_T 6 s16_d_6_59 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 258 [12877674641579779104,18303156263404606644,674268437223354787,11081210171628042510,12831282028971333973,2160796651182600631,13068039137995246385,12746789690154242224,1018290364060932865,6770108381649845051,16288987587068202968,10498366691551501808,13020672122810376378,17312151379424178356,7740461463380907101,12856383541677615882,6187669306574373382,2728982547991824050,18426858002049026896,5416470579401790045,1987945593066451177,5873783592923071967,16076462609799445401,13117118718316339077,10799510504339084624,1535148425269731152,5415118664766440671,12703294552079817515,4465626987729498179,9502405754734632889,12879470159061178768,1260565940]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_60 : List (List Nat) := [[w30,w3,w4,w2,w20,w475],[w30,w3,w4,w2,w20,w188,w57],[w30,w3,w4,w2,w20,w188],[w30,w3,w4,w571,w2,w20,w57],[w30,w3,w4,w2,w580,w20,w57],[w3,w4,w2,w580,w20,w57],[w581,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w374,w20,w57],[w30,w4,w2,w374,w20,w57],[w30,w3,w4,w2,w862,w20,w57],[w30,w3,w4,w2,w20,w835,w57],[w440,w3,w4,w2,w20,w57],[w3,w880,w4,w2,w20,w57],[w30,w300,w3,w4,w2,w20,w57],[w572,w30,w3,w4,w2,w20,w57],[w582,w3,w4,w2,w20,w57],[w135,w3,w4,w2,w20,w57],[w30,w3,w86,w4,w2,w20,w57],[w30,w86,w4,w2,w20,w57],[w30,w3,w4,w573,w2,w20,w57],[w334,w389,w3,w4,w2,w20,w57],[w30,w389,w3,w4,w2,w20,w57],[w389,w3,w4,w2,w20,w57],[w334,w390,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_60 : LevelN true s16_T 6 s16_d_6_60 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 396 [6031363662563482395,1973059305137784934,13740487870708571931,7727598313105907470,7376825500035599259,16100297959455415792,2239236746126517939,13813022286935580157,17675276541624488628,6769965432789121853,13353372092971309926,6601028300596122547,4902614118119975723,10643478420935013296,1031721815467171685,12758704776808215519,17840411152570347455,12877115914253098769,10789420860929172658,6417076782775209515,1844253981317353625,12877401136496017691,1033577506403276210,1816226324987099144,12981027152348261147,6562055937435833476,96006678320458539,10835081130898600004,10428460638143887801,13375620182090290521,11075930361389712625,1628753970888596981,13449073749713858997,5887249411678608212,12805452694307505765,5425478533371373553,6771539334899903275,5034747657492750233,12777267198576385526,17365903546380366517,16092598822707200861,6772100882259374113,14510030195569400742,314853812619573919]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_61 : List (List Nat) := [[w390,w3,w4,w2,w20,w57],[w30,w3,w207,w4,w2,w20,w57],[w334,w30,w3,w71,w2,w20,w57],[w30,w3,w4,w71,w2,w20,w57],[w30,w3,w71,w2,w20,w57],[w334,w30,w3,w243,w2,w20,w57],[w30,w3,w4,w2,w20,w195,w57],[w334,w30,w3,w4,w2,w112,w20],[w124,w334,w30,w3,w4,w2,w20],[w30,w3,w4,w2,w20,w121,w57],[w30,w3,w2,w20,w121,w57],[w30,w3,w4,w2,w20,w72,w57],[w30,w3,w4,w20,w72,w57],[w294,w30,w3,w4,w20,w57],[w545,w30,w3,w4,w2,w20,w57],[w74,w30,w3,w4,w2,w20,w57],[w30,w3,w4,w865,w2,w20,w57],[w30,w3,w4,w2,w263,w20,w57],[w3,w4,w881,w20,w45,w57],[w106,w3,w4,w881,w20,w57],[w3,w4,w2,w882,w20,w57],[w3,w4,w2,w20,w595,w57],[w883,w3,w4,w2,w20,w57],[w884,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_61 : LevelN true s16_T 6 s16_d_6_61 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 373 [6072359913548148985,1972064215234790809,16082583008779658719,6769078868676680805,3140331320789893849,747018555338645291,12876255190214095839,3696060062321237490,7743198448430040543,2440751290438246151,5617074219384712690,11952507635218374510,6769096460868410869,16492158760367181801,18111892139907350455,16083864930825396032,12876555180188830869,10963414791012631190,483768053040615066,13365445155087528415,7209023375898205681,13184599344154538287,4253808937560478665,9970397441860802825,18157271229544128283,690381859547904795,2339020891072563483,5640159759733304171,5712217769845505225,16798469159103685343,6129838361134104752,12794929998836937489,1253707141514367248,7300342005539497506,13093764107853208230,5877569929147526034,3533936289909377817,13117590620487768846,3124115017340830720,16528222775682620203,6564331855374844000,3477915329426565931,2451]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_62 : List (List Nat) := [[w3,w4,w234,w2,w20,w592,w57],[w3,w4,w2,w20,w592,w45,w57],[w106,w3,w4,w2,w20,w592,w57],[w27,w3,w4,w2,w20,w592,w57],[w3,w4,w594,w2,w20,w592,w57],[w3,w4,w2,w20,w592,w595,w57],[w596,w3,w4,w2,w20,w592,w57],[w593,w3,w4,w2,w20,w592,w57],[w593,w3,w4,w2,w20,w57],[w394,w3,w4,w2,w395,w20,w57],[w3,w4,w2,w395,w20,w57],[w394,w396,w3,w4,w2,w20,w57],[w394,w3,w4,w2,w20,w45,w57],[w106,w394,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w20,w45,w57],[w27,w46,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w59,w20],[w46,w3,w4,w2,w20,w138],[w46,w94,w3,w4,w2,w20],[w46,w3,w4,w2,w20,w45],[w27,w46,w3,w4,w2,w20],[w3,w4,w2,w597,w20,w57],[w598,w4,w2,w225,w20,w57],[w598,w3,w2,w222,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_62 : LevelN true s16_T 6 s16_d_6_62 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 336 [17658808801117709791,16091567167649196637,11952373803546012581,13477920917626904764,2136358838165954384,5814346898042368403,13429154316288263441,1022610766817916313,12819825484856241163,17965052719707526064,7591716430739008093,17964888732026746463,4268244696863935419,4900090800320546243,13105200063746081712,4697609833644487473,12697961284670485123,17489129930697412109,3923323849983056757,770590711563214902,4683791294923912671,13564561028773540372,13105196776572563690,2504899905139569459,6769022451168536359,7364273186582627147,7372763724091810619,13105216621337324379,11053615816742345061,8594106920247331718,6771526163510285925,16096119495834637978,26549]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_63 : List (List Nat) := [[w598,w3,w4,w234,w20,w45,w57],[w885,w3,w4,w2,w20,w57],[w3,w886,w4,w2,w20,w57],[w598,w58,w4,w2,w20,w57],[w106,w27,w598,w3,w4,w20,w57],[w3,w599,w4,w2,w20,w57],[w46,w3,w4,w2,w59,w20,w63],[w3,w4,w2,w59,w20,w63],[w46,w116,w3,w4,w2,w20,w63],[w46,w3,w4,w2,w20,w138,w63],[w3,w4,w2,w20,w138,w63],[w46,w94,w3,w4,w2,w20,w63],[w94,w3,w4,w2,w20,w63],[w46,w3,w4,w234,w2,w20,w63],[w46,w3,w4,w2,w20,w45,w63],[w106,w46,w3,w4,w2,w20,w63],[w27,w46,w3,w4,w2,w20,w63],[w89,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w60,w20],[w107,w46,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_63 : LevelN true s16_T 6 s16_d_6_63 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 494 [6770799061518104031,3124111704891711355,4900291403486157611,7498041898352844336,798563568696079798,12271013761512726550,6770786410339657035,13105303692776277738,2177792891724455416,1517907350209112923,13114652942714290257,1288896188707324291,15204298980562518339,4281434365957187366,7210601358224988982,1459447976454119188,61746333404304449,4702203716889206555,1951257086427837919,327708623291276251,891132198632498976,986649800321207948,2016273364616823824,1027296994129987039,1950065456416497947,16265518328319122244,1962546830427402240,6655741220223840286,6770718240584116097,55059547878186876,12822660681073811203,5532073304527331091,17032034377554325556,7689298213806032408,15411051147110878527,12958508763493818113,1370091876055794451,3608231025812112910,6769829578616430071,13105253108460417901,8605037887349972845,882127062833357675,4915615081873890803,106697059275759479,8001873986484901999,1709502448526974456,4465231598166302192,6771678670403369756,13645330043523019437,16084814795427861983,1013785197463599301,2842353766195990555,16139596982265340726,14635515594039997125,2116122028186999755]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_64 : List (List Nat) := [[w46,w4,w2,w59,w20,w63],[w46,w116,w4,w2,w20,w63],[w46,w4,w2,w20,w138,w63],[w46,w94,w4,w2,w20,w63],[w46,w4,w234,w2,w20,w63],[w46,w4,w2,w20,w45,w63],[w106,w46,w4,w2,w20,w63],[w27,w46,w4,w2,w20,w63],[w89,w46,w4,w2,w20],[w400,w3,w4,w2,w20,w45,w63],[w27,w400,w3,w4,w2,w20,w63],[w400,w3,w4,w2,w60,w20],[w603,w3,w4,w2,w112,w20],[w3,w4,w2,w225,w20,w57,w63],[w727,w3,w4,w2,w20,w63],[w601,w3,w4,w2,w20,w57],[w89,w3,w4,w234,w20,w57],[w3,w4,w234,w2,w60,w57],[w107,w3,w4,w234,w2,w57],[w366,w3,w4,w2,w20,w57,w63],[w3,w4,w2,w112,w20,w45,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_64 : LevelN true s16_T 6 s16_d_6_64 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 527 [4265169834842554592,17560441510292825896,3522994940193340765,11103284500660241,1733402147523812856,17431215746689797617,121626936931114768,16108315404118684379,1945911387238695909,8222180945106490847,1951256009023666215,2767470774388581855,16467476971063355271,12891584195249249152,16564022942102347249,4340119283736525569,14101630506969363058,17906377282667688885,12747482115860893277,9844409184069503107,10282201850878889830,8215615641706479288,3691619342039595815,16564023045713003448,16102259909939355451,17514021650581650661,7743776824528989789,17883334491139071800,7743776068615028317,9470610388131736439,17775825380259552755,4933324417234374493,7743577486850205547,17358761612864617216,5624961793720786781,7721182634087563268,6770795294565821303,6770464699722251583,17723317122312192079,4900487182876241757,115216725575418886,5283924520681036560,6769394394657306004,16076473421312948332,858810852480776181,1967894873782291227,13217605278198788536,12804970006965590897,10920206489245146609,16473808862747137943,11155892266941565328,12803929113068024761,8774664756518673905,306320551229634331,3215391994903725120,3085089213886659]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_65 : List (List Nat) := [[w239,w3,w4,w2,w20,w45,w63],[w3,w4,w2,w60,w20,w45,w57],[w107,w3,w4,w2,w20,w45,w57],[w3,w4,w2,w20,w472,w63],[w605,w3,w4,w2,w20,w63],[w3,w4,w2,w20,w470,w57],[w604,w3,w4,w2,w20,w57],[w3,w58,w4,w2,w20,w57,w63],[w58,w4,w2,w20,w57,w63],[w3,w4,w2,w20,w188,w63],[w3,w4,w2,w20,w92,w57],[w106,w3,w4,w2,w112,w20,w63],[w106,w239,w3,w4,w2,w20,w63],[w106,w3,w4,w2,w60,w20,w57],[w106,w3,w4,w2,w60,w57],[w106,w107,w3,w4,w2,w20,w57],[w106,w107,w3,w4,w2,w57],[w3,w32,w4,w2,w20,w57,w63],[w793,w3,w4,w2,w20,w63],[w3,w4,w2,w755,w20,w63],[w887,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_65 : LevelN true s16_T 6 s16_d_6_65 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 514 [5450691859271909811,17716965993749386507,16135020004621242556,12693150221542182389,4661419147098538963,221536156334621755,12748286477864497185,4890692848415797251,4340287369794031632,12751343365192887131,13068385138557301171,16085543214705259411,12754211946836462581,16192047805767004341,16360170831043301040,17559782000895967408,4651873028403867485,18401143984467821828,14196753402200198150,13423995172517840976,16072309977424905892,495150140697788678,495233696227260099,514219670020449989,433482784136241191,16070228033795740907,16095988685949810182,13287871804565670209,70340017553530734,17704415424800316172,11307390620296515693,16961786228523735835,13036584802843028251,14629626643923103216,1183872075658343760,16103918580423474043,17312977190683110406,17733961944006336621,16087904273439907949,7041763975491200518,495377670953895647,5671073965481319124,6773056336182619406,1648037560511893261,7922419841730936497,12473822098072791857,495126941016711147,17417198455438134453,16078115312258240621,12804216916099006453,16941146565611942990,6773046671065286367,15411066253215797021,1166777207683564547,121698551737644802,17304836239969550395,4614794355855262989,3140610929147970484,10419460417724463374,49714073825]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_66 : List (List Nat) := [[w3,w4,w2,w602,w20,w57],[w27,w89,w3,w4,w20,w57],[w3,w4,w2,w20,w835,w63],[w863,w3,w4,w2,w20,w63],[w334,w3,w71,w2,w20,w63],[w3,w71,w2,w20,w63],[w334,w3,w243,w2,w20,w63],[w334,w3,w4,w2,w20,w195,w63],[w3,w4,w2,w20,w195,w63],[w334,w3,w4,w241,w2,w20,w63],[w3,w4,w241,w2,w20,w63],[w334,w3,w4,w888,w2,w20],[w334,w3,w4,w2,w60,w20],[w89,w3,w177,w2,w20,w57],[w3,w177,w2,w20,w57],[w89,w3,w233,w2,w20,w57],[w89,w3,w4,w2,w20,w108,w57],[w3,w4,w2,w20,w108,w57],[w89,w3,w4,w237,w2,w20,w57],[w3,w4,w237,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_66 : LevelN true s16_T 6 s16_d_6_66 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 478 [12877397540202021121,815350797914993333,1014348217073220411,806338826786773763,1954011675197377399,1999138585825189387,2819257863012331835,3765259633590224487,3693645629010046449,2178446995944124420,1648043342273982512,17632911985292533510,3730070305908425069,13035505753988552159,8554226000959665846,2320048061299125751,16071683367370782384,1648118774142536470,124437088374224572,7925797544765813531,17380584963583186161,14194635637199469,2800957795073225330,7196729468825693876,12785146594783980362,8245511897839067371,6919293087330075057,4903863757743266628,10323444362781807681,7923961970871594486,16105556159798133953,16132296247026252387,17295554161661572134,16110059713237834813,2801057715761674790,7740457077982288604,17347064079112170331,837870429589398125,6770999098858747763,17468889797275356031,17540462763101512375,6727805459286713693,13164082044187876907,13164785558401263478,12841696626157154486,13164878552670021300,6770800016519818038,12913754234549898127,12732152470794563062,13755646117573553040,4890843353275187632,16091908531820093201,67570956813383222,1948663475087289179,12732153012152517045,4996804121923382768,16943507161439229163,12998545203809857721,6592528722314596112,6072428259795753771,2315]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_67 : List (List Nat) := [[w89,w3,w4,w2,w112,w20],[w3,w4,w2,w112,w20,w113,w63],[w3,w2,w112,w20,w121,w63],[w3,w2,w20,w121,w63],[w162,w3,w2,w112,w20,w63],[w3,w4,w2,w112,w20,w72,w63],[w3,w4,w2,w20,w72,w63],[w3,w4,w112,w20,w72,w63],[w3,w4,w20,w72,w63],[w294,w3,w4,w2,w112,w20,w63],[w294,w3,w4,w112,w20,w63],[w294,w3,w4,w20,w63],[w608,w3,w4,w2,w112,w20],[w107,w3,w4,w2,w112,w20],[w3,w4,w2,w772,w20,w63],[w239,w3,w4,w2,w889,w20],[w239,w3,w4,w2,w60,w20],[w3,w4,w2,w60,w20,w113,w57],[w3,w2,w60,w20,w61,w57],[w3,w2,w20,w61,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_67 : LevelN true s16_T 6 s16_d_6_67 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 488 [16100429001388384000,16072383270578570038,2283146852459047478,11843889655569464822,7923735471538495351,19170105010026195,5106805372815881951,8931603363603603217,11260245846772281824,7713319120092294640,2159396245384210096,13238827942640646997,11285842483849731697,7740296287600437019,8100698881890105015,7236706121295227755,12719412127802355184,1975790538011667958,10695469004206851807,4194785598230098352,8231510418576716062,3724481016848653170,7921889209970017083,2108931404084413188,12699972766837009904,16077317469811171075,4234473479748729414,1953783900245451547,1962508663226381085,12804775741489602355,16087838308766530355,1948166237571369270,18250520574717474527,17358119748696577133,6083783224956687469,1946630020020433021,891930845166756272,13180658840909932502,7765295819590033614,13245570124958720027,17417513237263331761,16151155059491906413,4949277808249537602,13601960609569436737,4958584071081390305,12804578657083339057,12948327509299316275,4899991248344647425,4958285007504830235,10912479029259928641,15411195416523759374,7921927262402014712,16111750006830510357,6771040903950221126,11111908572448815773,7751378816306379162,7743823798813023006,14114160193417164471,17828474078733506494,3107098787951848797,33172024112926]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_68 : List (List Nat) := [[w240,w3,w2,w60,w20,w57],[w3,w4,w2,w60,w20,w62,w57],[w3,w4,w2,w20,w62,w57],[w3,w4,w60,w20,w62,w57],[w3,w4,w20,w62,w57],[w65,w3,w4,w2,w60,w20,w57],[w65,w3,w4,w60,w20,w57],[w147,w107,w3,w4,w2,w20,w57],[w890,w107,w3,w4,w2,w20,w57],[w3,w4,w2,w891,w20,w57],[w604,w107,w3,w4,w2,w20,w57],[w3,w4,w249,w20,w45,w63],[w106,w3,w4,w249,w20,w63],[w3,w4,w2,w678,w20,w63],[w510,w3,w4,w2,w20,w63],[w3,w4,w2,w20,w255,w63],[w3,w4,w616,w2,w20,w63],[w16,w3,w4,w20,w45,w63],[w3,w4,w2,w20,w38,w45,w63],[w27,w3,w4,w2,w20,w38,w63],[w155,w3,w4,w2,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_68 : LevelN true s16_T 6 s16_d_6_68 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 512 [8904314798799501163,7924441357894530745,7715068555371826005,16625335038182565599,7924441357854629777,12857198258402859365,795796785872155701,4326564086439545619,17343565622626954075,809256582949892205,4900115703622011707,13343389411435798416,15228605015837728241,6769395384769240977,14103467970956159263,11041579538366708117,16109889597660913435,6645961797641256899,2130716962410329539,14500530025825831691,13344568112974893237,6259734355287677843,13429854987505153976,7922322923821915988,7924742012596516546,11193379234885519717,17418020370218309343,18035672661908774237,12804271605239888128,15267075303256197534,4308754544490236677,1202772696550632948,12889498626991436003,1946751669537886385,855505760726775099,12907935675996566299,3581261319761572547,2538684128617964323,3727867949544012812,1043943881798782476,68083648867753999,1041030535716802575,13123966945039643058,1041530974568035105,16672930721338738625,16680459380341935681,3182939657521230640,3631606034230357111,5483999792365365042,2457614213269890855,3204059766384247015,13787452758487151404,12836317501998678963,8228295463280206771,8585956641369518706,14055295609280619043,1913]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_69 : List (List Nat) := [[w3,w4,w2,w383,w20,w63],[w41,w3,w4,w2,w20,w45,w63],[w603,w3,w4,w2,w20,w45,w63],[w27,w603,w3,w4,w2,w20,w63],[w603,w3,w4,w2,w60,w20],[w3,w4,w2,w225,w20,w63],[w3,w2,w222,w20,w63],[w27,w3,w4,w2,w20,w63],[w601,w3,w4,w2,w20,w63],[w3,w4,w234,w20,w45,w63],[w89,w3,w4,w234,w20,w63],[w3,w4,w234,w2,w60,w63],[w107,w3,w4,w234,w2,w63],[w366,w3,w4,w2,w20,w63],[w420,w3,w4,w2,w20,w45,w63],[w27,w3,w4,w20,w45,w63],[w3,w4,w2,w60,w20,w45,w63],[w107,w3,w4,w2,w20,w45,w63],[w3,w4,w2,w20,w470,w63],[w604,w3,w4,w2,w20,w63],[w3,w58,w4,w2,w20,w63],[w58,w4,w2,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_69 : LevelN true s16_T 6 s16_d_6_69 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 487 [14371674767280386355,8378707629936064370,16099091821522043675,12990469807789260902,8554424125176066678,7922085398637869931,7227731910790143766,8246807096498461486,5074983261904508438,7923352227463704854,13149734614273746534,7450887877823007601,8584198509361044236,7161764899578078002,5055134520245959451,1976057649291346788,3922056596081206751,13215495464630848283,7412791318439735729,11992507334487421881,12905978090290374367,13242235587591534177,7149213108696669681,1953373038903932004,13194293868427044575,16941381748467899249,12804608144872367131,13575783436716284721,12804608065826697649,8194798559005404657,1953230639963682587,4617932426413830707,13573272277362871860,3581263032232387372,16083395623808875283,16999711021422792038,12804917234755857908,12777906159679335934,8231519346944241683,12948327973888408434,4268061401530217283,1386940319213566787,16937530374734684419,16364730584583254963,7476228526378447792,17732350263050823292,3558149539280710749,17327281809073137174,7922648116523046765,495221002546312743,8979188542127605936,891931101624040604,5147037641028165830,29112823629966444]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_70 : List (List Nat) := [[w3,w4,w2,w20,w45,w63],[w3,w4,w2,w20,w92,w63],[w3,w4,w2,w20,w92],[w106,w27,w3,w4,w20,w63],[w106,w3,w4,w2,w60,w20,w63],[w106,w3,w4,w2,w60,w63],[w106,w107,w3,w4,w2,w20,w63],[w106,w107,w3,w4,w2,w63],[w3,w32,w4,w2,w20,w63],[w27,w3,w4,w571,w2,w20,w63],[w887,w3,w4,w2,w20,w63],[w3,w4,w2,w602,w20,w63],[w27,w3,w4,w373,w20,w63],[w27,w89,w3,w4,w20,w63],[w3,w4,w2,w20,w892,w63],[w893,w3,w4,w2,w20,w63],[w89,w3,w177,w2,w20,w63],[w3,w177,w2,w20,w63],[w89,w3,w233,w2,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_70 : LevelN true s16_T 6 s16_d_6_70 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 506 [8246702468230099251,3766054252714353078,17298538426295275999,16564217423632299885,17471845456447013113,1989724533639255917,13742257893973640731,17532148366976970417,1039054843146905453,893530347628512988,16196902893803879926,895502601275498336,15896822730432796383,7925717929195003036,9718500130579455223,12064563687557163872,1948977191634175711,13957133742172104415,13957647962628551088,7922316292851655097,8979235847760739127,15386230484474562271,8852621624563166714,12469990951956361655,1147025227387523551,18354287100459612880,4519791995667739616,13080388102334913515,7923181220818797678,16495375289404496823,17759627472303951664,17604203370282880800,18353724149210487584,1147042819426194717,16082832432798834928,3895949248075080661,3722345984728969284,2463723198377704487,1383646577351154739,17809242511049163067,3691609414960878861,12136624515374625862,10035258416005084987,8134361023812156219,12746061186928417591,14101810278800767795,4268158184997337872,4878589587207909948,3765259660930822979,3693645629010046449,4280173965043054180,17540230987742569246,8134472656636590189,12914747991394149855,17501883693560458102,6727805093799001405,4163414489149388471,13728906218081842076,13166110173869602486,7723839246528077622,16099079895769329891,7717320317906140006]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_71 : List (List Nat) := [[w89,w3,w4,w2,w20,w108,w63],[w3,w4,w2,w20,w108,w63],[w89,w3,w4,w237,w2,w20,w63],[w3,w4,w237,w2,w20,w63],[w89,w3,w4,w2,w60,w20],[w3,w4,w2,w60,w20,w113,w63],[w3,w2,w60,w20,w61,w63],[w3,w2,w20,w61,w63],[w240,w3,w2,w60,w20,w63],[w3,w4,w2,w60,w20,w62,w63],[w3,w4,w2,w20,w62,w63],[w3,w4,w60,w20,w62,w63],[w3,w4,w20,w62,w63],[w65,w3,w4,w2,w60,w20,w63],[w65,w3,w4,w60,w20,w63],[w65,w3,w4,w20,w63],[w107,w3,w4,w2,w60,w20],[w147,w107,w3,w4,w2,w20,w63],[w890,w107,w3,w4,w2,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_71 : LevelN true s16_T 6 s16_d_6_71 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 495 [1959941016647337695,17589721926638071283,4890809268414724461,16074266120417632022,6769797405587927334,1977768534722210669,12805118327503854387,9718502925137736497,18196476968973684401,4737758079828560237,12786403175950054214,7225588486575578609,4463544088892032563,16748315098190614340,14589093286688419319,10871471169952181744,16102892695036784118,4465958805347104579,16107526451810918174,10871525221721405846,4907707286709975771,13589294723896553499,16419876399765614071,8919781421932824506,13230834573038051099,13384881569722363377,8540759050866552305,7743687916705584863,440780705811052215,8194215838305983611,14800762534517661486,13164276159349682617,8554424126522747766,12805899445579409079,12024359399149647543,16076473301315205587,1975791168251148166,3057380745507708523,13296560257815207707,16604196692524887537,4337843006185083363,16089230560059421298,3761688433644157318,12959510294056645476,12807065119574867441,16076475225460552641,1616213586823197606,16266638632421112635,1953219988446277104,16419897549734192863,6687104331816311604,4340400340980284443,9718542991575759675,4259062997661019636,5671219092684485555,13089395012717410015,12024533411960893873,13096948919690751480,16820371395148103345,13679084752919720374,1980768470622126513,16076472985698215647,6973367478258872934,16941241857804326412,16419956937340276406,9051140049586559845,8011371483724741915,17600424575218333560,8133983491824791101,17924683138503598519,7922706435869290045,1973064230990760890]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_72 : List (List Nat) := [[w3,w4,w2,w891,w20,w63],[w604,w107,w3,w4,w2,w20,w63],[w3,w4,w894,w20,w45,w57],[w106,w3,w4,w894,w20,w57],[w3,w4,w895,w2,w20,w57],[w3,w4,w2,w20,w896,w57],[w897,w3,w4,w2,w20,w57],[w898,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w611,w45,w57],[w106,w3,w4,w2,w20,w611,w57],[w3,w4,w2,w20,w611,w896,w57],[w899,w3,w4,w2,w20,w611,w57],[w900,w3,w4,w2,w20,w57],[w3,w4,w2,w612,w20,w901,w57],[w3,w4,w2,w20,w901,w57],[w902,w3,w4,w2,w612,w20,w57],[w3,w4,w2,w612,w20,w45,w57],[w106,w3,w4,w2,w612,w20,w57],[w3,w4,w903,w2,w20,w57],[w3,w4,w2,w20,w904,w57],[w905,w3,w4,w2,w20,w57],[w906,w58,w4,w2,w20,w57],[w906,w3,w4,w2,w20,w188],[w907,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_72 : LevelN true s16_T 6 s16_d_6_72 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 426 [1958563529194942769,12917514726858437435,12967673117814514609,12746050427626614257,1228102860851522211,2384199997616009401,16597278535734834786,13142934272247179904,1824720606741631669,12819790270859663630,3124138436591684369,6201531456737185291,5842676332552197646,821437856678742795,13092407352000649995,3676134221909701298,2064583018366940569,1953257834686795953,16087054804607522315,3110680131385646502,3676133912830741339,12767904612518402827,13092726846061077264,306334183985979026,10807071150754932447,18045347777167095445,6569445090628030869,1969275426565068075,3124138436591684374,306334183988990129,6175194532513113441,6152168213800752401,6105373324535890150,7973305848055162214,5452252822493989900,18045350699951609445,13092407305320795142,365162152666182322,453914692]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_73 : List (List Nat) := [[w3,w4,w68,w2,w59,w20,w57],[w3,w4,w68,w2,w20,w138,w57],[w94,w3,w4,w68,w2,w20,w57],[w128,w46,w3,w4,w2,w20,w57],[w46,w3,w4,w410,w2,w20,w57],[w129,w46,w3,w4,w2,w20,w57],[w3,w4,w410,w2,w20,w57],[w129,w3,w4,w2,w20,w57],[w3,w4,w68,w2,w112,w20],[w3,w4,w2,w59,w20,w138,w57],[w94,w3,w4,w2,w59,w20,w57],[w46,w3,w4,w59,w249,w20,w57],[w46,w3,w4,w2,w59,w20,w256],[w46,w3,w4,w59,w20,w45,w57],[w46,w3,w4,w2,w20,w136,w57],[w663,w46,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w59,w20,w123],[w124,w46,w3,w4,w2,w59,w20],[w3,w4,w59,w249,w20,w57],[w16,w3,w4,w59,w20,w57],[w3,w4,w2,w59,w20,w38,w57],[w41,w3,w4,w2,w59,w20,w57],[w3,w4,w59,w20,w45,w57],[w106,w3,w4,w59,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_73 : LevelN true s16_T 6 s16_d_6_73 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 391 [2451465812963765032,12876384443609571115,12877394609086399157,121644941268118306,8338989772911762208,1997640476616826894,6566252931840401159,8266039474986697728,193755369852074843,16116503696768698715,6582858246902162614,6174441367237932464,7922084318731744682,16080995047426928731,8650860405104015030,8101979953663443458,1045037883486287583,9875083413197722891,9876066189503426619,4877400849405772208,12947854581978133122,4700416443312096003,8894032781804216084,4848181368221578299,6561235262476925704,7882722050312985355,13310070988604814768,16069037034356732128,16107136211425147574,13289372003908750262,9857093123509170357,1008162961406091142,804784821721836389,12863037767361968898,7281740856881777456,13045679078245447947,12685298657766979664,17906530783723386880,38281355714913549,7316549118860326939,29810565]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_74 : List (List Nat) := [[w3,w4,w2,w662,w20,w57],[w3,w4,w2,w20,w136,w57],[w53,w3,w4,w2,w20,w57],[w663,w3,w4,w2,w20,w57],[w3,w4,w2,w59,w112,w20],[w124,w3,w4,w2,w59,w20],[w116,w3,w4,w2,w20,w138,w57],[w116,w94,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w20,w139,w57],[w46,w614,w3,w4,w2,w20,w57],[w46,w116,w3,w4,w249,w20,w57],[w46,w116,w3,w4,w20,w45,w57],[w46,w116,w3,w4,w2,w20,w123],[w124,w46,w116,w3,w4,w2,w20],[w94,w3,w4,w2,w20,w138,w57],[w46,w3,w4,w2,w20,w138,w256],[w175,w46,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w20,w138,w401],[w552,w46,w3,w4,w2,w20,w138],[w46,w3,w4,w2,w20,w138,w123],[w124,w46,w3,w4,w2,w20,w138],[w164,w3,w4,w2,w20,w138,w57],[w3,w4,w2,w249,w20,w138,w57],[w16,w3,w4,w2,w20,w138,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_74 : LevelN true s16_T 6 s16_d_6_74 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 332 [13342858933637290929,12724086240012113330,3752645327561174672,3124138439766569139,809289408744786699,12761092171717719057,49738608943477429,16083340951623831128,17873392227961506741,6569392151631838317,11039186440194461881,13177256286905207391,16964488807848114058,16085459480999919624,4268117476449172740,4270683748270344376,2048561342888431839,16094860083519217467,14330261505084970694,14330360674282763527,7921837913962191768,16130187470586699612,16856978078413223553,12803808509934624656,13835251613366689792,5060708983176649781,14330287446328897012,13176527514396712779,12721561292938392579,7925991055752240641,306343635952354044,9854355044127137547,17354304346698171406,7924414969606839661,17924345049719509053,13045606201729281597,5579382196536652468,15483189524792989407,634088951]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_75 : List (List Nat) := [[w3,w4,w2,w20,w138,w38,w57],[w41,w3,w4,w2,w20,w138,w57],[w3,w4,w2,w20,w138,w653,w57],[w667,w3,w4,w2,w20,w138,w57],[w3,w4,w234,w2,w20,w138,w57],[w3,w4,w2,w20,w138,w45,w57],[w106,w3,w4,w2,w20,w138,w57],[w27,w3,w4,w2,w20,w138,w57],[w3,w4,w456,w2,w20,w138,w57],[w3,w4,w2,w20,w138,w136,w57],[w412,w3,w4,w2,w20,w138,w57],[w175,w3,w4,w2,w20,w138,w57],[w175,w3,w4,w2,w20,w57],[w3,w4,w2,w112,w20,w138],[w124,w3,w4,w2,w20,w138],[w46,w3,w4,w2,w142,w20,w57],[w46,w94,w3,w4,w2,w20,w123],[w124,w46,w94,w3,w4,w2,w20],[w46,w94,w3,w4,w2,w20,w256],[w46,w94,w3,w4,w2,w20,w401],[w552,w46,w94,w3,w4,w2,w20],[w94,w3,w199,w4,w2,w20,w57],[w94,w3,w4,w654,w2,w20,w57],[w94,w3,w4,w2,w142,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_75 : LevelN true s16_T 6 s16_d_6_75 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 227 [11343989898720239579,7925412579670764379,13649832942293070509,566146351532660447,15955681578490485644,5767792487966236635,363487269163600899,16072001748199231628,12923091287341945062,13886223690830220291,16636028013035517192,12876554056607284017,806219121570132149,18261516705837670195,4463135872685106911,11343986937517432782,16081349247118268127,13033222080727614182,16073875439399858187,4268136206985723363,15704064380857420544,1010002990753594171,4766788351705931521,7507657181788299044,7923131839609419844,16122444639552615598,11147557613710736614,13453855969506274075,12806691286058336689,1]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_76 : List (List Nat) := [[w3,w4,w2,w142,w20,w57],[w399,w94,w3,w4,w2,w20,w57],[w94,w3,w4,w2,w20,w123],[w94,w3,w4,w2,w249,w20,w57],[w16,w94,w3,w4,w2,w20,w57],[w94,w3,w4,w2,w20,w38,w57],[w94,w3,w4,w2,w20,w256],[w400,w94,w3,w4,w2,w20],[w94,w3,w4,w2,w20,w45,w57],[w106,w94,w3,w4,w2,w20,w57],[w94,w3,w4,w2,w20,w401],[w334,w94,w3,w4,w2,w20],[w239,w94,w3,w4,w2,w20],[w46,w668,w3,w4,w2,w20,w57],[w46,w3,w4,w249,w20,w45,w57],[w106,w46,w3,w4,w249,w20,w57],[w46,w3,w4,w2,w678,w20,w57],[w510,w46,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w249,w112,w20],[w239,w46,w3,w4,w2,w249,w20],[w627,w3,w4,w2,w20,w57],[w46,w67,w4,w2,w20,w57],[w46,w3,w4,w2,w20,w255,w57],[w46,w3,w4,w616,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_76 : LevelN true s16_T 6 s16_d_6_76 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 400 [16636027704110158603,4254527888444011965,13755927350258697552,4907718657780810170,17572990967815803360,18333575406879185809,5815750962819030811,17654597289197120331,7924843267694600045,18064604301501774143,122074906993839981,12804297081864543044,1953343617948840481,12682613416446110635,501833728899640817,7922306779470886623,411433130619957391,16084769959399923184,7925286268373680001,12723196065706912687,1953260438441120833,16131381453360872952,16076623880784033011,584090813272800246,16069089133729740511,9075229204532821750,16080416861221830656,17946622273586593506,5260234058832270429,3404158243243094020,13022845809681379225,567273448881028592,16072993783512015442,177632734347985671,306249950228840516,2340384027224684255,3274269977943203707,1004352225109597984,6569392151631874869,1772286772472643675,567303501612406609,5828349872574068360,6998890839243982216,7534660663021696071,13505719905990183031,15483098402766286325,201263264754556678,6732310848055738436,4457081]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_77 : List (List Nat) := [[w16,w46,w3,w2,w20,w256],[w16,w46,w3,w4,w20,w45,w57],[w46,w137,w3,w4,w2,w20,w57],[w137,w3,w4,w2,w20,w57],[w37,w46,w4,w2,w20,w57],[w46,w3,w2,w20,w38,w256],[w155,w46,w3,w4,w2,w20,w57],[w334,w46,w3,w4,w2,w20,w38],[w46,w3,w4,w2,w112,w20,w38],[w239,w46,w3,w4,w2,w20,w38],[w46,w418,w3,w4,w2,w20,w57],[w418,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w383,w20,w57],[w334,w41,w46,w3,w4,w2,w20],[w41,w46,w3,w4,w2,w112,w20],[w239,w41,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w20,w45,w256],[w27,w46,w3,w4,w2,w20,w256],[w97,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w402,w20],[w118,w46,w3,w4,w2,w20],[w46,w637,w4,w2,w20],[w46,w3,w4,w2,w119,w20],[w46,w3,w4,w2,w20,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_77 : LevelN true s16_T 6 s16_d_6_77 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 485 [536063629394321639,9287072715203159728,9076784566022042338,17634508843553518976,15023431998198762349,12773359818891143980,6558660575645315765,16117100050983096411,17329271818996594321,12948606372664147447,2413353562312637939,16074242062733479463,17830247779248502998,5872121567149764989,8224067869222220395,16672745774404565026,4900955436187938817,1720132187785835696,567180976691020407,11343989614350688063,2828680543881125639,8869803348414044127,9078324565444396066,13092320457657494353,12683742984598303410,9058950455052279221,12703259801532985799,9074757922318432768,1720137432112984273,1720284270404321292,122277907937489535,14083548224118925279,16088039239519993333,3608281611654181671,3765505289361699040,16083303620241907484,3589300473297778833,9110217751340785732,17593276189118140895,7097092641182012029,3924805813925870368,10555864141945841631,12754670104852317067,12818479523519667388,7922316521261264369,2387490713265540975,17430814993581924866,2873162293773574781,144678597794717579,1385861698175331824,4774496663189393003,1010689142259483392,17723547035588228831,4774496665947517403,3585718]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_78 : List (List Nat) := [[w46,w3,w404,w4,w2,w20],[w400,w46,w3,w4,w2,w20,w45],[w27,w400,w46,w3,w4,w2,w20],[w3,w4,w2,w600,w20,w57],[w46,w3,w4,w2,w225,w20,w57],[w46,w4,w2,w225,w20,w57],[w46,w3,w2,w222,w20,w57],[w46,w3,w4,w234,w20,w45,w57],[w46,w3,w4,w234,w2,w20,w123],[w124,w46,w3,w4,w234,w2,w20],[w419,w3,w4,w2,w20,w45,w57],[w46,w66,w3,w4,w2,w20,w57],[w66,w3,w4,w2,w20,w45,w57],[w66,w3,w4,w2,w20,w57],[w366,w46,w3,w4,w2,w20,w57],[w27,w46,w3,w4,w20,w45,w57],[w46,w3,w4,w20,w45,w401],[w552,w46,w3,w4,w20,w45],[w46,w3,w4,w2,w112,w20,w45],[w46,w3,w4,w2,w20,w45,w123],[w124,w46,w3,w4,w2,w20,w45],[w239,w46,w3,w4,w2,w20,w45],[w46,w3,w4,w2,w20,w472,w45],[w734,w46,w3,w4,w2,w20,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_78 : LevelN true s16_T 6 s16_d_6_78 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 340 [9004579853241951920,7710275482841006763,482038246316919659,7740290073249050731,14258186695969993904,16070256529112783748,6219779567287438887,14258226014729002881,7608079783209222245,7494972679330208902,17907548249604974696,6378635852701967229,11015081181093505867,8540012225098057846,17717862390139316103,6016233198040318845,16099099497361005660,9076569083750663735,5816037914726756594,16074544485546311071,16373734288863920017,816755388059829264,1745108864602558553,17961445184374185457,16073485555767159901,17527209163837275655,4899991205256860541,1851962392089459504,16083228497915655004,15239601573384305719,3675781850757324600,4026038143290269532,5178959270862243279,7922935026992526257,3782445652569288748,10627914872626131756,12950159828394937147,290679351437114115,1011931257329147652,16190499777873687472,944]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_79 : List (List Nat) := [[w49,w3,w4,w2,w20,w57],[w46,w3,w58,w4,w2,w20,w57],[w46,w58,w4,w2,w20,w57],[w106,w27,w46,w3,w4,w20,w57],[w106,w46,w3,w4,w20,w401],[w106,w46,w3,w4,w2,w20,w123],[w124,w106,w46,w3,w4,w2,w20],[w27,w236,w3,w4,w2,w20,w57],[w46,w236,w3,w4,w2,w20,w57],[w236,w3,w4,w2,w20,w57],[w27,w908,w3,w4,w2,w20,w57],[w46,w3,w32,w4,w2,w20,w57],[w27,w46,w3,w4,w2,w20,w753],[w27,w46,w3,w4,w2,w755,w20],[w27,w46,w3,w4,w2,w112,w20],[w27,w46,w3,w4,w2,w20,w123],[w124,w27,w46,w3,w4,w2,w20],[w239,w27,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w374,w20],[w46,w4,w2,w374,w20],[w46,w3,w4,w2,w862,w20],[w46,w3,w4,w2,w20,w835],[w863,w46,w3,w4,w2,w20],[w46,w3,w640,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_79 : LevelN true s16_T 6 s16_d_6_79 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 415 [6175194532508353665,6221020400496346368,16098260499787923222,567322062186581445,16107238865339795586,17655325261077280327,306366570796809069,9604957870827768901,10292659763008007672,5208377102158198495,17908148885915206756,17669837448015746173,3683524201479255165,10284228572881203432,9074863741458747064,5178976633373121428,17326612199334247932,17354887000530592893,16563980226328245117,816755388059829274,3752013602022774027,5430763726065842964,18102183058516562143,17617516901984089213,4628959294627450527,9075801397271501060,9074849865250636004,17920671759757167637,432830876170122365,3528038556756938246,7340703513294406118,7778806590198982440,7052654615594493407,2031394166204152635,13131196229618877199,2315096958696831843,17798355679949437755,265838646515737648,6769401987675667262,1432202081165537863,4789333520998335711,7184279599026406451,2766407600588594758,16096524635076625015,29049615191]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_80 : List (List Nat) := [[w572,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w430,w20],[w431,w46,w3,w4,w2,w20],[w46,w620,w3,w4,w2,w20],[w46,w3,w4,w573,w2,w20],[w46,w3,w4,w2,w20,w553],[w46,w3,w4,w2,w554,w20],[w46,w3,w207,w4,w2,w20],[w46,w207,w4,w2,w20],[w46,w3,w4,w71,w2,w20],[w46,w3,w71,w2,w20],[w46,w3,w4,w2,w20,w195],[w46,w3,w4,w241,w2,w20],[w46,w3,w4,w2,w20,w113]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_80 : LevelN true s16_T 6 s16_d_6_80 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 442 [4906310116620531378,9707302750164295682,9076643895558534879,9075068285137209555,9737688947441399877,603623530611234783,4465460061038411251,6331908784999401190,9359711505130592392,17320877435205982990,83160536245706349,8244811395925293072,7729456291388004018,16102259187934849911,16636030314430906167,6852429945921012491,461380537321774876,3273536986293355267,10055357564638912304,1041019829435596273,9076495472575110960,3314984689747932676,4594793328170950406,8587350598996975406,7340638715119748114,13077876890339905547,4348189376514310083,8177973733698131935,16171022750563426300,14372094091341078562,8320401394385032991,9103990518580234236,17789163582605187039,8799456636178495295,16086844533950590451,9076748304262860133,9075000549132437286,17915846217790906368,9754217351564304173,121843782369112690,16120175206178091294,7225588486905919905,344207645779964672,12682553338063908336,14114135579936391655,3923323571385792434,1315894]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_81 : List (List Nat) := [[w46,w4,w2,w20,w113],[w46,w3,w4,w2,w20,w121],[w46,w3,w2,w20,w121],[w46,w3,w4,w2,w20,w72],[w46,w3,w4,w20,w72],[w294,w46,w3,w4,w20],[w46,w3,w407,w4,w2,w20],[w545,w46,w3,w4,w2,w20],[w74,w46,w3,w4,w2,w20],[w46,w408,w3,w4,w2,w20],[w46,w3,w4,w865,w2,w20],[w46,w3,w4,w2,w263,w20],[w46,w3,w84,w4,w2,w20],[w46,w84,w4,w2,w20],[w46,w3,w4,w771,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_81 : LevelN true s16_T 6 s16_d_6_81 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 464 [9779012297404980704,8931058038968147835,9077100147991930847,11486006403852531748,15411184325464940416,3316532221072653816,1663994058671370754,6919635106587703419,16107652313946145655,9579965079615306593,8927926629733556091,16105795717815590775,13219797595401453911,3727606037023163143,9453348032934703839,4845877062493743155,17518212910500134918,7484758238944243789,15715274741376343866,36935358180654577,10045479529702547595,6777548040707991510,6770669793390192598,17325880052480244999,17587700300812155757,1180847070356691741,13205705755995845121,6770800593020808054,17324078594261442532,4911019345423084653,5034950088842305539,7741456801392979455,16636017630590661483,6248947486114838,2821143722969472497,2021671031061002091,8554424174829323435,17307575732775682592,8291992442764512365,7134673219491407655,7650406655073024,5616473394623553227,4711669178205719376,17419004029777805332,7484747223865738877,567314884541709821,9348552637716073655,144685491475007455,8610896445315313947,155733685963]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_82 : List (List Nat) := [[w46,w3,w4,w2,w772,w20],[w46,w3,w4,w68,w2,w59,w20],[w90,w3,w4,w68,w2,w20],[w46,w3,w4,w68,w2,w20,w138],[w46,w94,w3,w4,w68,w2,w20],[w94,w3,w4,w68,w2,w20],[w16,w46,w3,w68,w2,w20],[w46,w3,w68,w2,w20,w38],[w46,w3,w4,w2,w652,w20],[w128,w46,w3,w4,w2,w20],[w46,w3,w4,w410,w68,w2,w20],[w46,w3,w4,w410,w2,w20],[w46,w3,w4,w2,w20,w653],[w129,w46,w3,w4,w68,w2,w20],[w129,w46,w3,w4,w2,w20],[w909,w46,w3,w4,w2,w20],[w46,w3,w4,w68,w2,w20,w45],[w27,w46,w3,w4,w68,w2,w20],[w46,w3,w4,w2,w131,w20],[w46,w3,w4,w2,w20,w132],[w46,w3,w4,w133,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_82 : LevelN true s16_T 6 s16_d_6_82 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 497 [1341847371510898736,16083557697709044275,515419745758392769,13452499249474306683,34669929356703671,16070952298316554120,12322824805739786615,8246750066152824690,9076573899335018240,17449962531184883575,1993875277111596925,18063939113421234091,14374921268713465725,17976082623016826847,8077344403714209661,33497869560260359,17359140326304374562,17514060119017695101,16138224788273907837,17806707094431665015,537766599273699453,9076967077737689095,16659962994401730311,16102488385007335121,16154995914541398151,2033218839587025456,13969941569750530015,2319863714187513396,14659782591016499167,16077885984842876895,13294054016385152119,6637733767460235231,17800391819094065787,16086162837620877437,17431054193897979527,14823451635511928701,13215659673444097457,2317043774933907320,16342156669133649840,9512747242323440,9075729474254156642,9790553452042510167,2139464682451025073,2051243903957233988,16079242204203890603,8318878448075875463,505400662238393127,2158126473326632992,8588700300921090956,16172488077254619762,10943467827186204146,15787000221165952501,8754424382827426423,12758137003894126134,2819511454571391770,16107544012116943079,2455]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_83 : List (List Nat) := [[w411,w94,w3,w4,w2,w20],[w411,w46,w3,w4,w2,w20,w45],[w27,w411,w46,w3,w4,w2,w20],[w46,w3,w4,w910,w2,w20],[w46,w3,w4,w2,w20,w503],[w46,w3,w504,w4,w2,w20],[w90,w3,w4,w2,w59,w20],[w46,w3,w4,w2,w59,w20,w138],[w46,w94,w3,w4,w2,w59,w20],[w94,w3,w4,w2,w59,w20],[w46,w4,w2,w59,w20,w99],[w46,w3,w4,w59,w249,w20],[w16,w46,w3,w4,w59,w20],[w659,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w59,w20,w38],[w41,w46,w3,w4,w2,w59,w20],[w46,w3,w4,w59,w20,w45],[w106,w46,w3,w4,w59,w20],[w46,w3,w4,w2,w662,w20],[w46,w3,w4,w2,w20,w136]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_83 : LevelN true s16_T 6 s16_d_6_83 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 489 [10943653681935515120,17294428086570835716,16108033534652754726,13366103360361330327,10943479646356340208,9076890561285058621,3528288971058606233,17831440373955752305,54169464034436656,6295460553947843422,3255336574472109553,121843713292268146,16076167175959776030,8493666086803781477,7120982685876647718,578912860882001670,945185095326741983,9077261776087161736,756034062911539207,10212125262198038008,9439805806739656323,17909322249775579958,12096416252444790861,10053344845398668898,18433193821230718720,6520633622102224957,18159885493971649503,16103321915948496733,17989592429971242103,13438169793248668285,10031867667049614904,16083340408707836803,12914972504044572629,7673569268347187256,9075741861019267634,4442764963301322186,10351487929927247839,9830663144559117112,9404199288876955750,1330857788430295842,8214609087002228407,9803900672397195231,13249369687838992351,2789366301468782724,9814043598443478515,7740876287446102903,12096661443492656050,13249359437151535881,232137550149967668,13249449402746548227,1048133508992302585,12285248478381996083,14663149198087469291,5007423474105844152,17902428100064804344,3496490984483773309,12096443958965090271,11461154957931740656,2819737010989962035,230199]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_84 : List (List Nat) := [[w53,w46,w3,w4,w2,w20],[w663,w46,w3,w4,w2,w20],[w46,w3,w4,w120,w2,w20],[w46,w3,w120,w2,w20],[w46,w3,w4,w2,w20,w91],[w46,w3,w4,w2,w367,w20],[w372,w94,w3,w4,w2,w20],[w372,w46,w3,w4,w2,w20,w38],[w372,w41,w46,w3,w4,w2,w20],[w46,w116,w3,w4,w2,w20,w138],[w46,w116,w94,w3,w4,w2,w20],[w46,w3,w4,w665,w2,w20],[w46,w3,w4,w2,w20,w139],[w46,w614,w3,w4,w2,w20],[w46,w116,w3,w4,w249,w20],[w46,w116,w3,w4,w20,w45],[w46,w3,w4,w143,w2,w20],[w46,w3,w143,w2,w20],[w46,w3,w4,w2,w281,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_84 : LevelN true s16_T 6 s16_d_6_84 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 488 [17822959795626883200,6919261248375260541,13438161745510004787,17525908384892543455,4905745863734254205,16077344585364436769,16072786328517282999,13965593664810335927,3974422821911101455,8072434592255802866,3205990583528979680,5616890351496122163,14402357095126922208,2157286036639047539,9075844361936363573,351087523053821788,6769192049681325567,12745246551877776007,5616376029704568321,6768933191007727889,17356888589890384567,16968983813414743165,9075234693745592287,10304348351200358492,14365904557843693050,560661899830040543,16069839386924599263,12920589705383709383,16096829098860248573,16130906464022557877,12929612683811357109,972214328502287866,15935756181739216374,15958337572803359089,12814956949035352608,9078069234689269240,12786246263153635564,17421596315202952696,2432445944208266621,13105200462993712935,14735207027965014788,2379301758470965215,6919977862701187703,7194464540703635638,10025013639198487435,10028810422631654027,3687635405876157724,8058620543060010463,16108121451004474820,9075544130837853143,2315659931775933533,554443794070337403,8319968991547733888,17831925623200096891,13538347588829867389,8881465666500050423,8973386462331090399,637223646831544187,16083425322260979203,4049071458787342851,3906934489920729731]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_85 : List (List Nat) := [[w46,w3,w4,w281,w20],[w46,w507,w3,w4,w20],[w90,w3,w4,w2,w20,w138],[w90,w46,w3,w4,w2,w249,w20],[w90,w46,w3,w4,w2,w20,w38],[w41,w90,w46,w3,w4,w2,w20],[w90,w46,w3,w4,w2,w20,w45],[w27,w90,w46,w3,w4,w2,w20],[w46,w94,w3,w4,w2,w20,w138],[w94,w3,w4,w2,w20,w138],[w46,w3,w4,w2,w20,w138,w500],[w46,w164,w3,w4,w2,w20,w138],[w46,w3,w4,w2,w249,w20,w138],[w16,w46,w3,w4,w2,w20,w138],[w46,w3,w4,w2,w20,w138,w38],[w41,w46,w3,w4,w2,w20,w138],[w46,w3,w4,w2,w20,w138,w653],[w667,w46,w3,w4,w2,w20,w138],[w667,w46,w3,w4,w2,w20],[w46,w3,w4,w234,w2,w20,w138],[w46,w3,w4,w2,w20,w138,w45],[w106,w46,w3,w4,w2,w20,w138],[w27,w46,w3,w4,w2,w20,w138],[w46,w3,w4,w456,w2,w20,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_85 : LevelN true s16_T 6 s16_d_6_85 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 288 [2103695176655822592,17526325157148745523,2126605929514488141,4051196213445973983,10044819376258976512,10045479618593852262,6770706077273909206,4498515607961763299,16126684311156814560,5619089220113923543,16074576262685122417,9075448003019275991,16068876996715208462,9075545380895225351,8725688522435452905,18403924328286354930,16708208393099144573,17401328686421144066,16140195117026238247,9077202052630573639,2157235757785800526,9074857144145719534,16148653947691196165,17428668739075788273,16671754164132396529,16708239709762346779,17415428451505700342,16708145368983900493,10127504528050650616,13020273695417071071,15505202189351509773,16126965844393058162,13828266917013454311,9075014374407241213,12828265090434194191,1116322575912107516,17579765401430515675,7961785958999740285,1040743492149259703,16708313997656467059,9078614575551512048,9186777777190198111,3474723864423923184,989375605478252384,17924183538532216931,17861061734024597373,109]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_86 : List (List Nat) := [[w46,w3,w4,w2,w20,w138,w136],[w412,w46,w3,w4,w2,w20,w138],[w175,w46,w3,w4,w2,w20,w138],[w175,w46,w3,w4,w2,w20],[w46,w3,w4,w672,w2,w20],[w46,w3,w4,w2,w146,w20],[w147,w94,w3,w4,w2,w20],[w147,w46,w3,w4,w2,w249,w20],[w147,w46,w3,w4,w2,w20,w38],[w147,w41,w46,w3,w4,w2,w20],[w147,w46,w3,w4,w2,w20,w45],[w147,w27,w46,w3,w4,w2,w20],[w46,w94,w3,w199,w4,w2,w20],[w508,w46,w94,w3,w4,w2,w20],[w46,w94,w3,w4,w654,w2,w20],[w46,w3,w4,w654,w2,w20],[w909,w46,w94,w3,w4,w2,w20],[w46,w674,w94,w3,w4,w2,w20],[w46,w94,w3,w4,w2,w142,w20],[w46,w3,w4,w2,w142,w20],[w663,w46,w94,w3,w4,w2,w20],[w399,w46,w94,w3,w4,w2,w20],[w46,w94,w3,w4,w2,w249,w20],[w16,w46,w94,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_86 : LevelN true s16_T 6 s16_d_6_86 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 318 [17650134222028122079,17861170010530242429,17752941188794416574,4468660989653876605,3679498851297785823,17524550686383175457,16392678171605982333,9075658494575656433,39951992497402047,8647134609078164663,16154461028526550199,1384559876399730164,515424882185641779,9075325953034643504,1192873361495142621,16069049727449423616,6771148704167360497,10031495353158479671,9078327799554691184,14645862050684872625,12922091708056144095,17428755245689406216,12806289963876318712,6769098361081514673,5619001998962454823,8840732635823595457,2822262624573323954,14319031287163828139,519998268991503025,13215670112034353186,16117152223012621818,7784718231448238856,13875010161010124767,972200498103967587,1384187502874456112,17525519549311431443,9723427659085766797,10228524297735998963,17300823583360002833,8126602550945242909,1792339388478098226,16087295436771948290,17805226736896095512,13173185004871591805,10]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_87 : List (List Nat) := [[w46,w94,w3,w4,w2,w20,w38],[w41,w46,w94,w3,w4,w2,w20],[w46,w94,w3,w4,w234,w2,w20],[w46,w94,w3,w4,w2,w20,w45],[w106,w46,w94,w3,w4,w2,w20],[w27,w46,w94,w3,w4,w2,w20],[w46,w668,w3,w4,w2,w20],[w46,w3,w2,w249,w20,w38],[w46,w3,w4,w249,w20,w45],[w106,w46,w3,w4,w249,w20],[w46,w3,w4,w2,w678,w20],[w46,w3,w4,w2,w20,w839],[w510,w46,w3,w4,w2,w20],[w840,w46,w3,w4,w2,w20],[w46,w627,w3,w4,w2,w20],[w46,w67,w4,w2,w20],[w46,w3,w4,w2,w20,w255],[w46,w3,w4,w616,w2,w20],[w16,w46,w3,w4,w20,w45],[w630,w46,w3,w4,w2,w20,w38],[w46,w137,w3,w4,w2,w20,w38],[w46,w137,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_87 : LevelN true s16_T 6 s16_d_6_87 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 496 [13238085464704645087,2316829367507979770,639232996566163239,12367322159722848110,17886239685370030047,17647318875963911965,13249425897991942541,6918389983363407356,10230744449348958387,3243190035449921840,15937625063929157855,3310583322586439560,3321650405043592999,7043674756028293660,2844218770691322343,2489914387799946162,3615267409565065779,14060856182076994354,10039242599159532343,14461729527153865355,8970094158177956667,10227805716664294502,16081716671828643938,2932642890305509160,13557659797790095292,16659610144093646178,8157006896233978929,8967642754355507569,3292850383128308999,2749291543994105901,8947858519813646178,15172059972158632823,8919151356115222647,17899062427359408951,2842353560110309773,4723705287380836354,9545254241435151725,16106576658808382022,16108223439478099879,2945180511331296536,10230127206394814319,3186435238200391187,1792378217155311583,14033841919518826246,8271057258403776690,17302393413209368359,18295837483863126925,8236110977435791757,2471406660756835954,16324977685989029495,3657698297384831883,14211354142811486387,17417635465166451395,2843567838762656653,16103473116143368415,16116983554252894487,10123517707471976504,8363654276751357919,12691713517648552260,736858340026]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_88 : List (List Nat) := [[w37,w46,w4,w2,w20,w38],[w37,w46,w4,w2,w20],[w41,w46,w3,w2,w20,w38],[w46,w3,w4,w2,w20,w38,w45],[w27,w46,w3,w4,w2,w20,w38],[w155,w46,w3,w4,w2,w20],[w41,w46,w418,w3,w4,w2,w20],[w46,w418,w3,w4,w2,w20],[w41,w911,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w383,w20],[w41,w46,w3,w4,w2,w20,w45],[w27,w41,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w600,w20],[w46,w3,w4,w2,w225,w20],[w46,w4,w2,w225,w20],[w46,w3,w4,w2,w222,w20],[w46,w3,w2,w222,w20],[w46,w3,w4,w234,w20,w45],[w419,w46,w3,w4,w2,w20,w45],[w46,w66,w3,w4,w2,w20,w45],[w46,w66,w3,w4,w2,w20],[w366,w46,w3,w4,w2,w20],[w420,w46,w3,w4,w2,w20,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_88 : LevelN true s16_T 6 s16_d_6_88 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 492 [16079840930743920311,2818733862756512023,16073767023964287431,4098025101764020536,2042096802260553210,9075246802508051426,16081929796812529515,6784700186041905655,16132894359840939804,14011013069050904376,4098057969938362913,2821262773391101437,1369969559060036551,2555554684495400497,3724527404461094754,4503380682947543927,4719928488191007772,16077853294846243348,8132335391253315074,206940303284880158,13963172220073349951,17853266343993919346,16107321049290834221,4722183148725494981,16070539408931127624,4640332553449406536,17759932927399675456,5250939976202506333,7531914692419196513,6880928787439255030,13962966204509425144,1612682415176465515,9180790932831598774,8123499251507978087,13939129630036812496,2773029606087444331,2193864109500981031,9725487673383610502,8603717419991177439,8514158410467243565,10055241956697271239,12702648056516691757,13308779973781523960,13309624398714801656,7442444007201354552,16069744751620600758,3680249051825975826,1836899950802132467,639387443224418271,10016061656953603094,1359824501678923526,2489923537442258420,1330570905117931743,16083405805937955123,3188290010070398423,237113630499]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_89 : List (List Nat) := [[w420,w46,w3,w4,w2,w20],[w27,w46,w3,w4,w20,w45],[w46,w49,w3,w4,w2,w20],[w49,w3,w4,w2,w20],[w96,w3,w4,w2,w20],[w46,w3,w58,w4,w2,w20],[w46,w58,w4,w2,w20],[w46,w3,w4,w529,w2,w20],[w106,w27,w46,w3,w4,w20],[w27,w46,w236,w3,w4,w2,w20],[w46,w236,w3,w4,w2,w20],[w27,w908,w46,w3,w4,w2,w20],[w46,w3,w32,w4,w2,w20],[w27,w46,w3,w4,w571,w2,w20],[w46,w3,w4,w571,w2,w20],[w3,w4,w2,w20,w912,w57],[w3,w913,w4,w2,w20,w57],[w684,w3,w2,w20,w38,w57],[w684,w3,w4,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_89 : LevelN true s16_T 6 s16_d_6_89 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 505 [2842179013227875824,9075528298132152947,3203029936512638075,12914715004291860703,6771274433462735672,9692019199540846556,9316397285950486632,3485792878072004836,17909147619552255752,14163252693554446989,9829123236825883780,2045944709322956678,3312606922219618550,17726816804579882673,13153697906382223453,13153714648540545272,7411906593501003784,15129300124253599371,13122605430765828278,5062059651070135144,14302339956027113568,8584528714851626599,5208377103444480354,17899495268813420556,17919679948774747005,7017002378822332813,7478427455420927478,8614093843647437948,13939075959076606064,8225398621717645495,5251184581137300594,13249314735975950519,13141998234380897788,6769817650009944497,5827540329981927342,4908651874313171769,16095874621085218593,10230288151989845778,4421958359351418629,2728933111171908611,16084062022208223017,6403901279800078680,14354535451129024114,2037190499728037652,2648740172768798540,12766318673279901554,12775325339563176754,13020664271196127460,6578399146899880244,10397486701341282651,2462144723419173092,5434484841530920539,13021231815939990706,16481287142546481378,6164850861565850416,5174146150987]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_90 : List (List Nat) := [[w684,w3,w4,w2,w112,w20,w57],[w239,w684,w3,w4,w2,w20,w57],[w3,w249,w20,w38,w45,w57],[w3,w2,w678,w20,w38,w57],[w420,w3,w249,w20,w45,w57],[w3,w4,w678,w20,w45,w57],[w840,w3,w4,w20,w45,w57],[w3,w4,w249,w112,w20,w45,w57],[w239,w3,w4,w249,w20,w45,w57],[w106,w3,w4,w249,w112,w20,w57],[w106,w239,w3,w4,w249,w20,w57],[w3,w4,w2,w249,w20,w195,w57],[w3,w4,w241,w2,w249,w20,w57],[w334,w3,w4,w2,w249,w112,w20],[w3,w4,w2,w285,w20,w57],[w511,w3,w4,w2,w20,w57],[w3,w208,w4,w2,w20,w57],[w3,w4,w2,w20,w210],[w510,w3,w4,w2,w112,w20,w57],[w510,w239,w3,w4,w2,w20,w57],[w3,w914,w4,w2,w20,w57],[w3,w4,w2,w512,w20],[w3,w915,w4,w2,w20,w57],[w3,w71,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_90 : LevelN true s16_T 6 s16_d_6_90 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 398 [338652537371177067,16092924949440449283,2945138799532701732,13644681303529591984,4340377448813845339,16101695060576679259,10715669580911849768,13046694247362415435,4200533671061796022,5425495742610616499,3642833427209083103,13406736242797401269,16478928532264958628,5447723506042906033,1088581707554404939,13419454872373971872,12876271523993439140,13108574115534164149,321079571490715058,567188281256463109,16081047136232443380,5437408197022627416,6569391778706428203,1492012104500849451,4333834663398933568,5617084644166955895,2691792667495267538,16466723674795454802,16130871641559633392,6403837643397647908,136431664963980810,5455422605738657662,4006420390070191168,1246119002219686747,11766827206232535115,16109622638777343531,2173864238583988004,766371372235399648,1918915157205650951,1009054190153190905,4368268139804353207,2163384445328951375,506280065611]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_91 : List (List Nat) := [[w3,w4,w2,w20,w916,w57],[w3,w4,w2,w917,w20,w57],[w3,w4,w2,w249,w20,w113,w57],[w3,w4,w249,w112,w20,w72,w57],[w3,w4,w249,w20,w72,w57],[w294,w3,w4,w249,w112,w20,w57],[w690,w3,w4,w2,w112,w20,w57],[w239,w3,w4,w2,w249,w112,w20],[w3,w84,w4,w2,w249,w20,w57],[w3,w918,w4,w2,w20,w57],[w3,w67,w4,w2,w20,w496,w57],[w288,w3,w4,w2,w20,w57],[w681,w3,w67,w4,w2,w20,w57],[w919,w3,w67,w4,w2,w20,w57],[w3,w67,w4,w20,w45,w57],[w3,w67,w4,w2,w112,w20,w57],[w239,w3,w67,w4,w2,w20,w57],[w3,w4,w2,w20,w255,w496,w57],[w516,w3,w4,w2,w20,w255,w57],[w516,w3,w4,w2,w20,w57],[w3,w2,w20,w255,w57,w256],[w3,w4,w2,w112,w20,w255,w57],[w239,w3,w4,w2,w20,w255,w57],[w3,w4,w2,w20,w693,w255,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_91 : LevelN true s16_T 6 s16_d_6_91 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 358 [3100664081895607793,11936133490605251371,6403855093378085344,5828420646927890717,9074999832048888410,842934759900362080,12686174915335472066,829561882456831233,17345907925454662716,818260242863863181,5449557538481310464,13187712948005522336,12714595092978306548,13074088242550202117,1518188221063935152,13094512971914570085,16790616338112321877,6441885737276125616,12876554058045153612,27272699477037397,18399701909358112998,256130323905709709,8108826589749799244,2462389850728082005,16109514340654213343,7556796272822886712,17324090085483983794,3099872433654871693,1946213156682894834,16081235576148637792,3809782940450117684,3110680214369071816,12701278314037294427,9076739157527491279,13093288712209378224,16102454300397773493,12877113715093145704,5141255758596142258,17632353424749408944,127927360390797]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_92 : List (List Nat) := [[w920,w3,w4,w2,w20,w255,w57],[w3,w4,w616,w694,w2,w20,w57],[w3,w4,w694,w2,w20,w57],[w3,w4,w616,w20,w45,w57],[w16,w228,w3,w2,w20,w57],[w16,w3,w20,w45,w57,w256],[w16,w3,w2,w112,w20,w256],[w3,w4,w330,w20,w45,w57],[w16,w3,w4,w20,w45,w150,w57],[w16,w366,w3,w4,w20,w45,w57],[w16,w3,w4,w112,w20,w45,w57],[w239,w16,w3,w4,w20,w45,w57],[w16,w3,w4,w20,w472,w45,w57],[w605,w16,w3,w4,w20,w45,w57],[w3,w4,w2,w20,w289,w57],[w16,w3,w4,w2,w20,w113,w57],[w16,w3,w4,w20,w72,w57],[w921,w3,w4,w2,w20,w57],[w16,w3,w84,w4,w2,w20,w57],[w37,w3,w4,w2,w287,w20,w57],[w3,w4,w2,w287,w20,w57],[w417,w37,w3,w4,w2,w20,w57],[w630,w37,w3,w4,w2,w20,w57],[w37,w3,w631,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_92 : LevelN true s16_T 6 s16_d_6_92 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 367 [12001514223328250667,13092726854719236428,17312968439518399314,16076613070047913613,6166472090458170424,2173944004954164779,12874320797890940402,12878146423641758501,9108776182238618230,12468179538467005370,4320796974652418271,16106960700882790926,33503727997907064,10261697457847924664,9707147839321574904,16079977091661018359,7923090544556634728,16517861061118451701,8709776471575737265,16092038187386899958,3180800136381854312,17766125185206352095,6308968288036920300,14175809413036948027,10227988710623251964,13198743742137729334,17829883825932163973,6055189789013477261,10229142111971004500,5870687696942316455,808473708597049567,612639738264680715,13092163919653547068,3110680126721185920,382898625182718811,13099659108880489351,17679772645630467921,3153133219598227341,1347034452922174962,6605289225752470315,13405995818988296971,11890699373840015536,10228285484208880139,3109458540896484071,137183]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_93 : List (List Nat) := [[w37,w3,w4,w2,w20,w45,w57],[w27,w37,w3,w4,w2,w20,w57],[w334,w37,w3,w4,w2,w20,w57],[w37,w3,w4,w2,w112,w20,w57],[w239,w37,w3,w4,w2,w20,w57],[w3,w702,w2,w20,w38,w57],[w228,w3,w2,w20,w38,w57],[w3,w2,w112,w20,w38,w256],[w3,w2,w402,w20,w38,w57],[w3,w2,w20,w121,w57],[w366,w3,w4,w2,w20,w38,w57],[w27,w3,w4,w20,w38,w45,w57],[w155,w3,w4,w20,w45,w57],[w3,w4,w2,w112,w38,w45,w57],[w239,w3,w4,w2,w38,w45,w57],[w3,w4,w2,w20,w812,w45,w57],[w3,w4,w2,w20,w38,w472,w57],[w605,w3,w4,w2,w20,w38,w57],[w3,w32,w4,w2,w20,w38,w57],[w793,w3,w4,w2,w20,w38,w57],[w3,w4,w2,w755,w20,w38,w57],[w27,w3,w4,w2,w112,w38,w57],[w239,w27,w3,w4,w2,w38,w57],[w27,w3,w4,w2,w20,w812,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_93 : LevelN true s16_T 6 s16_d_6_93 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 281 [2512861216096592053,17631919281551236910,16072846651914647437,12768513228672008328,7716550737901076514,2500649940222009092,5616586987158079711,10532552937996053491,2789612619439415986,2716280991519482546,2483368142860069467,17488241825280041658,5228106850554828941,16623867560407669531,9862602221867987378,12072144655320217494,6582973114557868830,13434116649480039275,12820074712493075351,13093617911826612706,13428409881600535330,6580518497422039712,13414863241535860922,14173906320762320052,14198625541245154995,4421174767040285443,3099520440448828344,3724489560649587547,13020228347676817631,4619386087116359090,12703277184127272112,168210500]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_94 : List (List Nat) := [[w155,w334,w3,w4,w20,w57],[w155,w3,w4,w2,w112,w20,w57],[w239,w155,w3,w4,w2,w20,w57],[w3,w207,w4,w2,w20,w38,w57],[w3,w4,w2,w20,w195,w38,w57],[w3,w4,w241,w2,w20,w38,w57],[w334,w3,w4,w632,w2,w20,w57],[w3,w4,w632,w2,w20,w57],[w334,w3,w4,w2,w112,w20,w38],[w3,w4,w2,w20,w113,w38,w57],[w3,w4,w2,w20,w38,w72,w57],[w3,w4,w112,w20,w38,w72,w57],[w3,w4,w20,w38,w72,w57],[w294,w3,w4,w112,w20,w38,w57],[w239,w3,w4,w2,w112,w20,w38],[w3,w84,w4,w2,w20,w38,w57],[w3,w4,w2,w772,w20,w38,w57],[w3,w521,w4,w2,w20,w57],[w3,w702,w4,w2,w377,w20,w57],[w565,w3,w702,w4,w2,w20,w57],[w565,w3,w4,w2,w20,w57],[w3,w922,w702,w4,w2,w20,w57],[w911,w3,w702,w4,w2,w20,w57],[w3,w702,w4,w2,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_94 : LevelN true s16_T 6 s16_d_6_94 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 298 [13405872782260102187,5425442857222714034,312635894195085111,11941726379567696683,6569469267173225648,15001703769487618739,3124240909923956144,5827424116625683888,17508382664057368490,9076750571912334833,11724473698595330945,13092056774153809678,9862742947744990469,13337374186754520761,7715347220430452146,9275263675700874162,17418449761482795787,17526948462235175753,4365054667730466957,9496615733350875369,5450411334674418443,13164098363113746203,3117171931413052924,5416498524020912162,3768944039868498864,6175194532504694987,16144867009034393002,9862727239400663664,12878706220284879035,5409187781064110258,16085181113920536752,840496701749017349,818679724288274548,4919474]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_95 : List (List Nat) := [[w27,w3,w702,w4,w2,w20,w57],[w334,w3,w702,w4,w2,w20,w57],[w3,w702,w4,w2,w112,w20,w57],[w239,w3,w702,w4,w2,w20,w57],[w27,w3,w4,w383,w20,w57],[w3,w4,w2,w383,w112,w20,w57],[w239,w3,w4,w2,w383,w20,w57],[w3,w923,w4,w2,w20,w57],[w3,w4,w522,w20,w57],[w3,w4,w813,w2,w20,w45,w57],[w41,w366,w3,w4,w2,w20,w57],[w41,w3,w4,w2,w112,w45,w57],[w239,w41,w3,w4,w2,w45,w57],[w41,w3,w4,w2,w20,w472,w57],[w605,w41,w3,w4,w2,w20,w57],[w41,w3,w32,w4,w2,w20,w57],[w334,w633,w3,w4,w2,w20,w57],[w633,w3,w4,w2,w20,w57],[w41,w3,w207,w4,w2,w20,w57],[w41,w3,w4,w2,w20,w195,w57],[w334,w41,w3,w4,w2,w112,w20],[w41,w3,w4,w2,w20,w113,w57],[w41,w3,w4,w2,w20,w72,w57],[w41,w3,w4,w20,w72,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_95 : LevelN true s16_T 6 s16_d_6_95 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 247 [975274519736726091,13452815814881085663,1994963651889481397,10570716417712220946,3708515605187089707,8408419183939508890,483375045702034608,12745310748615049291,12760586337387721397,10514249450083194630,16334802620268168415,289650249422216709,9862684261229464139,12701470685718596412,3626008320559610115,9862620020842572699,1093015325207268861,6174441365218637241,12081204711502345540,3159431212193910266,6569385223289667059,2603842232672378699,9875147600250663099,10637371338726329131,1948153221787740476,634741860319]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_96 : List (List Nat) := [[w228,w3,w4,w2,w230,w20,w57],[w3,w4,w2,w230,w20,w57],[w388,w228,w3,w4,w2,w20,w57],[w385,w228,w3,w4,w2,w20,w57],[w228,w3,w4,w2,w20,w291,w57],[w3,w4,w2,w20,w291,w57],[w524,w228,w3,w4,w2,w20,w57],[w228,w292,w3,w4,w2,w20,w57],[w292,w3,w4,w2,w20,w57],[w228,w3,w4,w2,w20,w45,w57],[w27,w228,w3,w4,w2,w20,w57],[w228,w3,w4,w2,w112,w20],[w366,w3,w4,w2,w20,w57,w256],[w3,w4,w2,w112,w20,w45,w256],[w3,w4,w2,w402,w20,w45,w57],[w118,w3,w4,w2,w20,w45,w57],[w3,w4,w2,w20,w472,w256],[w3,w4,w2,w20,w634,w57],[w712,w3,w4,w2,w20,w57],[w3,w32,w4,w2,w20,w57,w256],[w924,w3,w4,w2,w20,w57],[w3,w4,w2,w635,w20,w57],[w27,w97,w3,w4,w20,w57],[w97,w3,w4,w2,w112,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_96 : LevelN true s16_T 6 s16_d_6_96 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 463 [13154438033584640186,6769826414992827058,818466070249223128,12734611473982761819,833896964756126368,11906173321684759569,2502801497933263403,13355862251129837791,15824317441767240119,4785512178640651743,10106431267728513819,815914261665398196,14382491375503192245,4735839075777229032,13532060748263776123,4767977935016425947,6562942684752884146,10777313312280588985,13454559820423383321,16091556841987447706,2572603831438326424,17488276208201013471,11015697592994814349,16068918491493382959,16126118659011507096,5618127145484021928,8904511429161836404,8897752277933678459,12168495746139233051,12168580269727709987,5375291622384373236,15330086966960976692,12279783417035060915,13165347328116892939,11015588100670393842,409928051379656845,551936399990524718,4299123386520058683,411587742718371807,13449345234387050587,806432086181565603,1054042083291080113,11761725474427220144,4844582982185061134,11939485799566380532,13092151775318479072,13806029933381300997,11937360017301339635,4259004150514468261,804784927614373450,13417244400866839371,16158075633485984177,10228757398499968128,16112346695348707178,5709848493233244997,19170102228979191]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_97 : List (List Nat) := [[w3,w4,w2,w112,w20,w113,w256],[w3,w4,w2,w20,w113,w256],[w3,w2,w112,w20,w121,w256],[w3,w4,w2,w112,w20,w72,w256],[w3,w4,w112,w20,w72,w256],[w294,w3,w4,w112,w20,w256],[w714,w3,w4,w2,w112,w20],[w118,w3,w4,w2,w112,w20],[w3,w4,w2,w402,w20,w253,w57],[w3,w4,w2,w20,w253,w57],[w3,w2,w402,w20,w121,w57],[w3,w4,w2,w402,w20,w261,w57],[w3,w4,w2,w20,w261,w57],[w3,w4,w402,w20,w261,w57],[w3,w4,w20,w261,w57],[w262,w3,w4,w402,w20,w57],[w3,w156,w4,w2,w20,w57],[w524,w118,w3,w4,w2,w20,w57],[w3,w4,w2,w925,w20,w57],[w712,w118,w3,w4,w2,w20,w57],[w636,w3,w4,w2,w20,w57],[w3,w926,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_97 : LevelN true s16_T 6 s16_d_6_97 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 493 [10229851412567330288,10229058549232230346,16121495212548365066,13080950409956668072,4943419653122012599,832593874700001211,16481640841273291,17799833971077666680,12432186889312082829,10228988180287444843,335763479508606858,12745336595468257984,4407772730325220611,15748511553915029565,13019988987619439024,4291351758624391601,16076476283011141147,542699873558743208,274721439943342303,32736797805230303,10228877294247141147,11043981990994779130,13321501787219568607,13478846105985453557,3124226455500040159,4617337556792847195,2873148657741199620,3110613673339493030,7714150519567035243,1876606475622337038,12877404055849021707,837874703863095989,10618236647113774164,14391498464316350235,10644630361820802202,9533550506198776603,6644431999638483859,12442452421707835359,836046255486118602,809252906536778154,10838913031647039722,12198860116306943771,13338400633121581326,14631662798404186556,4706455903567293275,1274993799772352532,16126012695996396684,6569444597960480580,306337432686606891,8830983441143380763,6561746214238534155,17989265553636778682,49787445730577293,12261014162111904267,102346450639981326,1021074356806712065,11148906118399089515,40780246436722009]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_98 : List (List Nat) := [[w717,w3,w4,w2,w20,w57],[w3,w637,w4,w2,w20,w45,w57],[w27,w3,w637,w4,w2,w20,w57],[w3,w637,w4,w2,w112,w20],[w3,w4,w119,w20,w45,w57],[w3,w4,w2,w119,w112,w20],[w295,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w403,w45,w57],[w27,w3,w4,w2,w20,w403,w57],[w721,w3,w4,w2,w20,w57],[w3,w4,w2,w112,w20,w403],[w3,w4,w927,w2,w20,w57],[w3,w4,w2,w928,w20,w57],[w3,w404,w4,w2,w20,w45,w57],[w3,w929,w4,w2,w20,w45,w57],[w400,w366,w3,w4,w2,w20,w57],[w27,w400,w3,w4,w20,w45,w57],[w400,w3,w4,w2,w112,w20,w45],[w124,w400,w3,w4,w2,w20,w45],[w400,w3,w4,w2,w20,w472,w45],[w734,w400,w3,w4,w2,w20,w45],[w27,w930,w3,w4,w2,w20,w57],[w400,w3,w32,w4,w2,w20,w57],[w27,w400,w3,w4,w2,w112,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_98 : LevelN true s16_T 6 s16_d_6_98 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 298 [12733183762429054977,13321381713397115728,13598865139625085707,7771961665560673782,10229564511099251467,13164025058129600491,2317586752975669174,12817279915948731168,11723637980165546166,16090036924572109070,3759925193971318712,4930151868201404088,12720047750181155808,795823985151815910,7720413593198460949,15835867941787852651,11892694562581240683,12757344570445941584,4634210230135337653,10230502329215400452,14474405391391222572,10229557136031395841,10860061097357389868,815914261665199801,12799426146652456203,3124138439209300752,306250618613900986,1131365607867505301,7731549772443109876,813756281083420912,481966457260912704,78670699]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_99 : List (List Nat) := [[w124,w27,w400,w3,w4,w2,w20],[w400,w3,w4,w2,w20,w113],[w400,w3,w199,w4,w2,w20],[w3,w4,w225,w20,w45,w57],[w23,w3,w4,w2,w225,w20,w57],[w3,w4,w2,w225,w20,w57,w638],[w931,w3,w4,w2,w225,w20,w57],[w3,w4,w2,w225,w112,w20,w57],[w3,w4,w2,w225,w20,w57,w123],[w124,w3,w4,w2,w225,w20,w57],[w239,w3,w4,w2,w225,w20,w57],[w3,w4,w222,w20,w45,w57],[w3,w222,w20,w45,w57],[w3,w2,w222,w112,w20,w57],[w239,w3,w2,w222,w20,w57],[w27,w3,w4,w20,w45,w57],[w3,w932,w4,w2,w20,w57],[w3,w4,w241,w2,w20,w57],[w124,w727,w3,w4,w2,w20],[w722,w3,w4,w234,w20,w45,w57],[w3,w4,w234,w20,w45,w150,w57],[w726,w3,w4,w234,w20,w45,w57],[w366,w3,w4,w234,w20,w45,w57],[w223,w3,w4,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_99 : LevelN true s16_T 6 s16_d_6_99 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 391 [17297356363772964971,6771076288500219021,13190598299949400179,4933332113168232678,6771930285968681835,14474456317749320485,3922062111506468340,11693841638558353631,12950040115451656602,3786948670201115987,316648213426961913,6954713889698793695,7759800877233973401,7694645576299644048,10229588513805360916,302724096805783004,13449069792681727515,11868485064964459428,13424004234347854411,5452253128599161764,14474455836169358841,2129623013077585406,16076573509407978975,5450686281729045559,1986339931333305530,15627239035541254585,8783391023194234771,16828079707892193368,5434520025332758640,6233464097029089067,13229170741275309448,10914616326482710001,4123990069716005095,12745216635506263379,6432430288520000181,17361687751157670171,4923197121826397073,16071377366764769285,2179865480919357144,10229883531343349983,14474443368396545868,17634524770619723263,10231290906231422349,10229865940273127181,15627470425902604124,17560577171036868095,16131205544535887245,11868753992851783384,16076473044154276427,488]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_100 : List (List Nat) := [[w223,w3,w4,w20,w57],[w3,w4,w234,w20,w472,w45,w57],[w605,w3,w4,w234,w20,w45,w57],[w3,w4,w234,w2,w20,w113,w57],[w3,w4,w234,w20,w72,w57],[w164,w3,w4,w234,w2,w20,w57],[w639,w3,w4,w2,w20,w57],[w3,w199,w4,w234,w2,w20,w57],[w3,w4,w234,w263,w20,w57],[w3,w4,w2,w933,w20,w57],[w3,w4,w2,w20,w45,w934],[w296,w3,w4,w2,w20,w45,w57],[w296,w3,w4,w2,w20,w45],[w722,w4,w2,w20,w150,w57],[w552,w722,w3,w4,w20,w45,w57],[w722,w3,w4,w2,w20,w472,w57],[w734,w722,w3,w4,w2,w20,w57],[w420,w3,w4,w2,w20,w150,w57],[w3,w935,w2,w20,w45,w57],[w3,w4,w2,w20,w45,w936],[w3,w4,w2,w20,w45,w297],[w726,w366,w4,w2,w20,w57],[w420,w366,w3,w4,w2,w20,w57],[w552,w366,w3,w4,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_100 : LevelN true s16_T 6 s16_d_6_100 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 380 [17647600599613761759,10228208341877481101,13449076598038535022,6771652756682104724,6016230455833992075,5450686283073931487,17670767650587351962,14739874712666181261,15627359996322502879,16111223850699282356,15627371725673019848,16503863604935432901,13459253097264971184,12807267509538091453,6144129543624110773,11032441826302866756,7295566765063194847,13392735483232994999,16999847895776853489,6594316674119582873,4924751085277240107,13971031442324477189,7366514833231390498,4312742277206459451,16360144641667796467,3711948988446838256,3615320757891646175,13141753747826762434,12915453876055167792,16780233991361618096,1421423202893991422,5593210237499408699,3091966626016234993,1202919271863110443,796753070203248867,795860854693212346,8246702293663157011,4877598761734052619,13884847312014979252,850491969573620514,3508369028164238126,854608550469363935,17704014258964730123,17507989106271133581,16269]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_101 : List (List Nat) := [[w366,w3,w4,w2,w20,w472,w57],[w734,w366,w3,w4,w2,w20,w57],[w937,w366,w3,w4,w2,w20,w57],[w419,w366,w3,w4,w2,w20,w57],[w938,w366,w3,w4,w2,w20,w57],[w366,w3,w4,w2,w112,w20,w57],[w366,w3,w4,w2,w20,w57,w123],[w124,w366,w3,w4,w2,w20,w57],[w239,w366,w3,w4,w2,w20,w57],[w3,w568,w4,w2,w20,w45,w57],[w3,w4,w939,w2,w20,w45,w57],[w27,w420,w3,w4,w20,w45,w57],[w420,w3,w4,w2,w20,w472,w57],[w605,w420,w3,w4,w2,w20,w57],[w3,w568,w4,w2,w20,w57],[w3,w32,w4,w20,w45,w57],[w27,w3,w4,w571,w20,w45,w57],[w3,w4,w571,w20,w45,w57],[w3,w4,w2,w112,w20,w45,w401],[w3,w4,w2,w430,w20,w45,w57],[w3,w4,w2,w430,w45,w57],[w431,w3,w4,w2,w20,w45,w57],[w431,w3,w4,w2,w45,w57],[w3,w4,w2,w20,w472,w401]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_101 : LevelN true s16_T 6 s16_d_6_101 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 251 [16069182340072674352,3652974410965726456,3769387475130856372,3961161080913846064,6123559565973256415,238765064091865923,5407505906926370843,11867061662008062219,267317987159726704,3119634906456214315,3124139656491248670,12247785089445550891,14028787630580980571,12914949731026935442,17933237169076484665,3521719983997318090,6103701006947957416,13366883030451940232,13046506677643447102,5815344180019959888,9274398428039237701,3509202103727113301,3750162273969864883,1010219741816238256,185076548]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_102 : List (List Nat) := [[w3,w4,w2,w20,w72,w57],[w300,w3,w4,w20,w45,w57],[w572,w3,w4,w20,w45,w57],[w3,w4,w112,w20,w45,w401],[w3,w4,w430,w20,w45,w57],[w3,w4,w20,w472,w45,w401],[w3,w4,w20,w72,w45,w57],[w3,w4,w20,w72,w57],[w3,w86,w4,w20,w45,w57],[w86,w4,w20,w45,w57],[w3,w4,w573,w20,w45,w57],[w3,w4,w554,w20,w45,w57],[w3,w4,w20,w641,w45,w57],[w3,w71,w2,w20,w45,w57],[w3,w4,w2,w20,w195,w45,w57],[w3,w4,w2,w195,w45,w57],[w3,w4,w241,w2,w20,w45,w57],[w3,w4,w241,w2,w45,w57],[w334,w3,w4,w2,w112,w20,w45],[w3,w4,w2,w20,w113,w45,w57],[w3,w2,w112,w20,w121,w45,w57],[w3,w2,w20,w121,w45,w57],[w162,w3,w2,w112,w20,w45,w57],[w3,w4,w112,w20,w72,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_102 : LevelN true s16_T 6 s16_d_6_102 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 461 [828718478221422771,10956011827593852939,11578948521176679392,3700898093501135258,16882292090555916088,16085813308582132369,14769800492439285047,12807948027970948595,1953220950522564081,18414640205504772319,44455462323297259,711457568009073561,6823527239315081873,10227871614449727637,12732715050716568543,1022511399075578035,833369598598032554,4337031359678222520,219281347295812291,12734098112072517056,13066596773094613120,16492064522454219428,17933117369803993533,6689520783526839747,17933296942572020847,13449073799869434674,17416556513146565044,13098167420629766301,11869882536031401411,12746775440382016075,4344744264839967665,5452253087154517983,8114911847848917579,4264435962705998265,10228511341372749145,13022898602555161598,12943542913550990932,5416601857567895728,17632922997664822458,7713376434734727325,4292104102039243783,14702861011001562372,5790309960752258245,3717885322580409292,1981757490321209429,17933188494831689205,8930512669692427766,711300131178017035,3310281008448478122,17933188061734615573,12181853571173539319,7710930206371985678,11381076453054455915,6632077807217306576,7276988895]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_103 : List (List Nat) := [[w294,w3,w4,w112,w20,w45,w57],[w122,w3,w4,w2,w112,w20,w57],[w122,w3,w4,w2,w20,w45,w57],[w122,w3,w4,w2,w20,w57],[w239,w3,w4,w2,w112,w20,w45],[w239,w3,w4,w2,w20,w45,w57],[w3,w4,w2,w112,w20,w45,w123],[w3,w4,w2,w112,w20,w45,w940],[w605,w3,w4,w2,w112,w20,w45],[w164,w3,w4,w2,w20,w45,w57],[w74,w3,w4,w20,w45,w57],[w3,w4,w2,w20,w472,w123],[w3,w199,w4,w2,w20,w45,w57],[w3,w4,w2,w112,w20,w45,w57],[w3,w4,w2,w20,w941,w57],[w124,w239,w3,w4,w2,w20,w45],[w124,w605,w3,w4,w2,w20],[w3,w84,w4,w2,w20,w45,w57],[w3,w4,w772,w20,w45,w57],[w239,w3,w4,w2,w20,w472,w45],[w734,w239,w3,w4,w2,w20,w45],[w3,w4,w2,w20,w472,w940],[w3,w4,w2,w20,w490,w57],[w3,w421,w4,w2,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_103 : LevelN true s16_T 6 s16_d_6_103 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 351 [16950224780366121439,11383703336563048475,116514966915899344,11384747983663089045,6563425669187760401,6076644893971393323,3831988645331383621,16999963742594657260,13745477208329786895,116513344978001406,16947500544153638155,16135044644395555295,11382033739324359961,53956012282868880,11579677243342732086,10643612599449226074,11380803820019986611,17559600096202144561,4903024714978128285,16117041119362265312,14087553938648971512,12805153535085371205,4288473664908931150,403498445202175416,13061926033689711880,13277066832745169027,10492815496842555459,1010899830053994555,13435046126617014331,3580560049834327548,5815567318829281712,12948324708227504976,1864279188097207040,4398663007231806213,12948051531072748299,9321885546562297328,3124138436588712160,7222437005358747707,10228712696513757243,13663652248611774223,54734864]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_104 : List (List Nat) := [[w734,w605,w3,w4,w2,w20],[w3,w248,w2,w20,w45,w57],[w3,w161,w4,w2,w20,w57],[w3,w248,w2,w20,w57],[w3,w4,w2,w772,w20,w57],[w3,w4,w2,w20,w195,w57],[w3,w58,w4,w2,w20,w150,w57],[w3,w58,w4,w2,w20,w57,w70],[w3,w58,w4,w2,w20,w70],[w96,w3,w58,w4,w2,w20,w57],[w96,w3,w58,w4,w2,w20],[w3,w58,w4,w2,w112,w20,w57],[w3,w58,w4,w2,w20,w57,w123],[w124,w3,w58,w4,w2,w20,w57],[w239,w3,w58,w4,w2,w20,w57],[w58,w4,w2,w20,w150,w57],[w942,w58,w4,w2,w20,w57],[w58,w4,w2,w20,w57,w70],[w58,w4,w2,w20,w70],[w943,w58,w4,w2,w20,w57],[w96,w58,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_104 : LevelN true s16_T 6 s16_d_6_104 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 473 [806147885671320379,12943555000250984203,16873759309598437552,7034043081020907696,796582364779121467,13092210614524501771,1408800997565117106,16337399044043235632,2980806557131021985,2207291987442140928,3124094275685479904,379516264080485211,1059787478765600853,4991407904610003803,13138384695874991072,4256110868055944703,16096083687660853727,17716893863870105671,16617554477295181310,17410343141904829938,1973617764433619851,3017133152734911990,16097548892781560001,3017250233244999686,3647340022662630498,7044164534695897567,9155245150949271085,17780666470416277958,18339747875855922897,11550905138710843501,7586277753740713803,5905421996574766700,4763083368324832758,11717792305287919302,495387429038043240,6772109146080038786,11869883067134585311,14440253779425746843,6225465254691112646,10053980907446115830,17938573947820212454,5448348862966662045,887425783545898170,16078868777864870367,16099361791921275654,7620343747598271289,16129631837465274013,6971789942007054121,11271503391594749085,4170065389747462342,17814515457808637429,6225465254691111837,13891047858680077814,13262722992938946144,9608571396637086900,7531825035368610271,2055999031574735327,11383756115338094637,2243]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_105 : List (List Nat) := [[w96,w58,w4,w2,w20],[w58,w4,w2,w112,w20,w57],[w58,w4,w2,w20,w57,w123],[w124,w58,w4,w2,w20,w57],[w239,w58,w4,w2,w20,w57],[w306,w4,w2,w112,w20,w57],[w306,w4,w2,w20,w57,w123],[w124,w306,w4,w2,w20,w57],[w239,w306,w4,w2,w20,w57],[w302,w3,w4,w2,w20],[w3,w4,w2,w20,w206,w57],[w3,w2,w20,w187,w57],[w3,w4,w20,w188,w401],[w3,w4,w2,w20,w188,w123],[w124,w3,w4,w2,w20,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_105 : LevelN true s16_T 6 s16_d_6_105 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 461 [17422188368157944287,16106811384860824477,16104953491897093945,10045479504465125705,10045262336256237414,13153714626036422283,16134213802064994152,5451788459442043010,6001573755136877752,16736675806088128600,5323086288178247360,11384191439564678325,11382404869337303108,17072113448058776676,7837281459877890181,9748568525765527055,9604957871150505462,9430529089783777368,13291422058289536505,2917074408393769191,11382906915238980234,11383000550593627540,17127711736505362596,4674513443411864096,4674606988124265981,12370012965970841229,15280142361713355297,15280142807201655771,5956610345308801503,10139870828361909555,7714183221032839371,17930129706699877239,13153719748416758941,13216906424645645928,16180141219143707510,195258652286804161,15277911998634974364,1581094665126728,5452253106225089621,17362747887748944863,5408267899606088029,135866514911503546,13022902349040846622,2162204961391660529,12961540847609950648,16537694711017261988,1557672536944451056,14725861488149023488,7976536706196234308,16933638772359932491,4268005554779430384,246431748]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_106 : List (List Nat) := [[w3,w4,w2,w20,w188,w206],[w3,w4,w2,w20,w206],[w944,w3,w4,w2,w20,w188],[w3,w2,w20,w188,w187],[w213,w3,w2,w20,w188],[w3,w4,w2,w20,w188,w195],[w27,w223,w3,w4,w20,w57],[w106,w27,w3,w32,w4,w20,w57],[w106,w3,w32,w4,w20,w57],[w106,w27,w33,w3,w4,w20,w57],[w106,w300,w3,w4,w20,w57],[w106,w3,w4,w112,w20,w401],[w106,w3,w4,w430,w20,w57],[w106,w3,w4,w2,w20,w113,w57],[w106,w3,w4,w20,w72,w57],[w106,w3,w4,w2,w112,w20,w123],[w106,w164,w3,w4,w2,w20,w57],[w106,w74,w3,w4,w20,w57],[w106,w3,w199,w4,w2,w20,w57],[w124,w106,w239,w3,w4,w2,w20],[w106,w3,w84,w4,w2,w20,w57],[w106,w3,w4,w772,w20,w57],[w27,w3,w945,w2,w20,w57],[w27,w3,w4,w2,w20,w946]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_106 : LevelN true s16_T 6 s16_d_6_106 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 477 [15867762518848833024,867589048926313968,11380609859268427872,5617685140044635989,14329440291849759654,87221430602641005,11303081635123086862,14270887725381754076,16106453328050719840,5452252765036083545,18045350541843125861,17634588383393090566,10799437627722620857,5412940686978576389,2164625741669508282,12703259151250352647,10799592832130466276,136428366015098886,17772978698511310718,14757351199015486877,12817502928157590784,13716240007044240734,2184730822372014756,16841727156098227995,17547958320616813361,6475924593397339533,9453593234441877950,13324838861040917262,9807579681412288142,9346645840753617375,9908080705807063822,9346927317837323768,7106110138189781658,4124717521759875451,3957263973077036536,16084750422458408440,689245059257502025,10039331929507519624,9803088141006669535,305018398092943189,5905684995060689375,16091741759187986911,3580852894789758290,822869780413533388,16088720427721214987,5179117107544763730,1925616357377220092,16079431718768089567,16135101595378433618,17819018609857261593,1971655425880999069,9796701333568363317,9800027067313468699,1982117831503256320,8723095494755227953,8584304107469353911,13372088567869279122,144]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_107 : List (List Nat) := [[w27,w3,w4,w2,w947,w20],[w24,w32,w4,w2,w20,w57],[w3,w32,w4,w571,w2,w20,w57],[w3,w32,w4,w2,w20,w57,w753],[w3,w32,w4,w2,w755,w20,w57],[w3,w32,w4,w948,w2,w20,w57],[w3,w32,w4,w2,w20,w57,w949],[w908,w3,w32,w4,w2,w20,w57],[w3,w32,w4,w2,w112,w20,w57],[w3,w32,w4,w2,w20,w57,w123],[w124,w3,w32,w4,w2,w20,w57],[w239,w3,w32,w4,w2,w20,w57],[w23,w33,w4,w2,w20,w57],[w23,w3,w4,w571,w2,w20,w57],[w33,w3,w4,w2,w20,w57,w753],[w33,w3,w4,w2,w755,w20,w57],[w27,w3,w4,w2,w20,w950],[w27,w307,w3,w4,w2,w20,w57],[w27,w307,w3,w4,w2,w20],[w793,w3,w4,w571,w2,w20,w57],[w3,w4,w571,w2,w755,w20,w57],[w27,w286,w3,w4,w2,w20,w57],[w27,w3,w4,w951,w2,w20,w57],[w286,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_107 : LevelN true s16_T 6 s16_d_6_107 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 241 [10642018643665361201,7628879587540416912,17518610385044442774,3868921156736874141,4698292437099506143,16094505210338029571,12695721788236380265,4157751090771674425,12913398240434088415,11381602318772449353,16078612301524023654,2206504450407744293,1418698759094430175,12989338120157795121,5665250408652825395,4415743151749848832,16385840520928244496,14318265650233959265,4251480810977538739,10229019911198020793,6576575031209692079,13092723560176335367,6599380600440135157,8414820540552055131,11749117155551]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_108 : List (List Nat) := [[w27,w3,w4,w2,w20,w952],[w27,w3,w4,w2,w512,w20],[w27,w3,w531,w2,w20,w57],[w27,w3,w4,w20,w72,w57],[w27,w3,w4,w241,w2,w57],[w793,w3,w4,w2,w20,w753],[w3,w953,w4,w2,w20,w57],[w3,w531,w2,w20,w57],[w27,w422,w3,w4,w2,w20,w57],[w27,w3,w954,w4,w2,w20,w753],[w27,w3,w4,w263,w20,w57],[w27,w3,w4,w2,w430,w57],[w955,w3,w4,w2,w755,w20],[w3,w4,w2,w956,w20,w57],[w3,w4,w2,w755,w20,w401],[w124,w3,w4,w2,w755,w20],[w431,w27,w3,w4,w2,w57],[w27,w3,w71,w2,w20,w57],[w27,w3,w4,w2,w20,w195,w57],[w27,w3,w4,w2,w195,w57],[w27,w334,w3,w4,w2,w112,w20],[w27,w3,w4,w2,w20,w113,w57],[w27,w3,w2,w20,w121,w57],[w27,w164,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_108 : LevelN true s16_T 6 s16_d_6_108 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 416 [12208037093245073721,12225482105937308252,8577837950486942618,3144519257315031712,12223667101288274475,13045127984750760858,3501931596151981456,52161222548346259,13373079783380037785,11381635199613507254,16154580136086221798,10451459548063643056,16869968533412579601,12745310130445541265,16859610042353976802,4853972880178405121,6145013464650134451,5815716367983089076,4126587285188688185,10399057388783622547,16155425504079624459,12694340216443241392,4254006709111294803,829518864869884129,17770634104502812757,4255349214949728153,13296122227226554480,3509160849464560432,7711487173117260474,5407498971961335915,8781826550590316026,14218761259692282801,11382012008255734716,395737029915940119,3107107141252145043,1548659586904033835,15827511629416344218,947]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_109 : List (List Nat) := [[w27,w3,w199,w4,w2,w20,w57],[w3,w4,w2,w957,w20,w57],[w587,w3,w4,w2,w20,w57],[w372,w3,w4,w2,w374,w20],[w958,w3,w4,w2,w20,w835,w57],[w541,w3,w4,w2,w20,w835,w57],[w541,w3,w4,w2,w20,w57],[w863,w3,w505,w4,w2,w20,w57],[w3,w505,w4,w2,w20,w57],[w863,w959,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w748,w57],[w960,w3,w4,w2,w20,w57],[w300,w3,w4,w2,w112,w20],[w572,w3,w4,w2,w112,w20],[w3,w4,w2,w112,w20,w113,w401],[w3,w4,w2,w20,w113,w401],[w777,w3,w4,w2,w112,w20,w401],[w3,w2,w112,w20,w121,w401],[w162,w3,w2,w112,w20,w401],[w3,w4,w112,w20,w72,w401],[w294,w3,w4,w112,w20,w401],[w756,w3,w4,w2,w112,w20],[w431,w3,w4,w2,w112,w20],[w3,w4,w2,w430,w20,w264,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_109 : LevelN true s16_T 6 s16_d_6_109 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 448 [3728815424159723753,12878372281005789521,7355949501341457301,1589302347658530969,267490380040842075,7464117210270010902,28734662885033478,18110016098950274550,12877394301022351419,306268213791643058,16109180096402635579,12950542290993935382,13094784223723518355,365166550716887730,4698102929665142852,1202790246054048577,3751842372495816715,10474012823591862548,3537934374405249291,2197764814188787982,16105850691335125471,17933205651104629881,7743570141734716555,7743578393213365111,8781878830307008392,10925161473394580982,13510800744924215775,11383890918643038687,23932648677760855,8781944006115310404,8099616136892824460,12712269801169395720,16099078969558071046,1966670816379340665,7770853364898401800,584061133687070200,13266451793006919739,16072793032204222593,12703423785159649657,9347251263630744324,1011755065490399351,1043110017783165035,6070860510130373040,9940815586910658372,11384952383863342142,234493523217997576]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_110 : List (List Nat) := [[w3,w4,w2,w20,w264,w57],[w759,w3,w4,w2,w430,w20,w57],[w3,w2,w430,w20,w265,w57],[w3,w2,w20,w265,w57],[w758,w3,w2,w430,w20,w57],[w3,w4,w430,w20,w72,w57],[w3,w103,w4,w2,w20,w57],[w319,w3,w4,w2,w20,w57],[w3,w86,w4,w2,w20,w397,w57],[w740,w3,w4,w2,w20,w57],[w135,w3,w86,w4,w2,w20,w57],[w319,w86,w4,w2,w20,w57],[w86,w4,w2,w20,w397,w57],[w740,w86,w4,w2,w20,w57],[w135,w86,w4,w2,w20,w57],[w3,w4,w2,w20,w553,w397,w57],[w961,w3,w4,w2,w20,w553,w57],[w644,w3,w4,w2,w20,w57],[w3,w4,w2,w554,w20,w645,w57],[w3,w4,w2,w20,w645,w57],[w962,w3,w4,w2,w554,w20,w57],[w3,w207,w4,w71,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_110 : LevelN true s16_T 6 s16_d_6_110 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 483 [17889843614877389715,711334936717251965,5454997489915960816,10485563810260201793,18408990774886260617,11000178381506029725,16623043002090359263,17950968468441036209,13195031902775359821,711474619029613430,8206317090109066913,7722396492441807723,10668457497915683435,16828145012612315243,16109629530904258224,16110441850935521673,684689983983502217,16127986168863756473,6331809844975842835,6175194532629962631,1945911397849565963,10440910856731603172,1825565030379918769,1036137171563141390,13482400242294218985,1589302398371128399,1852757448875256667,10116803361506725446,16076536915982785420,11982783404970514913,7877885803801916942,4465425564619728214,12746905612620719798,4970761097202852273,4276646176153188939,13143830856570876853,16458012748082887332,17753665709257128032,13380679140263739549,13125142133995780772,8052357263213810099,1016579992348374555,5617285725630962683,12876554093760459101,18087652463730035541,11383298135839087611,13427446808793160560,13086176965939278517,306267957210319696,9934719301234586779,12766380354930690820,1717]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_111 : List (List Nat) := [[w3,w207,w71,w2,w20,w57],[w3,w207,w243,w2,w20,w57],[w3,w207,w4,w2,w20,w195,w57],[w3,w207,w4,w241,w2,w20,w57],[w124,w334,w3,w207,w4,w2,w20],[w3,w207,w4,w646,w2,w20,w57],[w3,w963,w4,w2,w20,w57],[w3,w207,w4,w2,w20,w368,w57],[w749,w3,w4,w2,w20,w57],[w390,w3,w207,w4,w2,w20,w57],[w3,w207,w4,w2,w112,w20],[w124,w3,w207,w4,w2,w20],[w311,w3,w71,w2,w20,w57],[w311,w3,w4,w2,w20,w195,w57],[w311,w3,w4,w241,w2,w20,w57],[w334,w3,w4,w2,w20,w750,w57],[w334,w761,w3,w4,w2,w20,w57],[w124,w334,w311,w3,w4,w2,w20],[w3,w4,w71,w2,w20,w195,w57],[w3,w4,w71,w241,w2,w20,w57],[w334,w491,w3,w4,w2,w20,w57],[w334,w3,w4,w258,w2,w20,w57],[w257,w334,w3,w4,w2,w20,w57],[w3,w71,w2,w20,w195,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_111 : LevelN true s16_T 6 s16_d_6_111 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 380 [16154424006737261312,3798622781838142256,505262520541680863,810577592265409310,7720774660415041547,1050991547939500651,4001974935825157667,1060906472663714271,4148814782562688781,13303064344381149211,9934774330553305567,6569409730044272119,3140613372793327639,1843591523643799822,9934722014056614289,879395967768821240,6569392151560523011,220134360409485489,11384688502544135139,1961833849584389528,9934783813909667584,5615989560170542863,15046533081190752090,17357103422688042480,12948377132577139101,1047614036007733107,5434565742575137968,8084042273869372915,216367076130894304,11087714526963556142,11087599411963989272,11140180967263432969,17454155492377882651,5616143812001757597,11383141211238872327,14528036294767800905,13021764555877490164,13806312327151269042,5416505899822199476,765041476062894891,18178953574448037995,743339315646495787,363395093915611211,17460701131159133003,3788898586626881949,3070874822183594463,12732437776345311711,5376721675506594992,482288202464]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_112 : List (List Nat) := [[w3,w71,w241,w2,w20,w57],[w334,w491,w3,w71,w2,w20,w57],[w334,w3,w258,w71,w2,w20,w57],[w257,w334,w3,w71,w2,w20,w57],[w124,w334,w3,w71,w2,w20],[w491,w3,w4,w2,w20,w57],[w3,w4,w258,w2,w20,w57],[w257,w3,w4,w2,w20,w57],[w3,w4,w71,w2,w112,w20],[w590,w3,w71,w2,w20,w57],[w491,w3,w71,w2,w20,w57],[w3,w258,w71,w2,w20,w57],[w257,w3,w71,w2,w20,w57],[w3,w71,w2,w112,w20],[w124,w3,w71,w2,w20],[w3,w243,w2,w20,w195,w57],[w3,w243,w241,w2,w20,w57],[w124,w334,w3,w243,w2,w20],[w3,w4,w241,w2,w20,w195,w57],[w334,w181,w3,w4,w2,w20,w57],[w124,w334,w3,w4,w2,w20,w195],[w606,w3,w4,w2,w20,w195,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_112 : LevelN true s16_T 6 s16_d_6_112 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 498 [1648274986178878963,17773982784418433799,5705502960730733213,17356979547979581194,16093786942675419300,16089971482435765657,11580630267787606608,11381248127144345552,13230060511479586618,11087587996831974580,5693862604258175750,13092823946497274554,16110983013443739125,3484478832949197737,13473768042915434027,12240528471217914546,12694246289750063389,12441575688290611349,411428640431758250,3124116694690864625,6605192250514075872,1128678434389633835,11727188571903287083,8122769083167035615,16125875101898340175,17429061741124125113,13393546980504172404,11867744966068080128,268491061765027002,17523755395695998647,3110708309292169821,7754629404800889523,17850543902398499754,3479992822296189261,17819158197858930219,16112645757554263677,1899942604954630841,17632362997606678007,13424011043252394909,11381355678567957170,909150429703515083,11867755474574742751,16090084622107587770,9076894676672315849,17806718130198293286,13393554983479618717,17296234064245874570,10727461328733093021,8347287381828652538,516961745644680160,2144015472261182,8554436536066602679,17430916307791296363,16116480868548819808,13165892937866673044,17454651380652260982,727013978746841421,833436111812491535,5827376903667534603,14546395928121519628,18344814019147145222,17508407600418435437,810090165769125679,14546499931401289739,33950651401942713,16956060061156444011,11382999651493474784,16086959702401474457,13171304096792382742,13591293096189882369,16076946729667469260,24614]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_113 : List (List Nat) := [[w3,w4,w2,w20,w195,w368,w57],[w767,w3,w4,w2,w20,w195,w57],[w181,w3,w4,w2,w20,w195,w57],[w181,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w195,w964,w57],[w965,w3,w4,w2,w20,w195,w57],[w74,w3,w4,w2,w20,w195,w57],[w3,w4,w2,w112,w20,w195],[w124,w3,w4,w2,w20,w195],[w334,w3,w4,w2,w369,w20,w57],[w124,w334,w3,w4,w241,w2,w20],[w3,w4,w241,w2,w369,w20,w57],[w3,w4,w2,w369,w20,w57],[w966,w3,w4,w241,w2,w20,w57],[w3,w4,w241,w2,w967,w20,w57],[w3,w4,w241,w2,w263,w20,w57],[w334,w3,w4,w2,w20,w113],[w334,w760,w3,w4,w2,w20],[w334,w3,w199,w4,w2,w20],[w3,w4,w2,w20,w113,w121,w57],[w3,w2,w20,w113,w121,w57],[w162,w3,w2,w20,w113,w57],[w3,w4,w2,w20,w113,w72,w57],[w3,w4,w20,w113,w72,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_113 : LevelN true s16_T 6 s16_d_6_113 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 375 [1435465457036216799,11384730878660469983,102960326398152057,2801200064203382763,4201294170402692594,5814346522106223501,15699337262592364545,6193251989885677632,17367532773375153119,6770813661522694765,15699526989182001031,18355760281337830900,17489094393139558813,5534013594998110864,4439974896122386911,1701790055007287040,9339893717358522436,5617429158794223360,307286800278871914,6529651673056976368,13044480541256567263,11437541089198601216,12760069326811293977,1225178158881682101,3141559927260070912,69979448536287579,18136242250373511647,17294045606200765853,2181237595019659581,5244968892208155103,16518016639138651908,1845895965965852145,18197321895117894367,16125593597895490973,5317026527783647657,13219271181712858612,11381535103206159283,11382760122441659853,13442667329267085549,689186444007356080,3953880002339905008,2206194455843311119,16103583257446480351,7921949577698935529,13236284423636283635,1011498451346355639,16090054346648117371,17468098119049540585,612490522048614045,1204722219847745720,5106809848470747957,12168511428628319744,13260261822817564940,1010424816671424688,555487]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_114 : List (List Nat) := [[w294,w3,w4,w2,w20,w113,w57],[w294,w3,w4,w20,w113,w57],[w317,w3,w4,w2,w112,w20,w57],[w239,w3,w4,w2,w20,w113],[w3,w4,w2,w112,w20,w113,w123],[w3,w4,w2,w20,w113,w648,w57],[w649,w3,w4,w2,w20,w113,w57],[w3,w4,w774,w2,w20,w113,w57],[w3,w4,w2,w20,w113,w174,w57],[w775,w3,w4,w2,w20,w113,w57],[w317,w3,w4,w2,w20,w113,w57],[w317,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w113,w123],[w147,w3,w4,w2,w20,w113],[w3,w4,w2,w776,w112,w20,w57],[w777,w3,w2,w20,w121,w57],[w777,w3,w4,w20,w72,w57],[w777,w294,w3,w4,w20,w57],[w777,w3,w4,w2,w112,w20,w123],[w650,w3,w4,w2,w112,w20,w57],[w3,w4,w2,w20,w121,w72,w57],[w3,w4,w20,w121,w72,w57],[w779,w3,w4,w2,w112,w20,w57],[w650,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_114 : LevelN true s16_T 6 s16_d_6_114 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 432 [844342514402388447,11382823728677314384,17698757278013808791,682822019245771565,11867231396469727385,16098569389456882251,1012940567995222761,11382992112749053623,17329462073304407838,16041241386017603229,4618358658159255024,16852468284937994393,12582483318765690354,17122107413827221983,17328573401684797407,16071013579890831261,16071008101623575911,18005222526477030649,17346517390484811956,6889932938189434525,9077013525006622198,6561745988415851382,795830205746653963,3508316264759071001,13287834970245783027,16121684902356159984,18005316060755769337,13527406200741559225,11380824535805458911,11380842128011288510,4463483962389364975,9348213817059172345,10403514566150430200,12087654663757778191,5560585905489211243,783480757749745584,8041954747942468352,16166800073958308155,24317958851606929,16935233798458288715,5453865786887004640,219232863331093215,5290346061666454239,783480286878735856,3128642107028523173,14611184808111079608,4346164900611670979,624940968913419408,16177124168730659102,839092241565047715,6591877884387963578,6172870131796979189,3133104243676132793,34668888632830478]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_115 : List (List Nat) := [[w770,w3,w2,w112,w20,w121,w57],[w650,w3,w2,w112,w20,w121,w57],[w3,w2,w20,w121,w72,w57],[w3,w20,w121,w72,w57],[w294,w3,w20,w121,w57],[w779,w3,w2,w112,w20,w121,w57],[w3,w2,w112,w20,w121,w123],[w770,w3,w2,w20,w121,w57],[w650,w3,w2,w20,w121,w57],[w162,w3,w2,w20,w72,w57],[w162,w3,w20,w72,w57],[w162,w294,w3,w20,w57],[w162,w3,w2,w112,w20,w123],[w294,w3,w4,w20,w72,w57],[w3,w4,w2,w112,w20,w72,w123],[w968,w3,w4,w2,w20,w57],[w3,w4,w112,w20,w72,w174,w57],[w591,w3,w4,w112,w20,w72,w57],[w3,w4,w112,w20,w72,w969,w57],[w3,w4,w112,w20,w72,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_115 : LevelN true s16_T 6 s16_d_6_115 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 434 [17852226999838749904,13029064401769627821,783360931692891398,17416228483039800816,16107039073638052413,9496007629923222342,3137438456461593311,6771624794860301163,783411090740345168,17296303814592880522,16112411878837208173,16179959875546683913,12271738398347148965,6083782562668742111,17325466130963144928,209944757646569645,12749881821469126135,13218065021750242054,3133263669247255218,16337546553230584688,1273949332935767984,13360858008618380794,16336731371469472439,14446187696246742896,16105061957783751370,16105535470330565810,12961527680623773254,14492209895852913846,16189315356597721802,3579790584185151376,16109622657769539613,5404493599381953545,17946286719211188448,16178176639140485709,7740287741312740850,17295259490861771231,439909565378457651,16105717180656955499,11650235578962540570,580411850452927432,668467363664754222,12535089584597678667,12803153202325348529,12534874208068099867,3556483795950177249,806237831877964000,783494635149537459,8876023887749557756,12461932890681847289,15036947972413658079,125635557278860829,12682183688394762719,12732148870274002417,228240038195015153]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_116 : List (List Nat) := [[w970,w3,w4,w20,w72,w57],[w3,w4,w20,w72,w174,w57],[w591,w3,w4,w20,w72,w57],[w968,w3,w4,w20,w72,w57],[w3,w4,w20,w72,w969,w57],[w971,w3,w4,w20,w72,w57],[w3,w55,w4,w2,w112,w20,w57],[w55,w4,w2,w112,w20,w57],[w322,w4,w2,w112,w20,w57],[w294,w3,w4,w2,w112,w20,w123],[w294,w3,w55,w4,w112,w20,w57],[w294,w55,w4,w112,w20,w57],[w294,w322,w3,w4,w112,w20,w57],[w294,w322,w4,w112,w20,w57],[w294,w3,w4,w785,w112,w20,w57],[w294,w3,w4,w112,w20,w123],[w3,w84,w4,w2,w112,w20],[w3,w4,w771,w2,w112,w20],[w3,w4,w2,w772,w112,w20],[w164,w3,w4,w2,w112,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_116 : LevelN true s16_T 6 s16_d_6_116 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 505 [10606814590409050891,795782549506371635,3522012246747349475,13885119265826202379,13381652379632447674,3310348667072853440,12901409614935559145,12397014780281602224,49743053017971116,6769754712303221515,9077020651290299274,4123107078939937718,3678087066172797848,13898965017685099320,13378518291211078339,4254495032038973328,16109570152184078128,9999047288183949672,12288083935799819293,7924196699020010463,11550905732047112372,17767331616769367883,9416454159412388525,9965237468570135263,12535916364135367866,17014193714819859857,1733458208978821000,9414953724817408379,6366430570525260706,1048259952829468291,15181059035915561695,18314696144693621567,17762669652617458349,3310299962143051421,5449386306150401675,16107145705201839608,4242215927591860506,12534708393198090338,4441877767585577043,16072931707548396680,17344784895383121978,7631876647419249213,265140956923457016,17909156413516036831,7726733758054765485,13279893351659974136,10176692087173954980,5449438715929353998,16128425963605131696,12582492462747683610,16069458101546119600,5395060604145873946,16114510559342173696,8192522766673447913,4901064401029558711,16041243851153847008,2180823157421080800,8579051486350586080,8594058868244460512,17385547931556465375,16077742867289673901,16117026229125647609,11385075529143942179,13033158240358817679,5885639610694917618,75813385939679]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_117 : List (List Nat) := [[w545,w3,w4,w2,w112,w20],[w74,w3,w4,w2,w112,w20],[w305,w3,w4,w2,w112,w20],[w305,w3,w4,w2,w20],[w462,w164,w3,w4,w2,w20,w57],[w164,w3,w4,w2,w788,w20,w57],[w3,w4,w2,w788,w20,w57],[w429,w164,w3,w4,w2,w20,w57],[w164,w441,w3,w4,w2,w20,w57],[w147,w164,w3,w4,w2,w20,w57],[w3,w751,w4,w2,w20,w57],[w309,w3,w199,w4,w2,w20,w57],[w3,w199,w4,w2,w381,w20,w57],[w303,w3,w199,w4,w2,w20,w57],[w303,w3,w4,w2,w20,w57],[w791,w3,w199,w4,w2,w20,w57],[w90,w3,w199,w4,w2,w20,w57],[w239,w3,w199,w4,w2,w20],[w972,w3,w4,w2,w20,w57],[w239,w305,w3,w4,w2,w20],[w124,w3,w84,w4,w2,w20],[w124,w3,w4,w2,w772,w20],[w239,w166,w3,w4,w2,w20,w57],[w651,w3,w84,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_117 : LevelN true s16_T 6 s16_d_6_117 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 421 [11380604416499664747,12535408285140246431,13487706160966679826,63523172617503863,6771999729405260847,7038562214813068276,17517278390308838111,13218621117939590813,17364155046121549297,481914705326125229,12533748307958635231,4899998716471729954,5395159169046563551,16099092594877767160,12818400833510160714,4466641602130392950,6769953537410719714,10910945052389194112,17559738591346956767,12533763108136924333,12948891520109710260,1004499753160084301,12757302650298129253,5395052917181952384,4268368868663972787,12987051760999009038,13033165606727921149,12901459093154934790,4846213715646067504,292159224685319444,12974119207630921523,16073627114295476403,16085465670853483850,4877595068419063114,4488645217959521093,12876554057562315231,811786035130314933,17344260834820557585,12732720037824783629,5395119793896374451,12537822211063528302,17415449453109042949,1953320831046063533,8194703543902624479,8583378315283639799,792801842340803295,6418827228731890443,12701332971619370389,4733312923910281985,12533994832196923828,8407642031032819477,3737719607211858715,12534718102034821554,8528374288878549829,798574214024245255,13094220776088461083,6548077395699031809,7]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_118 : List (List Nat) := [[w442,w3,w84,w4,w2,w20,w57],[w166,w3,w84,w4,w2,w20,w57],[w166,w3,w4,w2,w20,w57],[w90,w3,w84,w4,w2,w20],[w239,w3,w4,w2,w973,w20,w57],[w239,w787,w3,w4,w2,w20,w57],[w239,w974,w3,w4,w2,w20,w57],[w787,w3,w4,w2,w20,w57],[w792,w3,w4,w2,w20,w57],[w239,w3,w4,w2,w975,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_118 : LevelN true s16_T 6 s16_d_6_118 := levelStep_fast (nl := 2554) (nx := s16_x_5) (decHints s16_P 169 [1982079574081584304,125177590092712805,17517608191451644639,1020922226268018093,1206596411175164683,17878781103365296304,12732165948388927101,13735398575090561968,7650406654863839,16072814027028546271,800263688470771546,12784328123686587222,11559486957741519285,410586986062067125,413413853945812400,14659693643127872347,12733686801100878522,9462344385274492336,16107139669576144133,10095810327215191642]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_6 : List (List Nat) := ((((((s16_d_6_0 ++ (s16_d_6_1 ++ s16_d_6_2)) ++ ((s16_d_6_3 ++ s16_d_6_4) ++ (s16_d_6_5 ++ s16_d_6_6))) ++ ((s16_d_6_7 ++ (s16_d_6_8 ++ s16_d_6_9)) ++ ((s16_d_6_10 ++ s16_d_6_11) ++ (s16_d_6_12 ++ s16_d_6_13)))) ++ (((s16_d_6_14 ++ (s16_d_6_15 ++ s16_d_6_16)) ++ ((s16_d_6_17 ++ s16_d_6_18) ++ (s16_d_6_19 ++ s16_d_6_20))) ++ (((s16_d_6_21 ++ s16_d_6_22) ++ (s16_d_6_23 ++ s16_d_6_24)) ++ ((s16_d_6_25 ++ s16_d_6_26) ++ (s16_d_6_27 ++ s16_d_6_28))))) ++ ((((s16_d_6_29 ++ (s16_d_6_30 ++ s16_d_6_31)) ++ ((s16_d_6_32 ++ s16_d_6_33) ++ (s16_d_6_34 ++ s16_d_6_35))) ++ (((s16_d_6_36 ++ s16_d_6_37) ++ (s16_d_6_38 ++ s16_d_6_39)) ++ ((s16_d_6_40 ++ s16_d_6_41) ++ (s16_d_6_42 ++ s16_d_6_43)))) ++ (((s16_d_6_44 ++ (s16_d_6_45 ++ s16_d_6_46)) ++ ((s16_d_6_47 ++ s16_d_6_48) ++ (s16_d_6_49 ++ s16_d_6_50))) ++ (((s16_d_6_51 ++ s16_d_6_52) ++ (s16_d_6_53 ++ s16_d_6_54)) ++ ((s16_d_6_55 ++ s16_d_6_56) ++ (s16_d_6_57 ++ s16_d_6_58)))))) ++ (((((s16_d_6_59 ++ (s16_d_6_60 ++ s16_d_6_61)) ++ ((s16_d_6_62 ++ s16_d_6_63) ++ (s16_d_6_64 ++ s16_d_6_65))) ++ (((s16_d_6_66 ++ s16_d_6_67) ++ (s16_d_6_68 ++ s16_d_6_69)) ++ ((s16_d_6_70 ++ s16_d_6_71) ++ (s16_d_6_72 ++ s16_d_6_73)))) ++ (((s16_d_6_74 ++ (s16_d_6_75 ++ s16_d_6_76)) ++ ((s16_d_6_77 ++ s16_d_6_78) ++ (s16_d_6_79 ++ s16_d_6_80))) ++ (((s16_d_6_81 ++ s16_d_6_82) ++ (s16_d_6_83 ++ s16_d_6_84)) ++ ((s16_d_6_85 ++ s16_d_6_86) ++ (s16_d_6_87 ++ s16_d_6_88))))) ++ ((((s16_d_6_89 ++ (s16_d_6_90 ++ s16_d_6_91)) ++ ((s16_d_6_92 ++ s16_d_6_93) ++ (s16_d_6_94 ++ s16_d_6_95))) ++ (((s16_d_6_96 ++ s16_d_6_97) ++ (s16_d_6_98 ++ s16_d_6_99)) ++ ((s16_d_6_100 ++ s16_d_6_101) ++ (s16_d_6_102 ++ s16_d_6_103)))) ++ (((s16_d_6_104 ++ (s16_d_6_105 ++ s16_d_6_106)) ++ ((s16_d_6_107 ++ s16_d_6_108) ++ (s16_d_6_109 ++ s16_d_6_110))) ++ (((s16_d_6_111 ++ s16_d_6_112) ++ (s16_d_6_113 ++ s16_d_6_114)) ++ ((s16_d_6_115 ++ s16_d_6_116) ++ (s16_d_6_117 ++ s16_d_6_118)))))))
set_option maxRecDepth 16384 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_0 (LevelN_append s16_l_6_1 s16_l_6_2)) (LevelN_append (LevelN_append s16_l_6_3 s16_l_6_4) (LevelN_append s16_l_6_5 s16_l_6_6))) (LevelN_append (LevelN_append s16_l_6_7 (LevelN_append s16_l_6_8 s16_l_6_9)) (LevelN_append (LevelN_append s16_l_6_10 s16_l_6_11) (LevelN_append s16_l_6_12 s16_l_6_13)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_14 (LevelN_append s16_l_6_15 s16_l_6_16)) (LevelN_append (LevelN_append s16_l_6_17 s16_l_6_18) (LevelN_append s16_l_6_19 s16_l_6_20))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_21 s16_l_6_22) (LevelN_append s16_l_6_23 s16_l_6_24)) (LevelN_append (LevelN_append s16_l_6_25 s16_l_6_26) (LevelN_append s16_l_6_27 s16_l_6_28))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_29 (LevelN_append s16_l_6_30 s16_l_6_31)) (LevelN_append (LevelN_append s16_l_6_32 s16_l_6_33) (LevelN_append s16_l_6_34 s16_l_6_35))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_36 s16_l_6_37) (LevelN_append s16_l_6_38 s16_l_6_39)) (LevelN_append (LevelN_append s16_l_6_40 s16_l_6_41) (LevelN_append s16_l_6_42 s16_l_6_43)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_44 (LevelN_append s16_l_6_45 s16_l_6_46)) (LevelN_append (LevelN_append s16_l_6_47 s16_l_6_48) (LevelN_append s16_l_6_49 s16_l_6_50))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_51 s16_l_6_52) (LevelN_append s16_l_6_53 s16_l_6_54)) (LevelN_append (LevelN_append s16_l_6_55 s16_l_6_56) (LevelN_append s16_l_6_57 s16_l_6_58)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_59 (LevelN_append s16_l_6_60 s16_l_6_61)) (LevelN_append (LevelN_append s16_l_6_62 s16_l_6_63) (LevelN_append s16_l_6_64 s16_l_6_65))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_66 s16_l_6_67) (LevelN_append s16_l_6_68 s16_l_6_69)) (LevelN_append (LevelN_append s16_l_6_70 s16_l_6_71) (LevelN_append s16_l_6_72 s16_l_6_73)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_74 (LevelN_append s16_l_6_75 s16_l_6_76)) (LevelN_append (LevelN_append s16_l_6_77 s16_l_6_78) (LevelN_append s16_l_6_79 s16_l_6_80))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_81 s16_l_6_82) (LevelN_append s16_l_6_83 s16_l_6_84)) (LevelN_append (LevelN_append s16_l_6_85 s16_l_6_86) (LevelN_append s16_l_6_87 s16_l_6_88))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_6_89 (LevelN_append s16_l_6_90 s16_l_6_91)) (LevelN_append (LevelN_append s16_l_6_92 s16_l_6_93) (LevelN_append s16_l_6_94 s16_l_6_95))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_96 s16_l_6_97) (LevelN_append s16_l_6_98 s16_l_6_99)) (LevelN_append (LevelN_append s16_l_6_100 s16_l_6_101) (LevelN_append s16_l_6_102 s16_l_6_103)))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_104 (LevelN_append s16_l_6_105 s16_l_6_106)) (LevelN_append (LevelN_append s16_l_6_107 s16_l_6_108) (LevelN_append s16_l_6_109 s16_l_6_110))) (LevelN_append (LevelN_append (LevelN_append s16_l_6_111 s16_l_6_112) (LevelN_append s16_l_6_113 s16_l_6_114)) (LevelN_append (LevelN_append s16_l_6_115 s16_l_6_116) (LevelN_append s16_l_6_117 s16_l_6_118)))))))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 2709 = s16_d_6.length := by decide +kernel
def s16_d_7_0 : List (List Nat) := [[w16,w3,w1,w2,w20,w57],[w3,w1,w2,w20,w38,w57],[w3,w4,w2,w382,w20,w57],[w3,w4,w2,w20,w838,w57],[w808,w3,w4,w2,w20,w57],[w411,w3,w4,w2,w20,w57],[w3,w4,w1,w2,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 284 [16297156102425063954,3149408888724762896,9089020648970148686,13449069274139255339,1648896198087166884,13250200736986435810,2500098891347730722,12820092462025533966,2502279687181332709,13250200479429962734,13424004235841912740,63820392462800626,13538416896940094507,13054561625496608290,12819230407453790434,2462096991462894338,16307783539927200299,18311683650378990256,2315386077124373254,8002339145739731458,137942522003394062,1885898062009927518,3215921147138982188,5961124727347686491,3038982817081081770,13414851864661504556,12254096281969599170,13164161672172259855,29174]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1 : List (List Nat) := [[w27,w3,w4,w1,w2,w20,w57],[w334,w3,w4,w1,w2,w20,w57],[w3,w4,w1,w2,w112,w20,w57],[w239,w3,w4,w1,w2,w20,w57],[w3,w4,w2,w5,w20,w57],[w3,w4,w5,w20,w57],[w3,w4,w796,w20,w57],[w3,w4,w2,w20,w343,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 371 [13024659412375356609,3110758856140166581,13267405815604519500,5480400967322695350,11874467926314773068,13953482120356936268,13096398321438367695,3440797405899530757,1006307405641787058,14343485033976384470,12667214368194965167,15501946594215527488,13221187180294796980,15398571472779007863,2845000043410404788,10377052733348195104,16089954578580142007,16498019482083393376,8376531939807953402,6565329826334815927,12694287743842986795,5436391754236566274,16624875071034321771,14661692302279822192,7729285560477118903,11391205314455803575,1015529121702590178,791125783746685515,16894987897260190283,5335242794706017008,13190470988889786954,18070427399893290977,17830647211327411981,6797587832407843111,13754318777417302239,16310786768798158357,10518781512361321904,9286240028495765338,1004550321675584246,1100926724292442008,7]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2 : List (List Nat) := [[w3,w4,w798,w2,w20,w57],[w3,w4,w2,w20,w800],[w3,w4,w801,w2,w20,w57],[w3,w4,w801,w2,w20],[w13,w3,w4,w2,w20,w45,w57],[w27,w13,w3,w4,w2,w20,w57],[w334,w13,w3,w4,w2,w20,w57],[w13,w3,w4,w2,w112,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 381 [2310312915058930401,18023224143921603163,8111230708091844962,8834646357953328244,71514123791830522,1007145014492284386,1562996852429022249,1144577371625619710,1010792056240932096,8133583365622861335,2310312525867180192,18030154994033914014,6272945445430578010,17874217614762988970,16085197682360689057,12657957250392565648,3544793925213173747,13423870784877341198,13299375214109604404,12220814432063338166,3124111867176906975,17777593715064527659,791126835383216397,16085638074934646186,12944670993451491984,16114742627570856756,11939380222795320208,1005330441201454635,18061028927727989705,1007172417919547149,5420727567565234185,13166088768159697719,17903834894851579510,1008684130902284301,10923496250702655754,1636169419211203696,12877809331402682747,17671901425333286101,9183863976474913293,3416942903064704693,7]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_3 : List (List Nat) := [[w239,w13,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w354,w57],[w976,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w977],[w805,w3,w4,w2,w20,w57],[w805,w3,w4,w2,w20],[w14,w3,w4,w2,w112,w20,w57],[w14,w3,w4,w2,w20,w57,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_3 : LevelN true s16_T 7 s16_d_7_3 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 317 [1659301176210993424,13092723560161200910,13166118439593751348,17903822804518641270,1028792926760019981,8285699088057806855,1031980778912135019,18326240189407933666,9947878179046744320,8643677554987628463,3325260016962375156,13012054949085177179,6332657410302533889,2184263278779283838,2729496134708773346,1004549412672954971,16237413970622865642,1004549687621066332,2171826835892858891,4475204751140520421,8899646256241266197,1006696360301000555,9266273851002683723,9330069643710202084,8908826673685182587,1045776663542989656,7726834519404153003,13670253476307495799,1202706350403279617,17370343167077757403,12758375841840986893,6006893305299655453,1222996647787565299,284864744]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_4 : List (List Nat) := [[w124,w14,w3,w4,w2,w20,w57],[w239,w14,w3,w4,w2,w20,w57],[w18,w4,w2,w15,w20,w57],[w3,w4,w2,w15,w20,w39,w57],[w30,w3,w4,w2,w15,w20,w57],[w30,w4,w2,w15,w20,w57],[w598,w4,w2,w15,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_4 : LevelN true s16_T 7 s16_d_7_4 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 396 [12342590728479764756,5956610478343854772,7726835397752816947,12360707494340422519,12803978977624763145,1121060702408389562,9259665783981639889,9598106121517445345,1046725684009953499,14627833308589557679,16251468953632420072,5626754129158280538,3895068388124653375,3906364431241625823,6860730705877147446,1851227807579842033,1603149463804764571,1721127183633669902,6755644993458408945,15050863583073187083,1005376799642721008,14996717768283332429,13524253682953460574,12951174809924139963,13438549844612336371,10763551290835144176,4597343571350069077,16203735111977473369,1017727733176865299,1251453092895791231,17371477218726174943,2282777426003987981,15778869328924958575,18437982266889018139,3436524139680239373,17356696721229217712,6809300859448449013,18352084892627439125,2359643139892805626,2431701215278477234,1513736295516414351,16139542025205709582,13403240237578975233,14996419419191647743,2161166932096970975,2386332478801690608,2951088389114499551,16073724070972559839,4103089399572338961,2158175165941163711,7161677113078970065,2316926605214563]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_5 : List (List Nat) := [[w3,w4,w2,w15,w20,w57,w63],[w3,w4,w2,w15,w20,w63],[w46,w3,w4,w2,w15,w20,w57],[w46,w3,w4,w2,w15,w20],[w46,w4,w2,w15,w20,w57],[w46,w4,w2,w15,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_5 : LevelN true s16_T 7 s16_d_7_5 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 390 [12817616110993256673,2009231003074239987,6031786881524298673,16085480494223897867,7224673331400913441,6071051564175262532,17560578529127566164,2158266245569274397,16081809740783018370,18313535977059063264,10085409072877723908,7791754254340972387,2440790614816399839,3775201071395364671,3593656152843220927,17344542900131861427,12994298146087195421,18099887691729514560,3319735727070240714,1648562765320624152,1720953534215568158,12906739715431963633,7224618691889722975,13817321006264484676,15849119137458675484,18243906392768200547,1015915620807040901,16252102970572934674,16320497427866717680,13792909235715969039,2159020770965976638,6352332900584190948,6364239243930574328,12968208874638115899,16241420570659358351,5899473286473167392,12837882231692320551,9286836913743142387,9492833610140606267,5899584364577945739,9489473501242203647,16085525973632704991,4280141451078681697,17441588917260739039,2159633849215213340,6884849471767691222,2161516672458932042,15416420001438158615,8583282989536021282,12745634575314001394,16571200926667709944,2158297237988143583,315144]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_6 : List (List Nat) := [[w3,w4,w2,w15,w249,w20,w57],[w3,w4,w2,w15,w382,w20,w57],[w10,w3,w4,w2,w15,w20,w57],[w10,w3,w4,w2,w20,w57],[w3,w4,w2,w15,w20,w38,w57],[w41,w3,w4,w2,w15,w20,w57],[w3,w4,w2,w15,w20,w57,w256]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_6 : LevelN true s16_T 7 s16_d_7_6 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 442 [5425466602270118485,2370536021501807602,11912788635417257397,2717272910332240466,12862807594210763022,822869258260717040,12745931015451884107,1017970903598910244,13415706648965668667,10329888243929229858,826193976554811577,13419503690925375967,6134150242214695331,10961192530615098146,12847413122106893242,2159284564804198180,16330300925889651319,9358310492222266865,5931903914505893741,1301859542097405362,16338920768138861346,12982543675229281776,16297258364025430530,5450686665629607088,2013754604380102266,17357481122566578465,6561228060322923805,12261646082724539298,10352186037569384674,16102934887486437626,11723637946794535057,13515830010997058347,1890288976698668726,13067942878638154018,13415089822041254818,11664221579752830626,1018252378535300641,12851903994070127071,16112236924971950629,10334472229318620065,2594600209045196333,11678416687977151246,12851907442931900895,4261147013621660197,12806163522435832410,16115572990516272627,11664218256113445537,16787921471723472635,34]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_7 : List (List Nat) := [[w400,w3,w4,w2,w15,w20,w57],[w3,w4,w2,w15,w20,w45,w57],[w3,w4,w15,w20,w45,w57],[w106,w3,w4,w15,w20,w57],[w27,w3,w4,w2,w15,w20,w57],[w3,w4,w2,w15,w20,w57,w401],[w334,w3,w4,w2,w15,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_7 : LevelN true s16_T 7 s16_d_7_7 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 495 [12320192692975440417,13159694492793610325,5417316672039149478,8716732630883574962,2157754882532203298,2158545693744953899,12817223581197782875,12781248672768767320,4255408581512334096,5450680508064887263,815348229361773098,2160234542798688437,854309473614498747,797332765695217841,4275335769477598475,3523270880019561227,10236105517096288479,3533931437049852607,10528839497236296095,16124327001554131955,9358210799689190257,3034848635988503803,12948625867347636780,3178962726968565235,13969968260602642911,12731998239244873909,14102389686189099792,17560582514858152117,16507112357415853085,6173342128701067538,6982069992086721135,135006791908049119,7547753828336131944,5469055850602298047,13424004234348219306,16099737409865774756,16937226720239288001,18226861398118235830,16082549282832699871,5814897127879390929,15040313062266606191,6030517472586698940,12746189828694888629,6506475165538786803,12732696015372596491,809409684720918000,134880274140171067,797332731653000762,13423835599003913009,801166503610327716,795937695450902709,1202747251442392560,15933154942471193611,18238998707826712379,1202655584666562901,12835463576520624929,1243005609150845008,16518673402872061707,9287460499246436529,13088791248521613791,814621522058891440,4903082991031804383,3880176]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_8 : List (List Nat) := [[w3,w4,w2,w22,w15,w20,w57],[w3,w4,w2,w22,w20,w57],[w3,w4,w2,w15,w20,w150,w57],[w3,w4,w2,w20,w150,w57],[w77,w3,w4,w2,w15,w20,w57],[w77,w3,w4,w2,w20,w57],[w23,w3,w4,w2,w15,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_8 : LevelN true s16_T 7 s16_d_7_8 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 481 [16081902804206490086,440773212676946945,7077115043265802719,6219859585534588578,7116214198076487265,17742881469011813899,13167995296150167069,16005219248395902864,13577164296365728223,15050912931399176678,16076560808885525232,17781370193476283681,12750217604526516253,17706960704023502322,11226224356488855325,17394471527949999036,17949602218904735517,17743089598791133981,16275835013624876061,5278694426022109076,16076603505462186011,17356645034502076145,14109561089956973365,11719031369197863090,10011696300692540939,17428661994121359115,809466018250300919,3509342820462103355,18167295544361403180,18010421840063886081,7346464035441979165,2158008932179822111,12733280074764069993,4263831047054405810,12734403733013782331,12948046557078313456,16109127327270510064,12699024078409023217,1252252901195397952,16097643073371515554,1165855843190616066,17790960351865659238,7052371411421093917,14231901934264524273,6637730539321888359,10312671339949547702,3311922734275157771,3312400684614022752,17750469127781619344,3126266712360182178,17428743735811136380,18159321868359638519,17306768231343998038,17502813786967453168,1006076289084350370,2458391709120257982,17790377395106030047,8969233082909210653,12817100065889307343,10168554954633027429,16275846127480852959,3543754644676226549,13119794204239991519,17343558608869252912,12733378109157141773,3400414591563575475,13024608879738818096,13969900013159837872,3310340051407179966,50578306713706304]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_9 : List (List Nat) := [[w23,w3,w4,w2,w20,w57],[w3,w4,w2,w424,w15,w20,w57],[w3,w4,w2,w424,w20,w57],[w3,w4,w2,w15,w20,w57,w99],[w809,w3,w4,w2,w15,w20,w57],[w372,w3,w4,w2,w15,w20,w57],[w372,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_9 : LevelN true s16_T 7 s16_d_7_9 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 418 [13335967031059506931,18019710298932128658,10377102567774204205,3801966280467628976,16085513377229769483,795813704232808497,12949196159152159227,13970160645073132787,1987135318486891423,13767052595738055142,3036470848605654628,7185037257483172714,12732720937710258955,13920049963526929248,2189610761966321846,15778003911607078928,7184286001884421888,16082618176561153456,73515597177093009,14780233450832748805,16225889880858555360,1287801564044145888,15122818419067129394,13414577782582720218,13010650881310191840,16085462637570027697,1359806577585994770,12764009532295607231,7143517197874098352,1525209619342123275,2512837218035328593,1036691990015684789,8554423920044924731,7184995541983837030,3510031301745525771,13434851190351389151,795821147218293280,13340470286746513588,4692173616180147040,12736110201283772643,12813267666268069360,13187347900958372016,7074578529873035440,12732289605407744735,13092492716341899269,16204564921813954565,4594793331710635504,1072102143985650443,18430993619048496112,828864770652241141,55934131417568]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_10 : List (List Nat) := [[w3,w4,w2,w15,w112,w20,w57],[w3,w4,w2,w15,w20,w57,w123],[w124,w3,w4,w2,w15,w20,w57],[w239,w3,w4,w2,w15,w20,w57],[w3,w443,w2,w20,w57],[w3,w4,w2,w15,w20,w57],[w3,w4,w2,w20,w25,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_10 : LevelN true s16_T 7 s16_d_7_10 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 409 [1382026197269461115,17889970488142772209,13237875767378924061,16078745647069230775,14917885849090597682,3311609034550261694,10096490601746658659,27953833803174367,3311996401624473355,17158134041282797475,9236318725594881529,1359815650598523615,17560572929628900943,4268254858428007213,17563124731211428575,16085665945543151397,13777319485750581089,8554423922035273203,13045626088510431906,306309857071575472,12990144989570659254,16410610026150753200,3759929205697771248,5956609825653932767,5063545374524771131,7184379701960313659,12338520840163771103,8150949211201605179,4299730327692065595,16409060814657861483,3311193815096565232,3665652679981074753,3310492708706169776,18207987520250240932,5814346313647641645,49790481863913568,3665713750388635163,18311370607470269692,12740556624467195995,2160809417198976188,16076722699460796316,3312682161988826865,3310220500257660753,71516330496310211,11624599467874822626,16102397464141815719,7202066492488029266,12849366044765648097,8022333806975061541,17792889798209719890,50775494329436996,3314334276802295119,10242277733530329429,5971662322139193947,3312488646270332406,17698000454378953621,11224428196808078637,3314177493759251167,7124437522085765109,16088092479922036482,1378]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_11 : List (List Nat) := [[w3,w4,w2,w26,w20,w57],[w3,w4,w2,w20,w786],[w3,w4,w2,w819,w20,w57],[w3,w4,w2,w819,w20],[w11,w30,w4,w2,w20,w57],[w11,w46,w4,w2,w20,w57],[w11,w46,w4,w2,w20],[w11,w3,w4,w2,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_11 : LevelN true s16_T 7 s16_d_7_11 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 304 [2715919456548204513,18136327710641707390,13286427549366865301,3310622638101159839,10383973912316797350,16455629679434512667,6795103960042434753,2715919456548204513,9491336560326496446,16081800873087393851,16144876223679303266,16212984144601755120,12721304650702004239,16070095674803695096,8587785143184196978,7932337436705945057,10893636245936648674,13199481454168249851,18334963148261192415,18088758479725721389,16139537867640767199,3311696996501156738,16251289768871255912,9359093640235923701,10965697138511908485,16288987151157702136,3312550923778883599,9430411737972652232,9264712832114357182,17717487686346969823,17551336486415229291,7578983759098890541,17922042320953774815,13021413484473850157,845914818322030496,3311925693894043381,9668655979055221621,797332765695217841,3311184424146755339,816122260578044854,3533936685134771029,10583242581659016971,815346032876605625,197571510330635]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_12 : List (List Nat) := [[w11,w27,w3,w4,w2,w20,w57],[w11,w3,w4,w2,w20,w57,w401],[w11,w334,w3,w4,w2,w20,w57],[w11,w3,w4,w2,w112,w20,w57],[w11,w3,w4,w2,w20,w57,w123],[w124,w11,w3,w4,w2,w20,w57],[w239,w11,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_12 : LevelN true s16_T 7 s16_d_7_12 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 525 [797332133892895121,11624599469516217561,3310349482403515147,7124572224221273989,4254507265051111609,849260526622241503,12731927982699057419,1742316177450053811,816571728685936867,839816553524408549,848134616682031947,100469021983420443,6313777344806142129,16105122029186012427,3310342610388458626,801166544219737049,13804341256252158133,4661508554059804848,18017577562670830612,815362452773020973,4661408330571141855,12800038491161365262,13414584992028233904,17344385668785156640,9430314765418580525,816571930549685811,7748508417395085493,13030804569342211963,16098730359839085815,5971649993633372066,13258732604241254334,3312532867623520183,17905040552603122615,17916128156582668333,817323867548850733,14568570549597545183,12949435386147238069,12951968660445605363,16662029835733446131,17667041774057993136,3310210658568510267,12948202164971614471,15797461165387951603,3311198730559259359,3311198719945454072,816195667605797643,13736787121261490357,4268024042260050147,4255360362720965343,12259101323214118827,12746233352853064530,4281633772135495354,16445748613384894779,13453294086603604912,4299595395592223411,16409625806737806047,18208529451708001777,3310393232410565421,2385989399765568363,3311187741203190442,4984912815623535578,17417513001614228663,14631716558637569581,9764613007425189888,16126206199736093643,65194079534498]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_13 : List (List Nat) := [[w3,w4,w35,w2,w20,w57],[w3,w4,w2,w20,w463,w57],[w3,w824,w4,w2,w20,w57],[w3,w469,w4,w2,w20,w57],[w12,w3,w4,w2,w20,w39,w57],[w12,w30,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_13 : LevelN true s16_T 7 s16_d_7_13 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 362 [2442396147393082594,16297157425673633317,3104487734145783124,4805356381509921611,5645458805182608427,3311023500304888295,3313438622693384091,4175363732149572555,18099390668886356703,5450686280819065567,13423871105009105499,3312086436703167908,14042008331208548124,3777444714263621108,12271127633271402896,10101001955608618315,4234191907707871123,13428410054252151519,15865606534370896802,13012054949089055461,5450686283073578241,10500527762985389658,5404337910305525787,16086509182918151082,410355388277329858,1009138718372585515,5643805138503193311,17429069448050162251,4157123593830939949,3311161310560498399,14996764225492410236,11198751134958590814,17501440183359216571,17573627787853520173,3311081795811503405,6344742298153312125,18111773319164195673,1233465400503359797,10663339941086551865,18171445817237947103,4238695742087484127,15048797215843406559,2167870651105259904,67592445730]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_14 : List (List Nat) := [[w12,w3,w4,w2,w20,w57,w63],[w12,w3,w4,w2,w20,w63],[w12,w46,w3,w4,w2,w20,w57],[w12,w46,w3,w4,w2,w20],[w12,w3,w4,w20,w45,w57],[w12,w3,w4,w2,w112,w20,w57],[w12,w3,w4,w2,w20,w57,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_14 : LevelN true s16_T 7 s16_d_7_14 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 426 [14822154630974021947,17308536526581293488,951743055508344109,15195008671153857247,7160950812607129629,18434041472601099347,3310676648718569005,868653643254795566,16946468207355584033,5062904058770043078,16099824155675733491,893369549426929106,16347906316014128227,4914840676559016151,1233462445436056901,3460660269317565944,4058273331948045892,10007807085774496479,3312430614595756767,7163201904093303261,3488299792698892163,7778150933161042655,6972380607788488162,2440157089640608651,16107324388639979038,16252169523587678706,6020015221688925732,16095399643543054069,16527178531104710082,16084274975304492208,18361984041201253586,12966672353780260397,11869840149787069348,8011329735635130955,4175645610570412767,7743776096972894943,3856698860071355784,9287689722340964608,17878431660756404224,11710107396927393325,17534868446880421949,17234704641039032109,13670315439378641128,306275338389680573,3310378085261728965,16347799723110554623,11735214048129649949,3311081808987348898,15307506768111]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_15 : List (List Nat) := [[w124,w12,w3,w4,w2,w20,w57],[w239,w12,w3,w4,w2,w20,w57],[w3,w474,w2,w20,w57],[w3,w4,w2,w28,w20,w57],[w3,w4,w28,w20,w57],[w29,w3,w4,w20,w57],[w30,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w477]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_15 : LevelN true s16_T 7 s16_d_7_15 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 278 [17024522501275833684,5956609797410124117,15601980676515951373,13454142657264860352,1030973152836116378,4299595875907137772,6985323517652950797,278956549333316319,9236971062745714820,3831052658609615189,13219955443806029907,306275031680224902,16126132553931869064,1144340932490856690,9240817370417241632,17832569933259471482,16310751562658066493,13547917711253579184,278954690940904688,17726517712513130350,206991945368277309,7208863106264879280,4464109237368193204,17650134284877422913,1431952533206851364,10465793873315708406,18164107674457347039,13698231590269866301,4467311207652390370,12831357729304207106,3311029593231273509,4733442506014644657,16086319379893984073,11509405805999690275,13338418702687345659,2584817996627246609,10537851536073178614,1508]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_16 : List (List Nat) := [[w363,w3,w4,w2,w20,w57],[w363,w3,w4,w2,w20],[w18,w4,w2,w20,w39,w57],[w18,w3,w4,w234,w2,w20,w57],[w18,w3,w4,w2,w20,w45,w57],[w106,w18,w3,w4,w2,w20,w57],[w27,w18,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_16 : LevelN true s16_T 7 s16_d_7_16 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 375 [16070257111201424865,16069973828625631779,10223960703328197411,15149529566869726175,17362007626830986736,4463100370171724605,17362007615059390483,6783794354409517885,17740768905757209567,16073666194676216637,18004867812018747443,18173114779053302589,3737956071103255357,17415896139080941055,4463552233746801725,10715915382601489204,3312838779249332458,13852499131048759552,11052464543801890201,10472063174831193592,16112685835434911377,13338270761365349955,4465939924728801633,12848500587348310640,3982271908244837680,18168610733795701683,16072837725068415805,16362452791493605939,12902415554192810689,16097608565169976929,2384209892482619715,4890657846164268668,13145237515713508971,4464867454646020708,4467208471314786000,13897939551516124802,10843575448581901921,17599502486297753958,4111247482621088025,4118907039253550047,16116495450169782505,16072103870137477123,2584849713674690051,1049588797277321625,9869619]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_17 : List (List Nat) := [[w18,w3,w4,w486,w2,w20,w57],[w18,w3,w4,w2,w20,w57,w401],[w552,w18,w3,w4,w2,w20,w57],[w334,w18,w3,w4,w2,w20,w57],[w18,w3,w4,w2,w112,w20,w57],[w18,w3,w4,w2,w20,w57,w123],[w124,w18,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_17 : LevelN true s16_T 7 s16_d_7_17 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 479 [1519037668353526630,7353909894322577254,16456429451072177119,7016930642476728416,7075421226893827870,7040875086206597390,3849253021048681270,122535282470018827,4833238865001254467,1949553223529600020,7040090640189952483,6043612013535311387,1249298457054787893,7353839801630711654,7360813775163249631,6983504906706051513,6153624898672872267,7936432185459212726,1160554733923343118,3522149368800867121,3612795457995813395,3797438736398278547,807830207729778170,5926160231904187359,2611508216696202288,4466537148146999779,10925800829595662805,11618709880367041899,4703043348141570201,6845630744956043409,10489417061463955377,4465735915929659771,10635164455258985205,16111933597327320031,10498147764757708355,12747187420346947867,12771632062808897201,122088756995693371,12807995305978029083,16266366002930269681,7904410179047464369,1245686071092286307,13334613453669916569,10563951664605576698,16687730773453608595,11246578141544278928,10440628822993665737,1052358784376323568,11336649996949498651,6926]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_18 : List (List Nat) := [[w239,w18,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w20,w39,w57],[w30,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w39,w57,w63],[w3,w4,w2,w20,w39,w63],[w46,w3,w4,w2,w20,w39,w57],[w46,w3,w4,w2,w20,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_18 : LevelN true s16_T 7 s16_d_7_18 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 384 [2435069797912746779,13371664164743990043,1980180719379856561,4464214979591028587,1953174920760073169,13600342010019856816,4463544129878614460,4465796090197817844,13142593389250813782,17404144409597574075,16073774718735441197,17437851869211654499,13574938953506873339,3019168713384260017,12961649165317062137,16078259546870061973,8349437466412786291,7439368357892316964,8349559857605983737,16120421550173666809,12807801795514334323,17417983342912421361,1013736385390774333,1334155909388153115,4464106010185425595,13527041434271333176,13526143524945804793,4466366331997404667,4466368531025083288,5457663317453823928,17887718175247977396,4952579969230345183,1751862940566242491,215647781938889969,17695732866533790687,9889325096745527613,10655249095691477471,18139299267464478202,10655491695625492797,17412005819427044287,17634772000819849789,12817837998815045693,7367319135179128313,17844351795971072991,11808326338943901625,13398292128000630538,13897846840581414720,1829551173785296409,6883156168823143345,11808396707755188102,4463367070443781630,12961143389846495003,17601953963989220852,16073356638723275581,12961248942949012099,15798060917368503802,17920913612407223263,17355533697584925757,3187968592078727997,12397832397957350367,3054530239183845089,14114101178371661790,4465522181945441782,14114153329092599708,3788258811]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_19 : List (List Nat) := [[w3,w4,w2,w249,w20,w39,w57],[w16,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w39,w38,w57],[w41,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w39,w838,w57],[w519,w3,w4,w2,w20,w39,w57],[w519,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w39,w57,w256],[w400,w3,w4,w2,w20,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_19 : LevelN true s16_T 7 s16_d_7_19 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 456 [16078259546809770274,15870115207426482547,16135339669760714162,4463266291057123267,15266988598085541661,4464394151732788724,17632358711230679933,17490525058304286013,17450555614034640189,2458635403124268349,17996335593328355761,17430020841171914301,17574136029247778365,2730271659077094973,1018503867932073806,2802328746153681563,11194178027635860447,13166311573657543647,3980603964741837446,13708388697393668385,13610967819553595170,2503407515437521701,18320065964269167583,16090069671091434463,17572935027077526003,2387204832607936034,4464956964591328091,8015839695419465551,17572934888126878241,13517258386683280887,1020391931386257339,4463730398138786783,5420678038456360879,7740525841715360735,16079103971472372703,16338564667664180339,18014484211980848628,15267091824858763341,5617594993780586936,13501877397600827200,21938701924097979,3006948658106988978,13527564570246308369,16079385446985630943,5616238179480905075,16116981049998846720,351131032502807556,5958872697879550766,2387230725274516011,16285777300420569947,16293590151066726543,4463666606867423664,2172338499974586222,13381237601772221115,12688011391363054011,17443813254103125499,309539191978471757,4952659202787316959,9317379967847187643,10470299254744293666,18020273848544187359,649889484936015677,505774278190620523,8349442978084085611,2475613867249753894,5617313311286305467,16069492178373518049,1198626038612260]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_20 : List (List Nat) := [[w3,w4,w234,w2,w20,w39,w57],[w3,w4,w2,w20,w39,w45,w57],[w106,w3,w4,w2,w20,w39,w57],[w27,w3,w4,w2,w20,w39,w57],[w3,w4,w215,w2,w20,w39,w57],[w3,w4,w2,w20,w39,w150,w57],[w479,w3,w4,w2,w20,w39,w57],[w82,w3,w4,w2,w20,w39,w57],[w82,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_20 : LevelN true s16_T 7 s16_d_7_20 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 519 [4463323869678250737,17992765477088386873,11869882897679925837,16096513753126735515,11205604557842921252,7617165154437375199,15195070435954465670,11094463609641885494,1161675974548878303,18240950416382305503,16135339690724116797,11870067911257094115,13701321315634326091,16095624136051805689,11462591172812951604,16083284452500804860,12690885475187242036,6002723643925929680,13507225427258587963,17957223471452053435,12920249063434855245,12760319858745914011,11173882960089514489,5618726232408439707,4464926788341260259,17902899215126623923,11239926900067359037,5783993075284359755,12029471806858048923,1795787838968775903,17601438576798913247,13561710609702219069,5617753311174064569,10686474274489032564,8952582749245313939,11869883052638401503,13043636155820859291,17560584177012902736,15856604404513879117,18129026955050088091,2937437093799490527,11869721082395903199,16112635854939863627,4962856544453131588,18394072637501558270,6115777910519694669,4050229143090988641,16136954315418711007,4993923697616616051,14538709802625606879,16080952251019972082,17604001075669444819,16097358139408536799,17525288320275185137,11190616005017550093,17966230258985661851,17995070055993025869,13570716949542835021,12334789501079427881,5619289167496224667,17676063752981289941,16139695166375280118,11870015133004462963,454293713445411403,5616662596479444191,16078151887896909878,2262300092507485284,6218896103548490992,15195030752281476027,4466572333119954743,10655471904610312118,10249614219259166202,16122972379608833868,6115619579680911668,5616099646886583798,16083346363691360022,3534101186333620580,5617590385490572959,16072040077899541430,800324477874265585,266850663265950129,17513244342365205699,4414898744042163501,4464109392693519327,13028003188014183353,14547717078337273328,13028055962456374772,13591594964555264947,12735164756228024057,12951900490900041907,16141811]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_21 : List (List Nat) := [[w3,w4,w486,w2,w20,w39,w57],[w3,w4,w2,w20,w39,w57,w401],[w552,w3,w4,w2,w20,w39,w57],[w334,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w112,w20,w39,w57],[w3,w4,w2,w20,w39,w57,w123],[w124,w3,w4,w2,w20,w39,w57],[w239,w3,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w204,w39,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_21 : LevelN true s16_T 7 s16_d_7_21 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 526 [7008691090153229809,9502567992244728799,13380783066425474547,11179990297079335844,5138030711220171999,7443873720433997023,6464221609131996383,13575220876008469819,1959140632240438201,1995633661838418355,17490620082197984479,13057146926613374797,8421656105747942224,8421656224167312312,1041703529648733116,598398503501133023,16088189672745356792,11176168130976121476,1268778523602224351,5616245688651763186,17993458690717358968,17993458699307292749,1975877080866338893,13424098258430517686,12949321560035221412,9574389217164505321,17892236741245502461,2419804972405265631,17479841813068757938,388680674336277325,474249435433702623,9893836175172130015,3621983964358087903,18407301646313812959,6506475165505767485,9677655834658690271,17526806590768637151,56662213248657741,1194543587150876148,4463323947759723487,5620093071069011816,8007862890673790969,1503922234940159673,5617014438655556031,16098765535417703242,18331022188341069892,5619291370110826317,11880384001701371770,13593235296760778234,16490578681615219643,2007228686350831088,1995581798903429902,13216669961012880607,14104361115600007798,15792802253296481212,13424650959534219227,13494109253441740731,11462809266901684292,1998371038307266571,7732110681307827698,10037955931225693115,16837721762953802975,13508185803527682992,18137049872279282911,13033342261346941261,17346544086772550586,13033376974447430477,16139579391676758526,9461483120531023603,11458489240065391515,13599867751994823691,12961210460025240753,16109360334479521460,16121666543032254308,5617114756805278388,16103522333346513964,17754279418317967491,16125206569013986877,13332026141643318707,5619653267920276983,11190404908923019057,17970734203079582943,1995594898033600333,13482737093547359099,7804170391169922235,25981441372643259]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_22 : List (List Nat) := [[w3,w4,w2,w20,w204,w57],[w3,w4,w2,w20,w39,w57,w500],[w214,w3,w4,w2,w20,w39,w57],[w147,w3,w4,w2,w20,w39,w57],[w147,w3,w4,w2,w20,w57],[w3,w4,w2,w549,w20,w57],[w3,w4,w2,w20,w39,w57],[w3,w4,w2,w20,w551]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_22 : LevelN true s16_T 7 s16_d_7_22 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 371 [17850153174996360827,16069138568525352013,1012610485532557715,4557070769692950008,6557997912527462267,3809905510435385824,703932654516756357,73216545678892549,13669515908034330884,16099029444179639729,8554423713510703012,4261898361816165298,13568778027339506911,15874621049726278587,12123122563884768219,16121598373290827707,12734976862033000388,5616582178006571963,11221840308355644396,12721628791008334267,18136243891382959035,2657048423729691453,12948804263554141682,14186263697237298683,16121493919565069234,5619846780659036628,11179909956823282411,15339150058846475487,5457157287945321973,4890851523811460319,4466836215256972468,16126135989109514008,10758528727122752772,18349036848202272248,5619278498899147597,7876215213997931277,16070257102574781872,16180674729484355540,11514451614329072816,1117982327205395643,4466648116442822670,5618273584714599247,14649635508352579683,16302496103193247248,13118449025534535092,13117786482195385840,812045330791402336,14793744282195898469,2584993746468682555,6588242754738712850,13561710235774988514,17697999753353860345,5618728416411898957,11880420757197611399,13399540725092994555,15339012141340491280,2183666260145688062,1508]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_23 : List (List Nat) := [[w3,w4,w2,w20,w221,w57],[w3,w4,w2,w20,w221],[w40,w30,w4,w2,w20,w57],[w40,w3,w4,w234,w2,w20,w57],[w40,w3,w4,w2,w20,w45,w57],[w40,w106,w3,w4,w2,w20,w57],[w40,w27,w3,w4,w2,w20,w57],[w40,w3,w4,w486,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_23 : LevelN true s16_T 7 s16_d_7_23 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 385 [2715919457621946337,5782144699914385534,6795354458005851632,10182058493988457968,10254116351856795712,18006763080372969728,17351892158577094221,18324566405600501325,4463336469624841439,4463878246411526547,17951152372069949730,13700435069483691853,17644985644499291641,1986572798347293109,6288396610165164953,7986253348013303142,7594922843274796934,2189420667763866662,11479102120586021987,5418885118300577638,3511352913919560618,17080800238971515733,18252512815821820081,17502024226702679859,14937862931662061389,11479101694665736419,17243709500391628342,7016965519405299907,5617788960845293141,5620129950151829181,5617785055171077646,7137750657205888767,17367533167210002630,8963939304533794909,16096997424276304358,10891075210641798405,5707480246056035513,16491956565703897913,3617729788381122035,10608633946068235875,12271013967621928499,7017030835473830219,436363221429280997,17466752993178555920,423172363935179312,1720476522]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_24 : List (List Nat) := [[w40,w3,w4,w2,w20,w57,w401],[w552,w40,w3,w4,w2,w20,w57],[w40,w334,w3,w4,w2,w20,w57],[w40,w3,w4,w2,w112,w20,w57],[w40,w3,w4,w2,w20,w57,w123],[w124,w40,w3,w4,w2,w20,w57],[w40,w239,w3,w4,w2,w20,w57],[w30,w3,w4,w564,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_24 : LevelN true s16_T 7 s16_d_7_24 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 466 [12921021623630973747,1375256907711660811,1025419796349719619,16084274232215810843,14701401810758558725,16083445388397272568,7354754637156531973,16097569407182640607,17358604544930898453,5433089654846271837,1028520243638913962,16097583666752184070,6769808547583520244,5452252981304045905,16442791008394064053,1576255686603505712,16084348641937072950,7149170697350572053,11070232683448601699,13293444459878119275,14337132125255458295,8869752606752130992,6771076808199092153,7126861177444229057,2729022038950895091,423249639321525744,18066411000982167029,17926792884184097373,15810862218714227293,1030674210630679355,1463020073937400027,13668909568469293844,15788971423285752253,7164579236490370956,12361478340567260659,12370008997421091980,14391470533263469345,12950864577544428984,770366959567683267,13973184940839855327,14206006394357898744,12685709144280993816,13678803737927659953,12746536096236555148,13598097768007274508,13314385847786348817,2002917778186722813,16095968404948590283,7196625014953132581,16115481327048400430,10546852166761314085,1004885536082878327,6771494291507192574,18169174541391700658,13701602710317159005,4066242993]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_25 : List (List Nat) := [[w3,w4,w564,w2,w20,w57],[w808,w30,w3,w4,w2,w20,w57],[w566,w30,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w31,w20,w57],[w3,w4,w2,w31,w20,w57],[w23,w30,w3,w4,w2,w20,w57],[w30,w370,w3,w4,w2,w20,w57],[w90,w30,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_25 : LevelN true s16_T 7 s16_d_7_25 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 456 [12686607556033230050,16297157246228541986,12831409247387079344,12982543675229887269,16080484146601126402,16355826132296306741,16297164905020726160,1979211272791908256,15677753655130386655,16110012887849099164,11509268364914455861,13382758080406367737,6455687826973702820,10851981834881535637,16138154456938569499,13994337099419141475,1359818356561017746,12950441436235493306,18090898106867736051,6773166564655990573,15194890549419933619,6769460954592960313,3882071396636286915,2202337042604875567,1467595116514450203,3657815916787211035,4310753193799769867,17554782802308681905,6769951693237081661,12881779134390203188,14359129256261606896,9538049725101553074,11843889541328874539,18217266401485994796,13812747065441886509,13710609879940750832,798934694022634995,4878536406832209845,6187729537709502475,2546186515931290001,17983757180164396511,17947399886852435469,11614203693914227293,1987126376806612921,16076605582704767023,1360081805695882837,6434423734329097723,16106672536841592757,17960349921712142165,18128499169314995175,2016481371855198610,16119893794022381023,13038167194612923477,17506863256849838015,18155520819757831517,17322497371067325337,3917553770238711389,6223398978476122777,8529247693659175833,11035472298954953145,17415676536133908859,3312943841486145117,1987879578311039399,43266186040468959]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_26 : List (List Nat) := [[w90,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w20,w57,w379],[w508,w30,w3,w4,w2,w20,w57],[w30,w3,w371,w4,w2,w20,w57],[w3,w371,w4,w2,w20,w57],[w30,w3,w4,w2,w20,w57,w63],[w30,w3,w4,w2,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_26 : LevelN true s16_T 7 s16_d_7_26 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 393 [16080947285324979968,16068931823758871653,17295319970365701477,18122346257667109437,7367318942771018675,16105119616219482491,683165460862578805,9472723204572667376,6295454899217756169,12805624311057592544,17417982838579262387,18351887975950419549,16076473922695710509,2428134394466866805,10907139618289251807,6771445615421403545,10564448427271643047,11418278282712151519,17959113653785180443,8493537745818977629,1989106271325780735,16076470086595020255,12977997167917109893,11771838552242019825,17417982723090397211,17869548706201728861,17415908705395700447,13813369492399601757,16794399859663986161,17055132917704884481,16126245733935406977,17294311553798737778,12745234248917600349,73480385805092101,14657068307245499396,9358510586387624376,10979201809482548703,1208006700840391088,4734481398576906673,4907516856851431860,1522055380609381449,1953020581699785137,9646458732722124258,2169565543507541948,17415904763515367865,1972050541695592541,16076500873097109260,17415667204277268529,9646458895859447389,1751687043758374431,10799380797589937966,12804461476032634352,16263788939808693745,5856752]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_27 : List (List Nat) := [[w30,w46,w3,w4,w2,w20,w57],[w30,w46,w3,w4,w2,w20],[w30,w3,w4,w2,w249,w20,w57],[w16,w30,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w20,w38,w57],[w41,w30,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w20,w57,w256]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_27 : LevelN true s16_T 7 s16_d_7_27 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 442 [4464273689040252937,16105402341131223254,42324536590529605,16087992968497493471,6773327949105988485,17840411376093290345,16129147257644616029,1004881160513231509,16076476389227696494,6772171250197404293,10799607021353426889,3052861817140960767,5358707025377846751,4463354915674162655,6771364581271806374,17694472915183329235,2425291692791555421,11952406480053198622,12276242375220289016,18205202647931921887,1720620322348194397,6770566165021581118,4463548679008919530,12836018367109640727,7232201276365166005,16090037198632902411,13105240906816207909,7740288484642174130,2387204811291788767,16139546143546097138,6583687292254036917,13105360248064663033,18425797944984842680,11508380794127100765,2511704515365615071,11510837669418695441,2827697297655798779,18428507433555076530,13166311263312770141,2482573140353409670,14258150979502537518,10546123154931974065,10511283186564444850,17777591698905244856,3980603872419936349,16301726565364011234,14258163727283753617,2649770226708512691,2793884451369410034,1563412149855935246,16110098324093525801,2962121404268124101,16090054540684634459,17417309515162556997,10114506597094466072,13092565215077933497,16069320816138106037,14258145251710157429,14258144749206913465,1302070373453405690,891135192133120530,1953430957343236635,2430003786509239775,2]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_28 : List (List Nat) := [[w400,w30,w3,w4,w2,w20,w57],[w30,w3,w4,w234,w2,w20,w57],[w30,w3,w4,w2,w20,w45,w57],[w106,w30,w3,w4,w2,w20,w57],[w27,w30,w3,w4,w2,w20,w57],[w30,w3,w4,w486,w2,w20,w57],[w30,w3,w4,w2,w20,w57,w401],[w552,w30,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_28 : LevelN true s16_T 7 s16_d_7_28 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 502 [6769028834151280784,12833871497870618866,16113802182551952895,7439368419211608005,14966690767260755378,6770036854385419453,8349429961663202328,6769145394264485414,10472440037868419357,5035019526146414993,6769342464216357276,18157266375760804147,15411087739832735385,16860238031965511570,8592288551823708592,816722436786238687,16090620342813782201,12948822956745553365,6925965446672309747,16085963824417338047,6773166535161624435,15194889875110068077,16090057437587529209,16080320031839089093,16860245246202554037,1989849963381764528,16122145593988865819,18157361380380579651,18426920960543027729,12807628069535480729,9745226462749613567,18131410019943074715,4579807570283184607,4465033138189238202,16857419666565232263,12806544073539565023,10473491576534129041,17442891286271120863,10498147578920111709,834656500731672859,13347277955258992095,13346858961971715569,18090559231254814193,6434423734343777785,4292746141769817589,7294488954377856479,6773331263971410950,16662744740543836510,13357108622247546358,16109852778971422194,13813986876935092197,6105373370902098353,3842046288386263835,10395463820727222707,9346175683569540600,3639717327659460063,1275021574846657307,1999138579018343903,16263945070239808283,1953253067314502544,16564118161526154719,2017153032468241181,12804326443382346011,11869712776431344543,12952147878412506298,1977009525215356241,18094930973219205558,27]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_29 : List (List Nat) := [[w334,w30,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w112,w20,w57],[w30,w3,w4,w2,w20,w57,w123],[w124,w30,w3,w4,w2,w20,w57],[w239,w30,w3,w4,w2,w20,w57],[w3,w4,w2,w881,w20,w57],[w3,w4,w2,w20,w592,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_29 : LevelN true s16_T 7 s16_d_7_29 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 386 [6769743528544039056,17964680724587868223,2225023885331488605,11483608359764975090,1953192999986509279,18157276566046858745,5452253343386661855,4614894252484243637,3313244008221935071,16100172903093236536,2016236026944420997,7766169345196881375,1155605435541711735,10440628823225813268,458788029372587776,13365292337519287801,6771706701515677169,16109611021321278207,495290066707386374,13338270788690582418,12805624311057594769,6295452362676683699,10324007304070972564,1953395772864605682,12859850551102318047,7922308656421855009,10706350500037638464,18047576895771448337,2977000240136697693,13338270800560549369,693212650430494395,8150945253978345033,11952302287417148127,11382248940798603697,16076463514982423310,13813222157841472867,16076611580702055921,12778365287430273956,13764206900530584449,1953378180680658421,792090071193003487,1015529121702589666,828783236651806902,17345902996252658432,495127336421073005,266751280512282636,2715919457621946337,495361247035187006,1648125147313434111,1648127346347109874,63344770504814068,21309339009268656]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_30 : List (List Nat) := [[w394,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w20],[w598,w3,w4,w234,w2,w20,w57],[w598,w3,w4,w2,w20,w45,w57],[w106,w598,w3,w4,w2,w20,w57],[w27,w598,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_30 : LevelN true s16_T 7 s16_d_7_30 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 363 [7923403714962597345,7925217001647562593,1154210248199640449,16112158516723179326,16148530617044039958,12889965281870385584,16072789677947421957,10335228035741911252,16439368035120483859,342675961552959522,2171087976040497892,1015243994437873136,16306996311391934175,7000528458928224437,2801069733975860406,495278749593769490,1380035965430032749,4786752950171198998,7923525268149793378,807634902961055314,16171849384172390111,495126789946961395,7922784393845869338,3733798496388964273,8246702307177345329,4640497750882020854,7306371787089057028,8219463505304510689,7349981125851276839,7386024293916453451,9701155979695879765,14296692882996684427,3679887886345248359,1014365919559427807,3477911835355062579,16110795385281881267,1327994640308711446,659460013415444707]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_31 : List (List Nat) := [[w46,w3,w4,w2,w20,w63],[w46,w4,w2,w20,w63],[w400,w3,w4,w2,w20,w63],[w603,w3,w4,w2,w20,w57],[w3,w4,w234,w2,w20,w57,w63],[w3,w4,w2,w20,w45,w57,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_31 : LevelN true s16_T 7 s16_d_7_31 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 353 [14010130160188917218,7340586798757673968,9502330398414368255,1300996269724102143,16072818281749025294,16072804477724138962,3953917361112623749,6011729594119581170,3953956199341115572,16069414289712033351,808078418122836278,8246779701857367775,7925832729171456484,4703692250574938099,13165993015210283550,13188429456008984326,5035660218449675958,11251238688586941531,2180946043921975007,3121751986549958066,1021027449129984698,2716305273026622571,2207859087459411134,5106820174828139236,7924122499552779030,13578945681253632211,16941315543323646747,12990145058153315131,6071332901705146113,12804780780074769236,5887642121591808945,1986617096521325324,5106830307684402911,16074387127251744363,16085507041409055814,8231519346492309046,11867625892660063346,6645961628635609675,13068385138551569211,12951586027984325459,17560589683172601331,12989249312192660845,16085515526028145731,17559733149997511510,3360109]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_32 : List (List Nat) := [[w106,w3,w4,w2,w20,w57,w63],[w27,w3,w4,w2,w20,w57,w63],[w3,w4,w486,w2,w20,w63],[w334,w3,w4,w2,w20,w63],[w89,w3,w4,w2,w20,w57],[w3,w4,w2,w112,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_32 : LevelN true s16_T 7 s16_d_7_32 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 453 [13890885617881837761,7184281207347552528,7921845232424890560,12737663283396261237,7521222629425245694,69963260065232607,11869882903371152396,7976366104400050971,1972209119474281243,6259981404125130949,13743955682560142842,1616324836006915582,1025456711067981535,4914627518287250203,2769137322173526075,3922058803658966075,319179108248400819,7922873758434203359,4259013521938467636,17559734007371215795,10644569135475541613,6194156391245755163,16096854487731322902,13187220818280598405,13857091630344399734,7922870509605090224,14043414837493548134,8930724020334108224,9686670461566918675,17297835964363664240,17345171937099187821,17642409521095583085,16081851480985101933,13216728228856542339,878415114325683062,2184077453408093507,7715511390359728395,8175967549438949211,1028427868027185963,8565625961639763723,7923369820742873268,7732896150663222375,3311002558951287671,16490033335355962365,8604993975505612275,17348398438142408555,4928872080743306349,8552868368950289420,16347920764998497975,1707888864148713728,13237913148972228080,16102374686941986881,13217487025586698614,5106851386741929730,16129481521544236037,17348014061118160502,12711092200245500013,3333148982004444657,4486577946634974943,296671]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_33 : List (List Nat) := [[w239,w3,w4,w2,w20,w63],[w3,w4,w2,w60,w20,w57],[w107,w3,w4,w2,w20,w57],[w3,w4,w2,w249,w20,w63],[w16,w3,w4,w2,w20,w63],[w3,w4,w2,w20,w38,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_33 : LevelN true s16_T 7 s16_d_7_33 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 363 [13800118940956826384,1948935399216193553,4666206775111157471,14657940714835861278,16076476477691273695,8554423940938512259,16460077959453521771,5154052213336331999,13196074104349223710,4465467323296132599,4465464026764245785,7922646376863333272,17489548195027970931,7923440031671228525,5149504944377125816,16125259367322148654,7926202165430713734,10549365008631723273,18110909192427161311,5642841966858847597,7923490325320176657,10871528207030537080,12877809444065450754,5291150897885083062,5639944093362919135,13219951979368027153,12962168742680067254,17419003633829690865,13216802039698614365,17415952435573648246,16128918519514379373,4486859421879746134,8350366272904632546,10871461660551423778,8554226248823206086,8761435378341568270,8554219049606998814,16072909337522266642,5095677391310584470,2814229702370620523,14324100970710968174,7740296287600734400,8225576371735350823,17996633090883221218,16648821108943673709,8134194404127239666,8594755311048767159]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_34 : List (List Nat) := [[w41,w3,w4,w2,w20,w63],[w603,w3,w4,w2,w20,w63],[w3,w4,w234,w2,w20,w63],[w3,w4,w2,w20,w45,w63],[w106,w3,w4,w2,w20,w63],[w27,w3,w4,w2,w20,w63],[w3,w4,w373,w2,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_34 : LevelN true s16_T 7 s16_d_7_34 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 462 [12024345414805414418,7730067505884696176,1967553303835191156,16675540181461346015,1027152909948073648,16624772404079933291,2604415546966109040,11252927538422621278,2181051597038266079,1610720720449203142,16076552781584818374,14342881602793157174,14300653687518424560,1998502831532501952,7922044709437348891,12024359518666278522,13956873611792924872,1993526665948105824,14108209664038250207,3311052968688823346,1371730860998259550,16130325906158919155,3660923878545158966,17495524537154311903,8296406386022865261,16085515556373323555,868238625156940454,12024464142765813235,17357087764786197439,17560017491981962093,7185175670941756269,14293138740197919841,2866372989720530016,14893622132422598854,16103585773387015232,7389270539203537078,16075983657516267020,7922050493369070646,14539811781758844025,13177301665558548151,12352794123569982313,16126103831619286751,3593659982814461366,2650148458751734064,13889583622345354739,16085524452091551536,10655286047531610566,16074030919993727798,16820365924790222918,12945279624413977420,7922043742635110593,7922741258745756571,7743775848988875580,2159019475265254934,6770820357756315314,8585751441682510889,16462547160092342123,4254886553269767268,13131102762370975455,8515459392237043]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_35 : List (List Nat) := [[w89,w3,w4,w2,w20,w63],[w3,w4,w2,w60,w20,w63],[w107,w3,w4,w2,w20,w63],[w3,w4,w2,w894,w20,w57],[w3,w4,w2,w20,w611,w57],[w3,w4,w2,w612,w20,w57],[w3,w4,w2,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_35 : LevelN true s16_T 7 s16_d_7_35 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 330 [7715646871534695187,13220253894242131826,14330226295706512886,13177315660538867184,12973829043588460019,16083412128160462710,4870044027637937890,13219948674144417503,16072254462272911222,4666921556789443238,7743775862184927038,1981071427959381883,1952226479906254321,10655491695640012255,8317572682769086399,14330303547485943476,8222849382593949183,12024380414571804343,17570476382443585972,895492803555970413,14330202833565505247,7922032816566432176,14330223399173283755,15483180122967580237,12496925491461823673,7718732615544439775,18218994649844772338,2179955197258751341,16126101051375474399,11808187045459571505,5014159070611521008,8605102043172452063,16125822300592568171,4737143455370572214,4665695327902687022,2180835525284705506,15483215913067176161,16071955560647246015,4498516253981237734,16288110355137356884,17415952070226093494,16091838338392084077,1970297207960499942,16266510239728723679,4478179890728673455,18079383625668071908,16636178168332795501,13709204785920372220,13177264358870371297,6478864707782]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_36 : List (List Nat) := [[w906,w3,w4,w234,w2,w20,w57],[w906,w3,w4,w2,w20,w45,w57],[w906,w106,w3,w4,w2,w20,w57],[w906,w27,w3,w4,w2,w20,w57],[w46,w3,w4,w68,w2,w20,w57],[w3,w4,w68,w2,w20,w57],[w46,w3,w4,w2,w59,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_36 : LevelN true s16_T 7 s16_d_7_36 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 428 [7923627596194663270,7041754466535694830,7433224588563848041,1972651416705508903,16071998294297621350,17532071291273658070,1289963582451207789,7922874074822553867,2504910818608493419,4640461466994698023,7016906659379368196,7923631970058987093,7923624420782204669,7059075095411472094,1028512925217136918,2190939845293432582,1438582541548657435,13449071422733259539,17560541118721624916,7364273186582657645,2313552113405461568,5723494975327445022,16316380854147215520,2810494679084438545,7923942827849359374,2855121598806882175,33496700192834065,2604683957573132407,568063928755429598,7922593893485557035,2500267412122643375,137942921215942930,33414969963774122,593919692615053371,67393400741949528,9518500001089860063,3953891259432835092,16070856852332474425,16177219991085961223,9077040774369904688,17298612352135008304,21606908029]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_37 : List (List Nat) := [[w3,w4,w2,w59,w20,w57],[w46,w116,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w20,w138,w57],[w3,w4,w2,w20,w138,w57],[w46,w94,w3,w4,w2,w20,w57],[w94,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_37 : LevelN true s16_T 7 s16_d_7_37 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 463 [816028877123827411,4832560359835315699,17559650799352167923,16072094824572109421,818396225182152199,9258827793840147243,9358545150416510829,52644477319765771,13870515108595150987,17347311471402934027,9586775091760394365,17560572988619818379,11533983052338303357,150834432622003376,2384671705361749983,1720238820747641463,1364890047996236037,17353053194055654904,15114227786539508589,2163558372825620237,17333229690725865439,16072774083022970733,1720104680324727319,10965691761769463290,17312190432112124895,2819494930424062573,2341300119159693063,1720323921519148536,16141602549019917838,4622909029721436433,3314010712138518788,15815021170985524142,5242712892989019615,2801111442365739483,2485421562247712191,15799328971355054043,3126199585751771103,15820022576716930011,11708788555882069488,15167549335739770847,17473392482392541151,9075563093353838559,17356911987837681683,2557473686463577677,12721910258929172740,17252710364873154305,16186357009253236208,17525722226372985874,4915642782641041533,6133323319716576756,762761496747475679,17296844262725400287,9076785004916990845,376014574877532291,10496563935335880974,6605421187658407771,9077501469795016537,16076462950163406832,12326689996207115831,16117086870867926830,16112258759718206338,16076451428953668259,9077778103870271798,12774424678833826803,9074783092697313434,12724155346457590068,32789567503629809,37293169325891355]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_38 : List (List Nat) := [[w46,w3,w4,w2,w249,w20,w57],[w16,w46,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w20,w38,w57],[w41,w46,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w20,w256],[w400,w46,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_38 : LevelN true s16_T 7 s16_d_7_38 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 429 [13832488864669086315,384521064922775024,5178861052161126475,17449160504004359353,16301638872161316157,8246902867070423568,10066809580981014055,8634664888683066231,16464579726740309760,6331928380371885943,2402634285091084112,16101028234986156306,12684182141710398295,9609374432236100390,3638337120230211064,8553147694095564280,2171957537499410658,7748294207118596063,17633199692729972146,16075420700686385277,504763657674945575,17826793170483196599,1302249605922190717,2483368130884104722,2979095359905013287,16102370489795049502,6331911291211492183,193662774566912125,13198913054426259312,467801683496337522,32729456561300103,10411746974765527659,17239204500247723407,16318424787034436137,16075174421664621168,6566499179398918759,17301703902257066210,17741894495787493213,3049463880693851261,6331847925729334350,2036261323439731236,5238907365465810911,3334748257747722030,2388510182027585503,2173382503197385307,12745370005300842049,7484716547863154184,16166530818610695756,10151809498913996278,15839295006687]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_39 : List (List Nat) := [[w46,w3,w4,w234,w2,w20,w57],[w46,w3,w4,w2,w20,w45,w57],[w106,w46,w3,w4,w2,w20,w57],[w27,w46,w3,w4,w2,w20,w57],[w46,w3,w4,w486,w2,w20],[w46,w3,w4,w2,w20,w401]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_39 : LevelN true s16_T 7 s16_d_7_39 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 474 [16107217546090164664,16110932837175660391,16105004067514320935,9382932480976753015,2483699491109943007,13938062403672246056,9077005617079812102,16088966700166711351,17675408402638669175,9074957792121131133,16110077301665781105,17322952962598630964,17296933121304502397,3717578523534129021,16347850890175297983,3953943284372889372,11852897748249342899,5079482891912959967,16105848494440832812,4087992889675479927,15527837332747575132,9079107177347414147,4827903321929408264,9822438762254728692,9077022676992952287,9401019136379182936,4928143058884026126,17907802688098893832,17916020773173637245,10183166019471037565,17901587377444806504,9075290343880569981,9839105731708094072,16069011319893362655,16113184437012659079,1157011550163038983,9075447185994123231,10943465862385295287,12947850680487654464,16110795385281881267,3725518377185049383,14101619728513840863,16108927125906947572,17549182733889014647,16089529628936317309,1288047175272383895,220502411373490400,74194903019020033,11808269496931999745,619208673664032621,1088799045378072578,16184105209437241795,64329576547450352,5142530610330364679,7241215595219064799,17525396720424943092,11808213682846164253,17600399676733251390,8554424174841167405,8637685048372552740,10943540404452581260,62677528141]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_40 : List (List Nat) := [[w552,w46,w3,w4,w2,w20],[w334,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w112,w20],[w46,w3,w4,w2,w20,w123],[w124,w46,w3,w4,w2,w20],[w239,w46,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_40 : LevelN true s16_T 7 s16_d_7_40 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 417 [4599006730844102468,16432084663986626127,1027286766475822112,13260480148161079263,4025952087581297416,7389114746248066744,7743585060706558943,7888019062191257271,22535664694233995,2163038298245558273,479597465091179009,551654730613662238,16164228364539256590,18176461526187302994,17527309220147486515,18195449494461680445,4051012595238000607,9075563380612268260,17356892617925976065,17825108682277393277,17298482861476374045,12745205269901908605,16109259179203182071,17346315385062276679,6331914841575443069,15744004717866252220,1128115460100488688,4486315165238157184,1720098014531858544,9075018772442898184,7728379130285645635,15813860110798383991,12961319999896519391,17586807319606197682,8554424174841121373,17615793776653165604,12986549511179466621,16072854775428755016,4687758770682545079,16072856749181755150,8074461845056800183,1260432884888942343,2873025085416091120,4026160127494290928,13501722390919870133,4466091862105075194,13216788036813040443,17332067257827158902,1157739584287647869,8898539708334739936,2369046777012687328,4488031507402584288,14697531243373657312,4466647348729917647,13783230936812342091,3926572340290243468,98397568138744]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_41 : List (List Nat) := [[w46,w3,w4,w68,w2,w20],[w411,w46,w3,w4,w2,w20],[w506,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w59,w20],[w372,w46,w3,w4,w2,w20],[w46,w116,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_41 : LevelN true s16_T 7 s16_d_7_41 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 379 [772331064592097906,16072423341729640476,1315637005991673271,9075564718296199650,10023902404574913275,10048313479680261623,6664754931480905695,10123519651460073439,16333568425991855900,16072786330269905409,14735198403022425031,16285546229465477344,7052423912128212480,972206857910799915,146252498716193504,1011251639216101343,13836139833225041887,3528038581975858688,17769864883248466790,17420784726049188445,18097397942485130288,772331104402117485,10055280916899233901,15555158062683487728,13777475767300357622,3716278097262119165,3786821349439238879,16086825842222116337,11348494399972522675,3587081036394651523,7912118619563614082,10292940905225508831,9075613608280315871,16158490996462450718,17294390638107327986,9603159922003581,1010750111590717151,628217495954122719,17527943762803154734,4302027480433030139,11420565465404581343,1648180589635297276,56918280231581885,17332948190014328860,17921536843299470973,10026720910770126802,13118425562939779039,9077208144790026424,17923551803037828862,14645132641896424989,10020366203091574262,16108076028836829366,2341167607]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_42 : List (List Nat) := [[w90,w46,w3,w4,w2,w20],[w46,w3,w4,w2,w20,w138],[w147,w46,w3,w4,w2,w20],[w46,w94,w3,w4,w2,w20],[w46,w3,w4,w2,w249,w20],[w16,w46,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_42 : LevelN true s16_T 7 s16_d_7_42 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 376 [147114516654453472,2458406809727106544,2163407734504813024,67956347063754635,17501194301534594527,12817384718418857341,16103490310081839591,6771089145021040018,9076926414816409750,10085775678476614559,18101901915863185375,16072697033192960621,9186762748831139287,17861257971585507072,17504857298482327037,17500822323235835797,18284530786453290417,17861027338953665117,13017055491458718543,18280683594996289021,16081707794618331277,6957484023320802568,17944838458488326367,10070204876125610125,13693439989075740895,16095302225105030648,1264931092662449847,12745223838973829344,1117982327393087496,18320504662783483838,12961302035740740549,14646143560993078456,9662719064863014072,16104300628259838175,17309268437549061855,18282326408642413421,9074942281365121917,9077259994060545901,67411049172631758,4465627852019275999,16080860768720445244,9078439773152869144,1792304977582140300,4503020360282836479,16081979396150405343,3312559015275592001,12329797984121236271,2945261635691652575,13053929446582385331,9407446951565364730,12889991125979965663,15057749668200439608,2945122189889632002,4723696604594273787,2395401939163752671,16078566600153637134,10075271393533897768,16104635731502049503,2561975426401620024,2387058122931697671,10025313908997091979,10049000676317164002,13249324190055063435,9851213894692245039,10047007576677288159,8326584747956943330,571574]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_43 : List (List Nat) := [[w46,w3,w4,w2,w20,w38],[w41,w46,w3,w4,w2,w20],[w46,w3,w4,w234,w2,w20],[w46,w3,w4,w2,w20,w45],[w106,w46,w3,w4,w2,w20],[w27,w46,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_43 : LevelN true s16_T 7 s16_d_7_43 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 426 [17420171901949502066,11492607673600298365,17665615079727630559,10227804255066030989,2914356029413711763,12938263528290197854,17789995392976042207,10228181872880571277,16102815971233701091,1017893638879539256,9076763766045597447,17443252873751748492,8379192420414444429,3325660009966221535,16076916625958756124,10229390950758480631,10231020117172675170,16076817738428900051,9281134739080476232,6955608274266474524,10230067900818425483,9551560962233583218,7545245375960506251,16097206332394530998,16108149421890498213,14462900508704885576,17431382592268844139,10046484993712788077,13177501096080760590,12884736822147412678,17435650271535947576,16100806243561488253,3596088228296128552,14063685318597709296,2160164176622646066,17527778799019488183,1396664626048097341,12957575153453469171,17495984133555588600,17451511087331300493,10230129629706786189,7922735053267504068,10052140920848572178,10054486646674708703,8470699935097261552,12853581983794092255,16768634005570817528,17540944640184839665,10364998836123977740,7577552156998207670,7953229312527156860,7971202856921904779,2052668808130781067,262772227696893052,4503023232256530655,17574609196019439839,472314293109592920,17535010556285783539,7923299451077853805,16117395656727256836,14951379786574119127,4190845200794061023,3311226674681791308,13958308050707100585,16090503359710671668,13309079039562528328,10849784]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_44 : List (List Nat) := [[w684,w3,w4,w2,w20,w57],[w3,w2,w249,w20,w38,w57],[w3,w4,w2,w249,w20,w45,w57],[w3,w4,w249,w20,w45,w57],[w106,w3,w4,w249,w20,w57],[w27,w3,w4,w2,w249,w20,w57],[w334,w3,w4,w2,w249,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_44 : LevelN true s16_T 7 s16_d_7_44 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 448 [1322691757039821490,1029936892899711778,5415171667728099551,2645550340959323312,5630459266705589246,10229052117169949515,5414067987904690006,16078810402353492658,2500108175519198659,11867237614423601783,1021000702110427359,17488245137081545397,3110670906015057549,12819230649067233973,2646608828514914786,13415753458717176331,3144275269015352756,13045609484115662005,13021518468172801200,13414916294263415477,13165908152149583026,5449988475711038640,13105262451655731423,10871473116273488436,12746825827573292854,6578540610803261348,11869633602678733501,13022904401121294923,11942373809118044068,13099365713598634827,4268223384797947332,5643207904606382303,6103879092516115746,13899439126685309909,17853876269259439607,16119647469424795392,12242114519644397096,1145759220981451595,6566445272910463216,13641603063330431674,3110758856143887179,4281633567166651211,6103876355905335477,16480167151015344654,12910214452679166880,13093570163460692768,4623794026325586006,10227868786943023963,6013636618948240663,6128074545238529205,12970450097699247467,491654153284]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_45 : List (List Nat) := [[w3,w4,w2,w678,w20,w57],[w3,w4,w2,w20,w839,w57],[w510,w3,w4,w2,w20,w57],[w840,w3,w4,w2,w20,w57],[w3,w4,w2,w844,w20,w57],[w845,w3,w4,w2,w20,w57],[w3,w4,w2,w249,w112,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_45 : LevelN true s16_T 7 s16_d_7_45 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 439 [10228995534772448075,14110867887261567799,14158744973150239899,13020668152311130335,5959587994658362037,13021235183195204427,5428159940050334386,13093288707419229019,1021013419539427556,13220603353526218827,15266979238040953521,12758182153761972020,3099477042962861554,11867752664684710862,12694273452680591947,10228995589391264578,3121757279390419799,6578452059806610613,4921109501351998795,13021728271840359499,8961386967873139378,16103067829171369439,3119634768334814535,3119634631828908875,17831854150888663883,3141135338608232333,3119634633300553998,17305973558593368752,17963638778302801805,3108484242222574909,7556939787965632350,5412898267450746043,4626814425836331,10042449993031086863,12694322623988762368,3119634769354884357,6558654687181024000,8133628334199283275,16192567047465497312,16185950774049308688,16206077849819909616,15266979238040953520,16334802620276662076,12715316121055206917,17838180152647315687,13288966355153280498,13030517596642545270,17344887649194570421,5947248849224403085,10229898576094879499,10228997153435437863,8608876398505577272,9862719816277746800,79774566758260]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_46 : List (List Nat) := [[w239,w3,w4,w2,w249,w20,w57],[w3,w67,w4,w2,w20,w57],[w3,w4,w2,w20,w255,w57],[w3,w4,w616,w2,w20,w57],[w3,w4,w517,w2,w20,w57],[w16,w3,w2,w20,w57,w256]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_46 : LevelN true s16_T 7 s16_d_7_46 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 389 [3124142254031670770,13187859469456202539,13165346285968622258,10229769240584949238,2195144642192602982,7556994604968882239,5134111789207744959,2370418936459616004,15807057321045189950,6567436687402464482,1319930404715999970,16102776557661021621,16111783765505696483,5812051400186686645,16553136515247657502,13023716190794059252,17492515028856452338,16074137300567391549,17910236465179000456,16103349304063727839,12877115032089784919,12876554072302466226,1841394680570492340,6561275942552714571,17553025250567780069,12707343904667617677,16098554411733922484,10513032509637576600,13361607577763374047,13093290372052123127,5412854729652089522,5416505625625176875,6570286319985341739,16501668921859958107,5412050862900612592,16501207108181240619,1132057156359421889,14379413252833665136,13020668148826637744,6570283143029501954,512859388124360928,16080994235115025074,193705546227036568,5414068013942914603,8552912239968796146,17488087767326383986,12271088036955789709,16101136393985899083,16551259383161863064,0]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_47 : List (List Nat) := [[w16,w3,w4,w20,w45,w57],[w16,w3,w4,w2,w112,w20,w57],[w239,w16,w3,w4,w2,w20,w57],[w37,w3,w4,w2,w20,w38,w57],[w37,w3,w4,w2,w20,w57],[w41,w3,w2,w20,w38,w57],[w3,w2,w20,w38,w57,w256]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_47 : LevelN true s16_T 7 s16_d_7_47 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 429 [17502603533647142741,6180447875287583117,17495311073114999566,16078626675263045181,17564828652672306584,8326581043833129325,11940373413339904587,1034347197099801163,16071814298326767839,10229691867763818920,9750388536019236808,11015646390403705055,13280394051792079218,7743579435460779815,8265715392818886072,6525144687252704759,7740429435381187973,10229791659499370360,2916799780630851690,6378604895802668891,8986889685694966635,4619412943219898039,7743579455112869636,13166110267677734776,13092722965105455650,13191292190567217828,16419889092657051318,4098121601154485802,13412479118560076475,2500108514842813106,17917816696663319986,1322590419487267469,5119371077475837362,2962794481103462215,9619116932359647970,18075916161939945695,13321641710484908685,3138431362127492976,6561229684908108587,3038277056722578254,8584619738165732319,16869968664931655538,11718962350914594225,2500108166879919602,2500257098277267307,16337418008835710763,16100621255650778785,6597195898952266936,16072831407230049835,15784036447928]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_48 : List (List Nat) := [[w3,w4,w2,w20,w38,w45,w57],[w27,w3,w4,w2,w20,w38,w57],[w155,w3,w4,w2,w20,w57],[w334,w3,w4,w2,w20,w38,w57],[w3,w4,w2,w112,w20,w38,w57],[w239,w3,w4,w2,w20,w38,w57],[w3,w4,w2,w20,w812,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_48 : LevelN true s16_T 7 s16_d_7_48 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 484 [14258394487420419034,2779247832264059442,12554030086241106143,16882795760808529402,3144275269015819696,6510156530550356954,14463556123344480858,13514733728732957603,6578451923676280155,10230555116547560747,13321417594342435803,13414916363911765503,17502319160413500082,1126402243724774541,16116751141442633205,13452033146324123304,10055962587019496340,3210491166442805835,1919582704151808223,2173931623266447594,13021518793559202635,3119598481070249141,17556362482313546539,10871534797326593853,3119592174721163135,3119634768730999595,11208890248350870347,6669261826092149323,10228374652895807711,13821796546421677964,11280937387169330613,3143689202881706207,14474476606615367723,18054362063440229564,16882866129556831735,5430371358362412401,12095698781353954155,17045546579077145600,13321497126863592946,13198743521296113520,16675587739566265778,18431226990230736370,3282548748107845005,3210497781308100090,7772243150752315256,13166110144890199854,17438061883616497142,16336626387578211725,16095176725452140976,12996081234100928184,4435471368787767362,1985515075119628151,7717880051216514551,8611947775712424679,7727488626404608223,12877673992562964151,17572900231296558770,16145527879694677941,12877676697178136689,484382162584011446,14667654636936290395,8205646964382797306,504503231098929632,62]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_49 : List (List Nat) := [[w846,w3,w4,w2,w20,w57],[w41,w3,w702,w4,w2,w20,w57],[w3,w702,w4,w2,w20,w57],[w3,w4,w2,w383,w20,w57],[w847,w3,w4,w2,w20,w57],[w3,w4,w813,w2,w20,w57],[w41,w3,w4,w2,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_49 : LevelN true s16_T 7 s16_d_7_49 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 401 [3098495099727638544,12745304594559574096,18210010285830218210,16167407051553664093,12838370695329095331,11723636048498069026,16297162744131627563,5452253153675911824,2500191270276375131,13033983973773159198,2159433000152673829,12851757719746043897,5119142380278194469,3138432667534024519,12527008296996938978,16102617778994339751,14962282541626994920,11650691150706789288,17813924413594394426,12990878344126335597,13093286497278407348,11724192210574684850,2173913894453230923,8812170691018992203,6578444819850390091,17830569919361206794,1216058270914985613,16113884993161210624,12745304594630706664,8073119695393169890,6773952729210597600,4626815447149419,11474593210183589370,193754968501525451,7722383821214711899,5827781414772998187,16114126148245652912,11561550179267749608,17359781235016915167,10230555074333357709,6771993131536736110,16104465389020115596,15328647476644016550,12199025103122642363,10230182599310680505,13730902103602814878]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_50 : List (List Nat) := [[w27,w41,w3,w4,w2,w20,w57],[w334,w41,w3,w4,w2,w20,w57],[w41,w3,w4,w2,w112,w20,w57],[w239,w41,w3,w4,w2,w20,w57],[w228,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w45,w57,w256],[w27,w3,w4,w2,w20,w57,w256]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_50 : LevelN true s16_T 7 s16_d_7_50 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 447 [6582938136078365370,13428372681056735925,13351848711024251106,6531255031593809590,11868310318896177066,10228160459764251195,13377020527466138468,17189671186514062081,10375886662754082976,13093582395527551789,5448204218971060646,6531814004641102411,5410650502213946187,17933233345836078266,16072915752248538993,3124167388773774056,1028798421679496004,17833015524986920967,6599377328757483133,17933135218214398763,16780300700087803795,13220716288957872024,17239200695692531382,10228154921215243698,1048766389112490942,13166400954629520567,12927546982040355846,7751180843508001654,6510848425730131639,17868277191808514271,11267435590533691933,18156507842838395103,2656998422818554189,16095338701529658385,16311558213610645409,1018861209213570547,17933244625139655716,3043059233611263567,3776232257348301371,12292820505785327530,13414916156825492413,13022803798760076466,11936048274143394723,3503224031159470923,4974752470405865386,4946652096841663547,2644940134207763530,12745954796015978975,306327562902418867,11796134982744399785,18060374029645777375,11868028118321790861,12275223078207441678,5412106928534522335,75]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_51 : List (List Nat) := [[w97,w3,w4,w2,w20,w57],[w3,w4,w2,w112,w20,w256],[w3,w4,w2,w402,w20,w57],[w118,w3,w4,w2,w20,w57],[w3,w637,w4,w2,w20,w57],[w3,w4,w2,w119,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_51 : LevelN true s16_T 7 s16_d_7_51 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 418 [6578381067373308442,11867033154201238059,16072969980003542107,13062044598355535625,12151239168121549492,5532073179052194379,5416470963278044974,3169772874927581995,5407098726233977316,7743775862155763534,18233349773982723963,16076486579249209501,12684915215229759508,8480482117731185878,7711768766928849375,17311915365450354167,2422360254002954653,17502144001222767024,17574226200344445085,2160156804433789341,1864298509559823322,1246927121838315446,13414999979620977019,16100823808532133554,3128597341841831608,4806102586622533419,16109831030992493086,6636581106527107609,16472532042132790777,16076474862374962615,1276793446155025689,13089068759290436459,8114906166232980977,11381822513231488090,13731377075308639297,3333152672271244204,12877676697178630111,4656152597645932210,2467484523754832314,2716398992899702304,3017146129601733668,16072901916555130273,1301859542173659945,16115051407276661538,7737920764068431145,16115204046233841678,12257227677933219745,16623046112887000563,13020665961972752128,3124173516400014002,16162058978370696372,11532210902424069297,12712270482278842443,13270382992550049189,230]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_52 : List (List Nat) := [[w3,w4,w2,w20,w403,w57],[w3,w404,w4,w2,w20,w57],[w400,w3,w4,w2,w20,w45,w57],[w27,w400,w3,w4,w2,w20,w57],[w400,w3,w4,w2,w112,w20],[w124,w400,w3,w4,w2,w20],[w3,w4,w2,w225,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_52 : LevelN true s16_T 7 s16_d_7_52 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 463 [15783742280427055979,13818697166053309882,12723405580133100310,12878654099601424614,13093849447265383094,1038971435946306370,13090602782491795360,12011314189901866678,1009059963653190368,12702040685056580459,7716564098597197493,11145227078770305806,16069097116642514143,13165195176227290215,6515419975698003365,13428331572729590240,3110697800785669026,12725487674128249520,3017306226056814758,6532235825136706468,720639573174640549,7715684283851387066,5412749107752029003,15455775882410696178,13022803922080455594,4170231248923108531,11381785789475824579,5132378716440747859,13445138812014430724,6570135664320446630,5425609645053651755,11937417888811058240,16090037221504973402,12949179663749346118,16114897589990825460,1027067429201644345,409927819354300160,12817476115289365262,16068992724053178230,17852010397994716217,1010407715344420189,16105963492895031387,4930085113420547129,5021764664519637471,64294425272713278,13188429427634105195,13118892853545317094,16623302856224689658,4170158386322563317,6070278826493650107,17745130255932156591,17751621785752646253,16075455900250212221,13020674373946595656,11869882938760571813,6789703469686395109,16075065258870175310,17610205519315525433,17530788372877939869,22714205341]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_53 : List (List Nat) := [[w3,w4,w2,w222,w20,w57],[w3,w2,w222,w20,w57],[w27,w3,w4,w2,w20,w57],[w727,w3,w4,w2,w20,w57],[w3,w4,w234,w20,w45,w57],[w3,w4,w234,w2,w112,w20,w57],[w3,w4,w234,w2,w20,w57,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_53 : LevelN true s16_T 7 s16_d_7_53 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 397 [1347109874620386091,3624830097333227051,6505695052324790204,1020992264757521294,12746641785284864843,5644780406514060885,1021009982300834603,2184781293050086064,5617752211509160779,2801024967049011010,10228369505363877748,13021284711663920564,11381357887947453618,10853448161425323908,5416601898122417101,4877558811937600859,17950878325349038921,7922810782133490580,11869882361470967745,16547524588836534859,813426403133963156,16526818662277644558,1034783236582280709,9389426544495798859,16173673039382770911,9102303319997226576,6105373324242448864,17952719828030823925,18395480325967421261,1968756870476662173,5250976704603203295,16534013809264555356,11869882938760602801,6475988954695162443,1987184045329849842,6475924593128108473,7322282999100858261,17975757391740664214,13446142602704028829,4941862254254115732,40783706339710277,1051754982146963845,5323003630826088840,7040893673691790771,12805623919058377183,4268229490963532662,12950481018247906368,16760318383640261041,2448]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_54 : List (List Nat) := [[w124,w3,w4,w234,w2,w20,w57],[w239,w3,w4,w234,w2,w20,w57],[w722,w3,w4,w2,w20,w45,w57],[w3,w4,w2,w20,w45,w150,w57],[w726,w3,w4,w2,w20,w45,w57],[w366,w3,w4,w2,w20,w45,w57],[w366,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w45,w839,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_54 : LevelN true s16_T 7 s16_d_7_54 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 460 [6074135763310976505,10440756348128721301,1949659900788989932,6304460833133207033,6985566169746347883,5322983241534774969,13150768112197342141,14239810845766104705,13063217976113125509,9758035661895441292,12747562163417729503,831346823896515585,12848500585441938187,17428705819286000944,6475951781753107257,858813073592786430,1182721616365374963,16096641538919903499,16097578785706307145,16083211009717645929,806338302059427541,11015535527431172575,13423900758469817037,14552221933146934180,2157418418651478795,12732714857322449883,18017577406720880819,17343568687176242845,8443675712179383629,7628881212419672843,3678163941448528054,16071993232155203039,12880870128122804329,12733430065376108016,3799530315231506611,6168230643536956245,807053863354831075,796640313152156063,1024685321913823711,17552390265578100959,17580828767685907869,17428706011093644957,13648685522400497370,4383041673271401266,16074296726841535985,14052162578461953641,4292738858915933234,17644889093642014195,12024545506620157436,3687328302260281149,9119211760109169915,18096481393651081004,17328126505980215219,808288322888603549,13447998807468608314,5452218276702310580,13382692214163944634,4254625369800199072,41914]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_55 : List (List Nat) := [[w420,w3,w4,w2,w20,w45,w57],[w420,w3,w4,w2,w20,w57],[w27,w3,w4,w2,w20,w45,w57],[w27,w3,w4,w20,w45,w57],[w3,w4,w2,w20,w45,w57,w401],[w3,w4,w20,w45,w57,w401],[w552,w3,w4,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_55 : LevelN true s16_T 7 s16_d_7_55 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 429 [1055338654618590714,11939294079715338463,14567451384897993275,7924481426576547314,16903854358970032106,13622064148697627600,16115702316545651642,8609157677179979385,10925155113824132599,3144275265475120683,3121756689538964238,3099237591479757659,2656891008663141678,2706086027442647758,8278385579481767467,16691670952990886699,1032655431115944113,12921021623352113931,13423911834189967536,12948100765451609508,1655538634873418672,10230427509891653523,14103404031413116854,9443471866266868885,12912014416998977017,6404038946736205299,1006980087724695443,9443474996959316867,10644554944882883387,5814346178775169819,816008099863244979,6506475206706771211,5815566787369306926,17347436814366383605,17343513756059826077,4662396173037541533,12988578730070444804,5328668983782585408,3678045828765928947,13885661419921431611,5328815765260808373,12948908585986072347,11381652570149995459,4268120099437733208,12733302916427488092,12720590817559950784,14522383711782421424,5767804950288047605,17574673701738766142,16093024608611326109,17416750875535564681,1629724438337373005,13097512022287792955,5450686283925812675,12803986236277236922,15646627836851]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_56 : List (List Nat) := [[w334,w3,w4,w2,w20,w45,w57],[w3,w4,w2,w112,w20,w45,w57],[w3,w4,w2,w20,w45,w57,w123],[w124,w3,w4,w2,w20,w45,w57],[w239,w3,w4,w2,w20,w45,w57],[w3,w4,w2,w20,w472,w45,w57],[w3,w4,w2,w20,w472,w57],[w3,w4,w2,w20,w45,w57,w940]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_56 : LevelN true s16_T 7 s16_d_7_56 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 506 [692984844097991435,795831260979441850,16071951968573168095,4662352271384638361,807564168968536240,16547555763505128203,11087614139593085104,2157299036619584437,16084212303162171276,8781874065325929333,14307371382035738096,11382735769022994655,13321555173863017353,711417796303425018,16116586398680849906,10995550978276546953,1975002098193522446,16125593610794408415,11384987569992105369,11381638258935957514,4223796888301596921,17560587965504109312,17526672158921267101,5437735271296354973,6031795699513533626,4308918577931531531,4254386455942638047,13043624862933708859,12947849707241343827,5452252984382185267,11886043248496522585,3310396112675748667,17560231896749419391,4284813766689491069,12948105370780645855,11380846666563433923,11380661190816447402,5419577337368671162,854168736439290794,291402811788973339,16115286402980462603,13831081996005013953,1764846209345232380,18138492735659534559,1982068131042664077,12294250562037188654,5740364666277322555,9075662794155571972,13158941639364435815,5411793980050890555,11381638278649193658,9536899453523278711,6031895080098379067,13297404819472595723,16085600387195007155,16085465935627140777,9179477264943001785,4268152685050007024,17243710354731843064,72543436460905951,9490131210091290398,17744428665912312031,2163328894846938765,5781359373192595935,16163604458926284272,5782710173997506034,807001119257124608,7727063364411712267,800246160916444855,13602465024970537774,17343513756867141104,4661429982747891869,48234553524]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_57 : List (List Nat) := [[w734,w3,w4,w2,w20,w45,w57],[w605,w3,w4,w2,w20,w45,w57],[w605,w3,w4,w2,w20,w57],[w3,w58,w4,w2,w20,w57],[w58,w4,w2,w20,w57],[w306,w4,w2,w20,w57],[w3,w4,w529,w2,w20,w57],[w3,w4,w2,w20,w45,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_57 : LevelN true s16_T 7 s16_d_7_57 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 422 [13022902362194025971,6141596802986587475,16085462636018514511,7628881419294341874,13216723756497367996,16407092517018745718,12951983864259260593,4254569088023174643,11580077402519484895,795937889176566239,11087608973748971999,807001106449215666,5827423231957590795,6475907466280349874,12946123844400373941,4295857559785439411,409846121886511120,411430518410572464,1011262483781623280,3508501081450836467,16069034089486962163,5827517939331236438,13730897268090572274,12240640853769159136,5425463868852856075,16110306029310272997,7962245393748552244,17633526949025949407,17435368635364238701,16098255369337264253,13020674169307969624,11213384064680660565,13393430522328577773,18210832061143162362,11867518717433797533,13393527558732298827,2062068954242457086,16115073475781831243,4367927037720916681,17782990192529164767,13423856481000717469,11285446607920319396,2074435104578128351,6797587763724354814,18431509157346396639,3103229393869933981,16103943515020584267,3129537029305433301,6581360928840436510,6569427005679020885,8495199244947468331,1032009676753619742,17080767563673325043,13177316154766471435,13642813317576056630,3145118627014160613,4492986749000768331,6653405022842931679,12729951267236148197,48380513027]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_58 : List (List Nat) := [[w3,w4,w2,w20,w475],[w3,w4,w2,w20,w188,w57],[w3,w4,w2,w20,w188],[w106,w27,w3,w4,w20,w57],[w106,w3,w4,w20,w57,w401],[w106,w3,w4,w2,w112,w20,w57],[w106,w3,w4,w2,w20,w57,w123],[w124,w106,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_58 : LevelN true s16_T 7 s16_d_7_58 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 449 [16119577075409201739,3336558052711988532,16475498168622111199,2185576935703469649,17367533705383134175,16145454820483984733,16501241183917665778,16069600325472593073,5407184904580170713,6114163194132292864,17501059120356147246,12746594791143267741,5619722535593884324,11380874838299500531,10227848055568850813,11383422328134296933,11381692522358066093,7898747334157198669,11408561099090294096,16135726733756877279,5408433924313423833,16978203053600846314,16070055103476419355,11199873625863721733,13424005143469743899,16508949085575334820,16957545312670340553,6769830389894326859,9790686770952149824,5412937491091757960,5452253469757646010,9866009212245375146,9287986700363229663,17850168623221153272,16107292754134686877,17296090071489808809,4465429986176150813,10230090853066858468,4441877767585577190,9842714111637424216,17910447279360047241,18130925635230002845,17050062751626086879,13851730066518275947,14196856333286510156,17922602395935986764,17792430785155550460,13424004244890943133,6684973869657469873,13289733242818128844,7969647220564364942,6434423733585832415,13605014409661095621,14901225751911988938,11055061015994432190,11380855804559113019,12141140265760055149,10643054170648526863,11384740232259378155,2222]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_59 : List (List Nat) := [[w106,w239,w3,w4,w2,w20,w57],[w24,w27,w3,w4,w2,w20,w57],[w27,w3,w32,w4,w2,w20,w57],[w3,w32,w4,w2,w20,w57],[w23,w27,w3,w4,w2,w20,w57],[w27,w33,w3,w4,w2,w20,w57],[w27,w3,w4,w571,w2,w20,w57],[w3,w4,w571,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_59 : LevelN true s16_T 7 s16_d_7_59 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 467 [16107124639683347717,15699490614445732297,47814524546807472,13153864282263785032,6380731918351383204,4890774856792591493,7556910805470436863,11001904602019470991,11159530626232851673,17986818218271248203,13375385088323851821,1842246984740543987,13347277935387167777,10446626248996786995,14060130228959930099,18005173279024608052,4148009567906291506,5716487445310776499,17357973016465323321,5491228692767305117,17527045337214213939,17462108548168090941,4519045521317508445,11382201431760013279,17091501111324650319,1374955642868161011,11381779743548388763,18126413222368297071,5512579618636881740,17994829260765346271,9195773862173998493,11167202627684989407,6769113974568597785,4148863347269278164,14960388138578712175,13347277938438673609,1267375388971602739,7147833569633498003,13375402680549760822,4129612889245137572,783402033145426741,3905633574569684464,11381152470791003638,12876559141471603919,14383928451427315940,3507731753972222795,13177322150687887610,11906297583572979199,11797830881925375322,1093859746017566539,6966491040872862389,17637297766538127947,5632602965692321373,12877865199623910074,13054628187804448178,4805388436640019890,5460506771535868971,2094412745642]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_60 : List (List Nat) := [[w840,w27,w3,w4,w2,w20,w57],[w793,w27,w3,w4,w2,w20,w57],[w793,w3,w4,w2,w20,w57],[w27,w3,w4,w2,w20,w57,w753],[w955,w27,w3,w4,w2,w20,w57],[w27,w3,w4,w2,w755,w20,w57],[w3,w4,w2,w755,w20,w57],[w27,w3,w4,w2,w20,w57,w401],[w27,w334,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_60 : LevelN true s16_T 7 s16_d_7_60 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 495 [10228213764543171403,12036678401450199838,13423886033442698170,13154445604732768946,10716776230821645131,16116495450668374603,12533721520326420746,4123392470922795424,10428547891585920505,10605987688259468046,1216201344865571001,12817491577202017712,759383446449554869,16084640363943599600,4054611387178760784,795871458829922313,2164442575221088152,12896584454025871545,4268123232518774259,5314438822591413084,4265075832143274932,11868023072524119539,815345809777474123,10384897998333776053,1936279098207024019,12939848577708849553,10683076372640216950,4292134486752812859,16085713955761420767,9520111555202757386,12912292868944232600,5411494913089462067,13045612762344957114,1962250782476090240,10439337271812365973,17298470976639798778,17961726520918557101,1009200899473240157,409874869526967224,121686109125996976,8907539864402059038,1936266620405547088,16090804033446813189,5452252971419764250,49790331886355723,12990989414172007135,3508498600799629488,13045571669788506699,10426425632590377392,792797735762725659,12901459090017110340,1027014290570525348,18017577406760157195,10739766748262334893,795907527741726475,816049493810130425,13482333990837702837,3]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_61 : List (List Nat) := [[w27,w3,w4,w2,w112,w20,w57],[w27,w3,w4,w2,w20,w57,w123],[w124,w27,w3,w4,w2,w20,w57],[w239,w27,w3,w4,w2,w20,w57],[w3,w4,w2,w374,w20,w57],[w3,w4,w2,w862,w20,w57],[w3,w4,w2,w20,w835,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_61 : LevelN true s16_T 7 s16_d_7_61 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 410 [10860279557890481657,10738064294433299023,4331019801390369033,1936436012401947065,1986871248496334013,10781808793073891807,1052464483464122005,4291822640023451931,4619301491167423451,9075804768264993540,5450690471648277305,4292129505103897530,4997105841903612857,11868004380820148309,6167980603426297018,7758464081552716009,652539301497236343,16085531299392395999,12747785347316423481,5616467665489080755,13045533204145288116,14635484506970756019,612676325025216363,12954849903589306436,11868033108550359937,8421490776263775418,4251501805871423328,8754417586553251167,13428409364771025381,1217384471356744882,17559582086126702821,16564022905906026317,12533542026684379139,2184776540787245090,17514300124206117163,8552457042165438285,12818008586420351083,6561269679643427508,1020992390167900389,6569444721694550859,16522486897150701792,10402737298070650353,5617027991486326239,372355396690590551,6455873797880209211,12878706464863701790,6691874382059120052,12987006951701349349,67]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_62 : List (List Nat) := [[w863,w3,w4,w2,w20,w57],[w334,w3,w4,w2,w20,w57],[w300,w3,w4,w2,w20,w57],[w572,w3,w4,w2,w20,w57],[w3,w4,w2,w112,w20,w401],[w3,w4,w2,w430,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_62 : LevelN true s16_T 7 s16_d_7_62 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 389 [6771569606213164825,11725784957898645310,5279256740462545707,8421610242209106688,13143438007184940531,11869882361629368067,1011404465163488160,25615382708674305,4997688396114091819,5322988715216145925,16082887857459105372,2184296693764143220,1032536328210004555,12877809444065698820,16105206757905741238,3712337773082917093,4990304921372469983,15122862610391438420,17552583779805224762,13216937004801240669,11381583501539634038,17502267172261328968,3128641725432902317,196517204308410638,7714150950531455787,7723158081991165364,17787658181213399627,2174052787919568477,6385535047755293370,12818584491763477067,16802364862629328758,3089437106304114440,16120439091706060559,8555479055162522629,4242227037554018155,14028135477387160321,5997351423445956688,11382963085950705536,16448181522806348590,2159594181970079219,17742738982855434221,10258629408682111917,15014434311616413177,7771381114175620575,10641428363873056439,6607816349126900447,17895367886427828919,6388529778070075549,11384670909149473247,16110477438295334903,103651611656730]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_63 : List (List Nat) := [[w431,w3,w4,w2,w20,w57],[w3,w86,w4,w2,w20,w57],[w86,w4,w2,w20,w57],[w978,w4,w2,w20,w57],[w3,w4,w573,w2,w20,w57],[w3,w4,w2,w20,w553,w57],[w3,w4,w2,w554,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_63 : LevelN true s16_T 7 s16_d_7_63 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 322 [12935709827385989912,6587406651661970193,6117110987332909144,7743776029371483461,16076584731860082168,6773138823536571987,13216914258604071681,9934802121246862198,16461129366703218160,5425445929573658098,9601100865632252394,2404348635211138271,15201589373385500127,5416601898122474484,16406039862866666843,337196749846166239,17574194591197907679,2182640140145725906,11867517655731265365,3795956464328004794,17578363347927321311,16092802147923833317,16501468387485834377,16335088417201462817,15933265658134801170,17502130948233659615,4806662289600350845,5416516827611194686,3334269196640652843,12818456603055314267,17835625731859987108,16097182219182485853,9560563328446495364,13449069984785232612,13428409364771027620,12271110792860212802,5395194353416267083,16113287790186507770,12096438016304609412,11940365025531338322,2184778714316426027,12564631603132664287,3044]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_64 : List (List Nat) := [[w334,w3,w207,w4,w2,w20,w57],[w3,w207,w4,w2,w20,w57],[w334,w311,w3,w4,w2,w20,w57],[w334,w3,w4,w71,w2,w20,w57],[w334,w3,w71,w2,w20,w57],[w3,w4,w71,w2,w20,w57],[w3,w71,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_64 : LevelN true s16_T 7 s16_d_7_64 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 440 [16124203812216910816,17307584803956067658,3377724113613997,6105373324436572939,6122044685409006916,6547952589467553347,16275784736834784769,17570879653091139376,17308708715515375453,12535122270377491069,3760846261552622373,16088456504564199732,16097463712408876692,1373965320545699317,14474564856734044352,869125256962244552,16068856716954972355,17510142333332543322,18428765822468010541,11938462276748613037,6105373328740298224,6726934443746866500,3315494509630983747,13890418400874590214,722181987519647247,12263302244338719455,16865425448538645501,16092563363837358033,23720466218721898,1012547813101731915,16172432583274617567,16165299162559458800,4182449488329157168,7921840497138500831,16115967298092720246,3314853884867946602,3169737032186408458,16080965460277591342,17892238115022879338,16070733990657908732,3143761829118739879,12151789863042318,3117253671155863083,1021110598747140788,13092726089912707807,340596041822045618,7700882045778963952,2170166532849709758,670467157689279199,7412767341453645279,16081125815990743160,8264152696927465594,12035899551922118560,15672402008268544]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_65 : List (List Nat) := [[w334,w3,w243,w2,w20,w57],[w334,w3,w4,w2,w20,w195,w57],[w3,w4,w2,w20,w195,w57],[w334,w3,w4,w241,w2,w20,w57],[w3,w4,w241,w2,w20,w57],[w334,w3,w4,w2,w112,w20],[w124,w334,w3,w4,w2,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_65 : LevelN true s16_T 7 s16_d_7_65 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 449 [18230607441877135392,8853810814319884511,18179639737510202884,10727350770903332019,16183243188745920305,5412781208571667632,16081796485696146187,11938463120909928058,1080941623696350976,16086311131178053113,55342781679208314,7412792692855885299,4991407906646280970,6125062266600606720,17586434452997254644,16081824290928838925,17479842023253787554,17413077781924770141,17422084958077302701,7412901959098685357,544369064426802875,10446601673198323983,13797585992769665247,16934291659365781746,14022484215912513771,16959652513539272188,14897538412937436356,16999684013913149116,13068559770758384351,12533606013995051854,17323904110775103493,17318502203593348781,17356902688178010029,16083632860482795437,6506475165817107701,4924877457440245060,10006749945740177589,17506758208830516997,10006849585601503001,17573573427281656088,1576041401671240237,9074783856933056664,13776277719903222154,17073974638770138005,122072862661840377,2163394995548774233,16085061238249832885,1953167004724544665,16174024891137372384,16437578416713543155,12533764400937455616,5717304468890050600,12533526946383089543,18056302844275908792,17471960550897324381,5754630517198555252,17870372245753269751,12534332164704590237,1028331777059407048,602038784412877893,7700998019594859231,7470898622775353209,17309776454818398436,14319044062338857629,10727527299663770558,7743585473026678267,269868251845719735]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_66 : List (List Nat) := [[w3,w4,w2,w112,w20,w113,w57],[w3,w4,w2,w20,w113,w57],[w777,w3,w4,w2,w112,w20,w57],[w3,w4,w2,w112,w20,w121,w57],[w3,w4,w2,w20,w121,w57],[w3,w2,w112,w20,w121,w57],[w3,w2,w20,w121,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_66 : LevelN true s16_T 7 s16_d_7_66 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 455 [7922078692514705632,17919243374518460551,17828474048324956283,11159640166325342365,16104953278885375474,59301015486171186,8018266469149683899,8565598034293914444,1382027737591451208,16133369374360919931,100731785125015699,12096395592270330670,8932764481040670473,16103724987083696351,8875338870908498680,711492886526091099,16097446149733943230,12536925009091622553,12536106974236767657,13478881020986914249,7925080659867871967,106762239909688456,475937952193241019,16069260259356441520,12535887723427135658,8016851397812714266,1157671456171116476,8872338084965965947,216308030670286320,12533599873894951647,1010401566180180210,12717013806569322317,526208704722106231,526209832589486862,12312610548379223822,16102480420199390983,4613294262136633770,12745202644067773255,16103498585854883026,16334885630523195028,483973178526214928,16337386178816485343,3315408765366482128,16336010633890172459,6569417807984470864,12745305052859773995,17452257246958499250,16073218285726370349,13933573837025182378,17297388145586384377,12533758203627870061,11383130609815691498,16068856312267053177,1010412496981196858,16090800420758542201,11736155426512572169,1575989724715409321,17488236818724773373,9074887900124953517,13461732052749384394,12877790105232777906,7881272788178]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_67 : List (List Nat) := [[w162,w3,w2,w112,w20,w57],[w3,w4,w2,w112,w20,w72,w57],[w3,w4,w2,w20,w72,w57],[w3,w4,w112,w20,w72,w57],[w3,w4,w20,w72,w57],[w294,w3,w4,w2,w112,w20,w57],[w294,w3,w4,w112,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_67 : LevelN true s16_T 7 s16_d_7_67 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 470 [606663698067180907,678721292610695245,611156039153091792,11880372680301141762,16086307524189394865,12533600250954187962,16069011256005689451,8912045183809225018,624362029487981280,9779622526344862431,624883854142633695,16071884353994992351,7282575394145466,11383144963813345310,16150943937146689705,16106179535268479922,16082600621284133306,16072039810682601312,16081777825370125874,797982031205780979,12730460031162069727,12433778722523803123,12168597278395260683,9509596547257334469,4252163699360074587,10997210535386120251,3317476028596526584,815349994499890187,6363780750587397508,16189407052641053696,17942405434177072624,13523738613918939725,4471642180184488671,17342252392146053855,9920318982609460141,79339661877426911,10439441495873313838,5624638451717151199,1008049491988855519,16089758313597611050,12537945354838867733,17708202860418359052,16117514993076598637,14618592373152334296,16071875649935899331,426117228553698362,12535910696954649692,8984109203581493084,4866666097810306923,16105118619419314767,7177294185013049138,1005016160364162544,274802060942772405,16109622757627561221,3315558480261778329,12535784993711915243,12536837049170976668,17344784902392772812,13375120970959850413,5827391849876095128,16191863375307728123,17942423026365214192,9718487139999504973,17314950418916851201,5827426530631904173,16207098270581719195,12363542001]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_68 : List (List Nat) := [[w294,w3,w4,w20,w57],[w239,w3,w4,w2,w112,w20],[w239,w3,w4,w2,w20,w57],[w3,w4,w2,w112,w20,w123],[w164,w3,w4,w2,w20,w57],[w545,w3,w4,w2,w20,w57],[w74,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_68 : LevelN true s16_T 7 s16_d_7_68 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 392 [1602706124877869029,146049307914970335,13810252036572635115,1062480096453610404,61606933849366286,5021764333329899310,1006325010764193550,39867053652179123,16116779948576250591,10029761872866611749,698917708139303904,72308939711969598,193754844065354975,5827793836089301774,13217931553884340708,3333152713341868940,2181830702111880880,3332714584049622520,16132788864743602027,16103093192956444322,17966932525312769946,12534332033572260429,12806794164502489901,3334752206602350070,16982504350884813535,12240661658421742303,4961523329395498481,4631629919281667870,6587406651661970206,11362011053859265247,6618847948857596639,10182059486103434719,1487840725856738015,13165912281163316801,3313998702086139389,16139297966610702091,5149267225105772724,8554424174794628958,5376726595029321579,12534332370862991839,1021027573270963245,13046413148363099713,12996028440362792370,18280649777770868293,16081865016191163213,16879001805934211511,3533951609385987649,7715550366346894047,12746413361213912923,13838307790504517456,17540244476560430172,17523984296108067597,9075567164478663501,13216788058582248235,14725255588925793398,4961523466688326111,30]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_69 : List (List Nat) := [[w3,w199,w4,w2,w20,w57],[w3,w4,w865,w2,w20,w57],[w3,w4,w2,w263,w20,w57],[w3,w4,w2,w112,w20,w57],[w124,w239,w3,w4,w2,w20],[w239,w3,w84,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_69 : LevelN true s16_T 7 s16_d_7_69 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 370 [4818758602870665444,4464108329375116787,12374271041715809056,4464726081814558175,6587406651661970236,7218707093260262111,5974833178520644319,1991681416864806879,16086366663199289771,7743578281490846659,16115460552538402375,3336915396646008745,16335939992655071967,12011857830560839346,5795563953826278174,11665080479408583396,5959357550169893675,6569462315265691179,11939856642682346283,11460313838372906014,3310340558783721656,13033195129516657508,13094179831439351606,7722395413679355766,17027625768012920667,1273938971683674591,5817606043612345316,12818461580018628076,17298475381523134326,5295044559654361405,193754871402770478,8552341947376122079,254980066494007147,9966342851628009951,17600153381056294473,5669456091086286509,5616128020880296676,16076450678002686923,7714175485996894442,5417259992410319735,5935175538696258527,16111464349568825017,12689804586351721129,12689738230925471761,18033221053277138945,7714105067612891949,4735709478102002551,7650405733040564]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_70 : List (List Nat) := [[w3,w84,w4,w2,w20,w57],[w239,w437,w3,w4,w2,w20,w57],[w239,w3,w4,w771,w2,w20,w57],[w3,w4,w771,w2,w20,w57],[w239,w3,w4,w2,w772,w20,w57],[w3,w4,w2,w772,w20,w57],[w239,w3,w4,w979,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7_70 : LevelN true s16_T 7 s16_d_7_70 := levelStep_fast (nl := 2709) (nx := s16_x_6) (decHints s16_P 422 [4818768235751846112,17417112867281173692,7088099284559584077,16069335527129284635,12805348612747757239,16924346096936726002,16127018623215541083,12978038980121574890,1274834829356761105,14652617504089615856,2002779731337390303,11384160733781668272,18207472758595525566,5616463758359468827,144592436280234093,9707358028161549827,12689811259978148575,2002927753076149825,12689736491782483995,11536821152641662465,16102562252299699888,8646941484628603130,16160049353353984735,17487774406219575408,14698427509321117613,16180164557807202331,12682893286838084272,5961092636011922098,25661788371245867,12250329748674927403,1945685566047313664,396461765757612080,13266227371886706747,9225653525474142977,9164854988713761604,12768561511460298545,3745551441857883632,6372016985495094495,6595533798467165955,10228152733606292235,16157572966812540765,13612657148237384577,13007534096346296320,15771339836944482384,6925129464816055217,9606313923582406816,10139004498950074848,1964836106796445723,29815798957120]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_7 : List (List Nat) := ((((((s16_d_7_0 ++ s16_d_7_1) ++ (s16_d_7_2 ++ s16_d_7_3)) ++ ((s16_d_7_4 ++ s16_d_7_5) ++ (s16_d_7_6 ++ s16_d_7_7))) ++ (((s16_d_7_8 ++ s16_d_7_9) ++ (s16_d_7_10 ++ s16_d_7_11)) ++ ((s16_d_7_12 ++ s16_d_7_13) ++ (s16_d_7_14 ++ (s16_d_7_15 ++ s16_d_7_16))))) ++ ((((s16_d_7_17 ++ s16_d_7_18) ++ (s16_d_7_19 ++ s16_d_7_20)) ++ ((s16_d_7_21 ++ s16_d_7_22) ++ (s16_d_7_23 ++ (s16_d_7_24 ++ s16_d_7_25)))) ++ (((s16_d_7_26 ++ s16_d_7_27) ++ (s16_d_7_28 ++ s16_d_7_29)) ++ ((s16_d_7_30 ++ s16_d_7_31) ++ (s16_d_7_32 ++ (s16_d_7_33 ++ s16_d_7_34)))))) ++ (((((s16_d_7_35 ++ s16_d_7_36) ++ (s16_d_7_37 ++ s16_d_7_38)) ++ ((s16_d_7_39 ++ s16_d_7_40) ++ (s16_d_7_41 ++ (s16_d_7_42 ++ s16_d_7_43)))) ++ (((s16_d_7_44 ++ s16_d_7_45) ++ (s16_d_7_46 ++ s16_d_7_47)) ++ ((s16_d_7_48 ++ s16_d_7_49) ++ (s16_d_7_50 ++ (s16_d_7_51 ++ s16_d_7_52))))) ++ ((((s16_d_7_53 ++ s16_d_7_54) ++ (s16_d_7_55 ++ s16_d_7_56)) ++ ((s16_d_7_57 ++ s16_d_7_58) ++ (s16_d_7_59 ++ (s16_d_7_60 ++ s16_d_7_61)))) ++ (((s16_d_7_62 ++ s16_d_7_63) ++ (s16_d_7_64 ++ s16_d_7_65)) ++ ((s16_d_7_66 ++ s16_d_7_67) ++ (s16_d_7_68 ++ (s16_d_7_69 ++ s16_d_7_70)))))))
set_option maxRecDepth 16384 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_0 s16_l_7_1) (LevelN_append s16_l_7_2 s16_l_7_3)) (LevelN_append (LevelN_append s16_l_7_4 s16_l_7_5) (LevelN_append s16_l_7_6 s16_l_7_7))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_8 s16_l_7_9) (LevelN_append s16_l_7_10 s16_l_7_11)) (LevelN_append (LevelN_append s16_l_7_12 s16_l_7_13) (LevelN_append s16_l_7_14 (LevelN_append s16_l_7_15 s16_l_7_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_17 s16_l_7_18) (LevelN_append s16_l_7_19 s16_l_7_20)) (LevelN_append (LevelN_append s16_l_7_21 s16_l_7_22) (LevelN_append s16_l_7_23 (LevelN_append s16_l_7_24 s16_l_7_25)))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_26 s16_l_7_27) (LevelN_append s16_l_7_28 s16_l_7_29)) (LevelN_append (LevelN_append s16_l_7_30 s16_l_7_31) (LevelN_append s16_l_7_32 (LevelN_append s16_l_7_33 s16_l_7_34)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_35 s16_l_7_36) (LevelN_append s16_l_7_37 s16_l_7_38)) (LevelN_append (LevelN_append s16_l_7_39 s16_l_7_40) (LevelN_append s16_l_7_41 (LevelN_append s16_l_7_42 s16_l_7_43)))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_44 s16_l_7_45) (LevelN_append s16_l_7_46 s16_l_7_47)) (LevelN_append (LevelN_append s16_l_7_48 s16_l_7_49) (LevelN_append s16_l_7_50 (LevelN_append s16_l_7_51 s16_l_7_52))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_7_53 s16_l_7_54) (LevelN_append s16_l_7_55 s16_l_7_56)) (LevelN_append (LevelN_append s16_l_7_57 s16_l_7_58) (LevelN_append s16_l_7_59 (LevelN_append s16_l_7_60 s16_l_7_61)))) (LevelN_append (LevelN_append (LevelN_append s16_l_7_62 s16_l_7_63) (LevelN_append s16_l_7_64 s16_l_7_65)) (LevelN_append (LevelN_append s16_l_7_66 s16_l_7_67) (LevelN_append s16_l_7_68 (LevelN_append s16_l_7_69 s16_l_7_70)))))))
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 504 = s16_d_7.length := by decide +kernel
def s16_d_8_0 : List (List Nat) := [[w3,w4,w1,w2,w20,w57],[w13,w3,w4,w2,w20,w57],[w14,w3,w4,w2,w20,w57],[w3,w4,w2,w15,w20,w57],[w11,w3,w4,w2,w20,w57],[w12,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_0 : LevelN true s16_T 8 s16_d_8_0 := levelStep_fast (nl := 504) (nx := s16_x_7) (decHints s16_P 354 [1302123114635796059,3340287418747134482,5930777900578356047,16345516752398066674,18079404120495801584,8583588187172043510,11465625551794569719,1017075603123290367,17590531695475298847,16554757056270239501,4587450290551020304,789661415565787044,16222347517565656951,17357184060737263024,2169170274717636365,16236569326650093791,1005962284228748635,1302123579788406743,1004725887463395665,9286168578536370472,1005181313388908021,2675825314735927192,16096698163632152411,2418678330860449664,5401238805806223583,1005843192650617727,1007276756690662793,1005850038943932345,17483219305064620025,12629677610862852621,11592119174144419830,1693108361976972026,1017145970784951070,2170630425290907871,16076458627342994932,5628126442119107248,2670112702083674335,1005845391678436718,10592201949464884619,4563753745551545919,5791363386362760791,16072876540592971534,17388703074193904064,2238956512609497537,3038287237585691133,16112768912298866010,4534345530048]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_1 : List (List Nat) := [[w18,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w39,w57],[w40,w3,w4,w2,w20,w57],[w30,w3,w4,w2,w20,w57],[w598,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w57,w63],[w3,w4,w2,w20,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_1 : LevelN true s16_T 8 s16_d_8_1 := levelStep_fast (nl := 504) (nx := s16_x_7) (decHints s16_P 405 [2170102660027757025,2168676287711894363,17590525434251775477,1499944129234329857,9084076206105616190,9510388337113496034,17081584388459450591,1302131004697202911,1230029276331540703,16112467140791892863,1004687605920371680,4551134672509263726,6569591730551709482,16130475163840733407,17361621960242441952,1005693457428844487,17689873205102638431,18086086341093810151,10307612482655362943,4900443167783859696,16225332570433585631,2157472002704807345,2168766753135452544,16118415991068696052,16302499595013725185,13779887868386221561,4692173644873407988,16094729349469107295,10384724462937831697,5722935549713315250,18307659551062580012,6093181111681151261,8931519728239636705,2440777403850694132,17406961769587544599,1432390662620852145,2440812588180708849,13987602864503570201,2158035789719674354,3593685525587686130,5989211574507871730,13806901975724519727,12817732681315065338,16267829654701609493,1280131570240381264,16237743797600779279,4601537820008505670,1172062095221445373,2238675040035869202,10805280377244081941,2821266730380485620,16454826210794291783,4746771992351294896,3334228665413100028,5899509964472340959,4850903663428886337,1305504383364908687,1576505139577237266,17502110476676964831,9592089366196544797,10350712253507247602,16509630337098522103,7052362267208143327,639497281]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_2 : List (List Nat) := [[w906,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w20,w57],[w46,w3,w4,w2,w20],[w3,w4,w2,w249,w20,w57],[w16,w3,w4,w2,w20,w57],[w3,w4,w2,w20,w38,w57],[w41,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_2 : LevelN true s16_T 8 s16_d_8_2 := levelStep_fast (nl := 504) (nx := s16_x_7) (decHints s16_P 421 [17357254554853683681,16232694827313062309,1144308059163720688,13112056451025986112,7052455772669407439,2158637862330861819,17734601933217456086,104110505255362309,1302136349468193471,2098478474633343775,5287016062097219807,17498158030276075071,2158388016416188189,18046451021985621127,2157460745332176669,5543940066037789927,11021495889383923184,7052606201671458288,2157919241548980006,9358383397392736136,16134178639697632507,1574431240311938945,17401361342735429855,17468603175634383389,16120910358611372317,1091311862930077329,17631911670833107495,13987602709615905053,656945343401942898,16094558117017501275,13339095363926473105,17634072315011528181,1881929298192627997,3114835029086297899,10337939255055828148,6174732333642371421,17358432199969676891,12258218628199324189,5917255908031683419,5899560283649778674,16552151791303483175,5795944765605944822,6583111429994438478,3035585436851745087,17487809551069274335,8217694928837219030,2962795098815353311,14769244613187165019,3106909478861101915,5412757458982145627,6565679064987675482,17833919235011443322,17488730985195866909,3101286559791622941,11901707376110152783,6582620113470337503,17817001532074175246,17483564251093031705,5899560421088738829,14937977159643422505,11655843200167634364,16102405092011007911,1217]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_3 : List (List Nat) := [[w3,w4,w2,w20,w57,w256],[w400,w3,w4,w2,w20,w57],[w3,w4,w234,w2,w20,w57],[w3,w4,w2,w20,w45,w57],[w106,w3,w4,w2,w20,w57],[w27,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_3 : LevelN true s16_T 8 s16_d_8_3 := levelStep_fast (nl := 504) (nx := s16_x_7) (decHints s16_P 402 [1005043964068372059,9736205030563640062,3340364832343909396,6569377422603166175,2664467393710240878,17621492377160274660,17502303296497687581,919261449917717286,2160127324219059823,7776342099735933148,2159118344484995551,1005044040914066428,17314442669549023759,16114132030376875805,16068918245064679633,6105373324919194321,18063725149442662225,18284371623870062535,18046450880252186603,15122900433616876968,11869882498986367830,4676207503491775051,6472199698040877285,15123014010193174366,13638024951999831548,17115919341250890485,2158123484316564239,1017237921400222189,16128501742468734449,13194978872012962881,17707512848333101967,13630702633854418182,16094666175142813531,18145407232770962657,3816055017196293405,4968938183849210735,16554702215937909215,17158149301915753968,17433960888548712927,5700981255243575069,16100120132341592543,6175999822770624497,2158039350709449183,11465702795722745263,12634087524447231477,3593656930445102677,17352322213941859060,12746864754410250213,16086394199946709924,3310398609999355633,206919489571446528,206972266133597683,17401959491514150390,16113930014249933648,3816155336002108162,13847989298510295919,17649657469421352303,18018709630466588973,8867015442956619543,3593674543050242805,14980412713381889525,17856587331584597489,16091630513387795792,15122895075376427457,17230197488086218065,1359859685945060853,28981008540970484]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_4 : List (List Nat) := [[w3,w4,w486,w2,w20,w57],[w3,w4,w2,w20,w57,w401],[w552,w3,w4,w2,w20,w57],[w334,w3,w4,w2,w20,w57],[w3,w4,w2,w112,w20,w57],[w3,w4,w2,w20,w57,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_4 : LevelN true s16_T 8 s16_d_8_4 := levelStep_fast (nl := 504) (nx := s16_x_7) (decHints s16_P 393 [16507216510541605451,85323330596340723,17679828605338933492,11869882498986381613,17358457557506917440,6070390583868109101,1005828252427894814,16932356881713782665,1458307443429937631,13072671884652581092,5021764664787692406,17698616520753418975,16453133032474279709,3336906599045344752,2184565636200407775,2185128585951311185,6134711201638264305,17358388288274389774,2185576935744434733,9447975950902557871,5450677046266950372,208412791690042954,17761925500755914225,3313280293561016877,18279249841814478786,6264522774237094623,6853898173093524191,18433485282804380383,17983118914786221831,13782703158381091597,14939793480067445769,3178978240135782360,3543758678705636416,17601249177102533717,17640792644383691565,11244917453909645069,3665775262944124688,1008473023614677016,4778846148472508399,2158591804816498160,18028718081541779674,8571956323608933165,17644768323648221275,2157305318533512221,16137292459597058093,16091997944431898690,15122901663669416770,4696673881552723450,16448040774229221184,8371615993456795392,3095863514395246820,18234506172590782383,3335814784743239871,13064732573505389023,6570267433258937206,13627322113102033124,4977285798781903327,16089746145438221614,8521502328506178]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8_5 : List (List Nat) := [[w124,w3,w4,w2,w20,w57],[w239,w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_8_5 : LevelN true s16_T 8 s16_d_8_5 := levelStep_fast (nl := 504) (nx := s16_x_7) (decHints s16_P 136 [5022658058886444052,3311364376082793183,1030834891405714644,3434573003947210603,17707882151686180345,7743578282065585253,18217588245190178487,16456485030842068509,356960791705103858,17491700933170900465,3311081270305432877,17655711701676191813,17722191226932778285,4818721790434309421,17311686394516538366,6887116670837993255,3827483589630565875,287543198388182788,16069961338222542479,16275970698995041473,11457232246456462847,340424330824]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_d_8 : List (List Nat) := ((s16_d_8_0 ++ (s16_d_8_1 ++ s16_d_8_2)) ++ (s16_d_8_3 ++ (s16_d_8_4 ++ s16_d_8_5)))
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := (LevelN_append (LevelN_append s16_l_8_0 (LevelN_append s16_l_8_1 s16_l_8_2)) (LevelN_append s16_l_8_3 (LevelN_append s16_l_8_4 s16_l_8_5)))
def s16_x_8 := toC16 s16_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_8 : 34 = s16_d_8.length := by decide +kernel
def s16_d_9 : List (List Nat) := [[w3,w4,w2,w20,w57]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelN true s16_T 9 s16_d_9 := levelStep_fast (nl := 34) (nx := s16_x_8) (decHints s16_P 42 [15488511728890367835,17329746910099471439,15424252648269291377,12713907334130037279,6576370078615065845,1004495505334841727,18046169546740576119,12670611454506809101,26448182063858]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 10 := lowSearch s16_B s16_l_9 (by decide +kernel)

def stop_T : Nat := 17870556060300671212
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,32,48),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,10,[3,1,0,2,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,10,[3,1,0,2,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,5,6,11,12,18,19,21,22,27,28,32,34,35,43,59],[0,1,4,9,10,17,20,25,26,33,36,38,39,42,48,51])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,32,64,2048,4096,262144,524288,2097152,4194304,134217728,268435456,4294967296,17179869184,34359738368,8796093022208,576460752303423488]
def stop_QM : List Nat := [1,2,16,512,1024,131072,1048576,33554432,67108864,8589934592,68719476736,274877906944,549755813888,4398046511104,281474976710656,2251799813685248]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w20,w57,w980]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [217056]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17870556060300671212
def wit : Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 32) (p1 := 33) (p2 := 35) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_133866__k13

theorem PEqualNP.Outside.V_meta_133866__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870556060300671212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870556060300671212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133866__k13.upper, PEqualNP.Outside.V_meta_133866__k13.lower⟩
