import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_133873__k13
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
def w17 : Nat := 13522827173100698538
def w18 : Nat := 13889313184910721216
def w19 : Nat := 17294086455919964160
def w20 : Nat := 67555025218437360
def w21 : Nat := 3512861311358742720
def w22 : Nat := 3674993371882992384
def w23 : Nat := 18374966859414961920
def w24 : Nat := 13450768479534365354
def w25 : Nat := 17307597460963651632
def w26 : Nat := 3732415143318664140
def w27 : Nat := 57421771435671756
def w28 : Nat := 4539697694678990592
def w29 : Nat := 3458817291183992832
def w30 : Nat := 14916149568230969088
def w31 : Nat := 14699973487531969536
def w32 : Nat := 3526372316402430192
def w33 : Nat := 18432388630850633676
def w34 : Nat := 17348130476094714048
def w35 : Nat := 13902824189954408688
def w36 : Nat := 18216212550151634124
def w37 : Nat := 14770906264011328764
def w38 : Nat := 11719107999768421026
def w39 : Nat := 18442521884633399280
def w40 : Nat := 18420003542893920160
def w41 : Nat := 10272300127780506250
def w42 : Nat := 18374686483949813760
def w43 : Nat := 280375465148160
def w44 : Nat := 1080880403494997760
def w45 : Nat := 18446462603027742720
def w46 : Nat := 8102099357864587376
def w47 : Nat := 17216886076613765802
def w48 : Nat := 1012758004506692106
def w49 : Nat := 18442241509168251120
def w50 : Nat := 17650997757264326896
def w51 : Nat := 14178673876263027908
def w52 : Nat := 18442505391958978800
def w53 : Nat := 18446463633819894000
def w54 : Nat := 12659524727630441130
def w55 : Nat := 14902075604643794638
def w56 : Nat := 10127619782104352904
def w57 : Nat := 1081127793611304960
def w58 : Nat := 1085086035472220160
def w59 : Nat := 264913582878960
def w60 : Nat := 14178669461036646592
def w61 : Nat := 18229710309516177648
def w62 : Nat := 12587185658598959786
def w63 : Nat := 57685860384829692
def w64 : Nat := 9982943851654580874
def w65 : Nat := 14739305801605482632
def w66 : Nat := 10127690425726453960
def w67 : Nat := 868333741960655088
def w68 : Nat := 17365862574997893120
def w69 : Nat := 17940362863843014904
def w70 : Nat := 18446463668179632376
def w71 : Nat := 574217714356717560
def w72 : Nat := 506647227256011000
def w73 : Nat := 17365019232399323388
def w74 : Nat := 18432387754677305088
def w75 : Nat := 1084258103216312064
def w76 : Nat := 14757170082422194176
def w77 : Nat := 18406335307687424112
def w78 : Nat := 10343231821928106634
def w79 : Nat := 17330115802703130752
def w80 : Nat := 17868014964358770928
def w81 : Nat := 8608349214746279936
def w82 : Nat := 18389305796714557488
def w83 : Nat := 18374950366740541440
def w84 : Nat := 8644379042565783792
def w85 : Nat := 18422812838053214890
def w86 : Nat := 57434965575208140
def w87 : Nat := 18378064183671128064
def w88 : Nat := 868082074056920076
def w89 : Nat := 8606510212828919664
def w90 : Nat := 8103225274951561332
def w91 : Nat := 70644695842880250
def w92 : Nat := 9838394347862163336
def w93 : Nat := 8608472841084956784
def w94 : Nat := 18389041707765399552
def w95 : Nat := 1075809086499326634
def w96 : Nat := 17153834994621131274
def w97 : Nat := 10342674360942759816
def w98 : Nat := 8391455633990512752
def w99 : Nat := 10343800260849864584
def w100 : Nat := 17908837185407744136
def w101 : Nat := 14770681912099602672
def w102 : Nat := 4919056694140731392
def w103 : Nat := 4968597320845492464
def w104 : Nat := 6872211557990727680
def w105 : Nat := 9548902814626120836
def w106 : Nat := 6510615555426900570
def w107 : Nat := 18446463676769566970
def w108 : Nat := 18376093858833694720
def w109 : Nat := 9569169322191652044
def w110 : Nat := 14737128751402110084
def w111 : Nat := 18446462989574799450
def w112 : Nat := 18421129855117885440
def w113 : Nat := 9548982288700984524
def w114 : Nat := 14757315784892777604
def w115 : Nat := 13892690936171643084
def w116 : Nat := 14757382013288497344
def w117 : Nat := 71777149870080240
def w118 : Nat := 14757170958595522764
def w119 : Nat := 9262919874534736012
def w120 : Nat := 18378908608601456640
def w121 : Nat := 12655308057587265440
def w122 : Nat := 6870903525700426330
def w123 : Nat := 10127624197330734220
def w124 : Nat := 17361654726817545468
def w125 : Nat := 18084767257870336000
def w126 : Nat := 17655781801077370880
def w127 : Nat := 361975720622554880
def w128 : Nat := 361695345157406720
def w129 : Nat := 18017488184300730890
def w130 : Nat := 429250370375844080
def w131 : Nat := 13892479829939060940
def w132 : Nat := 17364192391065108730
def w133 : Nat := 70369817935872250
def w134 : Nat := 18376357741624422400
def w135 : Nat := 1148435428713435120
def w136 : Nat := 18446727516610621680
def w137 : Nat := 1081144286285725440
def w138 : Nat := 1085350949055099120
def w139 : Nat := 67818908009165040
def w140 : Nat := 72056494543077120
def w141 : Nat := 17296901248637399050
def w142 : Nat := 18377781652132396810
def w143 : Nat := 17723071912712929280
def w144 : Nat := 18377512271783528970
def w145 : Nat := 17365863605790044400
def w146 : Nat := 9839389423065401484
def w147 : Nat := 723671108729634570
def w148 : Nat := 14613629724145879758
def w149 : Nat := 14902071189417413322
def w150 : Nat := 18374702976624234240
def w151 : Nat := 9839393821111913612
def w152 : Nat := 1085102528146640640
def w153 : Nat := 10127624180150865032
def w154 : Nat := 47862471312673450
def w155 : Nat := 12659337080509235200
def w156 : Nat := 15049992964092481756
def w157 : Nat := 6172840429334713770
def w158 : Nat := 14466908650528360644
def w159 : Nat := 18083359882986455040
def w160 : Nat := 13890455637621788622
def w161 : Nat := 13890439101997695172
def w162 : Nat := 4556288431792795696
def w163 : Nat := 13890508371230261188
def w164 : Nat := 17362800478063496970
def w165 : Nat := 17362783942439403520
def w166 : Nat := 1083695196212432650
def w167 : Nat := 1082536199287337200
def w168 : Nat := 1082536242237010170
def w169 : Nat := 14755130213474287808
def w170 : Nat := 18443912766842859760
def w171 : Nat := 1127572195571527920
def w172 : Nat := 18398611856975790080
def w173 : Nat := 68962400102318320
def w174 : Nat := 1082535512092569680
def w175 : Nat := 1130122761900851370
def w176 : Nat := 1130386988288962810
def w177 : Nat := 17339122452204154880
def w178 : Nat := 6193857894752256240
def w179 : Nat := 12320160764286075120
def w180 : Nat := 17365598692207165440
def w181 : Nat := 70932759299490040
def w182 : Nat := 14757320200119158920
def w183 : Nat := 17348130201216807040
def w184 : Nat := 18442240478376099840
def w185 : Nat := 18379095568527895050
def w186 : Nat := 17940367279069396220
def w187 : Nat := 9838338564826909900
def w188 : Nat := 6148820867675914240
def w189 : Nat := 14178738730269212608
def w190 : Nat := 17723336826295808240
def w191 : Nat := 18429010879589711808
def w192 : Nat := 17654374426193489920
def w193 : Nat := 4265259798480633648
def w194 : Nat := 3544667365259161648
def w195 : Nat := 18442520853841248000
def w196 : Nat := 67835400683585520
def w197 : Nat := 789554833323790320
def w198 : Nat := 18419723511026155760
def w199 : Nat := 6149101243141062400
def w200 : Nat := 11574515958619894000
def w201 : Nat := 17678299799219466240
def w202 : Nat := 18422724877122972330
def w203 : Nat := 48038393173158570
def w204 : Nat := 6126302869533818880
def w205 : Nat := 18392419407486713856
def w206 : Nat := 4557361348983324672
def w207 : Nat := 4539892308237152256
def w208 : Nat := 3327643535325145642
def w209 : Nat := 13889382454143287232
def w210 : Nat := 18378328066461855744
def w211 : Nat := 18162155284297740288
def w212 : Nat := 868068828377776128
def w213 : Nat := 935623853596213488
def w214 : Nat := 17364754267276836864
def w215 : Nat := 1081973300873392380
def w216 : Nat := 16208068764731613354
def w217 : Nat := 70932724939751664
def w218 : Nat := 17348129651460993024
def w219 : Nat := 18216198479838769152
def w220 : Nat := 14753793207334600896
def w221 : Nat := 57646071807790284
def w222 : Nat := 14451145811310725260
def w223 : Nat := 18063656634612121600
def w224 : Nat := 18379172491392184320
def w225 : Nat := 4486007442370560
def w226 : Nat := 1148418936039014640
def w227 : Nat := 17298044697780879360
def w228 : Nat := 6151635617443676160
def w229 : Nat := 9839520264949137292
def w230 : Nat := 12299049110235709440
def w231 : Nat := 13889326430589865164
def w232 : Nat := 14754993891212281028
def w233 : Nat := 17364467268972116730
def w234 : Nat := 9839464189856107660
def w235 : Nat := 12320347724212513530
def w236 : Nat := 12252792698994076170
def w237 : Nat := 6193856863960104960
def w238 : Nat := 18424132252006853290
def w239 : Nat := 723407225938906890
def w240 : Nat := 11578649821693583530
def w241 : Nat := 12659337810653675690
def w242 : Nat := 13455342516626455226
def w243 : Nat := 9982803114166192778
def w244 : Nat := 12659613032158067450
def w245 : Nat := 49259194677657850
def w246 : Nat := 361783649685033040
def w247 : Nat := 18420002898648825610
def w248 : Nat := 868280759244079296
def w249 : Nat := 13889114499723561996
def w250 : Nat := 18429010106495598348
def w251 : Nat := 13890443500044207300
def w252 : Nat := 14178682706715790540
def w253 : Nat := 11719116830221183658
def w254 : Nat := 18229723555195321596
def w255 : Nat := 11578660816809863850
def w256 : Nat := 10127750623988088712
def w257 : Nat := 14974412466062085324
def w258 : Nat := 6150327585153374810
def w259 : Nat := 2825787833715210
def w260 : Nat := 11936128539757487530
def w261 : Nat := 6510610057868760410
def w262 : Nat := 646276407923050744
def w263 : Nat := 71776119077928960
def w264 : Nat := 17870556004450629632
def w265 : Nat := 69806859392385272
def w266 : Nat := 18446742978492890880
def w267 : Nat := 17940089119807373312
def w268 : Nat := 17294102948594384640
def w269 : Nat := 273744035641592
def w270 : Nat := 18444773718807347192
def w271 : Nat := 18376656808787247104
def w272 : Nat := 504410854964332288
def w273 : Nat := 18446736347063384312
def w274 : Nat := 18374959162833565696
def w275 : Nat := 71777184229818616
def w276 : Nat := 506373483220369408
def w277 : Nat := 18444766022225950968
def w278 : Nat := 70079538276137208
def w279 : Nat := 17361640450346250240
def w280 : Nat := 17940361798691125248
def w281 : Nat := 506381179801765632
def w282 : Nat := 17361657973812822000
def w283 : Nat := 17361377598347673840
def w284 : Nat := 17940370560424411128
def w285 : Nat := 17940090184959262968
def w286 : Nat := 17294087486712115440
def w287 : Nat := 18406492537850232688
def w288 : Nat := 10304393179985645312
def w289 : Nat := 18374809629252153344
def w290 : Nat := 71776600114266224
def w291 : Nat := 10344486871501832192
def w292 : Nat := 8141506455908675836
def w293 : Nat := 18229569022271975536
def w294 : Nat := 9182979761359585136
def w295 : Nat := 10344644101664640768
def w296 : Nat := 8102256588027395952
def w297 : Nat := 18413248040372076424
def w298 : Nat := 17332367636877078664
def w299 : Nat := 1083132237668945672
def w300 : Nat := 1083396670215487368
def w301 : Nat := 18412967080791375872
def w302 : Nat := 18413231513337917568
def w303 : Nat := 12297917687000660730
def w304 : Nat := 18412983607825534728
def w305 : Nat := 17330132329737289608
def w306 : Nat := 18444757191773188336
def w307 : Nat := 9155536569599197184
def w308 : Nat := 9259665749612490992
def w309 : Nat := 17831985136539267072
def w310 : Nat := 18062524867779689130
def w311 : Nat := 9836142994724552688
def w312 : Nat := 9184826459858341632
def w313 : Nat := 275951648832250
def w314 : Nat := 8246779703540740722
def w315 : Nat := 18378344610675883788
def w316 : Nat := 17578393774649966592
def w317 : Nat := 10344636989198796936
def w318 : Nat := 17578660955975578368
def w319 : Nat := 868349255382531852
def w320 : Nat := 18086169126606142206
def w321 : Nat := 18443349816889307376
def w322 : Nat := 9838387132317104376
def w323 : Nat := 14973359357260730112
def w324 : Nat := 9869789184413698296
def w325 : Nat := 4630896978723881028
def w326 : Nat := 8608480056630015744
def w327 : Nat := 17940239237504338056
def w328 : Nat := 10342797506245099400
def w329 : Nat := 18413117198488340616
def w330 : Nat := 18413240343790680200
def w331 : Nat := 18413124895069736840
def w332 : Nat := 17908844881989140360
def w333 : Nat := 1083689698654292490
def w334 : Nat := 8606502516247523440
def w335 : Nat := 9869912329716037880
def w336 : Nat := 17868022660940167152
def w337 : Nat := 17940362382806677640
def w338 : Nat := 10344644685780193160
def w339 : Nat := 578729079286009608
def w340 : Nat := 8102107054445983600
def w341 : Nat := 17940239718540675320
def w342 : Nat := 8104069682702020720
def w343 : Nat := 17908837666444081400
def w344 : Nat := 12731941063123595504
def w345 : Nat := 17601457130559565824
def w346 : Nat := 13524591090399772656
def w347 : Nat := 5711706721416908544
def w348 : Nat := 4919131752989213764
def w349 : Nat := 18397292786619535440
def w350 : Nat := 18419722480234004480
def w351 : Nat := 17339123139398922400
def w352 : Nat := 18419987050219499680
def w353 : Nat := 18419738972908424960
def w354 : Nat := 17339139632073342880
def w355 : Nat := 18401690489534279680
def w356 : Nat := 18014673391583296000
def w357 : Nat := 6485282420969986560
def w358 : Nat := 18400299993871875930
def w359 : Nat := 25333134456914010
def w360 : Nat := 11889684438444975360
def w361 : Nat := 6510516212833320960
def w362 : Nat := 18446561945621322330
def w363 : Nat := 99342593579610
def w364 : Nat := 11935946390194421760
def w365 : Nat := 6868094230541131600
def w366 : Nat := 6872299862518354000
def w367 : Nat := 11574532107696930720
def w368 : Nat := 4222124651642880
def w369 : Nat := 18419899089289257120
def w370 : Nat := 18442256971050520320
def w371 : Nat := 11578649778743910560
def w372 : Nat := 18424121213940900000
def w373 : Nat := 17361376567555522560
def w374 : Nat := 12655291564912844960
def w375 : Nat := 13892704130311179468
def w376 : Nat := 6868093886943747840
def w377 : Nat := 12655396018517508000
def w378 : Nat := 17216956720235866858
def w379 : Nat := 18419915581963677600
def w380 : Nat := 12659513689564487840
def w381 : Nat := 6868077737866711120
def w382 : Nat := 18445331179792694010
def w383 : Nat := 6872316011595390720
def w384 : Nat := 5791435951697776720
def w385 : Nat := 13892690884632035520
def w386 : Nat := 18431262713763659720
def w387 : Nat := 3963228146148325120
def w388 : Nat := 3978648796731473920
def w389 : Nat := 14468034567615334600
def w390 : Nat := 3978709269871015680
def w391 : Nat := 14468095040754876360
def w392 : Nat := 777445748555516618
def w393 : Nat := 56570947004070650
def w394 : Nat := 18070968386938534400
def w395 : Nat := 17577830755976937456
def w396 : Nat := 13902613083721826544
def w397 : Nat := 14481888628876902650
def w398 : Nat := 18084768331612160250
def w399 : Nat := 18374967735588290508
def w400 : Nat := 70589720261478650
def w401 : Nat := 225176545447116
def w402 : Nat := 790956753599204090
def w403 : Nat := 791220636389931770
def w404 : Nat := 723666641963645690
def w405 : Nat := 427848493050103280
def w406 : Nat := 18085042135777344000
def w407 : Nat := 18017489215092882170
def w408 : Nat := 67829946075118330
def w409 : Nat := 12658122850304700330
def w410 : Nat := 14973571339666640844
def w411 : Nat := 11577242446809702570
def w412 : Nat := 17364456273855836410
def w413 : Nat := 1080863910820577280
def w414 : Nat := 1151250221430870010
def w415 : Nat := 18082227386009582080
def w416 : Nat := 18445336677350834170
def w417 : Nat := 12658210811234942890
def w418 : Nat := 11577066524949217450
def w419 : Nat := 14973624116224786380
def w420 : Nat := 1083960109795311610
def w421 : Nat := 70380813052152570
def w422 : Nat := 18084778295936289290
def w423 : Nat := 70633700726599930
def w424 : Nat := 18379188984066604800
def w425 : Nat := 18374691981507953920
def w426 : Nat := 18017224301510003210
def w427 : Nat := 11574438649208548000
def w428 : Nat := 790955722807052810
def w429 : Nat := 18374967890207113200
def w430 : Nat := 1083959079003160330
def w431 : Nat := 18377501233717575680
def w432 : Nat := 18377765116508303360
def w433 : Nat := 18377517769341669130
def w434 : Nat := 3095168182583050
def w435 : Nat := 788141960881769200
def w436 : Nat := 18443664345934401280
def w437 : Nat := 18397485201154441040
def w438 : Nat := 12610271374108307200
def w439 : Nat := 18446550907555369040
def w440 : Nat := 5787406241581039440
def w441 : Nat := 6147507294877799760
def w442 : Nat := 17723341293061797120
def w443 : Nat := 18378919646667409930
def w444 : Nat := 14613840830378461902
def w445 : Nat := 17721933918177916160
def w446 : Nat := 6148909172203540560
def w447 : Nat := 18377776154574256650
def w448 : Nat := 17655787298635511040
def w449 : Nat := 18017493681858871050
def w450 : Nat := 6147501797319659600
def w451 : Nat := 12659530225188581290
def w452 : Nat := 14178458371983933636
def w453 : Nat := 14901860100364700366
def w454 : Nat := 12610078959573401600
def w455 : Nat := 15914838024376868060
def w456 : Nat := 5836383643454341120
def w457 : Nat := 18374774444880056320
def w458 : Nat := 5836471947981967440
def w459 : Nat := 71776462675312720
def w460 : Nat := 18414092980698480640
def w461 : Nat := 280976760569740
def w462 : Nat := 18407336481744224000
def w463 : Nat := 10088343543123869440
def w464 : Nat := 10343800278029733772
def w465 : Nat := 10127750641167957900
def w466 : Nat := 18397204482091909120
def w467 : Nat := 18397468708480020560
def w468 : Nat := 18397220974766329600
def w469 : Nat := 17316621290333863760
def w470 : Nat := 1107604377211699280
def w471 : Nat := 10127694840952835276
def w472 : Nat := 12655396362114891760
def w473 : Nat := 6868005926013505280
def w474 : Nat := 11577805405353189548
def w475 : Nat := 18407144410806702160
def w476 : Nat := 15914683491453522000
def w477 : Nat := 12649677870856974080
def w478 : Nat := 8309422033495719760
def w479 : Nat := 5787368359969479900
def w480 : Nat := 18397331269526516560
def w481 : Nat := 18401514911271178320
def w482 : Nat := 12655307370392497920
def w483 : Nat := 6868270152401616720
def w484 : Nat := 12659529495044140800
def w485 : Nat := 15914684092748943580
def w486 : Nat := 18082228416801733360
def w487 : Nat := 18081952508102574080
def w488 : Nat := 5809732168785612960
def w489 : Nat := 17724749741687502330
def w490 : Nat := 363108260549100810
def w491 : Nat := 11551909312352788560
def w492 : Nat := 18379095525578222080
def w493 : Nat := 18082139425079339520
def w494 : Nat := 13871367961140330410
def w495 : Nat := 867224034080260010
def w496 : Nat := 14738254668489084040
def w497 : Nat := 18206066067869593760
def w498 : Nat := 18422537230001766400
def w499 : Nat := 14954782051743174410
def w500 : Nat := 17339136367898197160
def w501 : Nat := 1083681967713157890
def w502 : Nat := 1083906852200828810
def w503 : Nat := 17361429550272098352
def w504 : Nat := 18374742559042843392
def w505 : Nat := 17339136659955973356
def w506 : Nat := 1083907144258605006
def w507 : Nat := 1083959766197927850
def w508 : Nat := 17339139675023015850
def w509 : Nat := 281105609588650
def w510 : Nat := 1107604033614315520
def w511 : Nat := 17361658016762494970
def w512 : Nat := 14757381738410590336
def w513 : Nat := 17361376911152906320
def w514 : Nat := 1083678660588339200
def w515 : Nat := 14974134298210127822
def w516 : Nat := 18446479138651836170
def w517 : Nat := 16535624093450
def w518 : Nat := 13890452330496969932
def w519 : Nat := 14757382030468366532
def w520 : Nat := 11574438692158220970
def w521 : Nat := 2831285391855370
def w522 : Nat := 1083678703538012170
def w523 : Nat := 18445336333753450410
def w524 : Nat := 18422818335611355050
def w525 : Nat := 17341674049325629610
def w526 : Nat := 18422553765625859850
def w527 : Nat := 48131851661541290
def w528 : Nat := 18422537960146206890
def w529 : Nat := 17364472766530256890
def w530 : Nat := 13890439084817825984
def w531 : Nat := 17363048856022282480
def w532 : Nat := 17364191317323284480
def w533 : Nat := 1082271285704458240
def w534 : Nat := 18446727559560294650
def w535 : Nat := 14757382047648235720
def w536 : Nat := 264956532551930
def w537 : Nat := 17316604797659443280
def w538 : Nat := 1130122031756410880
def w539 : Nat := 18398875739766517760
def w540 : Nat := 18398628349650210560
def w541 : Nat := 17316340571271331840
def w542 : Nat := 45300909867069680
def w543 : Nat := 17364192047467724970
def w544 : Nat := 47851476196393130
def w545 : Nat := 18398876083363901520
def w546 : Nat := 48115702584504570
def w547 : Nat := 17721934948970067440
def w548 : Nat := 17941488780929988860
def w549 : Nat := 8084084684473004080
def w550 : Nat := 11596945995831746800
def w551 : Nat := 9857404096456984780
def w552 : Nat := 17866889064451666160
def w553 : Nat := 18067028536127584954
def w554 : Nat := 8589208916325498880
def w555 : Nat := 9277680148126167280
def w556 : Nat := 3472540227093983472
def w557 : Nat := 9169140826972837120
def w558 : Nat := 17866717609357169920
def w559 : Nat := 12176784447990702320
def w560 : Nat := 8444519714426779120
def w561 : Nat := 18379002067089839360
def w562 : Nat := 17721757996317431040
def w563 : Nat := 6849787018337015040
def w564 : Nat := 18085032171453214960
def w565 : Nat := 70633657776926960
def w566 : Nat := 5787390436101386480
def w567 : Nat := 18397469395674788080
def w568 : Nat := 1083695153262759680
def w569 : Nat := 13890439136357433548
def w570 : Nat := 1083959036053487360
def w571 : Nat := 17339138944878575360
def w572 : Nat := 18422817605466914560
def w573 : Nat := 12317346014518313200
def w574 : Nat := 12295108391841366000
def w575 : Nat := 18062513142518968320
def w576 : Nat := 12297641735351828480
def w577 : Nat := 6147693868257181440
def w578 : Nat := 18428729679490842624
def w579 : Nat := 18446650250148948650
def w580 : Nat := 18428917146223422080
def w581 : Nat := 13889288901165623978
def w582 : Nat := 18374873400926579200
def w583 : Nat := 4557407708860328490
def w584 : Nat := 18428941610357145792
def w585 : Nat := 18428987789845523136
def w586 : Nat := 18442516387075259120
def w587 : Nat := 18378251135007631880
def w588 : Nat := 17361553176610775200
def w589 : Nat := 1085097073538173450
def w590 : Nat := 17364930910691827880
def w591 : Nat := 1081719339457120770
def w592 : Nat := 1139140818835016330
def w593 : Nat := 57608542383549098
def w594 : Nat := 17364931202749604076
def w595 : Nat := 1139141110892792526
def w596 : Nat := 18229719139968940280
def w597 : Nat := 18388478139336556400
def w598 : Nat := 3472398939849781360
def w599 : Nat := 18432388338792857480
def w600 : Nat := 1084258137576050440
def w601 : Nat := 18442428082547632800
def w602 : Nat := 4409771772848810
def w603 : Nat := 67741641547492010
def w604 : Nat := 18442428426145016560
def w605 : Nat := 18379189027016277770
def w606 : Nat := 17361652519204354810
def w607 : Nat := 67555068168110330
def w608 : Nat := 18442521927583072250
def w609 : Nat := 18442510889517118960
def w610 : Nat := 18442334967656633840
def w611 : Nat := 18374779942438196480
def w612 : Nat := 18442334280461866320
def w613 : Nat := 67741985144875770
def w614 : Nat := 18379096255722662570
def w615 : Nat := 8102028714242486320
def w616 : Nat := 12250071364765024000
def w617 : Nat := 18413248332429852620
def w618 : Nat := 17908841875512032460
def w619 : Nat := 8606435171160306480
def w620 : Nat := 9869863968384273660
def w621 : Nat := 10342745021744730060
def w622 : Nat := 18398892232440938240
def w623 : Nat := 17316604454062059520
def w624 : Nat := 1082287778378878720
def w625 : Nat := 18082233914359873520
def w626 : Nat := 5832162549594849520
def w627 : Nat := 3834023641385087024
def w628 : Nat := 18443929259517280240
def w629 : Nat := 720592433221472000
def w630 : Nat := 18226345803934399728
def w631 : Nat := 17725588677649625340
def w632 : Nat := 17668166906213953584
def w633 : Nat := 281406257299440
def w634 : Nat := 14755143407613824192
def w635 : Nat := 14180921312390463692
def w636 : Nat := 69226282893046000
def w637 : Nat := 18420003886491303920
def w638 : Nat := 45037027076342000
def w639 : Nat := 9281004916670513356
def w640 : Nat := 11595908108394492156
def w641 : Nat := 18419987393816883440
def w642 : Nat := 1082551661169606400
def w643 : Nat := 17316620946736480000
def w644 : Nat := 16915801404440903616
def w645 : Nat := 6192450519868375280
def w646 : Nat := 15408433634571829440
def w647 : Nat := 12286100986426097600
def w648 : Nat := 12252323216118841100
def w649 : Nat := 12150989905197071600
def w650 : Nat := 8499753681060966640
def w651 : Nat := 11576767809973711100
def w652 : Nat := 17687307204634734640
def w653 : Nat := 9839464464734014668
def w654 : Nat := 12295107361049214720
def w655 : Nat := 6194121777542983920
def w656 : Nat := 16861734294521965056
def w657 : Nat := 16927600444109941482
def w658 : Nat := 66123435308935914
def w659 : Nat := 13835338433968537344
def w660 : Nat := 18428746172165263104
def w661 : Nat := 18392683496435871792
def w662 : Nat := 54044020174749888
def w663 : Nat := 4553420630588981232
def w664 : Nat := 14969981657539415808
def w665 : Nat := 18392683290277441536
def w666 : Nat := 4557626262566203632
def w667 : Nat := 4557641724448472832
def w668 : Nat := 3039413176286194222
def w669 : Nat := 724527645467740686
def w670 : Nat := 4340397124605456432
def w671 : Nat := 14970246364963864512
def w672 : Nat := 18428994386915291328
def w673 : Nat := 4553192207048257584
def w674 : Nat := 868068879917383692
def w675 : Nat := 49168708306644654
def w676 : Nat := 17297464207180886028
def w677 : Nat := 18423850777030077098
def w678 : Nat := 18445883091680293104
def w679 : Nat := 18443084903306428416
def w680 : Nat := 3377751260921868
def w681 : Nat := 3642664843800828
def w682 : Nat := 18443101395980848896
def w683 : Nat := 18378341312140999692
def w684 : Nat := 3390945400458252
def w685 : Nat := 1011636502646099466
def w686 : Nat := 1011883480445546154
def w687 : Nat := 16186199478450056874
def w688 : Nat := 11592442327483850976
def w689 : Nat := 14177547959176053952
def w690 : Nat := 724704529400900334
def w691 : Nat := 12316969972951591662
def w692 : Nat := 11592453382729673454
def w693 : Nat := 54308109123907824
def w694 : Nat := 18085893157777440768
def w695 : Nat := 275968828701438
def w696 : Nat := 264965122486524
def w697 : Nat := 18446727568150229244
def w698 : Nat := 1081708335750905856
def w699 : Nat := 1139129231013249024
def w700 : Nat := 14754004313567183040
def w701 : Nat := 68399450148765936
def w702 : Nat := 57685808845222128
def w703 : Nat := 17364755143450165452
def w704 : Nat := 16204128072107073696
def w705 : Nat := 13889317600137102532
def w706 : Nat := 17212945383989226144
def w707 : Nat := 67178691593939626
def w708 : Nat := 18158777584576425984
def w709 : Nat := 71196607730479344
def w710 : Nat := 18388462196417949936
def w711 : Nat := 13889313236450328780
def w712 : Nat := 1084521986007039744
def w713 : Nat := 17348146144135413504
def w714 : Nat := 17307386354731069488
def w715 : Nat := 723406143607148046
def w716 : Nat := 12295089631424212704
def w717 : Nat := 12297904441321516782
def w718 : Nat := 12252867482964651534
def w719 : Nat := 67555076758044924
def w720 : Nat := 18442508690493862896
def w721 : Nat := 768438411859724970
def w722 : Nat := 12295014589755599520
def w723 : Nat := 765623619142290080
def w724 : Nat := 12680641192044179450
def w725 : Nat := 382811809571145040
def w726 : Nat := 11532205763330744330
def w727 : Nat := 918748342970748096
def w728 : Nat := 13838646915996893196
def w729 : Nat := 1148417905246863360
def w730 : Nat := 17298308580571607040
def w731 : Nat := 790956410001820330
def w732 : Nat := 18445242875265067690
def w733 : Nat := 12297923184558800890
def w734 : Nat := 8574984534393648896
def w735 : Nat := 14754017507706719424
def w736 : Nat := 12295020087313739680
def w737 : Nat := 67571517892857840
def w738 : Nat := 4487038234521840
def w739 : Nat := 12655302560029125280
def w740 : Nat := 1085366410937368320
def w741 : Nat := 11574515615022510240
def w742 : Nat := 12294827672778834080
def w743 : Nat := 18445243218862451450
def w744 : Nat := 3001709694200330
def w745 : Nat := 6147413836389417040
def w746 : Nat := 3602051633040396
def w747 : Nat := 45223643405396650
def w748 : Nat := 6148821211273298000
def w749 : Nat := 14757170907055915200
def w750 : Nat := 14703351238792891404
def w751 : Nat := 14703126886881165312
def w752 : Nat := 18084954904991541930
def w753 : Nat := 18379173522184335600
def w754 : Nat := 12297922840961417130
def w755 : Nat := 3684826450401370658
def w756 : Nat := 11597033956761989360
def w757 : Nat := 17198871678100089514
def w758 : Nat := 12315918839835193070
def w759 : Nat := 18378925101275877120
def w760 : Nat := 18062436906849446570
def w761 : Nat := 12320435685142756090
def w762 : Nat := 18017400223370488330
def w763 : Nat := 12252880659924318730
def w764 : Nat := 17316428875798958160
def w765 : Nat := 16928726361196915438
def w766 : Nat := 17363893315312349432
def w767 : Nat := 9184809967183921152
def w768 : Nat := 3036035425025272354
def w769 : Nat := 4553983649262010368
def w770 : Nat := 12658117352746560170
def w771 : Nat := 18420002855699152640
def w772 : Nat := 6510703859954526890
def w773 : Nat := 6868269808804232960
def w774 : Nat := 12655395331322740480
def w775 : Nat := 791132331862305450
def w776 : Nat := 12295013902560832000
def w777 : Nat := 6147506951280416000
def w778 : Nat := 18017400910565255850
def w779 : Nat := 70369474338488490
def w780 : Nat := 70556391315253930
def w781 : Nat := 18377782339327164330
def w782 : Nat := 723578337436019370
def w783 : Nat := 18397484857557057280
def w784 : Nat := 16927529800487840426
def w785 : Nat := 18429010054955990784
def w786 : Nat := 4553419599796829952
def w787 : Nat := 14970245540330143488
def w788 : Nat := 1148698280712011520
def w789 : Nat := 9839389697943308492
def w790 : Nat := 18085042865921784490
def w791 : Nat := 12320347380615129770
def w792 : Nat := 6869396808222965760
def w793 : Nat := 16928655992452721390
def w794 : Nat := 3036176162513660450
def w795 : Nat := 3472539402460262448
def w796 : Nat := 18084955248588925690
def w797 : Nat := 4223155443794160
def w798 : Nat := 723567299370066080
def w799 : Nat := 11574262083102968330
def w800 : Nat := 18379190014858756080
def w801 : Nat := 1083866307709545130
def w802 : Nat := 66992049495081194
def w803 : Nat := 2459574706947369514
def w804 : Nat := 14738250270442571912
def w805 : Nat := 17365032426538859772
def w806 : Nat := 723390690314813440
def w807 : Nat := 723655603897692400
def w808 : Nat := 361960258740285680
def w809 : Nat := 18377781609182723840
def w810 : Nat := 11936134037315627690
def w811 : Nat := 17655798293751791360
def w812 : Nat := 18017493638909198080
def w813 : Nat := 723671065779961600
def w814 : Nat := 12655302602978798250
def w815 : Nat := 49258851080274090
def w816 : Nat := 49445768057039530
def w817 : Nat := 18376374234298842880
def w818 : Nat := 6126396328022201600
def w819 : Nat := 18420003585843593130
def w820 : Nat := 18062530365337829290
def w821 : Nat := 868349203842924288
def w822 : Nat := 18429010931129319372
def w823 : Nat := 17298325073246027520
def w824 : Nat := 4502500116791040
def w825 : Nat := 17339046216534633130
def w826 : Nat := 1130309678877616810
def w827 : Nat := 17339035178468679840
def w828 : Nat := 14974133198698499790
def w829 : Nat := 12295003594639319200
def w830 : Nat := 14755134628700669124
def w831 : Nat := 18443647853259980800
def w832 : Nat := 17723342323853948400
def w833 : Nat := 14178673859083158720
def w834 : Nat := 3544668464770789680
def w835 : Nat := 14178673910622766284
def w836 : Nat := 723401685431093760
def w837 : Nat := 361700842715546880
def w838 : Nat := 11574427697041940650
def w839 : Nat := 14902076704155422670
def w840 : Nat := 14178669478216515780
def w841 : Nat := 16204128346984980704
def w842 : Nat := 1012758021686561294
def w843 : Nat := 18085048707077308410
def w844 : Nat := 14178682672356052164
def w845 : Nat := 723390733264486410
def w846 : Nat := 5787219324604274000
def w847 : Nat := 10127619799284222092
def w848 : Nat := 14178533138774639812
def w849 : Nat := 8101975731525910528
def w850 : Nat := 18446586229366419568
def w851 : Nat := 17866052336102733808
def w852 : Nat := 9291067801709084912
def w853 : Nat := 18408462381651328768
def w854 : Nat := 9800113166905048832
def w855 : Nat := 922126094231669964
def w856 : Nat := 13816762185012936704
def w857 : Nat := 4629771061636907072
def w858 : Nat := 18157106326901817344
def w859 : Nat := 289360691352306692
def w860 : Nat := 17649876255403734256
def w861 : Nat := 12749885092893077744
def w862 : Nat := 17362767398225375476
def w863 : Nat := 17343626807746818224
def w864 : Nat := 18427322304606961664
def w865 : Nat := 307375364743889988
def w866 : Nat := 9280934547926319308
def w867 : Nat := 6845575888801652480
def w868 : Nat := 18401706982208700160
def w869 : Nat := 11529495424217972480
def w870 : Nat := 1152640029898506240
def w871 : Nat := 17510262536618963712
def w872 : Nat := 3746713415867891712
def w873 : Nat := 18028747355170470450
def w874 : Nat := 3617229403222899450
def w875 : Nat := 3675217672255110912
def w876 : Nat := 18084822448200102450
def w877 : Nat := 17293822573129236480
def w878 : Nat := 67553994426286080
def w879 : Nat := 18014398513676288000
def w880 : Nat := 432064089351454720
def w881 : Nat := 18445055228143861760
def w882 : Nat := 70368744194048000
def w883 : Nat := 14469160484702308556
def w884 : Nat := 18086174632754216960
def w885 : Nat := 18374967933156786170
def w886 : Nat := 18014674465325120250
def w887 : Nat := 17654379923751630080
def w888 : Nat := 18443928228725128960
def w889 : Nat := 720856316012199680
def w890 : Nat := 8318992938620354560
def w891 : Nat := 18414373957459050380
def w892 : Nat := 8286749760128316160
def w893 : Nat := 18446617135951088780
def w894 : Nat := 10145638870722317516
def w895 : Nat := 49258120935833600
def w896 : Nat := 14739380585576057996
def w897 : Nat := 18423944604885647360
def w898 : Nat := 22518341739479120
def w899 : Nat := 12610359335038549760
def w900 : Nat := 5787125522518507520
def w901 : Nat := 5826620925090222300
def w902 : Nat := 22606302669721680
def w903 : Nat := 364510094925168640
def w904 : Nat := 5832250510525092080
def w905 : Nat := 5832161518802698240
def w906 : Nat := 12614301084225044480
def w907 : Nat := 6192543978356758000
def w908 : Nat := 12317532931495078640
def w909 : Nat := 12249977906276641280
def w910 : Nat := 12614488001201809920
def w911 : Nat := 4551519824092217130
def w912 : Nat := 17555862178641408930
def w913 : Nat := 3684788551609941930
def w914 : Nat := 18422593451123684130
def w915 : Nat := 1128731879691390890
def w916 : Nat := 17341937932116357290
def w917 : Nat := 17338858569413427200
def w918 : Nat := 18446727173013237920
def w919 : Nat := 866956156969946120
def w920 : Nat := 18422801799987261600
def w921 : Nat := 18424225710495236010
def w922 : Nat := 18445320141726740720
def w923 : Nat := 22782911724974320
def w924 : Nat := 17339123482996306160
def w925 : Nat := 18446726829415854160
def w926 : Nat := 15982393049595305420
def w927 : Nat := 6124988953138320640
def w928 : Nat := 579847299791587340
def w929 : Nat := 17721664537829048320
def w930 : Nat := 724798065198694400
def w931 : Nat := 11596769043179110400
def w932 : Nat := 6849693559848632320
def w933 : Nat := 9857478863247690956
def w934 : Nat := 17721929451411927280
def w935 : Nat := 12321567108377804800
def w936 : Nat := 15402545749803718080
def w937 : Nat := 6704836252929907980
def w938 : Nat := 15982242639840564480
def w939 : Nat := 18014662396467015680
def w940 : Nat := 70369774986199280
def w941 : Nat := 18397485888349208560
def w942 : Nat := 12610095452247822080
def w943 : Nat := 9857254562875572428
def w944 : Nat := 17721945944086347760
def w945 : Nat := 11596770073971261680
def w946 : Nat := 6125175870115086080
def w947 : Nat := 6147694899049332720
def w948 : Nat := 12657946198299774720
def w949 : Nat := 17578572591318409890
def w950 : Nat := 18389228770771053090
def w951 : Nat := 18442521541036015520
def w952 : Nat := 868077658830538760
def w953 : Nat := 4222167601315850
def w954 : Nat := 67642986148679920
def w955 : Nat := 17361464872083148880
def w956 : Nat := 18442521197438631760
def w957 : Nat := 67730947078922480
def w958 : Nat := 187647121205930
def w959 : Nat := 578725797930994700
def w960 : Nat := 6845487927871409920
def w961 : Nat := 6727546665606908940
def w962 : Nat := 6187102340690804940
def w963 : Nat := 6147413492792033280
def w964 : Nat := 6869413300897386240
def w965 : Nat := 16927342153366634496
def w966 : Nat := 12587190073825341102
def w967 : Nat := 18446674533894045888
def w968 : Nat := 4539908800911572736
def w969 : Nat := 13889101254044418048
def w970 : Nat := 13816949832134142634
def w971 : Nat := 18392699782951862016
def w972 : Nat := 4557430618215890688
def w973 : Nat := 12538212680541974016
def w974 : Nat := 12586998011477753856
def w975 : Nat := 280427004755724
def w976 : Nat := 864971504121609984
def w977 : Nat := 18157293974023023274
def w978 : Nat := 18443365278771576576
def w979 : Nat := 18378077429350272012
def w980 : Nat := 16186184042337591456
def w981 : Nat := 17197558131071778816
def w982 : Nat := 17197820544983690922
def w983 : Nat := 18226067696211984384
def w984 : Nat := 14920144093975609344
def w985 : Nat := 18226332609794863344
def w986 : Nat := 3526583422635012336
def w987 : Nat := 12316782033772609536
def w988 : Nat := 18446463479201071308
def w989 : Nat := 5788339744133107796
def w990 : Nat := 17307333372014493696
def w991 : Nat := 18446726691976900656
def w992 : Nat := 17365019180859715824
def w993 : Nat := 17307598285597372656
def w994 : Nat := 18427509951728167594
def w995 : Nat := 1139130107186577612
def w996 : Nat := 6076570103172059216
def w997 : Nat := 13455342791504362234
def w998 : Nat := 18388478689092370416
def w999 : Nat := 14915938461998386944
def w1000 : Nat := 3688729501932519408
def w1001 : Nat := 11574498297714368736
def w1002 : Nat := 18085047624745549566
def w1003 : Nat := 5787218242272515156
def w1004 : Nat := 18442521936173006844
def w1005 : Nat := 18084972565897067194
def w1006 : Nat := 18442521059999678256
def w1007 : Nat := 67766131451019504
def w1008 : Nat := 18442296759627559728
def w1009 : Nat := 67779377130163452
def w1010 : Nat := 14450019894223751304
def w1011 : Nat := 18062249259728240640
def w1012 : Nat := 17524350579108937728
def w1013 : Nat := 868294004923223244
def w1014 : Nat := 14757183328101338124
def w1015 : Nat := 3002396888967850
def w1016 : Nat := 12320159733493923840
def w1017 : Nat := 12297642422546596000
def w1018 : Nat := 12252605739067637760
def w1019 : Nat := 54268372086475980
def w1020 : Nat := 10126498280243760264
def w1021 : Nat := 12657929705625354240
def w1022 : Nat := 9261793957447762056
def w1023 : Nat := 6845751810662137600
def w1024 : Nat := 11574251045037015040
def w1025 : Nat := 2815479912202410
def w1026 : Nat := 18432388579311026112
def w1027 : Nat := 2531904945526088226
def w1028 : Nat := 18378344559136276224
def w1029 : Nat := 16927604859336322798
def w1030 : Nat := 11577253441925982890
def w1031 : Nat := 12299236757356915370
def w1032 : Nat := 12317044739742297838
def w1033 : Nat := 12252616777133591050
def w1034 : Nat := 6148914326164296960
def w1035 : Nat := 11574427997689651440
def w1036 : Nat := 723402415575534250
def w1037 : Nat := 868082022517312512
def w1038 : Nat := 18229710361055785212
def w1039 : Nat := 17216886368671541998
def w1040 : Nat := 2459715410076019234
def w1041 : Nat := 13889326379050257600
def w1042 : Nat := 723577650241251850
def w1043 : Nat := 9857403804399208584
def w1044 : Nat := 11596945652234363040
def w1045 : Nat := 724809103264647690
def w1046 : Nat := 4899991162510656512
def w1047 : Nat := 19140590478557252
def w1048 : Nat := 360293467831665920
def w1049 : Nat := 5764695485306654720
def w1050 : Nat := 6196671613727866880
def w1051 : Nat := 23925373025976320
def w1052 : Nat := 18446463333172183210
def w1053 : Nat := 6124895494649937920
def w1054 : Nat := 71776849222369450
def w1055 : Nat := 18374967589559402410
def w1056 : Nat := 13835269164735971328
def w1057 : Nat := 864704322795998208
def w1058 : Nat := 18446475848706886668
def w1059 : Nat := 14699749187159851008
def w1060 : Nat := 57420895262343168
def w1061 : Nat := 14757394382794312704
def w1062 : Nat := 12321754755499010730
def w1063 : Nat := 14699974363705298124
def w1064 : Nat := 18446744069414584320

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

def s1_T : Nat := 10272304543006887566
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,128]
def s1_QM : List Nat := [1,16,32,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 10082024555308289002
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(3689348814741910323,3,[0,3,2],false),(18374966859414961920,3,[2,1,0],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(0,0,2),(3,3,1)]),(0,[(3,0,2)]),(0,[(1,0,2)]),(0,[(1,0,2),(0,3,1)]),(0,[(2,0,2)]),(0,[(3,0,2),(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6,7,8,9,11,15],[0,2,4,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,64,128,256,512,2048,32768]
def s3_QM : List Nat := [1,4,16,1024,4096,8192,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 15 15 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[2,1,3,0,16,8,15,18,17,19,20,22,5,13,21,23],[24,12,4,6,9,25,29,33,34,14,7,10,26,27,11,28],[30,31,32,35,36]]
def s3_d_2 : List (List Nat) := [[w17,w18,w19],[w20,w16,w17],[w21,w22,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w17,w18,w2,w23],[w22,w3,w18,w19],[w24,w4,w2,w23],[w16,w17,w2,w23],[w20,w16,w22,w3],[w22,w3,w25,w2],[w22,w26,w3,w2],[w27,w22,w17,w2],[w17,w4,w19,w2],[w20,w17,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 7 [73942118]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 10 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w28,w3,w4,w2,w23],[w22,w3,w18,w2,w23],[w3,w18,w4,w19,w23],[w29,w3,w4,w2,w23],[w3,w4,w30,w2,w23],[w16,w3,w31,w2,w23],[w16,w22,w3,w2,w23],[w20,w16,w3,w4,w23],[w32,w3,w4,w2,w23],[w32,w3,w4,w23],[w3,w4,w19,w2,w33],[w3,w4,w34,w2,w23],[w3,w4,w34,w23],[w3,w4,w25,w2,w23],[w27,w22,w3,w2],[w22,w17,w4,w2,w23],[w17,w4,w2,w23],[w3,w35,w4,w2,w23],[w22,w3,w4,w19,w2],[w20,w22,w3,w4,w2],[w3,w4,w2,w36,w23],[w3,w4,w37,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 10) (nx := s3_x_3) (decHints s3_P 46 [13333313589206066182,7726780727032876559,6578481471239010816,177620648267]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 22 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w3,w18,w4,w2,w23],[w16,w3,w4,w2,w23],[w3,w31,w4,w2,w23],[w3,w4,w2,w23,w33],[w27,w3,w4,w2,w23],[w22,w3,w4,w2,w23],[w3,w4,w19,w2,w23],[w20,w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 22) (nx := s3_x_4) (decHints s3_P 170 [6926553892225300403,1238966755267707105,16213434863495292688,16180029982610897824,146935459907374610,12849334927524862752,14051250706229369898,2368928915072615171,1666951254063301563,12826818760842151873,1020930301263461563,2513339247403403456,2369210242663902001,15474148553195]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 8 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 8) (nx := s3_x_5) (decHints s3_P 14 [798186718893271523,1]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 198161407307416256
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[6,7,9],[0,1,2,3,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [64,128,512]
def s4_QM : List Nat := [1,2,4,8,16,32,256,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 8191 3 13 8192 67117057 549755813887 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [53216]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 9263482833078222990
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[3,2,1],true),(14757395258967641292,3,[3,2,0],true)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[0]],[1,2,3,7,15],[0,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,128,32768]
def s5_QM : List Nat := [1,16,32,64,256,512,1024,2048,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,4,2,3,6,9,8,10,5]]
def s5_d_2 : List (List Nat) := [[w38,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 1 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w3,w4,w2,w40],[w14,w3,w4,w39],[w38,w4,w2,w23],[w11,w3,w4,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 1) (nx := s5_x_2) (decHints s5_P 2 [36]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 4 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w0,w3,w4,w2,w23],[w14,w3,w4,w2,w23],[w11,w3,w4,w2,w23],[w3,w4,w2,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 13 [9299231449153]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 4 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 4) (nx := s5_x_4) (decHints s5_P 19 [244164012115366676,918846]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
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

def s7_T : Nat := 628261734531467448
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,32,128,2048]
def s7_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[2,0,1,3]]
def s7_d_3 : List (List Nat) := [[w0,w4,w2,w23],[w20,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 4 [12816]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 9290504843165597934
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s8_B s1_B s1_L (by decide +kernel)
def s8_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6,7,15],[0,4,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64,128,32768]
def s8_QM : List Nat := [1,16,256,512,1024,2048,4096,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [992]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 9865848474609289450
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s9_B s1_B s1_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,5,6,7,11,15],[0,2,4,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,64,128,2048,32768]
def s9_QM : List Nat := [1,4,16,256,512,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [992]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 200976200024851146
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,64,128,512]
def s10_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,1,3]]
def s10_d_3 : List (List Nat) := [[w11,w4,w2,w23],[w27,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 4 [12816]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 16918593107414149834
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s11_QM : List Nat := [1,4,16,32,256,1024,4096]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 786453085251308266
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512,2048]
def s12_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 9263616956316973706
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (4919131752989213764,5,[2,3,4],false) := mkSlice (w := 2) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (12297829382473034410,5,[4,3,2,1],true) := mkSlice (w := 1) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (18374966859414961920,5,[0,2,1,4],false) := mkSlice (w := 8) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (281470681808895,4,[0,3,2,1],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,4,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (2459565876494606882,3,[4,2,3],true) := mkSlice (w := 1) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SliceProp true s13_R s13_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SliceProp true s13_R s13_T (56294136361779,3,[3,0,2],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_16 : SliceProp true s13_R s13_T (14757170082422194176,3,[3,2,0],true) := mkSlice (w := 18) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(14757395258967641292,7,[0,2,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(4919131752989213764,5,[2,3,4],false),(12297829382473034410,5,[4,3,2,1],true),(18374966859414961920,5,[0,2,1,4],false),(71777214294589695,5,[0,1,4,2],false),(3689348814741910323,5,[0,3,2,4],false),(14699973487531969536,4,[0,2,4],false),(71776119077928960,4,[0,1,2],false),(281470681808895,4,[0,3,2,1],false),(1085102592571150095,4,[0,1,4,3],false),(2459565876494606882,3,[4,2,3],true),(12297641735351828480,3,[3,2,1],true),(868082074056920076,3,[0,4,3],false),(56294136361779,3,[3,0,2],false),(14757170082422194176,3,[3,2,0],true)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_16
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(1,[(2,1,2)]),(0,[(0,1,2)]),(0,[(1,0,1),(3,1,2)]),(0,[(1,0,1),(0,1,2)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(3,[(3,0,1)]),(1,[(2,1,3)]),(3,[(0,0,2),(3,3,1)]),(0,[(1,1,3)]),(1,[(1,1,2)]),(1,[(1,1,3)]),(0,[(2,2,3)]),(4,[(2,2,3)]),(0,[(3,0,1),(3,4,3)]),(0,[(3,1,3),(1,4,0)]),(0,[(0,1,2),(0,2,3)]),(0,[(3,1,2)]),(0,[(2,2,3),(3,1,2)]),(0,[(0,2,3)]),(1,[(0,2,3)]),(1,[(2,2,3)]),(3,[(0,0,1)]),(0,[(3,1,3),(3,0,1)]),(1,[(1,1,3),(0,4,2)]),(0,[(0,2,3),(1,4,1)]),(2,[(1,2,3)]),(0,[(3,0,3),(1,4,1)]),(2,[(2,0,2),(3,4,1)]),(0,[(3,0,3),(0,2,3)]),(2,[(0,0,1)]),(3,[(0,1,2)]),(0,[(3,0,3),(1,1,3)]),(3,[(1,0,2),(0,3,1)]),(0,[(3,1,3),(3,0,3)]),(1,[(1,2,3)]),(0,[(2,2,3),(3,0,3)]),(4,[(0,0,1)]),(0,[(0,1,3),(1,0,1)]),(1,[(0,1,3)]),(0,[(3,1,3),(1,0,1)]),(1,[(2,0,1),(1,4,2)]),(3,[(2,0,1),(3,3,2)]),(1,[(2,0,1),(3,4,3)]),(1,[(2,0,1),(1,1,3)]),(0,[(0,1,3)]),(1,[(2,1,3),(2,0,1)]),(7,[(2,1,3)]),(7,[(2,0,2)]),(3,[(0,1,2),(1,3,0)]),(0,[(1,1,3),(2,4,0)]),(1,[(0,0,3),(1,4,1)]),(1,[(0,0,3),(1,4,2)]),(3,[(1,1,2),(2,3,0)]),(1,[(2,2,3),(0,0,3)]),(1,[(0,1,2),(1,1,2)]),(1,[(2,1,2),(1,4,3)]),(0,[(0,1,3),(1,4,0)]),(1,[(0,1,3),(1,4,2)]),(3,[(1,0,2)]),(1,[(1,1,3),(2,4,2)]),(0,[(2,1,3),(1,4,0)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(1,[(2,1,3),(3,1,3)]),(0,[(2,1,3),(3,1,3)]),(1,[(3,1,3)]),(1,[(0,2,3),(3,4,1)]),(1,[(1,2,3),(0,4,1)]),(0,[(2,2,3),(1,4,0)]),(1,[(3,2,3)]),(3,[(1,0,1)]),(0,[(1,0,1),(0,4,3)]),(3,[(2,0,1)]),(3,[(2,0,2)]),(3,[(0,0,1),(1,0,1)]),(3,[(2,0,1),(1,3,2)]),(3,[(0,0,2)]),(3,[(0,0,2),(1,3,1)]),(3,[(1,0,2),(2,3,1)]),(3,[(2,0,2),(3,0,2)]),(3,[(3,0,2)]),(3,[(0,1,2),(3,3,0)]),(3,[(1,1,2)]),(3,[(1,1,2),(0,3,0)]),(3,[(2,1,2)]),(3,[(3,1,2)]),(2,[(0,0,2),(1,4,3)]),(2,[(0,0,2)]),(0,[(1,1,3),(0,4,2)]),(2,[(0,0,2),(1,2,3)]),(0,[(2,2,3),(3,1,3)]),(2,[(0,1,2)]),(2,[(2,1,2)]),(2,[(2,0,2)]),(2,[(2,0,2),(1,2,3)]),(0,[(3,1,3),(0,2,3)]),(3,[(3,0,1),(3,3,2)]),(0,[(0,1,2),(3,4,3)]),(0,[(3,1,3),(0,1,2)]),(0,[(0,2,3),(2,4,1)]),(0,[(3,1,2),(3,4,3)]),(0,[(3,1,2),(0,1,3)]),(0,[(3,1,2),(3,1,3)]),(0,[(0,1,3),(3,4,2)]),(0,[(0,2,3),(1,1,3)]),(0,[(2,1,3),(3,4,2)]),(0,[(3,1,3),(3,4,2)]),(0,[(2,2,3),(1,4,1)]),(2,[(0,1,2),(1,4,3)]),(1,[(3,1,2),(1,4,3)]),(2,[(0,1,2),(1,2,3)]),(2,[(2,1,2),(1,2,3)]),(0,[(0,1,2),(0,2,3),(3,1,3)]),(0,[(2,2,3),(3,1,2),(3,1,3)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,7,9,11,12,13,14,15,17,18,19,23,31],[0,2,4,5,6,8,10,16,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,128,512,2048,4096,8192,16384,32768,131072,262144,524288,8388608,2147483648]
def s13_QM : List Nat := [1,4,16,32,64,256,1024,65536,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 132 132 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[9,5,4,6,2,3,1,8,7,10,0,11,15,12,13,14],[16,43,23,111,27,22,83,32,28,54,37,64,17,47,56,105],[38,109,25,21,98,34,48,41,59,24,45,76,110,66,39,88],[80,26,29,75,102,87,36,52,30,112,65,121,18,62,94,106],[44,73,42,50,70,122,108,77,91,84,90,132,415,113,426,72],[117,103,79,133,307,183,630,125,1723,184,663,137,126,383,384,413],[611,1724,153,160,20,107,385,397,591,651,100,134,140,143,146,155],[46,387,585,595,1237,1725,135,136,138,139,141,144,150,151,163,19],[262,295,326,400,81,565,608,124,142,147,149,154,156,158,176,178],[192,221,243,311,328,332,334,345,390,394,398,506,508,1235,2061,145],[148,152,157,159,172,190,222,235,246,249,255,273,278,280,281,284],[313,314,315,316,327,339,346,349,353,35,382,386,424,74,85,504],[569,594,599,682,688,703,1053,1991,1992,169,177,53,179,188,189,104],[203,204,208,212,218,219,228,231,233,239,244,253,259,263,269,272],[276,285,293,296,310,329,333,336,341,355,358,360,361,368,389,396],[407,408,416,418,432,433,436,31,507,609,652,674,690,33,123,1052],[1236,161,164,167,170,174,182,187,206,207,210]]
def s13_d_2 : List (List Nat) := [[w41,w19,w42],[w43,w44,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3_0 : List (List Nat) := [[w41,w19,w23,w45],[w46,w47,w19,w42],[w44,w41,w23,w45],[w43,w44,w46,w47],[w41,w2,w42,w23],[w43,w41,w2,w23],[w48,w0,w19,w42],[w43,w48,w44,w0],[w0,w47,w2,w49],[w3,w4,w50,w49],[w3,w51,w52,w53],[w54,w55,w19,w42],[w11,w56,w19,w42],[w43,w44,w54,w55],[w43,w11,w44,w56],[w57,w58,w3,w55],[w59,w58,w41,w23],[w3,w60,w2,w49],[w3,w18,w61,w49],[w16,w62,w19,w42],[w62,w4,w2,w49],[w43,w44,w16,w62],[w63,w58,w64,w23],[w56,w3,w2,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_0 : LevelN true s13_T 3 s13_d_3_0 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 14 [17302691196052828191,2234330908267126657,558079377912]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3_1 : List (List Nat) := [[w3,w65,w2,w49],[w57,w66,w3,w2],[w57,w56,w3,w2],[w57,w62,w4,w2],[w57,w58,w64,w4],[w67,w58,w64,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_1 : LevelN true s13_T 3 s13_d_3_1 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 0 []) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3 : List (List Nat) := (s13_d_3_0 ++ s13_d_3_1)
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := (LevelN_append s13_l_3_0 s13_l_3_1)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 30 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w3,w4,w68,w69,w45],[w44,w3,w4,w69,w53],[w44,w3,w4,w69,w70],[w71,w3,w4,w2,w45],[w72,w3,w4,w2,w23],[w46,w73,w15,w23,w45],[w46,w41,w2,w23,w45],[w48,w46,w2,w23,w45],[w46,w47,w19,w23,w45],[w44,w46,w47,w23,w45],[w46,w47,w2,w42,w23],[w43,w46,w47,w2,w23],[w44,w46,w3,w74,w45],[w75,w46,w3,w23,w45],[w46,w3,w76,w19,w42],[w43,w44,w46,w3,w76],[w3,w4,w19,w77,w45],[w46,w3,w4,w68,w45],[w78,w4,w2,w23,w45],[w3,w76,w79,w2,w42],[w3,w4,w79,w52,w45],[w43,w3,w4,w80,w39],[w81,w3,w2,w23,w82],[w27,w81,w3,w2,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 12 [4590276600774270763,4576211048585986556,11]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w81,w3,w4,w2,w49],[w84,w3,w4,w2,w42],[w81,w4,w2,w83,w85],[w86,w81,w3,w2,w83],[w0,w2,w15,w23,w87],[w88,w89,w15,w23,w45],[w90,w73,w15,w23,w45],[w91,w0,w76,w2,w23],[w92,w76,w2,w15,w23],[w93,w3,w2,w23,w94],[w48,w41,w2,w23,w45],[w48,w0,w19,w23,w45],[w48,w44,w0,w23,w45],[w48,w0,w2,w42,w23],[w43,w48,w0,w2,w23],[w95,w0,w2,w23,w45],[w0,w47,w19,w2,w42],[w89,w47,w2,w23,w45],[w43,w0,w47,w2,w39],[w0,w96,w2,w23,w45],[w20,w0,w47,w2,w42],[w97,w47,w2,w23,w45],[w43,w44,w0,w47,w2],[w98,w3,w2,w42,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 14 [18176497242093121567,4599292460327251923,979172791281]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_2 : List (List Nat) := [[w43,w98,w3,w2,w23],[w92,w3,w2,w61,w23],[w99,w3,w2,w23,w45],[w3,w76,w2,w100,w42],[w92,w3,w76,w2,w39],[w0,w3,w76,w2,w49],[w0,w3,w101,w2,w42],[w44,w92,w3,w76,w2],[w43,w3,w4,w50,w39],[w20,w3,w4,w50,w42],[w102,w3,w4,w2,w49],[w103,w3,w4,w2,w42],[w104,w3,w4,w2,w49],[w105,w15,w23,w39,w45],[w20,w105,w15,w23,w45],[w106,w4,w2,w23,w107],[w106,w4,w2,w23,w108],[w106,w109,w2,w23,w45],[w106,w110,w2,w23,w45],[w106,w4,w2,w23,w111],[w106,w4,w2,w23,w112],[w106,w113,w2,w23,w45],[w106,w114,w2,w23,w45],[w106,w115,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_2 : LevelN true s13_T 4 s13_d_4_2 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 4 [4013888496]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_3 : List (List Nat) := [[w106,w116,w2,w23,w45],[w106,w4,w2,w83,w45],[w117,w106,w4,w2,w45],[w106,w118,w2,w23,w45],[w119,w15,w23,w39,w45],[w14,w4,w15,w39,w107],[w14,w4,w15,w49,w45],[w14,w3,w4,w83,w120],[w43,w58,w3,w121,w4],[w57,w58,w14,w3,w4],[w122,w4,w23,w52,w45],[w91,w123,w2,w23,w45],[w91,w3,w4,w124,w23],[w3,w4,w2,w68,w125],[w3,w4,w2,w126,w42],[w58,w3,w4,w15,w49],[w127,w3,w4,w2,w39],[w128,w3,w4,w2,w49],[w58,w3,w4,w129,w42],[w130,w3,w4,w2,w42],[w127,w44,w3,w4,w2],[w3,w131,w2,w132,w45],[w133,w3,w116,w2,w42],[w91,w3,w116,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_3 : LevelN true s13_T 4 s13_d_4_3 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 0 []) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_4 : List (List Nat) := [[w3,w4,w2,w83,w108],[w3,w4,w2,w42,w134],[w91,w117,w3,w4,w2],[w135,w3,w51,w2,w45],[w135,w3,w51,w23,w45],[w3,w51,w19,w52,w45],[w3,w51,w2,w68,w45],[w3,w51,w2,w39,w53],[w43,w3,w51,w39,w136],[w3,w51,w2,w49,w45],[w44,w3,w51,w2,w53],[w20,w3,w51,w83,w45],[w20,w3,w51,w52,w45],[w137,w3,w51,w2,w136],[w138,w3,w51,w2,w23],[w139,w3,w51,w23,w136],[w117,w3,w51,w2,w42],[w3,w51,w83,w52,w45],[w140,w3,w51,w2,w23],[w3,w115,w141,w2,w45],[w3,w116,w2,w42,w142],[w54,w4,w2,w42,w142],[w3,w4,w2,w143,w49],[w11,w123,w2,w83,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_4 : LevelN true s13_T 4 s13_d_4_4 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 1 [3407]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_5 : List (List Nat) := [[w117,w11,w123,w2,w45],[w123,w2,w23,w144,w45],[w11,w123,w145,w23,w45],[w11,w146,w19,w39,w45],[w54,w55,w19,w23,w45],[w11,w56,w19,w23,w45],[w11,w54,w4,w19,w42],[w11,w3,w4,w83,w120],[w44,w54,w55,w23,w45],[w11,w44,w56,w23,w45],[w43,w11,w44,w54,w4],[w147,w44,w58,w3,w4],[w3,w148,w2,w23,w45],[w137,w3,w148,w2,w45],[w3,w149,w2,w42,w23],[w58,w3,w55,w150,w23],[w58,w138,w3,w55,w23],[w11,w57,w58,w3,w4],[w59,w58,w54,w55,w23],[w59,w11,w58,w56,w23],[w11,w56,w2,w42,w23],[w43,w11,w56,w2,w23],[w54,w55,w2,w42,w23],[w43,w54,w55,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_5 : LevelN true s13_T 4 s13_d_4_5 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 25 [17455676110072442911,8013012316586000132,8022879401703060468,14119698538590880757,19042333247]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_6 : List (List Nat) := [[w11,w151,w23,w52,w45],[w11,w152,w153,w23,w45],[w135,w123,w3,w23,w45],[w123,w3,w2,w68,w45],[w123,w3,w2,w49,w45],[w117,w123,w3,w2,w42],[w154,w123,w2,w83,w45],[w140,w123,w3,w2,w23],[w3,w155,w4,w2,w49],[w58,w12,w3,w4,w49],[w137,w3,w156,w2,w45],[w157,w158,w2,w23,w45],[w157,w4,w2,w159,w23],[w3,w160,w2,w23,w45],[w3,w161,w2,w83,w45],[w162,w3,w2,w23,w45],[w3,w163,w2,w23,w45],[w3,w4,w2,w164,w23],[w3,w4,w2,w165,w83],[w137,w166,w58,w3,w4],[w167,w3,w4,w2,w23],[w168,w3,w4,w2,w23],[w3,w169,w2,w83,w45],[w137,w3,w4,w2,w170]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_6 : LevelN true s13_T 4 s13_d_4_6 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 0 []) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_7 : List (List Nat) := [[w171,w3,w4,w2,w23],[w3,w169,w2,w83,w172],[w173,w3,w169,w2,w172],[w174,w3,w4,w2,w23],[w137,w175,w3,w4,w2],[w176,w3,w4,w2,w23],[w3,w4,w177,w52,w45],[w178,w3,w4,w2,w42],[w3,w179,w4,w2,w180],[w181,w3,w182,w2,w42],[w3,w182,w183,w2,w42],[w20,w3,w182,w2,w184],[w20,w3,w182,w2,w49],[w3,w4,w2,w185,w49],[w3,w4,w19,w186,w42],[w43,w44,w3,w4,w186],[w187,w3,w4,w2,w49],[w188,w3,w189,w2,w23],[w188,w3,w4,w190,w49],[w43,w3,w4,w190,w191],[w43,w3,w60,w190,w39],[w3,w60,w2,w192,w42],[w193,w3,w2,w23,w45],[w173,w3,w60,w2,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_7 : LevelN true s13_T 4 s13_d_4_7 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 1 [0]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_8 : List (List Nat) := [[w3,w60,w19,w2,w42],[w43,w3,w60,w2,w39],[w20,w3,w60,w2,w42],[w43,w44,w3,w60,w2],[w43,w194,w3,w190,w39],[w194,w3,w126,w23,w45],[w194,w3,w190,w23,w120],[w194,w3,w190,w195,w45],[w3,w4,w2,w190,w49],[w196,w3,w4,w190,w23],[w3,w4,w190,w23,w49],[w3,w4,w190,w49,w39],[w197,w3,w4,w2,w45],[w188,w3,w4,w2,w198],[w199,w200,w3,w4,w39],[w188,w200,w3,w4,w49],[w3,w4,w2,w201,w184],[w178,w3,w4,w2,w184],[w178,w3,w4,w2,w49],[w178,w4,w2,w42,w202],[w203,w178,w4,w2,w42],[w204,w3,w4,w2,w49],[w188,w4,w2,w202,w49],[w3,w4,w2,w83,w205]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_8 : LevelN true s13_T 4 s13_d_4_8 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 2 [61263]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_9 : List (List Nat) := [[w206,w3,w4,w2,w49],[w207,w206,w3,w4,w2],[w208,w3,w2,w42,w23],[w43,w208,w3,w2,w23],[w3,w209,w47,w2,w23],[w43,w3,w18,w61,w39],[w20,w3,w18,w61,w42],[w3,w18,w76,w2,w49],[w3,w18,w101,w2,w42],[w3,w4,w2,w42,w210],[w3,w4,w2,w83,w87],[w16,w62,w19,w23,w45],[w62,w4,w19,w2,w42],[w43,w62,w4,w2,w39],[w20,w62,w4,w2,w42],[w44,w16,w62,w23,w45],[w43,w44,w62,w4,w2],[w16,w62,w2,w42,w23],[w43,w16,w62,w2,w23],[w3,w4,w2,w211,w42],[w212,w3,w4,w2,w49],[w213,w3,w4,w2,w42],[w3,w4,w2,w214,w83],[w215,w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_9 : LevelN true s13_T 4 s13_d_4_9 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 17 [2661661554563674447,17811459408239456847,8030745170829655922,6]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_10 : List (List Nat) := [[w63,w58,w16,w3,w23],[w48,w3,w4,w19,w42],[w43,w48,w44,w3,w4],[w3,w4,w47,w2,w49],[w43,w3,w4,w216,w2],[w217,w3,w116,w2,w42],[w3,w4,w2,w61,w49],[w3,w4,w218,w52,w45],[w3,w4,w2,w219,w184],[w3,w220,w76,w2,w49],[w221,w3,w101,w2,w42],[w221,w3,w76,w2,w49],[w135,w146,w3,w2,w45],[w135,w3,w222,w2,w45],[w135,w3,w4,w2,w223],[w3,w4,w2,w224,w184],[w135,w3,w222,w23,w45],[w135,w3,w4,w223,w23],[w56,w3,w19,w2,w42],[w225,w3,w4,w2,w224],[w226,w3,w4,w227,w2],[w228,w3,w4,w2,w49],[w229,w3,w2,w39,w45],[w146,w3,w2,w49,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_10 : LevelN true s13_T 4 s13_d_4_10 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 9 [1508727857882591327,20336]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_11 : List (List Nat) := [[w3,w230,w4,w2,w49],[w20,w3,w116,w2,w184],[w43,w56,w3,w2,w39],[w3,w54,w4,w2,w49],[w3,w231,w4,w2,w49],[w3,w232,w2,w49,w45],[w3,w4,w233,w49,w45],[w234,w3,w2,w49,w45],[w235,w65,w2,w23,w120],[w236,w65,w2,w23,w45],[w236,w65,w2,w23,w120],[w237,w3,w4,w2,w49],[w20,w3,w65,w2,w42],[w3,w4,w2,w238,w49],[w226,w3,w4,w2,w120],[w135,w3,w115,w2,w120],[w239,w3,w4,w23,w120],[w3,w4,w2,w224,w49],[w20,w3,w116,w2,w49],[w20,w56,w3,w2,w42],[w139,w58,w3,w4,w49],[w43,w240,w3,w4,w2],[w43,w44,w56,w3,w2],[w137,w3,w241,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_11 : LevelN true s13_T 4 s13_d_4_11 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 7 [4895798817825178608,831]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_12 : List (List Nat) := [[w137,w242,w131,w2,w45],[w137,w243,w131,w2,w45],[w57,w3,w244,w4,w2],[w138,w66,w3,w2,w23],[w245,w138,w3,w4,w2],[w246,w57,w3,w4,w2],[w138,w3,w4,w2,w247],[w248,w57,w3,w4,w2],[w57,w3,w249,w4,w2],[w138,w3,w4,w2,w250],[w3,w251,w2,w83,w45],[w58,w64,w4,w150,w23],[w138,w3,w252,w2,w23],[w57,w3,w54,w4,w2],[w138,w56,w3,w2,w23],[w128,w57,w3,w4,w2],[w138,w62,w4,w2,w23],[w138,w253,w4,w2,w23],[w212,w57,w3,w4,w2],[w57,w3,w231,w4,w2],[w57,w58,w3,w4,w254],[w57,w58,w16,w3,w4],[w58,w138,w64,w4,w23],[w67,w58,w16,w3,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_12 : LevelN true s13_T 4 s13_d_4_12 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 14 [17464680487135938415,7852078189739798406]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_13 : List (List Nat) := [[w59,w58,w16,w62,w23],[w43,w255,w3,w4,w2],[w58,w256,w3,w2,w23],[w43,w62,w257,w2,w23],[w258,w4,w2,w23,w45],[w259,w151,w2,w23,w45],[w260,w4,w2,w23,w45],[w261,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_13 : LevelN true s13_T 4 s13_d_4_13 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 1 [1391]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_4 : List (List Nat) := (((s13_d_4_0 ++ (s13_d_4_1 ++ s13_d_4_2)) ++ ((s13_d_4_3 ++ s13_d_4_4) ++ (s13_d_4_5 ++ s13_d_4_6))) ++ ((s13_d_4_7 ++ (s13_d_4_8 ++ s13_d_4_9)) ++ ((s13_d_4_10 ++ s13_d_4_11) ++ (s13_d_4_12 ++ s13_d_4_13))))
set_option maxRecDepth 16384 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append (LevelN_append (LevelN_append s13_l_4_0 (LevelN_append s13_l_4_1 s13_l_4_2)) (LevelN_append (LevelN_append s13_l_4_3 s13_l_4_4) (LevelN_append s13_l_4_5 s13_l_4_6))) (LevelN_append (LevelN_append s13_l_4_7 (LevelN_append s13_l_4_8 s13_l_4_9)) (LevelN_append (LevelN_append s13_l_4_10 s13_l_4_11) (LevelN_append s13_l_4_12 s13_l_4_13))))
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 320 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := [[w44,w3,w4,w19,w69,w45],[w262,w3,w4,w19,w23,w45],[w3,w4,w19,w69,w42,w45],[w263,w3,w4,w19,w69,w45],[w3,w4,w2,w69,w23,w53],[w3,w4,w2,w69,w23,w120],[w20,w44,w3,w4,w69,w45],[w44,w3,w115,w69,w23,w45],[w44,w3,w4,w264,w69,w45],[w265,w44,w3,w4,w69,w45],[w44,w3,w4,w69,w45,w266],[w43,w44,w3,w4,w69,w45],[w3,w4,w2,w69,w195,w45],[w137,w3,w4,w2,w69,w45],[w137,w3,w4,w69,w23,w45],[w137,w3,w4,w69,w45],[w3,w4,w2,w267,w23,w136],[w3,w4,w2,w69,w83,w45],[w117,w3,w4,w2,w69,w45],[w59,w58,w3,w4,w69,w23],[w3,w4,w268,w69,w23,w45],[w269,w58,w3,w4,w69,w23],[w43,w58,w3,w4,w69,w23],[w3,w4,w2,w264,w270,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 12 [139681442325196831,197850751834907]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w3,w4,w2,w69,w23,w70],[w3,w4,w2,w69,w23,w271],[w265,w272,w3,w4,w2,w45],[w3,w4,w2,w267,w23,w273],[w3,w4,w2,w69,w274,w45],[w275,w3,w4,w2,w69,w45],[w269,w276,w3,w4,w2,w23],[w43,w276,w3,w4,w2,w23],[w3,w4,w2,w23,w277,w45],[w278,w3,w4,w2,w23,w45],[w3,w4,w279,w69,w23,w45],[w152,w3,w4,w69,w23,w45],[w3,w4,w2,w280,w23,w45],[w281,w3,w4,w2,w23,w45],[w3,w4,w282,w69,w23,w45],[w3,w4,w283,w69,w23,w45],[w3,w4,w2,w284,w23,w45],[w3,w4,w2,w285,w23,w45],[w3,w4,w145,w69,w23,w45],[w3,w4,w286,w69,w23,w45],[w27,w46,w2,w15,w23,w45],[w46,w76,w2,w15,w23,w45],[w44,w46,w4,w15,w23,w45],[w58,w46,w4,w15,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 18 [7017949607518007359,3142348887284924854]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_2 : List (List Nat) := [[w123,w3,w2,w23,w287,w45],[w123,w288,w3,w2,w23,w45],[w44,w46,w123,w3,w23,w45],[w123,w3,w2,w23,w39,w45],[w44,w123,w3,w2,w23,w45],[w46,w3,w4,w2,w289,w45],[w290,w46,w3,w4,w2,w45],[w43,w291,w3,w4,w2,w23],[w88,w44,w46,w3,w23,w45],[w46,w292,w3,w2,w23,w45],[w46,w3,w2,w73,w23,w45],[w46,w3,w73,w23,w45],[w46,w3,w2,w23,w94,w45],[w27,w46,w3,w19,w23,w45],[w27,w44,w46,w3,w23,w45],[w46,w3,w2,w293,w23,w45],[w46,w47,w2,w23,w45],[w46,w3,w2,w61,w23,w45],[w46,w3,w2,w23,w74,w45],[w46,w3,w76,w19,w23,w45],[w44,w46,w3,w76,w23,w45],[w46,w3,w76,w2,w42,w23],[w43,w46,w3,w76,w2,w23],[w46,w3,w4,w19,w42,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_2 : LevelN true s13_T 5 s13_d_5_2 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 72 [4283967473859410005,12695369140777219253,5438970779665545351,15374371985879391579,1953423080879812845,17316197460458339663,5761221250311476550,17830665019687691504,3570577329955]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_3 : List (List Nat) := [[w263,w46,w3,w4,w19,w45],[w44,w294,w3,w4,w23,w45],[w44,w46,w3,w115,w23,w45],[w44,w46,w3,w4,w45,w266],[w43,w44,w46,w3,w4,w45],[w137,w46,w3,w4,w23,w45],[w137,w46,w3,w4,w45],[w46,w3,w4,w2,w83,w45],[w117,w46,w3,w4,w2,w45],[w46,w3,w4,w268,w23,w45],[w43,w58,w46,w3,w4,w23],[w3,w4,w2,w23,w77,w45],[w46,w4,w2,w23,w202,w45],[w295,w3,w4,w2,w23,w45],[w152,w46,w3,w4,w23,w45],[w296,w3,w4,w2,w23,w45],[w46,w3,w4,w282,w23,w45],[w46,w3,w4,w145,w23,w45],[w44,w3,w76,w2,w297,w45],[w3,w76,w79,w2,w23,w45],[w3,w76,w2,w42,w297],[w44,w3,w115,w2,w297,w45],[w44,w3,w4,w298,w2,w45],[w3,w4,w79,w2,w42,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_3 : LevelN true s13_T 5 s13_d_5_3 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 39 [1966822132431519567,5411949387193195339,1509346164392541019,13196937181849980551,442327256945]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_4 : List (List Nat) := [[w299,w3,w161,w2,w23,w45],[w137,w3,w4,w2,w297,w45],[w300,w3,w4,w2,w23,w45],[w3,w4,w2,w42,w297,w136],[w3,w4,w2,w83,w297,w45],[w3,w4,w2,w23,w301,w136],[w3,w4,w2,w23,w302,w45],[w303,w4,w2,w23,w297,w45],[w3,w4,w2,w150,w297,w45],[w3,w4,w2,w23,w304,w45],[w3,w4,w305,w2,w23,w45],[w3,w4,w2,w297,w52,w45],[w3,w4,w2,w23,w306,w45],[w307,w3,w4,w2,w23],[w3,w60,w2,w80,w23,w45],[w3,w4,w80,w23,w39,w45],[w20,w3,w4,w80,w23,w45],[w3,w4,w2,w80,w42,w23],[w43,w3,w4,w2,w80,w23],[w27,w308,w3,w2,w23,w45],[w308,w3,w4,w23,w39,w45],[w27,w81,w3,w2,w23,w136],[w43,w27,w81,w3,w2,w23],[w3,w4,w2,w309,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_4 : LevelN true s13_T 5 s13_d_5_4 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 27 [14298757369073187466,18163502675526803532,1476935911692079]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_5 : List (List Nat) := [[w81,w4,w2,w310,w23,w45],[w81,w3,w4,w19,w2,w42],[w311,w3,w4,w2,w23,w45],[w43,w81,w3,w4,w2,w39],[w84,w3,w4,w2,w23,w45],[w20,w81,w3,w4,w2,w42],[w312,w3,w4,w2,w23,w45],[w43,w44,w81,w3,w4,w2],[w81,w3,w4,w2,w83,w23],[w81,w3,w4,w2,w83],[w81,w3,w4,w268,w2,w23],[w81,w3,w4,w2,w23,w52],[w81,w3,w4,w2,w282,w23],[w313,w314,w4,w2,w23,w45],[w0,w2,w15,w23,w315,w45],[w0,w2,w316,w15,w23,w45],[w88,w0,w15,w23,w39,w45],[w20,w88,w0,w15,w23,w45],[w0,w2,w73,w15,w23,w45],[w0,w73,w15,w23,w45],[w0,w2,w15,w23,w94,w45],[w0,w2,w15,w61,w23,w45],[w0,w2,w15,w23,w74,w45],[w0,w76,w2,w15,w42,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_5 : LevelN true s13_T 5 s13_d_5_5 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 35 [8572442781269712844,14710432311459340639,14952780605455529999,1005074368700453622,3816215000398048042]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_6 : List (List Nat) := [[w43,w0,w76,w2,w15,w23],[w89,w4,w2,w15,w23,w45],[w0,w4,w2,w15,w23,w53],[w0,w4,w2,w15,w23,w120],[w97,w4,w2,w15,w23,w45],[w0,w4,w2,w15,w195,w45],[w137,w0,w4,w2,w15,w45],[w93,w4,w2,w15,w23,w45],[w0,w4,w2,w15,w83,w45],[w117,w0,w4,w2,w15,w45],[w317,w4,w2,w15,w23,w45],[w0,w4,w2,w15,w23,w107],[w0,w4,w2,w15,w23,w108],[w91,w0,w4,w2,w23,w45],[w92,w4,w2,w15,w23,w45],[w0,w4,w282,w15,w23,w45],[w0,w4,w283,w15,w23,w45],[w44,w0,w3,w2,w315,w45],[w0,w3,w2,w23,w87],[w0,w3,w2,w316,w23,w136],[w88,w89,w3,w2,w23,w45],[w88,w0,w3,w2,w23,w53],[w88,w97,w3,w2,w23,w45],[w88,w93,w3,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_6 : LevelN true s13_T 5 s13_d_5_6 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 23 [5703739344479827919,14424830918987054323,1496120976060861]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_7 : List (List Nat) := [[w88,w0,w3,w2,w83,w45],[w117,w88,w0,w3,w2,w45],[w0,w3,w2,w318,w23,w45],[w319,w0,w3,w2,w23,w45],[w88,w92,w3,w2,w23,w45],[w90,w3,w2,w73,w23,w45],[w90,w3,w2,w23,w45],[w0,w2,w73,w320,w23,w45],[w0,w3,w2,w23,w321,w45],[w0,w3,w2,w23,w94,w136],[w27,w97,w3,w2,w23,w45],[w0,w3,w2,w23,w82,w45],[w27,w93,w3,w2,w23,w45],[w27,w0,w3,w2,w83,w45],[w63,w0,w3,w2,w23,w45],[w27,w322,w3,w2,w23,w45],[w27,w92,w3,w2,w23,w45],[w48,w0,w2,w23,w45],[w0,w47,w19,w2,w23,w45],[w0,w47,w2,w23,w39,w45],[w20,w0,w47,w2,w23,w45],[w44,w0,w47,w2,w23,w45],[w0,w47,w2,w42,w23],[w43,w0,w47,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_7 : LevelN true s13_T 5 s13_d_5_7 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 90 [1006678490473828155,1953291054591368490,249282234785988061,16083549668811669599,17280927358701581984,4268156864477258736,18131737433687785103,1994247602402062220,17536765418416239163,1965250182252852728,16789051837827193835,1958567990956858139,13388985242745024671,18785039283]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_8 : List (List Nat) := [[w98,w3,w2,w61,w23,w45],[w98,w3,w2,w23,w45],[w0,w3,w2,w61,w42,w23],[w43,w0,w3,w2,w61,w23],[w44,w0,w3,w2,w74,w45],[w75,w0,w3,w2,w23,w45],[w3,w76,w2,w100,w23,w45],[w0,w3,w2,w219,w23,w45],[w0,w3,w76,w19,w2,w42],[w89,w3,w76,w2,w23,w45],[w43,w0,w3,w76,w2,w39],[w0,w3,w101,w2,w23,w45],[w20,w0,w3,w76,w2,w42],[w97,w3,w76,w2,w23,w45],[w0,w3,w323,w2,w23,w45],[w43,w44,w0,w3,w76,w2],[w92,w3,w76,w2,w23],[w44,w3,w4,w2,w100,w45],[w3,w4,w2,w100,w39,w45],[w3,w4,w2,w100,w42,w45],[w263,w3,w4,w2,w100,w45],[w135,w0,w3,w4,w2,w45],[w0,w3,w4,w2,w68,w45],[w89,w146,w3,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_8 : LevelN true s13_T 5 s13_d_5_8 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 57 [4903854653044624987,12799031189270633243,5709239475950903166,17305679225561267440,16284348709812256673,8840811443483422943,17309005291613499615,12989612662140498168,6561172090148156853,5693106418463153932,15]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_9 : List (List Nat) := [[w92,w3,w4,w2,w39,w45],[w0,w3,w4,w2,w49,w45],[w44,w324,w3,w4,w2,w45],[w324,w3,w4,w2,w42,w45],[w44,w0,w3,w4,w2,w53],[w97,w3,w115,w2,w23,w45],[w325,w97,w3,w2,w23,w45],[w44,w326,w3,w4,w2,w45],[w44,w92,w3,w4,w2,w45],[w3,w4,w2,w327,w23,w136],[w328,w3,w4,w2,w23,w45],[w137,w328,w3,w4,w2,w45],[w137,w0,w3,w4,w2,w136],[w138,w0,w3,w4,w2,w23],[w93,w3,w4,w2,w42,w23],[w3,w4,w2,w23,w329,w136],[w3,w4,w2,w23,w330,w45],[w3,w4,w2,w83,w330,w45],[w0,w4,w2,w83,w85,w45],[w86,w0,w3,w2,w83,w45],[w58,w322,w3,w4,w2,w23],[w3,w4,w2,w23,w331,w45],[w43,w317,w3,w4,w2,w23],[w3,w4,w2,w332,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_9 : LevelN true s13_T 5 s13_d_5_9 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 23 [9364280009396522527,3580840733535930891,4090674437953]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_10 : List (List Nat) := [[w58,w92,w3,w4,w2,w23],[w333,w0,w4,w2,w23,w45],[w334,w3,w4,w2,w23,w45],[w335,w3,w4,w2,w23,w45],[w3,w4,w2,w336,w23,w45],[w3,w4,w2,w337,w23,w45],[w338,w3,w4,w2,w23,w45],[w339,w3,w4,w2,w23,w45],[w340,w3,w4,w2,w23,w45],[w3,w4,w2,w341,w23,w45],[w342,w3,w4,w2,w23,w45],[w3,w4,w2,w343,w23,w45],[w3,w4,w50,w23,w39,w45],[w20,w3,w4,w50,w23,w45],[w3,w4,w2,w50,w42,w23],[w43,w3,w4,w2,w50,w23],[w3,w344,w4,w23,w39,w45],[w3,w4,w2,w345,w23,w45],[w102,w3,w4,w19,w2,w42],[w3,w346,w4,w2,w23,w45],[w43,w102,w3,w4,w2,w39],[w103,w3,w4,w2,w23,w45],[w20,w102,w3,w4,w2,w42],[w347,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_10 : LevelN true s13_T 5 s13_d_5_10 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 31 [9955914079092690700,1413878743824986786,12744978723949944828,2878497550437887]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_11 : List (List Nat) := [[w43,w44,w102,w3,w4,w2],[w348,w18,w15,w23,w39,w45],[w20,w348,w18,w15,w23,w45],[w348,w4,w2,w15,w23,w120],[w348,w4,w2,w15,w195,w45],[w137,w348,w4,w2,w15,w45],[w91,w348,w4,w2,w23,w45],[w348,w3,w18,w2,w23,w53],[w348,w3,w18,w2,w83,w45],[w117,w348,w3,w18,w2,w45],[w348,w3,w209,w2,w23,w45],[w135,w348,w3,w4,w2,w45],[w348,w3,w4,w2,w68,w45],[w348,w3,w4,w2,w49,w45],[w44,w348,w3,w4,w2,w53],[w137,w348,w3,w4,w2,w136],[w138,w348,w3,w4,w2,w23],[w3,w4,w2,w23,w349,w45],[w3,w4,w19,w2,w350,w45],[w58,w3,w4,w351,w23,w45],[w137,w3,w4,w2,w40,w45],[w3,w116,w2,w23,w40,w45],[w3,w4,w2,w83,w40,w45],[w3,w4,w2,w23,w350,w136]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_11 : LevelN true s13_T 5 s13_d_5_11 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 21 [18216998648262415439,11483264973124533376,18563508]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_12 : List (List Nat) := [[w3,w4,w2,w23,w352,w45],[w303,w4,w2,w23,w40,w45],[w3,w4,w2,w23,w353,w45],[w3,w4,w268,w2,w40,w45],[w3,w4,w354,w2,w23,w45],[w43,w58,w3,w4,w2,w40],[w200,w3,w4,w23,w39,w45],[w3,w4,w2,w23,w355,w45],[w104,w4,w2,w310,w23,w45],[w104,w3,w4,w19,w2,w42],[w43,w104,w3,w4,w2,w39],[w20,w104,w3,w4,w2,w42],[w43,w44,w104,w3,w4,w2],[w137,w104,w3,w4,w2,w23],[w137,w104,w3,w4,w2],[w104,w3,w4,w2,w150,w23],[w106,w105,w2,w15,w23,w45],[w105,w2,w15,w23,w45],[w106,w4,w15,w23,w39,w45],[w20,w106,w4,w15,w23,w45],[w106,w4,w2,w356,w23,w45],[w133,w106,w4,w2,w23,w45],[w106,w4,w2,w125,w23,w45],[w313,w106,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_12 : LevelN true s13_T 5 s13_d_5_12 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 23 [13021478132956226660,3174459123048534017,13897935555609608415,4984307]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_13 : List (List Nat) := [[w106,w105,w2,w23,w45],[w357,w106,w4,w2,w23,w45],[w106,w4,w2,w23,w358,w45],[w359,w106,w4,w2,w23,w45],[w106,w360,w4,w2,w23,w45],[w361,w106,w4,w2,w23,w45],[w106,w4,w2,w23,w45,w362],[w363,w106,w4,w2,w23,w45],[w106,w364,w4,w2,w23,w45],[w106,w4,w2,w23,w39,w45],[w44,w106,w4,w2,w23,w45],[w106,w4,w2,w23,w45,w136],[w58,w106,w4,w2,w23,w45],[w106,w4,w2,w42,w23,w45],[w106,w4,w2,w23,w45,w266],[w43,w106,w4,w2,w23,w45],[w263,w106,w4,w2,w23,w45],[w365,w4,w2,w15,w23,w45],[w365,w4,w15,w23,w39,w45],[w14,w4,w356,w15,w39,w45],[w133,w14,w4,w15,w39,w45],[w14,w4,w15,w39,w45,w266],[w43,w14,w4,w15,w39,w45],[w20,w14,w4,w15,w42,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_13 : LevelN true s13_T 5 s13_d_5_13 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 26 [7786148875895436005,11244913826492563679,16093225527177645557,17843028545402371520,1086623522061]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_14 : List (List Nat) := [[w20,w263,w14,w4,w15,w45],[w121,w4,w2,w15,w23,w45],[w14,w115,w2,w15,w23,w45],[w366,w4,w2,w15,w23,w45],[w14,w116,w2,w15,w23,w45],[w14,w4,w2,w15,w83,w45],[w117,w14,w4,w2,w15,w45],[w14,w4,w2,w15,w23,w107],[w14,w4,w2,w15,w23,w108],[w14,w4,w15,w23,w52,w45],[w91,w14,w4,w2,w23,w45],[w367,w4,w2,w15,w23,w45],[w14,w118,w2,w15,w23,w45],[w14,w4,w282,w15,w23,w45],[w14,w4,w310,w23,w39,w45],[w58,w14,w4,w310,w23,w45],[w135,w14,w3,w4,w23,w45],[w365,w3,w4,w19,w39,w45],[w135,w14,w3,w4,w39,w45],[w14,w3,w4,w19,w184,w45],[w368,w14,w3,w4,w19,w45],[w14,w3,w4,w23,w224,w45],[w58,w14,w3,w4,w19,w42],[w3,w4,w19,w2,w369,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_14 : LevelN true s13_T 5 s13_d_5_14 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 9 [16131046970158085535,17074484151766086592,2607]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_15 : List (List Nat) := [[w14,w3,w4,w19,w52,w45],[w14,w3,w4,w2,w68,w45],[w119,w3,w2,w23,w39,w45],[w365,w119,w3,w2,w23,w45],[w365,w3,w4,w2,w45,w266],[w43,w365,w3,w4,w2,w45],[w366,w3,w4,w23,w39,w45],[w14,w3,w4,w83,w39,w45],[w14,w303,w4,w23,w39,w45],[w14,w3,w4,w23,w370,w45],[w14,w3,w4,w2,w49,w45],[w371,w3,w4,w2,w23,w45],[w14,w3,w4,w23,w120,w136],[w3,w4,w2,w23,w120,w372],[w44,w14,w3,w4,w23,w120],[w20,w366,w3,w4,w23,w45],[w20,w14,w3,w4,w83,w45],[w20,w3,w4,w2,w369,w45],[w20,w14,w3,w4,w52,w45],[w3,w121,w115,w2,w23,w45],[w3,w121,w4,w373,w23,w45],[w58,w3,w121,w4,w23,w45],[w3,w121,w4,w2,w45,w266],[w43,w3,w121,w4,w2,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_15 : LevelN true s13_T 5 s13_d_5_15 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 17 [12176877281044572063,11474342764845715679,592581731060]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_16 : List (List Nat) := [[w3,w374,w4,w2,w23,w45],[w14,w3,w375,w2,w23,w45],[w44,w14,w3,w4,w195,w45],[w43,w44,w58,w14,w3,w4],[w376,w3,w4,w2,w23,w45],[w376,w3,w4,w2,w195,w45],[w3,w377,w4,w2,w23,w45],[w14,w3,w131,w2,w23,w45],[w137,w3,w377,w4,w2,w45],[w137,w14,w3,w131,w2,w45],[w366,w3,w4,w2,w42,w23],[w14,w116,w378,w2,w23,w45],[w14,w3,w116,w2,w42,w23],[w117,w14,w3,w4,w2,w42],[w3,w4,w2,w83,w352,w45],[w14,w4,w2,w83,w85,w45],[w14,w3,w4,w83,w52,w45],[w3,w4,w2,w23,w379,w45],[w58,w14,w3,w4,w150,w23],[w58,w138,w14,w3,w4,w23],[w3,w380,w4,w2,w42,w23],[w14,w4,w23,w202,w52,w45],[w139,w14,w4,w23,w202,w45],[w333,w14,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_16 : LevelN true s13_T 5 s13_d_5_16 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 17 [1946876769886439922,37500920659928]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_17 : List (List Nat) := [[w381,w3,w4,w2,w23,w45],[w381,w3,w4,w23,w52,w45],[w14,w4,w23,w52,w382,w45],[w383,w3,w4,w2,w42,w23],[w152,w14,w3,w4,w42,w23],[w140,w14,w3,w4,w2,w23],[w384,w3,w4,w2,w23,w45],[w14,w3,w385,w2,w23,w45],[w123,w2,w15,w23,w39,w45],[w44,w123,w2,w15,w23,w45],[w58,w123,w2,w15,w23,w45],[w123,w2,w15,w42,w23,w45],[w263,w123,w2,w15,w23,w45],[w91,w12,w4,w2,w23,w45],[w3,w4,w2,w356,w191,w45],[w20,w28,w3,w4,w15,w45],[w3,w18,w4,w356,w39,w45],[w3,w4,w2,w15,w23,w87],[w88,w3,w4,w356,w39,w45],[w3,w4,w2,w356,w386,w45],[w133,w387,w3,w4,w2,w45],[w313,w388,w3,w4,w2,w23],[w3,w389,w4,w2,w23,w107],[w43,w388,w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_17 : LevelN true s13_T 5 s13_d_5_17 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 16 [17450136636273408166,2817989992723217677,8]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_18 : List (List Nat) := [[w3,w389,w4,w2,w23,w53],[w3,w389,w4,w2,w83,w45],[w117,w3,w389,w4,w2,w45],[w390,w3,w4,w2,w23,w45],[w3,w391,w4,w2,w23,w45],[w3,w4,w2,w73,w356,w45],[w392,w3,w4,w25,w23,w45],[w393,w3,w4,w2,w23,w45],[w3,w4,w2,w125,w61,w23],[w3,w4,w2,w394,w23,w45],[w3,w4,w2,w125,w23,w74],[w3,w4,w395,w15,w23,w45],[w3,w396,w4,w15,w23,w45],[w3,w397,w4,w2,w23,w45],[w91,w3,w76,w4,w2,w23],[w3,w76,w4,w2,w398,w23],[w3,w4,w2,w124,w125,w23],[w3,w4,w124,w15,w42,w23],[w3,w4,w2,w125,w23,w399],[w400,w3,w4,w2,w23,w45],[w401,w91,w3,w4,w2,w23],[w3,w4,w2,w15,w23,w120],[w402,w44,w3,w4,w2,w45],[w402,w3,w4,w2,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_18 : LevelN true s13_T 5 s13_d_5_18 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 18 [8308937057461874890,635253223892782586]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_19 : List (List Nat) := [[w402,w3,w4,w2,w42,w45],[w263,w402,w3,w4,w2,w45],[w403,w3,w4,w2,w23,w45],[w137,w3,w4,w2,w15,w45],[w135,w3,w4,w2,w15,w45],[w135,w3,w4,w15,w23,w45],[w263,w3,w4,w19,w2,w125],[w3,w4,w2,w126,w23,w45],[w128,w3,w4,w19,w2,w42],[w3,w4,w2,w68,w15,w45],[w146,w2,w15,w23,w39,w45],[w3,w4,w2,w129,w39,w45],[w3,w4,w2,w15,w39,w53],[w3,w115,w15,w23,w39,w45],[w404,w3,w4,w23,w39,w45],[w137,w3,w4,w15,w39,w45],[w43,w58,w3,w4,w15,w39],[w405,w3,w4,w2,w39,w45],[w3,w4,w2,w15,w39,w107],[w3,w4,w2,w125,w39,w266],[w3,w4,w190,w23,w39,w45],[w43,w128,w3,w4,w2,w39],[w3,w4,w2,w406,w39,w45],[w3,w4,w2,w15,w195,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_19 : LevelN true s13_T 5 s13_d_5_19 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 21 [1007011475364044596,17341655921342853277,15051009256434113805,15558140]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_20 : List (List Nat) := [[w3,w4,w283,w15,w39,w45],[w3,w4,w2,w398,w39,w45],[w3,w4,w2,w15,w49,w45],[w3,w4,w2,w129,w23,w53],[w3,w4,w2,w129,w23,w120],[w44,w3,w4,w2,w129,w45],[w3,w4,w373,w129,w23,w45],[w58,w3,w4,w129,w23,w45],[w3,w4,w2,w129,w42,w45],[w263,w3,w4,w2,w129,w45],[w3,w4,w2,w407,w23,w45],[w44,w3,w4,w2,w15,w53],[w408,w3,w4,w2,w23,w120],[w20,w3,w115,w15,w23,w45],[w20,w404,w3,w4,w23,w45],[w20,w58,w3,w4,w15,w42],[w20,w263,w3,w4,w2,w125],[w130,w3,w4,w2,w23,w45],[w20,w3,w4,w190,w23,w45],[w20,w128,w3,w4,w2,w42],[w409,w410,w2,w15,w23,w45],[w411,w115,w2,w15,w23,w45],[w3,w115,w2,w412,w23,w45],[w133,w44,w3,w115,w2,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_20 : LevelN true s13_T 5 s13_d_5_20 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 25 [4663018963427193325,4299243774346197871,6916699970054517819,29606]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_21 : List (List Nat) := [[w133,w3,w115,w2,w45],[w133,w413,w3,w4,w2,w45],[w133,w3,w4,w2,w180,w45],[w44,w3,w4,w2,w15,w107],[w44,w414,w3,w4,w2,w45],[w44,w3,w4,w2,w125,w266],[w43,w128,w44,w3,w4,w2],[w44,w3,w4,w2,w406,w45],[w44,w3,w4,w283,w15,w45],[w44,w3,w4,w2,w398,w45],[w404,w3,w4,w2,w195,w45],[w404,w137,w3,w4,w2,w45],[w404,w58,w3,w4,w2,w23],[w3,w4,w2,w415,w195,w45],[w137,w58,w3,w4,w2,w15],[w3,w4,w2,w132,w23,w45],[w137,w3,w4,w2,w416,w45],[w133,w137,w3,w4,w2,w45],[w137,w417,w4,w2,w15,w45],[w137,w418,w4,w2,w15,w45],[w137,w3,w419,w2,w15,w45],[w137,w3,w131,w2,w15,w45],[w137,w3,w4,w283,w15,w45],[w137,w3,w4,w2,w132,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_21 : LevelN true s13_T 5 s13_d_5_21 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 21 [16203842667491827831,17524272527706033648,9903672335885]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_22 : List (List Nat) := [[w137,w3,w4,w2,w15,w136],[w138,w3,w4,w2,w15,w23],[w420,w3,w4,w2,w23,w45],[w166,w3,w4,w373,w23,w45],[w133,w3,w116,w2,w23,w45],[w3,w116,w2,w125,w23],[w3,w116,w2,w15,w42,w23],[w3,w4,w2,w23,w108,w136],[w3,w4,w2,w23,w134,w45],[w133,w3,w4,w2,w42,w136],[w133,w3,w4,w2,w83,w45],[w117,w3,w4,w2,w125,w23],[w117,w3,w4,w2,w125],[w91,w3,w4,w2,w23,w136],[w117,w3,w4,w2,w15,w42],[w421,w3,w4,w2,w83,w45],[w58,w3,w4,w2,w422,w23],[w423,w3,w4,w2,w23,w45],[w133,w3,w4,w2,w150,w45],[w59,w3,w4,w2,w23,w108],[w58,w56,w2,w15,w23,w45],[w3,w4,w2,w125,w23,w424],[w166,w58,w3,w4,w23,w45],[w133,w58,w3,w4,w2,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_22 : LevelN true s13_T 5 s13_d_5_22 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 37 [1004549205310682131,4736088179265630270,3318578846606155999,17573291946709924340,4736085236674227725,9275]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_23 : List (List Nat) := [[w91,w58,w3,w4,w2,w23],[w58,w3,w4,w283,w15,w23],[w58,w3,w4,w2,w398,w23],[w3,w4,w2,w356,w23,w108],[w91,w3,w4,w2,w23,w45],[w263,w3,w4,w2,w356,w125],[w166,w3,w161,w2,w23,w45],[w313,w3,w4,w2,w23,w108],[w91,w3,w4,w2,w23,w108],[w133,w263,w3,w4,w2,w125],[w133,w3,w4,w2,w425,w45],[w313,w133,w263,w3,w4,w2],[w3,w4,w2,w23,w108,w170],[w139,w3,w4,w2,w23,w108],[w133,w3,w4,w2,w52,w45],[w152,w3,w4,w2,w125,w23],[w127,w3,w4,w2,w23],[w3,w4,w2,w145,w125,w23],[w3,w60,w2,w190,w23,w45],[w3,w4,w2,w190,w42,w23],[w3,w4,w2,w426,w23,w45],[w91,w263,w3,w4,w2,w23],[w91,w3,w4,w2,w23,w266],[w140,w3,w4,w2,w15,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_23 : LevelN true s13_T 5 s13_d_5_23 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 26 [1967708148048628715,16203895444051442167,258664869114544]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_24 : List (List Nat) := [[w427,w4,w282,w15,w23,w45],[w263,w3,w4,w2,w398,w23],[w428,w3,w4,w2,w23,w45],[w20,w3,w51,w19,w23,w45],[w44,w3,w51,w19,w2,w45],[w3,w51,w19,w2,w39,w45],[w3,w51,w19,w23,w39,w45],[w3,w51,w19,w2,w42,w45],[w263,w3,w51,w19,w2,w45],[w20,w3,w51,w2,w39,w45],[w44,w3,w51,w23,w39,w45],[w3,w51,w23,w39,w45,w136],[w59,w3,w51,w23,w39,w45],[w3,w51,w2,w39,w45,w266],[w43,w3,w51,w2,w39,w45],[w20,w3,w51,w2,w23,w53],[w3,w51,w2,w23,w53],[w20,w3,w51,w2,w23,w120],[w3,w51,w2,w23,w120],[w20,w44,w3,w51,w2,w45],[w20,w44,w3,w51,w23,w45],[w20,w3,w51,w23,w45,w136],[w59,w20,w3,w51,w23,w45],[w20,w3,w51,w2,w42,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_24 : LevelN true s13_T 5 s13_d_5_24 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 35 [15707650468514231904,13610123730732376287,14338582565748601265,18225520119876746267,16135849893567339278,14835102483540457696,986623]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_25 : List (List Nat) := [[w20,w263,w3,w51,w2,w45],[w44,w3,w161,w2,w23,w45],[w44,w3,w51,w2,w45,w266],[w43,w44,w3,w51,w2,w45],[w3,w51,w2,w23,w195,w45],[w3,w51,w2,w195,w45],[w137,w3,w51,w2,w23,w45],[w137,w3,w51,w2,w45],[w3,w51,w373,w2,w23,w136],[w3,w51,w2,w42,w23,w136],[w3,w51,w2,w83,w23,w45],[w3,w51,w2,w83,w45],[w117,w3,w51,w2,w23,w45],[w117,w3,w51,w2,w45],[w3,w51,w2,w23,w429,w45],[w3,w51,w2,w150,w23,w45],[w59,w58,w3,w51,w2,w23],[w3,w51,w2,w23,w424,w45],[w3,w51,w268,w2,w23,w45],[w43,w58,w3,w51,w2,w23],[w3,w51,w2,w23,w52,w45],[w3,w51,w23,w52,w45],[w139,w3,w51,w2,w23,w45],[w139,w3,w51,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_25 : LevelN true s13_T 5 s13_d_5_25 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 38 [9587631091090849020,2237710336425663356,17419817212607394015,14960954568931860457,15704530123222678015,17356696002588897503,483095605207472]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_26 : List (List Nat) := [[w3,w51,w2,w42,w23,w266],[w3,w51,w279,w2,w23,w45],[w152,w3,w51,w2,w23,w45],[w3,w51,w2,w282,w23,w45],[w3,w51,w283,w2,w23,w45],[w43,w263,w3,w51,w2,w23],[w3,w51,w2,w145,w23,w45],[w3,w51,w286,w2,w23,w45],[w44,w3,w115,w2,w142,w45],[w44,w3,w4,w141,w2,w45],[w413,w3,w4,w2,w142,w45],[w3,w4,w2,w180,w142,w45],[w44,w3,w4,w373,w142,w45],[w44,w58,w3,w4,w142,w45],[w137,w3,w4,w2,w142,w45],[w430,w3,w4,w2,w23,w45],[w3,w116,w2,w23,w142,w45],[w3,w4,w2,w42,w142,w136],[w3,w4,w2,w83,w142,w45],[w3,w4,w2,w23,w431,w136],[w3,w4,w2,w23,w432,w45],[w3,w4,w2,w150,w142,w45],[w3,w4,w2,w23,w433,w45],[w54,w4,w2,w23,w142,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_26 : LevelN true s13_T 5 s13_d_5_26 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 26 [18183519889463033199,9947895769672970463,12794460408468409843,242164753]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_27 : List (List Nat) := [[w58,w3,w4,w2,w42,w142],[w3,w4,w2,w142,w52,w45],[w434,w3,w4,w2,w42,w45],[w435,w3,w4,w2,w39,w45],[w3,w4,w19,w2,w143,w42],[w43,w3,w4,w2,w143,w39],[w20,w3,w4,w2,w143,w42],[w3,w4,w2,w23,w436,w45],[w43,w44,w3,w4,w2,w143],[w3,w4,w2,w143,w83,w23],[w3,w4,w2,w143,w83],[w3,w4,w268,w2,w143,w23],[w3,w4,w2,w143,w23,w52],[w3,w4,w2,w282,w143,w23],[w106,w123,w2,w23,w45],[w106,w4,w2,w23,w437,w45],[w106,w438,w4,w2,w23,w45],[w106,w4,w2,w23,w45,w439],[w106,w155,w4,w2,w23,w45],[w12,w106,w105,w2,w23,w45],[w11,w123,w2,w23,w437,w45],[w11,w123,w438,w2,w23,w45],[w11,w123,w2,w23,w45,w439],[w11,w123,w155,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_27 : LevelN true s13_T 5 s13_d_5_27 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 12 [10082907615362371183,4285511954655]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_28 : List (List Nat) := [[w11,w123,w2,w23,w39,w45],[w11,w44,w123,w2,w23,w45],[w11,w123,w2,w23,w45,w136],[w11,w58,w123,w2,w23,w45],[w11,w123,w2,w42,w23,w45],[w11,w123,w2,w23,w45,w266],[w43,w11,w123,w2,w23,w45],[w263,w11,w123,w2,w23,w45],[w11,w12,w115,w2,w23,w45],[w11,w12,w116,w2,w23,w45],[w11,w12,w4,w2,w83,w45],[w117,w11,w12,w4,w2,w45],[w12,w4,w2,w23,w144,w45],[w11,w440,w4,w2,w23,w45],[w11,w12,w118,w2,w23,w45],[w11,w12,w4,w145,w23,w45],[w3,w4,w19,w129,w39,w45],[w11,w3,w4,w19,w23,w120],[w11,w135,w3,w4,w2,w45],[w11,w135,w3,w4,w23,w45],[w11,w441,w4,w19,w39,w45],[w11,w135,w3,w4,w19,w45],[w11,w135,w3,w4,w39,w45],[w11,w3,w4,w19,w184,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_28 : LevelN true s13_T 5 s13_d_5_28 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 34 [14919858152506646485,17347567659495674031,15856611191295049049,791772478786236639,11490915817665515517,4173707364851580]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_29 : List (List Nat) := [[w368,w11,w3,w4,w19,w45],[w11,w3,w4,w19,w195,w45],[w11,w54,w4,w19,w23,w45],[w11,w3,w4,w23,w224,w45],[w11,w58,w3,w4,w19,w42],[w11,w3,w4,w19,w52,w45],[w11,w3,w4,w2,w68,w45],[w11,w146,w2,w23,w39,w45],[w11,w146,w2,w23,w45],[w11,w3,w4,w2,w39,w53],[w11,w3,w4,w83,w39,w45],[w11,w3,w4,w23,w370,w45],[w3,w4,w2,w442,w39,w45],[w11,w3,w4,w279,w39,w45],[w147,w3,w4,w2,w39,w45],[w11,w3,w4,w2,w49,w45],[w402,w3,w4,w2,w23,w53],[w402,w3,w4,w2,w23,w120],[w11,w44,w3,w4,w2,w53],[w11,w3,w4,w23,w120,w136],[w59,w11,w3,w4,w23,w120],[w3,w4,w2,w23,w120,w443],[w11,w44,w3,w4,w23,w120],[w139,w11,w3,w4,w23,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_29 : LevelN true s13_T 5 s13_d_5_29 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 33 [144641923367305695,15704616910953021663,12839715118773046775,1000044820484289459,12651102701291761887,112401]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_30 : List (List Nat) := [[w20,w11,w3,w4,w83,w45],[w20,w11,w3,w4,w52,w45],[w166,w3,w115,w2,w23,w45],[w11,w409,w115,w2,w23,w45],[w44,w3,w444,w2,w23,w45],[w3,w115,w444,w2,w23,w45],[w3,w444,w2,w23,w45],[w11,w3,w375,w2,w23,w45],[w11,w44,w3,w4,w195,w45],[w11,w44,w54,w4,w23,w45],[w43,w11,w44,w58,w3,w4],[w44,w3,w4,w2,w442,w45],[w11,w44,w3,w4,w279,w45],[w147,w44,w3,w4,w2,w45],[w3,w4,w2,w422,w195,w45],[w137,w3,w4,w2,w422,w45],[w3,w4,w2,w445,w195,w45],[w11,w3,w4,w279,w195,w45],[w11,w137,w58,w3,w4,w2],[w11,w3,w131,w2,w23,w45],[w137,w430,w3,w4,w2,w45],[w11,w137,w417,w4,w2,w45],[w11,w137,w3,w131,w2,w45],[w11,w137,w3,w4,w2,w136]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_30 : LevelN true s13_T 5 s13_d_5_30 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 40 [15609741153026044335,15987070032654351837,5715100860973786904,12643098631083141877,1966815203896806258,8741068882903519]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_31 : List (List Nat) := [[w11,w138,w3,w4,w2,w23],[w11,w446,w4,w2,w42,w23],[w3,w149,w2,w23,w45],[w11,w3,w116,w2,w42,w23],[w3,w4,w2,w23,w144,w136],[w139,w11,w3,w4,w23,w136],[w117,w11,w3,w4,w2,w42],[w3,w4,w2,w23,w447,w45],[w3,w4,w2,w83,w447,w45],[w11,w3,w4,w83,w52,w45],[w11,w58,w3,w4,w150,w23],[w11,w58,w138,w3,w4,w23],[w59,w11,w58,w54,w4,w23],[w11,w58,w56,w2,w23,w45],[w11,w56,w2,w23,w45],[w11,w54,w4,w2,w42,w23],[w43,w11,w54,w4,w2,w23],[w3,w4,w2,w448,w23,w45],[w3,w4,w2,w449,w23,w45],[w58,w3,w4,w2,w23,w144],[w139,w11,w58,w3,w4,w23],[w147,w58,w3,w4,w2,w23],[w11,w450,w4,w23,w52,w45],[w139,w403,w3,w4,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_31 : LevelN true s13_T 5 s13_d_5_31 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 49 [18289353063119511371,1004788709085388829,1005703456338866319,12664155088929813343,2160811936002874867,134864984114699504,1287756765945929201,1287783331482560242,15050795710197729267,23286]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_32 : List (List Nat) := [[w3,w4,w2,w442,w42,w23],[w11,w152,w3,w4,w42,w23],[w140,w11,w3,w4,w2,w23],[w11,w152,w451,w4,w23,w45],[w147,w3,w452,w2,w23,w45],[w3,w453,w2,w23,w45],[w11,w3,w385,w2,w23,w45],[w3,w454,w455,w2,w23,w45],[w456,w3,w455,w2,w23,w45],[w3,w455,w2,w42,w23,w439],[w3,w455,w2,w457,w23,w45],[w3,w155,w455,w2,w42,w23],[w3,w455,w2,w23,w349,w45],[w458,w3,w455,w2,w23,w45],[w123,w3,w2,w42,w23,w439],[w123,w3,w2,w457,w23,w45],[w459,w123,w3,w2,w23,w45],[w123,w3,w121,w2,w23,w45],[w365,w123,w3,w2,w23,w45],[w366,w123,w3,w2,w23,w45],[w123,w3,w2,w23,w349,w45],[w458,w123,w3,w2,w23,w45],[w123,w3,w4,w2,w83,w45],[w117,w123,w3,w4,w2,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_32 : LevelN true s13_T 5 s13_d_5_32 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 19 [13094868055780979060,1452052523945429]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_33 : List (List Nat) := [[w123,w3,w2,w23,w460],[w461,w123,w3,w2,w23],[w123,w3,w2,w23,w462,w45],[w463,w123,w3,w2,w23,w45],[w123,w3,w19,w23,w39,w45],[w123,w3,w19,w2,w42,w45],[w263,w123,w3,w19,w2,w45],[w44,w123,w3,w23,w39,w45],[w123,w3,w2,w39,w45,w266],[w43,w123,w3,w2,w39,w45],[w123,w3,w2,w23,w53],[w123,w3,w2,w23,w120],[w20,w44,w123,w3,w23,w45],[w20,w123,w3,w2,w42,w45],[w20,w263,w123,w3,w2,w45],[w44,w464,w3,w2,w23,w45],[w44,w119,w3,w2,w23,w45],[w44,w123,w3,w2,w45,w266],[w43,w44,w123,w3,w2,w45],[w123,w3,w2,w23,w195,w45],[w123,w3,w2,w195,w45],[w137,w123,w3,w2,w23,w45],[w137,w123,w3,w2,w45],[w123,w3,w2,w42,w23,w136]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_33 : LevelN true s13_T 5 s13_d_5_33 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 46 [5417332389378411383,13074264125725424398,4259854646562518192,1025457258328951611,12731874817655037784,9158964893227633540,3]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_34 : List (List Nat) := [[w123,w3,w2,w83,w23,w45],[w123,w3,w2,w83,w45],[w117,w123,w3,w2,w23,w45],[w117,w123,w3,w2,w45],[w123,w3,w2,w23,w429,w45],[w123,w3,w2,w150,w23,w45],[w123,w3,w2,w23,w424,w45],[w123,w3,w268,w2,w23,w45],[w43,w58,w123,w3,w2,w23],[w123,w3,w2,w23,w52,w45],[w123,w3,w2,w42,w23,w266],[w152,w123,w3,w2,w23,w45],[w465,w3,w2,w23,w45],[w123,w3,w2,w282,w23,w45],[w43,w263,w123,w3,w2,w23],[w123,w3,w2,w145,w23,w45],[w3,w4,w2,w457,w437,w45],[w3,w4,w2,w23,w466,w439],[w3,w4,w19,w2,w466,w45],[w137,w3,w4,w2,w437,w45],[w3,w116,w2,w23,w437,w45],[w3,w4,w2,w83,w437,w45],[w3,w4,w2,w23,w466,w136],[w3,w4,w2,w23,w467,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_34 : LevelN true s13_T 5 s13_d_5_34 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 39 [2158275289649396562,16085512013911886753,12762624878368046320,4272573604068801355,4318685915922947854,17476885262]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_35 : List (List Nat) := [[w3,w4,w2,w23,w468,w45],[w3,w4,w268,w2,w437,w45],[w3,w4,w469,w2,w23,w45],[w43,w58,w3,w4,w2,w437],[w470,w3,w4,w2,w23,w45],[w471,w3,w2,w23,w39,w45],[w44,w471,w3,w2,w23,w45],[w3,w472,w4,w2,w23,w45],[w473,w3,w4,w2,w23,w45],[w3,w155,w4,w19,w2,w42],[w43,w3,w155,w4,w2,w39],[w20,w3,w155,w4,w2,w42],[w43,w44,w3,w155,w4,w2],[w137,w3,w155,w4,w2,w23],[w137,w3,w155,w4,w2],[w3,w155,w4,w2,w150,w23],[w474,w3,w4,w73,w23,w45],[w3,w4,w2,w23,w475,w45],[w3,w4,w476,w2,w42,w23],[w3,w477,w4,w2,w23,w45],[w478,w3,w4,w2,w23,w45],[w12,w3,w4,w395,w23,w45],[w479,w3,w4,w2,w42,w23],[w12,w3,w4,w124,w42,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_35 : LevelN true s13_T 5 s13_d_5_35 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 19 [5183722278128995138,1891933205689]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_36 : List (List Nat) := [[w3,w4,w2,w23,w480,w45],[w135,w12,w3,w4,w23,w45],[w3,w4,w19,w2,w349,w45],[w12,w3,w4,w2,w68,w45],[w12,w3,w115,w23,w39,w45],[w137,w12,w3,w4,w39,w45],[w43,w58,w12,w3,w4,w39],[w12,w3,w4,w2,w49,w45],[w3,w4,w2,w23,w120,w481],[w20,w12,w3,w115,w23,w45],[w20,w58,w12,w3,w4,w42],[w20,w3,w4,w2,w349,w45],[w365,w3,w115,w2,w23,w45],[w3,w482,w4,w2,w195,w45],[w137,w483,w3,w4,w2,w45],[w137,w12,w3,w131,w2,w45],[w12,w3,w116,w2,w42,w23],[w117,w12,w3,w4,w2,w42],[w3,w4,w2,w83,w467,w45],[w154,w12,w4,w2,w83,w45],[w3,w484,w4,w2,w42,w23],[w140,w12,w3,w4,w2,w23],[w3,w485,w2,w23,w45],[w3,w4,w2,w486,w23,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_36 : LevelN true s13_T 5 s13_d_5_36 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 34 [7707753660781002612,12630327734431250991,16076526351903553334,9183325689225526801,194742266699251]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_37 : List (List Nat) := [[w3,w4,w2,w486,w195,w45],[w58,w3,w4,w373,w486,w23],[w3,w4,w373,w486,w195,w45],[w58,w3,w4,w487,w486,w23],[w488,w157,w4,w2,w23,w45],[w157,w4,w2,w489,w23,w45],[w490,w157,w4,w2,w23,w45],[w157,w491,w4,w2,w23,w45],[w3,w4,w2,w23,w120,w492],[w3,w4,w2,w493,w195,w45],[w3,w494,w4,w2,w23,w45],[w206,w3,w4,w351,w23,w45],[w166,w206,w3,w4,w23,w45],[w166,w3,w4,w316,w23,w45],[w495,w3,w4,w2,w23,w45],[w3,w496,w4,w2,w83,w45],[w3,w4,w2,w497,w23,w45],[w3,w4,w2,w61,w23,w498],[w3,w4,w499,w2,w23,w45],[w3,w4,w351,w124,w23,w45],[w166,w3,w4,w124,w23,w45],[w3,w4,w500,w2,w23,w45],[w501,w3,w4,w2,w23,w45],[w3,w4,w2,w124,w23,w498]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_37 : LevelN true s13_T 5 s13_d_5_37 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 14 [152542880780845824,9062914]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_38 : List (List Nat) := [[w502,w3,w4,w2,w23,w45],[w166,w3,w4,w503,w23,w45],[w3,w4,w351,w2,w504,w45],[w3,w4,w505,w2,w23,w45],[w506,w3,w4,w2,w23,w45],[w3,w161,w19,w2,w23,w45],[w3,w115,w351,w2,w23,w45],[w3,w161,w351,w2,w23,w45],[w507,w3,w4,w2,w23,w45],[w3,w4,w508,w2,w23,w45],[w509,w510,w3,w4,w2,w23],[w58,w3,w4,w351,w23,w498],[w509,w58,w3,w4,w351,w23],[w3,w4,w351,w511,w23,w45],[w3,w512,w351,w2,w23,w45],[w3,w4,w351,w2,w83,w45],[w43,w510,w3,w4,w2,w23],[w3,w116,w351,w2,w23,w45],[w58,w3,w4,w351,w42,w23],[w43,w58,w3,w4,w351,w23],[w3,w4,w351,w23,w52,w45],[w3,w118,w351,w2,w23,w45],[w3,w4,w351,w282,w23,w45],[w509,w3,w161,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_38 : LevelN true s13_T 5 s13_d_5_38 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 6 [1194634]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_39 : List (List Nat) := [[w509,w3,w4,w2,w165,w23],[w166,w58,w3,w4,w23,w498],[w509,w166,w58,w3,w4,w23],[w166,w3,w4,w511,w23,w45],[w166,w3,w4,w513,w23,w45],[w514,w3,w515,w2,w23,w45],[w3,w515,w2,w165,w23,w45],[w166,w3,w515,w373,w23,w45],[w166,w58,w3,w515,w23,w45],[w3,w161,w2,w23,w45,w516],[w517,w3,w161,w2,w23,w45],[w166,w3,w161,w373,w23,w45],[w166,w58,w3,w161,w23,w45],[w3,w161,w2,w23,w45,w136],[w59,w3,w161,w2,w23,w45],[w43,w3,w161,w2,w23,w45],[w166,w3,w518,w2,w23,w45],[w514,w3,w4,w2,w23,w516],[w166,w58,w3,w4,w23,w516],[w166,w3,w519,w2,w23,w45],[w166,w3,w4,w2,w83,w45],[w517,w3,w4,w2,w165,w23],[w166,w58,w3,w4,w165,w23],[w137,w166,w3,w4,w2,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_39 : LevelN true s13_T 5 s13_d_5_39 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 41 [5409419044247978210,2159214466269272951,2440724627357136674,11941205946453319538,8860306559131841976,454612098018058719]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_40 : List (List Nat) := [[w3,w4,w2,w165,w23,w136],[w43,w3,w4,w2,w165,w23],[w166,w58,w3,w4,w373,w23],[w166,w3,w4,w373,w195,w45],[w137,w166,w3,w4,w373,w45],[w166,w3,w116,w2,w23,w45],[w59,w166,w58,w3,w4,w23],[w166,w58,w54,w4,w23,w45],[w166,w58,w520,w4,w23,w45],[w166,w58,w3,w4,w42,w23],[w43,w166,w58,w3,w4,w23],[w521,w3,w4,w2,w23,w45],[w166,w3,w4,w23,w52,w45],[w139,w166,w3,w4,w23,w45],[w522,w3,w4,w2,w23,w45],[w166,w3,w118,w2,w23,w45],[w166,w3,w4,w282,w23,w45],[w166,w3,w4,w283,w23,w45],[w507,w3,w4,w2,w195,w45],[w137,w3,w4,w2,w523,w45],[w137,w507,w3,w4,w2,w45],[w137,w58,w3,w4,w2,w524],[w3,w4,w525,w2,w524,w45],[w507,w58,w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_40 : LevelN true s13_T 5 s13_d_5_40 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 36 [13291898307470302704,11652580953806517284,793507116647850417,13903]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_41 : List (List Nat) := [[w507,w3,w4,w2,w23,w136],[w138,w3,w4,w2,w23,w524],[w3,w116,w2,w23,w498],[w58,w3,w4,w2,w23,w526],[w527,w58,w3,w4,w2,w23],[w58,w3,w4,w2,w23,w528],[w3,w4,w2,w529,w23,w45],[w3,w530,w2,w531,w23,w45],[w137,w3,w4,w2,w412,w45],[w3,w116,w2,w412,w23,w45],[w3,w4,w2,w532,w23,w136],[w3,w4,w2,w412,w83,w45],[w59,w533,w3,w4,w2,w23],[w54,w4,w2,w412,w23,w45],[w3,w4,w2,w532,w23,w534],[w3,w535,w2,w412,w23,w45],[w536,w533,w3,w4,w2,w23],[w43,w533,w3,w4,w2,w23],[w3,w4,w412,w23,w52,w45],[w139,w3,w4,w412,w23,w45],[w3,w118,w2,w412,w23,w45],[w3,w4,w282,w412,w23,w45],[w3,w4,w283,w412,w23,w45],[w3,w115,w537,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_41 : LevelN true s13_T 5 s13_d_5_41 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 18 [10011661014614848576,12290919288899831983]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_42 : List (List Nat) := [[w3,w4,w537,w2,w83,w45],[w43,w538,w3,w4,w2,w23],[w3,w116,w537,w2,w23,w45],[w3,w4,w537,w23,w52,w45],[w3,w118,w537,w2,w23,w45],[w3,w4,w537,w282,w23,w45],[w3,w169,w2,w23,w170,w45],[w3,w4,w373,w2,w23,w170],[w59,w3,w4,w2,w23,w170],[w3,w4,w2,w83,w170,w45],[w173,w3,w4,w2,w170,w45],[w3,w4,w2,w42,w23,w170],[w43,w3,w4,w2,w23,w170],[w137,w3,w4,w2,w172],[w3,w116,w2,w23,w172],[w3,w4,w2,w83,w172],[w54,w4,w2,w23,w172],[w3,w4,w2,w23,w172,w52],[w139,w3,w4,w2,w23,w172],[w3,w118,w2,w23,w172],[w3,w4,w2,w282,w23,w172],[w3,w4,w283,w2,w23,w172],[w3,w4,w2,w23,w172,w539],[w3,w115,w2,w23,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_42 : LevelN true s13_T 5 s13_d_5_42 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 33 [10014635438513462778,1232601790959197686,16941209856363134988,31943885056]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_43 : List (List Nat) := [[w3,w4,w2,w23,w172,w540],[w3,w4,w541,w2,w23,w170],[w3,w169,w2,w23,w172,w170],[w3,w169,w2,w23,w172],[w542,w3,w4,w2,w23,w170],[w3,w4,w2,w83,w172,w170],[w173,w3,w4,w2,w172,w170],[w542,w533,w3,w4,w2,w23],[w3,w4,w2,w543,w195,w45],[w137,w3,w4,w2,w543,w45],[w58,w3,w4,w2,w543,w23],[w3,w4,w2,w543,w23,w136],[w3,w4,w2,w543,w523,w45],[w533,w3,w4,w2,w543,w23],[w544,w137,w58,w3,w4,w2],[w175,w3,w4,w373,w2,w23],[w3,w4,w373,w2,w23,w545],[w544,w138,w3,w4,w2,w23],[w546,w58,w3,w4,w2,w23],[w59,w175,w3,w4,w2,w23],[w175,w3,w4,w541,w2,w23],[w175,w3,w4,w2,w42,w23],[w43,w175,w3,w4,w2,w23],[w544,w54,w4,w2,w42,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_43 : LevelN true s13_T 5 s13_d_5_43 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 41 [15140527736364933599,18240105572487537119,4332990049334264192,16111134131672344833,17446364427681435697,17379918667976880607,16625728711168797]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_44 : List (List Nat) := [[w43,w544,w54,w4,w2,w23],[w3,w4,w547,w548,w23,w45],[w549,w3,w4,w547,w23,w45],[w550,w3,w4,w548,w23,w45],[w551,w3,w547,w548,w23,w45],[w549,w551,w3,w547,w23,w45],[w551,w550,w3,w548,w23,w45],[w549,w551,w550,w3,w23,w45],[w3,w4,w2,w552,w23,w45],[w549,w3,w2,w548,w23,w45],[w549,w551,w2,w553,w23,w45],[w549,w551,w64,w2,w23,w45],[w549,w554,w3,w2,w23,w45],[w551,w3,w2,w552,w23,w45],[w555,w551,w3,w2,w23,w45],[w551,w3,w2,w23,w120],[w551,w3,w2,w195,w45],[w3,w4,w73,w547,w23,w45],[w3,w4,w25,w547,w23,w45],[w3,w4,w547,w61,w23,w45],[w556,w3,w4,w547,w23,w45],[w3,w4,w2,w547,w23,w120],[w3,w4,w2,w547,w195,w45],[w550,w3,w4,w73,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_44 : LevelN true s13_T 5 s13_d_5_44 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 19 [178830599703911147,713038780]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_45 : List (List Nat) := [[w550,w3,w4,w61,w23,w45],[w557,w3,w4,w2,w23,w45],[w3,w4,w2,w558,w23,w45],[w559,w3,w4,w2,w23,w45],[w560,w3,w4,w2,w23,w45],[w3,w4,w2,w23,w120,w561],[w3,w4,w2,w562,w195,w45],[w563,w3,w4,w373,w2,w23],[w3,w4,w2,w564,w23,w120],[w3,w115,w2,w564,w23,w45],[w3,w4,w2,w180,w564,w23],[w3,w4,w2,w564,w195,w45],[w137,w3,w4,w2,w564,w45],[w3,w4,w2,w564,w23,w108],[w565,w3,w4,w2,w23,w45],[w566,w3,w115,w2,w23,w45],[w3,w4,w2,w23,w567,w45],[w3,w4,w177,w2,w42,w45],[w568,w3,w569,w2,w23,w45],[w570,w3,w4,w2,w23,w45],[w3,w4,w571,w2,w23,w45],[w3,w4,w2,w572,w52,w45],[w3,w573,w4,w2,w39,w45],[w574,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_45 : LevelN true s13_T 5 s13_d_5_45 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 20 [3593815607364497544,8094818804927138]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_46 : List (List Nat) := [[w178,w3,w4,w2,w23,w45],[w20,w188,w3,w4,w2,w42],[w3,w4,w2,w575,w39,w45],[w135,w576,w3,w4,w2,w45],[w3,w179,w4,w2,w39,w45],[w3,w179,w4,w2,w23,w120],[w44,w3,w179,w4,w2,w45],[w20,w576,w3,w4,w2,w180],[w577,w3,w4,w2,w195,w45],[w3,w4,w2,w23,w578,w579],[w3,w4,w2,w23,w580,w45],[w206,w3,w581,w4,w2,w23],[w206,w3,w4,w2,w582,w23],[w583,w3,w4,w2,w42,w23],[w3,w4,w2,w23,w584,w579],[w3,w4,w2,w23,w585,w45],[w3,w18,w4,w23,w586,w45],[w3,w4,w2,w42,w315,w579],[w3,w4,w2,w582,w315,w45],[w3,w4,w2,w23,w87,w579],[w3,w4,w2,w23,w587,w45],[w88,w3,w4,w23,w586,w45],[w3,w4,w588,w73,w23,w45],[w589,w3,w4,w73,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_46 : LevelN true s13_T 5 s13_d_5_46 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 22 [4836289953298092532,12731987426214616561,1243028289]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_47 : List (List Nat) := [[w3,w4,w2,w590,w23,w45],[w591,w3,w4,w2,w23,w45],[w592,w3,w4,w2,w23,w45],[w589,w3,w4,w25,w23,w45],[w589,w3,w4,w2,w23,w94],[w593,w3,w4,w2,w23,w94],[w3,w4,w2,w594,w23,w45],[w595,w3,w4,w2,w23,w45],[w3,w4,w2,w596,w42,w23],[w20,w3,w182,w4,w2,w42],[w181,w3,w182,w2,w23,w45],[w3,w182,w2,w596,w42,w23],[w3,w182,w2,w23,w597,w45],[w598,w3,w182,w2,w42,w23],[w3,w182,w2,w599,w39,w45],[w3,w182,w183,w2,w23,w45],[w600,w3,w182,w2,w23,w45],[w3,w182,w2,w42,w599],[w20,w3,w182,w2,w39,w45],[w3,w182,w2,w23,w184,w39],[w3,w182,w2,w23,w184],[w20,w3,w182,w2,w23,w120],[w3,w182,w2,w23,w120],[w20,w3,w182,w2,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_47 : LevelN true s13_T 5 s13_d_5_47 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 57 [3593621018174899000,13613046547342286597,25624872280425904,6847827705728448943,289386273703992136,7712469195725429572]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_48 : List (List Nat) := [[w20,w3,w4,w2,w184,w579],[w20,w3,w4,w2,w601,w45],[w589,w3,w4,w2,w23,w184],[w602,w3,w4,w2,w23,w184],[w3,w4,w2,w23,w120,w185],[w20,w3,w4,w2,w582,w120],[w589,w3,w4,w2,w23,w120],[w603,w3,w4,w2,w23,w120],[w20,w3,w4,w2,w42,w185],[w20,w589,w3,w4,w2,w42],[w20,w3,w4,w2,w49,w579],[w20,w3,w4,w2,w604,w45],[w20,w3,w4,w2,w586,w45],[w589,w3,w4,w2,w42,w605],[w20,w3,w4,w606,w39,w45],[w607,w3,w4,w606,w39,w45],[w3,w4,w2,w606,w23,w120],[w20,w3,w4,w606,w23,w120],[w20,w3,w4,w606,w608,w45],[w20,w3,w4,w2,w609,w45],[w20,w3,w4,w2,w610,w45],[w20,w3,w4,w2,w611,w120],[w20,w3,w4,w2,w612,w45],[w613,w3,w4,w2,w23,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_48 : LevelN true s13_T 5 s13_d_5_48 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 28 [7710259251450512880,481889593371613168,17186186254]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_49 : List (List Nat) := [[w3,w4,w2,w23,w120,w614],[w3,w4,w190,w186,w23,w45],[w615,w3,w4,w190,w23,w45],[w200,w3,w4,w186,w23,w45],[w616,w3,w4,w2,w617,w45],[w3,w4,w19,w186,w23,w45],[w44,w3,w4,w186,w23,w45],[w3,w4,w2,w186,w42,w23],[w43,w3,w4,w2,w186,w23],[w44,w615,w3,w4,w23,w45],[w3,w4,w2,w618,w23,w45],[w187,w3,w4,w19,w2,w42],[w619,w3,w4,w2,w23,w45],[w43,w187,w3,w4,w2,w39],[w620,w3,w4,w2,w23,w45],[w20,w187,w3,w4,w2,w42],[w621,w3,w4,w2,w23,w45],[w43,w44,w187,w3,w4,w2],[w200,w3,w60,w2,w23,w45],[w3,w60,w2,w23,w622,w45],[w3,w4,w190,w622,w39,w45],[w3,w4,w623,w190,w23,w45],[w624,w3,w4,w190,w23,w45],[w3,w4,w190,w625,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_49 : LevelN true s13_T 5 s13_d_5_49 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 25 [8644236687912204330,13222472296678189048,184316354244545]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_50 : List (List Nat) := [[w626,w3,w4,w190,w23,w45],[w616,w3,w60,w2,w23,w45],[w616,w3,w4,w190,w39,w45],[w173,w616,w3,w4,w2,w45],[w616,w3,w4,w2,w190,w42],[w43,w188,w3,w60,w2,w23],[w43,w188,w3,w4,w190,w39],[w20,w188,w3,w4,w190,w42],[w173,w188,w3,w4,w2,w42],[w627,w3,w4,w190,w23,w45],[w3,w4,w190,w23,w191,w45],[w43,w3,w18,w4,w190,w23],[w3,w4,w190,w23,w315,w45],[w43,w88,w3,w4,w190,w23],[w3,w60,w190,w23,w39,w45],[w20,w3,w60,w190,w23,w45],[w3,w60,w2,w192,w23,w45],[w3,w60,w2,w23,w628,w45],[w173,w3,w60,w2,w23,w45],[w629,w3,w60,w2,w23,w45],[w3,w60,w2,w190,w42,w23],[w43,w3,w60,w2,w190,w23],[w3,w60,w19,w2,w23,w45],[w3,w60,w2,w23,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_50 : LevelN true s13_T 5 s13_d_5_50 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 35 [3593621341324778492,12795287506499345917,3139500636185501170,16074505898192552415,3755423470423487041,296660614717382135,70961742224835039]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_51 : List (List Nat) := [[w20,w3,w60,w2,w23,w45],[w44,w3,w60,w2,w23,w45],[w3,w60,w2,w42,w23],[w43,w3,w60,w2,w23],[w194,w3,w190,w23,w39,w45],[w20,w194,w3,w190,w23,w45],[w194,w3,w373,w190,w23,w45],[w58,w194,w3,w190,w23,w45],[w194,w3,w2,w192,w23,w45],[w629,w194,w3,w2,w23,w45],[w194,w3,w2,w190,w42,w23],[w43,w194,w3,w2,w190,w23],[w3,w4,w190,w630,w23,w45],[w32,w3,w4,w190,w23,w45],[w3,w4,w2,w631,w23,w45],[w3,w4,w2,w632,w23,w45],[w3,w4,w2,w190,w23,w94],[w3,w4,w19,w190,w39,w45],[w3,w4,w19,w2,w190,w42],[w20,w3,w4,w190,w39,w45],[w43,w3,w4,w2,w190,w39],[w3,w4,w2,w190,w23,w184],[w3,w4,w192,w190,w39,w45],[w173,w3,w4,w190,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_51 : LevelN true s13_T 5 s13_d_5_51 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 46 [1953321956804598780,1949772883554484703,17969324682956103451,15328762322554576810,9409708227079446013,15050823375203740579,17082634156122701535]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_52 : List (List Nat) := [[w3,w4,w190,w42,w23,w39],[w43,w3,w4,w190,w23,w39],[w43,w3,w4,w190,w39],[w3,w4,w190,w23,w184,w39],[w633,w3,w4,w190,w23,w39],[w3,w4,w2,w190,w23,w120],[w20,w3,w4,w2,w190,w42],[w20,w3,w4,w126,w23,w45],[w3,w4,w126,w190,w23,w45],[w20,w3,w4,w190,w23,w53],[w20,w3,w4,w190,w23,w120],[w3,w4,w190,w23,w120],[w20,w3,w4,w190,w42,w23],[w20,w3,w4,w190,w42,w45],[w43,w20,w3,w4,w190,w23],[w20,w263,w3,w4,w190,w45],[w3,w115,w2,w190,w23,w45],[w43,w44,w3,w4,w2,w190],[w3,w4,w2,w190,w195,w45],[w137,w3,w4,w2,w190,w45],[w3,w4,w190,w23,w195,w45],[w3,w4,w190,w195,w45],[w3,w4,w190,w23,w424,w45],[w3,w4,w2,w192,w628,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_52 : LevelN true s13_T 5 s13_d_5_52 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 39 [4746528946395000813,8196233397044256255,13397552445667015071,17130284350812986865,10714546317633183192,57644069066502576]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_53 : List (List Nat) := [[w3,w4,w2,w192,w190,w42],[w3,w634,w2,w190,w23,w45],[w3,w4,w2,w190,w23,w431],[w173,w629,w3,w4,w2,w45],[w173,w3,w4,w2,w190,w42],[w3,w635,w2,w190,w23,w45],[w3,w4,w190,w23,w52,w45],[w139,w3,w4,w190,w23,w45],[w636,w3,w4,w2,w23,w45],[w3,w4,w190,w42,w23,w52],[w139,w3,w4,w190,w42,w23],[w636,w3,w4,w2,w42,w23],[w200,w3,w4,w622,w39,w45],[w624,w200,w3,w4,w23,w45],[w616,w3,w4,w2,w637,w45],[w200,w3,w4,w625,w23,w45],[w200,w616,w3,w4,w39,w45],[w43,w188,w3,w4,w2,w637],[w638,w188,w3,w4,w2,w42],[w43,w188,w200,w3,w4,w39],[w20,w188,w200,w3,w4,w42],[w199,w200,w3,w4,w2,w23],[w639,w200,w3,w2,w23,w45],[w200,w3,w4,w23,w191,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_53 : LevelN true s13_T 5 s13_d_5_53 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 28 [2160794454549676511,15110062652928984884,2159791671858041278,18050407137105010453,9501]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_54 : List (List Nat) := [[w206,w200,w3,w4,w23],[w200,w3,w4,w630,w23,w45],[w640,w3,w4,w2,w23,w45],[w473,w200,w3,w4,w23,w45],[w473,w3,w4,w23,w39,w45],[w200,w3,w4,w23,w120],[w20,w200,w3,w4,w42,w45],[w20,w263,w200,w3,w4,w45],[w200,w3,w115,w2,w23,w45],[w200,w3,w4,w23,w195,w45],[w200,w3,w4,w195,w45],[w200,w3,w4,w23,w424,w45],[w3,w4,w2,w23,w641,w45],[w200,w3,w4,w23,w52,w45],[w188,w3,w4,w623,w2,w42],[w3,w115,w2,w622,w45],[w3,w4,w623,w2,w42,w45],[w642,w3,w4,w2,w23,w45],[w3,w4,w643,w2,w23,w45],[w3,w4,w2,w622,w52,w45],[w626,w188,w3,w4,w2,w42],[w3,w4,w644,w2,w23,w45],[w616,w3,w4,w2,w191,w45],[w206,w616,w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_54 : LevelN true s13_T 5 s13_d_5_54 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 19 [8595580524802812747,12251553649599291]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_55 : List (List Nat) := [[w616,w3,w4,w2,w73,w45],[w645,w3,w4,w2,w39,w45],[w43,w3,w4,w646,w2,w23],[w647,w3,w4,w2,w23,w45],[w43,w188,w3,w4,w2,w191],[w188,w3,w209,w4,w2,w23],[w648,w3,w4,w2,w23,w45],[w649,w3,w4,w2,w23,w45],[w650,w3,w4,w2,w23,w45],[w651,w3,w4,w2,w23,w45],[w3,w4,w2,w652,w23,w45],[w188,w3,w4,w2,w201,w42],[w3,w4,w2,w201,w39,w45],[w135,w188,w3,w4,w2,w45],[w188,w3,w4,w19,w2,w184],[w653,w3,w2,w23,w39,w45],[w178,w3,w4,w2,w39,w45],[w20,w188,w3,w4,w2,w184],[w196,w188,w3,w4,w2,w23],[w188,w3,w4,w2,w23,w49],[w188,w199,w3,w4,w2,w39],[w188,w3,w4,w2,w49,w39],[w188,w3,w4,w2,w49],[w178,w3,w4,w2,w23,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_55 : LevelN true s13_T 5 s13_d_5_55 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 36 [1881168527996484627,15776466964610932506,2157535794459753903,9198303176560860965,1909356893053328888,37361]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_56 : List (List Nat) := [[w178,w3,w4,w2,w23,w120],[w20,w178,w3,w4,w2,w42],[w188,w178,w3,w4,w2,w42],[w44,w178,w3,w4,w2,w45],[w178,w3,w4,w2,w42,w23],[w178,w3,w4,w2,w42,w45],[w178,w3,w4,w2,w42],[w43,w178,w3,w4,w2,w23],[w263,w178,w3,w4,w2,w45],[w20,w204,w3,w4,w2,w42],[w20,w188,w3,w4,w2,w49],[w188,w3,w4,w2,w42,w49],[w20,w188,w4,w2,w42,w202],[w203,w20,w188,w4,w2,w42],[w44,w188,w199,w3,w4,w2],[w654,w3,w4,w2,w195,w45],[w203,w139,w188,w4,w2,w23],[w655,w3,w4,w2,w42,w23],[w3,w4,w656,w2,w191,w45],[w3,w4,w657,w2,w23,w120],[w3,w4,w657,w2,w195,w45],[w137,w3,w4,w657,w2,w45],[w658,w3,w4,w2,w23,w45],[w3,w18,w2,w23,w87]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_56 : LevelN true s13_T 5 s13_d_5_56 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 32 [1243241321565069129,10518473061294363103,2044463935312073204,2160460587245207310,21140824864264581]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_57 : List (List Nat) := [[w88,w3,w18,w2,w83,w45],[w117,w88,w3,w18,w2,w45],[w88,w3,w209,w2,w23,w45],[w3,w659,w4,w2,w191,w45],[w43,w206,w3,w4,w2,w191],[w3,w76,w19,w2,w191,w45],[w3,w4,w19,w2,w578,w45],[w137,w3,w4,w2,w191,w45],[w3,w4,w2,w83,w191,w45],[w3,w4,w2,w23,w578,w136],[w3,w4,w2,w23,w660,w45],[w3,w4,w268,w2,w191,w45],[w43,w58,w3,w4,w2,w191],[w3,w4,w2,w23,w205,w136],[w3,w4,w2,w23,w661,w45],[w662,w3,w4,w2,w83,w45],[w43,w28,w206,w3,w4,w2],[w663,w3,w4,w2,w23,w45],[w3,w4,w664,w2,w23,w45],[w59,w27,w206,w3,w2,w23],[w43,w27,w206,w3,w2,w23],[w3,w4,w2,w23,w665,w45],[w206,w3,w4,w19,w2,w42],[w59,w206,w3,w4,w23,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_57 : LevelN true s13_T 5 s13_d_5_57 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 25 [16102639277492374084,11784602869259967313,1319409]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_58 : List (List Nat) := [[w43,w206,w3,w4,w2,w39],[w20,w206,w3,w4,w2,w42],[w43,w44,w206,w3,w4,w2],[w137,w206,w3,w4,w2,w23],[w137,w206,w3,w4,w2],[w206,w666,w3,w4,w2,w23],[w206,w3,w4,w2,w150,w23],[w139,w206,w3,w4,w23],[w206,w667,w3,w4,w2,w23],[w668,w3,w2,w23,w45],[w669,w3,w18,w2,w23,w45],[w3,w18,w2,w23,w321,w45],[w3,w18,w2,w23,w94,w136],[w3,w18,w2,w23,w82,w45],[w27,w3,w18,w2,w83,w45],[w63,w3,w18,w2,w23,w45],[w27,w3,w209,w2,w23,w45],[w208,w3,w2,w23,w45],[w48,w3,w18,w2,w23,w45],[w3,w18,w47,w2,w42,w23],[w43,w3,w18,w47,w2,w23],[w670,w3,w2,w61,w23,w45],[w3,w18,w61,w23,w39,w45],[w20,w3,w18,w61,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_58 : LevelN true s13_T 5 s13_d_5_58 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 44 [13022330197990199775,1966666334431347124,13387094136455104440,18256343096287895026,16072227896069054235,16076680738889498449,609]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_59 : List (List Nat) := [[w3,w18,w2,w61,w42,w23],[w43,w3,w18,w2,w61,w23],[w44,w3,w18,w2,w74,w45],[w75,w3,w18,w2,w23,w45],[w3,w18,w2,w219,w23,w45],[w3,w18,w76,w19,w2,w42],[w43,w3,w18,w76,w2,w39],[w3,w18,w101,w2,w23,w45],[w20,w3,w18,w76,w2,w42],[w3,w18,w323,w2,w23,w45],[w43,w44,w3,w18,w76,w2],[w3,w209,w76,w2,w23],[w3,w4,w19,w2,w584,w45],[w3,w18,w4,w19,w52,w45],[w3,w18,w4,w2,w68,w45],[w3,w18,w4,w2,w49,w45],[w20,w3,w18,w4,w83,w45],[w20,w3,w4,w2,w584,w45],[w20,w3,w18,w4,w52,w45],[w137,w3,w4,w671,w2,w45],[w3,w4,w2,w83,w672,w45],[w86,w3,w18,w2,w83,w45],[w3,w18,w4,w83,w52,w45],[w673,w3,w4,w23,w52,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_59 : LevelN true s13_T 5 s13_d_5_59 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 38 [9043141152326152735,16104168476702863374,7052371687443919969,13093161211692779378,16074178210619842309,218291613824]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_60 : List (List Nat) := [[w674,w3,w209,w2,w23,w45],[w675,w3,w4,w2,w23,w45],[w44,w3,w115,w2,w315,w45],[w44,w3,w4,w676,w2,w45],[w3,w4,w2,w42,w315,w136],[w3,w4,w2,w83,w315,w45],[w3,w4,w2,w23,w87,w136],[w3,w4,w2,w23,w210,w45],[w3,w4,w2,w315,w52,w45],[w3,w4,w2,w23,w87,w677],[w3,w4,w2,w23,w87,w678],[w3,w4,w2,w23,w679,w136],[w680,w3,w4,w2,w83,w45],[w681,w3,w4,w2,w23,w45],[w62,w4,w19,w2,w23,w45],[w62,w4,w2,w23,w39,w45],[w20,w62,w4,w2,w23,w45],[w44,w62,w4,w2,w23,w45],[w62,w4,w2,w42,w23],[w43,w62,w4,w2,w23],[w3,w4,w2,w211,w23,w45],[w212,w3,w4,w19,w2,w42],[w43,w212,w3,w4,w2,w39],[w213,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_60 : LevelN true s13_T 5 s13_d_5_60 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 66 [1967984346588624650,295853710624553719,1738300884036033307,13338532588792799711,7052510273619334067,7052386238082719227,11028818071729933309,16076722991136513595,17734595614913461345,8205349335424205023,1]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_61 : List (List Nat) := [[w20,w212,w3,w4,w2,w42],[w43,w212,w44,w3,w4,w2],[w3,w4,w2,w23,w682,w45],[w88,w3,w4,w19,w52,w45],[w88,w3,w4,w2,w68,w45],[w88,w3,w4,w2,w49,w45],[w20,w88,w3,w4,w83,w45],[w20,w88,w3,w4,w52,w45],[w3,w4,w2,w83,w683,w45],[w684,w3,w4,w2,w83,w45],[w88,w3,w4,w83,w52,w45],[w685,w3,w161,w2,w23,w45],[w686,w3,w4,w2,w23,w45],[w3,w4,w687,w2,w23,w45],[w688,w3,w4,w73,w23,w45],[w669,w3,w4,w73,w23,w45],[w669,w3,w4,w25,w23,w45],[w44,w688,w3,w4,w23,w45],[w669,w3,w689,w2,w23,w45],[w669,w3,w4,w19,w23,w45],[w669,w44,w3,w4,w23,w45],[w690,w3,w4,w2,w23,w45],[w137,w3,w691,w4,w2,w45],[w692,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_61 : LevelN true s13_T 5 s13_d_5_61 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 21 [2160146582420419039,9286143977961086918,10640595977732684529,0]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_62 : List (List Nat) := [[w3,w4,w73,w23,w321,w45],[w693,w3,w4,w73,w23,w45],[w3,w4,w2,w73,w694,w23],[w695,w3,w4,w2,w73,w23],[w137,w3,w4,w2,w73,w45],[w681,w3,w4,w73,w23,w45],[w3,w4,w2,w214,w23,w136],[w3,w4,w2,w73,w83,w45],[w59,w58,w3,w4,w73,w23],[w696,w58,w3,w4,w73,w23],[w43,w58,w3,w4,w73,w23],[w3,w4,w2,w214,w23,w697],[w43,w3,w4,w2,w214,w23],[w696,w698,w3,w4,w2,w23],[w3,w4,w73,w23,w52,w45],[w139,w3,w4,w73,w23,w45],[w3,w4,w282,w73,w23,w45],[w3,w4,w283,w73,w23,w45],[w3,w4,w25,w23,w321,w45],[w3,w76,w25,w2,w42,w23],[w43,w3,w76,w25,w2,w23],[w3,w4,w25,w2,w83,w45],[w43,w699,w3,w4,w2,w23],[w3,w4,w25,w23,w661,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_62 : LevelN true s13_T 5 s13_d_5_62 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 24 [2818672941378382618,8205337647882116595,110191069504151026]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_63 : List (List Nat) := [[w43,w58,w3,w4,w25,w23],[w3,w4,w25,w23,w52,w45],[w3,w4,w25,w282,w23,w45],[w3,w700,w2,w23,w321,w45],[w3,w4,w2,w83,w321,w45],[w701,w3,w4,w2,w321,w45],[w702,w3,w4,w2,w23,w94],[w3,w4,w2,w703,w23,w136],[w27,w138,w3,w4,w2,w23],[w63,w58,w3,w4,w2,w23],[w44,w3,w4,w704,w23,w45],[w48,w3,w705,w2,w23,w45],[w48,w3,w4,w19,w23,w45],[w48,w44,w3,w4,w23,w45],[w48,w3,w4,w2,w42,w23],[w43,w48,w3,w4,w2,w23],[w95,w3,w4,w2,w23,w45],[w3,w4,w47,w19,w2,w42],[w3,w4,w706,w2,w23,w45],[w43,w3,w4,w47,w2,w39],[w3,w4,w47,w2,w23,w184],[w3,w4,w96,w2,w23,w45],[w3,w4,w47,w2,w23,w120],[w20,w3,w4,w47,w2,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_63 : LevelN true s13_T 5 s13_d_5_63 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 36 [10160079546752107594,7430368330053415391,18000627905643669753,2157390228990420765,17301440728545746775,243043875367418381]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_64 : List (List Nat) := [[w3,w4,w216,w2,w23,w45],[w43,w44,w3,w4,w47,w2],[w3,w4,w47,w2,w195,w45],[w137,w3,w4,w47,w2,w45],[w707,w3,w4,w2,w42,w23],[w217,w3,w116,w2,w23,w45],[w3,w116,w2,w61,w42,w23],[w3,w4,w19,w2,w61,w42],[w43,w3,w4,w2,w61,w39],[w3,w4,w2,w61,w23,w184],[w3,w4,w2,w61,w23,w120],[w20,w3,w4,w2,w61,w42],[w43,w44,w3,w4,w2,w61],[w3,w4,w2,w61,w195,w45],[w137,w3,w4,w2,w61,w45],[w3,w4,w2,w708,w61,w42],[w217,w3,w4,w2,w61,w42],[w709,w3,w4,w2,w23,w45],[w709,w3,w4,w2,w42,w23],[w3,w4,w2,w23,w710,w45],[w3,w76,w4,w218,w2,w42],[w3,w4,w218,w2,w42,w45],[w75,w3,w711,w2,w23,w45],[w712,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_64 : LevelN true s13_T 5 s13_d_5_64 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 50 [17313517510460907000,4877883288319649565,16071501947998428955,1950073480567189873,2746626714761567728,8751020810921057024,263367608786679617]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_65 : List (List Nat) := [[w3,w4,w713,w2,w23,w45],[w3,w4,w2,w74,w52,w45],[w3,w396,w76,w4,w2,w42],[w3,w4,w2,w219,w39,w45],[w135,w3,w76,w4,w2,w45],[w3,w76,w4,w19,w2,w184],[w3,w76,w4,w2,w49],[w44,w3,w4,w101,w2,w45],[w3,w4,w101,w2,w42],[w3,w76,w4,w2,w42,w49],[w221,w20,w3,w76,w2,w42],[w3,w76,w714,w2,w42,w23],[w715,w3,w60,w2,w23,w45],[w715,w3,w4,w2,w42,w23],[w716,w3,w4,w2,w23,w45],[w3,w717,w4,w2,w23,w184],[w718,w3,w4,w2,w23,w45],[w3,w717,w4,w2,w23,w120],[w20,w3,w717,w4,w2,w42],[w3,w4,w2,w124,w23,w184],[w3,w4,w2,w124,w23,w120],[w20,w3,w4,w2,w124,w42],[w719,w3,w4,w2,w124,w42],[w20,w3,w4,w2,w720,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_65 : LevelN true s13_T 5 s13_d_5_65 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 48 [17705744909779988913,8031921430518023965,13810039729176645114,16075553918635667730,9184887059563379376,1991206727217786399,77723524269745]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_66 : List (List Nat) := [[w3,w4,w2,w310,w23,w120],[w135,w3,w4,w2,w310,w45],[w3,w4,w2,w310,w195,w45],[w721,w135,w3,w4,w2,w45],[w135,w3,w4,w2,w45],[w3,w4,w2,w23,w120,w224],[w3,w4,w2,w23,w120,w238],[w20,w58,w3,w4,w2,w42],[w20,w3,w4,w2,w52,w45],[w137,w58,w3,w4,w2],[w146,w3,w19,w2,w23,w45],[w135,w722,w3,w4,w2,w45],[w146,w3,w19,w2,w39,w45],[w135,w441,w3,w4,w2,w45],[w135,w3,w4,w2,w184,w45],[w723,w135,w3,w4,w2,w45],[w135,w3,w724,w4,w2,w45],[w725,w135,w3,w4,w2,w45],[w135,w726,w3,w4,w2,w45],[w727,w135,w3,w4,w2,w45],[w135,w3,w728,w4,w2,w45],[w729,w135,w3,w4,w2,w45],[w135,w3,w4,w227,w2,w45],[w58,w135,w3,w4,w2,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_66 : LevelN true s13_T 5 s13_d_5_66 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 28 [5093696179301716235,3672460093809304288,9827215669043]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_67 : List (List Nat) := [[w3,w4,w2,w224,w39,w45],[w58,w3,w4,w19,w2,w184],[w3,w4,w730,w2,w45],[w723,w135,w3,w4,w23,w45],[w135,w3,w724,w4,w23,w45],[w725,w135,w3,w4,w23,w45],[w135,w726,w3,w4,w23,w45],[w731,w3,w4,w2,w23,w45],[w56,w3,w19,w2,w23,w45],[w3,w54,w4,w19,w2,w42],[w3,w231,w4,w19,w2,w42],[w368,w3,w4,w2,w224,w45],[w58,w3,w4,w2,w42,w224],[w3,w4,w2,w42,w224],[w58,w3,w4,w730,w2,w45],[w226,w3,w4,w2,w52,w45],[w226,w3,w4,w2,w45],[w43,w228,w3,w4,w2,w39],[w633,w228,w3,w4,w2,w23],[w722,w3,w4,w2,w49,w45],[w722,w4,w2,w23,w732,w45],[w722,w733,w4,w2,w23,w45],[w734,w146,w3,w2,w39,w45],[w44,w146,w3,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_67 : LevelN true s13_T 5 s13_d_5_67 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 31 [221945078409552884,16129062630846112703,17324050291247936001,10961190304765474845,35861421824]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_68 : List (List Nat) := [[w43,w146,w3,w2,w39,w45],[w43,w3,w230,w4,w2,w39],[w441,w3,w4,w2,w49,w45],[w137,w441,w3,w4,w2,w45],[w3,w735,w4,w2,w83,w45],[w20,w3,w116,w2,w39,w45],[w20,w3,w4,w2,w184,w136],[w20,w58,w3,w4,w2,w184],[w137,w58,w3,w4,w2,w39],[w138,w3,w4,w2,w23,w39],[w736,w3,w4,w2,w23,w45],[w446,w3,w4,w2,w23,w184],[w3,w116,w2,w23,w184,w39],[w3,w116,w2,w23,w184],[w737,w3,w4,w2,w39,w45],[w738,w3,w4,w2,w23,w184],[w58,w3,w4,w2,w23,w370],[w56,w3,w2,w23,w39,w45],[w3,w739,w4,w2,w23,w45],[w43,w3,w54,w4,w2,w39],[w3,w54,w4,w2,w23,w184],[w43,w3,w231,w4,w2,w39],[w58,w226,w3,w4,w2,w45],[w226,w3,w4,w2,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_68 : LevelN true s13_T 5 s13_d_5_68 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 39 [9358326917475728991,877925469340257275,17315266373114590783,4259268289122907330,1751648601638444530]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_69 : List (List Nat) := [[w196,w58,w3,w4,w2,w23],[w58,w3,w4,w2,w23,w49],[w58,w740,w3,w4,w2,w39],[w58,w3,w4,w2,w49,w39],[w58,w3,w4,w2,w49],[w741,w3,w4,w23,w39,w45],[w239,w3,w4,w23,w39,w45],[w742,w3,w4,w2,w49,w45],[w3,w4,w2,w49,w743,w45],[w744,w3,w4,w2,w49,w45],[w745,w3,w4,w2,w49,w45],[w3,w220,w4,w2,w49,w45],[w746,w3,w4,w2,w49,w45],[w3,w4,w2,w195,w732,w45],[w44,w3,w235,w4,w2,w53],[w235,w4,w2,w23,w120,w238],[w747,w235,w4,w2,w23,w120],[w135,w3,w235,w4,w2,w45],[w3,w235,w4,w2,w49,w45],[w137,w3,w235,w4,w2,w45],[w237,w3,w4,w2,w23,w53],[w748,w236,w4,w2,w23,w45],[w236,w3,w749,w2,w23,w45],[w236,w3,w4,w2,w42,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_69 : LevelN true s13_T 5 s13_d_5_69 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 45 [13791710367150309441,7740274470681609458,1809874275916443936,17526072371854873055,1665612641689399714,160513111921119]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_70 : List (List Nat) := [[w748,w236,w4,w2,w23,w53],[w236,w3,w749,w2,w23,w53],[w44,w236,w3,w4,w2,w53],[w236,w4,w2,w23,w238,w45],[w236,w4,w2,w23,w120,w238],[w20,w237,w3,w4,w2,w42],[w135,w236,w3,w4,w2,w45],[w236,w3,w4,w2,w49,w45],[w3,w750,w4,w2,w83,w45],[w748,w3,w4,w2,w23,w120],[w3,w749,w2,w23,w120],[w20,w748,w3,w4,w2,w42],[w20,w3,w749,w2,w42],[w20,w3,w4,w2,w52,w53],[w3,w751,w749,w2,w23,w53],[w135,w3,w4,w2,w53],[w20,w3,w65,w2,w23,w45],[w20,w3,w4,w2,w42,w238],[w135,w3,w4,w2,w120,w45],[w20,w3,w4,w227,w2,w45],[w20,w413,w3,w4,w2,w120],[w20,w3,w4,w2,w180,w120],[w20,w3,w116,w2,w23,w120],[w20,w3,w4,w2,w83,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_70 : LevelN true s13_T 5 s13_d_5_70 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 45 [6627362862987055583,13339455899467078640,78659521530525110,7778195623863330574,761635004906836447,263182]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_71 : List (List Nat) := [[w3,w4,w2,w120,w49,w45],[w3,w4,w2,w42,w120,w49],[w3,w4,w2,w120,w49],[w20,w3,w4,w2,w120,w52],[w20,w3,w65,w2,w23,w120],[w44,w135,w3,w4,w2,w120],[w135,w3,w4,w2,w120],[w20,w44,w3,w115,w2,w120],[w20,w3,w4,w227,w2,w120],[w3,w4,w2,w752,w23,w120],[w137,w3,w4,w2,w120],[w446,w3,w4,w2,w23,w120],[w3,w116,w2,w23,w120],[w3,w4,w2,w83,w120],[w3,w303,w4,w2,w23,w120],[w3,w4,w2,w23,w120,w753],[w3,w54,w4,w2,w23,w120],[w3,w4,w2,w23,w120,w202],[w3,w4,w2,w23,w120,w52],[w3,w754,w4,w2,w23,w120],[w3,w118,w2,w23,w120],[w3,w4,w2,w282,w23,w120],[w3,w65,w2,w23,w120,w238],[w3,w65,w2,w23,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_71 : LevelN true s13_T 5 s13_d_5_71 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 37 [1634938356914839361,4280985857048907265,16193006901508667071,1948117948298118292,266195927410192391]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_72 : List (List Nat) := [[w755,w3,w2,w23,w120,w238],[w756,w3,w4,w23,w120],[w3,w4,w757,w2,w23,w120],[w3,w758,w4,w2,w23,w120],[w3,w409,w4,w2,w23,w120],[w3,w115,w2,w23,w120],[w3,w4,w2,w23,w120,w759],[w3,w4,w2,w760,w23,w120],[w3,w761,w4,w2,w23,w120],[w20,w135,w3,w115,w2,w45],[w20,w729,w3,w4,w2,w45],[w135,w3,w409,w4,w2,w45],[w135,w411,w3,w4,w2,w45],[w135,w3,w410,w2,w45],[w135,w3,w115,w4,w2,w45],[w135,w3,w115,w2,w45],[w20,w411,w3,w115,w2,w45],[w20,w226,w3,w4,w2,w45],[w20,w58,w3,w4,w2,w180],[w3,w4,w2,w762,w23,w45],[w20,w3,w4,w373,w52,w45],[w20,w3,w4,w2,w42,w224],[w20,w446,w3,w4,w2,w42],[w20,w3,w116,w4,w2,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_72 : LevelN true s13_T 5 s13_d_5_72 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 18 [4292457239927655963,7729007094684053728,107]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_73 : List (List Nat) := [[w20,w3,w116,w2,w42],[w20,w3,w4,w2,w49,w136],[w763,w3,w4,w2,w23,w45],[w20,w56,w3,w2,w23,w45],[w20,w3,w54,w4,w2,w42],[w20,w3,w231,w4,w2,w42],[w20,w58,w3,w4,w52,w45],[w20,w58,w3,w4,w2,w49],[w58,w3,w4,w2,w42,w49],[w20,w58,w3,w4,w42,w52],[w20,w139,w58,w3,w4,w42],[w3,w4,w2,w202,w49,w45],[w203,w3,w4,w2,w49,w45],[w221,w3,w4,w2,w49,w45],[w139,w3,w4,w2,w49,w45],[w20,w3,w4,w233,w42,w45],[w20,w3,w4,w764,w42,w45],[w20,w239,w3,w4,w23,w45],[w3,w409,w4,w2,w195,w45],[w411,w115,w765,w2,w23,w45],[w44,w3,w115,w766,w23,w45],[w44,w767,w3,w115,w2,w23],[w669,w44,w3,w115,w23,w45],[w669,w3,w115,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_73 : LevelN true s13_T 5 s13_d_5_73 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 46 [2158402258269757184,2157539898311845097,7728476992033595384,17369116558175700927,8930921938836007197,8896106563172995551]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_74 : List (List Nat) := [[w768,w769,w3,w2,w23,w45],[w3,w115,w2,w23,w321,w45],[w3,w115,w2,w195,w45],[w770,w4,w2,w254,w23,w45],[w16,w770,w4,w2,w23,w45],[w240,w3,w4,w2,w23,w45],[w44,w56,w3,w2,w23,w45],[w43,w44,w3,w54,w4,w2],[w43,w44,w3,w231,w4,w2],[w44,w58,w740,w3,w4,w2],[w137,w3,w4,w2,w771,w45],[w772,w4,w2,w752,w23,w45],[w772,w4,w2,w23,w45],[w773,w3,w4,w2,w23,w45],[w773,w3,w4,w2,w195,w45],[w773,w3,w4,w2,w45],[w3,w774,w4,w2,w23,w45],[w137,w3,w774,w4,w2,w45],[w3,w774,w4,w2,w45],[w775,w3,w4,w2,w23,w45],[w137,w3,w4,w2,w752,w45],[w776,w4,w2,w752,w195,w45],[w777,w4,w2,w752,w195,w45],[w3,w4,w2,w778,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_74 : LevelN true s13_T 5 s13_d_5_74 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 38 [16116154296160908032,17924133131615269281,13072542944489052701,5431934109959219361,72475]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_75 : List (List Nat) := [[w3,w4,w2,w752,w195,w45],[w137,w58,w3,w4,w2,w752],[w779,w137,w3,w4,w2,w45],[w137,w417,w4,w2,w752,w45],[w137,w418,w4,w2,w752,w45],[w137,w3,w419,w2,w752,w45],[w137,w3,w131,w2,w752,w45],[w137,w3,w4,w2,w752,w136],[w138,w3,w4,w2,w752,w23],[w780,w3,w4,w2,w23,w45],[w137,w3,w4,w2,w781,w45],[w782,w471,w2,w23,w45],[w782,w777,w4,w2,w23,w45],[w782,w777,w4,w2,w195,w45],[w782,w137,w58,w3,w4,w2],[w782,w417,w4,w2,w23,w45],[w782,w3,w131,w2,w23,w45],[w782,w137,w417,w4,w2,w45],[w782,w137,w3,w131,w2,w45],[w782,w137,w3,w4,w2,w136],[w782,w138,w3,w4,w2,w23],[w471,w3,w2,w23,w195,w45],[w471,w3,w2,w195,w45],[w137,w471,w3,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_75 : LevelN true s13_T 5 s13_d_5_75 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 9 [145898725282704]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_76 : List (List Nat) := [[w137,w471,w3,w2,w45],[w137,w3,w4,w2,w783,w45],[w3,w774,w4,w2,w195,w45],[w137,w773,w3,w4,w2,w45],[w3,w4,w784,w2,w195,w45],[w137,w3,w4,w784,w2,w45],[w137,w3,w4,w2,w785,w45],[w786,w3,w4,w2,w195,w45],[w137,w3,w4,w787,w2,w45],[w3,w4,w2,w760,w195,w45],[w788,w3,w4,w2,w195,w45],[w788,w3,w4,w2,w45],[w137,w777,w3,w4,w2,w45],[w137,w58,w3,w4,w2,w195],[w3,w417,w4,w2,w195,w45],[w3,w131,w2,w195,w45],[w138,w3,w4,w2,w23,w195],[w3,w54,w4,w2,w195,w45],[w138,w3,w4,w2,w195],[w3,w4,w2,w202,w195,w45],[w777,w789,w3,w2,w195,w45],[w789,w3,w2,w195,w45],[w3,w4,w2,w790,w195,w45],[w137,w3,w791,w4,w2,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_76 : LevelN true s13_T 5 s13_d_5_76 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 39 [5412002027302230859,5445726549597783835,1966695467488875291,18379960687360]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_77 : List (List Nat) := [[w137,w58,w3,w4,w2,w424],[w137,w58,w3,w417,w4,w2],[w137,w58,w418,w3,w4,w2],[w137,w58,w3,w419,w2],[w137,w58,w3,w131,w2],[w137,w3,w54,w4,w2,w45],[w137,w58,w740,w3,w4,w2],[w137,w58,w3,w54,w4,w2],[w137,w58,w520,w3,w4,w2],[w137,w138,w3,w4,w2],[w137,w792,w3,w4,w2],[w137,w3,w4,w793,w2,w45],[w137,w3,w131,w793,w2,w45],[w137,w794,w3,w131,w2,w45],[w137,w3,w131,w2,w73,w45],[w137,w795,w3,w131,w2,w45],[w137,w3,w4,w2,w796,w45],[w57,w138,w3,w4,w373,w2],[w797,w138,w3,w4,w373,w2],[w798,w138,w3,w4,w2,w23],[w138,w3,w244,w4,w2,w23],[w246,w138,w3,w4,w2,w23],[w138,w799,w3,w4,w2,w23],[w248,w138,w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_77 : LevelN true s13_T 5 s13_d_5_77 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 49 [1029927084999724811,1987407818944458976,10636132188204478539,6493615213808124336,16098712734730871216,11664068980069676961,799366197753]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_78 : List (List Nat) := [[w138,w3,w249,w4,w2,w23],[w57,w138,w3,w4,w2],[w138,w3,w4,w2,w23,w800],[w797,w138,w3,w4,w2,w23],[w797,w138,w3,w4,w2],[w801,w3,w4,w2,w23,w45],[w48,w3,w116,w2,w23,w45],[w802,w3,w116,w2,w23,w45],[w3,w116,w378,w2,w42,w23],[w803,w3,w116,w2,w42,w23],[w75,w3,w116,w2,w23,w45],[w3,w804,w4,w2,w83,w45],[w333,w3,w4,w2,w83,w45],[w3,w4,w2,w233,w83,w45],[w3,w4,w2,w805,w83,w45],[w3,w700,w4,w2,w83,w45],[w58,w3,w4,w2,w23,w759],[w58,w3,w4,w2,w150,w424],[w58,w3,w4,w254,w150,w23],[w58,w16,w3,w4,w150,w23],[w806,w138,w3,w4,w2,w23],[w138,w3,w54,w4,w2,w23],[w128,w138,w3,w4,w2,w23],[w138,w520,w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_78 : LevelN true s13_T 5 s13_d_5_78 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 46 [12685973704711905759,16112223561986285062,2369011055132015521,12931834795692905912,16083306575072730613,11237817672155218545,4259829426245466815]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_79 : List (List Nat) := [[w212,w138,w3,w4,w2,w23],[w138,w3,w231,w4,w2,w23],[w138,w3,w4,w2,w23,w424],[w368,w138,w3,w4,w2,w23],[w57,w58,w138,w3,w4,w2],[w57,w58,w3,w4,w2],[w797,w58,w138,w3,w4,w2],[w58,w138,w3,w4,w254,w23],[w58,w138,w16,w3,w4,w23],[w807,w58,w3,w4,w2,w23],[w59,w58,w3,w252,w2,w23],[w59,w58,w56,w3,w2,w23],[w808,w58,w3,w4,w2,w23],[w67,w58,w3,w4,w2,w23],[w59,w58,w62,w4,w2,w23],[w59,w58,w253,w4,w2,w23],[w738,w58,w3,w4,w2,w23],[w3,w252,w2,w23,w424,w45],[w3,w252,w268,w2,w23,w45],[w43,w58,w3,w252,w2,w23],[w54,w4,w2,w23,w809,w45],[w810,w54,w4,w2,w23,w45],[w810,w4,w2,w23,w45],[w3,w4,w2,w811,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_79 : LevelN true s13_T 5 s13_d_5_79 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 40 [2159108644235246527,17560062351785346171,6705279336064183069,17584781793714631599,17630218124540218141,16088247780290715547,6565681672669100977,171642397117332]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_80 : List (List Nat) := [[w3,w4,w2,w812,w23,w45],[w813,w58,w3,w4,w2,w23],[w806,w740,w3,w4,w2,w23],[w255,w3,w4,w2,w23,w45],[w43,w413,w3,w54,w4,w2],[w56,w3,w2,w23,w424,w45],[w3,w54,w4,w2,w42,w424],[w3,w814,w4,w2,w23,w45],[w56,w3,w268,w2,w23,w45],[w815,w3,w4,w268,w2,w45],[w3,w54,w4,w268,w2,w42],[w43,w58,w56,w3,w2,w23],[w43,w815,w58,w3,w4,w2],[w56,w3,w2,w42,w23],[w43,w56,w3,w2,w23],[w816,w3,w4,w2,w23,w45],[w13,w54,w4,w2,w42,w23],[w203,w54,w4,w2,w42,w23],[w816,w3,w4,w2,w42,w23],[w43,w13,w54,w4,w2,w23],[w520,w4,w2,w23,w817,w45],[w127,w58,w3,w4,w2,w23],[w520,w770,w4,w2,w23,w45],[w520,w3,w375,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_80 : LevelN true s13_T 5 s13_d_5_80 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 38 [13668952476239955515,17415731174800863457,12805053065146919709,14101248599272707569,1962315991577260976,801563]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_81 : List (List Nat) := [[w818,w520,w4,w2,w23,w45],[w43,w368,w520,w3,w4,w2],[w3,w4,w268,w2,w819,w45],[w520,w4,w2,w820,w23,w45],[w43,w58,w3,w4,w2,w819],[w740,w520,w3,w4,w2,w23],[w62,w4,w2,w23,w424,w45],[w62,w4,w268,w2,w23,w45],[w43,w58,w62,w4,w2,w23],[w253,w4,w2,w23,w424,w45],[w253,w4,w268,w2,w23,w45],[w43,w58,w253,w4,w2,w23],[w821,w58,w3,w4,w2,w23],[w3,w4,w268,w2,w822,w45],[w43,w58,w3,w4,w2,w822],[w3,w4,w2,w424,w52,w45],[w3,w4,w823,w2,w424,w45],[w3,w4,w823,w2,w45],[w413,w58,w3,w4,w283,w2],[w824,w58,w3,w4,w2,w23],[w824,w58,w3,w4,w2,w424],[w824,w58,w3,w4,w2],[w368,w58,w3,w4,w283,w2],[w3,w4,w825,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_81 : LevelN true s13_T 5 s13_d_5_81 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 19 [16110417901601534431,3316539082524381105,1]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_82 : List (List Nat) := [[w826,w3,w4,w2,w42,w23],[w203,w139,w58,w3,w4,w23],[w139,w58,w3,w4,w23,w52],[w3,w4,w827,w23,w52,w45],[w333,w3,w4,w23,w52,w45],[w139,w333,w3,w4,w23,w45],[w333,w3,w828,w2,w23,w45],[w333,w3,w251,w2,w23,w45],[w3,w4,w233,w23,w52,w45],[w139,w3,w4,w233,w23,w45],[w3,w4,w764,w23,w52,w45],[w203,w450,w4,w2,w23,w45],[w203,w761,w4,w2,w23,w45],[w3,w4,w805,w23,w52,w45],[w139,w3,w4,w805,w23,w45],[w3,w4,w714,w23,w52,w45],[w829,w4,w2,w23,w382,w45],[w3,w830,w2,w23,w52,w45],[w3,w4,w2,w23,w52,w831],[w259,w450,w4,w2,w23,w45],[w151,w3,w2,w23,w52,w45],[w3,w4,w2,w832,w42,w23],[w3,w833,w2,w832,w23,w45],[w834,w3,w2,w832,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_82 : LevelN true s13_T 5 s13_d_5_82 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 30 [4195713890958056192,18216146531713168155,2157887165850127389,37062654748]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_83 : List (List Nat) := [[w152,w3,w835,w2,w23,w45],[w836,w451,w4,w2,w23,w45],[w152,w153,w3,w2,w23,w45],[w837,w838,w4,w2,w23,w45],[w239,w3,w839,w2,w23,w45],[w239,w3,w840,w2,w23,w45],[w3,w118,w841,w2,w23,w45],[w842,w3,w118,w2,w23,w45],[w242,w118,w2,w23,w45],[w243,w118,w2,w23,w45],[w427,w4,w2,w843,w23,w45],[w3,w844,w2,w282,w23,w45],[w845,w846,w4,w2,w23,w45],[w847,w3,w2,w282,w23,w45],[w3,w848,w283,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_83 : LevelN true s13_T 5 s13_d_5_83 := levelStep_fast (nl := 320) (nx := s13_x_4) (decHints s13_P 17 [9422057434923581919,16077393091410060730,70961635356701633]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_5 : List (List Nat) := ((((((s13_d_5_0 ++ s13_d_5_1) ++ (s13_d_5_2 ++ (s13_d_5_3 ++ s13_d_5_4))) ++ ((s13_d_5_5 ++ s13_d_5_6) ++ (s13_d_5_7 ++ (s13_d_5_8 ++ s13_d_5_9)))) ++ (((s13_d_5_10 ++ s13_d_5_11) ++ (s13_d_5_12 ++ (s13_d_5_13 ++ s13_d_5_14))) ++ ((s13_d_5_15 ++ (s13_d_5_16 ++ s13_d_5_17)) ++ (s13_d_5_18 ++ (s13_d_5_19 ++ s13_d_5_20))))) ++ ((((s13_d_5_21 ++ s13_d_5_22) ++ (s13_d_5_23 ++ (s13_d_5_24 ++ s13_d_5_25))) ++ ((s13_d_5_26 ++ s13_d_5_27) ++ (s13_d_5_28 ++ (s13_d_5_29 ++ s13_d_5_30)))) ++ (((s13_d_5_31 ++ s13_d_5_32) ++ (s13_d_5_33 ++ (s13_d_5_34 ++ s13_d_5_35))) ++ ((s13_d_5_36 ++ (s13_d_5_37 ++ s13_d_5_38)) ++ (s13_d_5_39 ++ (s13_d_5_40 ++ s13_d_5_41)))))) ++ (((((s13_d_5_42 ++ s13_d_5_43) ++ (s13_d_5_44 ++ (s13_d_5_45 ++ s13_d_5_46))) ++ ((s13_d_5_47 ++ s13_d_5_48) ++ (s13_d_5_49 ++ (s13_d_5_50 ++ s13_d_5_51)))) ++ (((s13_d_5_52 ++ s13_d_5_53) ++ (s13_d_5_54 ++ (s13_d_5_55 ++ s13_d_5_56))) ++ ((s13_d_5_57 ++ (s13_d_5_58 ++ s13_d_5_59)) ++ (s13_d_5_60 ++ (s13_d_5_61 ++ s13_d_5_62))))) ++ ((((s13_d_5_63 ++ s13_d_5_64) ++ (s13_d_5_65 ++ (s13_d_5_66 ++ s13_d_5_67))) ++ ((s13_d_5_68 ++ s13_d_5_69) ++ (s13_d_5_70 ++ (s13_d_5_71 ++ s13_d_5_72)))) ++ (((s13_d_5_73 ++ s13_d_5_74) ++ (s13_d_5_75 ++ (s13_d_5_76 ++ s13_d_5_77))) ++ ((s13_d_5_78 ++ (s13_d_5_79 ++ s13_d_5_80)) ++ (s13_d_5_81 ++ (s13_d_5_82 ++ s13_d_5_83)))))))
set_option maxRecDepth 16384 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_0 s13_l_5_1) (LevelN_append s13_l_5_2 (LevelN_append s13_l_5_3 s13_l_5_4))) (LevelN_append (LevelN_append s13_l_5_5 s13_l_5_6) (LevelN_append s13_l_5_7 (LevelN_append s13_l_5_8 s13_l_5_9)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_10 s13_l_5_11) (LevelN_append s13_l_5_12 (LevelN_append s13_l_5_13 s13_l_5_14))) (LevelN_append (LevelN_append s13_l_5_15 (LevelN_append s13_l_5_16 s13_l_5_17)) (LevelN_append s13_l_5_18 (LevelN_append s13_l_5_19 s13_l_5_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_21 s13_l_5_22) (LevelN_append s13_l_5_23 (LevelN_append s13_l_5_24 s13_l_5_25))) (LevelN_append (LevelN_append s13_l_5_26 s13_l_5_27) (LevelN_append s13_l_5_28 (LevelN_append s13_l_5_29 s13_l_5_30)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_31 s13_l_5_32) (LevelN_append s13_l_5_33 (LevelN_append s13_l_5_34 s13_l_5_35))) (LevelN_append (LevelN_append s13_l_5_36 (LevelN_append s13_l_5_37 s13_l_5_38)) (LevelN_append s13_l_5_39 (LevelN_append s13_l_5_40 s13_l_5_41)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_42 s13_l_5_43) (LevelN_append s13_l_5_44 (LevelN_append s13_l_5_45 s13_l_5_46))) (LevelN_append (LevelN_append s13_l_5_47 s13_l_5_48) (LevelN_append s13_l_5_49 (LevelN_append s13_l_5_50 s13_l_5_51)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_52 s13_l_5_53) (LevelN_append s13_l_5_54 (LevelN_append s13_l_5_55 s13_l_5_56))) (LevelN_append (LevelN_append s13_l_5_57 (LevelN_append s13_l_5_58 s13_l_5_59)) (LevelN_append s13_l_5_60 (LevelN_append s13_l_5_61 s13_l_5_62))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_5_63 s13_l_5_64) (LevelN_append s13_l_5_65 (LevelN_append s13_l_5_66 s13_l_5_67))) (LevelN_append (LevelN_append s13_l_5_68 s13_l_5_69) (LevelN_append s13_l_5_70 (LevelN_append s13_l_5_71 s13_l_5_72)))) (LevelN_append (LevelN_append (LevelN_append s13_l_5_73 s13_l_5_74) (LevelN_append s13_l_5_75 (LevelN_append s13_l_5_76 s13_l_5_77))) (LevelN_append (LevelN_append s13_l_5_78 (LevelN_append s13_l_5_79 s13_l_5_80)) (LevelN_append s13_l_5_81 (LevelN_append s13_l_5_82 s13_l_5_83)))))))
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 2007 = s13_d_5.length := by decide +kernel
def s13_d_6_0 : List (List Nat) := [[w3,w4,w19,w2,w69,w23,w45],[w3,w4,w19,w69,w23,w45],[w3,w4,w2,w69,w23,w39,w45],[w20,w3,w4,w2,w69,w23,w45],[w44,w3,w4,w2,w69,w23,w45],[w44,w3,w4,w69,w23,w45],[w3,w4,w373,w2,w69,w23,w45],[w3,w4,w373,w69,w23,w45],[w3,w4,w2,w69,w23,w45,w136],[w59,w3,w4,w2,w69,w23,w45],[w58,w3,w4,w2,w69,w23,w45],[w58,w3,w4,w69,w23,w45],[w3,w4,w2,w264,w69,w23,w45],[w3,w4,w2,w69,w23,w270,w45],[w265,w3,w4,w2,w69,w23,w45],[w272,w3,w4,w2,w69,w23,w45],[w3,w4,w2,w267,w69,w23,w45],[w3,w4,w2,w267,w23,w45],[w3,w4,w2,w69,w23,w45,w273],[w269,w3,w4,w2,w69,w23,w45],[w276,w3,w4,w2,w69,w23,w45],[w276,w3,w4,w2,w23,w45],[w3,w4,w2,w69,w42,w23,w45],[w3,w4,w2,w69,w23,w45,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 222 [2241809618929983260,12965932669901423856,4579196495137420367,141354762619519740,9863996231265631551,17415904845565944086,18357305214940475667,13745470425015807748,9530093717423386849,5761504032889172405,5700265503355941297,8006105206578635922,17320592684439626166,4898424649107633810,17579641810535511601,7039793834200737265,5371248864781595675,13081148294860043846,10499699394466842353,1006921421292521263,1242352664992426538,1946665209473994387,5734229346602679539,4938775303648054781,3727]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := [[w43,w3,w4,w2,w69,w23,w45],[w263,w3,w4,w2,w69,w23,w45],[w46,w4,w2,w15,w23,w45],[w46,w123,w3,w2,w23,w45],[w123,w3,w2,w23,w45],[w46,w3,w4,w2,w23,w287,w45],[w46,w288,w3,w4,w2,w23,w45],[w849,w3,w4,w2,w23,w45],[w46,w3,w4,w2,w23,w45,w850],[w46,w291,w3,w4,w2,w23,w45],[w291,w3,w4,w2,w23,w45],[w88,w46,w3,w2,w23,w45],[w27,w46,w3,w2,w23,w45],[w46,w3,w76,w2,w23,w45],[w46,w3,w4,w19,w23,w45],[w46,w3,w4,w2,w23,w39,w45],[w44,w46,w3,w4,w2,w23,w45],[w44,w46,w3,w4,w23,w45],[w46,w3,w4,w373,w23,w45],[w46,w3,w4,w2,w23,w45,w136],[w58,w46,w3,w4,w2,w23,w45],[w58,w46,w3,w4,w23,w45],[w46,w3,w4,w2,w42,w23,w45],[w46,w3,w4,w2,w23,w45,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 470 [17624543271696584581,14930826971016321549,5853341414258773498,15351379535042072757,5039728532112236381,12962807831870938891,12733277993473609200,13063685000867721395,9648147513939637584,17346211049263748446,4268034874830162913,830123630893332251,9586815265571281590,12291073877787851446,11039326410124268073,9890102374780574539,12325782293235589301,800344962324220916,3536280386552750630,16558883758019493785,1034320533861729460,11493662005245203723,9870498377576568963,3844566883165927509,2021541546189500851,12276689033869050079,9602931512660181215,16106384710385844447,1005807312901277120,11244909590225149820,820043680168198367,13261799864876600081,8939066646082554752,7635183681785236299,9627477219023757815,804446362523656695,14950691176699715339,12341536099354589325,13455261497806278523,17075319650715962871,4903123001624541087,9275175942569544459,16072796537337105163,809340729766506960,13303418954374807988,2368640467227948429,9346778686595051960,11460266171068168219,4661709540633480689,13267849811472544779,15050803143573893601,9613163063302893751,13194238427898953951,14940864447059637011,10088638]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := [[w43,w46,w3,w4,w2,w23,w45],[w263,w46,w3,w4,w2,w23,w45],[w3,w76,w2,w23,w297,w45],[w44,w3,w4,w2,w297,w45],[w3,w4,w79,w2,w23,w45],[w299,w3,w4,w2,w23,w45],[w3,w4,w373,w2,w23,w297,w45],[w3,w4,w2,w23,w297,w45,w136],[w59,w3,w4,w2,w23,w297,w45],[w58,w3,w4,w2,w23,w297,w45],[w3,w4,w2,w42,w297,w45],[w3,w4,w2,w23,w301,w45],[w551,w3,w2,w23,w45],[w3,w4,w2,w851,w23,w45],[w852,w3,w4,w2,w23,w45],[w734,w3,w4,w2,w39,w45],[w81,w3,w4,w2,w80,w23,w45],[w3,w4,w2,w80,w23,w45],[w81,w308,w3,w4,w2,w23,w45],[w308,w3,w4,w2,w23,w45],[w81,w3,w4,w2,w23,w853,w45],[w81,w854,w3,w4,w2,w23,w45],[w27,w81,w3,w2,w23,w45],[w81,w3,w4,w19,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 403 [850351264799959540,11505586527484974007,13141318999032532471,2200753159378508656,13210605617044453205,9683943442833346033,1360332353856998903,2738717487849741083,7053059026521204774,16071955196889074446,13398466694190863328,17357317480491573640,11482048256139681293,12541949754194398716,5539672837293797700,1004611755871100737,13224851072340270062,1004793783986818545,1459695260791337278,16111480927380252198,16241216784354554096,11408154548027006545,7091403261942301155,4639013280931285634,1204206620991694340,17356592248648656433,216228904689512897,232083140690096355,9539863003969665431,17985777098853380319,17745417357378953077,7596932233583091469,820518496183682628,1006537883573947204,14308808550317099919,9823908339040752405,8006928687240780714,13766927569120244158,790712161150230329]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := [[w81,w3,w4,w2,w23,w39,w45],[w20,w81,w3,w4,w2,w23,w45],[w44,w81,w3,w4,w2,w23,w45],[w81,w3,w4,w2,w23,w136],[w58,w81,w3,w4,w2,w23],[w81,w3,w4,w2,w42,w23],[w43,w81,w3,w4,w2,w23],[w314,w4,w2,w15,w23,w45],[w88,w0,w2,w15,w23,w45],[w27,w0,w2,w15,w23,w45],[w0,w76,w2,w15,w23,w45],[w0,w4,w19,w2,w15,w23,w45],[w0,w4,w2,w15,w23,w39,w45],[w20,w0,w4,w2,w15,w23,w45],[w44,w0,w4,w2,w15,w23,w45],[w0,w4,w373,w2,w15,w23,w45],[w0,w4,w2,w15,w23,w45,w136],[w59,w0,w4,w2,w15,w23,w45],[w58,w0,w4,w2,w15,w23,w45],[w0,w4,w2,w356,w15,w23,w45],[w133,w0,w4,w2,w15,w23,w45],[w0,w4,w2,w125,w15,w23,w45],[w313,w0,w4,w2,w15,w23,w45],[w0,w4,w2,w15,w42,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelN true s13_T 6 s13_d_6_3 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 281 [1004611892524480351,10448384057172520943,16082637801807018284,12803506333241913857,1373024365653786800,134994930386636399,1038409757919933124,12747813652356695657,17418027917443461120,10849480883349053197,10569696897944618646,7841547368554950831,10576705784453540998,17371315972312642633,2689123927823802121,12877234878182188581,16511651506801501778,16080994861154194849,2158722533922069249,16131926793502568384,17488975652972576513,3110613308205823306,3100716604056989925,16513328871193502251,5815747119309566641,17659141258943737643,17401781602882011165,3122727319195316509,8290549348451021919,12762628090890518508,16085779620368479531,6426881970838138385,2440934633986403115,10384723175713493680,2440708082723672754,1]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := [[w0,w4,w2,w15,w23,w45,w266],[w43,w0,w4,w2,w15,w23,w45],[w263,w0,w4,w2,w15,w23,w45],[w0,w3,w2,w23,w315,w45],[w0,w3,w2,w316,w23,w45],[w88,w0,w3,w19,w2,w23,w45],[w88,w0,w3,w2,w23,w39,w45],[w20,w88,w0,w3,w2,w23,w45],[w88,w44,w0,w3,w2,w23,w45],[w88,w0,w3,w2,w23,w45,w136],[w59,w88,w0,w3,w2,w23,w45],[w88,w0,w3,w2,w23,w45,w266],[w43,w88,w0,w3,w2,w23,w45],[w0,w3,w2,w73,w23,w45],[w0,w3,w2,w23,w94,w45],[w27,w0,w3,w19,w2,w23,w45],[w27,w44,w0,w3,w2,w23,w45],[w27,w0,w3,w2,w23,w45,w136],[w59,w27,w0,w3,w2,w23,w45],[w43,w27,w0,w3,w2,w23,w45],[w0,w47,w2,w23,w45],[w0,w3,w2,w61,w23,w45],[w0,w3,w2,w23,w74,w45],[w0,w3,w76,w19,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelN true s13_T 6 s13_d_6_4 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 281 [2440717171997668651,13292465240466922995,8226441406367791236,2157707395542460335,16107206593018885986,13136905704341109505,17569996849391634289,1134940060028282785,4247089857305727665,11482527443659399050,12834684616672786354,18240105990647001311,17887157586230586144,5778645602734694941,12745089024104336443,9809717335104097935,3133361977372565291,11651295439197278706,12627677050535260602,1964446790680980420,8878995626129699295,12623888078340153141,6882962439399333721,9184387216212092664,6377023427279552390,1005117615459327859,3327370534049932620,2161501183818985957,12804775741308919556,12916850651763580401,2157479703579483009,4674463702202834756,8582483786446560036,7786152527622786986,17807888295448928136,12253856669207558037,16103761716241625255,747469178202668593]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5 : List (List Nat) := [[w0,w3,w76,w2,w23,w39,w45],[w20,w0,w3,w76,w2,w23,w45],[w44,w0,w3,w76,w2,w23,w45],[w0,w3,w76,w2,w42,w23],[w43,w0,w3,w76,w2,w23],[w3,w4,w19,w2,w100,w23,w45],[w3,w4,w2,w100,w23,w45],[w0,w4,w19,w2,w310,w23,w45],[w0,w4,w2,w310,w23,w45],[w855,w0,w3,w19,w2,w23,w45],[w44,w0,w3,w4,w19,w2,w45],[w0,w3,w4,w19,w2,w39,w45],[w0,w3,w4,w19,w2,w42,w45],[w263,w0,w3,w4,w19,w2,w45],[w89,w3,w4,w2,w23,w45],[w43,w0,w3,w4,w2,w39,w45],[w324,w3,w4,w2,w23,w45],[w0,w235,w4,w2,w23,w45],[w0,w3,w4,w2,w23,w53],[w0,w3,w4,w2,w23,w120],[w20,w44,w0,w3,w4,w2,w45],[w20,w0,w3,w4,w2,w42,w45],[w44,w97,w3,w4,w2,w23,w45],[w97,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_5 : LevelN true s13_T 6 s13_d_6_5 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 383 [6883610407642789232,10322777367265853883,2160794353448000300,17924571743010026773,13221019938073993142,16265243593690254913,16076650120873041778,1998526339324424769,8194996731049889563,14035417372054385079,1953285895000235504,12397830072497876087,17561139417502661495,6878980802659540826,3038268591942576123,17732382410946880162,17961643281191232797,12957053182418056477,17488376938460029538,3115824819208048397,4407628976724786475,3914154789532064506,17311616317421646879,16120631337304125529,8260211301226068049,1253746042995859370,8769935501457704086,14203773677861304495,3036177527454353395,8738274178431857322,2846083509860294430,13215297032124304142,14118986296079857522,8269808238517597711,10528843499602656014,1041105990469495927,8148994261391554331,8150936642712089017,2160706863244621788,2157432299893682661,12614615473645416949,2495867967036685164,1252605556400225066,2880820216539080246,16112462995675642795,504145]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_6 : List (List Nat) := [[w44,w0,w3,w115,w2,w23,w45],[w44,w0,w3,w4,w2,w45,w266],[w43,w44,w0,w3,w4,w2,w45],[w3,w4,w2,w327,w23,w45],[w0,w4,w2,w752,w23,w45],[w0,w3,w4,w2,w195,w45],[w137,w0,w3,w4,w2,w23,w45],[w137,w0,w3,w4,w2,w45],[w0,w3,w4,w373,w2,w23,w136],[w93,w3,w4,w2,w23,w45],[w0,w3,w4,w2,w42,w23,w136],[w0,w3,w4,w2,w83,w23,w45],[w0,w3,w4,w2,w83,w45],[w117,w0,w3,w4,w2,w45],[w322,w3,w4,w2,w23,w45],[w0,w303,w4,w2,w23,w45],[w0,w3,w4,w2,w150,w23,w45],[w59,w58,w0,w3,w4,w2,w23],[w317,w3,w4,w2,w23,w45],[w0,w3,w4,w268,w2,w23,w45],[w43,w58,w0,w3,w4,w2,w23],[w3,w4,w2,w23,w329,w45],[w0,w4,w2,w23,w202,w45],[w0,w3,w4,w2,w23,w52,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_6 : LevelN true s13_T 6 s13_d_6_6 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 439 [16131047512852387827,12618751719598141920,549197207322882494,1991332287239156143,1238970804467950619,11034576309960926867,3110625022417482383,1946945608161388059,17415674364861421323,18083766386453613879,1005179087586560611,3990716149456378718,800263368984984603,14919047997214191387,2157704384757694623,17415629826353298593,11838305291308062237,1398890376083579451,13479800605189097009,3750930187566714365,2157701077817373151,17585605516210416806,3705444205554542109,7079691549055443167,4268105519739703178,2158135776725913548,3227970755933490390,5184687388042265055,2440811346340732876,1662605408409190652,18162758895032055015,7706697894287649929,11838400795858926607,4927801355496270498,3166806481863708150,3154473230692133659,17491489330989539908,1665758106760242189,3166522613465931574,3036848888155415796,3910358823216487330,2157472422191076113,16077318278917897185,16097821526520193649,17602070622363387344,15050755011322521373,17343891829667570342,5062533485170461564,3714640603672307222,2495763588565275179,17415900734697878202,12611893010830943209,14055846060754]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_7 : List (List Nat) := [[w139,w0,w3,w4,w2,w23,w45],[w326,w3,w4,w2,w23,w45],[w0,w3,w4,w279,w2,w23,w45],[w152,w0,w3,w4,w2,w23,w45],[w92,w3,w4,w2,w23,w45],[w0,w3,w4,w2,w282,w23,w45],[w0,w3,w4,w283,w2,w23,w45],[w0,w3,w4,w2,w145,w23,w45],[w0,w3,w4,w286,w2,w23,w45],[w3,w856,w4,w2,w23,w45],[w857,w3,w4,w2,w23,w39,w45],[w44,w857,w3,w4,w2,w23,w45],[w3,w4,w2,w858,w23,w45],[w859,w3,w4,w19,w2,w23,w45],[w859,w3,w4,w2,w23,w39,w45],[w20,w859,w3,w4,w2,w23,w45],[w859,w44,w3,w4,w2,w23,w45],[w3,w4,w2,w860,w23,w45],[w3,w861,w4,w2,w23,w45],[w3,w4,w2,w862,w23,w45],[w3,w4,w863,w2,w23,w45],[w3,w4,w2,w23,w864,w45],[w3,w4,w2,w50,w23,w45],[w3,w344,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_7 : LevelN true s13_T 6 s13_d_6_7 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 418 [826593213953809910,12874148959051714331,7354766038040780272,17759693886475630148,7064857048566372125,16787855765304550287,4947082117487852166,17973596885778836522,4279622745312704285,16097287792280854331,17492201402188820529,2160691940191651101,11309015527866707014,5508429463184789727,2159065019226522079,16096440911901275863,461050305748444193,17321459239067187190,1019544741438290445,9809456897454344872,17894164413837709497,10740513426001765089,1241088405698816168,5922676609144566307,3553993332860213330,9948031985972957061,6936674897972376106,365163379406463586,2748917745398087748,12759304299501613288,16312716543506321841,4940823802680085120,9287093555202928921,10644551544857070215,1045506244637447252,3396366105979028751,10327955922551943923,2488986522798679024,13006922975445070099,2448]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_8 : List (List Nat) := [[w102,w3,w4,w19,w2,w23,w45],[w102,w3,w4,w2,w23,w39,w45],[w20,w102,w3,w4,w2,w23,w45],[w44,w102,w3,w4,w2,w23,w45],[w102,w3,w4,w2,w42,w23],[w43,w102,w3,w4,w2,w23],[w348,w18,w2,w15,w23,w45],[w348,w4,w19,w2,w15,w23,w45],[w348,w4,w2,w15,w23,w39,w45],[w20,w348,w4,w2,w15,w23,w45],[w44,w348,w4,w2,w15,w23,w45],[w348,w4,w373,w2,w15,w23,w45],[w58,w348,w4,w2,w15,w23,w45],[w348,w4,w2,w15,w42,w23,w45],[w263,w348,w4,w2,w15,w23,w45],[w348,w3,w18,w19,w2,w23,w45],[w348,w3,w18,w2,w23,w39,w45],[w20,w348,w3,w18,w2,w23,w45],[w44,w348,w3,w18,w2,w23,w45],[w348,w3,w18,w2,w23,w45,w136],[w59,w348,w3,w18,w2,w23,w45],[w348,w3,w18,w2,w23,w45,w266],[w43,w348,w3,w18,w2,w23,w45],[w865,w3,w4,w19,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_8 : LevelN true s13_T 6 s13_d_6_8 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 173 [16083195805136206834,17692252456481920129,12833431408545990685,13267027146703581075,17418160380880979235,4547387786685143304,13395391252555479445,4279530981200335587,9808260129378482961,18171829172691166399,3409916369260705781,8124355048571228860,16072015523576176479,2673200806149289776,10511163567854367413,17895532322472954994,1961632051530922946,6402847271626432284,9608744216228224269,16106377485221807403,21682226833]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_9 : List (List Nat) := [[w348,w4,w19,w2,w310,w23,w45],[w44,w348,w3,w4,w19,w2,w45],[w348,w3,w4,w19,w2,w39,w45],[w348,w3,w4,w19,w2,w42,w45],[w263,w348,w3,w4,w19,w2,w45],[w43,w348,w3,w4,w2,w39,w45],[w348,w3,w4,w2,w23,w53],[w348,w3,w4,w2,w23,w120],[w20,w44,w348,w3,w4,w2,w45],[w20,w348,w3,w4,w2,w42,w45],[w44,w325,w3,w4,w2,w23,w45],[w44,w348,w3,w115,w2,w23,w45],[w44,w348,w3,w4,w2,w45,w266],[w43,w44,w348,w3,w4,w2,w45],[w348,w3,w4,w2,w195,w45],[w137,w348,w3,w4,w2,w23,w45],[w137,w348,w3,w4,w2,w45],[w348,w3,w4,w373,w2,w23,w136],[w348,w3,w4,w2,w42,w23,w136],[w348,w3,w4,w2,w83,w23,w45],[w348,w3,w4,w2,w83,w45],[w117,w348,w3,w4,w2,w45],[w348,w3,w4,w2,w150,w23,w45],[w59,w58,w348,w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_9 : LevelN true s13_T 6 s13_d_6_9 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 217 [5827389383811687218,2159123331719060476,17345397872270630809,4916647761991685389,16128812980793457467,8339138048994014097,1256699724576529166,9358214432298834839,16116445682838126031,8878982252746488209,13218148407857592963,1256699731290033009,1006641440173392023,1980520206000659445,13021227825421843507,13330813989983138225,1980485552586605745,16120949265220624252,1095822934225829009,1097695295692747704,4878308246399546296,1097612718408590260,12891297850474438136,436272677789842291,1005341649011426363,10511210569419316998,1004690702960299516,37]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_10 : List (List Nat) := [[w348,w3,w4,w268,w2,w23,w45],[w43,w58,w348,w3,w4,w2,w23],[w348,w3,w4,w2,w23,w52,w45],[w139,w348,w3,w4,w2,w23,w45],[w348,w3,w4,w279,w2,w23,w45],[w152,w348,w3,w4,w2,w23,w45],[w348,w3,w4,w2,w282,w23,w45],[w348,w3,w4,w283,w2,w23,w45],[w348,w3,w4,w2,w145,w23,w45],[w348,w3,w4,w286,w2,w23,w45],[w3,w155,w4,w2,w23,w45],[w12,w3,w4,w2,w23,w39,w45],[w44,w12,w3,w4,w2,w23,w45],[w58,w12,w3,w4,w2,w23,w45],[w12,w3,w4,w2,w42,w23,w45],[w263,w12,w3,w4,w2,w23,w45],[w3,w4,w19,w2,w40,w45],[w3,w4,w351,w2,w23,w45],[w3,w4,w373,w2,w23,w40,w45],[w3,w4,w2,w23,w40,w45,w136],[w59,w3,w4,w2,w23,w40,w45],[w58,w3,w4,w2,w23,w40,w45],[w43,w3,w4,w2,w40,w45],[w3,w4,w2,w23,w350,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_10 : LevelN true s13_T 6 s13_d_6_10 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 261 [5921438615618671186,2689277520693570898,12925576169797842786,16096440482404836641,1049612089274365280,13124937553569719591,2677293575019018883,4929377262687643173,2266358496845041974,14689583061299477178,2749802870175020827,17368995446367416848,2748918234419891017,5266503614920697870,2420613404991099284,1783225294515990704,16074548432018317791,1630830011441964449,16073894141833486815,813446076041566625,3564419180530016011,2748900125678892191,10513967753823160827,10691937575592997043,14782742]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_11 : List (List Nat) := [[w866,w3,w2,w23,w45],[w550,w3,w4,w2,w23,w45],[w20,w867,w3,w4,w2,w45],[w104,w200,w3,w4,w2,w23,w45],[w200,w3,w4,w2,w23,w45],[w104,w3,w4,w2,w23,w868,w45],[w104,w869,w3,w4,w2,w23,w45],[w104,w3,w4,w19,w2,w23,w45],[w104,w3,w4,w2,w23,w39,w45],[w20,w104,w3,w4,w2,w23,w45],[w44,w104,w3,w4,w2,w23,w45],[w104,w3,w4,w373,w2,w23],[w59,w104,w3,w4,w2,w23],[w104,w3,w4,w2,w42,w23],[w43,w104,w3,w4,w2,w23],[w106,w4,w2,w15,w23,w45],[w106,w4,w2,w23,w45],[w14,w4,w2,w15,w23,w39,w45],[w14,w4,w15,w23,w39,w45],[w20,w14,w4,w15,w23,w45],[w44,w14,w4,w2,w15,w23,w45],[w14,w4,w2,w15,w23,w45,w136],[w58,w14,w4,w2,w15,w23,w45],[w14,w4,w2,w356,w15,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_11 : LevelN true s13_T 6 s13_d_6_11 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 323 [4171774181662163429,9991343689176309790,14392625467561506,3678066519806731019,9674973397228192529,12837022980147128490,14308799034187444912,4159670133562184469,15716982953775062803,11430662847098721055,2157559268889395788,17517115905979761658,6442796485230347931,12876318739203165077,4259825502427442608,1267224630039122404,11664200686661888361,15450958367563587069,883999699584683609,11240599699534201868,16518752297872506709,2159390119480391265,17486102906017804939,2192322690735586077,18424753751462883807,16081261293610142749,2157428615986148289,8943569102755007324,13970056221668007691,6637739335426514426,2159956343366992351,16139808144600570731,16077039164376637649,16193168242740699857,16071952318612944048,16092999600480056273,17852796053325723345,18001414758147783965,10024441857154198813,4229820598]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_12 : List (List Nat) := [[w133,w14,w4,w2,w15,w23,w45],[w14,w4,w2,w125,w15,w23,w45],[w313,w14,w4,w2,w15,w23,w45],[w14,w4,w2,w15,w42,w23,w45],[w14,w4,w2,w15,w23,w45,w266],[w43,w14,w4,w2,w15,w23,w45],[w263,w14,w4,w2,w15,w23,w45],[w14,w4,w2,w310,w23,w45],[w870,w14,w3,w4,w2,w23,w45],[w14,w3,w4,w19,w23,w39,w45],[w14,w3,w4,w19,w39,w45],[w58,w14,w3,w4,w19,w23,w45],[w14,w3,w4,w19,w2,w42,w45],[w263,w14,w3,w4,w19,w2,w45],[w365,w3,w4,w2,w23,w39,w45],[w365,w3,w4,w2,w23,w45],[w44,w14,w3,w4,w23,w39,w45],[w14,w3,w4,w23,w39,w45,w136],[w59,w14,w3,w4,w23,w39,w45],[w14,w3,w4,w2,w39,w45,w266],[w43,w14,w3,w4,w2,w39,w45],[w14,w3,w4,w2,w23,w184,w45],[w368,w14,w3,w4,w2,w23,w45],[w14,w235,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_12 : LevelN true s13_T 6 s13_d_6_12 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 164 [2160832680111765003,12817151209602408347,2157432930607832571,2160252138777604669,16072817060112097053,17497012026360246753,12836016178621041693,7111391215035822880,16275739720986523170,2158035520181407843,6781841257227291470,16072118876436893195,2160005846579148769,16275739939758481294,18216394046996094458,16005213679786118685,2158947026836447711,5586190186563362796,2765516423816933610,12734418061744163170,16096060720609697264,3599172088015024881,17428753665144189407,17794248854126534128,17497012223928704797,15555960202339944098,2357882754955079858,438374116107]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_13 : List (List Nat) := [[w14,w3,w4,w2,w23,w53],[w14,w3,w4,w2,w23,w120,w45],[w14,w3,w4,w2,w23,w120],[w20,w44,w14,w3,w4,w23,w45],[w20,w14,w3,w4,w23,w45,w136],[w20,w14,w3,w4,w2,w42,w45],[w20,w263,w14,w3,w4,w2,w45],[w44,w3,w121,w4,w2,w23,w45],[w3,w121,w4,w2,w23,w45],[w44,w14,w3,w115,w2,w23,w45],[w14,w3,w115,w2,w23,w45],[w413,w14,w3,w4,w2,w23,w45],[w14,w3,w4,w2,w180,w23,w45],[w44,w14,w3,w4,w373,w23,w45],[w44,w58,w14,w3,w4,w23,w45],[w44,w14,w3,w4,w2,w45,w266],[w43,w44,w14,w3,w4,w2,w45],[w14,w4,w2,w752,w23,w45],[w14,w3,w4,w2,w23,w195,w45],[w14,w3,w4,w2,w195,w45],[w137,w14,w3,w4,w2,w23,w45],[w137,w14,w3,w4,w2,w45],[w366,w3,w4,w2,w23,w45],[w14,w3,w116,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_13 : LevelN true s13_T 6 s13_d_6_13 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 299 [49738295864069899,13025607146932330763,14177525917135462579,13010630561751251812,49738295864574128,854717157594824721,3810571999293501214,15850948712624820335,4463594225075614063,17230195832120810992,17849538964122553359,6709785524200800029,5271008583013279915,17294630757586402196,16082404786793549869,12878178135949664241,2157982540964788018,16093089913207749485,3310349176040248578,10445539542633144064,207007450564461279,216980970603945458,802251011752065471,206991173112719762,832333649619579064,11025620102099454839,3413779034427414784,206978915038617786,3311179199145295675,8938466781244208064,52085013823048459,3317882075116800782,3536280386552751174,3395148660049142854,958387308639337919,2157271687437334541,17306754699553148186,3310903121351224077,19457]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_14 : List (List Nat) := [[w14,w3,w4,w2,w42,w23,w136],[w14,w3,w4,w2,w83,w23,w45],[w14,w3,w4,w2,w83,w45],[w117,w14,w3,w4,w2,w23,w45],[w117,w14,w3,w4,w2,w45],[w14,w303,w4,w2,w23,w45],[w14,w3,w4,w2,w23,w429,w45],[w14,w3,w4,w2,w150,w23,w45],[w59,w58,w14,w3,w4,w23],[w58,w3,w380,w4,w2,w23,w45],[w3,w380,w4,w2,w23,w45],[w14,w3,w4,w2,w23,w424,w45],[w14,w3,w4,w268,w2,w23,w45],[w58,w14,w3,w4,w2,w42,w23],[w43,w58,w14,w3,w4,w2,w23],[w3,w4,w2,w42,w23,w369,w45],[w3,w4,w2,w23,w369,w45],[w14,w4,w2,w42,w23,w202,w45],[w14,w4,w2,w23,w202,w45],[w14,w3,w4,w2,w23,w52,w45],[w14,w3,w4,w42,w23,w52,w45],[w14,w3,w4,w23,w52,w45],[w139,w14,w3,w4,w42,w23,w45],[w139,w14,w3,w4,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_14 : LevelN true s13_T 6 s13_d_6_14 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 278 [1359817712183673567,4379960865070374753,1066252448770764130,1359862459469355867,15122871272491203778,17874729957653200073,453821323925446528,1157727328215763809,17830010474216682688,13025619650564261389,801838353970175475,17754386779850351147,5849601997024218909,13119793903813129270,3310392811482852848,6968398272587840353,12948520059018091275,3910365456819061691,9308360646542631697,10331461019365671227,828994330161967969,11105300196540669707,2748907044960480752,3665681589366401192,1612651456570352690,3128333642584946995,16072829831388275243,2512394926091533074,10609582360415313398,3255270900145656543,2998573676643949339,2158370870989296351,16110276176588189679,12835455811318774290,12734265818781643232,144]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_15 : List (List Nat) := [[w263,w14,w3,w4,w2,w42,w23],[w14,w3,w4,w2,w42,w23,w266],[w383,w3,w4,w2,w23,w45],[w14,w3,w4,w279,w23,w45],[w152,w14,w3,w4,w2,w23,w45],[w152,w14,w3,w4,w23,w45],[w367,w3,w4,w2,w23,w45],[w14,w3,w118,w2,w23,w45],[w14,w3,w4,w2,w282,w23,w45],[w43,w263,w14,w3,w4,w2,w23],[w14,w3,w4,w2,w145,w23,w45],[w123,w4,w2,w15,w23,w45],[w123,w2,w15,w23,w45],[w12,w4,w2,w15,w23,w39,w45],[w44,w12,w4,w2,w15,w23,w45],[w58,w12,w4,w2,w15,w23,w45],[w12,w4,w2,w15,w42,w23,w45],[w263,w12,w4,w2,w15,w23,w45],[w3,w4,w2,w15,w23,w191,w45],[w28,w3,w4,w2,w15,w23,w45],[w206,w3,w4,w2,w15,w23,w45],[w3,w18,w4,w15,w23,w39,w45],[w20,w3,w18,w4,w15,w23,w45],[w3,w18,w4,w2,w356,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_15 : LevelN true s13_T 6 s13_d_6_15 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 240 [16069456993967883792,7080829226995441954,814290812354717201,797430844915938191,5497781387533529668,1121662542368280379,5065426077279655801,5059340238783686756,15696089030500236132,12931860598196231049,3142683636763046977,1158038571087510331,13904074597493563185,13052879962970908242,12876606258839628626,12877113723720967504,12980182314613256883,2512739465316937200,3311187750192897574,17713184110914232194,2157596053786188829,17457960822874759037,2512769208360604205,17663774333319062810,13171149043179696685,4419652111962194681,16091734968312487691,54656676502583842]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_16 : List (List Nat) := [[w3,w4,w2,w15,w23,w315,w45],[w3,w4,w2,w871,w15,w23,w45],[w3,w4,w2,w316,w15,w23,w45],[w88,w3,w4,w15,w23,w39,w45],[w20,w88,w3,w4,w15,w23,w45],[w88,w3,w4,w2,w356,w23,w45],[w3,w4,w2,w15,w23,w386,w45],[w387,w3,w4,w2,w15,w23,w45],[w388,w3,w4,w2,w15,w23,w45],[w3,w389,w4,w2,w356,w23,w45],[w133,w3,w389,w4,w2,w23,w45],[w313,w3,w389,w4,w2,w23,w45],[w388,w3,w4,w2,w23,w45],[w3,w389,w4,w19,w2,w23,w45],[w3,w389,w4,w2,w23,w39,w45],[w20,w3,w389,w4,w2,w23,w45],[w44,w3,w389,w4,w2,w23,w45],[w3,w389,w4,w2,w23,w45,w136],[w59,w3,w389,w4,w2,w23,w45],[w3,w389,w4,w2,w23,w45,w266],[w43,w3,w389,w4,w2,w23,w45],[w3,w4,w2,w15,w630,w23,w45],[w32,w3,w4,w2,w15,w23,w45],[w872,w3,w4,w2,w15,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_16 : LevelN true s13_T 6 s13_d_6_16 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 196 [2512816902440092127,13308169823198598077,6629825693837206932,12642927799319798495,2801852449192892259,6463336348381029087,5929659625182024234,4549444457574116857,12840571250888747909,5213098274523897617,11721227308431913695,10441767844811352539,1550807251373208287,4840798234103797686,11269224868103812635,9622596338780360536,9452479853647230024,2759875560601847172,8287229193544214054,9]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_17 : List (List Nat) := [[w3,w4,w2,w73,w15,w23,w45],[w3,w4,w73,w15,w23,w45],[w3,w4,w25,w2,w15,w23,w45],[w3,w4,w25,w15,w23,w45],[w3,w4,w2,w873,w23,w45],[w3,w4,w2,w15,w23,w94,w45],[w27,w3,w4,w2,w356,w45],[w3,w4,w2,w15,w61,w23,w45],[w556,w3,w4,w2,w15,w23,w45],[w874,w3,w4,w2,w23,w45],[w3,w4,w2,w15,w23,w74,w45],[w875,w3,w4,w2,w15,w23,w45],[w3,w76,w4,w2,w125,w23],[w3,w76,w4,w2,w15,w42,w23],[w43,w3,w76,w4,w2,w15,w23],[w3,w4,w2,w124,w15,w23,w45],[w3,w4,w124,w15,w23,w45],[w3,w4,w503,w2,w15,w23,w45],[w3,w4,w503,w15,w23,w45],[w3,w4,w2,w876,w23,w45],[w3,w4,w2,w15,w23,w399,w45],[w3,w4,w2,w15,w504,w23,w45],[w401,w3,w4,w2,w125,w23],[w401,w3,w4,w2,w15,w42,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_17 : LevelN true s13_T 6 s13_d_6_17 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 322 [8659090516379304415,134873977889710630,4968001137348358847,3103743300447470264,7362026329697595825,11758328183123348235,11756125719591850283,5272204852917513123,12911242411451395988,228323867149609218,571961182224704176,14064163715724720166,7387216506995806043,15056293017338188088,3312259064224504619,3126150028007183059,3310747176929276639,14064164088455045652,16081120835794018985,12267311270046032,3310270750982869471,4276998264680968228,3311907566307970107,9287186164378416196,17600828390500492872,7111954633882031149,196104163971608758,13441699396914951232,192004490948658098,16078787883887104513,12989190124090894146,47898455308481202,8107655739309638367]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_18 : List (List Nat) := [[w20,w3,w4,w19,w15,w23,w45],[w20,w3,w4,w2,w15,w23,w45],[w402,w3,w4,w19,w2,w23,w45],[w402,w3,w4,w2,w15,w23,w45],[w402,w3,w4,w2,w23,w45],[w44,w3,w4,w19,w2,w15,w45],[w44,w3,w4,w2,w15,w23,w45],[w3,w4,w877,w2,w15,w23,w45],[w870,w3,w4,w2,w15,w23,w45],[w3,w4,w19,w2,w15,w39,w45],[w3,w4,w19,w15,w23,w39,w45],[w3,w4,w19,w2,w125,w23,w45],[w128,w3,w4,w19,w2,w23,w45],[w3,w4,w19,w2,w15,w42,w45],[w263,w3,w4,w19,w2,w15,w45],[w722,w4,w2,w15,w23,w39,w45],[w441,w4,w2,w15,w23,w39,w45],[w20,w3,w4,w2,w15,w39,w45],[w44,w3,w4,w15,w23,w39,w45],[w3,w4,w373,w15,w23,w39,w45],[w58,w3,w4,w15,w23,w39,w45],[w3,w4,w2,w356,w15,w39,w45],[w3,w4,w2,w356,w39,w45],[w133,w3,w4,w2,w15,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_18 : LevelN true s13_T 6 s13_d_6_18 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 149 [4818594364755523782,7356817484388807018,860453375569175137,4818750643705667339,13070189585904184828,11326522473831604834,17317149482150826020,13349710744318566209,3311362745969315731,17677436975599074244,16096167000238183469,16097992700902094418,1396561384156739666,698070392809795059,3441277628260081723,16078486136416244767,3544661849195543586,7133755501911932942,248545965658847]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_19 : List (List Nat) := [[w3,w4,w2,w486,w23,w39,w45],[w3,w4,w2,w125,w23,w39,w45],[w128,w3,w4,w2,w23,w39,w45],[w3,w4,w2,w15,w39,w45,w266],[w43,w3,w4,w2,w15,w39,w45],[w3,w4,w2,w15,w23,w184,w45],[w368,w3,w4,w2,w15,w23,w45],[w3,w4,w19,w2,w15,w23,w45],[w20,w3,w4,w2,w129,w23,w45],[w3,w4,w2,w129,w15,w23,w45],[w3,w4,w2,w129,w23,w45],[w3,w4,w2,w15,w23,w39,w45],[w878,w3,w4,w2,w15,w23,w45],[w20,w3,w4,w2,w15,w23,w53],[w3,w4,w2,w15,w23,w53],[w20,w3,w4,w2,w15,w23,w120],[w3,w4,w2,w15,w23,w120,w45],[w3,w4,w2,w15,w23,w120],[w20,w44,w3,w4,w2,w15,w45],[w20,w44,w3,w4,w15,w23,w45],[w20,w3,w4,w373,w15,w23,w45],[w20,w58,w3,w4,w15,w23,w45],[w20,w3,w4,w2,w125,w23,w45],[w20,w128,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_19 : LevelN true s13_T 6 s13_d_6_19 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 206 [13786326626468962611,13397068840192135059,7124429984128376307,6209886943958085394,888017461414617823,2679518833806479039,17838584128732537446,832058415275537965,4406251114303687702,3312273699367331901,2765973429749473174,11229213282908738633,5980326065751855910,8356520228299863871,16191479371187453707,4283969169721111472,7124559567932231483,16407813765896319935,657605858188209648,854830836876435344,15914720214467349468,5971650453959147792,1526156648871505392,11974494934665453340,7946952988848863,3312744508740039391,3313276670125989703,119]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_20 : List (List Nat) := [[w20,w3,w4,w2,w15,w42,w45],[w20,w263,w3,w4,w2,w15,w45],[w44,w409,w4,w2,w15,w23,w45],[w44,w411,w4,w2,w15,w23,w45],[w44,w3,w410,w2,w15,w23,w45],[w44,w3,w115,w2,w15,w23,w45],[w3,w115,w2,w15,w23,w45],[w44,w3,w4,w2,w412,w23,w45],[w413,w3,w4,w2,w15,w23,w45],[w3,w4,w2,w180,w15,w23,w45],[w44,w3,w4,w2,w356,w15,w45],[w133,w44,w3,w4,w2,w15,w45],[w133,w44,w3,w4,w2,w45],[w44,w3,w4,w2,w125,w23,w45],[w128,w44,w3,w4,w2,w23,w45],[w44,w3,w4,w2,w15,w45,w266],[w43,w44,w3,w4,w2,w15,w45],[w404,w3,w4,w373,w2,w23,w45],[w404,w3,w4,w2,w15,w23,w45],[w404,w3,w4,w2,w23,w45],[w3,w4,w373,w2,w15,w195,w45],[w3,w4,w2,w15,w23,w195,w45],[w3,w4,w2,w15,w195,w45],[w137,w3,w4,w373,w2,w15,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_20 : LevelN true s13_T 6 s13_d_6_20 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 229 [15122871383777632991,16085581533271240179,320564045804715362,16091978445672099318,3123372644547279218,16094021046217429877,8277398905175882066,13276096499188556475,3312770119368387458,4355789473413540631,1378566776780685339,11345375834897823074,12829039198091800610,2462113791705424482,8223871991858867697,16073847545305443831,7041748414956961138,1303842614247396155,3310852571091710258,3392198838654787413,3310242680495681021,16102671004444083752,5236145145009956994,15059692200995664998,10027033648519121675,1228690397836378847,15040008790356398592,17931318429247135928,16092198199360591917,2821584770]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_21 : List (List Nat) := [[w137,w3,w4,w2,w15,w23,w45],[w137,w3,w4,w2,w15,w45],[w58,w3,w4,w373,w2,w15,w23],[w58,w3,w4,w2,w15,w23,w45],[w3,w4,w373,w2,w15,w23,w136],[w3,w4,w373,w2,w23,w416,w45],[w133,w3,w4,w373,w2,w23,w45],[w3,w116,w2,w15,w23,w45],[w133,w3,w4,w2,w23,w45,w136],[w3,w4,w2,w125,w23,w136],[w3,w4,w2,w15,w42,w23,w136],[w3,w4,w2,w15,w83,w23,w45],[w3,w4,w2,w15,w83,w45],[w117,w3,w4,w2,w15,w23,w45],[w117,w3,w4,w2,w15,w45],[w3,w4,w373,w2,w15,w23,w45],[w3,w4,w2,w422,w23,w45],[w3,w4,w2,w15,w23,w429,w45],[w3,w4,w2,w15,w150,w23,w45],[w59,w58,w3,w4,w2,w15,w23],[w59,w133,w3,w4,w2,w23,w45],[w58,w54,w4,w2,w15,w23,w45],[w58,w520,w4,w2,w15,w23,w45],[w3,w4,w2,w15,w23,w424,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_21 : LevelN true s13_T 6 s13_d_6_21 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 268 [3314138199734007138,9430323777049981877,1814370738513653246,17580912928561517279,8942211494999701805,5412056249469205515,3311433114588039963,9430405875728648616,5273144193217488426,2263390864176157407,13655722319733993247,9419311793045369058,12720749142845623595,17488676596417950642,17744667613838682413,18271912347148732717,11037746210573248813,16077352593516673835,10583436078297104274,17964175975153590026,4508911622288057100,2178507596732019839,4265960829359471183,153469026544362207,1211274317011161147,17560580235000524816,4284668029355928861,4269591526184304887,4268518497353218884,7234092341611858699,172864192504848187,16083016372676858369,10733382892088325794,17611939806237568500,7103454442218224173,8354346830897908889]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_22 : List (List Nat) := [[w3,w4,w268,w2,w15,w23,w45],[w58,w3,w4,w2,w23,w416,w45],[w133,w58,w3,w4,w2,w23,w45],[w58,w3,w4,w2,w125,w15,w23],[w58,w3,w4,w2,w125,w23],[w313,w58,w3,w4,w2,w15,w23],[w58,w3,w4,w2,w15,w42,w23],[w43,w58,w3,w4,w2,w15,w23],[w133,w3,w4,w2,w356,w23,w45],[w3,w4,w2,w879,w15,w23,w45],[w880,w3,w4,w2,w15,w23,w45],[w3,w4,w2,w356,w125,w23,w45],[w3,w4,w2,w356,w15,w42,w45],[w263,w3,w4,w2,w356,w15,w45],[w166,w3,w4,w2,w23,w45],[w3,w4,w2,w23,w881,w45],[w882,w3,w4,w2,w15,w23,w45],[w133,w3,w4,w2,w15,w23,w107],[w3,w4,w2,w15,w23,w107],[w133,w3,w4,w2,w15,w23,w108],[w3,w4,w2,w15,w23,w108,w45],[w3,w4,w2,w15,w23,w108],[w133,w3,w4,w2,w125,w23,w45],[w313,w133,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_22 : LevelN true s13_T 6 s13_d_6_22 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 241 [10322894226521858875,8277365603775308952,10532021935290900253,11109804317626569401,16975459263164533065,14568564489398468500,11736184515884363248,16069525523599672254,3499336600420036514,1275327057743254587,6925179365708464354,1308438418055202338,17433741411613970790,5150581410010130575,153370057848362043,12952090703808082155,8228884927542533619,5971556918508107579,4251697369809628670,16939093329718426436,17958998511121436483,17202855436314411549,18027344974476702129,4258517583574723345,10323854392655690548,17560343391812653385,31533]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_23 : List (List Nat) := [[w133,w3,w4,w2,w15,w42,w45],[w133,w263,w3,w4,w2,w15,w45],[w3,w4,w2,w23,w108,w45],[w3,w4,w2,w23,w108],[w133,w3,w4,w2,w42,w45],[w3,w883,w2,w23,w45],[w3,w4,w2,w547,w23,w45],[w3,w4,w2,w884,w23],[w263,w3,w4,w2,w125,w15,w23],[w3,w4,w2,w125,w23,w266],[w263,w3,w4,w2,w125,w23],[w3,w4,w2,w125,w23,w45],[w3,w4,w2,w15,w23,w885,w45],[w3,w4,w2,w15,w425,w23,w45],[w313,w263,w3,w4,w2,w15,w23],[w3,w4,w2,w190,w23,w45],[w128,w3,w4,w2,w42,w23],[w43,w128,w3,w4,w2,w23],[w3,w4,w2,w15,w23,w52,w45],[w139,w3,w4,w2,w15,w23,w45],[w3,w4,w2,w42,w23,w382,w45],[w91,w3,w4,w2,w15,w23,w45],[w91,w3,w4,w2,w42,w23,w45],[w91,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_23 : LevelN true s13_T 6 s13_d_6_23 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 355 [3310747359745549235,15918978259215376219,16111976981414447753,4472710263282203538,13339132946884182503,2166767012077346254,3666380565189963257,16711709373833155505,15649442950002978289,2175776135732503263,2747791922211729896,6995779290791454758,3109469403941569600,16365520170883641567,2716478833085910565,12791032135816491698,12889085784014663155,2566404034249501084,10612501583910114062,4808059516940068409,665162964144469574,12889076291037434369,8876014472099195718,16946473837158352418,12824931374084368552,11005266300270351257,1842220301544438251,16409277756557418385,1025581819842211312,2895250232055642892,7688452923246629343,17345401811383857762,2512985713877290976,3310498956775776505,2609382481289422364,16073711205806420290,17086091902381322529,4818829523312049679,14568566051450400242,121029968607]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_24 : List (List Nat) := [[w263,w3,w4,w2,w15,w42,w23],[w263,w3,w4,w2,w15,w23,w45],[w3,w4,w2,w15,w42,w23,w266],[w3,w4,w279,w2,w15,w23,w45],[w152,w3,w4,w2,w15,w23,w45],[w3,w4,w2,w406,w23,w45],[w3,w118,w2,w15,w23,w45],[w3,w4,w2,w282,w15,w23,w45],[w3,w4,w282,w15,w23,w45],[w3,w4,w283,w2,w15,w23,w45],[w3,w4,w283,w15,w23,w45],[w3,w4,w2,w398,w23,w45],[w3,w4,w2,w15,w42,w23,w45],[w43,w263,w3,w4,w2,w15,w23],[w3,w4,w2,w145,w15,w23,w45],[w3,w4,w286,w2,w15,w23,w45],[w3,w4,w2,w886,w15,w23,w45],[w3,w51,w19,w2,w23,w45],[w3,w51,w2,w23,w39,w45],[w20,w3,w51,w2,w23,w45],[w44,w3,w51,w2,w23,w45],[w3,w51,w373,w2,w23,w45],[w3,w51,w2,w23,w45,w136],[w59,w3,w51,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_24 : LevelN true s13_T 6 s13_d_6_24 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 373 [3468353568449181200,14042200835134272657,17736413535406323891,2748949748415389584,3310817387672283304,3115148594171155000,13270843537607483150,17488677691064498642,2440779638071041565,7209765357418931123,17920017197539997254,16089160196435164114,819855497810017698,2967296434996218638,7184284031475965755,3759936736746254946,6354004454293136443,16445777094260219707,3726098530746180528,17598991992420997362,2478434612465916973,7795151354207470518,8948077988427475809,13821478789131198236,8948083749537197553,13601679823930442463,3311699897449408953,14042184253203210140,3314582117763906238,16077056812701916173,3110687444081685202,14042096628139578758,15195141007465363901,14326758673239375812,3314019165931434433,15195036488545001341,3110699620582108666,3312553462755907462,14970449808758643692,3314300641176580543,15195124449475223421,13745467122739719023,12804264663234507185,17415899021006745073,14423730765644385837,3314582115408250255,17357365277546962845,3314586528490741293,3314588727514037374,9608538324708682910,3314590926537235227,12478894931003047102,1910771809307]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_25 : List (List Nat) := [[w58,w3,w51,w2,w23,w45],[w3,w51,w2,w42,w23,w45],[w3,w51,w2,w23,w45,w266],[w43,w3,w51,w2,w23,w45],[w263,w3,w51,w2,w23,w45],[w44,w3,w4,w2,w142,w45],[w3,w4,w373,w2,w23,w142,w45],[w3,w4,w2,w23,w142,w45,w136],[w59,w3,w4,w2,w23,w142,w45],[w58,w3,w4,w2,w23,w142,w45],[w3,w4,w2,w42,w142,w45],[w3,w4,w2,w23,w431,w45],[w3,w4,w2,w887,w39,w45],[w3,w4,w2,w143,w190,w23,w45],[w3,w4,w19,w2,w143,w23,w45],[w3,w4,w2,w143,w23,w39,w45],[w20,w3,w4,w2,w143,w23,w45],[w44,w3,w4,w2,w143,w23,w45],[w3,w4,w2,w143,w23,w136],[w58,w3,w4,w2,w143,w23],[w3,w4,w2,w143,w23,w888,w45],[w889,w3,w4,w2,w143,w23,w45],[w3,w4,w2,w143,w42,w23],[w43,w3,w4,w2,w143,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_25 : LevelN true s13_T 6 s13_d_6_25 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 369 [2007228318451151542,2169589526605718239,13186027275079705311,1016503276351990626,17500740959173931743,18141307557118865842,13096944586123623725,7112888171933594033,17090582048933435435,16100137769598579423,8054055584439317746,14451981823271906091,12806252584255827455,3314579806427795393,2017100259835174701,9667868723812425724,17500737116189079637,16126314881799406011,7357649435917139154,16077273284672957943,17294912271011413746,17371263638106607677,279207715079663677,4463454524920815444,278960687827252336,17775775873247428937,10308807648615722797,8645780326410370552,278963619909927903,4908393645868072437,12931990297204908641,2167997551855139123,13774947707195750,13351118379102147867,148673440894934936,11004907091844469727,1431900268357614367,13142651461903817011,4465528762541555928,11054288377537858385,5121683029783534486,1276027676302248265,12173715116647855558,16069193050353647097,7334553006343545363,14811085255464237526,1431928674915730585,289488369]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_26 : List (List Nat) := [[w12,w106,w4,w2,w23,w45],[w11,w12,w123,w2,w23,w45],[w11,w123,w2,w23,w45],[w11,w12,w4,w2,w23,w437,w45],[w11,w12,w438,w4,w2,w23,w45],[w11,w12,w4,w2,w23,w45,w439],[w11,w12,w155,w4,w2,w23,w45],[w11,w12,w4,w2,w23,w39,w45],[w11,w44,w12,w4,w2,w23,w45],[w11,w12,w4,w2,w23,w45,w136],[w11,w58,w12,w4,w2,w23,w45],[w11,w12,w4,w2,w42,w23,w45],[w11,w12,w4,w2,w23,w45,w266],[w43,w11,w12,w4,w2,w23,w45],[w263,w11,w12,w4,w2,w23,w45],[w3,w4,w19,w2,w129,w23,w45],[w20,w11,w3,w4,w19,w23,w45],[w11,w44,w3,w4,w19,w2,w45],[w11,w3,w4,w877,w2,w23,w45],[w11,w870,w3,w4,w2,w23,w45],[w11,w3,w4,w19,w2,w39,w45],[w11,w3,w4,w19,w23,w39,w45],[w11,w3,w4,w19,w39,w45],[w11,w3,w4,w19,w373,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_26 : LevelN true s13_T 6 s13_d_6_26 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 163 [17466825492280829286,15077474039288213821,5901669610136092146,16078384074143645170,2460055154903162915,5475706798559405023,16072023246475447293,2584797158988362787,4465358473139187894,1432059185786511250,1314483828538097147,18308222248353076191,12340494054677492285,4466484372634517983,16121587309392027474,16137028576554736931,17996911267708516545,18068968930465415997,2539455287859843645,12912910444518949343,7124530937346137584,5998218694389653273,3312611790230924791,17348674022904297110,122565720466160864,3737718829955080057,13201140335285297014,17524689083115368624,17884884019717398337,4467252909152637757,10351011322710450099,13843955]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_27 : List (List Nat) := [[w11,w58,w3,w4,w19,w23,w45],[w11,w3,w4,w19,w2,w42,w45],[w263,w11,w3,w4,w19,w2,w45],[w3,w4,w2,w547,w23,w39,w45],[w11,w441,w4,w2,w23,w39,w45],[w11,w441,w4,w2,w23,w45],[w20,w11,w3,w4,w2,w39,w45],[w11,w44,w3,w4,w23,w39,w45],[w11,w3,w4,w23,w39,w45,w136],[w59,w11,w3,w4,w23,w39,w45],[w11,w3,w4,w2,w39,w45,w266],[w43,w11,w3,w4,w2,w39,w45],[w11,w3,w4,w2,w23,w184,w45],[w368,w11,w3,w4,w2,w23,w45],[w20,w402,w3,w4,w2,w23,w45],[w878,w11,w3,w4,w2,w23,w45],[w20,w11,w3,w4,w2,w23,w53],[w11,w3,w4,w2,w23,w53],[w20,w11,w3,w4,w2,w23,w120],[w11,w3,w4,w2,w23,w120,w45],[w11,w3,w4,w2,w23,w120],[w20,w11,w44,w3,w4,w2,w45],[w20,w11,w44,w3,w4,w23,w45],[w20,w11,w3,w4,w23,w45,w136]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_27 : LevelN true s13_T 6 s13_d_6_27 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 224 [16374520222260334064,4890781391022666719,17349605173820861680,305665623550853437,14712687975619249119,4463385406435320543,3006630607238067764,13142704241876279570,4890737807677322163,3597300741741666165,4302328509939204595,17124143679146287085,16101406663431898079,10201847192400892370,16103539521630127071,79796854855762642,10172984212051747766,14068664769857085990,15293657278066208246,4463550863594237425,12957664809171804100,17730406158207873200,1226021112788276493,15352197251397345520,17922274892850084619,10080249989577037069,8507109746833350539,10378991769226695391,12731768367916908047,15194894299721220528,1530653231342157254,16072182532851686544,4467363981056406835,4890736838190489397,6043675934942486398,16137591481030276882,4989420075395972915]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_28 : List (List Nat) := [[w59,w20,w11,w3,w4,w23,w45],[w20,w11,w3,w4,w2,w42,w45],[w20,w263,w11,w3,w4,w2,w45],[w44,w166,w3,w4,w2,w23,w45],[w11,w44,w409,w4,w2,w23,w45],[w11,w409,w4,w2,w23,w45],[w11,w44,w3,w115,w2,w23,w45],[w11,w3,w115,w2,w23,w45],[w11,w413,w3,w4,w2,w23,w45],[w11,w3,w4,w2,w180,w23,w45],[w11,w44,w3,w4,w373,w23,w45],[w11,w44,w58,w3,w4,w23,w45],[w11,w44,w3,w4,w2,w45,w266],[w43,w11,w44,w3,w4,w2,w45],[w3,w4,w373,w2,w422,w23,w45],[w11,w3,w4,w373,w2,w195,w45],[w11,w3,w4,w2,w23,w195,w45],[w11,w3,w4,w2,w195,w45],[w11,w137,w3,w4,w373,w2,w45],[w11,w137,w3,w4,w2,w23,w45],[w11,w137,w3,w4,w2,w45],[w11,w58,w3,w4,w373,w2,w23],[w11,w3,w4,w373,w2,w23,w136],[w11,w446,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_28 : LevelN true s13_T 6 s13_d_6_28 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 263 [3310237944017452559,17837548927449227181,17677718296225430829,7841575610869800896,3683331927380934135,13453003556948260402,4464023976297050666,16131099984893261669,8897801933698317554,13238986274355673016,12682615350185080967,13996610066338273201,283495817696716326,7425858384422721065,8937745247859246619,4463071489034157855,9731698840957083508,18254179505187914719,17671546513852458301,3558933348454908895,4701178556233711484,3908546562391692255,15160206078979121887,7016626914947200974,808673570280652272,3310630408471517963,10692635204502129950,10199821878193346816,17144576226369986315,7367318152245353291,3327579647820971510,7196565439967673843,1948663597980966711,3310629256489290620,10826082860300991550,13886787648093125756,13142594111413467079,7196634515088732596,18114567572021966006,2612701026601125437,9609517426429]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_29 : List (List Nat) := [[w11,w3,w116,w2,w23,w45],[w11,w3,w4,w2,w42,w23,w136],[w11,w3,w4,w2,w83,w23,w45],[w11,w3,w4,w2,w83,w45],[w117,w11,w3,w4,w2,w23,w45],[w117,w11,w3,w4,w2,w45],[w11,w3,w4,w2,w23,w429,w45],[w11,w3,w4,w2,w150,w23,w45],[w59,w11,w58,w3,w4,w2,w23],[w59,w11,w58,w3,w4,w23],[w11,w58,w54,w4,w2,w23,w45],[w11,w54,w4,w2,w23,w45],[w11,w3,w4,w2,w23,w424,w45],[w11,w3,w4,w268,w2,w23,w45],[w11,w58,w3,w4,w2,w42,w23],[w43,w11,w58,w3,w4,w2,w23],[w3,w4,w2,w42,w23,w144,w45],[w3,w4,w2,w23,w144,w45],[w11,w3,w4,w2,w23,w52,w45],[w11,w3,w4,w42,w23,w52,w45],[w11,w3,w4,w23,w52,w45],[w139,w11,w3,w4,w2,w23,w45],[w139,w11,w3,w4,w42,w23,w45],[w139,w11,w3,w4,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_29 : LevelN true s13_T 6 s13_d_6_29 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 347 [6622048427538124045,954831222728263693,12876037487041200560,11599231275970477554,5782041410508546783,18402798613621804864,16347856582448453437,14268493456244727654,17745272342499423292,14246028405312865597,16083396296636858620,13601122442909893747,12951446598589693432,8349534037074918899,1108174179716644341,2827680097012735862,2216037596151873793,11398030530806083815,16123160119240244027,9161411512500285536,16085996270075437791,10393731151698029538,16107174603819835635,5731687930921270371,5076646995070679225,12849015252602368180,17964741233421030644,17974956183238809101,3148276430433650493,4467520913095540210,15365717002402800295,16009724685482423263,14194722670414525974,16069809339336942303,1113478840517740307,4466950103945184223,5238838920841781000,18191129602665680699,18427550660575028541,2532052855660348221,7017845132408943583,4396602917532405526,16079589552686114342,10512276519630270787,12885592049832562669,3612787207147826673,4463666339355897234,17144453081068724008,805913387502289631,16364723184403051487,8349430583721713552,18306880744530984433,16211150185024134112,221407]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_30 : List (List Nat) := [[w263,w11,w3,w4,w2,w42,w23],[w11,w3,w4,w2,w42,w23,w266],[w3,w4,w2,w442,w23,w45],[w11,w3,w4,w279,w2,w23,w45],[w11,w3,w4,w279,w23,w45],[w11,w152,w3,w4,w2,w23,w45],[w11,w152,w3,w4,w23,w45],[w147,w3,w4,w2,w23,w45],[w11,w754,w4,w2,w23,w45],[w11,w3,w118,w2,w23,w45],[w11,w3,w4,w2,w282,w23,w45],[w11,w3,w4,w283,w2,w23,w45],[w43,w263,w11,w3,w4,w2,w23],[w11,w3,w4,w2,w145,w23,w45],[w11,w3,w4,w286,w2,w23,w45],[w3,w438,w455,w2,w23,w45],[w3,w455,w2,w23,w45,w439],[w3,w155,w455,w2,w23,w45],[w12,w3,w455,w2,w23,w39,w45],[w44,w12,w3,w455,w2,w23,w45],[w58,w12,w3,w455,w2,w23,w45],[w12,w3,w455,w2,w42,w23,w45],[w263,w12,w3,w455,w2,w23,w45],[w123,w3,w4,w2,w23,w437,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_30 : LevelN true s13_T 6 s13_d_6_30 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 318 [3553109170722666000,7511429700259429876,4890667460214670918,16097068350939938296,12949523345059656835,12731785958492338384,1241651238016596208,7196508482557939524,17808999341630045685,1090121974826561325,4464264706513596649,10040843474134049400,9836951265179362374,12949612972257583688,4465514073049808371,3613511714601667352,11351843831918089283,12878194685499400027,16131842962391004978,3313557662061474489,2779070564422531967,17852941496403287883,4175645481059475296,4463087444634558321,16103763249003963955,1019261623705926642,9502351497798330923,804785097448600507,1020950581947874059,16126074927769690810,2482530027710954883,12949304313440511269,12876393555563896668,13411504152709738674,2427916142181569751,15581886829574525919,12858220997730337759,97136350022417]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_31 : List (List Nat) := [[w123,w3,w438,w4,w2,w23,w45],[w123,w3,w4,w2,w23,w45,w439],[w123,w3,w2,w23,w437,w45],[w123,w3,w438,w2,w23,w45],[w123,w3,w2,w23,w45,w439],[w123,w3,w155,w2,w23,w45],[w12,w123,w3,w2,w23,w39,w45],[w44,w12,w123,w3,w2,w23,w45],[w58,w12,w123,w3,w2,w23,w45],[w12,w123,w3,w2,w42,w23,w45],[w263,w12,w123,w3,w2,w23,w45],[w890,w3,w4,w2,w23,w45],[w123,w3,w4,w2,w23,w39,w45],[w44,w123,w3,w4,w2,w23,w45],[w123,w3,w4,w2,w23,w45,w136],[w123,w3,w4,w2,w23,w45,w266],[w43,w123,w3,w4,w2,w23,w45],[w123,w3,w2,w23,w891,w45],[w892,w123,w3,w2,w23,w45],[w123,w3,w2,w23,w45,w893],[w890,w123,w3,w2,w23,w45],[w123,w3,w19,w2,w23,w45],[w123,w3,w2,w23,w39,w45],[w20,w123,w3,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_31 : LevelN true s13_T 6 s13_d_6_31 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 438 [12126865953737384275,17462804635538970708,17657219018200842813,4259062997783279009,2676628340518427451,16283361840315227934,12731871531948421669,2584800265450598627,13059120264327090722,12948855940599856625,5421023712026115571,12949293902756717861,795767396416297809,17695732836200823579,17849211041250371901,2512857009251645757,12867873868065529639,3312153131887830305,12290931046117157506,5425576071442535179,6364052679353207176,8877064929728418648,4464621413135070331,6365920831059779497,4254846977130906804,5441676882276038776,5815566911830041870,13588449809024097160,6362262295010325683,12949177691534308642,1953188173153272243,2676628271315267816,4268035105312426811,13065141678115620891,10345858286128854192,13295673405035006734,12848968407936881124,16191514542651520288,16071969430250971633,11808185601322168483,16087471351451137202,795516388177499171,12732700753470399455,12948330119097368048,12745762355301536179,4254507063140463952,8808462187387855839,16112258754981867019,2723]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_32 : List (List Nat) := [[w44,w123,w3,w2,w23,w45],[w123,w3,w373,w2,w23,w45],[w123,w3,w2,w23,w45,w136],[w59,w123,w3,w2,w23,w45],[w58,w123,w3,w2,w23,w45],[w123,w3,w2,w42,w23,w45],[w123,w3,w2,w23,w45,w266],[w43,w123,w3,w2,w23,w45],[w263,w123,w3,w2,w23,w45],[w894,w3,w2,w23,w45],[w3,w438,w4,w2,w23,w437,w45],[w3,w4,w2,w23,w437,w45,w439],[w3,w155,w4,w2,w23,w437,w45],[w12,w3,w4,w2,w23,w466,w45],[w895,w12,w3,w4,w2,w23,w45],[w3,w4,w19,w2,w437,w45],[w3,w4,w373,w2,w23,w437,w45],[w3,w4,w2,w23,w437,w45,w136],[w59,w3,w4,w2,w23,w437,w45],[w58,w3,w4,w2,w23,w437,w45],[w43,w3,w4,w2,w437,w45],[w3,w4,w2,w23,w466,w45],[w3,w896,w2,w23,w45],[w3,w4,w2,w23,w897,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_32 : LevelN true s13_T 6 s13_d_6_32 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 458 [9856758839309385208,795907826959471141,13023230875116714779,13052521865802545076,4465499208899247600,13020105858043076570,17573241805705622096,4463261503702694461,12948044301160668955,4276264858840969392,803089212431721397,12948938798573226811,12949454074927594995,12733844242769329651,5814395657234631504,12961090945263132853,12817442110956613817,17416461774518506883,12731882527793064765,2584892660652487089,14645127317344727223,17808041196976309432,16943979212508070461,4463543034513918747,4259063009976246042,12948903033371827003,2707294442921409409,4254734232613805861,1025671991672430347,882130154758748955,14114012204647332667,12737221746939179953,11808221875299808179,12951424399774989813,2703484379688877555,12948044314333612882,18096553477914354099,4464107070825638461,2198287813301123884,12853869486031124962,4824582521931709939,4292972443732742468,2980325168442712503,1690009892848103462,14114053500316618929,14114006463730807062,5387394881018608504,1445859654881756127,17371470346305945078,4283526464187395133,1689891857468427019,2748900127325156275,10478818566106417643,10673852838974533811,2166768936473956626,16220570831122469352,5268783349390008929,2513361849026319371,2]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_33 : List (List Nat) := [[w3,w4,w2,w23,w897],[w898,w58,w3,w4,w2,w23,w45],[w3,w438,w155,w4,w2,w23,w45],[w12,w3,w454,w4,w2,w23,w45],[w12,w456,w3,w4,w2,w23,w45],[w3,w438,w18,w4,w2,w23,w45],[w88,w3,w438,w4,w2,w23,w45],[w20,w3,w438,w4,w2,w45],[w471,w3,w2,w23,w45],[w3,w4,w2,w783,w45],[w3,w899,w4,w2,w45],[w900,w3,w4,w2,w23,w39,w45],[w44,w900,w3,w4,w2,w23,w45],[w12,w3,w4,w2,w42,w23,w439],[w12,w3,w4,w2,w457,w23,w45],[w459,w12,w3,w4,w2,w23,w45],[w12,w3,w155,w4,w2,w42,w23],[w3,w155,w4,w19,w2,w23,w45],[w3,w155,w4,w2,w23,w39,w45],[w20,w3,w155,w4,w2,w23,w45],[w44,w3,w155,w4,w2,w23,w45],[w3,w155,w4,w373,w2,w23],[w59,w3,w155,w4,w2,w23],[w3,w155,w4,w2,w42,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_33 : LevelN true s13_T 6 s13_d_6_33 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 255 [10511716479716457954,13596600230267652923,4292969774147965425,2747683422733530035,3990910668801700160,802295266577438885,9359046347365155043,16071971847070671518,2971033907685462739,13339118830657595358,12734459964557463731,2242016322143695540,13021265378393584403,16129710179629653874,10655490596142195347,2748124026582085411,4464194544714850832,1385203694141840376,17559896898460840121,1410664692736159037,12807322083704427487,11827183972060705171,15266937276560853284,835764124866395641,11435928715846734815,1810764964784843154,10940333511377205649,59]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_34 : List (List Nat) := [[w43,w3,w155,w4,w2,w23],[w12,w3,w4,w2,w23,w191,w45],[w28,w12,w3,w4,w2,w23,w45],[w206,w12,w3,w4,w2,w23,w45],[w12,w3,w18,w4,w23,w39,w45],[w88,w12,w3,w4,w23,w39,w45],[w12,w3,w4,w2,w630,w23,w45],[w872,w12,w3,w4,w2,w23,w45],[w901,w3,w4,w2,w23,w45],[w12,w3,w4,w2,w73,w23,w45],[w12,w3,w4,w73,w23,w45],[w12,w3,w4,w25,w23,w45],[w12,w3,w4,w2,w23,w94,w45],[w3,w4,w476,w2,w23,w45],[w12,w3,w4,w2,w61,w23,w45],[w12,w3,w4,w2,w23,w74,w45],[w875,w12,w3,w4,w2,w23,w45],[w12,w3,w76,w4,w2,w42,w23],[w43,w12,w3,w76,w4,w2,w23],[w479,w3,w4,w2,w23,w45],[w12,w3,w4,w2,w124,w23,w45],[w12,w3,w4,w124,w23,w45],[w12,w3,w4,w503,w23,w45],[w12,w3,w4,w2,w23,w399,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_34 : LevelN true s13_T 6 s13_d_6_34 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 295 [4268173344573897506,17785804652307299084,13451022081529974077,11365409200442357049,8896152409042685109,3900795067973482613,3072124643787729451,3133145773285020745,13262585760660162427,3103487284183859890,3101708194702633755,797525680014274744,17476019527281063451,2748932088665398589,13093568004309527460,4945815741697012658,13126242883657874938,17464910835252992114,8120522150766644797,6191072323236131704,9665397359747992667,3536280386419092011,12948662426553494178,13295385553532554636,4268917625246975170,452126331131931403,609026846663337024,5251361]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_35 : List (List Nat) := [[w12,w3,w4,w2,w504,w23,w45],[w401,w12,w3,w4,w2,w42,w23],[w870,w12,w3,w4,w2,w23,w45],[w12,w3,w4,w19,w23,w39,w45],[w12,w3,w4,w19,w2,w42,w45],[w263,w12,w3,w4,w19,w2,w45],[w12,w3,w121,w4,w2,w23,w45],[w3,w121,w4,w2,w23,w39,w45],[w44,w12,w3,w4,w23,w39,w45],[w12,w3,w4,w373,w23,w39,w45],[w58,w12,w3,w4,w23,w39,w45],[w12,w3,w4,w2,w39,w45,w266],[w43,w12,w3,w4,w2,w39,w45],[w12,w3,w4,w2,w23,w184,w45],[w368,w12,w3,w4,w2,w23,w45],[w12,w3,w4,w2,w23,w53],[w12,w3,w4,w2,w23,w120,w45],[w12,w3,w4,w2,w23,w120],[w20,w44,w12,w3,w4,w23,w45],[w20,w58,w12,w3,w4,w23,w45],[w20,w12,w3,w4,w2,w42,w45],[w20,w263,w12,w3,w4,w2,w45],[w44,w365,w3,w4,w2,w23,w45],[w12,w365,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_35 : LevelN true s13_T 6 s13_d_6_35 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 186 [16419969426314359431,16080386261434752834,16082654040331236208,7943771003877651939,9096691820596027139,16103488883729776119,17827749672054252947,18006480927021087293,12555456330816237341,17343557890409643511,216981310746902077,4621176651650618335,12805741646158637321,16089966250359305136,49787033273546403,12732714844482191536,12833975686349763507,795857236894191661,795864165677838567,12734222401797095696,16014223436091014592,4466936665571212791,17988467024814399470,17167149843957939773,17642475773385259835,16073850912548523837,27784011333295553]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_36 : List (List Nat) := [[w44,w12,w3,w410,w2,w23,w45],[w44,w12,w3,w115,w2,w23,w45],[w12,w3,w115,w2,w23,w45],[w413,w12,w3,w4,w2,w23,w45],[w12,w3,w4,w2,w180,w23,w45],[w44,w12,w3,w4,w2,w45,w266],[w43,w44,w12,w3,w4,w2,w45],[w12,w3,w4,w2,w23,w195,w45],[w12,w3,w4,w2,w195,w45],[w137,w12,w3,w4,w2,w23,w45],[w137,w12,w3,w4,w2,w45],[w12,w3,w116,w2,w23,w45],[w12,w3,w4,w2,w42,w23,w136],[w12,w3,w4,w2,w83,w23,w45],[w12,w3,w4,w2,w83,w45],[w117,w12,w3,w4,w2,w23,w45],[w117,w12,w3,w4,w2,w45],[w12,w3,w4,w2,w23,w429,w45],[w12,w3,w4,w2,w150,w23,w45],[w58,w366,w3,w4,w2,w23,w45],[w12,w366,w3,w4,w2,w23,w45],[w12,w3,w4,w2,w23,w424,w45],[w12,w3,w4,w268,w2,w23,w45],[w58,w12,w3,w4,w2,w42,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_36 : LevelN true s13_T 6 s13_d_6_36 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 289 [5833251933371444045,3110802335178744799,8875337210988245688,16072831515098822515,16419999163132066851,1968621372997447165,17345905610842337503,13665011400389365533,16878926800390844592,76836337718476272,16648412898359161874,1228931891230716080,13317338406759560159,16069108120791784256,4463120796547494323,806975423327231901,795903748084064075,795730810097417519,16144156377826451275,13240777220934308016,3110723671612765360,4463081711343446893,17501748688709495692,16114147425242829373,4464461271901533107,13564264057685675871,16408341031302329138,18056020776548627889,4282709887965420349,4315079502091010995,12961202162673120223,4251681031787122950,16085466376398304223,4880792844307921811,17814898662601515956,11186365119876729661,4903131177050909106,16102190824650428895,16124277205153880755,15870108044103723955,17416016844861338547,60989]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_37 : List (List Nat) := [[w43,w58,w12,w3,w4,w2,w23],[w12,w3,w4,w2,w23,w349,w45],[w3,w4,w2,w42,w23,w349,w45],[w3,w4,w2,w23,w349,w45],[w902,w3,w4,w2,w42,w23,w45],[w12,w4,w2,w42,w23,w202,w45],[w203,w12,w4,w2,w42,w23,w45],[w12,w3,w4,w2,w23,w52,w45],[w263,w12,w3,w4,w2,w42,w23],[w12,w3,w4,w2,w42,w23,w266],[w3,w484,w4,w2,w23,w45],[w152,w12,w3,w4,w2,w23,w45],[w440,w3,w4,w2,w23,w45],[w12,w3,w118,w2,w23,w45],[w12,w3,w4,w2,w282,w23,w45],[w12,w3,w4,w282,w23,w45],[w12,w3,w4,w283,w23,w45],[w43,w263,w12,w3,w4,w2,w23],[w12,w458,w3,w4,w2,w23,w45],[w12,w3,w4,w2,w145,w23,w45],[w20,w3,w4,w2,w486,w23,w45],[w3,w4,w373,w2,w486,w23,w45],[w3,w4,w373,w486,w23,w45],[w58,w3,w4,w2,w486,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_37 : LevelN true s13_T 6 s13_d_6_37 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 241 [14114223224267951115,10655245405188775695,7120984043220513496,7943780790758716002,12948484735842116575,2427796643243967507,4465054680429521203,6990631312392400347,17938927269865025975,9991300898550619965,17572804137464259654,2779002118100796344,7225612439392598114,12768794813629870627,17572811736899302323,12931868432219157178,2243705144165512258,3696397818565246460,5063746973887850052,819853322156182326,1197744142805033142,16075948450997091831,16104623725300644243,13780434468933382963,7412711629038415891,3526105147143942927,4464760909216038387,18911]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_38 : List (List Nat) := [[w58,w3,w4,w486,w23,w45],[w3,w4,w2,w487,w486,w23,w45],[w3,w4,w2,w487,w23,w45],[w903,w3,w4,w2,w486,w23,w45],[w903,w3,w4,w2,w23,w45],[w904,w3,w4,w2,w23,w39,w45],[w905,w3,w4,w2,w23,w45],[w904,w3,w906,w4,w2,w23,w45],[w3,w906,w4,w2,w23,w45],[w904,w3,w4,w373,w23,w45],[w58,w904,w3,w4,w2,w23,w45],[w58,w904,w3,w4,w23,w45],[w157,w4,w2,w23,w45],[w907,w3,w4,w2,w23,w45],[w3,w908,w4,w2,w23,w45],[w909,w3,w4,w2,w23,w120],[w3,w4,w373,w2,w493,w23,w45],[w3,w4,w2,w493,w23,w45],[w909,w3,w4,w373,w2,w195,w45],[w909,w3,w4,w2,w195,w45],[w58,w909,w3,w4,w373,w2,w23],[w58,w3,w910,w4,w2,w23,w45],[w3,w910,w4,w2,w23,w45],[w28,w3,w4,w2,w524,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_38 : LevelN true s13_T 6 s13_d_6_38 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 333 [4463971459963591782,17730113202512851167,7091203276904136509,4109048953306777858,2477142651777846809,1216132501639572102,1810456578690802482,2741291434992869390,3536280386552762406,811780731726334217,12682333366264728422,4900113455358828544,17367251255448167680,5899748922487677005,9665395369789481374,1172068474820913322,2765925575605757470,17302392029656932630,289601471458099005,7584067290977537561,17466195930385728098,16068955629248663629,8147869273008178436,2162010055505735710,2739420077454390818,2383077406969167910,9814312134942525024,30475]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_39 : List (List Nat) := [[w911,w3,w4,w2,w23,w45],[w206,w3,w4,w2,w23,w524,w45],[w3,w18,w4,w351,w23,w45],[w166,w3,w18,w4,w2,w23,w45],[w166,w3,w18,w4,w23,w45],[w3,w4,w2,w912,w23,w45],[w3,w4,w2,w316,w23,w524,w45],[w88,w3,w4,w351,w23,w45],[w88,w166,w3,w4,w2,w23,w45],[w88,w166,w3,w4,w23,w45],[w3,w496,w4,w2,w23,w45,w136],[w59,w3,w496,w4,w2,w23,w45],[w3,w4,w2,w61,w23,w524,w45],[w556,w3,w4,w2,w23,w524,w45],[w913,w3,w4,w2,w23,w45],[w3,w76,w4,w351,w2,w23,w45],[w166,w3,w76,w4,w2,w23,w45],[w3,w76,w4,w2,w23,w498],[w3,w4,w2,w124,w23,w524,w45],[w3,w4,w503,w2,w23,w524,w45],[w3,w4,w2,w504,w524,w45],[w3,w4,w2,w23,w914,w45],[w401,w3,w4,w351,w2,w23,w45],[w401,w166,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_39 : LevelN true s13_T 6 s13_d_6_39 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 317 [11685301904291160614,8587083247304390243,5617682941595756331,12877799509291491184,17343556647467494000,12065908086485446733,3130602834212319928,3132113138131998507,7366246502718661223,11026183302192645267,1229043658830176034,11720752860918139691,1669466168779811722,8264873495021613745,8381791564230849608,12838641995085809028,16078426136741170677,12875989978066349572,6595374614525128885,6582999017900257464,16100494777230997672,1041099154133196036,94011563635419514,1503957419223487711,5616186737066904387,8319860311908902481,3101696638052607556,4803694035742285579,1206688581172008159,1504000055047492831,2433308873018866]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_40 : List (List Nat) := [[w401,w3,w4,w2,w23,w498],[w915,w3,w4,w2,w23,w45],[w166,w3,w4,w19,w2,w23,w45],[w3,w115,w2,w23,w524,w45],[w3,w4,w916,w2,w23,w45],[w44,w3,w4,w351,w2,w23,w45],[w166,w3,w4,w351,w2,w23,w45],[w3,w4,w917,w2,w23,w524,w45],[w510,w3,w4,w2,w23,w524,w45],[w3,w4,w351,w373,w23,w524,w45],[w58,w3,w4,w351,w23,w524,w45],[w3,w4,w351,w2,w23,w498,w45],[w509,w3,w4,w351,w2,w23,w45],[w3,w4,w917,w2,w23,w45],[w3,w4,w351,w2,w23,w45,w918],[w510,w3,w4,w351,w2,w23,w45],[w510,w3,w4,w2,w23,w45],[w3,w4,w351,w373,w23,w45],[w3,w4,w351,w2,w23,w45,w136],[w58,w3,w4,w351,w2,w23,w45],[w58,w3,w4,w351,w23,w45],[w3,w4,w351,w2,w42,w23,w45],[w43,w3,w4,w351,w2,w23,w45],[w166,w3,w161,w2,w23,w524,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_40 : LevelN true s13_T 6 s13_d_6_40 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 268 [12283305213609078818,7017213546369001028,7571922553716097046,3136620186362392851,8102931471389037791,2765958560954590832,11623217865770931809,17537622441893237526,16234906804474700364,17387827030185341426,17344410039322944735,12764573073726042445,2748887156554784576,10608526242199742632,834304415843193017,10457116524419158514,2612803189634108171,2604452297063346451,811786068727869618,2656862030626087179,5616304352042158965,12876390227921580338,17585220503785943986,13015929826012258893,5616282864589554480,17344515503616292706,17384543222793740877,131603400847949]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_41 : List (List Nat) := [[w3,w161,w2,w23,w524,w45],[w514,w3,w4,w2,w23,w524,w45],[w3,w4,w2,w165,w23,w524,w45],[w166,w3,w4,w373,w23,w524,w45],[w166,w58,w3,w4,w23,w524,w45],[w166,w3,w4,w2,w23,w498,w45],[w509,w166,w3,w4,w2,w23,w45],[w919,w166,w3,w4,w2,w23,w45],[w166,w3,w515,w2,w23,w45],[w166,w3,w161,w4,w2,w23,w45],[w166,w3,w161,w2,w23,w45],[w3,w161,w2,w23,w45],[w514,w166,w3,w4,w2,w23,w45],[w514,w3,w4,w2,w23,w45],[w166,w3,w4,w2,w23,w45,w516],[w517,w166,w3,w4,w2,w23,w45],[w166,w3,w4,w2,w165,w23,w45],[w3,w4,w2,w165,w23,w45],[w166,w3,w4,w373,w2,w23,w45],[w166,w3,w4,w373,w23,w45],[w166,w3,w4,w2,w23,w45,w136],[w59,w166,w3,w4,w2,w23,w45],[w166,w58,w3,w4,w2,w23,w45],[w166,w58,w3,w4,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_41 : LevelN true s13_T 6 s13_d_6_41 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 311 [3136619389901661995,17805956518034216159,10600223564238402125,16289726718755000100,2657073537367544304,16085515986228812670,16137046147818540324,18168892310553587764,8897802757411103309,3809892800120954101,8897836482316055985,8693131313974997479,8625152738414735886,10470296828487104423,3106185554479603483,9814715174269019918,3132107492539726622,10470299484263492379,16110305992701566839,2628752941790640692,12769076291274930091,10982324737351568881,13372144090935234794,5618606899601821173,5620268994397151203,5058913863451144690,16110531605456569567,5616310127514743108,12153006535427368500,4112230199785890852,1419114048235966099,17524877671902954719,3110617644076331853,5618316259949495519,5617276598282129252,17910667579784186180,17635849202408948813,13597005654356108109,11839389771097647425,17885165500358594114,12992306877651280717,16073676012039041250,16451083486111069764]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_42 : List (List Nat) := [[w166,w3,w4,w2,w42,w23,w45],[w43,w166,w3,w4,w2,w23,w45],[w3,w4,w373,w2,w524,w195,w45],[w137,w3,w4,w373,w2,w524,w45],[w137,w3,w4,w2,w524,w45],[w3,w4,w373,w2,w23,w523,w45],[w507,w3,w4,w373,w2,w23,w45],[w507,w3,w4,w2,w23,w524,w45],[w507,w3,w4,w2,w23,w45],[w58,w3,w4,w373,w2,w23,w524],[w58,w3,w4,w2,w23,w524,w45],[w3,w4,w373,w2,w23,w524,w136],[w3,w116,w2,w23,w524,w45],[w3,w4,w2,w83,w524,w45],[w3,w4,w2,w23,w498,w136],[w3,w4,w2,w23,w920,w45],[w3,w4,w373,w2,w23,w524,w45],[w3,w4,w2,w23,w526,w45],[w59,w58,w3,w4,w2,w23,w524],[w58,w54,w4,w2,w23,w524,w45],[w58,w520,w4,w2,w23,w524,w45],[w58,w3,w4,w2,w23,w921,w45],[w58,w3,w4,w508,w2,w23,w45],[w3,w4,w508,w2,w23,w524,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_42 : LevelN true s13_T 6 s13_d_6_42 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 279 [1437859917240152503,5616363527151155523,17808726012683220180,17822236812179879245,4962708699933291341,4962697642365620638,17894173060506816919,1024120610282509645,13020386673013970143,6115610413327186928,2253153816317861385,6115718204421698607,9665401864949419512,14281905413176838314,14217292036125791079,6115775408797078751,13326759749909082299,14217284238617145631,9419294025351779551,10686464340177248043,4633734383410348720,12948898983219258884,3478150257726082549,16523126675937181755,12754493504085494528,4263372289860677635,2612716036189061266,7092922071527860529,6115606959427848834,5572323985789838351,186517089240962271,17997595745181189343,1293176587063860152,9594004]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_43 : List (List Nat) := [[w3,w4,w508,w2,w23,w45],[w58,w3,w4,w2,w42,w23,w524],[w43,w58,w3,w4,w2,w23,w524],[w58,w3,w4,w2,w23,w498,w524],[w58,w3,w4,w2,w23,w498],[w509,w58,w3,w4,w2,w23,w524],[w3,w4,w2,w23,w524,w52,w45],[w139,w3,w4,w2,w23,w524,w45],[w527,w3,w4,w2,w23,w45],[w3,w118,w2,w23,w524,w45],[w3,w4,w2,w282,w23,w524,w45],[w3,w4,w283,w2,w23,w524,w45],[w3,w4,w2,w23,w528,w45],[w3,w4,w2,w23,w922,w45],[w923,w3,w4,w2,w23,w45],[w3,w4,w2,w511,w23,w524,w45],[w3,w4,w513,w2,w23,w524,w45],[w3,w4,w2,w23,w498,w45],[w3,w4,w2,w531,w23,w45],[w3,w4,w924,w2,w23,w45],[w3,w4,w19,w2,w412,w23,w45],[w3,w4,w373,w2,w412,w23,w45],[w3,w4,w2,w412,w23,w45,w136],[w59,w3,w4,w2,w412,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_43 : LevelN true s13_T 6 s13_d_6_43 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 343 [3919015969458497062,16096513719448343625,1419026266644675908,16077338593100713457,3141580237646462740,4940643306236875008,16132542509000625705,17458799835058403364,11546651241956439117,9991346025489363121,7209124244152966923,8600750584003565126,8650912626693787120,3698826898626704056,6115785274655458311,2453109762135562484,1248990167857038303,12733781206746801702,7212037547093782707,7184281616235237732,4702800479439716962,11000752522041500593,802216070497964361,17376258619031468347,17449532735089537613,1019544161280373324,7246450902024300712,16106968359188435300,1842273696225067876,12109658392991385886,10455463403255396264,17961592123316965913,17970598803672487501,2362709890922061]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_44 : List (List Nat) := [[w58,w3,w4,w2,w412,w23,w45],[w3,w4,w2,w532,w412,w23,w45],[w3,w4,w2,w532,w23,w45],[w3,w4,w2,w412,w23,w45,w534],[w536,w3,w4,w2,w412,w23,w45],[w533,w3,w4,w2,w412,w23,w45],[w533,w3,w4,w2,w23,w45],[w3,w4,w2,w412,w42,w23,w45],[w43,w3,w4,w2,w412,w23,w45],[w44,w3,w4,w537,w2,w23,w45],[w3,w4,w541,w2,w23,w45],[w3,w4,w537,w2,w23,w45,w925],[w538,w3,w4,w537,w2,w23,w45],[w538,w3,w4,w2,w23,w45],[w3,w4,w537,w2,w23,w45,w136],[w58,w3,w4,w537,w2,w23,w45],[w3,w4,w537,w2,w42,w23,w45],[w43,w3,w4,w537,w2,w23,w45],[w3,w4,w2,w23,w172,w170,w45],[w3,w4,w2,w23,w170,w45],[w542,w3,w4,w2,w23,w172,w45],[w542,w3,w4,w2,w23,w45],[w3,w4,w373,w2,w23,w172],[w3,w4,w2,w23,w172,w136]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_44 : LevelN true s13_T 6 s13_d_6_44 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 321 [16074553686493848799,9980647930107655268,10455451121474750026,7268734324808063283,14289346098308708682,7810613484196553951,2467332176050819625,18258964634887196307,3311187098465199693,5616117237954982746,3405395178300956439,3985110751887967006,3511022824660013842,10667779269070491177,12133302177260401887,10426089534350706314,13492983938896196831,13564265151243515103,17658815851514835723,5616187662075725645,10744277328343403415,1965335665625993246,11100714098853017627,16089610281473756665,8421704150152203636,14361403509352975871,9674965554465004388,811786357248202922,7977722878630759270,16071396059184739737,11201824021642056068,5946122606606681614,16068918276088614992,1013881770884]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_45 : List (List Nat) := [[w59,w3,w4,w2,w23,w172],[w58,w3,w4,w2,w23,w172],[w3,w4,w2,w42,w23,w172],[w43,w3,w4,w2,w23,w172],[w3,w4,w19,w2,w23,w172],[w44,w3,w4,w2,w23,w172],[w3,w4,w541,w2,w23,w172],[w3,w4,w2,w23,w172,w170],[w542,w3,w4,w2,w23,w172],[w533,w3,w4,w2,w23,w172],[w544,w3,w115,w2,w23,w45],[w3,w4,w373,w2,w543,w23,w45],[w3,w4,w2,w543,w23,w45],[w544,w3,w4,w373,w2,w195,w45],[w544,w137,w3,w4,w373,w2,w45],[w544,w137,w3,w4,w2,w45],[w544,w58,w3,w4,w373,w2,w23],[w544,w3,w4,w373,w2,w23,w136],[w3,w4,w2,w23,w545,w45],[w544,w3,w116,w2,w23,w45],[w544,w3,w4,w2,w83,w45],[w546,w3,w4,w2,w23,w45],[w544,w303,w4,w2,w23,w45],[w59,w544,w58,w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_45 : LevelN true s13_T 6 s13_d_6_45 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 478 [76719640730275526,13360039206878838192,16148594994172153342,5263334197205467408,17327414123646352228,8421467448391194701,6302231076784705695,613860672616230926,8581402389838922975,1013545546394427137,63461017011644614,6989602122392461057,13280542459407327403,2166390610740645905,10442885580665056096,9574539662478840033,5616236940249927325,16091595782138159080,8421465842341879172,9574399155343216127,10727552401971023891,1196017228389084256,16109852770350456577,5620133246589071508,1214724732581484872,7268696794999154945,17845282589635281725,5616119579214821197,5282148655953048504,7091269909295240415,5617754871156687810,17449360442661330809,10727308659159947597,10634891603733246361,12199672568940434655,17343842328148763516,16071028062816061005,5618967170650349956,18056302449866439097,5616210071975065933,15810601743061892057,4261570747208884118,13094216346150296320,7443870558424337797,2904241273588211755,1106579066038649520,13003264093376609480,2559415734122053683,2636400978123179106,16811357308885141058,1026858145867836192,18272475116747039724,36052138317]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_46 : List (List Nat) := [[w58,w175,w3,w4,w2,w23,w45],[w175,w3,w4,w2,w23,w45],[w544,w58,w54,w4,w2,w23,w45],[w544,w54,w4,w2,w23,w45],[w544,w58,w3,w4,w2,w42,w23],[w43,w544,w58,w3,w4,w2,w23],[w544,w3,w4,w2,w23,w52,w45],[w544,w139,w3,w4,w2,w23,w45],[w544,w3,w118,w2,w23,w45],[w544,w3,w4,w2,w282,w23,w45],[w544,w3,w4,w283,w2,w23,w45],[w3,w926,w2,w547,w23,w45],[w550,w3,w926,w2,w23,w45],[w551,w3,w4,w2,w547,w23,w45],[w551,w550,w3,w4,w2,w23,w45],[w927,w3,w4,w2,w548,w23,w45],[w927,w549,w3,w4,w2,w23,w45],[w551,w3,w2,w547,w23,w45],[w551,w550,w3,w2,w23,w45],[w927,w551,w3,w2,w548,w23,w45],[w927,w549,w551,w3,w2,w23,w45],[w3,w4,w2,w548,w23,w45],[w549,w3,w4,w2,w23,w45],[w554,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_46 : LevelN true s13_T 6 s13_d_6_46 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 375 [9991343691164896758,16072902563286180934,16139016482588692644,12878994113949462948,13526881144859917500,4201280324581515163,1607214533413479647,3048356838829696223,16595185503368471775,17346807992492192991,17345150168314632269,3558521339525199437,5617967091614702467,8668849225418094471,17768756554256823155,9821775657853920845,803696754764740134,3108931946057059828,5995698698538105358,5918498068304646624,14402688068224307,6366023247816139999,6161126208997709912,11707755898731464632,13160889772235104850,6384501152064415264,14392822579143256,12271734513412887349,374733513445582047,9965893885780681246,17633040757506614495,3061186794224589389,9780175892741417002,840278206487572920,9809555361163250466,9803078872093768355,189760429944965195,11748656284865538218,9802226136258766906,144]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_47 : List (List Nat) := [[w551,w3,w2,w548,w23,w45],[w549,w551,w3,w2,w23,w45],[w554,w551,w3,w2,w23,w45],[w551,w3,w2,w23,w39,w45],[w20,w551,w3,w2,w23,w45],[w551,w3,w373,w2,w23,w45],[w58,w551,w3,w2,w23,w45],[w550,w3,w4,w2,w547,w23,w45],[w3,w18,w4,w2,w547,w23,w45],[w88,w3,w4,w2,w547,w23,w45],[w3,w689,w4,w2,w547,w23,w45],[w928,w3,w4,w2,w547,w23,w45],[w27,w3,w4,w2,w547,w23,w45],[w3,w76,w4,w2,w547,w23,w45],[w20,w3,w4,w2,w547,w23,w45],[w3,w4,w373,w2,w547,w23,w45],[w58,w3,w4,w2,w547,w23,w45],[w3,w4,w2,w929,w547,w23,w45],[w3,w4,w2,w929,w23,w45],[w930,w3,w4,w2,w547,w23,w45],[w930,w3,w4,w2,w23,w45],[w550,w3,w4,w2,w23,w39,w45],[w931,w3,w4,w2,w23,w45],[w932,w550,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_47 : LevelN true s13_T 6 s13_d_6_47 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 319 [11880370081283082168,12922289345184027229,11880312036660457473,6140804737754140206,15730502361467060659,122072955806567304,16076473316410729048,5618447305663656628,9620658232003952651,8086056877671207509,8590391242142341232,16389570167479236352,10455316659550320,122494892678017459,23122187052915486,1953156726070654835,12153142310114566880,5617352841185166554,5618949810719874907,4216979329377427323,12343786041746185990,17582093147226376515,5371248864772991821,63494120204681730,9991343688820981907,3702290985022199296,63496798830354982,627133253990]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_48 : List (List Nat) := [[w932,w3,w4,w2,w23,w45],[w27,w550,w3,w4,w2,w23,w45],[w550,w3,w76,w4,w2,w23,w45],[w58,w550,w3,w4,w2,w23,w45],[w933,w3,w2,w23,w45],[w3,w4,w2,w934,w23,w45],[w3,w4,w934,w23,w45],[w756,w3,w4,w2,w23,w45],[w756,w3,w4,w23,w45],[w3,w935,w4,w373,w2,w23],[w3,w4,w936,w2,w23,w45],[w927,w3,w4,w2,w191,w45],[w206,w927,w3,w4,w2,w23,w45],[w937,w3,w4,w2,w23,w45],[w927,w3,w4,w2,w316,w23,w45],[w927,w3,w4,w2,w73,w23,w45],[w927,w3,w4,w25,w2,w23,w45],[w3,w4,w938,w2,w23,w45],[w927,w3,w4,w2,w61,w23,w45],[w556,w927,w3,w4,w2,w23,w45],[w927,w3,w4,w2,w23,w120],[w3,w4,w373,w2,w562,w23,w45],[w3,w4,w2,w562,w23,w45],[w927,w3,w4,w373,w2,w195,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_48 : LevelN true s13_T 6 s13_d_6_48 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 386 [3611961678858052134,1518522972121371409,9274522039530245621,9359058371958071208,16149408957134398238,12885557619479158321,3593905703452574418,3111191150606942993,16365520170883605293,221013006958862945,16360217672662523972,3652617968789102081,16365520173033185310,10596416869543972385,11725827938886791984,5560585775357993656,8651859402037830186,3103808260382885931,10138339111327968102,9417284293486600889,1021072783411915426,10509482559818713931,5932009602709512071,7064858423030261875,13404015017836555051,1588410963606767026,8885030709608335969,2376578931675149535,10037952146033394911,17310515316029591819,127471884872751949,10705105027543916809,162774495400044070,306350388221894496,4137559202630474571]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_49 : List (List Nat) := [[w927,w3,w4,w2,w195,w45],[w58,w927,w3,w4,w373,w2,w23],[w58,w563,w3,w4,w2,w23,w45],[w563,w3,w4,w2,w23,w45],[w3,w4,w19,w2,w564,w23,w45],[w3,w4,w2,w564,w23,w39,w45],[w20,w3,w4,w2,w564,w23,w45],[w44,w3,w4,w2,w564,w23,w45],[w3,w4,w373,w2,w564,w23,w45],[w3,w4,w373,w564,w23,w45],[w58,w3,w4,w2,w564,w23,w45],[w58,w3,w4,w564,w23,w45],[w3,w4,w2,w939,w564,w23,w45],[w940,w3,w4,w2,w564,w23,w45],[w3,w4,w2,w564,w42,w23,w45],[w263,w3,w4,w2,w564,w23,w45],[w566,w3,w4,w2,w23,w941,w45],[w566,w3,w942,w4,w2,w23,w45],[w566,w3,w4,w2,w23,w39,w45],[w44,w566,w3,w4,w2,w23,w45],[w566,w3,w4,w373,w23,w45],[w58,w566,w3,w4,w2,w23,w45],[w58,w566,w3,w4,w23,w45],[w566,w3,w4,w2,w42,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_49 : LevelN true s13_T 6 s13_d_6_49 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 182 [5616071533559736081,14186169630292226219,7189116104901703315,437238683711211042,3585674802950627396,17675588346694558049,3946524619641871437,7248760064395050689,10540221603758291862,1052263716526377275,16085506822910854068,3081833490484500932,1203509016727229459,14186156009611899667,7595677062260875579,4943094472176939753,7185846367943413234]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_50 : List (List Nat) := [[w263,w566,w3,w4,w2,w23,w45],[w44,w3,w4,w2,w572,w45],[w3,w4,w177,w2,w23,w45],[w568,w3,w4,w2,w23,w45],[w3,w4,w373,w2,w23,w572,w45],[w58,w3,w4,w2,w23,w572,w45],[w3,w4,w2,w42,w572,w45],[w943,w3,w2,w23,w45],[w3,w4,w2,w944,w23,w45],[w945,w3,w4,w2,w23,w45],[w946,w3,w4,w2,w39,w45],[w188,w3,w4,w2,w23,w39,w45],[w20,w188,w3,w4,w2,w23,w45],[w188,w3,w4,w2,w42,w23],[w3,w4,w2,w575,w23,w45],[w576,w4,w2,w310,w23,w45],[w576,w3,w4,w19,w2,w39,w45],[w947,w3,w4,w2,w23,w39,w45],[w947,w3,w4,w2,w23,w45],[w20,w576,w3,w4,w2,w39,w45],[w20,w3,w179,w4,w2,w23,w45],[w3,w179,w4,w2,w23,w45],[w20,w576,w3,w4,w2,w23,w53],[w20,w576,w3,w4,w2,w23,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_50 : LevelN true s13_T 6 s13_d_6_50 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 333 [4522323102335234,2169198463133356299,17343610192001020134,16072968314676173901,1820740016873705156,1180998379579215886,15339091319789056537,16520344795483528961,2178023814001401473,12116413883323658720,6936675997752353704,7138499405139314210,806341901980418054,15339032392128200755,18108692848324272402,17458603245492646193,4941557902634918236,79201539468095929,12116413923468510726,3918983612092998056,2308951513990440002,15339039143753949747,7149053914303062327,15339043981044637974,5617036384681768472,4083220819979952541,2571806329921430374,12770866783862707423,10492628406854094611,20]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_51 : List (List Nat) := [[w576,w3,w4,w2,w23,w120],[w20,w44,w576,w3,w4,w2,w45],[w20,w576,w3,w4,w2,w42,w45],[w20,w263,w576,w3,w4,w2,w45],[w3,w948,w4,w2,w23,w45],[w576,w3,w115,w2,w23,w45],[w576,w3,w4,w2,w180,w23],[w576,w4,w2,w752,w23,w45],[w576,w3,w4,w2,w23,w195,w45],[w576,w3,w4,w2,w195,w45],[w137,w576,w3,w4,w2,w45],[w576,w54,w4,w2,w23,w45],[w576,w3,w4,w2,w23,w424,w45],[w576,w4,w2,w23,w202,w45],[w576,w3,w4,w2,w23,w52,w45],[w139,w576,w3,w4,w2,w23,w45],[w3,w4,w2,w23,w191,w45,w579],[w206,w3,w4,w2,w23,w579],[w583,w3,w4,w2,w23,w45],[w589,w3,w18,w4,w2,w23,w45],[w3,w18,w4,w2,w42,w23,w579],[w3,w18,w4,w2,w582,w23,w45],[w3,w4,w2,w23,w315,w45,w579],[w3,w4,w2,w949,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_51 : LevelN true s13_T 6 s13_d_6_51 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 319 [834508295471855872,17481048650882285840,13640822844406332749,2756549632707703099,3919082850185904166,16076585895125328962,3114084919948719556,2533675347367604704,13640822866641457955,1181647521681946880,17950072200236504577,11300902631514930253,10716682563156444857,10511560656880007451,2971130802951786505,4292697438903395870,3590740652856320051,2203961417357026230,16090751098629992312,13822918349112495828,804886678873950610,9418753477961899787,7507803650149491386,3110751678747061126,5618950505081659292,16491955000572854318,5642439278083392387,17396928129080981515,12876148187612872269,13441603886774379106,37832206871471266]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_52 : List (List Nat) := [[w88,w589,w3,w4,w2,w23,w45],[w88,w3,w4,w2,w42,w23,w579],[w88,w3,w4,w2,w582,w23,w45],[w3,w4,w2,w73,w23,w45,w579],[w3,w4,w25,w2,w23,w45,w579],[w3,w4,w2,w23,w94,w579],[w3,w4,w2,w23,w950,w45],[w27,w3,w4,w588,w2,w23,w45],[w27,w589,w3,w4,w2,w23,w45],[w3,w4,w2,w596,w23,w45],[w598,w3,w4,w2,w23,w45],[w3,w182,w4,w2,w23,w39,w45],[w20,w3,w182,w4,w2,w23,w45],[w3,w182,w4,w2,w42,w23],[w3,w182,w2,w596,w23,w45],[w598,w3,w182,w2,w23,w45],[w3,w182,w2,w23,w599,w45],[w3,w182,w2,w23,w39,w45],[w20,w3,w182,w2,w23,w45],[w3,w182,w2,w42,w23],[w20,w3,w4,w2,w39,w45,w579],[w3,w4,w588,w2,w23,w39,w45],[w589,w3,w4,w2,w23,w39,w45],[w3,w4,w2,w23,w184,w39,w579]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_52 : LevelN true s13_T 6 s13_d_6_52 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 419 [5620420560345539752,5616979065052442718,5618100122434794350,16088210603208138670,859710290327473636,14028878189908976863,1244136224475086987,3109214559592903903,12731687185615618236,1612751169586589874,841695876525018609,16131416613832225192,9948255816518597604,11854700237025355192,5346075239812455332,802216489958825892,3536319960380912810,9821092995524174922,9621290896408120139,5212221770500781749,13599775330607095579,1274520571259864091,5617924683715058433,6561324997262459999,17644921927895647672,6581368692818593030,5616004702766739682,9635598416340867983,11479096770780759480,9227459712472414299,6611088474131789696,16090780963179913051,17461112455887674112,5615995024698289997,17776236522617561327,5783752221073145677,17243702466954626338,423058014724833504,217825477190278914,13532960371048886704,5616472472650735118,6771409289441697951,16104578556239953968,4841666473206084613,17644898856098005057,74155679503]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_53 : List (List Nat) := [[w3,w4,w2,w23,w184,w579],[w3,w4,w2,w23,w601,w39,w45],[w3,w4,w2,w23,w601,w45],[w20,w3,w4,w2,w23,w120,w579],[w3,w4,w2,w23,w120,w579],[w20,w3,w4,w2,w23,w185,w45],[w3,w4,w2,w23,w185,w45],[w20,w589,w3,w4,w2,w23,w45],[w20,w3,w4,w2,w42,w579],[w20,w3,w4,w2,w582,w45],[w3,w4,w588,w2,w23,w951,w45],[w952,w589,w3,w4,w2,w23,w45],[w589,w3,w705,w4,w2,w23,w45],[w589,w3,w4,w2,w23,w605,w45],[w953,w589,w3,w4,w2,w23,w45],[w589,w3,w4,w2,w42,w23],[w3,w4,w2,w23,w586,w45],[w954,w3,w4,w2,w23,w45],[w3,w4,w2,w606,w23,w39,w45],[w3,w4,w606,w23,w39,w45],[w20,w3,w4,w2,w606,w23,w45],[w20,w3,w4,w606,w23,w45],[w3,w4,w2,w606,w23,w608,w45],[w607,w3,w4,w2,w606,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_53 : LevelN true s13_T 6 s13_d_6_53 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 335 [17356873367346153830,1172823078962479197,2757616802177506801,3748408720202704934,1158575610010014772,423064656873522655,513513643347371545,1172238128342152967,9249813367542374160,9285338476851879699,17294175805268560522,6770036234435788893,16167342176053695392,5616151445970552496,15014421578397904991,1026890009492529664,3531124479427675615,11279979699053436992,11555657295144682256,16963652516008902708,1229867458693804473,4903582025384902320,5617366282306727213,1022341163801684126,1369118334579389440,1243900227130384708,855948572480520212,7016944763936977739,7161622112028153443,16086932636317904950,384603739117188117,5863107151951650288,438501730643172851,1576050266387907344,19]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_54 : List (List Nat) := [[w3,w4,w955,w2,w23,w956,w45],[w3,w4,w955,w2,w23,w39,w45],[w3,w4,w955,w23,w39,w45],[w20,w3,w4,w955,w23,w45],[w3,w4,w2,w23,w609,w45],[w957,w3,w4,w2,w23,w45],[w20,w3,w4,w2,w611,w45],[w3,w4,w2,w23,w612,w39,w45],[w3,w4,w2,w23,w612,w45],[w958,w20,w3,w4,w2,w39,w45],[w20,w613,w3,w4,w2,w23,w45],[w613,w3,w4,w2,w23,w45],[w958,w20,w3,w4,w2,w23,w120],[w958,w3,w4,w2,w23,w120],[w187,w3,w4,w2,w190,w23,w45],[w187,w200,w3,w4,w2,w23,w45],[w187,w3,w4,w2,w23,w622,w45],[w187,w616,w3,w4,w2,w23,w45],[w188,w3,w4,w2,w186,w23,w45],[w188,w615,w3,w4,w2,w23,w45],[w188,w3,w4,w2,w23,w617,w45],[w43,w188,w187,w3,w4,w2,w23],[w3,w4,w2,w186,w23,w45],[w615,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_54 : LevelN true s13_T 6 s13_d_6_54 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 332 [3698974866486113040,16588259791059595488,216369643080649520,8168952731877401184,3490674477491249379,1599774748452459585,6153662089144828257,1575994063584616243,3463606150425156617,9982703726943147487,99469945411591946,6769203952852485136,1374454499842066081,6995838872322597414,17373762678331229185,16073546175626654045,1575980281982109973,2504386153186069252,3123432027479414239,13281325401783162968,5993259223995789330,1957707413572673441,5931982816748049887,1324634302972213410,11719409208098039263,16074013342090012802,3629331385737622053,12874114725644084703,11144492712863107744,813894015656888395,337375]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_55 : List (List Nat) := [[w187,w3,w4,w19,w2,w23,w45],[w187,w3,w4,w2,w23,w39,w45],[w20,w187,w3,w4,w2,w23,w45],[w44,w187,w3,w4,w2,w23,w45],[w187,w3,w4,w2,w42,w23],[w43,w187,w3,w4,w2,w23],[w200,w3,w4,w2,w190,w23,w45],[w3,w4,w2,w190,w23,w622,w45],[w616,w3,w4,w2,w190,w23,w45],[w188,w3,w60,w2,w190,w23,w45],[w188,w3,w60,w2,w23,w45],[w194,w188,w3,w2,w190,w23,w45],[w188,w3,w4,w190,w23,w39,w45],[w20,w188,w3,w4,w190,w23,w45],[w188,w3,w4,w2,w23,w628,w45],[w173,w188,w3,w4,w2,w23,w45],[w188,w3,w4,w2,w190,w42,w23],[w43,w188,w3,w4,w2,w190,w23],[w3,w18,w4,w2,w190,w23,w45],[w3,w18,w4,w190,w23,w45],[w88,w3,w4,w2,w190,w23,w45],[w88,w3,w4,w190,w23,w45],[w3,w60,w4,w2,w190,w23,w45],[w3,w60,w2,w190,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_55 : LevelN true s13_T 6 s13_d_6_55 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 265 [2355705720745385459,9393929485064992853,2728920522454065029,17560201189738960922,6769514831839216221,3629331290075291474,6048582468122015515,16101034910512254491,12988858182179863333,4268023816214410163,17953000732381724831,16079185639490376285,16074294781292805925,6771370616533615157,17921458102427049779,3881881008829453149,6784073790210137591,12889068498901805867,13773660414956925630,1949543084388998642,15984041668518816555,7160143096757482685,16072100402733904098,1571514811909864245,13385645833817364802,12924756157016530429,718664848438943216,16335165539377362399,13371959382214139378,1957706089819601570,5832929570058526491,6771771865702277800,13046833623353338628,1093015310074928625,12741440714772385669,16080994882383048930,5034772712080142917,8385128861193756148,6771238864301128731,148]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_56 : List (List Nat) := [[w3,w60,w2,w23,w45],[w959,w3,w4,w2,w190,w23,w45],[w194,w3,w2,w190,w23,w45],[w3,w31,w4,w2,w190,w23,w45],[w27,w3,w4,w2,w190,w23,w45],[w3,w76,w4,w2,w190,w23,w45],[w3,w4,w19,w2,w190,w23,w45],[w3,w4,w2,w190,w23,w39,w45],[w3,w4,w190,w23,w39,w45],[w20,w3,w4,w2,w190,w23,w45],[w20,w3,w4,w190,w23,w45],[w44,w3,w4,w2,w190,w23,w45],[w3,w4,w373,w2,w190,w23,w45],[w3,w4,w373,w190,w23,w45],[w58,w3,w4,w2,w190,w23,w45],[w58,w3,w4,w190,w23,w45],[w3,w4,w2,w192,w190,w23,w45],[w3,w4,w2,w190,w23,w628,w45],[w173,w3,w4,w2,w190,w23,w45],[w629,w3,w4,w2,w190,w23,w45],[w3,w4,w2,w190,w42,w23,w45],[w3,w4,w2,w190,w42,w23],[w43,w3,w4,w2,w190,w23],[w263,w3,w4,w2,w190,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_56 : LevelN true s13_T 6 s13_d_6_56 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 340 [15181866000756822504,16113460276895003312,6772364766764464709,5034772715445951444,12889051394920665038,3311242005963693566,17360766726976690411,16079361335705404765,6149066569602167637,17822396726849653595,13440772332303910237,13498940762315756210,7328932916183260664,18095316268321614667,16133404582773479213,1438158998663560005,10022301307842277906,3110585868684222242,2464088458754418143,17097456386597433843,7340698471530587615,6771364623030804375,6773226782939537302,6772118473858032294,15446776852723916742,3773452875814823391,8493515522337494495,16091629156175404529,9026866369864725621,6769953340214599443,1957819148880174951,16106945917341554143,1973752780365404533,4768073004302776779,6769386232496388644,17601720509233056053,16074022031476278621,17821972964302601077,8493546308694431581,16108024232184492827,17381183129005194869,9646517920819312477,6187792359857806833,17475619608717549365,6772766851964287069,12992531675523135048,17419437235016429793,7520436908109423965,18043072975447414239,16102723819422025565,17791665012450729077,6773191597627227048,933474347973020692,16070635621591766495,6769602792246867301,8195019727913423191,20149727]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_57 : List (List Nat) := [[w200,w3,w4,w2,w23,w622,w45],[w200,w616,w3,w4,w2,w23,w45],[w188,w3,w4,w2,w23,w637,w45],[w638,w188,w3,w4,w2,w23,w45],[w188,w200,w3,w4,w23,w39,w45],[w20,w188,w200,w3,w4,w23,w45],[w188,w200,w3,w4,w2,w42,w23],[w43,w188,w200,w3,w4,w2,w23],[w200,w3,w4,w2,w23,w637,w45],[w960,w200,w3,w4,w2,w23,w45],[w200,w3,w18,w4,w23,w45],[w88,w200,w3,w4,w23,w45],[w200,w3,w31,w4,w2,w23,w45],[w27,w200,w3,w4,w2,w23,w45],[w200,w3,w76,w4,w2,w23,w45],[w200,w3,w4,w2,w23,w39,w45],[w200,w3,w4,w23,w39,w45],[w20,w200,w3,w4,w23,w45],[w44,w200,w3,w4,w2,w23,w45],[w200,w3,w4,w373,w23,w45],[w58,w200,w3,w4,w2,w23,w45],[w58,w200,w3,w4,w23,w45],[w200,w3,w4,w2,w42,w23,w45],[w263,w200,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_57 : LevelN true s13_T 6 s13_d_6_57 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 249 [6769113125049406209,4217022028302249112,6769412020710901215,17626391710075589288,9646627932111594588,16329917967276465656,17049096609758650256,1827881550279630320,13800681882320321419,10799432972977091344,12830370556741300722,17487673833642048160,10799509520150903133,12836581327074669748,13405985434689122480,17369074647935955634,7114142256775391581,1381366950323882843,6769766969424270303,12732435574784647033,2463717733199487728,17945449866696796939,18056583681227856221,14510022627648584029,2973513905971737375,10799589429093307033,10530463813105032862,17960553357572955947,795551596612766612,17343826021138907443,6769255005828000093,185]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_58 : List (List Nat) := [[w188,w3,w4,w2,w622,w39,w45],[w44,w188,w3,w4,w2,w622,w45],[w188,w3,w4,w623,w2,w23,w45],[w624,w188,w3,w4,w2,w23,w45],[w188,w3,w4,w2,w42,w23,w622],[w188,w3,w4,w2,w42,w622],[w43,w188,w3,w4,w2,w23,w622],[w188,w3,w4,w2,w23,w172,w622],[w44,w3,w4,w2,w622,w45],[w3,w4,w623,w2,w23,w45],[w624,w3,w4,w2,w23,w45],[w3,w4,w373,w2,w23,w622,w45],[w58,w3,w4,w2,w23,w622,w45],[w3,w4,w2,w42,w622,w45],[w188,w3,w4,w2,w625,w23,w45],[w626,w188,w3,w4,w2,w23,w45],[w188,w616,w3,w4,w2,w39,w45],[w188,w616,w3,w4,w2,w42],[w3,w4,w2,w625,w23,w45],[w626,w3,w4,w2,w23,w45],[w616,w3,w18,w4,w2,w23,w45],[w88,w616,w3,w4,w2,w23,w45],[w27,w616,w3,w4,w2,w45],[w616,w3,w4,w2,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_58 : LevelN true s13_T 6 s13_d_6_58 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 288 [7714142280330786271,1395538778859418153,16078697475630850571,1153959519154205237,11422781402953388033,536531506924906811,16216054952286117367,8830014669803890225,16254697291122875927,12287546434581819568,1121670380103274008,10783270492932282233,2636477010705190098,5358703539993934082,6769813897856803073,2404062697108935352,1776070867535395138,11054967954276234719,17357040321029705952,12153005539114388061,9665393595499225571,4612287524489083050,6769755640013261582,6768974724032267162,2534166715595697082,11791268437464838962,16082548758354398763,900168004214181]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_59 : List (List Nat) := [[w3,w4,w646,w2,w23,w45],[w188,w3,w4,w2,w23,w191,w45],[w206,w188,w3,w4,w2,w23],[w43,w188,w3,w18,w4,w2,w23],[w961,w3,w4,w2,w23,w45],[w188,w3,w4,w2,w23,w315,w45],[w43,w88,w188,w3,w4,w2,w23],[w188,w3,w4,w2,w630,w23,w45],[w32,w188,w3,w4,w2,w23,w45],[w962,w3,w4,w2,w23,w45],[w188,w3,w4,w2,w73,w23,w45],[w188,w3,w4,w25,w2,w23,w45],[w188,w3,w4,w2,w23,w94],[w43,w27,w188,w3,w4,w2,w23],[w188,w3,w4,w2,w61,w23,w45],[w556,w188,w3,w4,w2,w23,w45],[w188,w3,w4,w2,w23,w74,w45],[w188,w3,w4,w2,w201,w23,w45],[w3,w4,w2,w201,w23,w45],[w188,w3,w4,w19,w2,w39,w45],[w188,w3,w4,w19,w2,w42],[w963,w3,w4,w2,w23,w39,w45],[w188,w574,w3,w4,w2,w23,w45],[w574,w3,w4,w2,w23,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_59 : LevelN true s13_T 6 s13_d_6_59 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 286 [13441699765805263659,11651571676674216178,6769392119750670882,6769254790774251498,10427486778657215146,9419560549118699140,11952435307477667480,16087339314051223035,13105461025468300965,1381094952156808704,5034891459185362481,13011377292652389552,17894453972994932931,17453484155583224157,4927141770810575709,804918781304613430,3136505538666703522,17391597682759168555,795772321735428701,11265155824990839339,7593828416824447257,1207269536585478841,5818011141197748315,6770673055942972807,16078169152950781563,16169125743317354677,16072174294696418801,6772673871114795445,18326799510005997426,19302969766855981,1328334505709886967,8912052038]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_60 : List (List Nat) := [[w574,w3,w4,w2,w23,w45],[w20,w188,w3,w4,w2,w39,w45],[w188,w3,w4,w2,w42,w23,w39],[w43,w188,w3,w4,w2,w23,w39],[w43,w188,w3,w4,w2,w39],[w188,w3,w4,w2,w23,w184,w39],[w188,w3,w4,w2,w23,w184],[w633,w188,w3,w4,w2,w23,w39],[w20,w178,w3,w4,w2,w23,w45],[w188,w178,w3,w4,w2,w23,w45],[w178,w3,w4,w2,w23,w45],[w20,w204,w3,w4,w2,w23,w45],[w20,w188,w3,w4,w2,w23,w53],[w20,w188,w3,w4,w2,w23,w120],[w188,w3,w4,w2,w23,w120],[w20,w44,w188,w3,w4,w2,w45],[w20,w188,w3,w4,w2,w42,w23],[w20,w188,w3,w4,w2,w42,w45],[w20,w188,w3,w4,w2,w42],[w43,w20,w188,w3,w4,w2,w23],[w20,w263,w188,w3,w4,w2,w45],[w188,w964,w3,w4,w2,w23,w45],[w964,w3,w4,w2,w23,w45],[w188,w3,w115,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_60 : LevelN true s13_T 6 s13_d_6_60 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 296 [2383005852814042182,6770799324224775238,16232765251162934261,18112907329281062576,891139537568622047,12488191963500139,18029562502982435295,9646688370354488925,17776237102706458911,1611718138444176221,17972008033052594409,10860792574493305693,16126086184930141663,6769256720525816773,4928844405456040284,16096446860771240582,6986788802925577157,17925979617063908831,16121864097722506333,6769950348868910277,16111262290767901148,10469846525880089957,8719131542085328372,11485832261593043383,7019142665037803705,16112575395633129825,18112907657620756421,7717416998062290399,14258126584087535092,16743814717397294581,14258374833481827807,12852708595563519487,17830559780347524575,2116112201295137117,12951162717485315551,4558149001775898102,1004368231784734201,2531324852298860279,13289576527875556914,6769671608239620786,12911947287926846409,11574192898]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_61 : List (List Nat) := [[w43,w44,w188,w3,w4,w2],[w188,w3,w4,w2,w23,w195,w45],[w188,w3,w4,w2,w195,w45],[w137,w188,w3,w4,w2,w45],[w188,w3,w4,w2,w23,w424,w45],[w188,w3,w4,w2,w23,w52,w45],[w139,w188,w3,w4,w2,w23,w45],[w188,w4,w2,w42,w23,w202],[w203,w188,w4,w2,w42,w23],[w188,w3,w4,w2,w42,w23,w52],[w139,w188,w3,w4,w2,w42,w23],[w188,w199,w3,w4,w2,w23],[w3,w4,w657,w2,w23,w191,w45],[w28,w3,w4,w657,w2,w23,w45],[w206,w3,w4,w657,w2,w23,w45],[w3,w18,w4,w656,w2,w23,w45],[w3,w4,w965,w2,w23,w45],[w3,w4,w657,w19,w2,w23,w45],[w3,w4,w657,w2,w23,w39,w45],[w20,w3,w4,w657,w2,w23,w45],[w44,w3,w4,w657,w2,w23,w45],[w3,w4,w657,w373,w2,w23,w45],[w58,w3,w4,w657,w2,w23,w45],[w3,w4,w657,w2,w42,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_61 : LevelN true s13_T 6 s13_d_6_61 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 251 [17295712492913029344,9430352205927800651,2310643021169253874,10499994098376334369,17346064171332492793,65651143259842909,10716682563154055275,16181592587388188955,13984513974968115089,16076265116061878677,12868671911729706917,10500436342913704125,18090397671763493008,17317758276276910848,9646429052980972893,5093605765379804661,6771513099059853631,2179827285610520424,14258148342970572603,2672558583269121520,2622545467177194022,9959382781363711125,13144222427202856565,2700735862460846384,9033644381362529829,18073215334904923474,3828733863574605149,39773363698]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_62 : List (List Nat) := [[w263,w3,w4,w657,w2,w23,w45],[w3,w966,w18,w2,w23,w45],[w3,w18,w2,w23,w315,w45],[w3,w18,w2,w316,w23,w45],[w88,w3,w18,w2,w23,w39,w45],[w88,w44,w3,w18,w2,w23,w45],[w88,w3,w18,w2,w23,w45,w136],[w88,w3,w18,w2,w23,w45,w266],[w43,w88,w3,w18,w2,w23,w45],[w3,w4,w2,w23,w191,w45,w967],[w206,w3,w4,w2,w23,w191,w45],[w43,w3,w18,w4,w2,w191,w45],[w3,w76,w2,w23,w191,w45],[w3,w4,w19,w2,w191,w45],[w3,w4,w373,w2,w23,w191,w45],[w3,w4,w2,w23,w191,w45,w136],[w59,w3,w4,w2,w23,w191,w45],[w58,w3,w4,w2,w23,w191,w45],[w43,w3,w4,w2,w191,w45],[w3,w4,w2,w23,w578,w45],[w3,w4,w2,w23,w205,w45],[w3,w4,w2,w23,w205],[w662,w3,w4,w2,w23,w45,w136],[w28,w206,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_62 : LevelN true s13_T 6 s13_d_6_62 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 322 [3121751991555260961,9606936356583004757,13234540504688505055,13645328216191699620,11869284284891002999,12040522539093108874,15745908621648112328,13022243903519940085,1366702593628561284,6769316252243570971,1035257042387944445,13899761097429124809,8207211580569758576,12990429796850174122,16564108334415786162,16082647920298103153,8649753789973205733,17608614884048498991,6771747051751425136,16123433206989844846,9805171479454980325,13105214266449529611,16563978789771620208,9934182056477122968,3509308162982771338,10439788199417341407,9982752128741040353,13395358493620903562,14028908450559562896,1290454752896618685,837209905270220830,10008651618174901785,7821821572171062775,3462263673]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_63 : List (List Nat) := [[w28,w3,w18,w4,w2,w45,w266],[w43,w28,w3,w18,w4,w2,w45],[w3,w115,w2,w23,w45],[w20,w28,w3,w4,w2,w45],[w3,w4,w2,w785,w45],[w968,w3,w4,w2,w45],[w3,w969,w4,w2,w23,w39,w45],[w44,w3,w969,w4,w2,w23,w45],[w3,w659,w18,w4,w2,w23,w45],[w43,w206,w3,w18,w4,w2,w23],[w206,w3,w970,w4,w2,w23,w45],[w206,w3,w4,w2,w23,w971,w45],[w206,w3,w659,w4,w2,w23,w45],[w27,w206,w3,w2,w23,w45],[w206,w3,w4,w19,w2,w23,w45],[w206,w3,w4,w2,w23,w39,w45],[w20,w206,w3,w4,w2,w23,w45],[w44,w206,w3,w4,w2,w23,w45],[w206,w3,w4,w373,w2,w23],[w59,w206,w3,w4,w2,w23],[w206,w3,w4,w2,w42,w23],[w43,w206,w3,w4,w2,w23],[w3,w691,w18,w2,w23,w45],[w3,w18,w2,w73,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_63 : LevelN true s13_T 6 s13_d_6_63 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 341 [922778259442310785,16149401078355964392,2162259016282218113,8072477518217834979,16720653951916118839,10511696152388350129,16725825756903563051,16365545631264611857,16144133813551661071,16131434213846048385,17915678596819893989,6769125806506769757,3155767020535275278,9857133953864511896,4225881186677332751,2017152975775119491,12768709853730371039,1482554194541984140,12018224345558409068,6871913250369749008,17716933982782452851,9910500370894070918,9177756499363083449,804912184235193823,13012195604179949960,16564040466368433648,4907685453735353855,10995699813786848792,18155663285495640607,17783324690352123741,9830426666565619549,4903307542842116875,17716896355417266457,3136853165286055412,13451959475864821240,8659062516074500785,476890208438136]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_64 : List (List Nat) := [[w3,w18,w2,w23,w94,w45],[w27,w3,w18,w19,w2,w23,w45],[w27,w44,w3,w18,w2,w23,w45],[w27,w3,w18,w2,w23,w45,w136],[w59,w27,w3,w18,w2,w23,w45],[w43,w27,w3,w18,w2,w23,w45],[w3,w18,w47,w2,w23,w45],[w3,w18,w2,w61,w23,w45],[w3,w18,w2,w23,w74,w45],[w3,w18,w76,w19,w2,w23,w45],[w3,w18,w76,w2,w23,w39,w45],[w20,w3,w18,w76,w2,w23,w45],[w44,w3,w18,w76,w2,w23,w45],[w3,w18,w76,w2,w42,w23],[w43,w3,w18,w76,w2,w23],[w3,w18,w4,w19,w2,w42,w45],[w263,w3,w18,w4,w19,w2,w45],[w3,w18,w4,w23,w39,w45,w136],[w59,w3,w18,w4,w23,w39,w45],[w43,w3,w18,w4,w2,w39,w45],[w3,w18,w4,w2,w23,w53],[w3,w18,w4,w2,w23,w120],[w20,w3,w18,w4,w23,w45,w136],[w20,w3,w18,w4,w2,w42,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_64 : LevelN true s13_T 6 s13_d_6_64 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 295 [17716913026447358920,9833515344334811583,30945150435474115,16100939174211775992,16122321920477266694,6349601541585077254,495161825356491608,12283392534016197973,4903848799760746207,9644747634081540907,8192534835359673848,16108539000250038951,495239727296509248,11594265970298249086,103004336099560058,8620010610518748664,1648221170906000888,7924935526016838787,18304562962312853313,12805711623454679405,1979083664563834433,13437082819498870495,1648055152531322737,896618681718002100,17816485368965068556,14371198496626475117,6560847927863986032,1648143113481805687,4679546635642859576,1006450535308007135,18092894016259955464,1004890815222116583,10511243982547913480,4661349519322935475,826247865922188996,13189878364689708908,8722094820499026097,1945750439015116983,7923743893508681207,16087260247103570897,3606]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_65 : List (List Nat) := [[w44,w3,w18,w115,w2,w23,w45],[w44,w3,w18,w4,w2,w45,w266],[w43,w44,w3,w18,w4,w2,w45],[w3,w18,w4,w2,w195,w45],[w137,w3,w18,w4,w2,w23,w45],[w137,w3,w18,w4,w2,w45],[w3,w18,w4,w2,w42,w23,w136],[w3,w18,w4,w2,w83,w23,w45],[w3,w18,w4,w2,w83,w45],[w117,w3,w18,w4,w2,w45],[w3,w18,w4,w2,w150,w23,w45],[w3,w18,w4,w268,w2,w23,w45],[w43,w58,w3,w18,w4,w2,w23],[w3,w4,w2,w23,w584,w45],[w3,w18,w4,w2,w23,w52,w45],[w3,w18,w4,w23,w52,w45],[w139,w3,w18,w4,w23,w45],[w972,w3,w18,w4,w2,w23,w45],[w972,w3,w4,w2,w23,w45],[w152,w3,w18,w4,w2,w23,w45],[w3,w18,w209,w4,w2,w23,w45],[w3,w209,w4,w2,w23,w45],[w3,w18,w4,w2,w282,w23,w45],[w3,w18,w4,w2,w145,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_65 : LevelN true s13_T 6 s13_d_6_65 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 331 [17716887205633193895,13319631051893599734,10378951137956666224,8361807308256643959,16069700257880181379,810391605817423861,12733868391820630859,16144156377859797428,12745385651950555312,3966293729415836849,13717389308169754383,7922308962106538147,2158366870921268417,4682852868476637001,4316101019432082267,14798252297404826732,17586393896314998619,17502983886208967277,17695170099084737472,17831655582783233373,6770098208409902429,16564012663568042671,2740693119402740279,16265465293858725670,4873929535495695857,1103928658339410241,18309067150829593015,12912068308021091136,1126382659441946097,7922437434172481975,13447945362775677921,3696060131052679648,12805066305213345977,12153674026738795697,12127763082207377988,17465628719939182407,14419221946431561665,1415338114349469350,2300598322098096177,14345899318190304764,8420160026304]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_66 : List (List Nat) := [[w88,w3,w973,w4,w2,w23,w45],[w3,w974,w4,w2,w23,w45],[w3,w966,w4,w2,w23,w39,w45],[w44,w3,w966,w4,w2,w23,w45],[w58,w3,w966,w4,w2,w23,w45],[w3,w966,w4,w2,w42,w23,w45],[w263,w3,w966,w4,w2,w23,w45],[w88,w3,w4,w2,w23,w87],[w975,w88,w3,w4,w2,w23],[w44,w3,w4,w2,w315,w45],[w3,w4,w2,w23,w315,w45,w136],[w58,w3,w4,w2,w23,w315,w45],[w3,w4,w2,w42,w315,w45],[w3,w4,w2,w23,w87,w45],[w3,w4,w2,w23,w87],[w3,w4,w2,w23,w679,w45],[w680,w3,w4,w2,w23,w45,w136],[w59,w680,w3,w4,w2,w23,w45],[w3,w4,w2,w871,w39,w45],[w62,w4,w2,w23,w45],[w212,w3,w4,w19,w2,w23,w45],[w212,w3,w4,w2,w23,w39,w45],[w20,w212,w3,w4,w2,w23,w45],[w212,w44,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_66 : LevelN true s13_T 6 s13_d_6_66 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 358 [2981631878673162579,1240341159606757678,2250554865001542179,17894167270948710330,1983006215749744609,5270661678715628370,5412001957005107538,13362480156885514059,5411935271666815412,4254805919148033204,13190041730370194235,1767142645027249780,13221145401588084209,17881225077012173684,12857201489679061613,5267815291927687498,8684940210767525659,13269538625256844791,7090666117527376305,9981977463567474578,13413654389293522554,16672921718483063956,10511766417050563761,16698606311445440223,16315970932577869329,9884035753860536651,7924443150302218887,2244726942630758898,7922116990360555332,16316594711367354387,2552966943978979343,10752026641094096607,17560579718843546427,3954033081651393389,3705892082465312248,11776346468671238555,4858813478962328025,6011728332959702812,3954027491932975531,13]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_67 : List (List Nat) := [[w212,w3,w4,w2,w42,w23],[w43,w212,w3,w4,w2,w23],[w976,w88,w3,w4,w2,w23,w45],[w3,w4,w2,w316,w977,w23,w45],[w3,w4,w2,w316,w23,w39,w45],[w44,w3,w4,w2,w316,w23,w45],[w3,w4,w2,w316,w23,w136],[w58,w3,w4,w2,w316,w23],[w3,w4,w2,w316,w23,w978,w45],[w976,w3,w4,w2,w316,w23,w45],[w88,w3,w4,w19,w2,w42,w45],[w263,w88,w3,w4,w19,w2,w45],[w88,w3,w4,w23,w39,w45,w136],[w59,w88,w3,w4,w23,w39,w45],[w43,w88,w3,w4,w2,w39,w45],[w88,w3,w4,w2,w23,w53],[w88,w3,w4,w2,w23,w120],[w20,w88,w3,w4,w23,w45,w136],[w20,w88,w3,w4,w2,w42,w45],[w88,w44,w3,w115,w2,w23,w45],[w88,w44,w3,w4,w2,w45,w266],[w43,w88,w44,w3,w4,w2,w45],[w88,w3,w4,w2,w195,w45],[w88,w137,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_67 : LevelN true s13_T 6 s13_d_6_67 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 254 [1121872298633985721,12835007773042336154,14082185623932314097,907770753984876745,13092211247963103035,7924944516471111957,5443185413012774819,3563675947882840259,17959852698229213712,2125950495782696717,1017051556799073160,5411999264760498584,3568173724749566990,4680030601273635017,6588897115752052447,7922758954997874911,6985506192465780500,2121496583492811579,15053012894396402500,5412001958461749105,8194586191489787659,5106925523350644491,14082177490996899058,2800978979949145584,3798509681013520950,13020397450596638539,13330820996797609137,3551990668893555569,2318513331]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_68 : List (List Nat) := [[w88,w137,w3,w4,w2,w45],[w88,w3,w4,w2,w42,w23,w136],[w88,w3,w4,w2,w83,w23,w45],[w88,w3,w4,w2,w83,w45],[w117,w88,w3,w4,w2,w45],[w88,w3,w4,w2,w150,w23,w45],[w88,w3,w4,w268,w2,w23,w45],[w43,w88,w58,w3,w4,w2,w23],[w3,w4,w2,w23,w979,w45],[w88,w3,w4,w2,w23,w52,w45],[w88,w3,w4,w23,w52,w45],[w139,w88,w3,w4,w23,w45],[w3,w4,w2,w318,w23,w45],[w88,w152,w3,w4,w2,w23,w45],[w319,w3,w4,w2,w23,w45],[w88,w3,w4,w2,w282,w23,w45],[w88,w3,w4,w2,w145,w23,w45],[w3,w4,w980,w2,w23,w45],[w685,w3,w4,w2,w23,w45],[w3,w4,w981,w2,w23,w45],[w3,w4,w982,w373,w2,w23,w45],[w58,w3,w4,w982,w2,w23,w45],[w3,w4,w373,w2,w630,w23,w45],[w58,w3,w4,w2,w630,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_68 : LevelN true s13_T 6 s13_d_6_68 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 358 [813774167063246003,1953237945398545163,17297845730656586571,4067723195033092717,16076496307066400243,14798261868073632326,7923035568944296975,1135502980536193876,6583081083809530100,1662469137729713167,6772304686738370791,15140523416229046237,5418194500123975159,12737319135319901363,13441701949462439089,12772565561208616116,11762319066344931604,3777956273579367336,1953209502674301967,11652799172060621363,1960312642331439354,5412002165567474459,2440752104964557579,5371247236479329918,1982789111564171850,5442075027824069255,5418133038012084458,7947712177958570824,119523135881222939,2497430772100004487,16895361919916521059,5275513013480484336,12152979151469291412,16080421561488348089,10695470949361723462,313607336816]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_69 : List (List Nat) := [[w3,w4,w2,w983,w23,w45],[w3,w4,w984,w2,w23,w45],[w58,w32,w3,w4,w2,w23,w45],[w3,w4,w2,w985,w23,w45],[w986,w3,w4,w2,w23,w45],[w3,w691,w4,w2,w73,w23,w45],[w3,w691,w4,w25,w2,w23,w45],[w3,w691,w4,w2,w23,w94,w45],[w27,w688,w3,w4,w2,w23,w45],[w27,w669,w3,w4,w2,w23,w45],[w688,w3,w4,w2,w23,w45],[w669,w3,w4,w2,w23,w45],[w3,w987,w4,w2,w23,w45],[w3,w691,w4,w19,w2,w23,w45],[w44,w3,w691,w4,w2,w23,w45],[w3,w691,w4,w373,w2,w23,w45],[w58,w3,w691,w4,w2,w23,w45],[w3,w691,w4,w2,w42,w23,w45],[w3,w4,w25,w2,w73,w23,w45],[w3,w4,w2,w73,w23,w45,w988],[w3,w4,w2,w73,w23,w94,w45],[w3,w4,w2,w73,w320,w23,w45],[w989,w3,w4,w2,w73,w23,w45],[w3,w115,w2,w73,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_69 : LevelN true s13_T 6 s13_d_6_69 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 350 [8327213111780582950,8830013378567274721,8577518017963115294,12150967045192494336,2479025380891034083,13205806524447369862,2702161853176745456,2748801532022939512,14154233852572750424,7012396150493303429,7923543797977990879,9665410726684450740,12837867624123738282,15592066689600351728,6995817065636368036,16065992566458455113,7184279717757087220,6969667425214325346,4292978700132165137,2446701378120344402,7925568843778695781,16074633590728724485,599918691728302678,9340897136395576146,7923952994989760952,17336893264398573381,13001319861479177105,8599306165239765238,13293266532977480376,1045600041717379767,12931859494374770567,110593]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_70 : List (List Nat) := [[w3,w4,w19,w2,w73,w23,w45],[w3,w4,w373,w2,w73,w23,w45],[w3,w4,w373,w73,w23,w45],[w3,w4,w2,w73,w23,w45,w136],[w59,w3,w4,w2,w73,w23,w45],[w58,w3,w4,w2,w73,w23,w45],[w58,w3,w4,w73,w23,w45],[w3,w4,w2,w214,w73,w23,w45],[w3,w4,w2,w214,w23,w45],[w3,w4,w2,w73,w23,w45,w697],[w696,w3,w4,w2,w73,w23,w45],[w698,w3,w4,w2,w73,w23,w45],[w698,w3,w4,w2,w23,w45],[w3,w4,w2,w73,w42,w23,w45],[w43,w3,w4,w2,w73,w23,w45],[w3,w4,w25,w2,w23,w45,w988],[w3,w4,w25,w2,w23,w94,w45],[w3,w4,w25,w2,w553,w23,w45],[w3,w76,w25,w2,w23,w45],[w44,w3,w4,w25,w2,w23,w45],[w3,w4,w990,w2,w23,w45],[w3,w4,w25,w2,w23,w45,w991],[w699,w3,w4,w25,w2,w23,w45],[w699,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_70 : LevelN true s13_T 6 s13_d_6_70 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 307 [1400039453307902483,13218310213851246065,16076574196602798770,9242527844634048854,7924439874800578999,1764380669828510133,14226292538415641748,1459590354543782729,16076591788774764820,16076528330337269872,4733594812772630102,16076618490295184881,17416106814531069552,6259744086029788941,7412659537155560346,7924452253863999488,16090612559595114933,5904698796750172518,4155295655957786105,5904704630326497171,3922057374154956571,17903094067956658971,1100320066901067373,9513412157160419632,1948681067696338040,13143438374579308423,3122422489731346864,1979126060476983339,1911644373702336283,12191448303759926803,10667752705341208846,10498244320722792715,1459600210050550539,749532200540123411]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_71 : List (List Nat) := [[w3,w4,w25,w373,w23,w45],[w3,w4,w25,w2,w23,w45,w136],[w58,w3,w4,w25,w2,w23,w45],[w58,w3,w4,w25,w23,w45],[w3,w4,w25,w2,w42,w23,w45],[w43,w3,w4,w25,w2,w23,w45],[w3,w4,w2,w992,w23,w45],[w3,w4,w993,w2,w23,w45],[w27,w3,w4,w2,w23,w321,w45],[w693,w27,w3,w4,w2,w23,w45],[w27,w3,w4,w2,w23,w94,w136],[w3,w4,w2,w23,w94,w994,w45],[w3,w4,w2,w23,w94,w321,w45],[w3,w4,w2,w23,w321,w45],[w693,w3,w4,w2,w23,w94,w45],[w693,w3,w4,w2,w23,w45],[w3,w4,w2,w23,w94,w136],[w58,w3,w4,w2,w23,w94],[w27,w556,w3,w2,w23,w45],[w27,w3,w76,w2,w42,w23],[w43,w27,w3,w76,w2,w23],[w3,w4,w2,w703,w23,w45],[w27,w137,w3,w4,w2,w45],[w27,w3,w4,w373,w2,w23,w136]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_71 : LevelN true s13_T 6 s13_d_6_71 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 397 [12758206585227447083,9345163501329495104,16075993453294207159,13295385521899739877,1953167005564956145,7925322552686195723,7412806458628174710,17344704619428384957,16087729124005373549,2750339795164985958,2168387154650130470,12853943047621304729,10685139866037682354,4712574956286744849,7922265038043457537,466283715066334037,3593608667365021569,17716921404507386100,8140972067437179135,16074494992134184602,6983130774484816246,798282041743017506,834116867073313604,16080957955391748363,10426027235669504006,3099170194003657792,1986335448825895305,9532162838633755167,1953342001702587150,8633531769388551111,539261005583121063,8675867422680473463,2748885660603545351,5412099298146914075,12931768657370618699,5446058333254077233,807125214263374259,1054719726065309407,1949495753575559603,1256600068388575]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_72 : List (List Nat) := [[w27,w3,w4,w2,w23,w82,w45],[w3,w4,w2,w23,w82,w45],[w27,w3,w4,w2,w83,w45],[w27,w63,w3,w4,w2,w23,w45],[w63,w3,w4,w2,w23,w45],[w59,w27,w58,w3,w4,w2,w23],[w995,w3,w4,w2,w23,w45],[w43,w27,w58,w3,w4,w2,w23],[w27,w3,w4,w2,w23,w52,w45],[w27,w139,w3,w4,w2,w23,w45],[w27,w3,w4,w2,w282,w23,w45],[w27,w3,w4,w283,w2,w23,w45],[w3,w76,w4,w704,w2,w23,w45],[w48,w3,w76,w4,w2,w23,w45],[w3,w76,w4,w47,w2,w42,w23],[w3,w4,w704,w2,w23,w45],[w48,w3,w4,w2,w23,w45],[w3,w4,w47,w19,w2,w23,w45],[w3,w4,w47,w2,w23,w39,w45],[w20,w3,w4,w47,w2,w23,w45],[w44,w3,w4,w47,w2,w23,w45],[w3,w4,w47,w373,w2,w23,w45],[w58,w3,w4,w47,w2,w23,w45],[w3,w4,w47,w2,w42,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_72 : LevelN true s13_T 6 s13_d_6_72 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 339 [2756476061601711536,3460365681672249126,40938052023002016,4308841214429668356,13073382258037214267,4900861521156912863,3751252671241082864,4225328791729210282,7489842510840795403,7921835932950328271,16088949090010656855,11773014316489423958,1987293851770175802,7412895772033818395,6565516940384530636,12771347847481868529,7922308425973132784,10110322911868280646,9274432115788746522,6380053340063367482,6580244332601510534,2497430772100002907,13147941403015852307,1056595944145051827,10838247936497252063,17357607587224092626,10911650661629976685,16120474313699572539,16071988584263126577,6859509823817463926,8565601499728533506,1760329253909982719,17379395488692231995,5219093777566808173,10911648462596555231,11140877719581329119,6450652718472529631,7058605791369703674,242810]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_73 : List (List Nat) := [[w3,w4,w47,w2,w42,w23],[w43,w3,w4,w47,w2,w23],[w263,w3,w4,w47,w2,w23,w45],[w3,w76,w4,w2,w61,w42,w23],[w996,w3,w4,w2,w61,w23,w45],[w3,w116,w2,w61,w23,w45],[w3,w4,w19,w2,w61,w23,w45],[w3,w4,w2,w61,w23,w39,w45],[w20,w3,w4,w2,w61,w23,w45],[w44,w3,w4,w2,w61,w23,w45],[w3,w4,w373,w2,w61,w23,w45],[w3,w4,w373,w61,w23,w45],[w58,w3,w4,w2,w61,w23,w45],[w58,w3,w4,w61,w23,w45],[w3,w4,w2,w708,w61,w23,w45],[w217,w3,w4,w2,w61,w23,w45],[w3,w4,w2,w61,w42,w23,w45],[w3,w4,w2,w61,w42,w23],[w43,w3,w4,w2,w61,w23],[w263,w3,w4,w2,w61,w23,w45],[w556,w3,w76,w4,w2,w42,w23],[w556,w3,w997,w4,w2,w23,w45],[w556,w3,w4,w2,w23,w998,w45],[w556,w3,w4,w999,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_73 : LevelN true s13_T 6 s13_d_6_73 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 284 [14524596716249750460,14341396063111040699,1767345905145347771,8350715525937458673,4266067688146322359,7922874372354448670,4256952192020994944,743472642953502481,8103131708738771900,962518881504749659,9825594006894762795,4733450806407207707,12929254381709029812,1394849936129623775,6618160583782904083,495370043005613791,3464134003542908683,7922346707282128369,13296228863992848153,5225781137814295985,9843044239188275642,5285848665768437828,4138231205065364571,17704065230354576819,4204512629174323565,13744627688330867825,9718567949639380465,7925076264201811018,1411561177136893944,17705747890386015967,7923436703857606560,12737785332558945232,11533173935928012277,13362308328998609136,12732541534002524596,132]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_74 : List (List Nat) := [[w556,w3,w4,w2,w23,w39,w45],[w44,w556,w3,w4,w2,w23,w45],[w556,w3,w4,w373,w23,w45],[w58,w556,w3,w4,w2,w23,w45],[w58,w556,w3,w4,w23,w45],[w556,w3,w4,w2,w42,w23,w45],[w263,w556,w3,w4,w2,w23,w45],[w44,w3,w76,w4,w2,w74,w45],[w3,w76,w4,w218,w2,w23,w45],[w75,w3,w76,w4,w2,w23,w45],[w3,w76,w4,w2,w42,w74],[w44,w3,w4,w2,w74,w45],[w3,w4,w218,w2,w23,w45],[w75,w3,w4,w2,w23,w45],[w3,w4,w373,w2,w23,w74,w45],[w58,w3,w4,w2,w23,w74,w45],[w3,w4,w2,w42,w74,w45],[w3,w76,w4,w2,w395,w23,w45],[w3,w396,w76,w4,w2,w23,w45],[w875,w3,w76,w4,w2,w39,w45],[w875,w3,w76,w4,w2,w42],[w3,w4,w2,w395,w23,w45],[w3,w396,w4,w2,w23,w45],[w875,w3,w4,w2,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_74 : LevelN true s13_T 6 s13_d_6_74 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 325 [4056580384667066131,13369367894170051713,9635745609832894900,11045952589797789336,13204891706801912411,577321125253523844,9842299808894376760,8194681558095407152,7923935621850075504,4522875566921609,3594166613527460191,8830016670518683174,796601966373064215,17359820076594337503,8840447635846900077,16221542575332456719,10450736772634253570,1986212456205574049,11055757476907939975,8653767131487396097,13094577280120277416,16174555914742361584,410312842716737008,3665649013005260208,16404546524498771455,17465628150121705473,1202711285172208685,12746032130128088625,1257360876532400944,7353224]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_75 : List (List Nat) := [[w3,w4,w2,w219,w23,w45],[w3,w76,w4,w19,w2,w39,w45],[w3,w76,w4,w19,w2,w42],[w1000,w3,w4,w2,w23,w45],[w43,w3,w76,w4,w2,w39],[w3,w76,w4,w2,w23,w184],[w3,w4,w101,w2,w23,w45],[w3,w76,w4,w2,w23,w120],[w20,w44,w3,w76,w4,w2,w45],[w20,w3,w76,w4,w2,w42,w45],[w20,w3,w76,w4,w2,w42],[w3,w4,w323,w2,w23,w45],[w43,w44,w3,w76,w4,w2],[w3,w76,w4,w2,w195,w45],[w137,w3,w76,w4,w2,w45],[w3,w76,w4,w2,w23,w52,w45],[w139,w3,w76,w4,w2,w23,w45],[w3,w76,w4,w2,w42,w23,w202],[w221,w3,w76,w2,w42,w23],[w3,w76,w4,w2,w42,w23,w52],[w139,w3,w76,w4,w2,w42,w23],[w1001,w3,w4,w2,w23,w45],[w715,w3,w4,w2,w23,w45],[w3,w717,w4,w2,w23,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_75 : LevelN true s13_T 6 s13_d_6_75 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 446 [103004870926877151,1123330904394343515,17973287635036811539,15523329189624835571,1010407217534729567,16068861695849367263,2738263851336003862,5346075686971548770,17484908304276842404,17800396131140630381,2408846470605162605,8102460650472014055,13410060050917852895,8390671060319211121,5022681431210581908,4072149559912921674,12024464155390652691,9718653048160476019,11423063344624147906,8194195762694919947,7922015222404577806,16094581142264152378,7923422598018266278,8105546831528124202,1648055519702648543,7328009563690366836,13048862849882538594,11838328530336751109,17692073889943220704,17336289010594250571,7924620063466836845,1832394884749299048,8083523385781481657,8969039574894576398,2985315966692422073,10417072232767459513,1966689543328816910,10928126013669291176,1977557135560249785,8727544686481982652,1112662888141418505,8795376600307407642,9674963569847256859,7072415457112893610,9846802889283962436,16307805024288846376,2389906031323540976,1269227371]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_76 : List (List Nat) := [[w20,w3,w717,w4,w2,w23,w45],[w3,w717,w4,w2,w42,w23],[w3,w4,w2,w124,w1002,w23,w45],[w1003,w3,w4,w2,w124,w23,w45],[w3,w4,w2,w124,w23,w39,w45],[w20,w3,w4,w2,w124,w23,w45],[w3,w4,w2,w124,w23,w1004,w45],[w719,w3,w4,w2,w124,w23,w45],[w3,w4,w2,w124,w42,w23],[w3,w4,w503,w2,w1005,w23,w45],[w3,w4,w503,w2,w23,w1006,w45],[w3,w4,w503,w2,w23,w39,w45],[w3,w4,w2,w23,w720,w45],[w1007,w3,w4,w2,w23,w45],[w20,w3,w4,w2,w504,w45],[w3,w4,w2,w23,w1008,w45],[w401,w3,w4,w2,w23,w184],[w1009,w3,w4,w2,w23,w45],[w401,w3,w4,w2,w23,w120],[w401,w20,w3,w4,w2,w42],[w3,w1010,w4,w19,w2,w23,w45],[w20,w3,w4,w2,w310,w23,w45],[w3,w4,w19,w2,w310,w39,w45],[w3,w4,w2,w310,w23,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_76 : LevelN true s13_T 6 s13_d_6_76 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 306 [16130325913516503585,16974541991858949798,5667462376874157791,10138803625318361540,4702092304421970987,13177321424834918067,17776570708880388880,1156138624899938925,4485010471491694064,16081796031202454507,4905184013330088374,16158969356982727179,4282346253456663137,3475492420395942115,1455659560376603713,9739934767415296321,3726411417657766712,1040455383600473617,16076338871626118196,8579655974505155494,9991343688744464554,8149169454150071363,16070828917244424254,4947783019500601526,123531712174415735,10590892662238675175,7921985841138926551,4751679609600281419,171853878558646751]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_77 : List (List Nat) := [[w3,w4,w373,w2,w310,w23,w45],[w58,w3,w4,w2,w310,w23,w45],[w3,w4,w2,w1011,w23,w45],[w721,w3,w4,w19,w2,w39,w45],[w3,w4,w2,w1012,w23,w45],[w3,w235,w4,w19,w2,w23,w45],[w3,w4,w19,w2,w39,w45],[w3,w4,w19,w2,w23,w120],[w20,w44,w3,w4,w2,w45],[w3,w4,w2,w23,w120,w45],[w3,w4,w2,w23,w120],[w20,w58,w3,w4,w2,w23,w45],[w20,w3,w4,w2,w42,w45],[w139,w3,w4,w2,w23,w45],[w137,w3,w4,w2,w45],[w58,w3,w4,w877,w2,w23],[w870,w3,w4,w373,w2,w23],[w441,w3,w4,w19,w2,w23,w45],[w135,w3,w4,w2,w23,w45],[w722,w3,w4,w19,w2,w39,w45],[w441,w3,w4,w19,w2,w39,w45],[w135,w3,w4,w19,w2,w39,w45],[w135,w3,w4,w19,w2,w45],[w135,w3,w4,w2,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_77 : LevelN true s13_T 6 s13_d_6_77 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 395 [3942584312482804235,17573573013942092299,695990921151793425,1153523376510602089,7089994553652982815,723858569449130882,3610873272369130041,3498010418261270283,17343604381528887315,13177252138849882941,13177304987552585993,2739051909397615384,3761041875399608614,801206294530293908,12352803260472346431,135422938254834140,2098417477785587888,8616494467426726675,12133302204068017711,1228150095566091146,49543120739503883,17343842328148709347,13021226700649495762,49785957813022208,3521889689525265392,3902847276325221129,3882536809575914273,16090831436411646689,1240147821261091154,16146299749015953011,18117405290779455793,16105784796412407287,17510051555478213062,3737718549659999085,3594157289326819129,7924703529029988353,17381380467225203195,16854125]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_78 : List (List Nat) := [[w135,w3,w4,w2,w45],[w58,w3,w4,w19,w2,w39,w45],[w3,w4,w19,w2,w184,w39,w45],[w3,w4,w19,w2,w184,w45],[w368,w3,w4,w19,w2,w45],[w135,w3,w4,w23,w45],[w3,w4,w19,w2,w752,w23,w45],[w3,w4,w19,w2,w195,w45],[w3,w54,w4,w19,w2,w23,w45],[w3,w231,w4,w19,w2,w23,w45],[w58,w3,w4,w2,w23,w224,w45],[w3,w4,w2,w23,w224,w45],[w368,w58,w3,w4,w19,w2,w45],[w58,w3,w4,w19,w2,w42],[w3,w4,w19,w2,w52,w45],[w3,w4,w2,w68,w45],[w228,w3,w4,w2,w23,w39,w45],[w43,w722,w3,w4,w2,w39,w45],[w722,w3,w4,w2,w23,w184,w45],[w633,w722,w3,w4,w2,w23,w45],[w441,w146,w3,w2,w23,w39,w45],[w146,w3,w2,w23,w39,w45],[w3,w230,w4,w2,w23,w39,w45],[w44,w441,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_78 : LevelN true s13_T 6 s13_d_6_78 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 349 [17710088104036255455,10119016031581072493,12424850871766954769,17317148757073558623,6768918850794382141,8102159208305593243,1426636110110326795,17540355538472912607,3737844882810285165,76590253325278987,16069740700700273515,72599025937685958,16068863000713945567,7922349473012776902,16221528115226208045,4769841001237913089,12721942642313909983,2162010472530001392,15483343899278315569,3879533401769453172,492827004636276939,11013235422118008543,9395194041233972724,50687558189709962,7921840363991733252,3548908085066006685,9038159057789834975,3953955061554929515,15483103762887568889,17312927331461959177,309938044970936333,10479297181780942320,18146937172349892319,8898849943204187501,16092819411917827063,11632223757107327555,506381209866366455,4769648388083679504,18363110399657584369,171244389500255597,16097033806502850041,8585224204426961382,3313331971354191583,14330215578432954213,16636049031673351792,16085472909907947956,13230210565734634982,870768498]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_79 : List (List Nat) := [[w43,w441,w3,w4,w2,w39,w45],[w441,w3,w4,w2,w23,w184,w45],[w146,w3,w2,w23,w45],[w3,w230,w4,w2,w23,w45],[w441,w3,w4,w373,w2,w23,w45],[w58,w441,w3,w4,w2,w23,w45],[w441,w3,w4,w2,w42,w23,w45],[w3,w735,w4,w2,w23,w45,w136],[w59,w3,w735,w4,w2,w23,w45],[w3,w4,w2,w39,w53],[w20,w3,w4,w2,w39,w45,w136],[w20,w58,w3,w4,w2,w39,w45],[w20,w3,w4,w2,w184,w45],[w3,w409,w4,w2,w23,w39,w45],[w3,w115,w2,w23,w39,w45],[w3,w4,w2,w752,w23,w39,w45],[w1013,w3,w4,w2,w23,w39,w45],[w3,w4,w373,w2,w195,w39,w45],[w137,w3,w4,w373,w2,w39,w45],[w137,w3,w4,w2,w39,w45],[w58,w3,w4,w373,w2,w23,w39],[w58,w3,w4,w2,w23,w39,w45],[w3,w4,w373,w2,w23,w39,w136],[w446,w3,w4,w2,w23,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_79 : LevelN true s13_T 6 s13_d_6_79 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 268 [16636020938168002271,2385133810892282741,7936543068896487454,4259066514633570015,1019544644081097531,13340331794953046696,12868017796491721619,2002729970755362585,4938674816767697335,8680872181760915335,816345569212435230,8205873491153957345,12784312014735533931,11416058561529388566,1399282573262089719,63449977335834335,8636600013064966507,1278580268602439215,16110833778228400811,12432054223153641699,8102036696701220659,237424256712049212,806341024789950465,13798077347403063057,5412001958673119183,16073875722274398259,20665601344212198,17180654315648181983,1340530539]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_80 : List (List Nat) := [[w3,w116,w4,w2,w23,w39,w45],[w3,w116,w2,w23,w39,w45],[w3,w4,w2,w83,w39,w45],[w3,w4,w2,w23,w184,w39,w136],[w3,w4,w2,w23,w184,w136],[w3,w4,w2,w23,w52,w39,w45],[w3,w4,w2,w23,w52,w45],[w3,w303,w4,w2,w23,w39,w45],[w3,w1014,w4,w2,w23,w39,w45],[w3,w4,w373,w2,w23,w39,w45],[w3,w4,w2,w23,w370,w39,w45],[w3,w4,w2,w23,w370,w45],[w59,w58,w3,w4,w2,w23,w39],[w3,w54,w4,w2,w23,w39,w45],[w3,w231,w4,w2,w23,w39,w45],[w58,w3,w4,w2,w424,w39,w45],[w58,w3,w4,w268,w2,w39,w45],[w3,w4,w268,w2,w39,w45],[w3,w4,w2,w282,w23,w39,w45],[w58,w3,w4,w2,w42,w23,w39],[w43,w58,w3,w4,w2,w23,w39],[w43,w58,w3,w4,w2,w39],[w58,w3,w4,w2,w23,w184,w39],[w58,w3,w4,w2,w23,w184]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_80 : LevelN true s13_T 6 s13_d_6_80 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 299 [4735171861640753432,25761248923429645,2164514941884294879,4630253329567899499,4308929160735219460,247123729071422412,4625248966548853083,1448724075621310212,141545636916289281,318419204315733774,3392107993325699344,12113305473406283078,1455788640586118056,5700977978000158484,9444720134623195884,4662088744188791578,12116414128184488415,4969404435332640936,7922188055048623793,17789142820571778014,17867713905656520565,17927512850498817901,1831629156410695533,7922695508554342147,1382608595074867135,18239525087070994707,17789054701217636205,7923714864550688446,18356530716340641791,17406709470723023725,7718624450318419245,124298650805069535,18286548809956266384,163363452927597]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_81 : List (List Nat) := [[w633,w58,w3,w4,w2,w23,w39],[w3,w4,w2,w23,w202,w39,w45],[w139,w3,w4,w2,w23,w39,w45],[w196,w3,w4,w2,w23,w45],[w3,w4,w279,w2,w39,w45],[w3,w4,w2,w195,w45],[w3,w754,w4,w2,w23,w39,w45],[w3,w118,w2,w23,w39,w45],[w3,w4,w283,w2,w23,w39,w45],[w3,w4,w2,w23,w49,w45],[w3,w4,w283,w2,w39,w45],[w3,w4,w2,w49,w39,w45],[w3,w4,w2,w49,w45],[w3,w4,w2,w23,w39,w732,w45],[w3,w4,w2,w23,w184,w732,w45],[w1015,w3,w4,w2,w23,w184,w45],[w3,w4,w2,w23,w184,w52,w45],[w3,w4,w2,w184,w195,w45],[w3,w733,w4,w2,w23,w39,w45],[w3,w4,w2,w23,w184,w45],[w3,w235,w4,w2,w23,w53],[w3,w235,w4,w2,w23,w120,w45],[w3,w235,w4,w2,w23,w120],[w20,w3,w1016,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_81 : LevelN true s13_T 6 s13_d_6_81 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 421 [1379842781598718315,3766006169217676052,13105194408181055764,17343675486609414014,72902087980586045,832412699863750320,2193782014501491169,9075417483443212769,8778186771814407952,2177265413065503415,1233477443449521015,9444399943935746659,235103283746142858,1238792542721275615,812387296180710931,3152347317449443,7922148227253234443,12747176450644208494,12961711532091839280,10511251755929501974,12987807804922207737,17584268669456475103,12712261752069247101,5106935840625155574,7743948215619673969,3705173275952981727,481893816283345003,10827218715149394283,11052117230048763794,16109661809765068941,484487126136183047,7922116385070323376,2806079052219281950,538895426479350370,1013381252495131457,4268023810998349328,4877927287560536551,2394684089659798452,826148366971848220,16699485935412121867,16071409803015221425,162411029043989]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_82 : List (List Nat) := [[w20,w44,w3,w235,w4,w2,w45],[w20,w3,w235,w4,w2,w42,w45],[w3,w1016,w4,w2,w23,w45],[w44,w3,w235,w4,w2,w23,w45],[w3,w235,w4,w373,w2,w23,w45],[w58,w3,w235,w4,w2,w23,w45],[w3,w235,w4,w2,w42,w23,w45],[w236,w3,w4,w2,w23,w45,w53],[w236,w3,w4,w2,w23,w53],[w236,w3,w4,w2,w23,w120,w45],[w236,w3,w4,w2,w23,w120],[w20,w237,w3,w4,w2,w23,w45],[w20,w44,w236,w3,w4,w2,w45],[w20,w236,w3,w4,w2,w42,w45],[w3,w750,w4,w2,w23,w45,w136],[w3,w4,w2,w23,w120,w53],[w20,w748,w3,w4,w2,w23,w45],[w20,w3,w749,w2,w23,w45],[w20,w58,w3,w4,w2,w23,w53],[w20,w3,w4,w2,w42,w53],[w20,w1017,w3,w4,w2,w23,w53],[w20,w748,w3,w4,w2,w23,w53],[w20,w3,w749,w2,w23,w53],[w20,w44,w3,w4,w2,w53]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_82 : LevelN true s13_T 6 s13_d_6_82 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 326 [13693159072444778463,12286068695843069699,2746085429452236296,16074062989915550146,14006689630584057607,6924248436883144993,2413350060174987108,17559568421575818741,4349901396848283744,4719198529125026679,1720200776228607967,7428651920092694035,2166440084218439441,1228087931541937657,17457587190107740127,16109795814812483965,9077875722076158487,16102748735007486001,15869384311817837591,16248407113080495872,10376491470751339239,6697501426984424452,2292752172527252006,9076771398849859771,8134660295344109601,9074884099220536816,12813287437597964034,12686665538174705427,179563988816691222,12745699249176960887,17427922722166804243,7728596921189743709,1720106598006593503,16101977603366665087,16248407423297024551,105555856194994663,1720122203788486623,1009105865000032022,7]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_83 : List (List Nat) := [[w44,w3,w4,w2,w53],[w20,w3,w4,w2,w23,w238,w45],[w20,w44,w3,w4,w2,w120,w45],[w20,w3,w4,w2,w23,w120,w136],[w20,w58,w3,w4,w2,w23,w120],[w20,w3,w4,w2,w42,w120,w45],[w20,w3,w4,w2,w42,w120],[w20,w1018,w3,w4,w2,w23,w120],[w20,w3,w4,w2,w23,w120,w238],[w747,w20,w3,w4,w2,w23,w120],[w20,w204,w3,w4,w2,w23,w120],[w20,w44,w3,w4,w2,w120],[w3,w4,w2,w23,w120,w238,w45],[w747,w3,w4,w2,w23,w120,w45],[w139,w3,w4,w2,w23,w120,w45],[w3,w4,w373,w2,w23,w120],[w3,w4,w2,w23,w120,w136],[w59,w3,w4,w2,w23,w120],[w58,w3,w4,w2,w23,w120],[w3,w4,w2,w42,w23,w120],[w43,w3,w4,w2,w23,w120],[w1018,w3,w4,w2,w23,w120],[w3,w4,w2,w23,w120,w238],[w747,w3,w4,w2,w23,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_83 : LevelN true s13_T 6 s13_d_6_83 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 366 [16086295885389001440,7124425956503548001,5436040326066486783,7428651451258269703,8369904359868444708,3460497202766929683,659741621985159135,9074887560825368052,16127937283351642546,18241794075735903271,14258205646196433533,2236081057788983165,12717591469688221981,17871935956432984031,1803092771225404285,1203892523193425393,17730632977286239711,6769119584684035165,1158049485431894492,17881506110469175040,1153316347814953853,10389805718648717330,525647500044394254,11619396431173982478,14935026293724432705,9074768760216088589,19150460426848131,16068855634075400159,1227517559354165815,4901391873605099264,16148632408445648377,4025941303659200784,16392522369822559693,16069128110896906251,323686340092497719,12948096321760558576,8781052669578975091,76573927251313079,12747962790353427609,17805952304262970865,13404365104287794301,8194754504009253822,1225172893440192951,44417837391805888]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_84 : List (List Nat) := [[w204,w3,w4,w2,w23,w120],[w3,w751,w4,w2,w23,w120],[w1019,w3,w4,w2,w23,w120],[w44,w3,w4,w2,w23,w120],[w3,w4,w877,w2,w23,w120],[w139,w3,w4,w2,w23,w120],[w20,w3,w409,w4,w2,w23,w45],[w20,w3,w115,w2,w23,w45],[w20,w44,w135,w3,w4,w2,w45],[w20,w135,w3,w4,w2,w45],[w44,w135,w3,w4,w2,w45],[w20,w44,w3,w409,w4,w2,w45],[w20,w44,w411,w3,w4,w2,w45],[w20,w44,w3,w410,w2,w45],[w20,w44,w3,w115,w4,w2,w45],[w20,w44,w3,w115,w2,w45],[w20,w413,w3,w4,w2,w45],[w20,w3,w4,w2,w180,w45],[w20,w44,w58,w3,w4,w2,w45],[w20,w3,w4,w2,w752,w23,w45],[w20,w137,w3,w4,w2,w45],[w20,w3,w4,w373,w2,w42,w45],[w20,w263,w3,w4,w373,w2,w45],[w20,w3,w4,w2,w23,w224,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_84 : LevelN true s13_T 6 s13_d_6_84 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 360 [6771445402260172281,6088286951308648342,16110424379248673040,9718494866473600583,10585459197998467998,8780923560608772327,1040638324923358987,3350045373114625657,5178859200730095472,16215054687920388362,8074333216489607168,650268627119572811,8123861217738427166,4463261707129455799,7688366607521483573,8266130086180203298,8072547795790907515,16419868252639321863,248542625411491645,1377570730550573023,1663827277166479327,7097093652381368595,9078772922433288159,395740573689123186,17462671490649290547,14373928446276989,6331779978510682079,3994700785462932340,5178981402828355383,4025969590987644733,9074813959392452403,9075281237222749013,17428986647561823106,15339139925473784445,14330229050313806091,9075915868846764043,16071993250086337397,3796733156963434247,1239443715006344707,18239351195615408131,5532354387690947965,114135840440675824]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_85 : List (List Nat) := [[w20,w446,w3,w4,w2,w23,w45],[w20,w3,w116,w4,w2,w23,w45],[w20,w3,w116,w2,w23,w45],[w20,w3,w4,w2,w42,w136],[w20,w3,w4,w2,w83,w45],[w20,w3,w303,w4,w2,w23,w45],[w20,w3,w4,w2,w150,w45],[w20,w3,w54,w4,w2,w23,w45],[w20,w3,w231,w4,w2,w23,w45],[w20,w413,w58,w3,w4,w2,w45],[w368,w20,w58,w3,w4,w2,w45],[w20,w58,w3,w4,w2,w42,w23],[w20,w58,w3,w4,w2,w42,w45],[w20,w58,w3,w4,w2,w42],[w43,w20,w58,w3,w4,w2,w23],[w20,w263,w58,w3,w4,w2,w45],[w20,w3,w4,w2,w23,w202,w45],[w20,w3,w4,w2,w23,w52,w45],[w20,w3,w4,w2,w42,w49,w45],[w20,w3,w4,w2,w49,w45],[w3,w4,w2,w42,w49,w45],[w20,w3,w4,w2,w42,w202,w45],[w203,w20,w3,w4,w2,w42,w45],[w221,w20,w3,w4,w2,w42,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_85 : LevelN true s13_T 6 s13_d_6_85 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 286 [2266293528099450290,6583005525563506171,15182391749937929032,16185494988515924864,592187110734106176,2165202136651654879,16071473362333685727,17344908054056864214,4308834393004230013,9076360442655263803,9075003938711745473,4989409423714545842,3702789181441578719,5645225995356803328,7723870382645196767,13484077107710201408,17689572228279763494,14468809964866367799,790064072345457078,17308570859503869712,80491806112923245,16090801163788830384,9074761904693310311,7484915982783405830,18366769133433982977,2292171640426944125,18099156575553088269,17312748702717162022,2100892955452892029,1664950734292508446,2873034238562865943,17032048666969538044,3926573003985792887,254028930546086369,7922841637238064607,17313027085323415642,7484719677199959677,16120210390273875719,2116111860363234407,1872326725984113]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_86 : List (List Nat) := [[w20,w3,w4,w2,w42,w52,w45],[w20,w3,w4,w2,w52,w45],[w20,w139,w3,w4,w2,w42,w45],[w20,w3,w754,w4,w2,w23,w45],[w20,w3,w118,w2,w23,w45],[w20,w3,w4,w2,w282,w23,w45],[w20,w3,w4,w2,w145,w45],[w3,w409,w410,w2,w23,w45],[w3,w409,w115,w2,w23,w45],[w44,w1020,w3,w4,w2,w23,w45],[w3,w1021,w4,w2,w23,w45],[w3,w409,w4,w373,w2,w23,w45],[w58,w3,w409,w4,w2,w23,w45],[w411,w3,w115,w2,w23,w45],[w44,w3,w4,w765,w2,w23,w45],[w44,w1022,w3,w115,w2,w23,w45],[w44,w3,w115,w765,w2,w23,w45],[w44,w768,w3,w115,w2,w23,w45],[w44,w325,w3,w115,w2,w23,w45],[w44,w3,w115,w2,w73,w23,w45],[w680,w44,w3,w115,w2,w23,w45],[w769,w3,w4,w2,w23,w45],[w3,w115,w765,w2,w23,w45],[w768,w3,w115,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_86 : LevelN true s13_T 6 s13_d_6_86 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 333 [16361672545187940019,17473386471638949697,18309066892326662623,2773646001820611693,17367620734739756049,9075980451864274557,9932455320802495475,17325598967172663131,9075935709003711613,138606566370906900,13236328954129219856,12284412629698948599,12912348126284051835,3132253761846505698,16149401072469768120,3579086800341896753,7541983466288975398,12856282571904084283,3002533049435889450,17850152123359622338,9075281144432797485,3459670208386399222,3055828115969562591,8637725410453223223,1692773131978005744,12442380583091822379,13077093716646328287,7092600736941242295,1126806634625115767,9873331905278655127,12819543749315527967,8319124737077574530,3132301404673153847,13270700843871710075,20123228886775938]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_87 : List (List Nat) := [[w769,w3,w115,w2,w23,w45],[w3,w115,w373,w2,w23,w45],[w58,w3,w115,w2,w23,w45],[w770,w4,w2,w23,w45],[w3,w375,w2,w23,w45],[w58,w3,w4,w2,w180,w23],[w3,w4,w373,w2,w23,w370,w45],[w44,w3,w4,w2,w752,w23,w45],[w1013,w44,w3,w4,w2,w23,w45],[w44,w3,w4,w373,w2,w195,w45],[w44,w3,w4,w2,w195,w45],[w44,w58,w3,w4,w373,w2,w23],[w44,w3,w54,w4,w2,w23,w45],[w44,w3,w231,w4,w2,w23,w45],[w44,w58,w3,w4,w2,w424,w45],[w44,w3,w4,w2,w424,w45],[w43,w44,w58,w3,w4,w2],[w44,w3,w4,w279,w2,w45],[w44,w3,w4,w283,w2,w45],[w3,w4,w373,w2,w23,w771,w45],[w3,w4,w373,w2,w771,w45],[w1023,w3,w4,w373,w2,w45],[w1024,w4,w2,w752,w23,w45],[w1024,w3,w4,w2,w23,w195,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_87 : LevelN true s13_T 6 s13_d_6_87 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 359 [6304467184582863643,5151538428935121947,12806126862117864112,7630027042764722,122494900244541875,12806120965765012254,63525500700786817,16081078277283635758,3593905702203963511,6043596848322701342,9359357993765712571,8133379856701448990,289409685111652354,1183219586362080752,7111904250124629727,16106192404246182946,7484704432999151472,1254109521105095950,8958749687950729232,7922311900682051847,13364395894807593295,17328294319500423868,8637632280496748413,76684586690408716,17294700061001543153,50349761990025379,3313373752318626064,16069062814391000872,1005288840945858306,449780176560128056,3940844162956595575,1009704293309022987,16680753684712128689,13354498465468920345,13372286246677518736,14268251450399264400,11033266034130131299,611926014709250347,26929177625065]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_88 : List (List Nat) := [[w1024,w3,w4,w2,w195,w45],[w137,w1024,w3,w4,w2,w23,w45],[w137,w1024,w3,w4,w2,w45],[w3,w4,w877,w2,w752,w23,w45],[w3,w4,w373,w2,w752,w195,w45],[w3,w4,w2,w752,w23,w195,w45],[w3,w4,w2,w752,w195,w45],[w878,w3,w4,w2,w752,w23,w45],[w137,w3,w4,w373,w2,w752,w45],[w137,w3,w4,w2,w752,w23,w45],[w137,w3,w4,w2,w752,w45],[w58,w3,w4,w373,w2,w752,w23],[w58,w3,w4,w2,w752,w23,w45],[w3,w4,w373,w2,w752,w23,w136],[w779,w3,w4,w373,w2,w23,w45],[w3,w4,w373,w2,w752,w23,w45],[w3,w4,w2,w752,w42,w23,w45],[w263,w3,w4,w2,w752,w23,w45],[w3,w4,w373,w2,w23,w781,w45],[w782,w900,w4,w2,w23,w45],[w782,w3,w4,w877,w2,w23,w45],[w782,w3,w4,w373,w2,w195,w45],[w782,w3,w4,w2,w23,w195,w45],[w782,w3,w4,w2,w195,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_88 : LevelN true s13_T 6 s13_d_6_88 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 230 [9790703240436226265,13062829197141507570,9790733177750806321,13365717999471288213,804769916127890324,17931531100689563129,12853836359520782461,16111766177745777073,5976478034020637319,17942499319480187088,16092344417089730685,17564839532238052487,17822115038805502760,17336571548944033917,3987056978519071101,2202454495021339871,17852500852390710043,16080384621092485501,4142741295829101959,9075197684785387487,10990999467820722664,1802039721071206179,14924652977539422175,10943548145460043667,14848289347532819351,76698553594445303,8582622330687456806,5616287852109426715,10163229195146103084,16350296250335]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_89 : List (List Nat) := [[w878,w782,w3,w4,w2,w23,w45],[w782,w137,w3,w4,w373,w2,w45],[w782,w137,w3,w4,w2,w23,w45],[w782,w137,w3,w4,w2,w45],[w782,w58,w3,w4,w373,w2,w23],[w782,w3,w4,w373,w2,w23,w136],[w471,w3,w373,w2,w23,w45],[w3,w4,w373,w2,w23,w783,w45],[w3,w4,w373,w2,w783,w45],[w3,w899,w4,w373,w2,w45],[w900,w3,w4,w2,w23,w195,w45],[w900,w3,w4,w2,w195,w45],[w137,w900,w3,w4,w2,w23,w45],[w137,w900,w3,w4,w2,w45],[w3,w4,w784,w373,w2,w23,w45],[w3,w4,w373,w2,w23,w785,w45],[w3,w4,w373,w2,w785,w45],[w968,w3,w4,w373,w2,w45],[w3,w969,w4,w2,w23,w195,w45],[w3,w969,w4,w2,w195,w45],[w137,w3,w969,w4,w2,w23,w45],[w137,w3,w969,w4,w2,w45],[w1013,w3,w4,w2,w23,w195,w45],[w1013,w3,w4,w2,w195,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_89 : LevelN true s13_T 6 s13_d_6_89 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 343 [10198539885130254303,16083028061302808473,9076278924064310935,12806429178426422217,10378835394090349748,2011277211760170975,9079142360403348251,17977800817730975401,1092450118692546527,9077445648849559443,16085307529967951642,12096405947115213991,10892933339964203413,11039914637802969355,3472715334184724747,17839286508224990096,9074771999198222973,5445106597170641224,16113481301982619615,12792439116545259175,12096443920234377908,16111530770798867349,13373588487768683399,834476408458248436,11973146785927651225,9075062875457365983,9940867088631077290,12096388093075756935,3571407284972788026,42867250325852208,1966666693355314697,10716764844601612363,13022598194746226955,17553527074793945489,13230634381985152861,10716763680665473460,76720317738752267,10714543663825289635,13364313907444545289,12806430506299208881,4]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_90 : List (List Nat) := [[w1013,w137,w3,w4,w2,w23,w45],[w1013,w137,w3,w4,w2,w45],[w3,w4,w373,w2,w760,w23,w45],[w139,w3,w4,w373,w23,w45],[w137,w3,w4,w373,w2,w45],[w3,w4,w877,w2,w195,w45],[w777,w3,w4,w373,w2,w23,w45],[w137,w3,w4,w373,w2,w195,w45],[w137,w3,w4,w2,w195,w45],[w58,w3,w4,w373,w2,w23,w195],[w58,w3,w4,w2,w23,w195,w45],[w3,w4,w373,w2,w23,w195,w136],[w776,w3,w4,w373,w2,w195,w45],[w3,w4,w373,w2,w195,w523,w45],[w1025,w3,w4,w373,w2,w195,w45],[w777,w3,w4,w373,w2,w195,w45],[w58,w3,w4,w373,w2,w195],[w58,w3,w4,w2,w195,w45],[w3,w4,w373,w2,w195,w136],[w3,w4,w373,w2,w23,w195,w45],[w3,w4,w2,w42,w195,w45],[w776,w3,w4,w2,w195,w45],[w777,w3,w4,w2,w195,w45],[w3,w4,w279,w2,w195,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_90 : LevelN true s13_T 6 s13_d_6_90 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 322 [12935660959522493619,12725284802708320692,5411949388568790196,7073230093129681675,11043955803709876191,1809894204483804687,669712092186050041,15744004377391919248,12096387882012835981,7062237174623272446,12733891768133560649,195870307286712756,267928009924083853,6115743163007109905,5412001956744787911,229713808721981488,12976049275935620593,5786555198871700630,10203043428757135248,16072051080738168700,13022098310193608516,9790709836286320529,13337850890839227898,16112260004181511056,1228921635848689079,5434555641756707179,7753346422248878816,8110274284794941547,4903874928508842014,15037747020728231697,3346483283529566488,5616192934710392799,16252804998995423403,16071952398297198768,16253501019793552739,23793152]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_91 : List (List Nat) := [[w3,w4,w373,w2,w195,w45],[w3,w791,w4,w373,w2,w23,w45],[w878,w137,w3,w4,w2,w45],[w3,w417,w4,w373,w2,w23,w45],[w3,w131,w373,w2,w23,w45],[w137,w58,w3,w4,w373,w2,w23],[w137,w58,w3,w4,w2,w23],[w137,w3,w417,w4,w373,w2,w45],[w137,w418,w3,w4,w373,w2,w45],[w137,w3,w419,w373,w2,w45],[w137,w3,w131,w373,w2,w45],[w137,w58,w3,w4,w373,w2],[w137,w58,w3,w4,w2,w45],[w137,w58,w3,w4,w2],[w137,w3,w4,w373,w2,w136],[w3,w131,w2,w23,w45],[w137,w3,w417,w4,w2,w45],[w137,w418,w3,w4,w2,w45],[w137,w3,w419,w2,w45],[w137,w3,w131,w4,w2,w45],[w137,w3,w131,w2,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_91 : LevelN true s13_T 6 s13_d_6_91 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 414 [16173754031930899961,1324624096554359089,9077561942756538335,17334360159632738747,2790399924898915197,3654634878672774351,13266340873863375643,13249310497293250785,1966695477968842755,16160041657414704899,16110868935339638258,14874809034391685780,9079124766379339787,835511049599711705,5618677983972181215,16103756804223761497,10943548584079593143,9074835772718495681,9075228560375996667,2011277189481175867,12745200680497250382,13520812563870897,13022609774604746233,2053071118604107924,40690733724440521,10388816926835540121,17631851467299847664,7921845479610055549,14402392620012712142,5425459923070307220,821412128188467995,12682331026983963403,12731886805582446064,6664746954116871348,7196518765246408713,4049614033095897783,8957151547535517710,10826088917311043523,18428460412078594816,14113012339389969485,12805058315841403959,559255643681607152,17357010369250772959,13242239872584117117,5439232542940578996,16099805782352376288,12911836947328745399,67570603510253809,50023754126537499,12889303171575257886,18270852304612572721,1814384413675068541,17415947796245799903,16099818670965632125,199]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_92 : List (List Nat) := [[w137,w3,w4,w283,w2,w45],[w137,w3,w4,w2,w136],[w3,w54,w4,w373,w2,w23,w45],[w3,w4,w373,w2,w23,w424,w45],[w58,w3,w54,w4,w373,w2,w23],[w58,w520,w3,w4,w373,w2,w23],[w58,w3,w4,w373,w2,w23,w424],[w58,w3,w4,w268,w373,w2,w23],[w58,w3,w54,w4,w2,w23,w45],[w58,w3,w4,w2,w23,w424,w45],[w58,w3,w4,w373,w2,w23],[w58,w3,w4,w2,w42,w23],[w138,w3,w4,w373,w2,w23],[w138,w3,w4,w2,w23],[w3,w4,w373,w2,w23,w202,w45],[w3,w4,w373,w2,w23,w52,w45],[w3,w4,w373,w23,w52,w45],[w446,w3,w4,w2,w42,w23],[w3,w116,w4,w2,w42,w23],[w3,w116,w378,w2,w23,w45],[w803,w3,w116,w2,w23,w45],[w3,w116,w2,w23,w1026,w45],[w3,w116,w2,w42,w23],[w139,w3,w4,w2,w23,w136]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_92 : LevelN true s13_T 6 s13_d_6_92 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 376 [16071940670347063523,795775036449868999,4539825100388256587,5407679866001362442,16089441655720107851,813826668790594403,7371015705642398944,3463769350551238948,17743195121839674388,289146043817348221,11593559776703919657,1988879799809540580,49785961936984388,14402472566908572144,12731860724028928190,13249320741640647856,6664746953805102580,17426642532174907359,9076077833572265341,7889732429731193933,5412183867710232543,16093945255364255563,15658450020397530211,8565647482685796528,9075474579755757572,15403985555067771,10600227609802987487,4614034433539834672,16938320337343027998,12991292690628699103,17600553395028079038,1088640694858287520,3102562652436524554,6594035303276474600,16080949895965387629,13607590176044551127,12694340216450889859,15601234555130545586,15960182414312321712,9764566721168259163,9076360420939300878,306322635355097325,16076686828011773723,4467399167642038290,1088648925100236879,4611936760092417546,5407441332386988212,234926560]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_93 : List (List Nat) := [[w117,w3,w4,w2,w42],[w3,w4,w2,w83,w85,w45],[w154,w3,w4,w2,w83,w45],[w86,w3,w4,w2,w83,w45],[w3,w4,w2,w83,w52,w45],[w58,w3,w4,w2,w150,w23],[w58,w138,w3,w4,w2,w23],[w59,w806,w58,w3,w4,w2,w23],[w59,w58,w3,w54,w4,w2,w23],[w59,w128,w58,w3,w4,w2,w23],[w59,w58,w520,w3,w4,w2,w23],[w59,w212,w58,w3,w4,w2,w23],[w59,w58,w3,w231,w4,w2,w23],[w59,w58,w3,w4,w2,w23,w424],[w59,w368,w58,w3,w4,w2,w23],[w58,w3,w252,w2,w23,w45],[w58,w3,w4,w2,w23,w809,w45],[w806,w54,w4,w2,w23,w45],[w806,w3,w4,w2,w23,w424,w45],[w806,w3,w4,w268,w2,w23,w45],[w43,w806,w58,w3,w4,w2,w23],[w413,w3,w54,w4,w2,w23,w45],[w3,w54,w4,w2,w23,w424,w45],[w368,w3,w54,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_93 : LevelN true s13_T 6 s13_d_6_93 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 287 [14920757557442005473,16653755017041755632,3543756480821796357,18266019550287573819,17560576342995188539,13601768368267005565,18213093316457723317,17351259132446590797,9168762352584898637,4378540885990912947,6083785749352570355,7052360215311247071,3869507909324849407,13602405652250882051,17746116720666590403,17525112840981790333,4900767619247825762,17320419687976006720,16099944215355547949,16708106405748082663,13726403113091235320,4962542329366636511,17430073946399473136,213884833673252733,17579765373697725151,5444427494916575101,8349566497965144031,10339688648860990968,17585358618251421663,17861221687634681748,9075405119352176122,18367894955494520030,18228283545018982013,9608545440017153661,11454870046801632697,16140758100452302622,16110670207459614728,1052911821571092744,17842165573095055163,9078218441799753597,639354183011065839,18410146894599720437,12879370283113982267,639277741532729841,9077577753429020793,10335192735407487939,1819]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_94 : List (List Nat) := [[w3,w54,w4,w268,w2,w23,w45],[w58,w56,w3,w54,w2,w23,w45],[w58,w56,w3,w2,w23,w45],[w58,w1027,w3,w54,w2,w23,w45],[w815,w58,w3,w4,w2,w23,w45],[w58,w3,w54,w4,w2,w42,w23],[w43,w58,w3,w54,w4,w2,w23],[w56,w3,w2,w23,w45],[w3,w54,w4,w2,w42,w23,w45],[w3,w54,w4,w2,w42,w23],[w43,w3,w54,w4,w2,w23],[w263,w3,w54,w4,w2,w23,w45],[w58,w3,w4,w2,w23,w817,w45],[w128,w520,w4,w2,w23,w45],[w128,w3,w4,w2,w23,w424,w45],[w128,w3,w4,w268,w2,w23,w45],[w43,w128,w58,w3,w4,w2,w23],[w413,w520,w3,w4,w2,w23,w45],[w520,w3,w4,w2,w23,w424,w45],[w368,w520,w3,w4,w2,w23,w45],[w520,w3,w4,w268,w2,w23,w45],[w58,w3,w4,w2,w23,w819,w45],[w58,w520,w3,w4,w2,w42,w23],[w43,w58,w520,w3,w4,w2,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_94 : LevelN true s13_T 6 s13_d_6_94 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 236 [3148698179274144690,11250482289462425331,4295345646139979979,13875011804018449211,1988125898601094683,17333776295006822203,8005503942439686812,639444617925856755,10228715025369959930,112010208737812352,16332090682781893346,17689565352038329846,17415898818380724191,2428030496156619149,5270083335605041595,4467205899327084859,4201294081166404535,12988872468148984811,9076396877592759806,1792166827232475910,13016774270846366647,4270603471806132419,11202668336505754545,9335384172953346578,639435919009913113,16072951352734225746,13373899648197851765,10056975544474439155,17683974235842541883,7088686089471111565,10840320424271208288,16252913174031702239,1314515487680466419,16954085080854297487,16127827818379272156,40]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_95 : List (List Nat) := [[w58,w3,w62,w4,w2,w23,w45],[w58,w62,w4,w2,w23,w45],[w58,w253,w4,w2,w23,w45],[w58,w3,w4,w2,w23,w1028,w45],[w212,w3,w4,w2,w23,w424,w45],[w212,w3,w4,w268,w2,w23,w45],[w43,w212,w58,w3,w4,w2,w23],[w3,w231,w4,w2,w23,w424,w45],[w3,w231,w4,w268,w2,w23,w45],[w58,w3,w4,w1029,w2,w23,w45],[w58,w3,w4,w2,w23,w822,w45],[w43,w58,w3,w231,w4,w2,w23],[w3,w231,w4,w2,w42,w23],[w43,w3,w231,w4,w2,w23],[w58,w3,w770,w4,w2,w23,w45],[w58,w770,w4,w2,w23,w45],[w58,w1030,w4,w2,w23,w45],[w58,w3,w375,w2,w23,w45],[w58,w3,w4,w2,w23,w52,w45],[w58,w3,w4,w23,w52,w45],[w413,w3,w4,w2,w424,w45],[w43,w413,w58,w3,w4,w2],[w58,w818,w3,w4,w2,w23,w45],[w58,w3,w4,w2,w42,w23,w424]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_95 : LevelN true s13_T 6 s13_d_6_95 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 323 [14635446130110480937,9915995890001258779,3642841600418724760,17861163744798383001,6162774451601406362,7101606320397736856,8586358541017543145,17449442263349432728,3642832422314136205,16105591318225758431,10433449847172232232,3513284608424780545,12738654992376766923,4118787173579660321,17415635925431470874,11032449034344243853,2445702752803845956,1951885987632057883,1953168817488858892,1208161934265760571,7922055010042572993,11103870221028941727,13338424153001334306,13502601544356343810,10417670569225181545,10500337754543198944,10228484615257993224,12972942523958047666,4914281727556162710,10858706632493238691,2945084951494525956,13573690102025724,652503934493592127,124297628604918574,16069155838583005216,3880]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_96 : List (List Nat) := [[w58,w3,w4,w2,w42,w424],[w43,w58,w3,w4,w2,w23,w424],[w58,w3,w4,w2,w23,w120,w424],[w3,w4,w2,w42,w424,w45],[w58,w3,w1031,w4,w2,w23,w45],[w368,w3,w4,w268,w2,w45],[w43,w368,w58,w3,w4,w2,w23],[w43,w368,w58,w3,w4,w2],[w58,w3,w4,w2,w820,w23,w45],[w58,w3,w4,w268,w2,w42],[w58,w3,w4,w2,w23,w202,w45],[w139,w58,w3,w4,w2,w23,w45],[w139,w58,w3,w4,w23,w45],[w58,w3,w4,w2,w42,w23,w202],[w203,w58,w3,w4,w2,w42,w23],[w58,w3,w4,w2,w42,w23,w52],[w58,w3,w4,w42,w23,w52],[w139,w58,w3,w4,w2,w42,w23],[w139,w58,w3,w4,w2,w23],[w139,w58,w3,w4,w42,w23],[w58,w740,w3,w4,w2,w23],[w58,w3,w4,w283,w2,w23],[w3,w4,w2,w23,w202,w52,w45],[w139,w3,w4,w2,w23,w202,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_96 : LevelN true s13_T 6 s13_d_6_96 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 259 [10376592616033224927,1409046385497284361,16102497635920318617,4675135607068101416,16071600063719156033,1092368229857234216,13166672717324839696,1792312668083582641,18126744885743525901,10500597767134087953,2494908432810898400,10683066739917535455,648677308210209017,4867812767425232560,9076223158160297465,6232401769724384483,4652378642351131499,7484707947042746372,17321844653927035909,4463260763072521853,28022092679826184,10227684688480593887,16096021148422130515,3205987067898380584,15527847426500699120,3310771210300551908,738309622783544282,10228514304671353611,18096135083847638899,13408025140080390694,9670128]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_97 : List (List Nat) := [[w3,w4,w827,w2,w42,w23,w45],[w333,w3,w4,w2,w42,w23,w45],[w3,w4,w827,w2,w23,w45],[w333,w3,w4,w2,w23,w45],[w3,w4,w2,w233,w42,w23,w45],[w3,w4,w764,w2,w42,w23,w45],[w203,w3,w4,w2,w23,w52,w45],[w203,w139,w3,w4,w2,w23,w45],[w3,w1032,w4,w2,w42,w23,w45],[w3,w4,w2,w805,w42,w23,w45],[w3,w4,w714,w2,w42,w23,w45],[w221,w3,w4,w2,w23,w52,w45],[w221,w139,w3,w4,w2,w23,w45],[w3,w4,w2,w805,w23,w45],[w3,w4,w714,w2,w23,w45],[w450,w3,w4,w2,w42,w23,w45],[w139,w3,w4,w2,w23,w52,w45],[w368,w3,w4,w2,w42,w23,w52],[w829,w3,w4,w2,w23,w52,w45],[w3,w4,w2,w23,w52,w382,w45],[w259,w3,w4,w2,w23,w52,w45],[w450,w3,w4,w2,w23,w52,w45],[w3,w700,w4,w2,w23,w52,w45],[w684,w3,w4,w2,w23,w52,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_97 : LevelN true s13_T 6 s13_d_6_97 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 293 [8289846592715059123,9479506857168974619,3065404206181071071,3310676143414404658,4098010310191842993,2159870279561652363,4098047936123761239,11020936555451878908,10230281851238957363,16123887206130453475,3267447240819633720,16079707702773911030,6938040865041464632,2682139101481537500,17386391778352587708,12024409876989158541,16071997479578740535,8654643772754096456,8678632508002695219,16728099832766527515,4072696225709904368,3509063195424363434,12194238746829163066,17479704093402445722,4483297446603256717,352263665667509747,7226270987072639083,10228313080355545036,16100639882920278915,161289421248656712,18214607342196377823,2899744409174728560,1088643072297045490,2800980093162741639,23764805928204860]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_98 : List (List Nat) := [[w368,w3,w4,w2,w23,w52,w45],[w3,w761,w4,w2,w42,w23,w45],[w139,w3,w4,w2,w42,w23,w120],[w139,w3,w761,w4,w2,w23,w45],[w139,w1033,w3,w4,w2,w23,w45],[w1034,w3,w4,w2,w42,w23],[w152,w3,w4,w2,w42,w23],[w140,w3,w4,w2,w23],[w3,w4,w2,w832,w23,w45],[w1035,w3,w4,w2,w23,w45],[w3,w4,w279,w2,w790,w23,w45],[w1036,w3,w4,w279,w2,w23,w45],[w836,w152,w3,w4,w2,w23,w45],[w152,w3,w451,w4,w2,w23,w45],[w837,w152,w3,w4,w2,w23,w45],[w152,w838,w3,w4,w2,w23,w45],[w1037,w152,w3,w4,w2,w23,w45],[w152,w3,w711,w4,w2,w23,w45],[w741,w3,w4,w2,w23,w45],[w239,w3,w4,w2,w23,w45],[w3,w4,w2,w1038,w23,w45],[w795,w3,w4,w2,w23,w45],[w3,w118,w1039,w2,w23,w45],[w1040,w3,w118,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_98 : LevelN true s13_T 6 s13_d_6_98 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 358 [10228262653255650800,9077358209512137476,5178965896387104995,1098245772837597372,66309956989894846,4933671312499474449,8599691590050451712,4746827481691197696,17564846765871589150,1290032915079456829,12151993792022848094,5071358993554268072,12287583849902825316,2355987630280237608,10322875919386932747,13567339560539196259,16096661724372176371,10044312463308879747,16096696908675493364,12071752089186926408,12287520789198500984,2355987630235464232,7259996873709005579,6403853276992734788,12837022981573191809,13311910281597547186,5207763055242795912,11793293213597809226,812443095609862724,13422032740958881962,12733004926653872260,10229284623976937601,12931860600889223973,13092726869328426051,13295391545922647858,124293]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_99 : List (List Nat) := [[w3,w118,w2,w1038,w23,w45],[w795,w3,w118,w2,w23,w45],[w427,w3,w4,w2,w282,w23,w45],[w3,w4,w2,w282,w843,w23,w45],[w845,w3,w4,w2,w282,w23,w45],[w846,w3,w4,w2,w282,w23,w45],[w3,w1041,w4,w2,w282,w23,w45],[w674,w3,w4,w2,w282,w23,w45],[w3,w4,w283,w2,w796,w23,w45],[w1042,w3,w4,w283,w2,w23,w45],[w1043,w3,w2,w23,w45],[w1044,w3,w4,w2,w23,w45],[w1045,w3,w4,w2,w23,w45],[w3,w385,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_99 : LevelN true s13_T 6 s13_d_6_99 := levelStep_fast (nl := 2007) (nx := s13_x_5) (decHints s13_P 186 [6561325424024606136,4734258688615286200,12877014950087449460,8588619968370571733,5442700790879437939,14041981419620354952,7544203986197646836,1431936029669850143,13355670719155461993,10096973989242189379,9076454334234856027,12872851192043748300,9359149592835307075,7422060693325210270,7351582555015644706,2488986883575382560,2198847479827423510,8082738940264784607,32897899170377223,7]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_6 : List (List Nat) := ((((((s13_d_6_0 ++ (s13_d_6_1 ++ s13_d_6_2)) ++ (s13_d_6_3 ++ (s13_d_6_4 ++ s13_d_6_5))) ++ ((s13_d_6_6 ++ (s13_d_6_7 ++ s13_d_6_8)) ++ (s13_d_6_9 ++ (s13_d_6_10 ++ s13_d_6_11)))) ++ (((s13_d_6_12 ++ (s13_d_6_13 ++ s13_d_6_14)) ++ (s13_d_6_15 ++ (s13_d_6_16 ++ s13_d_6_17))) ++ ((s13_d_6_18 ++ (s13_d_6_19 ++ s13_d_6_20)) ++ ((s13_d_6_21 ++ s13_d_6_22) ++ (s13_d_6_23 ++ s13_d_6_24))))) ++ ((((s13_d_6_25 ++ (s13_d_6_26 ++ s13_d_6_27)) ++ (s13_d_6_28 ++ (s13_d_6_29 ++ s13_d_6_30))) ++ ((s13_d_6_31 ++ (s13_d_6_32 ++ s13_d_6_33)) ++ (s13_d_6_34 ++ (s13_d_6_35 ++ s13_d_6_36)))) ++ (((s13_d_6_37 ++ (s13_d_6_38 ++ s13_d_6_39)) ++ (s13_d_6_40 ++ (s13_d_6_41 ++ s13_d_6_42))) ++ ((s13_d_6_43 ++ (s13_d_6_44 ++ s13_d_6_45)) ++ ((s13_d_6_46 ++ s13_d_6_47) ++ (s13_d_6_48 ++ s13_d_6_49)))))) ++ (((((s13_d_6_50 ++ (s13_d_6_51 ++ s13_d_6_52)) ++ (s13_d_6_53 ++ (s13_d_6_54 ++ s13_d_6_55))) ++ ((s13_d_6_56 ++ (s13_d_6_57 ++ s13_d_6_58)) ++ (s13_d_6_59 ++ (s13_d_6_60 ++ s13_d_6_61)))) ++ (((s13_d_6_62 ++ (s13_d_6_63 ++ s13_d_6_64)) ++ (s13_d_6_65 ++ (s13_d_6_66 ++ s13_d_6_67))) ++ ((s13_d_6_68 ++ (s13_d_6_69 ++ s13_d_6_70)) ++ ((s13_d_6_71 ++ s13_d_6_72) ++ (s13_d_6_73 ++ s13_d_6_74))))) ++ ((((s13_d_6_75 ++ (s13_d_6_76 ++ s13_d_6_77)) ++ (s13_d_6_78 ++ (s13_d_6_79 ++ s13_d_6_80))) ++ ((s13_d_6_81 ++ (s13_d_6_82 ++ s13_d_6_83)) ++ (s13_d_6_84 ++ (s13_d_6_85 ++ s13_d_6_86)))) ++ (((s13_d_6_87 ++ (s13_d_6_88 ++ s13_d_6_89)) ++ (s13_d_6_90 ++ (s13_d_6_91 ++ s13_d_6_92))) ++ ((s13_d_6_93 ++ (s13_d_6_94 ++ s13_d_6_95)) ++ ((s13_d_6_96 ++ s13_d_6_97) ++ (s13_d_6_98 ++ s13_d_6_99)))))))
set_option maxRecDepth 16384 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_0 (LevelN_append s13_l_6_1 s13_l_6_2)) (LevelN_append s13_l_6_3 (LevelN_append s13_l_6_4 s13_l_6_5))) (LevelN_append (LevelN_append s13_l_6_6 (LevelN_append s13_l_6_7 s13_l_6_8)) (LevelN_append s13_l_6_9 (LevelN_append s13_l_6_10 s13_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_12 (LevelN_append s13_l_6_13 s13_l_6_14)) (LevelN_append s13_l_6_15 (LevelN_append s13_l_6_16 s13_l_6_17))) (LevelN_append (LevelN_append s13_l_6_18 (LevelN_append s13_l_6_19 s13_l_6_20)) (LevelN_append (LevelN_append s13_l_6_21 s13_l_6_22) (LevelN_append s13_l_6_23 s13_l_6_24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_25 (LevelN_append s13_l_6_26 s13_l_6_27)) (LevelN_append s13_l_6_28 (LevelN_append s13_l_6_29 s13_l_6_30))) (LevelN_append (LevelN_append s13_l_6_31 (LevelN_append s13_l_6_32 s13_l_6_33)) (LevelN_append s13_l_6_34 (LevelN_append s13_l_6_35 s13_l_6_36)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_37 (LevelN_append s13_l_6_38 s13_l_6_39)) (LevelN_append s13_l_6_40 (LevelN_append s13_l_6_41 s13_l_6_42))) (LevelN_append (LevelN_append s13_l_6_43 (LevelN_append s13_l_6_44 s13_l_6_45)) (LevelN_append (LevelN_append s13_l_6_46 s13_l_6_47) (LevelN_append s13_l_6_48 s13_l_6_49)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_50 (LevelN_append s13_l_6_51 s13_l_6_52)) (LevelN_append s13_l_6_53 (LevelN_append s13_l_6_54 s13_l_6_55))) (LevelN_append (LevelN_append s13_l_6_56 (LevelN_append s13_l_6_57 s13_l_6_58)) (LevelN_append s13_l_6_59 (LevelN_append s13_l_6_60 s13_l_6_61)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_62 (LevelN_append s13_l_6_63 s13_l_6_64)) (LevelN_append s13_l_6_65 (LevelN_append s13_l_6_66 s13_l_6_67))) (LevelN_append (LevelN_append s13_l_6_68 (LevelN_append s13_l_6_69 s13_l_6_70)) (LevelN_append (LevelN_append s13_l_6_71 s13_l_6_72) (LevelN_append s13_l_6_73 s13_l_6_74))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_6_75 (LevelN_append s13_l_6_76 s13_l_6_77)) (LevelN_append s13_l_6_78 (LevelN_append s13_l_6_79 s13_l_6_80))) (LevelN_append (LevelN_append s13_l_6_81 (LevelN_append s13_l_6_82 s13_l_6_83)) (LevelN_append s13_l_6_84 (LevelN_append s13_l_6_85 s13_l_6_86)))) (LevelN_append (LevelN_append (LevelN_append s13_l_6_87 (LevelN_append s13_l_6_88 s13_l_6_89)) (LevelN_append s13_l_6_90 (LevelN_append s13_l_6_91 s13_l_6_92))) (LevelN_append (LevelN_append s13_l_6_93 (LevelN_append s13_l_6_94 s13_l_6_95)) (LevelN_append (LevelN_append s13_l_6_96 s13_l_6_97) (LevelN_append s13_l_6_98 s13_l_6_99)))))))
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 2387 = s13_d_6.length := by decide +kernel
def s13_d_7_0 : List (List Nat) := [[w3,w4,w2,w69,w23,w45],[w46,w3,w4,w2,w23,w45],[w3,w4,w2,w23,w297,w45],[w734,w3,w4,w2,w23,w45],[w81,w3,w4,w2,w23,w45],[w0,w4,w2,w15,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 309 [6516242358905252070,17879011179852880398,4599283732417560323,356417504563631102,6265603231212193523,3415685806958116687,7667219030704326135,17700731918224351839,1643585925353239942,14930823316935405835,7395156166016502599,16540863698955296622,801181753426972146,1006958087850817999,6848842596296362970,17631837843722598643,6045696462395169549,16221503853962353326,11172853302548341234,16589557470548635871,1450072077634268944,6510549583992086804,1022810654638432083,235102949496504543,16083249630406512614,7665177357531886528,17532396089667115566,1006325361973087245,10487772972113256300,17718572700086832625,1006166775473482765,11498480187832389596,7637245986402787223,7192494234727016022,5932824991852782942,7858206673756692058,10164052410512597477,14775741515862495455,16203722558455346783,16078660868616806176,7930264865044296672]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := [[w88,w0,w3,w2,w23,w45],[w27,w0,w3,w2,w23,w45],[w0,w3,w76,w2,w23,w45],[w0,w3,w4,w19,w2,w23,w45],[w0,w3,w4,w2,w23,w39,w45],[w20,w0,w3,w4,w2,w23,w45],[w44,w0,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 419 [16874521878594541653,16901461801391749248,10257123516340981328,14847801103102115231,1953416607256600347,6870334806258744991,9363229401289342549,1054670104106691086,17502453687313625829,6885535235884559373,15489551334448428919,16505313848496429851,13615893018012046400,6408868023033480165,10263572220723912510,1004560065085103918,13758742099903176639,3183190554572931777,3895887213165019615,10115649770587289798,14420246699760105670,39460457046653128,17415180668799874463,10123262872189812765,1128239796311887784,18154255795578984945,12881070891883001616,16104905206914296561,17991950448339679489,13897890406948125197,2159365388890498915,16112487994484628384,8854322549780756688,17856506417214290567,13475296882069661482,13843486668320353393,7382027552164311409,13972155024272321144,9151841226861846002,1238685384021078471,17420178290981732803,8119840349605371149,2159022406196571918,7688677224683121441,9825430426947559950,1957988432759574391,215116888755907447,1924121219371609003,13677151328653744671,16203805961255303034,6122572160192608188,421461348535031]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := [[w0,w3,w4,w373,w2,w23,w45],[w0,w3,w4,w2,w23,w45,w136],[w59,w0,w3,w4,w2,w23,w45],[w58,w0,w3,w4,w2,w23,w45],[w0,w3,w4,w2,w42,w23,w45],[w0,w3,w4,w2,w23,w45,w266],[w43,w0,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 488 [17415901989834541899,807544129204941085,14919047997197991707,4365194210604801802,1973279341321866059,9347398849054547750,13745515692585328890,18019428893080908209,12745666878443860253,16130508470720116149,16491015312595947424,4961680046905544112,6582920610858251846,17785386101898272571,9715044984522923533,3178213102947182636,17374309904342257179,2158006165137645356,2161379028524395538,16078625717705688098,3174653768946688801,14132822808599403400,17577746930039305938,14145455600165719020,2300325607062680498,3183155393525059063,1953267639433243675,1036310802226094559,15112015585409611298,2002709970117161398,17536765277385871134,12746343151111368952,13526263383062978449,12805896678013737821,17415524273236708081,13155610385408472645,1952995510191332193,2093603296395770163,12857693239563220925,15113995007224323569,13536274260002767291,18095990029443068129,16071086482216698397,1953170771177225745,1872604915574223079,4933260374325342483,4255476282348590662,14375102374239591327,5845100190857984114,8194284257544118751,3593692373429222686,9044954346852473920,3175915090809635050,4268038545525060063,3536252655745720156,4322596673527503964,17857025160568060791,17494188707085618957,1727976941421395997,1887398571820]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := [[w263,w0,w3,w4,w2,w23,w45],[w857,w3,w4,w2,w23,w45],[w859,w3,w4,w2,w23,w45],[w1046,w3,w4,w2,w23,w45],[w1047,w3,w4,w2,w23,w45],[w102,w3,w4,w2,w23,w45],[w348,w4,w2,w15,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_3 : LevelN true s13_T 7 s13_d_7_3 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 284 [2454012195715642977,16102936545756612726,17417420282247672881,1949521208066120566,7930260260971104515,8719496033067972525,1033628145143847710,17456586445868372194,17343467602758161181,12803931312203172762,2442399408406639537,16079016212755783950,17690031962162354225,1962227052081282919,6868645999552445211,3593606614937964069,12674539209883782750,5932688895746514480,296658008008421602,5855206336875077861,12948325986249212414,17357526439487738291,1216592152543503389,2160009835559858402,4294603859982147396,7614166073257990459,6510610379094435086,11914926123198308206,12656798588128356069,14624230049027438075,5899499161822033378,2]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_4 : List (List Nat) := [[w348,w3,w18,w2,w23,w45],[w348,w3,w4,w19,w2,w23,w45],[w348,w3,w4,w2,w23,w39,w45],[w20,w348,w3,w4,w2,w23,w45],[w44,w348,w3,w4,w2,w23,w45],[w348,w3,w4,w373,w2,w23,w45],[w348,w3,w4,w2,w23,w45,w136],[w59,w348,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_4 : LevelN true s13_T 7 s13_d_7_4 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 471 [9432056618203566314,6221817642262823909,6809700533704711966,7286258701376027263,1953301227145125659,2382277171096321119,6004060393462551843,2158087547341716747,17466948335175532612,15799154323124045085,14409109844851853955,9102301629943323515,8576575522801174519,1239851639684921243,2158760381610534691,5595142989611335764,12153096035444401702,17431036184939847591,5860715978093435863,9991348408343208565,8585582672127398135,18378921187628461851,17361384600220404599,16706946210710218524,2465534007711243760,7072378726084990331,17832151578997335992,13218543965670805447,1240663080036596410,6880013327892781043,16103886535524218811,1966748245652632673,6436236663651996187,122458110524854027,1956333810469278793,12119467255635778402,8192526781531495336,2160428057120891359,12948901581672881094,59585643437679537,5925368991872727821,13092214484289995332,13289406846921236691,16410380230360468099,7052421401016512944,8205342414272721855,12994104537873888177,12287618244687913507,4262408520964617144,1081061535151549486,4272541911387669437,17560580718052900111,3880733]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_5 : List (List Nat) := [[w58,w348,w3,w4,w2,w23,w45],[w348,w3,w4,w2,w42,w23,w45],[w348,w3,w4,w2,w23,w45,w266],[w43,w348,w3,w4,w2,w23,w45],[w263,w348,w3,w4,w2,w23,w45],[w12,w3,w4,w2,w23,w45],[w3,w4,w2,w23,w40,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_5 : LevelN true s13_T 7 s13_d_7_5 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 390 [2747788777040753193,4268154721654650978,13596615440152360731,10384064931551625441,11298108378421770564,12948818557203602715,1998487845774761457,6003891099424404156,10683018347321962771,12856582118645159707,10075029261382694433,8205390424385370762,2158739210912002487,8337201842370583526,4552923662951856910,2613538193060115217,8011687195372254532,17347719025056412258,16662044776374699805,4270896047437673393,9816455909120026146,4302940901618081595,15256457999178393371,4878712260017721657,12950614987410486196,2016908101617039347,2455507929440313147,12287546438289003863,1044115893299306360,2241492930333996827,16072909160665256246,16647026019775148625,5934155110398714801,16298775613593774127,6405848094402036288,4254550282344532894,7367672640141209355,1289613776586606846,1300999054189429215,16107157016163636723,16073881372087708033,4631829377]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_6 : List (List Nat) := [[w867,w3,w4,w2,w23,w45],[w104,w3,w4,w2,w23,w45],[w14,w4,w2,w15,w23,w45],[w14,w3,w4,w19,w2,w23,w45],[w14,w3,w4,w2,w23,w39,w45],[w20,w14,w3,w4,w2,w23,w45],[w44,w14,w3,w4,w2,w23,w45],[w14,w3,w4,w373,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_6 : LevelN true s13_T 7 s13_d_7_6 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 412 [5473339907778696678,1022570840352559907,2178586637194245172,6800685040190635871,17623794982221881573,10455420941986953245,18150918264306867697,16093927679641729309,11055198836279449233,7613649582157304287,2160480834931811630,4823549706532939465,17345542573615124959,17454296260022049309,7646534211208366621,2277165484920675826,820610296144511155,3508500039173652235,50437558808473867,7755725272287616496,816476573108282891,16072023308199922507,13736506466354904225,11217333899826688224,12903149587443578638,17296553420427828729,11234543680060344605,16072032970300860059,18067244388020256161,795847535581323195,14533643261097521631,17343562695602730180,12816999008668099010,1011985369910348587,12735249418908535707,12808447011415858672,12745480724186183536,2042696822631128880,16139526618601299723,17492507739538108609,13124163047955053597,2159394390623016887,8943569076848672620,13218322985579924556,16069031697721785015,8897894241808332433,13970160675138027275,14708188768161766905,13156785873285233675,6845665714609873984,6627340482495709373,4334164257422641958,13969917603141197323,17352896077773938174,13385224808997526813,11580608]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_7 : List (List Nat) := [[w14,w3,w4,w2,w23,w45,w136],[w59,w14,w3,w4,w2,w23,w45],[w58,w14,w3,w4,w2,w23,w45],[w14,w3,w4,w2,w42,w23,w45],[w14,w3,w4,w2,w23,w45,w266],[w43,w14,w3,w4,w2,w23,w45],[w263,w14,w3,w4,w2,w23,w45],[w12,w4,w2,w15,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_7 : LevelN true s13_T 7 s13_d_7_7 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 457 [17310494521281941211,14822688111541843997,13668884324188757492,4403945119880995427,13969984753350037717,2158574098604933296,7862709654925560909,10168552672729189452,2631492724056132363,12870476235499528372,2157471288251168352,13888451146606906285,16069037760563163326,13884848387263608961,12817045656929266676,15123031602277507254,6168913508917181373,18239006477976816796,13477878465096757727,806068586380204987,13815799323339358687,13457283426897607608,16275953106884277440,1979081330317467121,17573573491773444091,3535576376536354333,18129554734452723641,6781843175661609439,13617754043129979359,17861802838632192965,12546448818073210397,2159968036100760031,6650723863729659676,5498013465456730591,4319787056984023519,4957622944044733243,14760062090071561804,7186849518492458484,8871517264846975586,5547904728009785823,16077602131782262539,4955583340358192609,14149257735893175398,5480416588691803749,5498646589690994589,8578896377016962059,6637847447865080733,2158567553672961075,14250433523539196841,14754319642838817237,14263427013647670772,1035857399427130900,2157424467203192354,2160835845462024047,12473694553694403534,3601429740584515135,16275776085612801453,2676583264950285516,6785304390212197874,5959717314463184139,11465584868924241195,16346923927025512203,3925115770967797]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_8 : List (List Nat) := [[w3,w18,w4,w2,w15,w23,w45],[w88,w3,w4,w2,w15,w23,w45],[w3,w389,w4,w2,w15,w23,w45],[w3,w389,w4,w2,w23,w45],[w3,w31,w4,w2,w15,w23,w45],[w27,w3,w4,w2,w15,w23,w45],[w3,w76,w4,w2,w15,w23,w45],[w401,w3,w4,w2,w15,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_8 : LevelN true s13_T 7 s13_d_7_8 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 463 [4746545869998151254,3116018911092084314,4263781976328040927,11936037326100291371,3310397699691020981,3132025039751405328,7300988888287030043,7642144962001130166,13043232847671718586,6385916668210754482,12117812562904820526,9236310002515682725,12813499270962938591,1031920602784818530,16081123801581298258,3115131602941950466,13065542737113907935,206933598237774514,1034230255951420206,11918043749625888346,17890620885846988856,6365137570596454701,1359842093690969886,3311573850445131251,9308367665269250913,5959024454298654235,12943677324549873451,3122528047529600818,13067856615974054715,1961056715020111442,17488239501021424384,3310905201205952813,1306801640653905889,12877286820239059746,6183687844849906355,6521974577176062766,3652671270884129370,12682614911970452191,12890829415061480802,3112600812911274834,2486588118661341919,7074577449456970539,9418525134519721771,64505414466296410,4912099133194678391,13138524185935621625,13992115744501607250,13034030836798663467,3310905162840812354,1382027499254262770,16513474587499082981,12980269075710113538,65091000251458]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_9 : List (List Nat) := [[w3,w4,w19,w2,w15,w23,w45],[w3,w4,w2,w15,w23,w39,w45],[w20,w3,w4,w2,w15,w23,w45],[w44,w3,w4,w2,w15,w23,w45],[w3,w4,w373,w2,w15,w23,w45],[w3,w4,w2,w15,w23,w45,w136],[w59,w3,w4,w2,w15,w23,w45],[w58,w3,w4,w2,w15,w23,w45],[w3,w4,w2,w356,w15,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_9 : LevelN true s13_T 7 s13_d_7_9 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 520 [10098801769463664863,3409987064396745739,16101916166357750521,8299560386674619442,3313016410736177887,17926802835613891507,10323145340661781293,4818571170757677365,10164046303069482480,17995981549106477663,3312009526943653661,206923977512592948,8538668843901398513,18244890899850114347,16097041499541201709,3312189578180164146,4818599000824823684,1594598367092420891,16442061754346709798,373232723859208783,7072455660733027039,16105985191736726827,3311925695137838162,13353981608201785172,3313333069592997363,14677122394033938373,206899548760699057,8610727537452002802,16092537895350377500,1435517227082055250,7124504326309076785,17357548261431717364,1033684825126893101,4818752842585694943,3310747305382213878,13574657984701621942,12373070016158757811,5694506162162677695,12355765714200511732,18325955455084761003,7124434294191158573,17294230346995523359,11477192699004528429,4326618001579449850,17811982072570121739,4268087652459967245,3312242356043215583,8277500863827861427,14352404058294529530,14948256297198121695,589403444925559747,17402717163262786363,4309115782711748653,2754903227632836411,6573913300926610214,6031774913610595115,3310396073366731739,12947928290889317367,4279462273813589491,7506922489755616294,4289729169849507643,4298736369137803067,3403361588208608827,13655722468863882174,12949642486563220979,4278751633563955379,13799837460444498747,4270603220304214787,7361465578522488310,4775620157989672235,4120226735698887209,16356637199987242639,15851466447089498991,10596399486582127407,4818776541550594843,17883217694654721016,2235635753007575099,10685233078606159775,3445499701371769567,3111466337784438258,12876866850345931445,17816003484537226226,3310745151397160493,16072835328477182937,16077902977566649490,439218338]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_10 : List (List Nat) := [[w3,w4,w2,w356,w23,w45],[w3,w4,w2,w23,w416,w45],[w133,w3,w4,w2,w15,w23,w45],[w133,w3,w4,w2,w23,w45],[w1048,w3,w4,w2,w23,w45],[w3,w4,w2,w125,w15,w23,w45],[w3,w4,w2,w125,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_10 : LevelN true s13_T 7 s13_d_7_10 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 397 [2477869036024152716,16077886000954810979,11593177555237327618,2162609826795070339,4198163214461264099,235102949492252686,2441265939931595491,14925458161095551528,6426060196430405408,4774442523976143378,7660389135980570146,3310747350420390902,4281284920516730698,17988185646240867039,16086335196665875981,3310739647808810498,17573829895348477876,16125751936282391176,11646556443613994402,2166480122480222593,18027344858914570564,2455061175744603943,16653773837722305052,16080152980268985873,10310589883540698242,16105481580073590297,4908399273301909938,12879699253151146562,16149400152446579383,6493612465058684465,1968835184176801314,13178362309066678050,16087486729282534499,16078478809450659218,12745814896127455122,13996101058549198323,4333520735917205795,13353418202784932498,12214811379233000945,17984296018821308187,5301355645721346605,3314423785893115451,17562093708015493076,4267592952458205229,12889086152014016913,28770800565]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_11 : List (List Nat) := [[w313,w3,w4,w2,w15,w23,w45],[w128,w3,w4,w2,w23,w45],[w3,w4,w2,w15,w42,w23,w45],[w3,w4,w2,w15,w23,w45,w266],[w43,w3,w4,w2,w15,w23,w45],[w263,w3,w4,w2,w15,w23,w45],[w3,w51,w2,w23,w45],[w3,w4,w2,w15,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_11 : LevelN true s13_T 7 s13_d_7_11 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 418 [3415482424705638950,10028939915529495486,2462921379951075131,12839484220500255199,689859138221683381,12745824815525015026,2486728769028173299,17447804916497887967,13385465288559065901,3312726535890450882,10552742424428601092,17560586848489257787,12777239075442252589,8000910201286434303,13194264597369086561,12912628900553894738,12177367116309987263,17609882770735915743,3736067920109725741,14041973146824486386,3677802563949571570,16495440345275444721,3311187774083669680,4268124016516194124,12794510194091803359,8338257677253763555,3313856834708878635,10100997492469587767,4271016493471969555,4270584263596718916,17357918336899592772,4255377962741488685,3310906248412212070,14712692372076706732,13036845589250128699,3311187737329154883,1005344713867213820,17574094275815881566,14103623526178586925,17560787149214577589,12746377970777831725,15194928796037673907,3310908042918388657,1428449673673367429,3310183187360293599,15194947428017221709,3601422101118848496,13686966363110891437,16079027125056117617,15721486869846685026,17612221316493865745,16085534254423124781,6714297385153180114,17929638795250422495,16122092796359187757,3314318234721582290,7079206914141380605,6798762368493282854,3665830004874539238,2535371418329932538,2604250133726896398,415139561158290930]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_12 : List (List Nat) := [[w3,w4,w2,w23,w142,w45],[w3,w4,w2,w887,w23,w45],[w3,w4,w2,w143,w23,w45],[w11,w12,w4,w2,w23,w45],[w11,w3,w4,w19,w2,w23,w45],[w11,w3,w4,w2,w23,w39,w45],[w20,w11,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_12 : LevelN true s13_T 7 s13_d_7_12 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 333 [2187076351139287014,17357190933706044129,16347853539447594764,1649125677248425460,18329954034907275054,1023976969506972936,16397093815844942287,3473458448164068864,11593854119340564526,13525118501415851493,16122374271604304200,17162647232159022306,1221283889141381515,17500865995339915033,3311950296052709554,16527755840184246095,2370704497038011891,17500751700576170719,17500719451743641385,13687247459345887419,17451392183512560,10091171623159792607,6714290731857541004,4579146169154002828,10137090320219967800,4398763994167780925,17421053515915940821,17922274844874592317,16109444002530422845,4464478862998108675,279170666559954864,15194948996128958910,17553639476154661302,17993593692836236845,13703873165586853949,11199311938223558043,5553287916859368998,16109444002530415829,18064804379369536003,2040480224690254141,17803819360669799391,4465622356354367805,17363103244298951841,1432017414073028437,17923222468499995058,17383329498028298557,1040826022241510367,4201608301328142108,1088971906612314897,16086925972951122111,4463669621668311571,2584875137176428338,6]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_13 : List (List Nat) := [[w11,w44,w3,w4,w2,w23,w45],[w11,w3,w4,w373,w2,w23,w45],[w11,w3,w4,w2,w23,w45,w136],[w59,w11,w3,w4,w2,w23,w45],[w11,w58,w3,w4,w2,w23,w45],[w11,w3,w4,w2,w42,w23,w45],[w11,w3,w4,w2,w23,w45,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_13 : LevelN true s13_T 7 s13_d_7_13 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 460 [7016836309016294966,17850782024309846578,17414076374333492525,3310157491017424429,12867415197127407326,13412809367933662826,4465797403453308407,4465522148733062224,13615189877593975762,4463933505499166647,2585033466817273618,12731870982919372287,16076509588202238913,17568470829479741906,14502875288187039970,809588051602190579,279201785058382607,5998218782352555510,17812826568515064799,12699583297112474429,16108122025456706527,15975876282096138547,4480501341498453488,16108209346701013211,13670190977453354722,4268245924431212024,16108010440552739551,15403223288865938227,17520092446706699600,3737859851259978557,13777601476962416829,13926220260924324024,7072471304263743678,16108035063424572687,854429610811109955,18357999326114671627,16347789242863378384,13623367480719969988,4466743795487323056,4917359840338370385,5063377942416187275,6758701393587677478,3313449564733422539,16481926395705815287,2757293068521544624,11265082007977673695,16106066320526662539,12954942838465755411,279204682514807243,4465522662989512188,16115073490253482820,13239878880942078787,6976885045590880703,13174222963645348707,1649125740775734127,3312955039793361915,8066755138019982127,14683349262624862818,17599502486297656827,17461545462572012511,16127458418756629821,14463947781854590243,13309636493913177589,18217314612192558584,15208994263700529138,7233991386916762700,14840201719599565773,17506162866063883067,17308423401659298549,17922277387493143869,6142340704942921021,153229596626571]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_14 : List (List Nat) := [[w43,w11,w3,w4,w2,w23,w45],[w263,w11,w3,w4,w2,w23,w45],[w12,w3,w455,w2,w23,w45],[w12,w123,w3,w4,w2,w23,w45],[w12,w123,w3,w2,w23,w45],[w123,w3,w4,w2,w23,w45],[w123,w3,w2,w23,w45],[w1049,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_14 : LevelN true s13_T 7 s13_d_7_14 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 432 [5027342361773520484,6641775768390133340,4465838759792713062,17671554009206328277,8635404194440543115,1239531958915013980,17500859904477742531,1170359431360796099,4465059406704106588,4465522144974965523,120771100331313926,16096416293441380582,4465622354386352915,15771522692404841254,16347815602464412090,12469933913322420944,17359923145197504771,16096496179371515965,6135462926287942739,17357560030044893010,17357513145687619133,17343467602774939197,12948050568261887549,17560583210650713584,5944502971966793277,14284840457626345042,7288606925046300146,12948610558272386645,13054616684561585330,16330585698056088402,3342760600213473520,2338457883553029902,12876043270210445070,12876832248744424112,2676650204535596372,4463263441457194277,4464320532434324279,3340077129315072855,1745256617724957274,8592296653303068696,9287981425294702565,9287971529719906533,10898135746361641813,4463544095481257803,9287867540970921911,10264793774334904431,5256352242416448479,17461109218792648181,16084674180957542461,4464901075865826435,9502481130704854904,12271794979536911866,3183801773722182306,12735583820602991154,16149400152446120628,7729]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_15 : List (List Nat) := [[w12,w3,w4,w2,w23,w437,w45],[w3,w4,w2,w23,w437,w45],[w898,w3,w4,w2,w23,w45],[w12,w3,w438,w4,w2,w23,w45],[w3,w438,w4,w2,w23,w45],[w900,w3,w4,w2,w23,w45],[w12,w3,w4,w2,w23,w45,w439],[w12,w3,w155,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_15 : LevelN true s13_T 7 s13_d_7_15 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 417 [7196671106733273570,4463885533459946286,2347465225959056360,5958933430681132814,2535353070858057003,16085515473683461042,2455195350260150931,11180663426506953249,16690588302836833906,1589232105661128465,7583487363016900083,9889326305682887647,5629803085750853393,13772756694073516714,4463669918820340259,2166767837158563769,10655247591599378919,12835795765714624029,4466554740447526391,2174820664105153270,3310676113483882272,3396547734963692175,4464109291055293027,7143381065007827722,2534034188574829346,9485602137529393714,3750989288492438371,12872377879769247796,3721063037916945975,11721266883339694560,2173073828899321890,2784314399989054961,12732437767722825714,17345942974691980466,809408387632298557,7196570914660236185,15789747698770244132,2572753726103633394,7073451729591697211,4278613938164380258,12267228938670945014,2610731173959121723,4463544579360017394,10655271062858347031,17429601676129144366,17561271441773735725,12867874009005291186,16829391005856291]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_16 : List (List Nat) := [[w3,w155,w4,w2,w23,w45],[w12,w3,w18,w4,w2,w23,w45],[w88,w12,w3,w4,w2,w23,w45],[w12,w3,w31,w4,w2,w23,w45],[w27,w12,w3,w4,w2,w23,w45],[w12,w3,w76,w4,w2,w23,w45],[w401,w12,w3,w4,w2,w23,w45],[w12,w3,w4,w19,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_16 : LevelN true s13_T 7 s13_d_7_16 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 494 [3224332907249869417,12837840259440685755,13157331911145198115,4258456584696056131,2002960252258684451,16110417902606335167,4467469537477787043,12961143377641732363,12961143378178603410,7307835496567475092,17829950315675314773,816870118285580861,1031523672854455650,822819460975157003,13065141907286330171,6200982491157713586,13020668152246504293,12748017443607327666,3110366625643452498,5815645413530348317,12840416423749869326,12748095373481289586,7039129185691195474,4463266428441285989,16081011951752915883,17488236159224339379,7302061414220417853,12961319311706731819,3122678160101126846,16865508573702990651,12682896387119534768,1032086462338371153,4463826660437964075,12748095738553217564,13072054780682393682,13054621588544443938,14114047084171378160,3122449562002649779,5099164790382996309,12982549257413929794,16080959344330760738,16071987161506642115,14114047844695587523,6364343742737069404,6137090950900512517,4542790466251318571,16089966673929482424,7161306564054425987,798144145241869067,2356066105656609587,5814350256673022134,4254550287420011819,863633332750245643,32151870627595]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_17 : List (List Nat) := [[w12,w3,w4,w2,w23,w39,w45],[w20,w12,w3,w4,w2,w23,w45],[w44,w12,w3,w4,w2,w23,w45],[w12,w3,w4,w373,w2,w23,w45],[w12,w3,w4,w2,w23,w45,w136],[w59,w12,w3,w4,w2,w23,w45],[w58,w12,w3,w4,w2,w23,w45],[w12,w3,w4,w2,w42,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_17 : LevelN true s13_T 7 s13_d_7_17 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 478 [7367319097492238815,4465446432811118823,17497574379139865384,34408068592647485,16112647042940969951,12961231350771379186,863633332589253305,4464426086217077727,9024633870092590941,16085516040619480031,2465264936933268179,3122414449551351990,4464105928604454411,15942176242871765949,5407431654752538379,12745480724186104799,18031832368865861424,1011985052077918987,16420121208889988063,4485007864445681136,5637929172612657631,17790308330401296613,9096691464052624701,3665656287747586875,4465227184337815034,12370060232518524727,810067427896275219,8897933285186891691,16135621143973584651,12735668523464784355,9502396249578468528,12733530215880730917,1027024127721201408,820230340428560651,5959681824774621990,14861311301512989515,859692739533409035,809252701480024879,16085515834950040331,4463308278922607219,2157474584879709017,12853957176360582125,13059122486098916274,17572829910801626032,12894895603112080304,13039010791724807091,2357181844413366448,13065143045402528610,17572776774711959730,17631786826965692598,12733791466473327473,16432239763082436352,4254506553332445360,10321678547797351947,12877289651750228447,4465868646735803315,16130751132199018413,14654092539958771570,13527555705366934495,10685086519673830896,2368874909796253627,18248012655023492600,4466431595561827083,7196500472980664271,9502343800290786681,4466994545114988473,16077856026341400559,5306330608711909267,18425268273489895182,1174861640443624214,5962412630043058018,17347236703793706283,954191254144102477,13543413760989914079,5786551847763178419,17261607739]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_18 : List (List Nat) := [[w12,w3,w4,w2,w23,w45,w266],[w43,w12,w3,w4,w2,w23,w45],[w263,w12,w3,w4,w2,w23,w45],[w3,w4,w2,w486,w23,w45],[w904,w3,w4,w2,w23,w45],[w927,w3,w4,w2,w23,w45],[w1050,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_18 : LevelN true s13_T 7 s13_d_7_18 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 361 [16120421508050263611,3724724536375229059,2613128175876850608,17357917520857348932,16092123615476449341,16072004616287287251,13132230686348801796,5189518116127916259,6031083109794165819,17559738377692723982,17344404205755932749,9039819224519524429,14104011655184511927,12912859759609199413,13020996393145090995,14114064882064027875,17562600246171530166,1422298414136938301,1338658777834844194,17344124481804853792,17560573688512770125,14042187482847461453,7439367037203116469,10597316109856399131,279132875712551236,4633625552637214194,16503720538825613115,16083214525077185958,17371755072833059906,4705684456638259533,2526542339439255347,16086928655631324383,6189638051456481044,1503959345301969422,4657089185871629081,5769082865989246784,17344260161411167166,284094005168242872,17664707263502624259,16628117628144116309,5648233426250370592,16578615672902334949,726450653997174357,3748123195196366606,2162572494723350115,208947]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_19 : List (List Nat) := [[w909,w4,w2,w23,w524,w45],[w909,w3,w4,w2,w23,w39,w45],[w20,w909,w3,w4,w2,w23,w45],[w909,w3,w4,w373,w2,w23,w45],[w58,w909,w3,w4,w2,w23,w45],[w927,w4,w2,w23,w524,w45],[w3,w18,w4,w2,w23,w524,w45],[w88,w3,w4,w2,w23,w524,w45],[w3,w496,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_19 : LevelN true s13_T 7 s13_d_7_19 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 435 [5901406895501354982,16217006923212579294,14136222482563146018,3541200480045714931,3825089225415331888,17514781538721665329,16226879924792074829,3976980995025997825,217038145816158007,270236950203674849,16087506513725337675,17296660269302310180,13326344820375884109,17356939098430128352,1595645565334517040,16177578518347457759,17335003636278906353,2370591139591463501,16082656637660535906,17294298430200350756,16234896132061213005,1012096347614942431,7197405667404555487,5931611619789253182,7052670147325548370,6286557057728504078,16083111701637911223,17810367093771045668,13068642233898222157,13054713168107238738,17866428397100785520,7302154443356963661,9378613746021229867,16068890832370346786,9736310391816737332,17830653484030646874,15500076358804390733,9592737461778621809,9968249771238786830,5849709853341418510,7155641151535572357,1586750764255]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_20 : List (List Nat) := [[w3,w76,w4,w2,w23,w524,w45],[w401,w3,w4,w2,w23,w524,w45],[w3,w4,w19,w2,w23,w524,w45],[w44,w3,w4,w2,w23,w524,w45],[w3,w4,w351,w2,w23,w524,w45],[w3,w4,w351,w2,w23,w45],[w166,w3,w4,w2,w23,w524,w45],[w166,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_20 : LevelN true s13_T 7 s13_d_7_20 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 461 [5616750728417531478,9764667354467216259,6170861638403654183,385720062957802795,8456692334685539829,6153962684377069838,4554510375287981318,2830301555372068375,6282047886476722754,8585072486705158743,4921853912674419935,3544580513256129652,5616324297217897845,16073640849623417684,3900786884199126596,3544639966291365459,1373055840059411953,1820825400913237809,2742709975195467249,2370959760513113638,14927819639816790642,2385857627179732464,4962918745761963838,13980666324117746206,802318866696578856,10099535549294611490,5616193761159119026,17803141864207202274,796617220971541325,5616186184875513363,3840994386411577109,13350040515655259359,5616189210971426288,5616434372419051381,6115622587799331237,5616382438546923387,5616003393504670372,1666910694367355621,16137890549626850801,2760128324258893924,9467937965983558322,17682503948172676599,4463316228466304589,5616943446265041778,5617297489064681350,3079728632458769590,12831506453720378151,8085333462819711786,17803142001646122207,7227704781017957197,5620040295862104545,8421475451720228854,8421472320399822322,21]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_21 : List (List Nat) := [[w3,w4,w373,w2,w23,w524,w45],[w3,w4,w2,w23,w524,w45,w136],[w59,w3,w4,w2,w23,w524,w45],[w58,w3,w4,w2,w23,w524,w45],[w3,w4,w2,w42,w23,w524,w45],[w43,w3,w4,w2,w23,w524,w45],[w3,w4,w2,w23,w498,w524,w45],[w3,w4,w2,w23,w498,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_21 : LevelN true s13_T 7 s13_d_7_21 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 466 [13054543354136372774,5616833482841594706,9749716462061281639,10902635619766521337,18119353110478596386,857740005020256077,12791031449159288031,17748122446535740912,4340580870618313951,17465628821075039305,5616036406166774605,4268116457361310984,5616236088100156639,1262378999552344295,4901086609693937683,2612162703218639792,13065054672979886112,2323931148897804034,12817341631320572482,13020948547105656323,9574371432904831920,2847646468955942918,195153102251548430,10830591219865948464,18051798545981867231,16129446337407072333,13596843229265507460,5620005111541398705,8421688688342392709,15514323974644714994,15586390668936236528,670466764403803359,16227140611622915572,8149036301890027824,1383613196724466446,5616067135414031583,1386568364906976216,16515652174082008080,17539635931341780784,3537741193118185805,3534887102120538337,5616084727600141535,1013560673765102056,2834830346173162002,5617030777156865650,4257676200295849941,4756102567549699295,12896944983560553186,2964037205672140847,9903722832735183362,17329065076165458855,12778083852610913357,16112354303369891315,10727451340200515940,2382422920682411008,14]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_22 : List (List Nat) := [[w509,w3,w4,w2,w23,w524,w45],[w1051,w3,w4,w2,w23,w45],[w3,w4,w2,w412,w23,w45],[w3,w4,w537,w2,w23,w45],[w3,w4,w2,w23,w524,w45],[w3,w4,w2,w23,w1052],[w3,w4,w2,w23,w172,w45],[w3,w4,w2,w23,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_22 : LevelN true s13_T 7 s13_d_7_22 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 270 [17345981134950326822,3284495357167389005,6115622702439866638,2385023171499520544,16321786837188485137,2520131163484933616,16221541321096950305,16590725567517630065,16599804294227447951,16120122433105186288,5617014438655553956,7124431969771118410,11880331225092906811,5618703289024831303,16581309206219775914,16626825891985379471,809984786232848560,16087056856110769375,5616517648126701748,4273336271773830106,3163239654855324895,16546477544520442470,16072488223660711441,2166485301884617860,6766133158155472370,12674921830537225310,76664934546181712,8885028896583077369,12271739005077861599,5616194678755642873,2395933972016003531,1295715011287272944,17370600227480805350,16085817674140949581,16077486591178568900,8116]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_23 : List (List Nat) := [[w544,w927,w4,w2,w23,w45],[w544,w3,w4,w19,w2,w23,w45],[w544,w44,w3,w4,w2,w23,w45],[w544,w3,w4,w373,w2,w23,w45],[w544,w3,w4,w2,w23,w45,w136],[w59,w544,w3,w4,w2,w23,w45],[w544,w58,w3,w4,w2,w23,w45],[w544,w3,w4,w2,w42,w23,w45],[w43,w544,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_23 : LevelN true s13_T 7 s13_d_7_23 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 461 [6045563418626093926,16515317820895208238,1663819675926011417,1202753905365372403,2748898151435927582,221536282903515921,1532595175081238787,11880244453490235155,2746155566261870109,1255464120202113890,224638004025819923,16085847837425054128,17959339118455289796,13885654989974268493,17959245098349252083,1081923565540256589,16256954460978483027,14186264394227011056,920105418679516092,3048371458741222832,12746328254411235291,7233977684331912973,7088669871894819035,16091449840849846482,5616042477100076484,18356784506242937101,5616552673194286413,3729210243497198125,13623190187275059985,4674801335604497904,2162766633300454414,7583882533685035631,12803745443856758459,16121560989898489020,1030121342881215412,17468704252276636091,704067625498606925,13524376529172369712,15338981531826052875,5616394941285355000,1771285956273238458,2749143342528914462,16084453740617143057,15338980177578162900,2758821945049014584,17567783445514761058,1377560445957954893,1564120284722566935,1374155673483404318,4167200759595742656,481]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_24 : List (List Nat) := [[w927,w3,w926,w2,w23,w45],[w927,w551,w3,w4,w2,w23,w45],[w927,w551,w3,w2,w23,w45],[w551,w3,w4,w2,w23,w45],[w551,w3,w2,w23,w45],[w927,w3,w4,w2,w547,w23,w45],[w3,w4,w2,w547,w23,w45],[w927,w550,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_24 : LevelN true s13_T 7 s13_d_7_24 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 402 [15338994409523008805,63629085336604207,2175273689114018018,16511644472570687968,2689463574491094819,4489511263404384288,16509640247821524779,5788061560793158946,1019472538141072976,63614315639792863,5616753878909014565,2689302439100896654,16365520171003360594,5616244175728958033,11936058186721716382,16554755009019963493,9287883568789684287,1961162973815079141,5618330855948884736,17872597062672840910,2676586395008888397,17644875693349031411,15123653810876968961,5616521857323585012,4561568351300870750,16312708690407009327,1585323291343924017,12837988592285507681,12840367935325844009,16090604239855983401,16115243339199337972,4104150683224999924,16083214245542098143,861558841812057859,17433502285345120030,17645067390996819789,3460418176321586190,12817839323560747056,5616803332284632564,158156223453127278,1594884862842643970,975731548257]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_25 : List (List Nat) := [[w550,w3,w4,w2,w23,w45],[w1053,w3,w4,w2,w23,w45],[w3,w935,w4,w2,w23,w45],[w927,w3,w18,w4,w2,w23,w45],[w88,w927,w3,w4,w2,w23,w45],[w27,w927,w3,w4,w2,w23,w45],[w927,w3,w76,w4,w2,w23,w45],[w927,w3,w4,w2,w23,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_25 : LevelN true s13_T 7 s13_d_7_25 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 460 [13423964633952036363,1226632090060606368,4629736004779389195,2644206993999594975,2432537685955191307,6770233000933919520,16083281159259026256,423089878351261957,17880032322953162807,423215623160627293,2504104725534678570,4306210638803370531,6926028115591421982,15180837000822546466,11565281235611689770,6769156669557473440,12745859023021211648,2162572478518092273,230212241506447363,423104354353246259,3102598992873270062,13065139009273924485,6156954389185738434,12821851429516928299,3122403419621602098,16080994321719569237,13138515389181559061,1575978580109889106,16081093314432001394,12876304485880870388,7302092370778459729,6143294657206808913,17547485304939675905,217111010705903437,8430990381521637605,144767601974716453,11479095479273936264,6221164609615715824,3125882913372329758,383568286655649247,17812712012392714325,1179366890598039117,16226522449340994323,3522154749821608544,269496801]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_26 : List (List Nat) := [[w20,w927,w3,w4,w2,w23,w45],[w927,w3,w4,w373,w2,w23,w45],[w58,w927,w3,w4,w2,w23,w45],[w3,w4,w2,w564,w23,w45],[w566,w3,w4,w2,w23,w45],[w3,w4,w2,w23,w572,w45],[w946,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_26 : LevelN true s13_T 7 s13_d_7_26 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 324 [1681274372807253809,1261392656299204115,5616849987795384115,3666264555198133167,2374716436986659121,6768945570152127232,423215357815545745,1027348528067043074,270218599401381632,17415804532282275115,2165411044212719965,16072808168225052127,2477577930955333397,6769773562769527478,422406041202786513,17352173583262937520,17346473801178706013,11881913080560537949,17304482396173082853,16083020513892307549,2728965025180808229,17382548922080321014,13236887700158648925,12950705318764231491,6510531973422931443,1202956284249968229,12973537583542642143,16072113761903114227,3881834539402706469,17453101205217653680,18330835616192475997,3319686879559345416,16081815740018406879,7581210741045065525,15658438530359488782,11937387116580913473,14077672870987560245,3761122406754545891,6769818320628506676,3174484206563]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_27 : List (List Nat) := [[w188,w3,w4,w2,w23,w45],[w576,w3,w4,w19,w2,w23,w45],[w576,w3,w4,w2,w23,w39,w45],[w20,w576,w3,w4,w2,w23,w45],[w44,w576,w3,w4,w2,w23,w45],[w576,w3,w4,w373,w2,w23,w45],[w58,w576,w3,w4,w2,w23,w45],[w576,w3,w4,w2,w42,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_27 : LevelN true s13_T 7 s13_d_7_27 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 445 [16072825190120052294,1018110557050252210,2181401444500962915,17502114351978601968,7194351695808435293,3676632899059202915,14056069482055851787,16151603935594948104,4903858969769216192,13031017864583470576,11186420166744497657,13158231913950458081,6770394439897669907,698729121980586852,17313066174825740720,7742916952261162077,4288656057944000875,2454006329511593439,11201681458579460534,17993109700461485561,17347601293899777117,16076778727666360925,17817892699370537029,4559296369704096861,16574094375239528550,6187694103686308384,6187664474265131777,3629332541694717954,6007223195783258027,6768921999032660737,7593554180984332500,17983597243452809113,6769114290174509661,17953117269766565891,1970765621525624157,6187740682942211221,10705589123573287317,10441193495056717417,4734788880328646130,1986338745352576772,10891356887441838521,3881823834215767545,1029387291159990425,3881990891271993209,3630303260801852259,17623482655961979186,2740041653995050077,6187669451485253860,5282236237044080122,123908]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_28 : List (List Nat) := [[w263,w576,w3,w4,w2,w23,w45],[w3,w18,w4,w2,w23,w45,w579],[w88,w3,w4,w2,w23,w45,w579],[w27,w3,w4,w2,w23,w45,w579],[w3,w182,w4,w2,w23,w45],[w3,w182,w2,w23,w45],[w3,w4,w2,w23,w39,w45,w579],[w20,w3,w4,w2,w23,w45,w579]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_28 : LevelN true s13_T 7 s13_d_7_28 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 454 [144368291053176417,4630836251192813058,16112513734000736526,10512685966258943029,6221193196726410736,6768925988286180158,7794339259723295685,4937144450277004767,13065704885727472427,12734590241129976498,17780323341427404978,5932004137313441373,3109275878359742053,9530382258470666928,3111516089560542020,11936131290561163957,6223398978468916043,6153420310053248797,7340633705019520262,10835080346236618072,7340588890849542401,5768636488783769178,17297030805077731333,16546476901045159517,6769165662717732256,1736200218421029078,9287976747626964024,16070501901227360485,8493558274780430181,2676586395008835137,9472723142660030948,6295451866855929311,16462730260665234911,1096027335719805537,8493524352456897835,1011187716990201973,6769094261838804447,13212982075448221831,15518824065917214192,72413854090878448,6768913217737859680,16073195195985879175,9646503780615721093,5034758309144813313,8103794180145667840,16068855567356915824,16069688206201717637,269686149]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_29 : List (List Nat) := [[w3,w4,w588,w2,w23,w45],[w589,w3,w4,w2,w23,w45],[w3,w4,w2,w42,w23,w579],[w3,w4,w2,w582,w23,w45],[w1054,w3,w4,w2,w23,w45],[w3,w4,w2,w606,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_29 : LevelN true s13_T 7 s13_d_7_29 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 322 [2478037688635404860,2180371278311727627,5407592490991925259,5638707248121252683,1027666287104745264,3262654458381894,9646547338602985444,16467559233153047687,119448682350113536,12878935612669169219,17430104501371253291,11243733886529500509,12060059268079707615,5442001251921528287,18152879512142805790,1467597532099010795,848196116435852788,16462730265821574238,6769723897968287234,3437085528485389496,2531694939879748347,16121785358825562674,2178115191785113189,9646495472521458148,7235002244924390973,11646556443613992420,5072429772752085377,2389954193401528646,2180271215500075538,10369061233923055873,7053796288505736784,6773279561311186958,6769758942682013449,44546718856769833]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_30 : List (List Nat) := [[w3,w4,w955,w2,w23,w45],[w3,w4,w2,w23,w1055,w45],[w3,w4,w2,w611,w23,w45],[w958,w3,w4,w2,w23,w39,w45],[w958,w20,w3,w4,w2,w23,w45],[w188,w187,w3,w4,w2,w23,w45],[w187,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_30 : LevelN true s13_T 7 s13_d_7_30 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 307 [9104605376632885222,798427819767914980,10799448691457278721,10369114007446352054,16213273436927733328,7774354670348329218,4892493478382340862,11051256831949202206,4676458539023987683,9646429259560497342,6770482399847931390,438556731286557545,2748885487421461983,6768916069631433472,306491998849851609,502536181446018582,17298061697558253830,6769103760793733469,47672569337283449,16069108407110427174,17296740608069471637,978933685585713757,16078384092389463326,2640762100722377381,17488926803162932703,11952280345059748445,12746630489943966392,6510417113995881298,12276233039886570580,4042007297488974056,16537305678375920997,6772470317363778946,3178409243651203034,17492755790025136940,1776477]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_31 : List (List Nat) := [[w188,w3,w4,w2,w190,w23,w45],[w3,w4,w2,w190,w23,w45],[w188,w200,w3,w4,w2,w23,w45],[w200,w3,w4,w2,w23,w45],[w188,w3,w4,w2,w23,w622,w45],[w3,w4,w2,w23,w622,w45],[w188,w616,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_31 : LevelN true s13_T 7 s13_d_7_31 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 439 [17573655278938812642,16080189517204695901,5053842682579723189,6583683086837408326,2700855709114217951,16071545751666908658,6770674272049167029,3292935267064078283,12981304054296751538,16959978794925611821,6769127802865169887,4349905684548357916,17896282348944934367,1115870137822345808,1124877314045009397,16117360455622654133,6772786979632184261,15411051147259404268,17570194907198961841,7880720306278714717,5239549136687947249,11339493034249008267,17491239859688278923,17459063961279212381,17429541190350551645,4931092898037026141,18362828255938302646,3119919383751753053,16111942530717048619,14133463360328299237,16322375508668451694,6769203899298427056,9358269693818876766,2516423723048954991,16071991109922767596,16072078637204289253,16564041098045208805,16122427004438234298,13755646783024839909,17363029178026188272,6770252481472438109,6769554957251174975,2522583013923877435,1020910712371159757,16095686899923899061,6773367521218000629,18011548132791231103,6770149111946129245,1354788345283495087,3230248700711412002,1016151252160079648,6769419717328313978,1150071499029406175,1183867331881758192,2378570485342823649,5430763195615845646,5044561551065701874,16069413975304261732,3325420160541664006,495129894491990784,5]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_32 : List (List Nat) := [[w616,w3,w4,w2,w23,w45],[w188,w3,w18,w4,w2,w23,w45],[w88,w188,w3,w4,w2,w23,w45],[w188,w3,w31,w4,w2,w23,w45],[w27,w188,w3,w4,w2,w23,w45],[w188,w3,w76,w4,w2,w23,w45],[w188,w3,w4,w19,w2,w23,w45],[w188,w3,w4,w2,w23,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_32 : LevelN true s13_T 7 s13_d_7_32 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 496 [9485602138655703651,8101396164075450595,6639931153144230114,144716767810037186,4168370487598018034,7922731008590798622,2678237577886098352,12838403570775305000,3101672435914815618,804785317029524959,6161045199791777247,64505414462363222,3102490555687175903,3110673612242185721,17488236191935230389,7302061416099873133,5260962026510935339,3135960057362328468,3110611157426495275,10407246386006712139,16076459043221320421,176334362577797654,17489665240212350259,7301232296553844317,222610444258399589,361783598150588127,3104412665899590160,7922593733305049777,16441399065924545377,1054094135710945968,6769676349883516203,11560163184775181214,5958514117375754981,6531924064713760539,16111725586356262570,7228408290619660741,7924415879891477141,702963897382861217,20636614209645381,17452234010946453983,3675503413123141997,1372195106991759115,631172871848234033,4674741214720996638,10941438029651716,16130308332786409246,6772224028588242851,16563973751352516556,17357241703803543035,1327984304716988525,2480905129170787826,2781987904446211807,16092123614998993702,5034758323713281814,7923720872476700144,17983557174615305074,2608807930012269]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_33 : List (List Nat) := [[w20,w188,w3,w4,w2,w23,w45],[w44,w188,w3,w4,w2,w23,w45],[w188,w3,w4,w373,w2,w23,w45],[w58,w188,w3,w4,w2,w23,w45],[w188,w3,w4,w2,w42,w23,w45],[w188,w3,w4,w2,w42,w23],[w43,w188,w3,w4,w2,w23],[w263,w188,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_33 : LevelN true s13_T 7 s13_d_7_33 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 496 [7925533661723488801,2518196027758866914,2800957679360238118,17358002634672528885,8597090365842461549,6771643484310494711,12818897461934677980,13839029702068428272,16069748228176605185,7923580927210288182,10623411125799542643,442023603823326943,6769107524742286928,17832423897727820019,16139878487071652445,17392723588185715314,3317658324853444445,10685976348020913887,10820222006111353163,13371703922618399126,5263018418499378672,3123543523900926246,11400545605911118917,2975069439964667657,10440071961494775442,10396241999223413094,6771603738945709200,16073168921617096493,16470948685465715189,10499994158499776913,442235627826107871,1226913247881732390,16470332761310532400,1472097172896003330,10685163322556434143,1987768650156621892,16126086214949138873,10389344730304453077,17716886062995557878,13044358568556322296,17004444281806214129,5106923318240340832,17416896519386083332,7692114656866387,2800957924589258463,7164651098729508336,5048049504274558528,18063721562817027998,4259101199420046089,12889086274349938143,1419108175595855357,13097511993496286656,17338841445374376707,10479296473661907309,3954022406664150784,7356172740974796551,10400384253780058659,8738131570764038288,3744144525629559223,16069094797183290905,14944310]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_34 : List (List Nat) := [[w3,w18,w4,w657,w2,w23,w45],[w3,w4,w657,w2,w23,w45],[w88,w3,w18,w2,w23,w45],[w3,w1056,w4,w2,w23,w45],[w3,w18,w4,w2,w23,w191,w45],[w3,w4,w2,w23,w191,w45],[w662,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_34 : LevelN true s13_T 7 s13_d_7_34 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 366 [6344261635570565861,5106950340440577550,9630285503839878025,16115386177855968680,5960165225334799174,6489223680398086750,2381879917669669550,7922434432278388494,6259990760322949076,17462390050663001584,17894022736221255021,6259871878434280813,6365140258524192390,13054618882932782379,830190586931187362,1948833155376568031,7141518710284934939,12957613356048671523,4483108592641121840,16365663107403494452,9572478933746785793,16749142287037151111,16108626960157536529,9978321489805938262,8685977458563320334,15598084734255584991,3320758071922204148,17641186957300008415,1695478845384017245,7412795304847093272,1886464427442010224,17538951154987375118,7412729365502314093,6980932646816575766,16217727343834243361,7412791318429307972,2166441492632772233,9358795047552625435,12734604004493760302,7697]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_35 : List (List Nat) := [[w28,w3,w18,w4,w2,w23,w45],[w28,w3,w4,w2,w23,w45],[w3,w969,w4,w2,w23,w45],[w3,w18,w4,w2,w23,w45,w967],[w206,w3,w18,w4,w2,w23,w45],[w206,w3,w4,w2,w23,w45],[w27,w3,w18,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_35 : LevelN true s13_T 7 s13_d_7_35 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 437 [9289426853726171829,13170427158636296718,12878232833394925441,16104905833510801026,12402502984966900582,7194058385596025611,17884818460918358819,4891930517402019437,13831081652278264643,1025453881215892983,9764710188220645856,230211618886065719,801221297945608419,12902578946636451627,4067299019205847954,7922825806260072840,13035705353371486231,7823727678009601520,15568164948305287435,12747486379499006854,1964728874916306821,12891674366068511160,15711664514259357313,9833265757001816998,1990846431691453109,7923927113519704234,9644630832046991431,10256630996739304235,9642743480082720479,16076455437157696984,7620814492388463990,5280130369647680392,7922273161653230173,3312899778519401351,15154042957283171328,14795977808162447260,14667301270839549849,9807583021529692253,14370418473986125305,17782127188672083679,17782111864228542317,9621985056660199533,16072928218673766174,9718537652107379590,6292290827160225108,3351664290931324203,8599744406672584323,9718618934490859231,133620181348792]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_36 : List (List Nat) := [[w3,w18,w76,w2,w23,w45],[w3,w18,w4,w19,w2,w23,w45],[w3,w18,w4,w2,w23,w39,w45],[w20,w3,w18,w4,w2,w23,w45],[w44,w3,w18,w4,w2,w23,w45],[w3,w18,w4,w373,w2,w23,w45],[w3,w18,w4,w2,w23,w45,w136],[w59,w3,w18,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_36 : LevelN true s13_T 7 s13_d_7_36 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 506 [9825313831638095957,5959717316121547445,9803958725940144171,16081937022905771743,16865572165448010630,17901243949102165488,17415902198787774175,12804462576908638573,6521013298435223024,3712286279207007531,1203437070104174778,16068855784314857183,827115012034824822,13656848490942478091,12803934679497488244,13012833611084248944,5899567832020315641,3123062396169498100,14387928867458799327,17832977849655979514,18052549890091222381,7923991247402297453,13229006208659545945,12281739870205340785,13224944458115070625,17417522673267514992,8120499506422454637,3523797375853133231,3367176833273367,9718502398166333151,16072125984962973311,12430189313914141590,795861188539707626,12706589324664925211,17849936110867482106,8565618975963911533,10767538020332466179,13456921572856953543,13733410238658710384,13050106856860904944,5234494038958869330,803450461277104548,10265638213173644176,12745385658575003834,10871533235413823924,800072764170898303,15797460958409591579,3121224164977896763,17319537318468383413,7801479246443918957,13427164999828991069,9712132909068842709,12208684193217436298,14026143341168237323,7815054731918339574,12877210852925503175,16720645279043585104,8578807019116339376,13746024786897053407,12735351863426020528,792831888338235572,5473964778654327819,17633501872613166603,116468181357]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_37 : List (List Nat) := [[w58,w3,w18,w4,w2,w23,w45],[w3,w18,w4,w2,w42,w23,w45],[w3,w18,w4,w2,w23,w45,w266],[w43,w3,w18,w4,w2,w23,w45],[w263,w3,w18,w4,w2,w23,w45],[w88,w3,w966,w4,w2,w23,w45],[w3,w966,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_37 : LevelN true s13_T 7 s13_d_7_37 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 435 [9807552576719336117,16102369148113953210,13485305544049735590,6227898614897401115,15110058137165795355,17415895511238500789,15113996060170357357,1947347185887302075,11127815999820691214,4735870431756255672,8195380378135501582,1016614670616370088,12280736404890293983,14586580509487718171,12024533411991838491,15500012291479417266,3123066431638131644,7922079628825155295,4933825798184108998,8640839746352706632,9982095997259175647,7923926028964035194,3110676162522757114,1976500479708645445,7786345321464612548,12803934688022301576,13256296805814355825,8610255138823004012,7922225841918275059,6299956317623432150,8959594238568750956,2985313466224926589,7847924735825378685,6281203953627080415,9833758319487709569,16648527676775639674,13194330047020904880,8616592462188540337,2194544804865566491,16093719805701448987,13275350253680547158,6364348421150955604,8410154934575211944,2514559667211973303,9436485862308521957,2763620646999709093,2604689028634709539,16090128183078113828,4268088065361491638,16085516032834844383,2742]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_38 : List (List Nat) := [[w1057,w3,w4,w2,w23,w45],[w88,w3,w4,w2,w23,w315,w45],[w3,w4,w2,w23,w315,w45],[w680,w3,w4,w2,w23,w45],[w88,w3,w4,w2,w871,w23,w45],[w3,w4,w2,w871,w23,w45],[w212,w3,w4,w2,w23,w45],[w88,w3,w4,w2,w23,w45,w1058]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_38 : LevelN true s13_T 7 s13_d_7_38 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 432 [16604200300775154531,8871669277669603123,3596157295910419243,13267096390929082398,2199874650669337476,8464598533041260305,5438811295003345589,15128074322369477195,9288614825446808951,7125059583734898507,1091663309735813409,8612964335357095423,8680865172694425985,5449603631557112545,17429488482576676575,14330203797884832877,1302127491988657170,17384250673160356118,13029675513653247085,8279915525356330514,5507323665632362977,5441676689056057055,9231964941441331432,5408403917146208331,9562472943230429352,13292234532094858424,7143662608742100468,11593242323076637475,1024436439139722115,64014039201231162,7494802333050856222,16746221971891417736,2375793395684837074,11253259805038858728,15197566004171086891,16112874482080636549,17983385520166533830,13303007535890812013,16719696649888746371,13063678146321364033,13441572000907144018,614542825988268260]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_39 : List (List Nat) := [[w88,w3,w4,w2,w316,w23,w45],[w3,w4,w2,w316,w23,w45],[w88,w3,w4,w19,w2,w23,w45],[w88,w3,w4,w2,w23,w39,w45],[w20,w88,w3,w4,w2,w23,w45],[w88,w44,w3,w4,w2,w23,w45],[w88,w3,w4,w373,w2,w23,w45],[w88,w3,w4,w2,w23,w45,w136],[w59,w88,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_39 : LevelN true s13_T 7 s13_d_7_39 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 513 [5442414192764880056,9561397419954422968,9561397281676413726,8134831660986829450,5444304327888629239,3528010516159139659,2982244076123810123,2404345022428082959,9563207851823919577,13306316815094386507,11868279728689924996,16089968859619693643,16110698402947109334,7922272981264602070,5443886380059886429,3536221193951819135,13063774789066868447,8578135355793550162,12814072193829900043,16099645140736717236,17993709460588705750,17531121467237303661,12078962758091566189,16203684750132102879,13075527783579574138,8830019007123123698,16108652352685110458,2121682331496249814,9991331616876612471,13221397384830809271,13022016808147578353,12685169962345762416,16648483461404280564,17108599655641347250,12367906129006179207,14508029177434191583,17524827367691466618,3110669950935678061,8613412935981247621,16203699796158663499,12427565996292160204,7922085591954967468,5407428194796772126,10383975849416662859,9980738921915595076,16100901590423351482,5651441280334131942,4313123854089919307,411435989850905403,4949966492138387167,12113982432074353422,7916780564196378788,13427164716215897357,18045264721946793397,13020386725151608173,15485309685991338209,16636047923313798641,12128953237473715384,15328536654181714826,13020100812883607238,5423491761909484292,5407645527011418335,122130151740738379]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_40 : List (List Nat) := [[w88,w58,w3,w4,w2,w23,w45],[w88,w3,w4,w2,w42,w23,w45],[w88,w3,w4,w2,w23,w45,w266],[w43,w88,w3,w4,w2,w23,w45],[w263,w88,w3,w4,w2,w23,w45],[w3,w4,w982,w2,w23,w45],[w27,w3,w31,w2,w23,w45],[w3,w4,w2,w630,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_40 : LevelN true s13_T 7 s13_d_7_40 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 475 [16076629817887598744,16072415653741574326,17963467227021819830,1054326453106457965,16636146508208244763,13101219487044383930,1999156169435034036,9759777304367183583,13266352050563402547,3580656845072305716,13349825212000997811,1969865184024157137,5411949788415227675,1966927818251953887,15483214362897802975,12747294825672240638,6259947661358363057,8655148951044034171,17363311105707361400,1043523255171241961,16102421518033070248,15313496376375734774,9808071104163345585,9808011677534433973,8192527873022025547,9062770727470740935,5604412102160749431,17426627016087389196,17359080217756246381,13721889523491646829,1661911213369161499,7923954525003274375,13177280837729957711,12745594926310019514,17358873463976398897,7949519997232446829,7922568804123168338,7324298230969197151,2468608660825351525,11488102145784231795,16869940952256836467,3121756732357156368,3524755977738196245,9761585254448895790,7470132528747306829,16068928371008431911,8181484196577444630,3708483634194515770,1703415562975770335,8594917370088629015,29555]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_41 : List (List Nat) := [[w32,w3,w4,w2,w23,w45],[w3,w1059,w4,w2,w23,w45],[w872,w3,w4,w2,w23,w45],[w3,w31,w4,w373,w2,w23,w45],[w58,w3,w31,w4,w2,w23,w45],[w27,w3,w691,w4,w2,w23,w45],[w3,w691,w4,w2,w23,w45],[w27,w3,w4,w2,w73,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_41 : LevelN true s13_T 7 s13_d_7_41 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 458 [9847022833520551783,5134358262855475683,1359818288965578231,17298061424581144826,4001293755449098605,16068855786129029240,9382742082108997366,2162259073094630430,16072854449668634675,2198850763343409159,8246784099182576099,1040347424804729222,9761567835476490800,13492210674648872479,8680467861918988147,3683385355803326595,3121061128490218295,3474275818326917813,4674748554929964951,8150163889580451844,3110669792040399617,12120039240454845189,17788937169924194442,16072211132868201401,1949497545265647350,1519417670994121440,4257399216509355999,9589668104006303217,16081017804193159813,9417028700589962503,16513544388136199445,16079357368488817957,6220076950112577031,2604250498800704090,1803656046867570514,17560585014538698225,16073693540934205565,16176353586450206983,567187544515575281,3121753992918982431,1907901226215703221,1918844719519465857,1769499]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_42 : List (List Nat) := [[w3,w4,w2,w73,w23,w45],[w27,w3,w4,w25,w2,w23,w45],[w3,w4,w25,w2,w23,w45],[w1060,w3,w4,w2,w23,w45],[w27,w3,w4,w2,w23,w45,w988],[w27,w3,w4,w2,w23,w94,w45],[w3,w4,w2,w23,w94,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_42 : LevelN true s13_T 7 s13_d_7_42 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 464 [3312319101826698744,16130554624595910593,17760825941881765555,8876979630590009725,16107231192225899999,3566279754884084614,1264045243024434911,2167383567453620103,1720200776289607596,11636730893124599287,9075787484275939295,9076109488088932273,9074797091934303457,1299252282205794578,17357344519048233277,9075090240672227453,11782276629365356610,16246762118943647656,1953173671058807456,7192902255816443768,16074156178270106123,1575997352508780723,9734213099948209108,1263128271801322099,1013608401187889031,17344332475326403339,9075891557887869565,2873048144493928354,17347065181695242423,17366863122909880957,9301641949269267325,3710386517776920801,17489200868133425889,1670423147341491041,13033857165420521502,9075299147841641747,12716121359944769842,8207836784192344146,12682613397936906472,1371309863218056721,4791250567302316476,13076216980188692705,11782287513439054674,17597779377941686184,1878482870672774013,14464848622165433882,1225194464345206267,660177303291950736,7924225853687948767,9976466108986132296,16109394591156308600,9077347957065250855,17334398807084359587,726219973538661245,197838047764]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_43 : List (List Nat) := [[w27,w3,w76,w2,w23,w45],[w27,w3,w4,w19,w2,w23,w45],[w27,w44,w3,w4,w2,w23,w45],[w27,w3,w4,w373,w2,w23,w45],[w27,w3,w4,w2,w23,w45,w136],[w59,w27,w3,w4,w2,w23,w45],[w27,w58,w3,w4,w2,w23,w45],[w27,w3,w4,w2,w42,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_43 : LevelN true s13_T 7 s13_d_7_43 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 492 [9476844930205059157,5206416318855110446,8442932866015843720,10247904867959244037,7608002234494595,8090680480837267483,1928406062492319217,6845753875133372383,4218199605463135607,3537297342679510522,1221338834924482609,17414314864505028081,3833325248760083069,17307387454919216803,3963503123668793337,270703095101207009,1950419137186175248,9075229029117694385,9074948625973894993,5912975159459531714,13410497755395306795,7629531396448497,1955826621270069683,12951703472914816795,17804945557734559155,16433078400297421933,72554014686019056,6088286448236380484,9718534144943059167,759560782468548311,220115290975141370,293859944725628895,1226109965647169503,1947947639148708533,66493223052259603,5407517404971917067,9830785277741777920,1194718287553562399,12761822865072528153,1999736711548493713,9077312770941845691,17473401576467667873,9077316271988132635,1949673501731501523,1971747721808380040,9074768758306877533,15023429689487241364,4025955454836481969,8192122575650280208,9947949216464851637,8643390581498780218,12687551954138988019,20111665]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_44 : List (List Nat) := [[w43,w27,w3,w4,w2,w23,w45],[w3,w76,w4,w47,w2,w23,w45],[w3,w4,w47,w2,w23,w45],[w3,w76,w4,w2,w61,w23,w45],[w3,w4,w2,w61,w23,w45],[w556,w3,w76,w4,w2,w23,w45],[w556,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_44 : LevelN true s13_T 7 s13_d_7_44 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 453 [9443664917521874195,16230770606214733624,17375588787217503153,17356596167250613117,8756932341176210295,222770160564900625,6136205417203320799,9659755648456855128,5207662794421680219,9076307238473849418,11562713529003748101,1004554896537418308,4982921975768081807,6523146669230761282,5007423215056581278,7306427536209228002,6331891192767700901,17560583159111056887,4306987137114285437,13094468245863784251,6583843419889973381,9635552032642430392,9636115115405499166,11838282750683415992,15399423887057835999,3187968900861988230,15133922094869755405,12742396243439996400,13512733509888636341,12976697865502308485,9635552037506336933,9075430406823983195,7484796204684402486,17899520827476835830,9075135030537197181,12996057816404177334,6583091116926033829,5959025327244994527,9820844156866975835,13296233279516182384,13284358525013405317,11063193125842001540,2411641731938285535,9947225297240781323,1202785997386616452,12973539816925001695,17591868335026649253,18234955379413814224,12785145078084497757,17902359065079073672,16072022728601494397,8637635080722887799,17904024547941725622,2946550961248125]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_45 : List (List Nat) := [[w3,w76,w4,w2,w23,w74,w45],[w3,w4,w2,w23,w74,w45],[w875,w3,w76,w4,w2,w23,w45],[w875,w3,w4,w2,w23,w45],[w3,w76,w4,w19,w2,w23,w45],[w3,w76,w4,w2,w23,w39,w45],[w20,w3,w76,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_45 : LevelN true s13_T 7 s13_d_7_45 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 457 [1045597579641206200,8662540915866712155,9964296064492664952,8631005729880242311,16710463452804380639,16694577705244904096,4467341454099820416,1094129935529992508,8613073187019779568,8680865585007092097,16215348936540287713,9074756031738314226,1919907042633638200,295114430090395924,9074850547076727018,13094396512617072744,3712576169062021253,9800369386727874183,3461165705717057503,3720997161781047862,9075003493239022404,9761731701618369448,16378534088105189277,8661410421853920769,3593888151487067000,4746666831085355054,1010261318571068916,3494947826029671224,3510774571261096115,7924787824682300177,1009060305596125144,9075000054489411652,2159957984830750952,17798988193533583188,16112874459011950445,16084473986260874359,17823859196392082311,8650991051965200509,9045444050733738152,17974033098668404750,9319965607677139325,8684935775032138609,8134660295347567240,17421990299268906489,17611290108079681396,9718617573545454701,17831043808942370431,8205935532413]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_46 : List (List Nat) := [[w44,w3,w76,w4,w2,w23,w45],[w3,w76,w4,w373,w2,w23,w45],[w58,w3,w76,w4,w2,w23,w45],[w3,w76,w4,w2,w42,w23,w45],[w3,w76,w4,w2,w42,w23],[w43,w3,w76,w4,w2,w23],[w263,w3,w76,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_46 : LevelN true s13_T 7 s13_d_7_46 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 480 [8754423387884159669,8613135292383625987,18066286523355250912,3994112373759729559,3852794006630393823,8300168712948512735,8101983429107215863,17981041465059743711,5959705904461682045,11135583949986784409,13373271827694877082,5262782160928472560,2373976565044783528,11060268458889503771,6095936872347725975,16760895513381394731,5262298129256999568,10684176286653709817,9077455195352759801,10417819755027619703,16472212787470651828,13626660724521538704,7484864148116886197,1263833861896789916,8300156687039937082,4614642098565271988,56714989857081134,8350927467083831263,6889324732771302905,16121791266654974393,15671946557286762786,17689568750987575484,539865461439686623,8637746473278888592,10871438298538055454,16076651819984952177,9167041289525034647,9074753970168757744,16462596204868368360,16094471700808878752,134964686981807447,11358691761273165680,6560634427209597919,8096307119878203359,15527693082563510641,16100492121843685239,9319924041948098711,8136447859695397489,9077494637723584392,17761626577780190693,5116934569931013625,64307166877640475]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_47 : List (List Nat) := [[w3,w717,w4,w2,w23,w45],[w3,w4,w2,w124,w23,w45],[w3,w4,w503,w2,w23,w45],[w3,w4,w2,w23,w399,w45],[w3,w4,w2,w504,w23,w45],[w401,w3,w4,w2,w23,w39,w45],[w401,w20,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_47 : LevelN true s13_T 7 s13_d_7_47 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 413 [6510531964800225508,2497209770187415333,5353168356919616270,9075782250332970582,13267118139586265162,13992115744509037756,17770250019677659036,17304984671188314749,9857121872944882509,10140044469627226315,11132327253814300224,9075222182053012480,16072865802059186618,17729410269792062631,16071975662079105661,4463264111524707618,9359609292624097452,13295954902943048888,16896928587885071232,19321309346402481,9761691005681117151,13564268265767564831,9359642626638283489,5336231299635484551,1577388934925713726,8612090456920298724,4378589261602880456,16358285453431288374,11782437948970507840,828082764762022371,4840100710980484595,12698600570652084862,4586879973769283337,16100440415668749073,8117923232437728183,17327230398569017358,16100440442196478845,335481893040899511,1671029639338815516,6281210255521034254,16070829471506598568,8898532832694437559,119]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_48 : List (List Nat) := [[w401,w3,w4,w2,w42,w23],[w3,w4,w19,w2,w310,w23,w45],[w3,w4,w2,w310,w23,w45],[w721,w3,w4,w19,w2,w23,w45],[w855,w3,w4,w19,w2,w23,w45],[w855,w3,w4,w2,w23,w45],[w20,w3,w4,w19,w2,w23,w45],[w20,w3,w4,w19,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_48 : LevelN true s13_T 7 s13_d_7_48 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 406 [16088191775309029188,8192298497931627687,14114206685203251639,12035618704276794893,8898540515807361648,13899169607394987584,4409026109850198824,4014147591905080107,12695662977001043935,1289062475890787312,3324784482735743025,5034793637862154719,11709989237035834915,4395560733078954210,13510222054621854706,9074767233015199711,16968983826105774811,8614316275283411522,1372345009778691133,16396589623838629937,14074827662651601072,136228932070411825,11777815429641096076,2157752197864704881,1024320648177208144,216422865177873163,16386391398196306763,9980875142001754496,9279631317464417082,8298793994519908126,3679707974529456951,5419927193195656072,13915135424645503744,4833994031437592,2061379738097545233,3509434267068133555,3473620973521892215,11785378294496693776,3593905564815357665,3539320444193726750,481]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_49 : List (List Nat) := [[w20,w3,w4,w2,w23,w45],[w44,w3,w4,w19,w2,w45],[w44,w3,w4,w2,w23,w45],[w3,w4,w877,w2,w23,w45],[w870,w3,w4,w2,w23,w45],[w3,w4,w19,w2,w23,w39,w45],[w3,w4,w19,w2,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_49 : LevelN true s13_T 7 s13_d_7_49 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 407 [9340923992000766305,14402249105370649361,2064039176125054453,16646533408071213323,1497410790085828113,16365550596407623691,6120442689233040298,17694373685453867851,5407448977149481021,3696467877631626059,3905239035230031408,16277818815962917406,13238184526887534128,221014136553942522,8102029689373568030,1377539964064031027,2549911824218395440,6934975197129417571,11782437947452809995,3683383619894332171,232718091593304031,6926039006571266531,1189126912834805792,12890217202942230592,2157702993849814513,14114123168728932298,12930079837741318206,14038770675813873,229739785152356099,16130237947507867123,1242927387142651442,16660912737323391171,17379726412146217265,1382940303555816573,3094255523612135904,9077770168369799031,18244891237048955899,18193962751366234173,16068918640721256209,1690177018927726358,9075001122410192753,15555219249115422493,3111825863782452,1718087444222826463,148365072]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_50 : List (List Nat) := [[w3,w4,w19,w23,w39,w45],[w3,w4,w19,w373,w2,w23,w45],[w58,w3,w4,w19,w2,w23,w45],[w3,w4,w19,w2,w42,w45],[w263,w3,w4,w19,w2,w45],[w722,w3,w4,w2,w23,w39,w45],[w441,w3,w4,w2,w23,w39,w45],[w441,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_50 : LevelN true s13_T 7 s13_d_7_50 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 392 [16365524560660804071,9075088682102775313,4380733534677099421,16071952394035785904,13207774234673875715,112946456866861236,920949840152748043,806990671602846512,15555305569777483952,17832221388002569724,1141626285406018941,10195570175981466382,2157430772895580339,1004333275797512186,16077301528153612103,1010451044263545799,134826644806492171,17430044491830471928,15267150226268544923,17429777654103416368,3661265341068032365,15632893573576126494,2176421892975771875,2197179237888354271,16072791915767009331,1022472687466845159,3459615664526393823,4467012137317694143,17818894291233267741,3747854806967352685,14136229347867045380,17296551667321348851,1598243175474876029,12745746038348151222,17396980905689423386,8712177394726829693,11186664256310994911,16068863733947544033,12758719593983113959,972204748862202153,14879314695767847137,11721266884817840095,16293164058641561634,4774064510750319200,16289869453460405746,13191455812036518418,16708092781271657330,17435649927875100155,330379133]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_51 : List (List Nat) := [[w3,w735,w4,w2,w23,w45],[w20,w3,w4,w2,w39,w45],[w44,w3,w4,w2,w23,w39,w45],[w44,w3,w4,w23,w39,w45],[w3,w4,w373,w2,w23,w39,w45],[w3,w4,w2,w23,w39,w45,w136],[w59,w3,w4,w2,w23,w39,w45],[w58,w3,w4,w2,w23,w39,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_51 : LevelN true s13_T 7 s13_d_7_51 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 414 [5552524409457617000,5560568337452977451,1912485609939722539,9766188043674888222,17417409287726162206,16244890352968744829,17775955810320154104,4818582351697239933,8385124030090395125,8441680676230034911,12775724717494624542,16075589932263898608,4157842244291664119,9075099560408463219,16097041527393682220,16708092570000814867,2161975422631358075,9093050235382914833,6778453031178670385,3320083189105299936,16103251560426364827,13943952846647850818,17861120502048718323,9075597996662135676,18410139061696127455,49830824757817568,639229811930226699,2159832910401679536,12951705730738806619,7923405004764737545,6578754057735233421,8102104410601294047,146612239228985088,16172283256673722126,17366215928885294769,17312967817702699149,4914625251199979661,8114091286367961345,102228429071486455,67710116620600081,17022459050253005279,17861167742788755259,16143997612912932020,306491112510557682,16112722977817681819,10228519322804255174,5876620551668162865,5051032452785586992,4465392557004687583,2269246544536386413,16070488201526758171,1792151214818723831,13193540847049412352,10230235376409218550,4954397147174664609,9]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_52 : List (List Nat) := [[w3,w4,w2,w42,w23,w39,w45],[w3,w4,w2,w39,w45,w266],[w43,w3,w4,w2,w23,w39,w45],[w43,w3,w4,w2,w39,w45],[w3,w4,w2,w23,w184,w39,w45],[w3,w4,w2,w23,w184,w45],[w633,w3,w4,w2,w23,w39,w45],[w368,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_52 : LevelN true s13_T 7 s13_d_7_52 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 453 [9075069580402068979,8149043019462340655,1386573083758686990,1399233487662224142,85882368419633375,17848292120081796673,12817663719548116946,16653768156402593798,10228073878275501585,1236483692914139394,3718621068449114942,7029541991850914679,1524713746885414387,2800961552356938033,1373933130313044279,279558631439925555,13201936630646115905,16099021451288079158,2945198635378718248,16129632698135154200,4465059404146669745,7768284881668792205,8749922496891520688,9076643384661994999,482002868932118281,1225285547666759531,1327992038794173291,8493752054741133279,16072908446140362235,3499452987146639063,12889761239618084624,7714130664610469558,13218540861771563265,9312864942713150961,11713289304482108383,14365902898765925874,1258504796141707152,1836898720868366487,1260301942437437191,10231097392947066847,17944602469282627744,10231378866987905421,7712046094488387602,137248798775640801,3321036403541154015,1260583420273680144,1156986500872532027,72868765417607182,1015018634908406849,17477892777094683162,10465792205990523367,1290158187099116511,656989911082198814,380887440]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_53 : List (List Nat) := [[w20,w3,w235,w4,w2,w23,w45],[w3,w235,w4,w2,w23,w45],[w20,w236,w3,w4,w2,w23,w45],[w3,w750,w4,w2,w23,w45],[w3,w4,w19,w2,w23,w45],[w3,w4,w2,w23,w39,w45],[w878,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_53 : LevelN true s13_T 7 s13_d_7_53 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 391 [1663822897149518305,1168929548303189983,13218366416779185649,3587766962327982256,2244726656248705505,2171108364472520177,2404407294015972271,2750625210299983934,4098036109343591974,1258522392488322086,16073659872405320375,4098059312726669112,6999087586239286777,17429366064740700614,15244105417234559885,2064041841314904287,8643408171815264523,10227961236430064395,9736362958648672532,12805723249980681035,9982936113576931570,8667248850871655047,13191451124807791336,1087363241025506804,802594162239141745,16365521468277704767,3536298461939073952,1167615645108498544,1383133070463518687,2520247293901172755,16069014038123733729,11592724499323060021,8003809213151121895,17372271491366645763,2387295798061822605,1013329164618490209,14402331829339236575,12771637153105649270,8205873501095190795,33092732576030]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_54 : List (List Nat) := [[w20,w3,w4,w2,w23,w45,w53],[w20,w3,w4,w2,w23,w53],[w3,w4,w2,w23,w53],[w20,w3,w4,w2,w23,w120,w45],[w20,w3,w4,w2,w23,w120],[w3,w4,w2,w23,w120,w45],[w3,w4,w2,w23,w120],[w20,w44,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_54 : LevelN true s13_T 7 s13_d_7_54 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 434 [1159420834756891569,1389605681574581937,7921843039761104368,17306898274359188483,17294017187272938637,10227706155070350477,4098132851348988276,1015295755371351568,16073733539578839319,3310341333633069896,5250948747761016725,17806689662996967432,1966066626309104781,1677836148000358411,16079572468381114142,4466748256691289265,17836908684857381053,16073415545041960301,16075568927768319479,1159420843346825528,1014234463734939662,16137081300120559388,7922014125891124037,12696180122820405011,10227885073459038448,16086327419393143045,2561976309413441880,8133906517495509217,4848370387857694481,13696536861016633831,16088421320158551568,16653768157601592664,5250927885440462353,16223529298991902911,5971732552572432817,10381092720200465916,10562794412935843318,11952272511037359583,1258504796008538001,4142741730082060439,3459064093887819895,17963060653628907328,15388220233075438989,17298678086554193401,17501276833626322317,16135023069687705629,5619880864797031762,16075192016603910450,7923072952353813096,10229664284840687513,1242006098778388310,18183529264508791007,17434997655987000973,10228216254428153485,8465239194120563,14098111760335499281,3538537241149666097,18398013697393963057,2194116404999823933,3544860732771479827,1]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_55 : List (List Nat) := [[w20,w44,w3,w4,w2,w45],[w20,w44,w3,w4,w23,w45],[w20,w3,w4,w373,w2,w23,w45],[w20,w3,w4,w2,w23,w45,w136],[w59,w20,w3,w4,w2,w23,w45],[w20,w58,w3,w4,w2,w23,w45],[w20,w3,w4,w2,w42,w23,w45],[w20,w3,w4,w2,w42,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_55 : LevelN true s13_T 7 s13_d_7_55 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 452 [18332148395809728735,328183620314418557,17344644127125631345,8470706063086306445,16101221399044460019,16228595854802366840,17688132740550549296,16514120066164291402,16069076970393117663,525089332641444662,9075616810542301367,16653802560703881629,2166767012076854801,13020104163033931531,3473472973109269680,10426083875731999488,800646285278009567,806152353893890895,14479275631276241121,8709692299170328752,16130551618631863801,16068883662589246054,17362658529177896695,18435448840029980045,10227676691390467101,8709923668783194055,9074876877612048141,17357093900762415215,1373748377757480845,5316463123540213776,8078333518964396099,10228520145107223735,5407675310567784488,796645515092577035,12732841487366458864,16121547463807994628,14684861503589185848,17947000611226451995,10230214135738819725,16076815975732681957,9862602020584127174,3537165049048653621,9075031691860314891,16069037031857643391,10230358522198882184,18093836983805206440,2167683734716903793,14451475015275647204,8589550720759444252,3512113776708227379,3320129901315691283,1245490579209395731,17910251156933588759,5250917350776019167,17462952838797988935,16076757709552056071,16082604817637045346,17358102162748338584,17741613331492391005,10229706571487099245,17327203601889489721,6453082778508950397,10920653471421470943,9862751852179197424,3609]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_56 : List (List Nat) := [[w43,w20,w3,w4,w2,w23,w45],[w20,w263,w3,w4,w2,w45],[w44,w3,w409,w4,w2,w23,w45],[w3,w409,w4,w2,w23,w45],[w44,w411,w3,w4,w2,w23,w45],[w44,w3,w410,w2,w23,w45],[w44,w3,w115,w4,w2,w23,w45],[w44,w3,w115,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_56 : LevelN true s13_T 7 s13_d_7_56 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 408 [2033261841384791827,10228670421519267635,1418882204497392537,16434034236839784796,8607344190504693776,4917389457791914769,12543673131019657537,16077425773934975199,4464795522714956481,16682298322526265118,2178485336133832181,11015658674335230754,11492609871114842939,4464864791357489379,18084060924259349378,221014135591006635,17933949715043267358,11709957569805193789,3630478478343725730,4774635350807175778,3654586964226288418,7556934063055634475,219143594074234682,16514201438636389123,64065457302240048,7124601682300449539,7124446134045716251,218299182572845751,14066164660292236595,1022385522227965434,8900852255506790320,12428459290005922783,1697279693246438967,4013599101574913539,64020042377978791,12680723346059406083,12442376452919970501,12450603530458305393,17524034045515650783,16413806386963752845,9075662185347845616,17557528342205555631,16098835904228969101,4465921423695541697,10231218338504237918,3593905740465102714,16357973110545768238,0]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_57 : List (List Nat) := [[w3,w115,w4,w2,w23,w45],[w3,w115,w2,w23,w45],[w413,w3,w4,w2,w23,w45],[w3,w4,w2,w180,w23,w45],[w44,w3,w4,w373,w2,w23,w45],[w44,w58,w3,w4,w2,w23,w45],[w44,w3,w4,w2,w45,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_57 : LevelN true s13_T 7 s13_d_7_57 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 428 [12432961824652535912,1961162793330375560,12112620908680784640,17890620885772576819,3723366981033302669,12397987624016972488,17902779503530948467,17780738594762107533,17541025747502605869,96228393382540365,4235689866655133168,9075820385182169260,17297667420527845295,10228294204057184909,4195844000893314042,16402265918517337987,13969914607945325314,9096704053366631927,5904699731662995939,236313575497269731,17757938638017016606,15433265009624049421,6926642390937445343,12817285624888296224,578273705703443953,1009982806861416458,3315590017818046724,17510910419822295263,16072787624873667709,12682716315429638040,639277560741137905,10230683309864873743,16112786520563231547,17819492443547893283,13321419031301814029,8903039426246532885,3460938107078095072,12168446441604530224,16076443697666898688,64209284482666152,3312600796718927344,11208887158584617767,124849483787662080,4466095144142692147,16068991964530401266,13321452017858578040,220131036979277884,8435769036535685168,16084375153489677303,16069145701371473971,1688973490475990422,16357093481286656113,0]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_58 : List (List Nat) := [[w43,w44,w3,w4,w2,w45],[w1024,w3,w4,w373,w2,w23,w45],[w3,w4,w373,w2,w752,w23,w45],[w3,w4,w2,w752,w23,w45],[w782,w3,w4,w373,w2,w23,w45],[w900,w3,w4,w373,w2,w23,w45],[w3,w969,w4,w373,w2,w23,w45],[w1013,w3,w4,w373,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_58 : LevelN true s13_T 7 s13_d_7_58 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 408 [10227745000842457571,9152690394078655467,18213083679389902833,16189945816610195245,16134144114030767602,17789369702119109094,2996223386361383821,18426723685011157177,13806097528633494669,13085606065299493829,14474354307867130196,13373097005179337108,3210496145933143696,10316372978210869820,4272538680883212978,14474424676555439163,13586791391498636792,18359170019343780063,4345462646022077581,17364910341065136351,17479676330309031757,6771692949751390759,2490256573829603893,10316384394390940200,4783458497858876082,8709890752158097250,17560577116087225847,3310394288259599757,12949213281463198331,1966748244186598899,305368412955664188,1953317904712128735,12733884926181754518,18359123102852512144,16117694745653775757,10231572384193575896,16121495294148403181,10230224031474823656,10229004690638215485,17946815786229602606,16780141271772511885,17959274670574139797,17983077351838809485,10272140755944304269,16780164343543752927,11046090946566001610,13730904645098736538,17986788531424258271,5447271016693491565,16780393030150568219,13371742405562071455,5447467804877590160,10383975847647988299,3112254200452593988,10426028917351823512,12968360522351240377,13021587535607755956,20211414193]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_59 : List (List Nat) := [[w1013,w3,w4,w2,w23,w45],[w3,w4,w877,w373,w2,w23,w45],[w3,w4,w373,w2,w23,w195,w45],[w3,w4,w373,w2,w195,w45],[w3,w4,w2,w23,w195,w45],[w3,w4,w2,w195,w45],[w878,w3,w4,w373,w2,w23,w45],[w137,w3,w4,w373,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_59 : LevelN true s13_T 7 s13_d_7_59 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 450 [12153036060894963816,12150967122265651272,17488805704623464696,1957712281966947120,7962943783580143403,13321449577328718351,12813252976016741556,8975103427037683457,13022444971621931231,17296066530785726612,17334369018328420237,848892285386006413,10230428889667991822,8421557915200577453,5617056455067454966,17865372880882056343,12805055030154964877,1846350436593086900,17510223559752912369,16104292545556635533,10227748898948570891,7740296456214348031,16109856030249796761,10230710365986878664,17345588536930787229,44456223803672365,10595244929547569631,5437181657047722859,12733000717570406623,12734239432797959345,10230200193447229110,11381733014251233231,6597193727865719632,16111259015749164907,13969918075968656393,13708381344417394174,7044014589929999857,7921836511406940449,1880278331150165971,17501477975552326158,711341420874656653,9267829560887341063,1449922543515775201,2160146583683330324,16419934292076060668,6771735843382009340,17973301199535565653,11060267914277842423,7750115632206542519,16091535151548074463,4367658069441322280,11383144939208283321,17993443989432950640,525647496079195277,835946174804465934,5404385588132382976,11380598036241580559,17312978277919310192,16135709161074678925,17342321990309972200,4309595687161741,17347740365307779915,1269449988338470797,16144260613418360304,8054218225]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_60 : List (List Nat) := [[w137,w3,w4,w373,w2,w45],[w137,w3,w4,w2,w23,w45],[w137,w3,w4,w2,w45],[w58,w3,w4,w373,w2,w23,w45],[w58,w3,w4,w373,w2,w23],[w58,w3,w4,w2,w23,w45],[w3,w4,w373,w2,w23,w136],[w3,w4,w373,w2,w42,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_60 : LevelN true s13_T 7 s13_d_7_60 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 475 [17631664687750946288,17933159572205228445,1337001783738732027,5411952365533101552,18215054350231345995,18013710205956648077,7151148254121139853,1102009228460034315,5407416848638407856,1864368064918260555,1864218777483320823,2531976755145149962,1864353056869704547,3761699982058533947,7052356572539854320,8304070858239712763,16084734570519192543,67737471622003652,17510260208980715231,17861010254552310909,1864259362121899839,4330737914182897202,17573500875349760479,4609398141590958493,1130717898884590047,16077039214593507568,6773101438730894706,1088303202868068453,47707741066522096,17303566374837022735,10604252646277611933,3017131255076796732,10685242774768291988,17942592240984633785,1864219306475122573,17965595558794575432,16474418244031701661,12806031580718555024,1048775526456603828,17345952476543447225,16126350116689773133,13021226732513631509,9077302212143919536,11383200580470628284,1864245733093924625,10932733333788815545,1984235525540847094,11717788990647155354,14635374057282011537,12897112458006305739,14635324677449797104,16069375641546443547,4488727492446187784,17632916899124488671,2201681706611365405,838582058818145035,12818385578625551856,50864166779794608,10227682330135748427,727858008944140287,3017215117596174815,12870711593918848782,11380771857446704356,13020031556092181746,17477890243851864321,108260051900367129,16289317007608115,17296066530612689375,8514912534173581]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_61 : List (List Nat) := [[w263,w3,w4,w373,w2,w23,w45],[w446,w3,w4,w2,w23,w45],[w3,w116,w4,w2,w23,w45],[w3,w116,w2,w23,w45],[w3,w4,w2,w42,w23,w136],[w3,w4,w2,w83,w23,w45],[w3,w4,w2,w83,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_61 : LevelN true s13_T 7 s13_d_7_61 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 341 [10452293507606972681,4630841748896690225,8194181434783403513,10227755031006909252,11718614987417117863,16312287143893557890,17717832617101943312,4674502484643984189,3113128567736496819,898713525293162048,9405347688659940068,12743083409745543814,12127701271855673554,4864311474493753048,9714519951331176010,639236148935814414,4844148263963037172,16106343273435363358,4466501964257948625,16433570027494306046,7178166530304630657,16685261612927542280,1287781309713690176,15123059090157183230,1098312283381575156,3057366052425844192,17608522654190270991,2162541956313658269,17586407969850407391,11381745127805731485,2158366893248995219,3737838354533834742,16367034474432511486,16443501292901912048,1111947053002026481,3751232657837133364,10227924472874551263,10228625341470151584,1081459778760487688,9430376120131207412,4170107802984070648,17629023112466243066,16087125329329971008,10231397559233166393,6177544]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_62 : List (List Nat) := [[w117,w3,w4,w2,w23,w45],[w117,w3,w4,w2,w45],[w3,w303,w4,w2,w23,w45],[w3,w1014,w4,w2,w23,w45],[w3,w4,w373,w2,w23,w45],[w3,w4,w2,w23,w429,w45],[w3,w4,w2,w150,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_62 : LevelN true s13_T 7 s13_d_7_62 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 353 [9340923992000766305,2194407386299564257,17312927237241557471,2193785194522165053,4624651536389300593,72425145425150254,10636924956002316657,15122831491206291935,5709985176393100792,5156179532527301092,11321472091596649102,11709990435065558498,3522486033833845410,16081055627528507618,16433055477622029888,9862795832630067243,2198467463271015425,3099247366432851743,2272780756925549839,9956977479958758279,4485840805059567406,5412023007457611248,10825567018659945291,5210084274994344114,12215092922921402428,16429611583821007627,16076735625077584644,14402292774898602280,4614842648852291402,2157759813783248702,17572804119687782317,16653821134622830101,80583267767037457,2157294470849168097,2157912375078145858,17572821711890603965,17430089658837120566,3733376811192511085,1022849408866728462,3641405757079412529,16376234111716]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_63 : List (List Nat) := [[w59,w58,w3,w4,w2,w23],[w806,w58,w3,w4,w2,w23,w45],[w58,w3,w54,w4,w2,w23,w45],[w3,w54,w4,w2,w23,w45],[w128,w58,w3,w4,w2,w23,w45],[w58,w520,w3,w4,w2,w23,w45],[w212,w58,w3,w4,w2,w23,w45],[w58,w3,w231,w4,w2,w23,w45],[w3,w231,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_63 : LevelN true s13_T 7 s13_d_7_63 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 499 [17862651190277955396,5323223552099660445,3791452860405030384,16452949013020559839,8858708688828489472,14780234205600107339,13061528828495495903,17631786222546640640,5404971421695419661,10379391475334596575,17418117761826797865,515063345980212381,13402200090997246431,10499396403483418107,16844762202075167195,13519042881129848305,12877496381414722015,16133193435165408444,11380976547748773705,3313730931061808978,15339111132086656793,12923605913404570006,4952582304880238076,10400392609483655983,12774987263895271748,14649689904836353523,9029139882374460130,9628124524219588386,7080294548066935458,7089501377391551026,3155664115516255010,18219276881247284171,16108124569333600653,6476055996278223657,18111752821943934457,1988666750741890461,17311095840233722297,2997307041057985949,10572511967155567506,16791281957590661435,11380994142409891313,11383896697639975826,7629057415875763429,6241413394159017458,13599940385358359007,13503654189837077425,13486361118314677392,5504135389985146079,7628946714577291743,12006026414757882264,9077316878252096409,10420320044484910982,15112282178605379065,18002750253729089941,11051019147346044573,3106347526359632351,13338404916848991275,1947699025339856337,13485921267088456159,17351036874698480923,15111223013210273693,1969372598462157237,9405348386069667611,11253259805031040472,16729636949751209003,4042007297185564833,3352323567024382184,1792394709781833821,14321932493686083058,16099361891510497718,112249]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_64 : List (List Nat) := [[w413,w58,w3,w4,w2,w23,w45],[w58,w3,w4,w2,w23,w424,w45],[w3,w4,w2,w23,w424,w45],[w368,w58,w3,w4,w2,w23,w45],[w58,w3,w4,w268,w2,w23,w45],[w3,w4,w268,w2,w23,w45],[w58,w3,w4,w2,w42,w23,w45],[w58,w3,w4,w2,w42,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_64 : LevelN true s13_T 7 s13_d_7_64 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 457 [610764929329267088,26206862191754160,11383826481969487643,16473596908732014791,648548659031875065,9862602341131057631,18107249962700300437,16084216839250375837,16071376777963339113,17810011602424012153,11383896463449473693,17516996814095195127,516189152224521101,16109527460542302687,17958277207593709961,2195861234559280525,17889387581523612127,16078238940710149949,3319688406559098965,10228485224724830744,300016319946895803,16233398523350130160,4689398159701212660,13383455137055571985,17985734102042549137,5088496956519068045,11380755795160446841,677947809741117800,16111497785379342815,11380976550953220233,18181003786819591942,16145583463368089540,9411949868287066928,125168454063480576,341286149585171520,16177666466685775940,5747989843605495282,16078804098283412988,4465675131799072993,11782437947452810159,14193911024368199391,16362495817134506467,1023751837209281347,18129620591688167904,14402240248073533305,1479959251273126293,5263506790339089200,11380759299647189140,16072372764398186679,4633721917456518537,17988957967996653630,13602805565928491821,16109391558664461201,114498605255884376,1773838303197120479,2243339872886522257,4466043467471909298,11384688499110436772,12721910273642791160,7629520296944113,11087788056693027359,4151741174192381424,1792184702963325407,64186778159451639]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_65 : List (List Nat) := [[w43,w58,w3,w4,w2,w23],[w263,w58,w3,w4,w2,w23,w45],[w3,w4,w2,w42,w23,w202,w45],[w3,w4,w2,w23,w202,w45],[w203,w3,w4,w2,w42,w23,w45],[w221,w3,w4,w2,w42,w23,w45],[w221,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_65 : LevelN true s13_T 7 s13_d_7_65 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 431 [5087343331115654980,8475208567509655028,18280919125683034591,1142909349205608093,16458297036591051003,11380922392386330368,18090830991979044728,10583228355550764976,9574385574382681595,18090830432963481086,13005827340944522861,9862761747903471360,1806189849036250890,10439502886819894019,11383343516815212768,16254410364871694789,1029556909592085248,5617644458563280448,12682667765915509520,8192940234431192846,17841536799705265947,11069269098028566941,763886804216627935,4701818462878468575,17442981278218661937,3666614121541050909,13529571817301079522,1020672397075561410,10231361275514847930,11087631572409459656,2606328400250576380,3284495357600736294,18424709249515005478,4773743698133113245,16955473133186323473,18114429899291433755,14210060648115602147,765048548062444635,1026690830978047795,18094085193558339632,4223797775199836979,12701281322099886647,13626514800395369425,1051554236403511523,16083298328731311920,7508348787138167704,12240518258950154280,4218329375593926278,10075089742175306116,7660792165706684,3351584683989329963,8319022623954006973]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_66 : List (List Nat) := [[w3,w4,w2,w42,w23,w52,w45],[w3,w4,w2,w23,w52,w45],[w139,w3,w4,w2,w42,w23,w45],[w139,w3,w4,w2,w23,w45],[w263,w3,w4,w2,w42,w23],[w263,w3,w4,w2,w23,w45],[w3,w4,w2,w42,w23,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_66 : LevelN true s13_T 7 s13_d_7_66 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 428 [8763428680270143967,18424440342821444063,17517625225023359645,16100851470301781872,17574060174071762839,17296529498025707917,16112364285672495517,5300157599088392647,12240517980310486415,16100640314634400026,3312927350917559921,351005059775193067,11381631233589305139,17787703344360191674,5106801212707236509,16100645361985154545,17802508393583082982,18046197462149088381,52211385282071453,17944838124989265679,4170102587701319821,11383826481795014128,1803937173538292679,12697222808481619779,1092368936335338294,3142949251112104964,17523989324250481887,16074547326847523485,11380846952612566680,4466130332504944699,17307520145536447269,6529644084848190573,4155097383254523379,187426051521568574,6967966031427181023,13140270000678156767,17590559092026002304,16069137328105447821,10848602337014990905,13556362010424625119,18150033213615895732,17513150116118388648,816804355505076557,13023467699343486448,15311663357967101428,1792207573945515507,11380736505970634942,11381609869717926019,78634941600170968,2157759745045184737,351075428359921614,2166762615641022004,1303247714113491427,1156888654666143250,3313191267044573198,2193785311379565916,4696763896036213217,17781020423890265902,4747108695289058621,2166762615722336046,16081863754516653172,4704214179343386553]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_67 : List (List Nat) := [[w1034,w3,w4,w2,w23,w45],[w3,w1061,w4,w2,w23,w45],[w3,w4,w279,w2,w23,w45],[w152,w3,w4,w2,w23,w45],[w3,w754,w4,w2,w23,w45],[w3,w118,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_67 : LevelN true s13_T 7 s13_d_7_67 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 354 [16072828281691185380,2388643630166190521,16438594001701324302,1161443894247518899,9692279023940592641,17491751735109256834,9731861961478974450,11737687570800871182,8149050530213688040,16102587610926707428,13393471894139746417,14042221567710202732,1225181769015574007,839785791940664896,1370471360893504375,16069143812674095583,16213677674812685752,7906596491827404544,14546397796789828063,14546529659308859232,17718339739708351618,1089300952369328669,17965949131670286815,2179760941491529021,1217976781391242975,11381972854993183857,3615356819693954171,17357614732692832738,3522462099792084125,16081055627528528482,7281743787879216720,11015561206636102443,1045545958664168503,3655184268231432317,16743431172671816567,11831986086403153392,3710137644511437540,16444739413058553816,5]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_68 : List (List Nat) := [[w3,w118,w2,w23,w45],[w3,w4,w2,w282,w23,w45],[w3,w4,w283,w2,w23,w45],[w3,w4,w2,w42,w23,w45],[w43,w263,w3,w4,w2,w23],[w3,w1062,w4,w2,w23,w45],[w3,w1063,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_68 : LevelN true s13_T 7 s13_d_7_68 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 379 [17428799483566398968,10398245651345059315,9359672810560638451,4070474276925983199,4866576947852816868,2160636839066722142,14042149068733538215,12704085022725193212,14546394566978423263,16098484049869922157,18167287173045566932,13977199199014305645,18167304026600611322,17733168944220726397,7029541997592680845,3593765039097089521,11382297989335004338,16071975662023209501,17347676510859689410,4527489237506048077,13405954651463922148,4559858661768606896,1596771544845202660,5388520881420972299,17593557355643658094,5639610153298518669,18094186886783736287,7143662324240405215,1951287836350157603,3536349918151274935,17555187413232274388,3333746679083146365,1459533795832900063,8494071342294415839,17428682553158406161,15009917444831391221,2081286318304911665,2495624892200656930,11380845081355412138,7062315202391368285,8102282986083000930,2911594756884729968,13123255538851260520,9731857549153997170,9980973499060750094,1258543348422969226,100687879687]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_69 : List (List Nat) := [[w3,w4,w2,w145,w23,w45],[w3,w4,w286,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_69 : LevelN true s13_T 7 s13_d_7_69 := levelStep_fast (nl := 2387) (nx := s13_x_6) (decHints s13_P 142 [17794249649011783967,6985168721209666861,13177301616809762848,7898733755986534259,8102100075933040807,16148387497671393505,4629946914840854838,8593745435380744240,17343931720718447071,16145686905279692077,1690177020853528451,293880770189095025,6773942764855100163,257]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_7 : List (List Nat) := ((((((s13_d_7_0 ++ s13_d_7_1) ++ (s13_d_7_2 ++ s13_d_7_3)) ++ ((s13_d_7_4 ++ s13_d_7_5) ++ (s13_d_7_6 ++ s13_d_7_7))) ++ (((s13_d_7_8 ++ s13_d_7_9) ++ (s13_d_7_10 ++ s13_d_7_11)) ++ ((s13_d_7_12 ++ s13_d_7_13) ++ (s13_d_7_14 ++ (s13_d_7_15 ++ s13_d_7_16))))) ++ ((((s13_d_7_17 ++ s13_d_7_18) ++ (s13_d_7_19 ++ s13_d_7_20)) ++ ((s13_d_7_21 ++ s13_d_7_22) ++ (s13_d_7_23 ++ (s13_d_7_24 ++ s13_d_7_25)))) ++ (((s13_d_7_26 ++ s13_d_7_27) ++ (s13_d_7_28 ++ s13_d_7_29)) ++ ((s13_d_7_30 ++ s13_d_7_31) ++ (s13_d_7_32 ++ (s13_d_7_33 ++ s13_d_7_34)))))) ++ (((((s13_d_7_35 ++ s13_d_7_36) ++ (s13_d_7_37 ++ s13_d_7_38)) ++ ((s13_d_7_39 ++ s13_d_7_40) ++ (s13_d_7_41 ++ s13_d_7_42))) ++ (((s13_d_7_43 ++ s13_d_7_44) ++ (s13_d_7_45 ++ s13_d_7_46)) ++ ((s13_d_7_47 ++ s13_d_7_48) ++ (s13_d_7_49 ++ (s13_d_7_50 ++ s13_d_7_51))))) ++ ((((s13_d_7_52 ++ s13_d_7_53) ++ (s13_d_7_54 ++ s13_d_7_55)) ++ ((s13_d_7_56 ++ s13_d_7_57) ++ (s13_d_7_58 ++ (s13_d_7_59 ++ s13_d_7_60)))) ++ (((s13_d_7_61 ++ s13_d_7_62) ++ (s13_d_7_63 ++ s13_d_7_64)) ++ ((s13_d_7_65 ++ s13_d_7_66) ++ (s13_d_7_67 ++ (s13_d_7_68 ++ s13_d_7_69)))))))
set_option maxRecDepth 16384 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_0 s13_l_7_1) (LevelN_append s13_l_7_2 s13_l_7_3)) (LevelN_append (LevelN_append s13_l_7_4 s13_l_7_5) (LevelN_append s13_l_7_6 s13_l_7_7))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_8 s13_l_7_9) (LevelN_append s13_l_7_10 s13_l_7_11)) (LevelN_append (LevelN_append s13_l_7_12 s13_l_7_13) (LevelN_append s13_l_7_14 (LevelN_append s13_l_7_15 s13_l_7_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_17 s13_l_7_18) (LevelN_append s13_l_7_19 s13_l_7_20)) (LevelN_append (LevelN_append s13_l_7_21 s13_l_7_22) (LevelN_append s13_l_7_23 (LevelN_append s13_l_7_24 s13_l_7_25)))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_26 s13_l_7_27) (LevelN_append s13_l_7_28 s13_l_7_29)) (LevelN_append (LevelN_append s13_l_7_30 s13_l_7_31) (LevelN_append s13_l_7_32 (LevelN_append s13_l_7_33 s13_l_7_34)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_35 s13_l_7_36) (LevelN_append s13_l_7_37 s13_l_7_38)) (LevelN_append (LevelN_append s13_l_7_39 s13_l_7_40) (LevelN_append s13_l_7_41 s13_l_7_42))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_43 s13_l_7_44) (LevelN_append s13_l_7_45 s13_l_7_46)) (LevelN_append (LevelN_append s13_l_7_47 s13_l_7_48) (LevelN_append s13_l_7_49 (LevelN_append s13_l_7_50 s13_l_7_51))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_52 s13_l_7_53) (LevelN_append s13_l_7_54 s13_l_7_55)) (LevelN_append (LevelN_append s13_l_7_56 s13_l_7_57) (LevelN_append s13_l_7_58 (LevelN_append s13_l_7_59 s13_l_7_60)))) (LevelN_append (LevelN_append (LevelN_append s13_l_7_61 s13_l_7_62) (LevelN_append s13_l_7_63 s13_l_7_64)) (LevelN_append (LevelN_append s13_l_7_65 s13_l_7_66) (LevelN_append s13_l_7_67 (LevelN_append s13_l_7_68 s13_l_7_69)))))))
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 526 = s13_d_7.length := by decide +kernel
def s13_d_8_0 : List (List Nat) := [[w0,w3,w4,w2,w23,w45],[w348,w3,w4,w2,w23,w45],[w14,w3,w4,w2,w23,w45],[w3,w4,w2,w15,w23,w45],[w11,w3,w4,w2,w23,w45],[w12,w3,w4,w2,w23,w45],[w909,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_0 : LevelN true s13_T 8 s13_d_8_0 := levelStep_fast (nl := 526) (nx := s13_x_7) (decHints s13_P 389 [2237831751351820778,1038993470015868520,211922339338587748,12555805607755426022,2593316869589570554,17685605995097026639,11970187855888732148,4895664608630895349,4991526539017711845,7302065581684582997,3431365163572618597,17856549264233032952,11592138956763781645,11810331642014198008,11591999811878278822,16072894133216153197,18006972834747674528,1005623089070104568,11172865662391144283,5777945285417939167,4175512186478813014,17465630479613925106,13897921490055984550,17666510807009012305,6633227533187103757,16103761721019010661,6483706680181651648,17504644920874235551,4399439579213520761,5102823853932804255,11316975014638325234,6226906691270211999,13182289434913853663,17358633174578360550,2165655166393912845,4471497052687062502,14553066495854640031,14338019615726690527,6861782542806999263,18039923538228883238,17356625633646534633,6849411668644073058,17478204037397468914,18154255573748604902,7366185186890272525,788801059440156895,8433215361453557,1942494127317851637,3095467524405592543,18014925794529771999,134891367882010653,134842342584237678,4676434017903382127,3539257449953226982,3824083140341552614,848209298588031]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_1 : List (List Nat) := [[w3,w4,w2,w23,w524,w45],[w544,w3,w4,w2,w23,w45],[w927,w3,w4,w2,w23,w45],[w576,w3,w4,w2,w23,w45],[w3,w4,w2,w23,w45,w579],[w958,w3,w4,w2,w23,w45],[w188,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_1 : LevelN true s13_T 8 s13_d_8_1 := levelStep_fast (nl := 526) (nx := s13_x_7) (decHints s13_P 399 [7138732514178651734,2748928536434868006,17821121244840285055,6088766734912041245,17374308048916403887,17472262388986159583,2440724627255844822,17358672822039182068,16114475340060815754,2440709939202894625,2440685351797931629,224606513608461934,3593624430462321126,5901478157774918130,17897193804427026334,9157928451758326557,6070606221288141336,16132771251271578079,6854832533937192753,15050787245519019511,17441989740445572595,2762490632009302132,7219797307501471270,2158690604774978146,18041196930882467236,3476569863398749114,7831494105760415328,7084688941685792526,5469134792478588686,5899674783828562406,4955639995516132854,7805265115399191423,7369686014935328101,2158851448339558628,16081868238458521061,741420800946421857,7052406397840024031,3337078561434447428,7669173589689983455,7052371354465494378,7052371395851783786,2181401657838290540,2946495869737115120,2503990526455994223,16078538822645579375,5702808231674247120,2440711793578286583,7286376085421759997,5072256468697375333,8205376491217318367,6074636676535279451,4652133697634631551,6864677653356438516,7871997]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_2 : List (List Nat) := [[w3,w18,w4,w2,w23,w45],[w88,w3,w4,w2,w23,w45],[w3,w31,w4,w2,w23,w45],[w27,w3,w4,w2,w23,w45],[w3,w76,w4,w2,w23,w45],[w401,w3,w4,w2,w23,w45],[w3,w4,w19,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_2 : LevelN true s13_T 8 s13_d_8_2 := levelStep_fast (nl := 526) (nx := s13_x_7) (decHints s13_P 444 [17898879548544638821,789720883134655090,2158851453990811637,18123012124600302231,5762388705877438283,17619252850763882376,12564795177557768477,16891064839786585918,10511288409278864369,16087698522374741498,13770351760538467985,6882804110653781592,6493619048396334672,16075872073271386591,11664246197793716641,18080296629211973708,17356696702174751443,5899533746055536478,16118011842310299486,16080979857250189217,7718595480694551473,17992407774918062559,17538630061243345693,6876806144351922755,12817151570085958487,17571671320899220396,16082612564881005085,6818663001310396337,13969945537238839775,16097399381604298753,18042851608238093249,16094772150964767517,13970021037175150273,5386832490922053288,16427667019937210177,5765134548822086122,16095673612979265361,12817014353171557489,13969918300757376684,2157454981448200478,15122873272570601245,17785242028713565972,16867100418313125149,9174115974641672017,12498015925611650900,2159706777453459620,2160269730108012701,2160832681151953085,2161395629511538909,2158889333588880125,2157472572260936412,16275795876690124574,2159161420843709508,7250265404891677822,1029717244821511668,1030446762894811615,5669717329039974879,7707101650357063157,2157275505276085253,2242215250582691838,4048473217570173412,5700980923477990902,1006203634951085878,5989222432185102126,18123011839322282739,18029864099900160528,1094673751346319195,1080879432378097137,17554782808730181105,16070026551130701574,3314633794859695601,16070799815041212160,3471698207307727106,1076752432]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_3 : List (List Nat) := [[w3,w4,w2,w23,w39,w45],[w20,w3,w4,w2,w23,w45],[w44,w3,w4,w2,w23,w45],[w3,w4,w373,w2,w23,w45],[w3,w4,w2,w23,w45,w136],[w59,w3,w4,w2,w23,w45],[w58,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_3 : LevelN true s13_T 8 s13_d_8_3 := levelStep_fast (nl := 526) (nx := s13_x_7) (decHints s13_P 502 [8939069526087531855,17371983827566846175,16096280620887629733,2159003091472348674,13796424665496936230,17411338569304315769,9214891992790574872,1153730741373170143,18087264932532388575,207077819459543085,17306768231353036284,84997758726905329,3543754644676226545,3311294796823342577,9308366583805973601,1630635106598720223,2160341197289848671,10389225727415586687,17378825894098703071,3311290467496239839,2512799882216136482,16076147117633512437,5845097279794051264,2161357788733484817,8623258148535480294,17802480799486703377,3312682158053621533,2512870251027423074,13992115744509406713,17450870084867007199,3310483136114273777,17537917308294263587,18030904596539136541,3665775262944124836,15072979517639241208,3748559753033221875,5741152762368024324,6777347621037739507,2158239066747778383,16117443112685469829,16086789560402100913,11542145780538147809,17808041489347576543,14064161142236742189,8002389522269789955,8012712414775550196,7080466841942901471,1005904567486071519,2157645518994464684,645224620579381058,16114459017236202207,10511298242294969666,13969920800159899899,16275763797025562865,8031094548151202884,16115055906584276465,3314107128069618498,17317149614494900180,17366688870964335917,17632487514140819501,17766442342059099437,7868903809739937069,14552713404841254765,4648592190007149023,14492011370675848750,131131523529949037,11859435721979720420,2512956012825452772,4937057778266928138,16090045212219036383,5971576649243577426,5048059449680731726,16495546664464566798,17358090058366070256,11670692365927391204,16071378804920940191,8211239827578287649,15122931351251431903,12839197400987984898,7124464006774861376,7124543075302694757,7124529008900640248,7124595492817346042,10364522105093369339,517350332345757173,17470271195171984095,15408344759362589997,18275567765548928245,17762026467692093469,10511229956195873821,15186665010792101342,15295880058892000757,13992120005108444661,1028666886029325023,5129023225342485215,764327157572]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_4 : List (List Nat) := [[w3,w4,w2,w42,w23,w45],[w3,w4,w2,w23,w45,w266],[w43,w3,w4,w2,w23,w45],[w263,w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8_4 : LevelN true s13_T 8 s13_d_8_4 := levelStep_fast (nl := 526) (nx := s13_x_7) (decHints s13_P 274 [12745057263146491727,12690575168730107385,8277483271625039715,16084464828943758185,4320220738669726545,2158276982922268959,4283732104706702843,17789745421042564410,8015230798599061021,16658249266535804401,17510803722299470559,17573659261188112685,3976103036315784493,16071145779326382815,3310161404943614338,18064184297059864328,76772428687056141,13778813587560882916,17502238397491699575,1359823895705962541,6354001713899106321,16440440967459107556,8659846364074094067,3311353310428291300,5369098958234902408,2661879150562651918,1007011694407286141,4866131846271053774,12817100615645486894,2158409296931272665,3543754644678370446,16081877299787408095,17321210866329077106,2157612152048969773,3310700077405808540,17325679754735382753,18154153992234735917,12246025958220854895,16069143500196536543,16102830990282738769,8379476931490839217,16068899404106444272,16431433752262231634,81276400]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8 : List (List Nat) := ((s13_d_8_0 ++ s13_d_8_1) ++ (s13_d_8_2 ++ (s13_d_8_3 ++ s13_d_8_4)))
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := (LevelN_append (LevelN_append s13_l_8_0 s13_l_8_1) (LevelN_append s13_l_8_2 (LevelN_append s13_l_8_3 s13_l_8_4)))
def s13_x_8 := toC16 s13_d_8
theorem s13_n_8 : 32 = s13_d_8.length := rfl
def s13_d_9 : List (List Nat) := [[w3,w4,w2,w23,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_9 : LevelN true s13_T 9 s13_d_9 := levelStep_fast (nl := 32) (nx := s13_x_8) (decHints s13_P 40 [4590276600774959135,17577901069042647804,11763198749648878927,11623701919879376463,4895517742317150799,17883661020853367135,227408928620]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 10 := lowSearch s13_B s13_l_9 (by decide +kernel)

def stop_T : Nat := 9274037201966639786
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,32,34),(2,16,20),(3,17,25),(4,4,20),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,10,[0,2,5,3,4],false) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,10,[0,2,5,3,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,3,9,11,13,15,17,19,20,22,32,36,42,46,48,63],[0,4,6,8,10,12,14,16,25,31,34,35,38,51,54,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,512,2048,8192,32768,131072,524288,1048576,4194304,4294967296,68719476736,4398046511104,70368744177664,281474976710656,9223372036854775808]
def stop_QM : List Nat := [1,16,64,256,1024,4096,16384,65536,33554432,2147483648,17179869184,34359738368,274877906944,2251799813685248,18014398509481984,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w23,w45,w1064]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [241632]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 9274037201966639786
def wit : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 35) (p2 := 43) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_133873__k13

theorem PEqualNP.Outside.V_meta_133873__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9274037201966639786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9274037201966639786 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133873__k13.upper, PEqualNP.Outside.V_meta_133873__k13.lower⟩
