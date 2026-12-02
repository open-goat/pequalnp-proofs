import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129918__k13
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
def w0 : Nat := 11719107999768421026
def w1 : Nat := 14757395258967641292
def w2 : Nat := 11574427654092267680
def w3 : Nat := 12297829382473034410
def w4 : Nat := 723401728380766730
def w5 : Nat := 17361641481138401520
def w6 : Nat := 9838263505978427528
def w7 : Nat := 2459565876494606882
def w8 : Nat := 868082074056920076
def w9 : Nat := 14846905667382070794
def w10 : Nat := 12150897202622933152
def w11 : Nat := 14699973487531969536
def w12 : Nat := 18374966859414961920
def w13 : Nat := 57421771435671756
def w14 : Nat := 17654379923751630080
def w15 : Nat := 5497853135693827148
def w16 : Nat := 633891319966337228
def w17 : Nat := 778571665642490574
def w18 : Nat := 10091594850547567628
def w19 : Nat := 3526372316402430192
def w20 : Nat := 18226345803934399728
def w21 : Nat := 9259542123273814144
def w22 : Nat := 17940362863843014904
def w23 : Nat := 578721382704613384
def w24 : Nat := 8102099357864587376
def w25 : Nat := 12249977906276641280
def w26 : Nat := 13889313184910721216
def w27 : Nat := 14178673876263027908
def w28 : Nat := 18377781652132396810
def w29 : Nat := 4957412933946328268
def w30 : Nat := 18082228416801733360
def w31 : Nat := 5832250510525092080
def w32 : Nat := 3038287259199220266
def w33 : Nat := 2497847057451721386
def w34 : Nat := 768438411859724970
def w35 : Nat := 922126094231669964
def w36 : Nat := 11577242446809702570
def w37 : Nat := 13892690936171643084
def w38 : Nat := 17294086455919964160
def w39 : Nat := 1080880403494997760
def w40 : Nat := 18442521884633399280
def w41 : Nat := 18420003542893920160
def w42 : Nat := 13902824189954408688
def w43 : Nat := 3472328296227680304
def w44 : Nat := 67555025218437360
def w45 : Nat := 4553419599796829952
def w46 : Nat := 17216961135462248174
def w47 : Nat := 13906834177581318144
def w48 : Nat := 4539908800911572736
def w49 : Nat := 18446462603027742720
def w50 : Nat := 13835338433968537344
def w51 : Nat := 13902612052929675264
def w52 : Nat := 3381691970726276846
def w53 : Nat := 14771525306237779968
def w54 : Nat := 17577830755976937456
def w55 : Nat := 13902613083721826544
def w56 : Nat := 17213020425657839328
def w57 : Nat := 14987714581076315904
def w58 : Nat := 3675205508907725808
def w59 : Nat := 17361376567555522560
def w60 : Nat := 71776119077928960
def w61 : Nat := 3327859881417830126
def w62 : Nat := 13889366167627297008
def w63 : Nat := 67818908009165040
def w64 : Nat := 3526319539844284656
def w65 : Nat := 14700029562624999168
def w66 : Nat := 4554264024727158528
def w67 : Nat := 13889101254044418048
def w68 : Nat := 18442520853841248000
def w69 : Nat := 14916202344789114624
def w70 : Nat := 1081144286285725440
def w71 : Nat := 3472275313511104512
def w72 : Nat := 17213019463585164800
def w73 : Nat := 13835269164735971328
def w74 : Nat := 18429010879589711808
def w75 : Nat := 4539697694678990592
def w76 : Nat := 18446531872260308736
def w77 : Nat := 17149969068787297792
def w78 : Nat := 66992066674950382
def w79 : Nat := 4557361348983324672
def w80 : Nat := 1220494122279768304
def w81 : Nat := 3459044890090995456
def w82 : Nat := 3530593616420352048
def w83 : Nat := 2516987647930278638
def w84 : Nat := 18446501008625312494
def w85 : Nat := 264913582878960
def w86 : Nat := 16204198715729174752
def w87 : Nat := 3526583422635012336
def w88 : Nat := 13835322972086268144
def w89 : Nat := 18438018216285503456
def w90 : Nat := 2233819500556328704
def w91 : Nat := 54308109123907824
def w92 : Nat := 57685860384829692
def w93 : Nat := 212137024733424
def w94 : Nat := 4543850550098067456
def w95 : Nat := 18374686483949813760
def w96 : Nat := 3459029428208726256
def w97 : Nat := 18230554734446506224
def w98 : Nat := 3675217672255110912
def w99 : Nat := 3674993371882992384
def w100 : Nat := 3459028397416574976
def w101 : Nat := 14915938461998386944
def w102 : Nat := 3472540227093983472
def w103 : Nat := 14757170082422194176
def w104 : Nat := 14770681912099602672
def w105 : Nat := 17294087486712115440
def w106 : Nat := 13835321941294116864
def w107 : Nat := 4539644918120845056
def w108 : Nat := 3743336746938728688
def w109 : Nat := 3689292520605548544
def w110 : Nat := 18379471558555009024
def w111 : Nat := 63315308380745968
def w112 : Nat := 17365318239432605934
def w113 : Nat := 14987698088401895424
def w114 : Nat := 14770680881307451392
def w115 : Nat := 14770906264011328764
def w116 : Nat := 14703351238792891404
def w117 : Nat := 3526371491768709168
def w118 : Nat := 17197820544983690922
def w119 : Nat := 17198946462070664878
def w120 : Nat := 3732415143318664140
def w121 : Nat := 14714104410975436800
def w122 : Nat := 17577605424812667648
def w123 : Nat := 17216886076613765802
def w124 : Nat := 2459715994191571626
def w125 : Nat := 868294211081653500
def w126 : Nat := 16927529800487840426
def w127 : Nat := 12587260717447442158
def w128 : Nat := 14916149568230969088
def w129 : Nat := 14974187289516638208
def w130 : Nat := 14699749187159851008
def w131 : Nat := 3746713415867891712
def w132 : Nat := 17307597460963651632
def w133 : Nat := 18389041707765399552
def w134 : Nat := 18432387754677305088
def w135 : Nat := 16141147358858633216
def w136 : Nat := 63051356870541536
def w137 : Nat := 17298590124267859984
def w138 : Nat := 3458817291183992832
def w139 : Nat := 1075813776603614958
def w140 : Nat := 17153909778591706638
def w141 : Nat := 1013009672410427118
def w142 : Nat := 14699974363705298124
def w143 : Nat := 16927600444109941482
def w144 : Nat := 18392419407486713856
def w145 : Nat := 18388197282835070976
def w146 : Nat := 12316969972951591662
def w147 : Nat := 17307333372014493696
def w148 : Nat := 17364755143450165452
def w149 : Nat := 16909585770718358186
def w150 : Nat := 17524350579108937728
def w151 : Nat := 868294004923223244
def w152 : Nat := 17361377598347673840
def w153 : Nat := 17293822573129236480
def w154 : Nat := 18229670572478745804
def w155 : Nat := 17510051430386381568
def w156 : Nat := 14754016683072998400
def w157 : Nat := 18388477658300219136
def w158 : Nat := 6147506951280416000
def w159 : Nat := 3688504170768249600
def w160 : Nat := 17307386354731069488
def w161 : Nat := 54044020174749888
def w162 : Nat := 18388477864458649392
def w163 : Nat := 18432388630850633676
def w164 : Nat := 17348130476094714048
def w165 : Nat := 18432107379212156928
def w166 : Nat := 57420895262343168
def w167 : Nat := 18446463479201071308
def w168 : Nat := 18389322083230547712
def w169 : Nat := 1152640029898506240
def w170 : Nat := 67553994426286080
def w171 : Nat := 18378908608601456640
def w172 : Nat := 57646071807790284
def w173 : Nat := 18085043209519168250
def w174 : Nat := 18229723555195321596
def w175 : Nat := 280375465148160
def w176 : Nat := 12297641735351828480
def w177 : Nat := 18446742978492890880
def w178 : Nat := 6148820867675914240
def w179 : Nat := 18446674533894045888
def w180 : Nat := 18446686903399861248
def w181 : Nat := 225176545447116
def w182 : Nat := 32089180057301232
def w183 : Nat := 1085086035472220160
def w184 : Nat := 32089188647236338
def w185 : Nat := 8246918783171752176
def w186 : Nat := 18374966855136706560
def w187 : Nat := 18085032171453214960
def w188 : Nat := 18413247454259970048
def w189 : Nat := 70369779180564720
def w190 : Nat := 9838113388281462784
def w191 : Nat := 71777154148331760
def w192 : Nat := 15046791272130998512
def w193 : Nat := 5787390436101386480
def w194 : Nat := 18384537004917522432
def w195 : Nat := 25333778702008560
def w196 : Nat := 25333780212019440
def w197 : Nat := 11935946390194421760
def w198 : Nat := 6510781126416199920
def w199 : Nat := 18421410229073018880
def w200 : Nat := 18421129853607936000
def w201 : Nat := 56295824183324864
def w202 : Nat := 32370655050854640
def w203 : Nat := 9982791526344425472
def w204 : Nat := 15046614663075745872
def w205 : Nat := 9982802564410378762
def w206 : Nat := 18413248040372076424
def w207 : Nat := 8102240645108789488
def w208 : Nat := 3399936244479623168
def w209 : Nat := 15046755950319947984
def w210 : Nat := 18432372086636605632
def w211 : Nat := 8594275242569170892
def w212 : Nat := 15986934255957377024
def w213 : Nat := 6872211557990727680
def w214 : Nat := 67555029245030640
def w215 : Nat := 57421775713927116
def w216 : Nat := 8246920990784942834
def w217 : Nat := 3399973773903864354
def w218 : Nat := 14757395259823292364
def w219 : Nat := 18413247456256524032
def w220 : Nat := 32089182347915504
def w221 : Nat := 17216923606038006988
def w222 : Nat := 18446744069414584320
def w223 : Nat := 4278255360
def w224 : Nat := 18446727516610621680
def w225 : Nat := 12731729132257292336
def w226 : Nat := 2459528347070365696
def w227 : Nat := 17365863605790044400
def w228 : Nat := 4282712012
def w229 : Nat := 1082006354941710092
def w230 : Nat := 289369521989619468
def w231 : Nat := 4919281873823530956
def w232 : Nat := 18446744069420482800
def w233 : Nat := 18421410290718474240
def w234 : Nat := 1515909360
def w235 : Nat := 11889519513210781440
def w236 : Nat := 6510781124906189040
def w237 : Nat := 14468025737162571968
def w238 : Nat := 14468025738085334976
def w239 : Nat := 18446462598749552640
def w240 : Nat := 18070958216455975104
def w241 : Nat := 4291624908
def w242 : Nat := 1098596834357477376
def w243 : Nat := 18432388626559008768
def w244 : Nat := 3602932479293403136
def w245 : Nat := 18070958212248502272
def w246 : Nat := 4207472832
def w247 : Nat := 14468025738001445056
def w248 : Nat := 8319257852203233520
def w249 : Nat := 12649502000536096524
def w250 : Nat := 17362220992485851136
def w251 : Nat := 68399454225690864
def w252 : Nat := 4543075444882145280
def w253 : Nat := 13903456477860003840
def w254 : Nat := 52354554959376432
def w255 : Nat := 12659072149746487052
def w256 : Nat := 18422817604040785920
def w257 : Nat := 1084258154755919628
def w258 : Nat := 12288071587572023244
def w259 : Nat := 18394389505865272524
def w260 : Nat := 4543075445939912460
def w261 : Nat := 18429010878532731072
def w262 : Nat := 4557626262566203632
def w263 : Nat := 57420899540533248
def w264 : Nat := 4340410370284600380
def w265 : Nat := 18411559162644431490
def w266 : Nat := 13812187864453005230
def w267 : Nat := 18445883091680293104
def w268 : Nat := 70932729218003184
def w269 : Nat := 9177491617787740160
def w270 : Nat := 9269112418513092770
def w271 : Nat := 868082074912571148
def w272 : Nat := 17578393773794328576
def w273 : Nat := 9982943851654580874
def w274 : Nat := 4543287376806215628
def w275 : Nat := 18429010053898960896
def w276 : Nat := 18432387753821601792
def w277 : Nat := 52355422542822138
def w278 : Nat := 3377751512583948
def w279 : Nat := 1098017323010027760
def w280 : Nat := 13775712468136176
def w281 : Nat := 11575001642111773354
def w282 : Nat := 9187061766998130688
def w283 : Nat := 18410996204067389568
def w284 : Nat := 17723071912712929280
def w285 : Nat := 18377781648021916170
def w286 : Nat := 15046526358548119552
def w287 : Nat := 18384537154654240546
def w288 : Nat := 1080880407521591040
def w289 : Nat := 13889313185967701952
def w290 : Nat := 2315115122590281968
def w291 : Nat := 18446744069427953868
def w292 : Nat := 18374966859428331468
def w293 : Nat := 2459565880202428194
def w294 : Nat := 4268005072857399296
def w295 : Nat := 18422537230001766400
def w296 : Nat := 17555594301531095040
def w297 : Nat := 17578393774649966592
def w298 : Nat := 1102537260694044620
def w299 : Nat := 14954782051743174410
def w300 : Nat := 17555650522653012770
def w301 : Nat := 886308403436899532
def w302 : Nat := 1130122031756410880
def w303 : Nat := 4042322160
def w304 : Nat := 18400876902469143564
def w305 : Nat := 18394108030871719116
def w306 : Nat := 18413247451969355776
def w307 : Nat := 4287168256
def w308 : Nat := 18446744072277852160
def w309 : Nat := 7378810217756544204
def w310 : Nat := 9838113390278016768
def w311 : Nat := 18085032167258849520
def w312 : Nat := 18422817605466914560
def w313 : Nat := 4289396480
def w314 : Nat := 68117979232137456
def w315 : Nat := 18384537008625352448
def w316 : Nat := 4919281870686178508
def w317 : Nat := 2459528350778195712
def w318 : Nat := 18446744069431296000
def w319 : Nat := 18432388629994982604
def w320 : Nat := 18394108034009071564
def w321 : Nat := 17364472792300060672
def w322 : Nat := 18446744069666508556
def w323 : Nat := 18394108029726359552
def w324 : Nat := 13527462202164379648
def w325 : Nat := 18446744072850558156
def w326 : Nat := 13524365965393933104
def w327 : Nat := 5715011630032473292
def w328 : Nat := 18420002855699152640
def w329 : Nat := 18420002851410411520
def w330 : Nat := 4288741120
def w331 : Nat := 6485447347714191360
def w332 : Nat := 6510781124900290560
def w333 : Nat := 11574251045037015040
def w334 : Nat := 18420002854105251840
def w335 : Nat := 11574251046630915840
def w336 : Nat := 18446744073692839680
def w337 : Nat := 14073954997239856
def w338 : Nat := 14482099692159811824
def w339 : Nat := 4543906625191097088
def w340 : Nat := 855651072
def w341 : Nat := 18374966858559310848
def w342 : Nat := 14468025738004721904
def w343 : Nat := 14699973488387620608
def w344 : Nat := 3689348814738567936
def w345 : Nat := 361695349351710720
def w346 : Nat := 868913253308104704
def w347 : Nat := 17578658688232845552
def w348 : Nat := 17316605484854210800
def w349 : Nat := 68399450148765936
def w350 : Nat := 18429010875298873344
def w351 : Nat := 4290838464
def w352 : Nat := 18428729679490842624
def w353 : Nat := 13812046431179915020
def w354 : Nat := 18446531923799916300
def w355 : Nat := 12297641736699310320
def w356 : Nat := 13889101255101382656
def w357 : Nat := 18420565804092358656
def w358 : Nat := 18378344610675883788
def w359 : Nat := 18423943555487236096
def w360 : Nat := 13455119822572105776
def w361 : Nat := 14974412466062085324
def w362 : Nat := 13889326430589865164
def w363 : Nat := 6144317044709195724
def w364 : Nat := 6149102336926023680
def w365 : Nat := 6871930077371436812
def w366 : Nat := 4543062200260768512
def w367 : Nat := 1139129231013249024
def w368 : Nat := 12249790990726004480
def w369 : Nat := 17578658684155920624
def w370 : Nat := 4991620939717659852
def w371 : Nat := 58266196366000332
def w372 : Nat := 18429010931129319372
def w373 : Nat := 18429010926838480896
def w374 : Nat := 4290838476
def w375 : Nat := 18429010930072341708
def w376 : Nat := 13889326431646842828
def w377 : Nat := 17687307204634734640
def w378 : Nat := 15408221703705526272
def w379 : Nat := 4543006125167738880
def w380 : Nat := 13889313185968488396
def w381 : Nat := 4557430887737720832
def w382 : Nat := 13835269165792952064
def w383 : Nat := 9404222468949967490
def w384 : Nat := 18432319310078460096
def w385 : Nat := 1057767180
def w386 : Nat := 18446744072648442048
def w387 : Nat := 69320772173580
def w388 : Nat := 18446532142839889920
def w389 : Nat := 14636694493986816
def w390 : Nat := 18432123923426184972
def w391 : Nat := 14757170083277897472
def w392 : Nat := 14757382014144147648
def w393 : Nat := 868068829233414144
def w394 : Nat := 6727533419927764992
def w395 : Nat := 12297818344407081120
def w396 : Nat := 14757382013288497344
def w397 : Nat := 12297652773417781770
def w398 : Nat := 14757183328101338124
def w399 : Nat := 18229710309516177648
def w400 : Nat := 13455342791504362234
def w401 : Nat := 11574990612635754658
def w402 : Nat := 18378344606649290508
def w403 : Nat := 6871648608037175296
def w404 : Nat := 1084241610541891584
def w405 : Nat := 9982979173465631402
def w406 : Nat := 18388477654827270144
def w407 : Nat := 1084522862180368332
def w408 : Nat := 9982941644041390216
def w409 : Nat := 1084258158795096012
def w410 : Nat := 17347865768670265344
def w411 : Nat := 12288645574160943626
def w412 : Nat := 17687043115685576704
def w413 : Nat := 18432387750385680384
def w414 : Nat := 4291624704
def w415 : Nat := 3689573991284014848
def w416 : Nat := 9259542125404553088
def w417 : Nat := 578721386848648968
def w418 : Nat := 10344486871501832192
def w419 : Nat := 17325612134355234928
def w420 : Nat := 18408182006186180608
def w421 : Nat := 17364456273855836410
def w422 : Nat := 18398611856975790080
def w423 : Nat := 68117983761924338
def w424 : Nat := 17506321822754406642
def w425 : Nat := 17361641477096079360
def w426 : Nat := 3435973836
def w427 : Nat := 2459565879997952754
def w428 : Nat := 12948693356635160576
def w429 : Nat := 5497853138696994636
def w430 : Nat := 18419722480234004480
def w431 : Nat := 18401426606743552000
def w432 : Nat := 47851476196393130
def w433 : Nat := 14178673877252898756
def w434 : Nat := 18377501233717575680
def w435 : Nat := 17316604797659443280
def w436 : Nat := 18422818335611355050
def w437 : Nat := 17555862178641408930
def w438 : Nat := 17338858569413427200
def w439 : Nat := 1083678660588339200
def w440 : Nat := 14738029784001413120
def w441 : Nat := 13891565019084669128
def w442 : Nat := 45300909867069680
def w443 : Nat := 17364191317323284480
def w444 : Nat := 18443912766842859760
def w445 : Nat := 38505773387009228
def w446 : Nat := 17361641477111808240
def w447 : Nat := 913681716079365294
def w448 : Nat := 17348147020308742092
def w449 : Nat := 47851480474648490
def w450 : Nat := 45036687505551520
def w451 : Nat := 18085032170611065024
def w452 : Nat := 17339122452204154880
def w453 : Nat := 3617006434290642992
def w454 : Nat := 70369774986199280
def w455 : Nat := 17506319619201364208
def w456 : Nat := 2459528350573719792
def w457 : Nat := 4294901760
def w458 : Nat := 18446744073456906480
def w459 : Nat := 47850746051952640
def w460 : Nat := 14829509151453675520
def w461 : Nat := 3689348813882916864
def w462 : Nat := 18376093858833694720
def w463 : Nat := 18446744069430968560
def w464 : Nat := 18376374294444769280
def w465 : Nat := 14771750482783227084
def w466 : Nat := 18377781609182723840
def w467 : Nat := 723390690314813440
def w468 : Nat := 18397485888349208560
def w469 : Nat := 2863267840
def w470 : Nat := 3684563521093382912
def w471 : Nat := 13889313185180217584
def w472 : Nat := 3689348814455570432
def w473 : Nat := 14355223815585792
def w474 : Nat := 70932776479359228
def w475 : Nat := 12587011257156897804
def w476 : Nat := 11718929183099977728
def w477 : Nat := 18378344606396841984
def w478 : Nat := 4279041804
def w479 : Nat := 868082078133845772
def w480 : Nat := 18432951804142485504
def w481 : Nat := 3689292523839418608
def w482 : Nat := 3689292524028165888
def w483 : Nat := 14758014507352522752
def w484 : Nat := 4222124651642880
def w485 : Nat := 67555029496692720
def w486 : Nat := 12659337080509235200
def w487 : Nat := 18379188984066604800
def w488 : Nat := 1085086039498817280
def w489 : Nat := 3473172721158008880
def w490 : Nat := 4557430887939836940
def w491 : Nat := 6727546665606908940
def w492 : Nat := 18446744073705357312
def w493 : Nat := 13889101255101447936
def w494 : Nat := 13907046108447621312
def w495 : Nat := 13903668408726307008
def w496 : Nat := 17365019232399323388
def w497 : Nat := 17564038550834380800
def w498 : Nat := 17564306556793713600
def w499 : Nat := 882424052193361920
def w500 : Nat := 14757170083230707952
def w501 : Nat := 13816973011786313390
def w502 : Nat := 18392700053531459340
def w503 : Nat := 211930866319296
def w504 : Nat := 12587190073825341102
def w505 : Nat := 18378344606598958092
def w506 : Nat := 18378064183671128064
def w507 : Nat := 12295577548299086498
def w508 : Nat := 11719116830221183658
def w509 : Nat := 868068832454704896
def w510 : Nat := 868068832454639616
def w511 : Nat := 13455066839855529984
def w512 : Nat := 12288634536094990336
def w513 : Nat := 18446744072901033984
def w514 : Nat := 18446744072850505728
def w515 : Nat := 18442240478376099840
def w516 : Nat := 17362485914911113216
def w517 : Nat := 759431075163933322
def w518 : Nat := 17307598285597372656
def w519 : Nat := 52355419422195962
def w520 : Nat := 17348129651460993024
def w521 : Nat := 1084258103216312064
def w522 : Nat := 18432387750638128896
def w523 : Nat := 3688729501932519408
def w524 : Nat := 13889101254849785856
def w525 : Nat := 868068828428111616
def w526 : Nat := 11719105792155230368
def w527 : Nat := 18429010054955990784
def w528 : Nat := 18429010050665152512
def w529 : Nat := 4290838272
def w530 : Nat := 11718966712524218914
def w531 : Nat := 868294009000099788
def w532 : Nat := 18388477654018818048
def w533 : Nat := 4281401088
def w534 : Nat := 3472275316984053504
def w535 : Nat := 11577242403860029600
def w536 : Nat := 13892690884632035520
def w537 : Nat := 768437724664957450
def w538 : Nat := 17506321826814554866
def w539 : Nat := 18410996206198128512
def w540 : Nat := 18377218693588909832
def w541 : Nat := 17330115802703130752
def w542 : Nat := 18412967080791375872
def w543 : Nat := 38281180957114504
def w544 : Nat := 9259665749612490992
def w545 : Nat := 8608349214746279936
def w546 : Nat := 14902075604643794638
def w547 : Nat := 16131612394020339712
def w548 : Nat := 18446744069987246626
def w549 : Nat := 17362204439681888498
def w550 : Nat := 17352634144442609872
def w551 : Nat := 18436892453817352192
def w552 : Nat := 18437172829282500352
def w553 : Nat := 18396359284067467084
def w554 : Nat := 45036683478958240
def w555 : Nat := 18430136796676685764
def w556 : Nat := 2814792717434890
def w557 : Nat := 17709549861013353924
def w558 : Nat := 4268016110923352586
def w559 : Nat := 17723342344503477444
def w560 : Nat := 723401732491247370
def w561 : Nat := 14766965554206919918
def w562 : Nat := 14719114078010526788
def w563 : Nat := 3472891254771167282
def w564 : Nat := 15914873346187918588
def w565 : Nat := 17361641479790919680
def w566 : Nat := 217017207094444032
def w567 : Nat := 13511005043687472
def w568 : Nat := 13527405908887011328
def w569 : Nat := 18446744070273564672
def w570 : Nat := 17361641480329937088
def w571 : Nat := 3688504376926679856
def w572 : Nat := 18446744069667225600
def w573 : Nat := 14757395259776105724
def w574 : Nat := 12297641736777957120
def w575 : Nat := 18398892232440938240
def w576 : Nat := 8463724059399893040
def w577 : Nat := 6148820870528106240
def w578 : Nat := 18229445395933298688
def w579 : Nat := 18229723550967398652
def w580 : Nat := 17510262536618963712
def w581 : Nat := 18446744069616700428
def w582 : Nat := 3377751260921868
def w583 : Nat := 18378344559136276224
def w584 : Nat := 868068828377776128
def w585 : Nat := 868082078099242236
def w586 : Nat := 13455272147882261178
def w587 : Nat := 18446515585744318512
def w588 : Nat := 8463671076683317248
def w589 : Nat := 12288822045777242762
def w590 : Nat := 4991395763172212736
def w591 : Nat := 2315037856128608938
def w592 : Nat := 14754017507706719424
def w593 : Nat := 17348130682253144304
def w594 : Nat := 17361641477099225136
def w595 : Nat := 12259548201515919906
def w596 : Nat := 17361658037428866252
def w597 : Nat := 18442521884630253504
def w598 : Nat := 12295014589755599520
def w599 : Nat := 9838826464521914506
def w600 : Nat := 18442521880355143920
def w601 : Nat := 12252792698994076170
def w602 : Nat := 14770906057852898508
def w603 : Nat := 14703352063426612428
def w604 : Nat := 723578337436019370
def w605 : Nat := 18378345435309604812
def w606 : Nat := 11574438692158220970
def w607 : Nat := 12249978636421081770
def w608 : Nat := 9847833655188818056
def w609 : Nat := 13902823983795978432
def w610 : Nat := 13889313185716039872
def w611 : Nat := 2314885530818453536
def w612 : Nat := 144680345676153346
def w613 : Nat := 9570295239278626
def w614 : Nat := 17072280789786094828
def w615 : Nat := 18446744069583014410
def w616 : Nat := 12153149036796881064
def w617 : Nat := 18445899635894321148
def w618 : Nat := 4244438268
def w619 : Nat := 12288259087233755784
def w620 : Nat := 9838301035402668714

def s0_T : Nat := 7957419012188434030
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32,64]
def s0_QM : List Nat := [1,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[1,0,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w3,w1],[w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12801]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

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
def s1_d_3 : List (List Nat) := [[w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 2893606913523066920
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,32]
def s2_QM : List Nat := [1,2,4,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 63 2 6 64 65 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,3,2]]
def s2_d_1 : List (List Nat) := [[w6,w2],[w4,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w6,w3,w5],[w4,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [4896]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 2930762177393207468
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[2,3,0],true),(18374966859414961920,4,[0,1,2],false),(71777214294589695,3,[0,1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,1)]),(0,[(2,0,2)]),(2,[(0,0,2)]),(0,[(0,1,2)]),(2,[(2,0,2)]),(2,[(2,0,1)]),(0,[(0,0,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7,11,13],[0,1,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128,2048,8192]
def s4_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 11 11 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,2,3,0,11,12,13,15,17,18,21,4,14,16,20,22],[23,10,37,5,6,19,24,9,25,29,30,31,32,8,39,40],[7,26,27,28,33,34,35,36,38,41,42,43,44,45,46,47],[48,49,50]]
def s4_d_2 : List (List Nat) := [[w8,w3,w9],[w8,w10,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w8,w6,w2,w12],[w13,w6,w2,w5],[w2,w1,w5,w14],[w15,w3,w11,w5],[w8,w2,w3,w11],[w16,w3,w1,w5],[w4,w8,w3,w11],[w3,w1,w9,w5],[w17,w3,w1,w5],[w18,w3,w5,w12],[w8,w19,w3,w12],[w8,w3,w11,w20],[w8,w19,w3,w11],[w10,w1,w5,w12],[w10,w11,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [21828]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 15 = s4_d_3.length := rfl
def s4_d_4_0 : List (List Nat) := [[w21,w3,w1,w5,w12],[w3,w1,w5,w22,w12],[w23,w3,w1,w5,w12],[w24,w3,w1,w5,w12],[w6,w2,w1,w5,w12],[w8,w6,w3,w5,w12],[w13,w6,w3,w5],[w4,w2,w1,w5,w12],[w15,w3,w1,w5,w12],[w2,w25,w1,w5,w12],[w2,w3,w26,w1,w12],[w8,w2,w3,w1,w12],[w2,w3,w11,w1,w5],[w13,w2,w3,w1,w5],[w3,w27,w1,w5,w12],[w4,w3,w1,w5,w28],[w4,w3,w1,w5,w14],[w3,w1,w5,w14],[w4,w3,w26,w1,w12],[w4,w8,w3,w1,w12],[w4,w3,w11,w1,w5],[w13,w4,w3,w1,w5],[w29,w3,w1,w5,w12],[w3,w1,w5,w30,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_0 : LevelN true s4_T 4 s4_d_4_0 := levelStep_fast (nl := 15) (nx := s4_x_3) (decHints s4_P 54 [801838874474131984,259820877837041675,2721887356409983092,1297506745046999595]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_1 : List (List Nat) := [[w31,w3,w1,w5,w12],[w32,w3,w1,w5,w12],[w8,w3,w26,w5,w12],[w0,w3,w1,w5,w12],[w8,w3,w11,w5,w12],[w8,w3,w11,w5],[w33,w3,w1,w5,w12],[w3,w1,w5,w20,w12],[w19,w3,w1,w5,w12],[w33,w3,w11,w1,w5],[w3,w11,w1,w5,w20],[w19,w3,w11,w1,w5],[w34,w3,w1,w5,w12],[w35,w3,w1,w5,w12],[w36,w3,w1,w5,w12],[w3,w37,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_1 : LevelN true s4_T 4 s4_d_4_1 := levelStep_fast (nl := 15) (nx := s4_x_3) (decHints s4_P 43 [9727794578628621232,11533757935169592139,6561762572037373106,131586]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4 : List (List Nat) := (s4_d_4_0 ++ s4_d_4_1)
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := (LevelN_append s4_l_4_0 s4_l_4_1)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 40 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := [[w6,w3,w1,w5,w12],[w2,w3,w1,w5,w12],[w4,w3,w1,w5,w12],[w25,w3,w1,w5,w12],[w3,w26,w1,w5,w12],[w8,w3,w1,w5,w12],[w3,w11,w1,w5,w12],[w3,w11,w1,w5],[w13,w3,w1,w5],[w3,w1,w38,w5,w12],[w39,w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 40) (nx := s4_x_4) (decHints s4_P 233 [230265367439871536,304415946987733875,12939091808488733360,7176971697050139187,14014091631380388608,14033709912353203096,3727901606885204754,4378415904104440635,8863120428093652666,1234233120479469792,14105802331002700466,13979491080580833284,2310643493101374767,7735809779371287057,2162803337321278220,16176962915853537356,5562541512447278001,2166809841288356371,2387215459644420898,14754081]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 11 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 11) (nx := s4_x_5) (decHints s4_P 26 [12714527180591542324,45339120755578882]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 9263482833078222990
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[3,2,1],true),(14757395258967641292,3,[3,2,0],true)]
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
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0]],[1,2,3,7,15],[0,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,128,32768]
def s6_QM : List Nat := [1,16,32,64,256,512,1024,2048,4096,8192,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,4,2,3,6,9,8,10,5]]
def s6_d_2 : List (List Nat) := [[w0,w1,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 1 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w3,w1,w5,w41],[w2,w3,w1,w40],[w0,w1,w5,w12],[w4,w3,w1,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 1) (nx := s6_x_2) (decHints s6_P 2 [36]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 4 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w6,w3,w1,w5,w12],[w2,w3,w1,w5,w12],[w4,w3,w1,w5,w12],[w3,w1,w5,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 4) (nx := s6_x_3) (decHints s6_P 13 [9299231449153]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 4 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 4) (nx := s6_x_4) (decHints s6_P 19 [244164012115366676,918846]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 7378697629483820646
def s7_R : List Nat := [0,1]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4]
def s7_QM : List Nat := [1,8]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 2 2 4 5 15 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_1 : List (List Nat) := [[w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 2 := lowSearch s7_B s7_l_1 (by decide +kernel)

def s8_T : Nat := 3377751260921868000
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (14757395258967641292,2,[2,3],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,3,1],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false),(14757395258967641292,2,[2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(0,0,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[2]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [32,64,128,512,1024,2048,8192]
def s8_QM : List Nat := [1,2,4,8,16,256,4096,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,3,4,1,7,5,6,9,10,8]]
def s8_d_3 : List (List Nat) := [[w3,w42,w1,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [3]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w3,w26,w1,w5,w12],[w43,w3,w1,w5,w12],[w3,w1,w38,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 1) (nx := s8_x_3) (decHints s8_P 7 [20260356]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 17 [1914637120338527232,18]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 7993448358971600622
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384]
def s9_QM : List Nat := [1,16,256,4096,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [2784]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 17213583384201326306
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s10_QM : List Nat := [1,4,8,16,256,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 3381691970726276846
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s11_QM : List Nat := [1,16,256,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12154274953883855020
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,128,2048,8192,32768]
def s12_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 3377962435873926896
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (17361641481138401520,6,[3,4,1,0],true) := mkSlice (w := 4) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (12297829382473034410,5,[2,3,1,4],false) := mkSlice (w := 1) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (12297641735351828480,4,[2,3,1],false) := mkSlice (w := 17) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (5787213827046133840,4,[3,4,1],true) := mkSlice (w := 4) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (281470681808895,4,[2,3,0,1],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (93823560602965,3,[1,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SliceProp true s13_R s13_T (17294086455919964160,3,[0,1,4],false) := mkSlice (w := 12) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SliceProp true s13_R s13_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_16 : SliceProp true s13_R s13_T (18374686483949813760,3,[0,1,2],false) := mkSlice (w := 24) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false),(17361641481138401520,6,[3,4,1,0],true),(18446462603027742720,6,[0,1,2,3],false),(12297829382473034410,5,[2,3,1,4],false),(4919131752989213764,4,[2,3,4],false),(12297641735351828480,4,[2,3,1],false),(6148820867675914240,4,[1,2,3],false),(5787213827046133840,4,[3,4,1],true),(9838263505978427528,4,[2,3,4],false),(281470681808895,4,[2,3,0,1],false),(18374966859414961920,4,[0,1,2,4],false),(3689348814741910323,4,[0,2,3,4],false),(93823560602965,3,[1,2,3],false),(56294136361779,3,[0,2,3],false),(17294086455919964160,3,[0,1,4],false),(17361376567555522560,3,[0,1,3],false),(18374686483949813760,3,[0,1,2],false)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(1,[(1,2,3)]),(0,[(0,1,2),(3,4,0)]),(0,[(0,0,2),(3,4,1)]),(0,[(0,0,1),(3,4,2)]),(1,[(0,0,2),(1,2,3)]),(0,[(0,0,1)]),(2,[(0,1,2),(1,0,1)]),(1,[(1,2,3),(2,0,2)]),(5,[(2,1,2),(3,3,0)]),(4,[(2,0,2)]),(0,[(2,1,2)]),(0,[(0,1,2),(3,4,1)]),(0,[(0,1,3),(3,4,0)]),(0,[(0,0,3),(3,4,1)]),(1,[(0,1,2),(1,2,3)]),(1,[(2,1,2),(1,2,3)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(5,[(2,0,2),(3,3,1)]),(2,[(3,1,2),(1,0,1)]),(0,[(2,1,3)]),(0,[(2,1,3),(2,0,2)]),(2,[(0,1,3),(1,0,1)]),(0,[(2,1,2),(0,4,0)]),(0,[(0,2,3),(3,4,0)]),(0,[(0,0,3),(3,4,2)]),(5,[(0,1,2)]),(0,[(0,1,2)]),(0,[(0,1,3)]),(0,[(0,1,3),(2,0,2)]),(1,[(0,0,2)]),(2,[(0,1,3)]),(4,[(0,1,2)]),(0,[(2,1,3),(0,0,2)]),(4,[(0,0,2)]),(1,[(2,0,2)]),(2,[(3,1,3),(3,4,2)]),(2,[(3,1,3),(1,0,1)]),(1,[(2,0,2),(3,4,1)]),(2,[(3,1,3)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(4,[(2,1,2),(3,3,0)]),(4,[(2,1,2)]),(5,[(2,0,2)]),(0,[(0,0,3)]),(5,[(2,1,2)]),(1,[(2,1,2)]),(2,[(0,1,2)]),(1,[(2,1,2),(3,4,0)]),(0,[(0,2,3),(3,4,1)]),(0,[(2,1,2),(0,1,3)]),(0,[(0,0,1),(0,4,2)]),(0,[(0,0,1),(1,4,2)]),(1,[(0,1,2)]),(1,[(0,0,2),(1,4,3)]),(0,[(2,1,2),(0,0,1)]),(2,[(3,1,2),(3,4,3)]),(2,[(3,1,2)]),(0,[(0,0,2),(0,1,3)]),(0,[(2,0,2),(3,4,1)]),(0,[(2,0,2),(3,4,3)]),(4,[(2,0,2),(3,3,1)]),(8,[(0,0,2)]),(2,[(0,2,3)]),(1,[(0,0,1)]),(1,[(0,1,2),(1,4,3)]),(0,[(0,0,3),(1,4,2)]),(8,[(2,1,2),(3,3,0)]),(0,[(2,1,2),(3,4,0)]),(0,[(0,1,3),(1,4,2)]),(0,[(0,1,3),(3,4,2)]),(0,[(3,2,3),(3,4,1)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[4,5,6,7,9,10,11,13,14,15,21,22,23,25,26,27,29],[0,1,2,3,8,12,16,17,18,19,20,24,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,32,64,128,512,1024,2048,8192,16384,32768,2097152,4194304,8388608,33554432,67108864,134217728,536870912]
def s13_QM : List Nat := [1,2,4,8,256,4096,65536,131072,262144,524288,1048576,16777216,268435456,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 90 90 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[4,9,1,5,13,2,11,14,3,12,10,0,7,6,26,8],[15,16,51,17,25,47,24,21,52,53,90,54,39,48,56,95],[23,33,107,49,31,93,103,112,42,193,204,71,92,105,64,99],[101,119,19,20,30,55,91,96,97,104,108,113,114,115,118,78],[98,116,32,131,145,151,158,172,203,82,81,68,45,94,102,106],[111,117,127,128,134,148,150,167,211,65,100,60,122,123,125,126],[140,141,143,157,160,163,166,168,174,177,178,180,182,186,187,188],[189,197,201,72,212,218,220,223,44,59,109,110,36,120,121,129],[130,132,133,135,136,138,139,142,144,146,149,152,154,156,161,162],[169,175,179,190,191,194,195,206,209,80,83,34,27,43,124,137],[147,164,165,170,173,176,181,184,185,196,66,208,210,213,216,221],[222,232,153,155,159,192,199,200,202,205,207,215,217,219,224,225],[226,229,230,231,234,235,73,75,88,22,35,38,40,50,171,183],[198,214,74,227,228,233,236,237,243,245,263,264,265,275,277,287],[290,294,299,311,322,323,29,61,63,70,238,246,247,248,254,255],[259,260,261,262,267,269,270,271,272,273,274,278,84,284,285,288],[289,293,295,297,300,301,306,308,309,312,313]]
def s13_d_2 : List (List Nat) := [[w44,w45,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 1 = s13_d_2.length := rfl
def s13_d_3_0 : List (List Nat) := [[w42,w47,w46,w12],[w47,w46,w12,w40],[w44,w47,w46,w12],[w44,w48,w46,w49],[w50,w46,w40,w49],[w44,w51,w46,w12],[w51,w46,w12,w40],[w52,w42,w12,w49],[w53,w46,w54,w12],[w55,w53,w46,w12],[w53,w56,w5,w12],[w57,w46,w5,w12],[w58,w51,w46,w12],[w55,w46,w59,w12],[w51,w55,w46,w12],[w60,w55,w46,w12],[w61,w62,w5,w12],[w63,w62,w46,w12],[w64,w46,w59,w12],[w65,w56,w5,w49],[w66,w46,w5,w12],[w44,w48,w46,w59],[w44,w67,w46,w68],[w44,w69,w46,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_0 : LevelN true s13_T 3 s13_d_3_0 := levelStep_fast (nl := 1) (nx := s13_x_2) (decHints s13_P 1 [251]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3_1 : List (List Nat) := [[w44,w70,w71,w46],[w44,w1,w72,w59],[w45,w46,w5,w12],[w69,w46,w59,w40],[w64,w69,w46,w59],[w44,w45,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_1 : LevelN true s13_T 3 s13_d_3_1 := levelStep_fast (nl := 1) (nx := s13_x_2) (decHints s13_P 2 [3835]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3 : List (List Nat) := (s13_d_3_0 ++ s13_d_3_1)
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := (LevelN_append s13_l_3_0 s13_l_3_1)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 30 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w44,w73,w46,w12,w49],[w44,w26,w46,w74,w49],[w44,w75,w26,w46,w49],[w75,w42,w46,w12,w49],[w75,w46,w5,w12,w76],[w75,w47,w46,w5,w12],[w47,w46,w5,w12],[w75,w77,w46,w5,w49],[w78,w75,w46,w5,w49],[w44,w75,w46,w12,w49],[w48,w46,w5,w12,w49],[w44,w67,w46,w12,w49],[w50,w46,w5,w12,w49],[w44,w79,w46,w12,w49],[w80,w26,w46,w12,w49],[w44,w26,w77,w46,w49],[w78,w44,w26,w46,w49],[w44,w42,w46,w12,w49],[w81,w46,w5,w12,w49],[w82,w46,w5,w12,w49],[w83,w11,w5,w12,w84],[w85,w83,w11,w5,w12],[w19,w86,w46,w12,w49],[w19,w46,w38,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 28 [15256502004441135536,13459459513635832283,43712184460638921]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w19,w46,w59,w12],[w87,w46,w5,w12,w49],[w88,w46,w5,w12,w49],[w11,w46,w5,w89,w49],[w90,w11,w46,w5,w49],[w44,w11,w46,w59,w12],[w91,w1,w46,w5,w12],[w92,w1,w46,w5,w12],[w51,w42,w46,w5,w12],[w51,w46,w5,w12],[w93,w42,w46,w5,w12],[w42,w46,w38,w12,w49],[w42,w46,w59,w12,w49],[w42,w46,w59,w12],[w85,w42,w46,w12],[w73,w42,w46,w12,w49],[w51,w42,w46,w12,w49],[w51,w42,w46,w12],[w93,w42,w46,w12],[w94,w42,w46,w12,w49],[w42,w46,w95,w12,w49],[w60,w42,w46,w12,w49],[w96,w46,w5,w12,w49],[w53,w46,w5,w97,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 42 [14759344070015555908,11212691468088736660,15688766153805117369,13382366804912957885,4093233195447]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_2 : List (List Nat) := [[w96,w53,w46,w5,w12],[w96,w46,w5,w12],[w98,w53,w46,w5,w12],[w53,w46,w38,w5,w12],[w53,w46,w5,w12,w40],[w44,w53,w46,w5,w12],[w39,w53,w46,w5,w12],[w44,w99,w46,w59,w12],[w58,w46,w5,w12],[w55,w1,w46,w12,w49],[w100,w46,w5,w12,w49],[w101,w46,w5,w12,w49],[w102,w46,w59,w12],[w60,w102,w46,w5,w12],[w55,w103,w46,w12,w49],[w98,w46,w54,w12,w49],[w98,w55,w46,w12,w49],[w55,w46,w5,w12,w49],[w55,w46,w12,w49],[w98,w46,w59,w5,w12],[w60,w98,w46,w5,w12],[w104,w46,w5,w12,w49],[w44,w103,w46,w59,w12],[w103,w46,w5,w12,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_2 : LevelN true s13_T 4 s13_d_4_2 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 49 [14541363781930561769,4273013990847738352,13708846469443952443,13046818048864915209,3260214625085199577,836770003536841]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_3 : List (List Nat) := [[w103,w46,w105,w5,w12],[w106,w46,w5,w12,w49],[w107,w46,w5,w12,w49],[w67,w62,w46,w5,w12],[w44,w62,w46,w12,w49],[w62,w46,w59,w12],[w62,w46,w5,w95,w12],[w64,w46,w5,w12,w49],[w65,w46,w5,w40,w49],[w39,w65,w46,w5,w49],[w65,w46,w59,w5,w12],[w108,w46,w5,w12,w49],[w44,w109,w46,w59,w12],[w70,w109,w46,w5,w12],[w63,w109,w46,w5,w12],[w44,w1,w86,w77,w49],[w1,w77,w5,w12,w110],[w80,w1,w46,w59,w12],[w44,w1,w77,w46,w59],[w111,w1,w46,w5,w12],[w78,w44,w1,w46,w59],[w1,w46,w5,w112,w12],[w113,w46,w38,w5,w12],[w44,w114,w46,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_3 : LevelN true s13_T 4 s13_d_4_3 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 22 [560620104188923963,8948739595086807037,312460]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_4 : List (List Nat) := [[w44,w115,w46,w59,w12],[w44,w116,w46,w59,w12],[w44,w67,w46,w59,w12],[w44,w71,w46,w59,w12],[w44,w1,w46,w59,w68],[w44,w70,w1,w46,w59],[w1,w72,w5,w12,w49],[w48,w46,w59,w5,w12],[w67,w46,w5,w12,w68],[w69,w46,w59,w5,w12],[w69,w46,w59,w5],[w70,w71,w46,w5,w12],[w1,w72,w59,w5,w12],[w117,w46,w5,w12,w49],[w3,w42,w47,w1,w12],[w44,w3,w47,w1,w12],[w44,w48,w3,w1,w49],[w44,w26,w118,w12,w49],[w44,w3,w51,w1,w12],[w44,w26,w119,w12,w49],[w44,w1,w118,w59,w12],[w19,w3,w46,w59,w12],[w120,w3,w121,w5,w12],[w91,w7,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_4 : LevelN true s13_T 4 s13_d_4_4 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 33 [1086774733768211532,18143051205671915760,17735172912293411153,5719839503476465408,345301487956463857]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_5 : List (List Nat) := [[w92,w7,w1,w5,w12],[w3,w55,w1,w53,w12],[w102,w99,w3,w59,w12],[w44,w3,w1,w122,w12],[w58,w3,w51,w1,w12],[w55,w1,w123,w12,w49],[w44,w1,w123,w59,w12],[w124,w55,w1,w12,w49],[w3,w55,w1,w59,w12],[w7,w55,w1,w12,w49],[w3,w51,w55,w1,w12],[w60,w3,w55,w1,w12],[w63,w3,w62,w1,w12],[w64,w3,w1,w59,w12],[w66,w3,w1,w5,w12],[w44,w125,w3,w1,w12],[w44,w1,w119,w59,w12],[w44,w1,w126,w59,w12],[w44,w48,w3,w1,w59],[w44,w3,w67,w1,w68],[w44,w127,w1,w59,w12],[w44,w3,w1,w69,w59],[w44,w70,w71,w3,w1],[w44,w7,w1,w59,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_5 : LevelN true s13_T 4 s13_d_4_5 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 17 [16058072421444558669,17788309365225150402,17788160]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_6 : List (List Nat) := [[w44,w70,w7,w1,w59],[w45,w3,w1,w5,w12],[w64,w3,w1,w69,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_6 : LevelN true s13_T 4 s13_d_4_6 := levelStep_fast (nl := 30) (nx := s13_x_3) (decHints s13_P 4 [13143721487]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4 : List (List Nat) := ((s13_d_4_0 ++ (s13_d_4_1 ++ s13_d_4_2)) ++ ((s13_d_4_3 ++ s13_d_4_4) ++ (s13_d_4_5 ++ s13_d_4_6)))
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append (LevelN_append s13_l_4_0 (LevelN_append s13_l_4_1 s13_l_4_2)) (LevelN_append (LevelN_append s13_l_4_3 s13_l_4_4) (LevelN_append s13_l_4_5 s13_l_4_6)))
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 147 = s13_d_4.length := by decide +kernel
def s13_d_5_0 : List (List Nat) := [[w1,w46,w5,w12,w74,w49],[w75,w1,w46,w5,w12,w49],[w44,w26,w1,w46,w12,w49],[w73,w46,w5,w12,w49],[w26,w46,w5,w12,w74,w49],[w75,w26,w46,w5,w12,w49],[w75,w46,w5,w12,w49],[w67,w46,w5,w12,w49],[w79,w46,w5,w12,w49],[w26,w77,w46,w5,w12,w49],[w78,w26,w46,w5,w12,w49],[w44,w26,w46,w12,w49],[w128,w46,w5,w12,w49],[w129,w46,w5,w12,w49],[w43,w46,w5,w95,w12,w49],[w60,w43,w46,w5,w12,w49],[w19,w1,w46,w5,w12,w49],[w85,w11,w1,w46,w5,w12],[w83,w11,w46,w5,w12,w49],[w83,w11,w5,w12,w49],[w19,w11,w46,w5,w12,w49],[w19,w46,w5,w12,w49],[w130,w46,w5,w12,w49],[w131,w46,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 147) (nx := s13_x_4) (decHints s13_P 211 [7039133102440972726,13599015820257792223,13842659785961818959,48619311944816197,5836063517985339750,13472030908417380027,6745431034279455190,3600909493486339529,6671460234205448550,6656798394301665718,2016220684696375540,3295611613121215262,14627859817081865247,18273872262698340126,17580241574197760480,16159412101335900304,1870230930157995248,12686582754926683851,10524338713483234492,13963852413955088630,2059939458715863441,1872329]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w11,w86,w46,w5,w12,w49],[w78,w11,w46,w5,w12,w49],[w11,w46,w38,w5,w12,w49],[w44,w11,w46,w5,w12,w49],[w11,w46,w59,w5,w12],[w85,w11,w46,w5,w12],[w1,w46,w132,w5,w12,w49],[w1,w46,w5,w12,w133],[w85,w13,w1,w46,w5,w12],[w42,w46,w5,w12,w49],[w42,w46,w12,w49],[w53,w46,w5,w12,w49],[w53,w46,w5,w12],[w99,w46,w38,w5,w12,w49],[w44,w99,w46,w5,w12,w49],[w99,w46,w59,w5,w12,w49],[w99,w46,w59,w5,w12],[w85,w99,w46,w5,w12],[w99,w46,w5,w95,w12,w49],[w60,w99,w46,w5,w12,w49],[w102,w1,w46,w5,w12,w49],[w1,w46,w5,w12,w134,w49],[w98,w1,w46,w5,w12,w49],[w102,w103,w46,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 147) (nx := s13_x_4) (decHints s13_P 224 [12857549294819613174,7925133581995753920,1224047694618693108,2025614652209843124,13491601181624311620,7549886977033417327,11514353287318247052,8008236947297672706,13527543049192988819,13267494257862767663,6123426321080983051,9081314468720916495,10734611757939669279,13891793683285413318,11887610697415254160,7130852231981341519,3401051205646089295,17944891176692530102,10932410146802669890,4931999833494630959,12738730319965617019,868274489383445747,13267528892483840811,6958610852537941171,4878443151691674057,211886909127602179,9680432]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_2 : List (List Nat) := [[w102,w46,w5,w12,w49],[w103,w46,w5,w12,w134,w49],[w98,w103,w46,w5,w12,w49],[w98,w46,w5,w12,w49],[w103,w46,w38,w5,w12,w49],[w44,w103,w46,w5,w12,w49],[w103,w46,w59,w5,w12],[w60,w103,w46,w5,w12],[w62,w46,w5,w12,w49],[w65,w46,w5,w12,w49],[w109,w46,w38,w5,w12,w49],[w44,w109,w46,w5,w12,w49],[w109,w46,w59,w5,w12],[w109,w46,w5,w95,w12],[w1,w135,w46,w5,w12,w49],[w1,w46,w5,w12,w89,w49],[w136,w1,w46,w5,w12,w49],[w90,w1,w46,w5,w12,w49],[w1,w86,w77,w5,w12,w49],[w44,w1,w86,w46,w12,w49],[w78,w1,w77,w5,w12,w49],[w80,w1,w46,w5,w12,w49],[w1,w77,w46,w38,w5,w49],[w44,w1,w77,w46,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_2 : LevelN true s13_T 5 s13_d_5_2 := levelStep_fast (nl := 147) (nx := s13_x_4) (decHints s13_P 216 [13851934434013883179,2277066263296257801,13851344712756074955,17488243725401523705,7360562390720020385,926331601444597952,7615851716172509231,10589602742579837471,17992436597554975531,11038213368479678594,10604626123197288672,18027660866233473551,17802480877572681574,14713143211578560434,17296461420088717317,11741052577330208646,3734323222792466233,13905358591337862809,3430950653342487011,820563807997367964,1946740360256534047,9240875278424667192,17104688079476502411,287719296547161951]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_3 : List (List Nat) := [[w1,w77,w46,w59,w5,w12],[w1,w46,w137,w5,w12,w49],[w78,w1,w46,w5,w12,w110],[w1,w46,w5,w12,w110],[w78,w1,w46,w38,w5,w49],[w78,w44,w1,w46,w5,w49],[w78,w1,w46,w59,w5,w12],[w73,w46,w38,w5,w12,w49],[w138,w46,w38,w5,w12,w49],[w139,w1,w46,w5,w12,w49],[w44,w1,w46,w38,w12,w49],[w44,w115,w46,w5,w12,w49],[w44,w116,w46,w5,w12,w49],[w116,w46,w5,w12,w49],[w1,w140,w46,w5,w12,w49],[w44,w1,w46,w59,w12,w49],[w44,w1,w46,w59,w12],[w1,w46,w5,w12,w68,w49],[w70,w1,w46,w5,w12,w49],[w67,w46,w59,w5,w12],[w71,w46,w59,w5,w12],[w141,w1,w46,w59,w5,w12],[w1,w46,w59,w5,w12,w68],[w70,w1,w46,w59,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_3 : LevelN true s13_T 5 s13_d_5_3 := levelStep_fast (nl := 147) (nx := s13_x_4) (decHints s13_P 161 [4638777391990682292,5243379140684368067,9237928420815378828,8882399469576864240,12911661508597842239,8966579671165290236,1870739868483845487,15217864125110552534,12912733980405502709,4580432216785678817,3886717073700623344,7346526810918914687,13747715023766665977,3117610011538606487,6849583742129858843,1109003967607203579,12991300768037032951,13005043016904432119,40253144881]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_4 : List (List Nat) := [[w63,w1,w46,w5,w12,w49],[w142,w46,w5,w12,w49],[w1,w46,w105,w5,w12,w49],[w1,w143,w5,w12,w74,w49],[w75,w1,w143,w5,w12,w49],[w44,w26,w1,w143,w12,w49],[w11,w143,w5,w12,w49],[w44,w3,w73,w1,w12,w49],[w44,w3,w26,w1,w74,w49],[w3,w1,w5,w12,w144],[w44,w75,w3,w26,w1,w49],[w75,w3,w42,w1,w12,w49],[w75,w3,w1,w5,w12,w76],[w75,w3,w47,w1,w5,w12],[w3,w47,w1,w5,w12],[w44,w75,w3,w1,w12,w49],[w48,w3,w1,w5,w12,w49],[w99,w3,w67,w5,w12,w49],[w44,w3,w67,w1,w12,w49],[w3,w50,w1,w5,w12,w49],[w99,w79,w3,w5,w12,w49],[w44,w79,w3,w1,w12,w49],[w26,w118,w5,w12,w49],[w44,w3,w26,w11,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_4 : LevelN true s13_T 5 s13_d_5_4 := levelStep_fast (nl := 147) (nx := s13_x_4) (decHints s13_P 93 [51781046092383072,123360007464010902,4613457928770110222,12814740566782750923,18074390002446157822,18073985003700178119,18383445966003874675,17452008754515758039,17888093211207646454,14361758528720]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_5 : List (List Nat) := [[w44,w99,w3,w26,w12,w49],[w44,w3,w42,w1,w12,w49],[w44,w3,w26,w115,w12,w49],[w44,w3,w26,w116,w12,w49],[w3,w1,w5,w12,w145],[w81,w3,w1,w5,w12,w49],[w82,w3,w1,w5,w12,w49],[w43,w3,w142,w5,w12,w49],[w19,w1,w118,w5,w12,w49],[w85,w11,w1,w118,w5,w12],[w1,w118,w38,w5,w12,w49],[w44,w1,w118,w5,w12,w49],[w1,w118,w59,w5,w12],[w146,w11,w5,w12,w49],[w3,w11,w5,w12,w133],[w19,w3,w1,w38,w12,w49],[w19,w3,w1,w59,w12],[w87,w3,w1,w5,w12,w49],[w3,w88,w1,w5,w12,w49],[w120,w3,w11,w5,w12,w49],[w120,w3,w5,w12,w49],[w11,w123,w5,w12,w49],[w102,w3,w11,w5,w12,w49],[w3,w62,w11,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_5 : LevelN true s13_T 5 s13_d_5_5 := levelStep_fast (nl := 147) (nx := s13_x_4) (decHints s13_P 80 [1664829166886616235,7480562492403411745,16441301246871909044,27239267767124976,2688665519415944820,1301296080754112498,8577095252387636751,309425314381956683]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_6 : List (List Nat) := [[w44,w3,w11,w1,w59,w12],[w146,w1,w5,w12,w133],[w146,w1,w59,w5,w12],[w3,w1,w147,w5,w12],[w99,w3,w5,w12,w133],[w91,w3,w1,w5,w12],[w3,w1,w5,w148,w12],[w92,w3,w1,w5,w12],[w3,w51,w42,w1,w5,w12],[w3,w51,w1,w5,w12],[w93,w3,w42,w1,w5,w12],[w3,w42,w1,w38,w12,w49],[w3,w42,w1,w59,w12,w49],[w3,w42,w1,w59,w12],[w85,w3,w42,w1,w12],[w3,w73,w42,w1,w12,w49],[w3,w51,w42,w1,w12,w49],[w3,w51,w42,w1,w12],[w93,w3,w42,w1,w12],[w94,w3,w42,w1,w12,w49],[w3,w42,w1,w95,w12,w49],[w60,w3,w42,w1,w12,w49],[w96,w3,w1,w5,w12,w49],[w96,w3,w1,w53,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_6 : LevelN true s13_T 5 s13_d_5_6 := levelStep_fast (nl := 147) (nx := s13_x_4) (decHints s13_P 134 [3984179780898283483,1256913952016921643,17372486882531262695,17369949817651683108,1366829352753397556,14615220487021958069,4825337839211215647,4274170820067818325,1075018335855555109,5693880010442488731,8899385232234729332,16950401093009664891,13136784175219293051,181543798503356851,441391439]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_7 : List (List Nat) := [[w96,w3,w1,w5,w12],[w98,w3,w1,w53,w5,w12],[w3,w1,w53,w38,w5,w12],[w44,w3,w1,w53,w5,w12],[w102,w99,w3,w5,w12,w49],[w99,w3,w103,w59,w5,w12],[w60,w99,w3,w103,w5,w12],[w44,w99,w3,w1,w59,w12],[w3,w1,w5,w122,w12],[w99,w3,w67,w59,w5,w12],[w58,w3,w1,w5,w12],[w102,w1,w123,w5,w12,w49],[w1,w123,w5,w12,w134,w49],[w98,w1,w123,w5,w12,w49],[w1,w123,w38,w5,w12,w49],[w44,w1,w123,w5,w12,w49],[w1,w123,w59,w5,w12],[w100,w3,w1,w5,w12,w49],[w3,w1,w101,w5,w12,w49],[w102,w3,w1,w59,w12],[w60,w102,w3,w1,w5,w12],[w3,w55,w103,w1,w12,w49],[w98,w3,w1,w54,w12,w49],[w98,w3,w55,w1,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_7 : LevelN true s13_T 5 s13_d_5_7 := levelStep_fast (nl := 147) (nx := s13_x_4) (decHints s13_P 102 [18073987346637470481,10664461448974249937,14015108773350104923,13061633381915922687,4604356341045877589,16497727434556421049,17294695389062839099,12914060965829447669,1059331031686864706,5293737794159835679,11597817146735434527,12532361009615663247,24176906413951]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_8 : List (List Nat) := [[w3,w55,w1,w5,w12,w49],[w3,w55,w1,w12,w49],[w98,w3,w1,w59,w5,w12],[w60,w98,w3,w1,w5,w12],[w3,w1,w104,w5,w12,w49],[w44,w3,w103,w1,w59,w12],[w3,w103,w1,w5,w12,w68],[w3,w103,w1,w105,w5,w12],[w3,w106,w1,w5,w12,w49],[w107,w3,w1,w5,w12,w49],[w3,w67,w62,w1,w5,w12],[w44,w3,w62,w1,w12,w49],[w3,w62,w1,w59,w12],[w3,w62,w1,w5,w95,w12],[w64,w3,w1,w5,w12,w49],[w3,w65,w1,w59,w5,w12],[w108,w3,w1,w5,w12,w49],[w44,w109,w3,w1,w59,w12],[w70,w109,w3,w1,w5,w12],[w63,w109,w3,w1,w5,w12],[w1,w149,w38,w5,w12,w49],[w3,w1,w5,w150,w12],[w3,w1,w113,w38,w5,w12],[w44,w3,w1,w114,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_8 : LevelN true s13_T 5 s13_d_5_8 := levelStep_fast (nl := 147) (nx := s13_x_4) (decHints s13_P 93 [6869952879164070015,12967359624743954674,4548996258060037099,13366596783211053818,1384286441201727246,1299903374072758319,17625733259570116207,14048895549711751617,17492258301661960183,8446779480067370947,1661382338996029023,17375018021095]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_9 : List (List Nat) := [[w44,w3,w1,w115,w59,w12],[w44,w1,w119,w5,w12,w49],[w44,w3,w116,w1,w59,w12],[w44,w151,w3,w1,w12,w49],[w44,w3,w1,w59,w152,w12],[w44,w3,w1,w153,w59,w12],[w44,w3,w67,w1,w59,w12],[w44,w3,w1,w59,w154,w12],[w44,w151,w3,w1,w59,w12],[w44,w71,w3,w1,w59,w12],[w44,w3,w1,w59,w68],[w44,w70,w3,w1,w59,w12],[w44,w70,w3,w1,w59],[w3,w1,w5,w155,w12,w49],[w3,w156,w5,w12,w49],[w3,w1,w5,w95,w68],[w63,w3,w1,w59,w12],[w3,w1,w105,w59,w12],[w1,w126,w59,w5,w12],[w48,w3,w1,w59,w5,w12],[w3,w67,w1,w5,w12,w68],[w127,w1,w59,w5,w12],[w3,w1,w59,w5,w155,w12],[w3,w1,w59,w5,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_9 : LevelN true s13_T 5 s13_d_5_9 := levelStep_fast (nl := 147) (nx := s13_x_4) (decHints s13_P 142 [10329285568013255231,6581362647968772533,11489877936840352759,17704133436511054073,7490963412707702723,13154864608472670839,8484235782112262005,6175112344156214775,11633266511486153830,3536823419508703714,2416743459418666027,17430613221319821887,6577950030009185448,6587400342358416179,4065381769640340]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_10 : List (List Nat) := [[w3,w1,w69,w59,w5,w12],[w3,w1,w69,w59,w5],[w70,w71,w3,w1,w5,w12],[w3,w1,w153,w5,w68],[w158,w1,w59,w5,w12],[w3,w156,w59,w5,w12],[w159,w3,w59,w5,w12],[w3,w1,w160,w5,w12,w49],[w117,w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_10 : LevelN true s13_T 5 s13_d_5_10 := levelStep_fast (nl := 147) (nx := s13_x_4) (decHints s13_P 59 [17624995432671161183,12174269630125152742,1700467846762430015,6849473316207925060,8867151040428062142,3347780324292254587,47089]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_d_5 : List (List Nat) := (((s13_d_5_0 ++ s13_d_5_1) ++ (s13_d_5_2 ++ (s13_d_5_3 ++ s13_d_5_4))) ++ ((s13_d_5_5 ++ (s13_d_5_6 ++ s13_d_5_7)) ++ (s13_d_5_8 ++ (s13_d_5_9 ++ s13_d_5_10))))
set_option maxRecDepth 16384 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append (LevelN_append (LevelN_append s13_l_5_0 s13_l_5_1) (LevelN_append s13_l_5_2 (LevelN_append s13_l_5_3 s13_l_5_4))) (LevelN_append (LevelN_append s13_l_5_5 (LevelN_append s13_l_5_6 s13_l_5_7)) (LevelN_append s13_l_5_8 (LevelN_append s13_l_5_9 s13_l_5_10))))
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 249 = s13_d_5.length := by decide +kernel
def s13_d_6_0 : List (List Nat) := [[w26,w1,w46,w5,w12,w49],[w26,w46,w5,w12,w49],[w43,w46,w5,w12,w49],[w11,w1,w46,w5,w12,w49],[w11,w46,w5,w12,w49],[w13,w1,w46,w5,w12,w49],[w99,w46,w5,w12,w49],[w103,w1,w46,w5,w12,w49],[w103,w46,w5,w12,w49],[w109,w46,w5,w12,w49],[w1,w86,w46,w5,w12,w49],[w1,w77,w46,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 249) (nx := s13_x_5) (decHints s13_P 416 [13650329107152613403,434049814529852214,63534953489171974,15955361527305520654,17315498000072635492,10055160876945654001,4735738081627609949,12682331026979314780,13538027385682603528,13308621477251690936,6945343712943591864,3891182584372528880,436292871201882179,12421050866047894534,5532124607429277387,17324235816925400902,7060718491380236320,2036872901913801931,1953267839938880540,238486332129673807,792966962943647840,15465933728428256,2287270261515673708,13498682606421670839,5695941256576241420,10516382000850579511,6944658242605057270,3113169604742078560,14729672697472408931,3472522028327594831,11296417661030772784,652861680593258287,3318677034417315851,17802625955188966767,4183613410312130548,49551693628092446,16724964944253946040,2177630152156972528,10052870788039056264,792827097527353827,10020231123419811200,17429925169030344799,6886839702573344805,14894579]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := [[w78,w1,w46,w5,w12,w49],[w1,w46,w38,w5,w12,w49],[w44,w1,w46,w5,w12,w49],[w1,w46,w59,w5,w12,w49],[w1,w46,w59,w5,w12],[w85,w1,w46,w5,w12],[w1,w46,w5,w95,w12,w49],[w60,w1,w46,w5,w12,w49],[w26,w1,w143,w5,w12,w49],[w1,w143,w5,w12,w49],[w3,w73,w1,w5,w12,w49],[w3,w26,w1,w5,w12,w74,w49],[w3,w1,w5,w12,w74,w49],[w161,w3,w1,w5,w12,w49],[w75,w3,w26,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 249) (nx := s13_x_5) (decHints s13_P 464 [10020346452020955904,17501982810312913247,148353940700197734,13977817607983530782,12418102143822478383,2261080485059293280,17886600099633546487,3754625001395531666,7545976596932008771,1582557241612831087,3754625001395482504,10055233445104917315,13272095969375286815,10023635911320745464,7145958666946883467,4922232855821946329,4051052870025598195,17920697046037558334,4675216020425860066,1953307975742278511,6122560659628788619,3773789659964153652,10076510351624387631,10060533314798455579,10023635681792930531,9291965272614075531,15290479091690026979,3703353113198774638,4547302157501206324,16160676757167620530,17415899388830807616,8427410569227940675,1949553087148003124,9652995167343018011,12803735633431380790,13297076456027108865,12102491728740661376,13310925273308005552,9691946386998802609,16621771654019724811,13036983129381627858,2778059210094498810,828871994475980272,2353025390330571368,9947067642377041696,6492686146910337550,191203587812956686,1037174645839503106,3695]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := [[w75,w3,w1,w5,w12,w49],[w3,w67,w1,w5,w12,w49],[w79,w3,w1,w5,w12,w49],[w3,w26,w11,w5,w12,w49],[w99,w3,w26,w5,w12,w49],[w44,w3,w26,w1,w12,w49],[w3,w1,w5,w12,w162,w49],[w3,w1,w128,w5,w12,w49],[w3,w1,w129,w5,w12,w49],[w43,w3,w11,w5,w12,w49],[w43,w3,w1,w5,w95,w12,w49],[w60,w43,w3,w1,w5,w12,w49],[w11,w1,w118,w5,w12,w49],[w1,w118,w5,w12,w49],[w13,w3,w11,w5,w12,w49],[w19,w3,w11,w1,w5,w12,w49],[w19,w3,w1,w5,w12,w49],[w3,w130,w1,w5,w12,w49],[w131,w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := levelStep_fast (nl := 249) (nx := s13_x_5) (decHints s13_P 512 [17450797782650292235,13254345877816213603,7389718478372849649,9274123009881214683,1830393743773076353,1108199415045804385,12817805424103313773,1878038438026983552,14264194492768788095,5467916667428224353,5431481221114144758,2478218576901874274,508355579739811846,2163052392816312546,13668846925942427562,9151477165183783421,6709722410437177890,16643720840700558223,16147653577584658239,11531549862097780913,8260299296629498336,1538637464043495431,1011070763681390336,1536009485357679106,52917819467046571,1009973057290287115,941252936738656801,12700162358511672463,7713182576938058932,1796937591097741584,7511829012586835221,5434801331743230527,2951066533212736352,5404459513137335176,9440392749850604720,17547137401677889438,46368876218671959,460369095888501259,16574645045362829120,2309891591609256768,9030267143934267650,13082757608288249469,14310199982405716810,15859601056533157484,830926306454607377,1226475095650821457,198488332010786633]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := [[w3,w11,w5,w12,w163,w49],[w3,w11,w103,w5,w12,w49],[w109,w3,w11,w5,w12,w49],[w3,w11,w1,w38,w5,w12,w49],[w44,w3,w11,w1,w5,w12,w49],[w3,w11,w1,w59,w5,w12],[w85,w3,w11,w1,w5,w12],[w3,w1,w164,w5,w12,w49],[w3,w1,w59,w5,w12,w163,w49],[w3,w1,w59,w5,w12,w163],[w85,w3,w1,w5,w12,w163],[w3,w1,w5,w12,w165,w49],[w13,w146,w1,w5,w12,w49],[w146,w1,w5,w12,w49],[w3,w1,w132,w5,w12,w49],[w166,w3,w1,w5,w12,w49],[w13,w3,w1,w5,w12,w167],[w13,w3,w1,w5,w12,w133],[w3,w1,w5,w12,w133,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelN true s13_T 6 s13_d_6_3 := levelStep_fast (nl := 249) (nx := s13_x_5) (decHints s13_P 475 [8576956989298630731,7534351423243486218,7373905561195515467,300663928628340351,237290005299397646,13492551673898751518,15807714896325796081,15416644379853750026,3581535260425501071,1459481027613049055,16463829346138776132,10352443669910866608,10318507887034707033,15547111127172197170,13452862004296362486,12683182683287368627,2369017511911361408,6557266872911598250,3653311532073570667,8480684328013755508,6293419249755124238,16661966991493118827,13261694039480562608,7719466651011514496,11579282519583189778,1025307819918507851,9832566352513765194,5405639291848144907,12281369186693483583,15280135533435264823,12283398822717077515,12255798016276373506,1589964942960823159,8190471301435627298,12080521938977307179,8405593110686731943,7656393877904166826,12278593855991292815,1842395250527859878,2788310240849106612,1015203345248381809]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4 : List (List Nat) := [[w3,w1,w5,w12,w133],[w13,w99,w3,w5,w12,w49],[w13,w3,w1,w59,w5,w12],[w85,w13,w3,w1,w5,w12],[w3,w42,w1,w5,w12,w49],[w3,w42,w1,w12,w49],[w3,w1,w53,w5,w12,w49],[w3,w1,w53,w5,w12],[w99,w3,w103,w5,w12,w49],[w99,w3,w1,w38,w5,w12,w49],[w44,w99,w3,w1,w5,w12,w49],[w99,w3,w1,w59,w5,w12,w49],[w99,w3,w1,w59,w5,w12],[w85,w99,w3,w1,w5,w12],[w99,w3,w1,w5,w95,w12,w49],[w60,w99,w3,w1,w5,w12,w49],[w103,w1,w123,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelN true s13_T 6 s13_d_6_4 := levelStep_fast (nl := 249) (nx := s13_x_5) (decHints s13_P 441 [1123531837855299782,10117162398005570196,8170690462796626166,2297081462704248746,337852954858056609,1013221315523381152,3117539821518024714,17385037014163866651,4932693817409283273,5140667594649810295,8842583858942800564,8338257063619651362,161569037527070731,17379124849374789664,11465603167242024409,2013319984441327038,8024866647396047835,4598735669573967363,18356315774428057078,12952174467309621005,9272915133159177918,17447277030505580555,4372168464577658909,18303806591456787473,16073379993926365450,18074844556108239361,16502893306445868411,10087235361982164992,2308925781308276906,513247625771348578,8932534852325653943,17442541419596609567,18010124657572008203,13236491807244369019,8924429648731839989,8882255141603959419,15815406004682968955,5886164285460345979,12949321569928166204,12912580735075075011,13824708413058430834,4268146856044442546,4322909681992023003,3210058309249078608,3678023964733208330,13542794610181475072,3479980751139687409,321979139]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5 : List (List Nat) := [[w1,w123,w5,w12,w49],[w102,w3,w103,w1,w5,w12,w49],[w102,w3,w1,w5,w12,w49],[w3,w103,w1,w5,w12,w134,w49],[w3,w1,w5,w12,w134,w49],[w98,w3,w103,w1,w5,w12,w49],[w98,w3,w1,w5,w12,w49],[w3,w103,w1,w38,w5,w12,w49],[w44,w3,w103,w1,w5,w12,w49],[w3,w103,w1,w59,w5,w12],[w60,w3,w103,w1,w5,w12],[w3,w62,w1,w5,w12,w49],[w3,w1,w5,w12,w168,w49],[w3,w65,w1,w5,w12,w49],[w109,w3,w1,w38,w5,w12,w49],[w44,w109,w3,w1,w5,w12,w49],[w109,w3,w1,w59,w5,w12],[w109,w3,w1,w5,w95,w12],[w3,w73,w1,w38,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_5 : LevelN true s13_T 6 s13_d_6_5 := levelStep_fast (nl := 249) (nx := s13_x_5) (decHints s13_P 477 [5405639289113938824,11421181657865717903,18155124997351669183,1244957064922408419,17371828867739726139,2364956826251799082,7358492173049765122,4247190471640348287,17424352126272336141,17892525412301148596,406747449633803036,382839054382823941,14753516887680798810,13294821126662345469,1020084965795496016,1950585996713726431,10735948217638534145,14916752949176550959,17419289025541051330,16221386506075468228,18190867646458716186,1950832415986109170,16285391247136584755,1662865158103425280,5545443653755929295,4800472922386641,4148083748456746769,789322839962218837,5917182692885051403,16082950181652201509,765330539586655265,1429522431479856398,13261694291704674255,361701537890192256,11646766065205278624,36231154766266609,16078513607933822319,8067899670993569825,2259382527194860799,2401545232008021274,5959162496453768911,12627268866935759125,1241218834800514838,8859664375407424534,1014452383850255667,14129499820132675866,6853319876272639768,16245675298565]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_6 : List (List Nat) := [[w35,w3,w1,w5,w12,w49],[w138,w3,w1,w38,w5,w12,w49],[w44,w3,w1,w38,w12,w49],[w3,w1,w153,w38,w5,w12,w49],[w3,w1,w153,w5,w12,w49],[w169,w3,w1,w5,w12,w49],[w3,w1,w38,w5,w95,w12,w49],[w44,w3,w1,w115,w5,w12,w49],[w44,w3,w116,w1,w5,w12,w49],[w3,w116,w1,w5,w12,w49],[w170,w3,w1,w5,w12,w49],[w3,w1,w5,w12,w171,w49],[w44,w3,w1,w59,w12,w49],[w44,w3,w1,w59,w12],[w151,w3,w1,w5,w12,w49],[w3,w1,w5,w12,w68,w49],[w70,w3,w1,w5,w12,w49],[w3,w1,w59,w5,w95,w12],[w60,w3,w1,w59,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_6 : LevelN true s13_T 6 s13_d_6_6 := levelStep_fast (nl := 249) (nx := s13_x_5) (decHints s13_P 499 [2496789355508434443,2440693773887471655,13735810916961160815,2481631760868176122,2876886527790490123,13349081293329364658,7715018418018585472,12789958056984253873,6135910495201310848,5915222025073934610,17960239822457741650,12253115269980746449,2878623502585508319,16105072428094373071,9016886666863797840,4929940441128829472,11633184870079400875,13261856948833326097,1327190885074540928,12746712028654413163,18315976224325464614,15924658047241886465,6582973456201462959,8079206453223301739,7142137043781220123,3387254136776619381,1946102252737524159,14982614076749885471,8617914078597422591,2159409079821988271,819910634386874323,17518433717790773515,1564514570190869858,6865092995402019174,12108913559660203511,17339034504919673416,1878413521019427660,803229676714672607,6175039500008688520,10305346616123924757,16553489896281011645,12914425386182751920,1303037019982867250,1300996316979077394,13066832247082049778,16216935678327567154,6143354462371516961,946401]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_7 : List (List Nat) := [[w3,w67,w1,w59,w5,w12],[w3,w1,w59,w5,w154,w12],[w151,w3,w1,w59,w5,w12],[w71,w3,w1,w59,w5,w12],[w3,w1,w153,w59,w5,w12],[w3,w1,w59,w5,w12,w68],[w170,w3,w1,w59,w5,w12],[w70,w3,w1,w59,w5,w12],[w172,w3,w1,w5,w12,w49],[w63,w3,w1,w5,w12,w49],[w60,w3,w1,w5,w95,w12],[w3,w142,w1,w5,w12,w49],[w3,w1,w105,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_7 : LevelN true s13_T 6 s13_d_6_7 := levelStep_fast (nl := 249) (nx := s13_x_5) (decHints s13_P 430 [10600086713355146027,17352617033831397108,17586015946440536378,14919605612733133211,6575608687680992334,6567696704601437201,4746569893091430351,4981636776271721527,1459524394853457735,11753820757482489268,7706733053240619819,18032939649560606481,4702067597574255645,2158310821914194299,1459475459789788339,1086970164325326356,10015459190566156063,3112470214765050991,16454855743510798195,5899565653991481200,8482280591934453168,1321615666783051566,17802188453487784625,1040579390470386090,13075996698397586219,15635775601537388069,6576596988823703387,18244608818211287387,1202661274002645789,6202864411038655073,7019814856626860389,435591370983781398,1307928555029860704,4846118850578477631,12618540159981123252,816683239014340281,13287883162156897365,1253746678578023264,1536014789688291878,16087969217821415670,6696958645885778256,1308050991712640783,8183970994090]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (((s13_d_6_0 ++ s13_d_6_1) ++ (s13_d_6_2 ++ s13_d_6_3)) ++ ((s13_d_6_4 ++ s13_d_6_5) ++ (s13_d_6_6 ++ s13_d_6_7)))
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append (LevelN_append (LevelN_append s13_l_6_0 s13_l_6_1) (LevelN_append s13_l_6_2 s13_l_6_3)) (LevelN_append (LevelN_append s13_l_6_4 s13_l_6_5) (LevelN_append s13_l_6_6 s13_l_6_7)))
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 133 = s13_d_6.length := by decide +kernel
def s13_d_7_0 : List (List Nat) := [[w1,w46,w5,w12,w49],[w3,w26,w1,w5,w12,w49],[w43,w3,w1,w5,w12,w49],[w3,w11,w1,w5,w12,w49],[w3,w1,w5,w12,w163,w49],[w13,w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := levelStep_fast (nl := 133) (nx := s13_x_6) (decHints s13_P 381 [12402078504042827275,3481561636786668063,3600730743882511568,17498946190220736568,1098653998161605441,10307337802953018123,855611975621980350,5405639096428072591,1138392566048949424,17753741750909145328,5719639863252636720,3395186767439005186,49625494742912545,3390649776567158792,3388119852411457026,2729214505029279235,2269292907367247392,9561336081242114295,9561342947615896655,486507516133141504,12703252329147969611,2750218081169575780,7298399172073682511,301466307049049925,6937502758034904304,17630276403109799152,4810623184009997154,17861416907018648800,146137222884155540,9101611539639890446,391543150078854896,5731427882950853893,9292627023114568895,16190993895790803564,9170917980824539040,31248945237661175,337852455562446000,2734213293278627403,17777822040609719814,2797225136]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := [[w99,w3,w1,w5,w12,w49],[w3,w103,w1,w5,w12,w49],[w109,w3,w1,w5,w12,w49],[w3,w1,w38,w5,w12,w49],[w44,w3,w1,w5,w12,w49],[w3,w1,w59,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := levelStep_fast (nl := 133) (nx := s13_x_6) (decHints s13_P 386 [154494625221443760,2163627816683827202,15123164460283351125,3387374864562122252,3448480771741785610,6196315573402190331,17554893955922869308,36886291768455360,3472524961708572115,17369913940140634160,2242000514853244208,3450595207294182905,17320922189343903839,937857955225920930,576654352096540405,11457722661151771400,5790906801997155844,5705499863635251680,4556837924100185610,2185722662372725715,13636851231892520731,2173219850933530801,17419148322491447067,12103810410269401043,17825079063267450400,6853967094266925040,16350027484866524666,1981319361610002113,2376223966307118859,3369475354208634271,15561825284502321694,2409169553210830619,1975702646890830622,18060893687091503471,3369312605946527606,12014032802078854990,3509063949342659371,3653311131250897592,4630561408078991797,12895165778011102847,6850628434975373045,3422554795360515515,573402277070311246,14021349]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := [[w3,w1,w59,w5,w12],[w85,w3,w1,w5,w12],[w3,w1,w5,w95,w12,w49],[w60,w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := levelStep_fast (nl := 133) (nx := s13_x_6) (decHints s13_P 195 [1292848769962942235,17415949800715656987,10663713680373259025,17883672032338387583,10319981569891259073,2184899334300769825,2171669665182892843,18325081951954973483,17491931659873562544,3509064057790632717,3338059245650227896,2240293759764476127,6193693310603706441,17776389108366832357,17717432198677602600,3149129831866033415,333531402702390027,17807557780522398721,13780789140766451031,3653311219489770994,18060703292582679339,6870147162728297862,199099362909]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := (s13_d_7_0 ++ (s13_d_7_1 ++ s13_d_7_2))
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append s13_l_7_0 (LevelN_append s13_l_7_1 s13_l_7_2))
def s13_x_7 := toC16 s13_d_7
theorem s13_n_7 : 16 = s13_d_7.length := rfl
def s13_d_8 : List (List Nat) := [[w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := levelStep_fast (nl := 16) (nx := s13_x_7) (decHints s13_P 31 [2099449068969986827,5833672095372025772,13569963559096545869,47537874]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 9 := lowSearch s13_B s13_l_8 (by decide +kernel)

def s14_T : Nat := 44719199496364
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,7,11,13],[0,1,4,6,8,9,10,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,128,2048,8192]
def s14_QM : List Nat := [1,2,16,64,256,512,1024,4096,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_7 : List (List Nat) := [[w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [135136]) s14_cfg (LevelN_nil true s14_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 434041037028460038
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,4]
def s15_QM : List Nat := [1,8,16,32,64,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 63 2 6 64 65 4095 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3]]
def s15_d_1 : List (List Nat) := [[w173,w174],[w4,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 2 = s15_d_1.length := rfl
def s15_d_2 : List (List Nat) := [[w3,w5,w174],[w4,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 2) (nx := s15_x_1) (decHints s15_P 2 [16]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 2 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 2) (nx := s15_x_2) (decHints s15_P 4 [12306]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 461063047115834982
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,5,6,9,10],[0,3,4,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,32,64,512,1024]
def s16_QM : List Nat := [1,8,16,128,256,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [736]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 11259170869739560
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s15_B s15_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,5],[0,1,2,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32]
def s17_QM : List Nat := [1,2,4,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 16383 2 14 16384 16385 268435455 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [2784]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 30962719891783790
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s18_B s15_B s15_L (by decide +kernel)
def s18_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64]
def s18_QM : List Nat := [1,16,128,256,512,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [2016]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 166072770328658510
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[1,0,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,64,512]
def s19_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,3,1,2]]
def s19_d_3 : List (List Nat) := [[w13,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 4 [12816]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 623758066183571624
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [8,32,128,2048]
def s20_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 4095 4 12 4096 68736258049 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 11395510311615528
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (281470681808895,6,[3,0,1,2],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s21_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (18374966859414961920,5,[1,2,0,4],false) := mkSlice (w := 8) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (17361641481138401520,5,[0,3,1,4],false) := mkSlice (w := 4) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (14757395258967641292,5,[0,3,2,4],false) := mkSlice (w := 2) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_9 : SliceProp true s21_R s21_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_10 : SliceProp true s21_R s21_T (1085102592571150095,4,[1,0,3,4],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_11 : SliceProp true s21_R s21_T (3689348814741910323,4,[2,0,3,4],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_12 : SliceProp true s21_R s21_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s21_B s5_B s5_L (by decide +kernel)
def s21_Z : List SliceD := [(281470681808895,6,[3,0,1,2],false),(12297829382473034410,5,[1,2,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(18374966859414961920,5,[1,2,0,4],false),(17361641481138401520,5,[0,3,1,4],false),(14757395258967641292,5,[0,3,2,4],false),(71777214294589695,4,[0,1,2],false),(12249977906276641280,4,[1,2,4],false),(12297641735351828480,4,[1,2,3],false),(1095216660735,4,[0,1,2],false),(1085102592571150095,4,[1,0,3,4],false),(3689348814741910323,4,[2,0,3,4],false),(868082074056920076,3,[0,3,4],false)]
set_option maxRecDepth 16384 in
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_12
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(4,[(2,0,2)]),(0,[(0,2,3)]),(4,[(2,1,3)]),(5,[(2,1,3)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[],[1]],[3,5,10,11,12,13,14,19,21],[0,1,2,4,6,7,8,9,15,16,17,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,32,1024,2048,4096,8192,16384,524288,2097152]
def s21_QM : List Nat := [1,2,4,16,64,128,256,512,32768,65536,131072,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 17 17 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,3,1,2,7,4,5,9,15,10,18,6,17,13,12,11],[8,14,16,20,19]]
def s21_d_5 : List (List Nat) := [[w32,w3,w1,w5,w12,w49],[w175,w3,w26,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 4 [8433963]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 2 = s21_d_5.length := rfl
def s21_d_6 : List (List Nat) := [[w6,w3,w1,w5,w12,w49],[w3,w26,w1,w5,w12,w49],[w175,w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 2) (nx := s21_x_5) (decHints s21_P 68 [229755137656688166,13142712506017064482,8149076974387762245,16185438343694451504,1709267920320814656,94]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 3 = s21_d_6.length := rfl
def s21_d_7 : List (List Nat) := [[w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 3) (nx := s21_x_6) (decHints s21_P 32 [16150229480742478363,5843172052948112801,636384]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 16933230029544811262
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,4,5,6,7,9,11,13,14,15],[0,8,10,12])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,16,32,64,128,512,2048,8192,16384,32768]
def s22_QM : List Nat := [1,256,1024,4096]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 15 12 4 16 18764998447377 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [992]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 9851774511022115000
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s23_B s5_B s5_L (by decide +kernel)
def s23_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,32,128,2048,32768]
def s23_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_3 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 12320910682756000508
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s24_QM : List Nat := [1,2,256,1024,4096,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_3 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 16909539943417299196
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (12297829382473034410,5,[4,1,2,3],false) := mkSlice (w := 1) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (14757395258967641292,5,[3,4,2,0],true) := mkSlice (w := 2) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (17361641481138401520,5,[3,4,1,0],true) := mkSlice (w := 4) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (281470681808895,4,[1,2,3],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,4,2,3],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (1085102592571150095,4,[0,4,1,3],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SliceProp true s25_R s25_T (3472328296227680304,3,[3,4,0],true) := mkSlice (w := 4) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,5,[4,1,2,3],false),(14757395258967641292,5,[3,4,2,0],true),(17361641481138401520,5,[3,4,1,0],true),(281470681808895,4,[1,2,3],false),(93823560602965,4,[1,2,3],false),(187647121205930,4,[1,2,3],false),(3689348814741910323,4,[0,4,2,3],false),(1085102592571150095,4,[0,4,1,3],false),(71777214294589695,4,[0,1,2,4],false),(4222189076152335,3,[0,1,4],false),(14355442858917939,3,[0,2,4],false),(3472328296227680304,3,[3,4,0],true)]
set_option maxRecDepth 16384 in
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_12
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(2,[(2,1,3)]),(3,[(2,1,3)]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,4,3)]),(0,[(0,0,2),(1,2,3)]),(0,[(2,1,2),(3,4,0)]),(0,[(2,0,2)]),(0,[(1,2,3)]),(0,[(2,0,2),(1,2,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[],[1]],[2,3,4,5,6,7,14,15,17,19,21,23,25,27,29,30,31],[0,1,8,9,10,11,12,13,16,18,20,22,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,16,32,64,128,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s25_QM : List Nat := [1,2,256,512,1024,2048,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 23 23 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[2,0,5,1,7,4,3,9,8,23,13,25,14,28,24,10],[11,26,6,30,33,34,27,31,17,18,19,22,15,16,38,20],[12,21,37,40,32,29]]
def s25_d_3 : List (List Nat) := [[w176,w116,w5,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 1 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w178,w1,w5,w12,w179],[w178,w116,w5,w12,w49],[w178,w1,w5,w12,w167],[w3,w116,w5,w49,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 1) (nx := s25_x_3) (decHints s25_P 1 [9]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 4 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w178,w26,w1,w5,w12,w49],[w178,w11,w1,w5,w12,w49],[w13,w178,w1,w5,w12,w49],[w3,w1,w5,w12,w49,w179],[w3,w1,w5,w12,w49,w180],[w3,w11,w1,w5,w49,w177],[w3,w116,w5,w12,w49],[w3,w1,w5,w12,w49,w167],[w13,w3,w1,w5,w49,w177]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 4) (nx := s25_x_4) (decHints s25_P 25 [2140082082317187673,12903011629209206451,3080]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 9 = s25_d_5.length := rfl
def s25_d_6 : List (List Nat) := [[w178,w1,w5,w12,w49],[w3,w26,w1,w5,w12,w49],[w3,w11,w1,w5,w12,w49],[w13,w3,w1,w5,w12,w49],[w181,w3,w1,w5,w12,w49],[w3,w1,w5,w12,w49,w177],[w175,w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 9) (nx := s25_x_5) (decHints s25_P 200 [838718583584201187,1577697666179735130,2829584438228271891,7522141677287384171,605241859434025752,13204558506572954400,4676500047363404468,291410320732193736,4013089671949782532,8384374735280083470,16288959118521475296,12932984842006719568,2776056611825798322,4688825794409128562,8453505480506377216,9246652251]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 7 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 7) (nx := s25_x_6) (decHints s25_P 27 [2335961589250498273,2786429000633551792,175147]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 11961767389986602
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (14757395258967641292,5,[0,3,2,4],false) := mkSlice (w := 2) s26_B s19_B s19_L (by decide +kernel)
def s26_Z : List SliceD := [(14757395258967641292,5,[0,3,2,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,5,8,9,10,11,12,13,14,17,19,21],[0,2,4,6,7,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,32,256,512,1024,2048,4096,8192,16384,131072,524288,2097152]
def s26_QM : List Nat := [1,4,16,64,128,32768,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [2272]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 200976200024851146
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (71777214294589695,3,[1,0,2],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,64,128,512]
def s27_QM : List Nat := [1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,2,1,3]]
def s27_d_3 : List (List Nat) := [[w4,w1,w5,w12],[w13,w3,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 2 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 2) (nx := s27_x_3) (decHints s27_P 4 [12816]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 783719862552778
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,6,7,11,14,15,17],[0,2,4,5,8,9,10,12,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,64,128,2048,16384,32768,131072]
def s28_QM : List Nat := [1,4,16,32,256,512,1024,4096,8192,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_5 : List (List Nat) := [[w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [2016]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 121968481300206
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s29_B s18_B s18_L (by decide +kernel)
def s29_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384]
def s29_QM : List Nat := [1,16,256,4096,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_5 : List (List Nat) := [[w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [16352]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 48691511670144172
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s30_B s27_B s27_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,5,[1,3,2,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,5,7,10,11,12,13,14,15,18,19,21,23],[0,1,4,6,8,9,16,17,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,8,32,128,1024,2048,4096,8192,16384,32768,262144,524288,2097152,8388608]
def s30_QM : List Nat := [1,2,16,64,256,512,65536,131072,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5 : List (List Nat) := [[w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [1504]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 31083666170867310
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,17,25),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s31_B s16_B s16_L (by decide +kernel)
def s31_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,5,6,9,10,11,13,14,17,18,19,21,22],[0,4,7,8,12,15,16,20,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,8,32,64,512,1024,2048,8192,16384,131072,262144,524288,2097152,4194304]
def s31_QM : List Nat := [1,16,128,256,4096,32768,65536,1048576,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_5 : List (List Nat) := [[w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [1760]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 39031056477366922
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,5,13),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s32_B s23_B s23_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[4,3,2,1],true)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,7,9,11,13,15,17,19,23],[0,2,4,5,6,8,10,12,14,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,128,512,2048,8192,32768,131072,524288,8388608]
def s32_QM : List Nat := [1,4,16,32,64,256,1024,4096,16384,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 48414434739880108
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide)) (by decide +kernel)
def s33_PM : List Nat := [4,8,32,128]
def s33_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 4095 4 12 4096 68736258049 281474976710655 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := []
def s33_d_3 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 182961526633267850
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
def s34_Z : List SliceD := []
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := fun _ h => by cases h
def s34_C : List (Nat × List (Nat × Nat × Nat)) := []
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide)) (by decide +kernel)
def s34_PM : List Nat := [2,8,128,512]
def s34_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 0 0 4095 4 12 4096 68736258049 281474976710655 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := []
def s34_d_3 : List (List Nat) := [[w3,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def stop_T : Nat := 21674399976255680
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,4,12),(4,0,16),(5,12,44)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294967295,9,[3,1,4,2,0],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446744069414584320,8,[1,4,2,0,3],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,2,4,3,5],false) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,8,[5,0,2,1,3],true) := mkSlice (w := 16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71777214294589695,7,[1,4,2,0],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (16711935,7,[1,4,2,0],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (71777214277877760,7,[1,4,2,0],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4294901760,6,[0,2,1,3],true) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (2863311530,6,[3,1,2,4],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (17361641481138401520,6,[1,0,4,3,5],false) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689348814741910323,6,[4,3,2,0,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (18374966859414961920,6,[2,4,0,1,5],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (6148914691236517205,6,[1,4,2,3,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (14757395258967641292,6,[2,4,0,3,5],false) := mkSlice (w := 2) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (14757395255531667456,5,[2,4,0,3],false) := mkSlice (w := 34) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (12297829379609722880,5,[1,2,4,3],false) := mkSlice (w := 33) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (12297641735351828480,5,[1,3,2,5],false) := mkSlice (w := 17) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (14699973487531969536,5,[2,4,0,5],false) := mkSlice (w := 10) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (17361376567555522560,5,[1,3,0,5],false) := mkSlice (w := 20) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (4278255360,5,[2,4,0,1],false) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18446462598732840960,5,[3,0,2,1],true) := mkSlice (w := 48) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (12249977906276641280,5,[2,4,1,5],false) := mkSlice (w := 9) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (1229782938247303441,5,[4,3,2,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (9838263505978427528,5,[2,4,3,5],false) := mkSlice (w := 3) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (11574427654092267680,5,[1,3,4,5],false) := mkSlice (w := 5) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (9799982325021313024,4,[2,4,5],false) := mkSlice (w := 11) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (71776119061217280,4,[0,2,1],true) := mkSlice (w := 48) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (16711680,4,[0,2,1],true) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (57421771422302208,4,[2,4,0],false) := mkSlice (w := 34) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3422604288,4,[2,4,0],false) := mkSlice (w := 10) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (13369548,4,[2,4,0],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (47851476185251840,4,[1,2,4],false) := mkSlice (w := 33) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (2852170240,4,[2,4,1],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (11141290,4,[1,2,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (9838263503687778304,4,[2,4,3],false) := mkSlice (w := 35) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (1085102592571150095,5,[4,1,0,3,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (723401728380766730,4,[4,1,3,5],false) := mkSlice (w := 1) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (1431655765,4,[4,2,1,3],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (187647121205930,4,[2,1,3,5],false) := mkSlice (w := 1) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (6148914689804861440,4,[1,4,2,3],false) := mkSlice (w := 32) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (93823560602965,4,[2,1,3,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (217020518514230019,4,[4,3,0,5],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (3689292520605548544,4,[5,0,2,3],true) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (858993459,4,[3,4,2,0],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (6148820867675914240,4,[5,3,2,1],true) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (1085086035472220160,4,[5,3,0,1],true) := mkSlice (w := 16) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (4042322160,4,[3,1,0,4],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (723390690314813440,3,[1,3,5],false) := mkSlice (w := 17) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (5787125522518507520,3,[1,3,5],false) := mkSlice (w := 20) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (2694881440,3,[3,1,4],false) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (5570645,3,[1,4,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (176609055252640,3,[1,3,5],false) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (88304527626320,3,[1,3,5],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (23925738092625920,3,[1,4,2],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (286331153,3,[3,4,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (2863267840,3,[3,1,2],false) := mkSlice (w := 17) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56 : SliceProp true stop_R stop_T (217017207094444032,3,[5,0,3],true) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57 : SliceProp true stop_R stop_T (1229764173535182848,3,[5,2,3],true) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58 : SliceProp true stop_R stop_T (4042260480,3,[3,1,0],false) := mkSlice (w := 20) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(4294967295,9,[3,1,4,2,0],false),(18446744069414584320,8,[1,4,2,0,3],false),(12297829382473034410,8,[1,2,4,3,5],false),(18446462603027742720,8,[5,0,2,1,3],true),(71777214294589695,7,[1,4,2,0],false),(16711935,7,[1,4,2,0],false),(71777214277877760,7,[1,4,2,0],false),(4294901760,6,[0,2,1,3],true),(2863311530,6,[3,1,2,4],false),(17361641481138401520,6,[1,0,4,3,5],false),(3689348814741910323,6,[4,3,2,0,5],false),(18374966859414961920,6,[2,4,0,1,5],false),(6148914691236517205,6,[1,4,2,3,5],false),(14757395258967641292,6,[2,4,0,3,5],false),(14757395255531667456,5,[2,4,0,3],false),(12297829379609722880,5,[1,2,4,3],false),(12297641735351828480,5,[1,3,2,5],false),(14699973487531969536,5,[2,4,0,5],false),(17361376567555522560,5,[1,3,0,5],false),(4278255360,5,[2,4,0,1],false),(18446462598732840960,5,[3,0,2,1],true),(12249977906276641280,5,[2,4,1,5],false),(1229782938247303441,5,[4,3,2,5],false),(9838263505978427528,5,[2,4,3,5],false),(11574427654092267680,5,[1,3,4,5],false),(9799982325021313024,4,[2,4,5],false),(71776119061217280,4,[0,2,1],true),(16711680,4,[0,2,1],true),(57421771422302208,4,[2,4,0],false),(3422604288,4,[2,4,0],false),(13369548,4,[2,4,0],false),(47851476185251840,4,[1,2,4],false),(2852170240,4,[2,4,1],false),(11141290,4,[1,2,4],false),(9838263503687778304,4,[2,4,3],false),(1085102592571150095,5,[4,1,0,3,5],false),(723401728380766730,4,[4,1,3,5],false),(1431655765,4,[4,2,1,3],false),(187647121205930,4,[2,1,3,5],false),(6148914689804861440,4,[1,4,2,3],false),(93823560602965,4,[2,1,3,5],false),(217020518514230019,4,[4,3,0,5],false),(3689292520605548544,4,[5,0,2,3],true),(858993459,4,[3,4,2,0],false),(6148820867675914240,4,[5,3,2,1],true),(1085086035472220160,4,[5,3,0,1],true),(4042322160,4,[3,1,0,4],false),(723390690314813440,3,[1,3,5],false),(5787125522518507520,3,[1,3,5],false),(2694881440,3,[3,1,4],false),(5570645,3,[1,4,2],false),(176609055252640,3,[1,3,5],false),(88304527626320,3,[1,3,5],false),(23925738092625920,3,[1,4,2],false),(286331153,3,[3,4,2],false),(2863267840,3,[3,1,2],false),(217017207094444032,3,[5,0,3],true),(1229764173535182848,3,[5,2,3],true),(4042260480,3,[3,1,0],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_56
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_57
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_58
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(55,[]),(56,[]),(57,[]),(58,[]),(0,[(0,1,4)]),(10,[(2,1,4)]),(23,[(3,0,1)]),(34,[(3,0,1)]),(35,[(2,3,4)]),(2,[(0,0,1)]),(0,[(1,0,1)]),(3,[(1,3,4)]),(3,[(3,3,4),(1,5,3)]),(3,[(0,0,4),(1,3,4)]),(7,[(1,2,3)]),(0,[(0,3,4),(0,5,1)]),(2,[(2,3,4)]),(3,[(3,0,4)]),(24,[(2,1,3),(1,4,0)]),(24,[(2,1,3)]),(0,[(2,1,3),(3,5,4)]),(0,[(3,3,4),(0,5,1)]),(18,[(2,1,3)]),(0,[(3,1,3),(3,5,4)]),(0,[(3,3,4)]),(0,[(0,3,4),(3,5,4)]),(1,[(3,2,3)]),(5,[(3,2,3)]),(6,[(3,2,3)]),(0,[(0,2,4)]),(1,[(0,1,3)]),(5,[(0,1,3)]),(6,[(0,1,3)]),(0,[(0,1,4),(1,5,0)]),(5,[(0,0,3)]),(6,[(0,0,3)]),(34,[(0,0,1)]),(3,[(0,1,3),(1,5,4)]),(17,[(3,0,2),(1,4,3)]),(34,[(1,0,1)]),(0,[(2,2,3),(0,2,4)]),(1,[(2,1,2),(0,1,3)]),(12,[(2,1,2),(2,3,4)]),(16,[(1,0,1)]),(7,[(0,0,2),(1,4,3)]),(0,[(0,2,3)]),(0,[(2,2,3),(3,5,2)]),(1,[(0,1,2)]),(2,[(0,1,2)]),(40,[(2,2,3)]),(42,[(3,0,3)]),(10,[(2,0,2),(2,1,4)]),(39,[(2,1,2)]),(23,[(3,0,1),(2,0,1)]),(24,[(2,1,3),(0,0,2)]),(23,[(2,0,1)]),(34,[(2,0,1)]),(2,[(0,0,2)]),(3,[(0,1,3),(1,3,4)]),(0,[(2,2,3),(1,0,1)]),(5,[(2,1,2)]),(5,[(0,1,2),(3,4,1)]),(6,[(2,1,2)]),(6,[(0,1,2),(3,4,1)]),(11,[(3,0,1)]),(19,[(3,0,1)]),(21,[(3,0,1)]),(9,[(1,0,3)]),(18,[(1,0,1)]),(24,[(1,0,1)]),(8,[(0,1,3),(1,0,1)]),(7,[(0,0,2),(1,2,3)]),(3,[(0,1,3)]),(0,[(2,2,3)]),(1,[(2,1,2)]),(1,[(0,1,2),(3,5,1)]),(0,[(0,2,4),(0,5,1)]),(3,[(3,0,4),(0,1,3)]),(0,[(3,3,4),(3,5,2)]),(22,[(2,1,3)]),(23,[(0,0,1)]),(0,[(0,1,4),(1,0,1)]),(0,[(0,1,4),(1,0,1),(3,3,4)]),(0,[(3,3,4),(0,1,4)]),(18,[(2,1,3),(0,0,2)]),(44,[(3,0,1)]),(0,[(0,2,4),(1,5,3)]),(23,[(1,0,1)]),(22,[(2,0,2)]),(22,[(2,0,2),(2,1,3)]),(5,[(2,1,2),(0,1,3)]),(0,[(0,1,4),(0,2,4)]),(0,[(0,1,3)]),(0,[(0,1,3),(0,1,4)]),(1,[(0,0,2)]),(6,[(0,0,3),(0,0,2)]),(36,[(2,2,3)]),(0,[(3,1,3)]),(0,[(0,1,4),(1,0,1),(0,2,3)]),(0,[(2,2,3),(0,1,4)]),(0,[(2,2,3),(0,1,4),(1,0,1)]),(41,[(2,1,3)]),(56,[(3,0,2)]),(5,[(0,1,2)]),(0,[(0,1,4),(0,2,3)]),(0,[(3,1,4),(1,5,3)]),(2,[(2,1,4)]),(3,[(3,0,2)]),(0,[(3,1,4),(3,5,3)]),(0,[(0,2,4),(1,0,1)]),(13,[(1,0,1),(2,5,0)]),(13,[(0,0,1),(3,5,1)]),(16,[(0,0,2),(1,0,1)]),(48,[(1,0,1)]),(1,[(3,0,3),(3,5,2)]),(7,[(2,0,2),(3,4,1)]),(8,[(0,1,2)]),(3,[(2,1,3),(3,5,2)]),(6,[(3,0,3)]),(0,[(0,3,4),(3,5,2)]),(1,[(0,2,3),(3,5,1)]),(0,[(0,2,4),(3,5,3)]),(1,[(0,1,3),(3,5,2)]),(3,[(2,1,3),(1,5,4)]),(2,[(0,1,2),(2,0,3)]),(3,[(2,1,3)]),(0,[(3,1,4),(3,5,2)]),(1,[(3,0,3),(3,5,1)]),(3,[(2,1,3),(1,3,4)]),(3,[(3,0,4),(2,1,3)]),(3,[(3,0,4),(2,1,3),(3,1,3)]),(14,[(2,0,3),(0,1,2)]),(17,[(2,0,3),(0,1,2)]),(47,[(2,1,2)]),(7,[(2,0,2),(1,2,3)]),(21,[(3,0,1),(0,1,2)]),(57,[(3,0,2)]),(0,[(3,1,4)]),(0,[(0,3,4)]),(3,[(0,1,2)]),(5,[(0,2,3),(3,4,1)]),(3,[(3,0,4),(0,1,2)]),(0,[(0,3,4),(1,0,1)]),(5,[(0,2,3)]),(6,[(0,2,3)]),(0,[(3,1,4),(1,0,1)]),(0,[(0,3,4),(1,0,1),(3,1,4)]),(0,[(3,1,4),(0,3,4)]),(1,[(0,2,3)]),(0,[(0,2,4),(3,5,1)]),(1,[(0,1,3),(3,5,0)]),(20,[(3,1,3),(3,4,2)]),(18,[(2,0,1),(1,4,1)]),(18,[(3,0,1),(1,4,0)]),(48,[(2,1,2)]),(3,[(3,0,4),(3,1,2)]),(0,[(3,1,3),(0,2,4)]),(0,[(3,1,4),(0,2,4)]),(0,[(3,1,4),(0,1,3)]),(3,[(0,2,3)]),(4,[(0,0,2)]),(5,[(0,0,2)]),(6,[(0,0,2)]),(0,[(0,1,3),(1,5,0)]),(0,[(0,2,3),(1,0,1)]),(0,[(0,2,3),(1,0,1),(3,1,4)]),(0,[(2,2,3),(1,0,1),(3,1,4)]),(1,[(3,0,3),(0,1,2)]),(1,[(2,1,2),(3,0,3)]),(0,[(3,1,4),(0,2,3)]),(0,[(2,2,3),(3,1,4)]),(0,[(0,3,4),(3,5,1)]),(4,[(0,2,3),(3,4,0)]),(3,[(0,1,2),(1,5,4)]),(0,[(0,2,4),(0,5,3)]),(2,[(2,3,4),(0,1,2)]),(2,[(3,1,2),(1,0,4)]),(0,[(0,3,4),(0,2,4)]),(2,[(1,0,4)]),(0,[(0,3,4),(0,2,3)]),(5,[(3,2,3),(3,4,0)]),(0,[(3,3,4),(3,5,1)]),(0,[(3,3,4),(0,5,2)]),(4,[(3,2,3),(3,4,1)]),(1,[(3,2,3),(3,5,1)]),(5,[(3,2,3),(3,4,1)]),(9,[(3,0,3)]),(9,[(1,0,4)]),(4,[(0,1,3),(3,4,2)]),(5,[(0,1,3),(3,4,2)]),(6,[(0,1,3),(3,4,2)]),(16,[(2,1,3)]),(0,[(3,3,4),(0,2,4)]),(0,[(3,3,4),(1,0,1)]),(18,[(3,0,1)]),(0,[(3,1,2)]),(18,[(1,0,3)]),(5,[(0,0,1),(0,4,2)]),(5,[(0,0,2),(3,4,1)]),(0,[(0,1,3),(3,5,2)]),(1,[(0,0,2),(3,5,1)]),(11,[(0,0,3),(3,5,1)]),(17,[(3,0,1)]),(26,[(0,1,2)]),(5,[(2,0,2)]),(6,[(2,0,2)]),(18,[(3,0,1),(1,1,2)]),(47,[(1,0,1)]),(0,[(0,1,3),(1,0,1)]),(6,[(2,0,2),(3,4,3)]),(5,[(2,0,2),(3,4,1)]),(0,[(2,1,3),(3,5,2)]),(1,[(2,0,2),(3,5,1)]),(17,[(0,0,1)]),(26,[(3,1,2)]),(3,[(3,2,3),(1,1,4)]),(0,[(2,1,3)]),(1,[(2,0,2)]),(16,[(2,1,3),(2,0,2)]),(6,[(2,0,2),(0,1,3)]),(3,[(1,1,4)]),(18,[(1,1,2)]),(3,[(1,3,4),(1,1,4)]),(1,[(0,1,2),(1,3,4)]),(6,[(2,1,2),(0,1,3)]),(3,[(2,1,4),(1,5,4)]),(5,[(0,0,1),(3,4,2)]),(5,[(0,0,1)]),(6,[(0,0,1)]),(29,[(3,0,1)]),(38,[(2,2,3)]),(51,[(2,1,2)]),(3,[(3,0,4),(1,1,4)]),(18,[(2,1,3),(1,1,2)]),(5,[(0,1,2),(3,4,0)]),(16,[(2,0,2)]),(0,[(3,0,4),(1,5,3)]),(3,[(2,1,4)]),(0,[(3,0,4),(3,5,2)]),(3,[(3,0,4),(2,1,4)]),(4,[(0,1,3),(1,4,2)]),(0,[(1,0,1),(0,5,3)]),(1,[(2,3,4),(0,1,2)]),(3,[(2,1,4),(2,2,4)]),(6,[(2,1,3)]),(6,[(0,0,2),(2,1,3)]),(17,[(2,0,1)]),(26,[(3,1,2),(3,3,0)]),(17,[(2,0,3),(2,0,1)]),(29,[(2,0,1)]),(6,[(2,0,2),(2,1,3)]),(31,[(0,0,1)]),(3,[(2,1,4),(1,3,4)]),(5,[(0,0,1),(2,1,3)]),(6,[(0,0,1),(2,1,3)]),(3,[(2,1,4),(1,3,4),(2,2,3)]),(3,[(2,1,4),(2,2,3)]),(3,[(3,0,4),(2,1,4),(2,2,3)]),(6,[(0,1,2)]),(0,[(0,1,2)]),(5,[(0,0,1),(1,4,2)]),(52,[(2,1,2)]),(1,[(0,0,1)]),(16,[(1,0,3)]),(3,[(1,0,3)]),(5,[(0,1,3),(3,4,0)]),(22,[(0,1,2)]),(22,[(2,2,3),(0,4,1)]),(1,[(0,1,3),(1,5,2)]),(5,[(0,1,3),(1,4,2)]),(22,[(3,1,2)]),(3,[(3,3,4)]),(0,[(3,1,2),(0,2,4)]),(22,[(2,2,3)]),(25,[(3,0,1),(2,0,1)]),(17,[(0,1,2),(3,4,0)]),(6,[(0,1,3),(0,4,0)]),(0,[(0,2,4),(1,5,1)]),(17,[(0,0,1),(3,4,1)]),(17,[(1,0,1),(2,4,0)]),(23,[(0,0,1),(3,4,1)]),(23,[(1,0,1),(2,4,0)]),(25,[(3,0,1)]),(38,[(1,1,2)]),(46,[(1,0,1)]),(14,[(0,1,2),(1,4,3)]),(16,[(2,1,3),(1,4,0)]),(17,[(0,1,2),(1,4,3)]),(25,[(1,0,1)]),(29,[(0,1,2)]),(3,[(2,2,3),(1,5,4)]),(6,[(0,1,3),(3,0,2)]),(3,[(2,2,3)]),(3,[(3,0,4),(1,5,3)]),(28,[(0,1,2)]),(0,[(0,2,4),(2,5,1)]),(20,[(3,1,2)]),(25,[(0,0,1)]),(6,[(3,0,1),(0,1,3)]),(22,[(2,0,1)]),(22,[(2,1,3),(2,0,1)]),(18,[(0,1,3),(1,1,2)]),(7,[(0,0,1),(1,4,3)]),(6,[(0,2,3),(0,4,1)]),(58,[(1,0,2)]),(8,[(0,2,3)]),(22,[(2,1,3),(3,4,2)]),(0,[(0,2,3),(0,5,4)]),(18,[(2,1,3),(1,4,2)]),(20,[(1,1,2),(0,4,3)]),(56,[(0,1,2)]),(9,[(1,0,3),(2,5,4)]),(16,[(1,0,1),(2,4,3)]),(3,[(1,3,4),(2,5,0)]),(18,[(1,0,1),(2,4,3)]),(16,[(3,0,1)]),(16,[(1,0,1),(3,0,1)]),(6,[(0,1,3),(1,4,2)]),(16,[(2,1,3),(2,4,0)]),(26,[(1,0,1)]),(9,[(0,1,2),(1,0,4),(3,0,3)]),(22,[(2,0,2),(2,2,3)]),(0,[(0,2,4),(2,5,3)]),(26,[(3,0,1)]),(3,[(1,0,3),(0,1,2)]),(3,[(0,0,4),(0,1,2)]),(3,[(1,0,4),(0,1,2)]),(3,[(0,2,3),(1,5,4)]),(6,[(0,1,3),(0,0,2)]),(7,[(0,1,2),(1,4,3)]),(38,[(2,2,3),(1,4,1)]),(18,[(2,1,3),(1,4,0)]),(3,[(1,3,4),(0,2,3)]),(3,[(1,3,4),(2,2,3)]),(3,[(0,0,4),(1,3,4),(2,2,3)]),(3,[(0,0,4),(1,3,4),(0,2,3)]),(0,[(0,2,4),(0,1,3)]),(0,[(0,2,4),(0,1,3),(1,0,1)]),(5,[(0,1,3),(2,0,2)]),(20,[(0,2,3)]),(1,[(0,1,3),(0,0,2)]),(3,[(0,2,3),(1,0,3)]),(3,[(1,0,3),(2,2,3)]),(0,[(2,2,3),(0,2,4),(0,1,3)]),(3,[(3,0,4),(2,2,3)]),(1,[(2,1,2),(0,1,3),(0,0,2)]),(3,[(3,0,4),(0,2,3)]),(0,[(1,1,3),(0,2,4)]),(20,[(3,2,3),(1,4,1)]),(0,[(2,1,3),(1,5,0)]),(0,[(2,1,3),(0,2,4)]),(1,[(0,1,3),(2,0,2)]),(3,[(2,2,3),(3,5,1)]),(7,[(2,1,2),(3,4,0)]),(0,[(3,1,3),(3,5,2)]),(0,[(3,1,3),(0,2,4),(1,0,1)]),(3,[(0,0,4),(0,2,3)]),(0,[(0,2,4),(1,0,1),(3,1,2)]),(5,[(0,1,3),(0,0,2)]),(0,[(2,2,3),(0,2,4),(1,0,1)]),(3,[(3,0,4),(1,3,4)]),(22,[(2,0,2),(0,1,2)]),(3,[(2,3,4)]),(3,[(3,0,4),(2,3,4)]),(3,[(2,2,4)]),(3,[(3,0,4),(2,2,4)]),(25,[(1,0,2)]),(0,[(2,2,4)]),(1,[(2,1,3)]),(0,[(2,2,4),(0,1,3)]),(0,[(2,2,4),(1,0,1),(0,1,3)]),(5,[(2,1,3),(0,0,1),(0,0,2)]),(32,[(0,1,2)]),(0,[(2,1,3),(2,2,4)]),(0,[(2,2,4),(1,0,1)]),(0,[(2,0,1),(2,2,4)]),(0,[(0,1,3),(3,5,4)]),(6,[(0,0,2),(2,0,2)]),(0,[(2,1,3),(0,1,3)]),(1,[(0,0,2),(2,0,2)]),(6,[(0,0,1),(0,4,2)]),(6,[(0,0,1),(0,0,2)]),(6,[(0,1,2),(0,0,2)]),(6,[(0,0,2),(3,4,1)]),(7,[(0,1,2),(1,2,3)]),(0,[(0,1,3),(0,5,2)]),(17,[(0,0,1),(1,0,1)]),(36,[(2,2,3),(1,4,1)]),(1,[(0,0,2),(0,5,1)]),(13,[(1,0,1),(0,0,1)]),(51,[(2,1,2),(1,3,0)]),(5,[(2,1,2),(0,4,0)]),(0,[(1,1,3),(0,1,3)]),(5,[(2,0,2),(0,0,2)]),(3,[(3,0,4),(1,3,4),(0,2,3)]),(11,[(0,0,3),(1,0,1)]),(5,[(0,0,2),(0,0,1)]),(27,[(3,1,2)]),(5,[(2,0,2),(3,4,3)]),(0,[(0,1,3),(0,2,3),(1,0,1)]),(0,[(2,2,3),(0,1,3),(1,0,1)]),(1,[(2,1,2),(0,0,2)]),(0,[(2,2,3),(0,1,2)]),(0,[(2,2,3),(0,1,3)]),(0,[(2,2,3),(0,1,3),(0,1,2)]),(1,[(2,1,2),(0,0,1)]),(1,[(2,1,2),(0,0,1),(0,0,2)]),(0,[(0,1,3),(0,1,2)]),(32,[(0,0,2)]),(1,[(0,0,2),(0,0,1)]),(0,[(3,1,2),(0,1,3)]),(0,[(0,1,3),(0,2,3)]),(1,[(0,0,2),(0,1,2)]),(6,[(3,1,2)]),(20,[(3,2,3)]),(0,[(1,1,3)]),(0,[(1,1,3),(0,5,2)]),(1,[(2,0,2),(3,5,3)]),(1,[(3,0,2)]),(0,[(2,2,3),(0,5,1)]),(0,[(2,1,3),(3,1,3)]),(0,[(2,1,3),(1,0,1)]),(11,[(1,0,1)]),(1,[(3,0,2),(3,5,3)]),(3,[(2,2,4),(1,5,3)]),(1,[(3,0,2),(3,5,1)]),(7,[(2,1,2)]),(0,[(3,1,3),(1,0,1)]),(0,[(3,1,3),(0,1,2)]),(0,[(2,2,3),(3,1,3)]),(0,[(2,2,3),(3,1,3),(0,1,2)]),(0,[(3,1,3),(0,2,3)]),(1,[(0,0,1),(1,5,2)]),(1,[(0,0,1),(3,5,2)]),(0,[(2,2,3),(1,0,1),(0,1,2)]),(0,[(0,1,2),(1,0,1)]),(6,[(0,0,1),(1,4,2)]),(6,[(0,0,1),(3,4,2)]),(0,[(0,1,2),(3,5,3)]),(4,[(2,1,2),(0,0,2)]),(4,[(2,1,2),(0,0,2),(0,0,1)]),(5,[(2,1,2),(0,0,1)]),(6,[(2,1,2),(0,0,1)]),(0,[(3,1,2),(3,5,3)]),(0,[(3,1,2),(1,0,1)]),(5,[(0,0,2),(0,1,2)]),(5,[(2,1,2),(0,0,2)]),(6,[(2,1,2),(0,0,2)]),(14,[(0,0,2),(2,0,3)]),(56,[(2,1,2)]),(6,[(2,1,2),(0,4,0)]),(6,[(2,0,2),(3,4,1)]),(6,[(2,0,2),(0,1,2)]),(6,[(2,0,2),(2,1,2)]),(0,[(1,0,1),(2,5,3)]),(6,[(0,1,2),(3,4,0)]),(4,[(2,1,2),(3,4,0)]),(5,[(2,1,2),(3,4,0)]),(6,[(2,1,2),(3,4,0)]),(0,[(1,0,1),(0,5,2)]),(0,[(2,2,3),(0,2,3),(1,0,1)]),(1,[(2,1,2),(3,5,0)]),(23,[(0,0,1),(1,0,1)]),(28,[(2,1,2)]),(0,[(0,1,2),(1,5,0)]),(1,[(3,0,1)]),(1,[(3,0,1),(3,5,2)]),(20,[(2,1,3),(3,4,2)]),(0,[(0,1,2),(3,5,4)]),(0,[(0,1,2),(1,5,3)]),(7,[(2,1,2),(1,2,3)]),(20,[(2,2,3),(3,4,1)]),(3,[(1,3,4),(1,0,3)]),(0,[(3,1,2),(1,5,3)]),(2,[(0,1,2),(1,0,4)]),(0,[(0,2,3),(1,5,0)]),(0,[(0,2,3),(3,5,4)]),(0,[(0,2,3),(0,5,1)]),(1,[(0,1,2),(0,5,0)]),(0,[(0,2,3),(3,5,1)]),(2,[(0,1,2),(3,5,0)]),(1,[(0,1,2),(3,5,0)]),(0,[(2,2,3),(3,5,4)]),(0,[(2,2,3),(3,5,1)]),(3,[(0,1,4)]),(3,[(0,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[6,7,12,13,14,15,16,19,25,27,29,38,39,48,51,54],[0,2,3,4,5,8,9,10,11,17,20,23,31,34,44,55])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [64,128,4096,8192,16384,32768,65536,524288,33554432,134217728,536870912,274877906944,549755813888,281474976710656,2251799813685248,18014398509481984]
def stop_QM : List Nat := [1,4,8,16,32,256,512,1024,2048,131072,1048576,8388608,2147483648,17179869184,17592186044416,36028797018963968]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 541 541 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[17,14,22,25,18,11,21,10,23,13,34,16,12,9,19,26],[7,39,5,56,41,32,29,28,24,8,74,54,3,2,61,45],[1,20,38,77,60,35,31,47,134,15,36,4,62,37,49,43],[6,50,42,91,55,0,63,104,58,157,40,46,94,156,105,44],[48,51,66,107,110,27,73,135,111,123,144,108,97,98,86,246],[115,143,57,72,158,71,106,53,142,253,122,281,145,262,188,85],[140,344,87,286,257,209,216,260,217,109,268,369,347,75,214,249],[401,282,149,349,151,117,251,299,33,366,387,283,147,354,399,259],[64,69,103,102,348,96,318,210,264,383,124,177,30,215,292,191],[388,84,52,258,119,252,116,176,112,336,294,319,230,95,326,301],[496,139,394,196,488,382,161,541,265,324,315,355,445,300,545,367],[295,436,368,82,419,549,241,150,487,180,141,542,548,255,184,274],[194,100,550,563,572,118,243,432,127,420,254,460,89,546,562,569],[573,626,446,415,263,317,543,544,551,555,556,561,575,99,580,390],[660,663,279,404,275,193,341,559,564,585,591,597,604,607,608,622],[642,650,662,289,1021,287,323,407,218,198,79,167,547,553,565,566],[577,578,579,581,582,586,595,602,620,389,654]]
def stop_d_2 : List (List Nat) := [[w182,w183,w163]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w184,w5,w163,w49],[w183,w185,w186,w163],[w182,w5,w163,w49],[w182,w183,w1,w12],[w183,w187,w188,w163],[w189,w183,w190,w163],[w191,w176,w192,w163],[w183,w193,w194,w163],[w195,w196,w1,w49],[w196,w197,w1,w12],[w198,w1,w12,w199],[w196,w1,w12,w200],[w201,w183,w176,w1],[w202,w176,w5,w163],[w191,w203,w5,w163],[w191,w3,w204,w163],[w191,w205,w5,w163]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 4 [2115001973871]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 17 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w189,w1,w5,w206,w49],[w183,w207,w3,w186,w163],[w183,w3,w5,w188,w163],[w189,w6,w5,w163,w49],[w208,w176,w5,w186,w163],[w191,w3,w209,w163,w49],[w3,w209,w186,w210,w49],[w211,w212,w5,w186,w49],[w212,w5,w188,w163,w49],[w213,w212,w5,w186,w163],[w214,w176,w212,w163],[w215,w183,w3,w212,w5],[w216,w5,w186,w163,w49],[w184,w1,w5,w12,w49],[w217,w176,w5,w186,w163],[w183,w207,w176,w186,w163],[w183,w207,w176,w218,w12],[w183,w207,w176,w218],[w189,w1,w5,w219,w49],[w220,w1,w5,w219,w49],[w183,w221,w5,w12,w188],[w183,w185,w12,w163,w222],[w185,w5,w186,w163,w49],[w183,w185,w1,w186,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 17) (nx := stop_x_3) (decHints stop_P 56 [13175765298677779212,18363637345850952952,13195418475666284336,11224924838243524040,13312376113423216604,17514359283907555576,141880898876870448,13519534436509028110,80793199422736632]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w223,w183,w185,w1,w12],[w223,w183,w185,w1],[w182,w1,w5,w12,w49],[w183,w190,w187,w186,w163],[w5,w187,w188,w163,w49],[w189,w190,w5,w163,w49],[w183,w1,w187,w12,w188],[w189,w183,w190,w1,w12],[w183,w190,w218,w187,w12],[w183,w190,w218,w187],[w183,w176,w5,w188,w163],[w176,w192,w186,w163,w224],[w183,w176,w192,w186,w163],[w208,w176,w192,w186,w163],[w225,w5,w12,w194,w49],[w183,w226,w193,w186,w163],[w193,w5,w194,w163,w49],[w183,w193,w1,w12,w194],[w183,w176,w5,w194,w163],[w223,w176,w225,w1,w227],[w228,w229,w183,w176,w1],[w230,w183,w231,w176,w1],[w195,w198,w1,w186,w49],[w223,w195,w198,w1,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 17) (nx := stop_x_3) (decHints stop_P 78 [17874684632359825439,2257139108737457921,18131224793811049681,7922098510196936649,7906619253308650367,17482914365315740319,9294971688461528321,9190692333715323823,10030026464277887155,17920051117257437391,4544003488271535088,7821372634294710671,70823313449103275]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w195,w198,w1,w49,w232],[w195,w198,w1,w233,w49],[w234,w195,w1,w49],[w198,w197,w1,w186,w12],[w223,w198,w197,w1,w12],[w223,w198,w197,w1],[w198,w235,w1,w49],[w196,w198,w1,w12,w49],[w196,w1,w12,w49],[w236,w198,w1,w12,w49],[w236,w198,w1,w49],[w176,w237,w238,w5,w239],[w109,w176,w5,w240,w186],[w189,w109,w176,w5,w163],[w183,w99,w176,w240,w222],[w183,w176,w1,w240,w186],[w223,w183,w176,w1,w240],[w189,w183,w176,w1,w163],[w241,w242,w176,w1,w187],[w183,w176,w1,w240,w243],[w241,w183,w176,w1,w240],[w183,w244,w176,w240,w222],[w183,w176,w1,w245,w240],[w246,w183,w176,w1,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 17) (nx := stop_x_3) (decHints stop_P 72 [12104127047887156015,1138391444588842093,15217523501794556150,17362453913377242332,14326165022326877133,15532818318329557184,14326170466765350902,10817073144625549504,1023152946968879583,2449221386088871983,13997714630665695791,2518250157054567152,811487]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w189,w183,w99,w176,w1],[w183,w176,w247,w1,w12],[w183,w176,w247,w1,w222],[w223,w183,w176,w247,w1],[w183,w176,w247,w1],[w248,w176,w5,w186,w163],[w241,w183,w176,w249,w1],[w241,w193,w176,w1,w250],[w202,w176,w1,w5,w12],[w251,w193,w176,w1,w12],[w252,w176,w253,w5,w163],[w254,w183,w1,w5,w12],[w203,w5,w186,w163,w224],[w183,w203,w5,w186,w163],[w215,w176,w129,w5],[w215,w255,w1,w5,w49],[w1,w5,w250,w256,w163],[w215,w176,w1,w5,w250],[w215,w257,w183,w176,w1],[w258,w176,w1,w5,w250],[w257,w183,w258,w176,w1],[w183,w1,w5,w12,w259],[w260,w178,w5,w261,w49],[w262,w3,w218,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 17) (nx := stop_x_3) (decHints stop_P 35 [6898101824082996831,1120167250756612350,10025840151074319859,17363824280596291565,5899493636851511277,734942372083]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w262,w3,w218,w5],[w215,w79,w3,w5,w165],[w263,w215,w79,w3,w5],[w264,w5,w12,w265,w49],[w260,w266,w5,w261,w49],[w215,w3,w26,w267,w49],[w268,w3,w26,w163,w49],[w252,w269,w5,w163,w49],[w252,w270,w164,w5,w49],[w271,w176,w26,w5,w272],[w191,w273,w5,w163,w49],[w273,w5,w186,w210,w49],[w215,w203,w129,w5],[w274,w3,w129,w5,w186],[w3,w129,w5,w275,w163],[w205,w129,w5,w186,w163],[w3,w204,w186,w163,w224],[w183,w102,w3,w276,w163],[w277,w102,w5,w163,w49],[w205,w5,w186,w163,w224],[w183,w205,w5,w186,w163],[w215,w257,w102,w3,w49],[w278,w215,w102,w3,w49],[w215,w257,w183,w3,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 17) (nx := stop_x_3) (decHints stop_P 49 [14108125016632652559,13735958847011975677,15219404687359794904,3436802562469130494,11466439189083519410,13628700755097694015,14631087770925998840,1]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w241,w279,w3,w1,w49],[w241,w280,w281,w1,w49],[w205,w218,w5,w12,w224],[w205,w218,w5,w224],[w183,w205,w218,w5,w12],[w183,w205,w218,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 17) (nx := stop_x_3) (decHints stop_P 11 [1147834618103124239,34093317193970]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2)) ++ (stop_d_4_3 ++ (stop_d_4_4 ++ stop_d_4_5)))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2)) (LevelN_append stop_l_4_3 (LevelN_append stop_l_4_4 stop_l_4_5)))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 126 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w282,w3,w5,w186,w163,w49],[w3,w5,w283,w163,w49],[w1,w5,w284,w186,w206,w49],[w1,w5,w285,w206,w49],[w1,w5,w187,w186,w206,w49],[w183,w176,w1,w5,w186,w206],[w183,w207,w3,w12,w163,w222],[w207,w3,w5,w186,w163,w49],[w183,w207,w3,w1,w186,w12],[w223,w183,w207,w3,w1,w12],[w223,w183,w207,w3,w1],[w183,w190,w3,w5,w186,w163],[w3,w5,w188,w163,w49],[w183,w3,w1,w5,w12,w188],[w6,w5,w284,w186,w163,w49],[w6,w5,w187,w186,w163,w49],[w189,w6,w1,w5,w12,w49],[w183,w6,w176,w5,w186,w163],[w208,w176,w5,w12,w163,w222],[w176,w209,w5,w186,w163,w49],[w208,w176,w1,w5,w186,w12],[w223,w208,w176,w1,w5,w12],[w223,w208,w176,w1,w5],[w3,w286,w5,w186,w163,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 145 [5585827471856201085,882976780179971149,14608481116568244447,2273063730167122688,646749041466345713,144057809723215004,17374747703465082415,14821903959248805760,2283883407774654397,18095353050705136433,15956499002878187277,8133390545684657878,11478634545990711806,3952117335942970059,920690187063566219,4032057639890009247,9208819848178036943,12389673483359084483,3741342425486728619,16073893661000817613,597553690784]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w208,w3,w5,w186,w163,w49],[w3,w209,w186,w163,w49,w224],[w3,w209,w12,w210,w49,w222],[w85,w3,w209,w186,w163,w49],[w215,w3,w209,w5,w49],[w223,w213,w1,w5,w287,w49],[w223,w193,w1,w5,w287,w49],[w223,w183,w176,w1,w5,w287],[w223,w176,w1,w5,w287,w224],[w211,w212,w5,w12,w49,w222],[w190,w212,w5,w186,w163,w49],[w1,w212,w5,w12,w188,w49],[w213,w212,w5,w12,w163,w222],[w213,w1,w212,w5,w186,w12],[w223,w213,w1,w212,w5,w12],[w223,w213,w1,w212,w5],[w2,w212,w5,w186,w163,w49],[w176,w212,w5,w186,w163],[w288,w176,w1,w212,w5],[w214,w176,w1,w212,w12],[w3,w289,w212,w5,w49],[w290,w3,w5,w186,w163,w49],[w183,w3,w212,w5,w186,w163],[w214,w3,w212,w163,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 165 [17121399275657885873,1124663032750600863,17371470209942862002,16635282526728744224,18050173294457076400,1128137479769158424,13602013786730887412,17777594232525931462,13195398413428943680,7886351818154360264,7916262570500918062,15759237767834816744,15414922943070057170,17784942246973780690,15761116214273600985,14604551968323779510,3401045770034130381,10022956750809446099,13382930871210925963,15905791091773388984,14648885275168209078,30]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w215,w3,w212,w5,w49],[w183,w3,w212,w5,w12,w291],[w223,w13,w183,w3,w212,w5],[w183,w3,w212,w5,w292,w222],[w7,w213,w5,w186,w163,w49],[w293,w213,w1,w5,w12,w49],[w7,w225,w5,w186,w12,w49],[w223,w7,w225,w5,w12,w49],[w223,w7,w225,w5,w49],[w216,w5,w12,w163,w49,w222],[w216,w1,w5,w186,w12,w49],[w223,w216,w1,w5,w12,w49],[w223,w216,w1,w5,w49],[w7,w193,w5,w186,w163,w49],[w293,w193,w1,w5,w12,w49],[w217,w176,w5,w12,w163,w222],[w183,w7,w176,w5,w186,w163],[w214,w7,w176,w163,w49],[w217,w176,w1,w5,w186,w12],[w223,w217,w176,w1,w5,w12],[w223,w217,w176,w1,w5],[w183,w293,w176,w1,w5,w12],[w293,w176,w1,w5,w12,w224],[w217,w3,w5,w186,w163,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 148 [3679226201768244171,1090138556594339267,17372673907429863698,11208185073617306157,13524515339546430428,14544890482306246875,13817834592765160703,4268123665936217014,13166571486702713391,16356246860116064726,14901788528163487279,17920420550977513981,7893556272342724080,10020066391101381531,14608194825283616159,1109641063822060028,12912331283276413631,17053744203931434686,15618095977983597403,14]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w189,w2,w1,w12,w49],[w294,w3,w5,w186,w163,w49],[w223,w79,w1,w5,w295],[w223,w1,w5,w296,w49],[w223,w1,w5,w297,w295],[w298,w1,w5,w295,w49,w222],[w223,w1,w299,w5,w49],[w223,w1,w5,w300,w49],[w223,w301,w1,w5,w295,w49],[w223,w302,w176,w1,w5],[w303,w1,w12,w304,w49],[w223,w1,w5,w304,w49],[w183,w3,w1,w5,w12,w305],[w3,w1,w5,w240,w186,w49],[w189,w3,w1,w5,w163,w49],[w3,w1,w5,w245,w240,w49],[w183,w207,w176,w12,w163,w222],[w207,w176,w5,w186,w163,w49],[w183,w207,w176,w1,w186,w12],[w223,w183,w207,w176,w1,w12],[w223,w183,w207,w176,w1],[w207,w176,w218,w5,w12,w49],[w207,w176,w218,w5,w49],[w1,w5,w187,w186,w219,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 204 [3251037070588631853,11172442682909601085,8178425675856796,7894192006160403275,2179018113863596859,12817521595945553293,2264679487771688159,3386772046207619312,7870950114935563006,7854873617285221852,15483288027965176637,13533052708555136504,12839519501367328446,6989060917449063355,12950716055377130767,17451260591323938243,11467323471346738205,10033913467305509068,14181219085800634067,3445867228486957567,9291242145137496563,14808108321897050143,18001976432415339279,16099107219076747025,4746774019241851457,7750968803813223818,13164056382212593771,10446397311690391254,14853679844939657247,461116508928]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w223,w1,w5,w187,w219,w49],[w183,w176,w1,w5,w186,w219],[w223,w183,w176,w1,w5,w219],[w223,w176,w1,w5,w219,w224],[w1,w5,w187,w306,w219,w49],[w307,w1,w5,w187,w219,w49],[w183,w1,w5,w219,w222,w308],[w183,w176,w1,w5,w306,w219],[w307,w183,w176,w1,w5,w219],[w307,w176,w1,w5,w219,w224],[w309,w5,w186,w12,w49],[w223,w309,w5,w12,w49],[w223,w309,w5,w49],[w183,w190,w221,w5,w186,w12],[w223,w183,w190,w221,w5,w12],[w223,w183,w190,w221,w5],[w221,w5,w12,w188,w49],[w185,w5,w12,w163,w49,w222],[w183,w185,w1,w12,w222],[w185,w1,w5,w186,w12,w49],[w223,w185,w1,w5,w12,w49],[w223,w185,w1,w5,w49],[w183,w190,w187,w12,w163,w222],[w190,w5,w187,w186,w163,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 181 [12763073299564518459,3665649473636972138,13310405564239199056,15043830604702070472,805479870768136930,795794409875320078,15234953182110888813,11762769791696890422,14702841890262867162,3678909908739099421,15068782608498269597,2174406263189984982,12891488029372555212,16767921257488380080,14952229693272326384,17349399780732666099,6165695856062221448,11741926250767178972,11343278356710779707,14110057111221615887,18316084506816007616,15578759501041356258,16105767238612519158,14432818]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w183,w190,w1,w187,w186,w12],[w223,w183,w190,w1,w187,w12],[w223,w183,w190,w1,w187],[w1,w5,w187,w12,w188,w49],[w189,w190,w1,w5,w12,w49],[w310,w1,w5,w187,w12,w49],[w190,w218,w5,w187,w12,w49],[w310,w1,w5,w187,w49],[w190,w218,w5,w187,w49],[w190,w1,w5,w311,w49],[w183,w190,w5,w312,w163,w222],[w223,w183,w190,w1,w5,w312],[w313,w183,w190,w1,w5,w12],[w223,w190,w176,w5,w162,w49],[w43,w176,w5,w12,w188,w49],[w43,w310,w176,w5,w49],[w183,w190,w176,w5,w186,w163],[w176,w5,w188,w163,w49],[w183,w176,w1,w5,w12,w188],[w183,w310,w176,w1,w5,w12],[w183,w190,w176,w218,w5,w12],[w183,w310,w176,w1,w5],[w183,w190,w176,w218,w5],[w310,w176,w1,w5,w12,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 251 [11022616024354520495,17374870817365160223,9294922618341166865,11370970111320928014,3450589438222081949,3314584039643279566,3665775262946156467,11023178971516433111,1111046860817841148,8439181459853380809,13890150387760696939,11744186877191704013,7758483683474746811,1133489555662880031,10065494577274484409,15471748248145285624,2273810799219560958,4280379773894004989,7417727014485584747,17370249826501064303,17514769911253970704,17515939262568214465,1056607845681937458,12311976798873954828,3310620689248284141,16072904284711127939,10046922798709265489,7885200883758035167,17343164549766738143,12748202698649613101,6480878588213015429,14780439921901523423,2264303644376550826,1084949484771676657,14055506773293171656,18361430832926749635,3314323935737995821,12300935610688814307,43947]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w190,w176,w218,w5,w12,w224],[w310,w176,w1,w5,w224],[w190,w176,w218,w5,w224],[w314,w176,w1,w12,w49],[w176,w192,w12,w163,w224,w222],[w183,w176,w192,w12,w163,w222],[w176,w192,w5,w186,w163,w49],[w183,w176,w1,w192,w186,w12],[w223,w183,w176,w1,w192,w12],[w223,w183,w176,w1,w192],[w223,w176,w1,w192,w12,w224],[w223,w176,w1,w192,w224],[w208,w176,w192,w12,w163,w222],[w176,w192,w186,w163,w49],[w208,w176,w1,w192,w186,w12],[w223,w208,w176,w1,w192,w12],[w223,w208,w176,w1,w192],[w223,w193,w1,w5,w315,w49],[w223,w183,w176,w1,w5,w315],[w223,w176,w1,w5,w315,w224],[w226,w225,w5,w186,w12,w49],[w223,w226,w225,w5,w12,w49],[w223,w226,w225,w5,w49],[w316,w5,w12,w194,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 208 [3712197249367347019,12333946209276226668,12261893117915624751,1220773651102540463,1094654891908002575,18364869013111017715,4360345941835976592,15985207816274236175,14110582181676110803,4818630422562916048,15240052551824941952,14181208294578583734,1095285431999421692,14780305800320573919,4527859054253691151,3319431235242102542,3832373054753928495,7884952186744148211,13174949992404668269,3951573339922282200,14721197827049614812,17362277908602668751,18217591681622740509,12747118121969590032,13478022219245706042,15042250160662625200,15043940318677354969,12126990562]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w183,w226,w193,w12,w163,w222],[w226,w193,w5,w186,w163,w49],[w183,w226,w193,w1,w186,w12],[w223,w183,w226,w193,w1,w12],[w223,w183,w226,w193,w1],[w193,w1,w5,w12,w194,w49],[w317,w193,w1,w5,w12,w49],[w183,w226,w176,w5,w186,w163],[w176,w5,w194,w163,w49],[w214,w226,w176,w163,w49],[w183,w176,w1,w5,w12,w194],[w183,w317,w176,w1,w5,w12],[w317,w176,w1,w5,w12,w224],[w109,w176,w225,w5,w186,w12],[w223,w109,w176,w225,w5,w12],[w223,w109,w176,w225,w5],[w176,w225,w1,w227,w12,w222],[w176,w225,w1,w5,w12,w318],[w223,w60,w176,w225,w1,w5],[w176,w225,w5,w12,w319,w49],[w223,w176,w225,w1,w5,w239],[w183,w176,w1,w5,w186,w320],[w223,w183,w176,w1,w5,w320],[w176,w1,w5,w321,w320,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 153 [10055685362064339871,11312391133427595443,1098016425407393547,9293194332076998911,18220672593714868511,878415137379183889,10030501378769352911,10025562180397430223,15124052290924109583,16130501852228269782,13174949992404825922,13174947457837610712,12745026253429855412,17637128642208773850,13092873137052376988,3803523809497266869,16072235041265237645,14288586756913492065,9520389997151435446,7800791645898496925,12389680531468509099,12971325386086]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w176,w1,w5,w320,w49,w322],[w229,w183,w176,w1,w320,w222],[w228,w229,w176,w1,w5,w49],[w183,w176,w1,w5,w323,w320],[w228,w183,w176,w1,w5,w320],[w109,w231,w176,w5],[w183,w176,w324,w5,w12,w325],[w223,w176,w326,w1,w5,w49],[w327,w176,w1,w5,w186,w12],[w223,w327,w176,w1,w5,w12],[w223,w327,w176,w1,w5],[w183,w176,w1,w5,w12,w305],[w183,w316,w176,w5,w12,w319],[w183,w231,w176,w1,w5,w12],[w183,w231,w176,w1,w5,w222],[w223,w183,w231,w176,w1,w5],[w183,w231,w176,w1,w5],[w223,w316,w176,w1,w5,w227],[w230,w231,w176,w1,w5,w49],[w183,w176,w1,w5,w186,w328],[w223,w183,w176,w1,w5,w328],[w223,w176,w1,w5,w328,w224],[w183,w176,w1,w5,w329,w328],[w330,w183,w176,w1,w5,w328]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 131 [3799300559680244491,7689558601865391116,3414571696582754006,5718315681709084374,7328270067840889803,7398162173680800963,15271979946679645215,17591039929630789176,15329144190832254448,1089146144036022969,15754131029777050296,17874695656581810649,16086238069411126656,15045024231101610050,12763197275240804265,13172963791295133290,1642]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w330,w1,w5,w187,w328,w49],[w330,w176,w1,w5,w328,w224],[w331,w198,w1,w49,w222],[w195,w198,w1,w12,w49,w222],[w195,w198,w1,w49,w222],[w198,w197,w1,w12,w222],[w332,w198,w1,w12,w49],[w234,w198,w1,w12,w49],[w198,w1,w186,w12,w49],[w223,w198,w1,w12,w49],[w223,w198,w1,w49],[w223,w60,w333,w1,w187],[w1,w187,w12,w334,w49],[w189,w333,w1,w12,w49],[w183,w176,w1,w5,w12,w334],[w183,w335,w176,w1,w5,w12],[w183,w335,w176,w1,w5],[w335,w176,w1,w5,w12,w224],[w335,w176,w1,w5,w224],[w60,w176,w237,w5,w186,w12],[w60,w176,w237,w5,w222,w336],[w223,w60,w176,w237,w5,w12],[w223,w60,w176,w237,w5,w222],[w223,w60,w176,w237,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 297 [14730542946778009659,15482468244928978797,6985906310218176182,12735272497927609375,18105279476145510077,2158704025857279021,1039157432905878612,14965393335874634463,14723426020990345468,17432520122958221260,2304994647595744353,1526148592143561190,877475344048584719,15037715812937707053,3269891260307074242,13165942449039859501,12664669626291368160,18215969245106064591,860983931177872736,866149028717584237,7722842183518916141,5971609472119549291,17784909210574044614,1526157009592966962,11343965532099239021,13166083154150919277,12740065148721872326,875156249155451359,7898590115487583389,17570469344751681389,14326090521821170951,15042241355458855144,3245954973809433046,15481634720322526494,14110027018801501145,13888739334598739664,15623526648567742150,1292848911602613464,1085643190023727963,5979290671635976945,15068871683409284366,12732214738844174540,17571318193123690480,16438595335]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w223,w176,w237,w5,w12,w239],[w223,w176,w237,w5,w239],[w109,w176,w5,w240,w12,w222],[w109,w176,w5,w187,w186,w163],[w183,w99,w176,w187,w163,w222],[w183,w176,w1,w240,w12,w222],[w183,w176,w1,w187,w186,w163],[w223,w183,w176,w1,w187,w163],[w241,w183,w176,w1,w187,w12],[w99,w176,w5,w240,w49,w222],[w60,w176,w1,w5,w240,w222],[w176,w1,w5,w240,w186,w49],[w223,w176,w1,w5,w240,w49],[w189,w176,w1,w5,w163,w49],[w242,w176,w1,w187,w163,w222],[w241,w176,w1,w164,w187,w49],[w183,w176,w1,w240,w163,w222],[w183,w176,w1,w240,w222],[w183,w176,w1,w187,w243,w163],[w241,w183,w176,w1,w187,w163],[w241,w183,w176,w1,w187],[w176,w1,w5,w240,w243,w49],[w241,w176,w1,w5,w240,w49],[w244,w176,w5,w240,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 114 [17893610137542499595,16086029513867970077,13353981299217464417,3313751349201596616,3313333069179372437,3665802369417985973,15069027799302221304,3310760616147627513,17965667200501092277,2446051787597266722,16090065957524802796,14919313560561824321,13800923385009876476,17393710159570853730,6856217995327250144,13782754232973125118,17393710211055714547,17097907255807512391,9295165202486446095,1224631375005421549,17756591817384444447,40034082]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w176,w1,w5,w245,w240,w49],[w246,w176,w1,w5,w240,w49],[w337,w176,w338,w5,w49,w222],[w99,w339,w176,w1,w187,w222],[w340,w183,w176,w1,w187],[w183,w99,w176,w187,w325],[w223,w176,w1,w5,w187,w168],[w189,w109,w176,w1,w5,w12],[w183,w176,w1,w187,w341,w12],[w340,w183,w176,w1,w187,w12],[w183,w99,w176,w1,w187,w186],[w223,w183,w99,w176,w1,w187],[w183,w176,w342,w1,w12],[w183,w176,w343,w1,w187,w12],[w183,w176,w343,w1,w187],[w183,w176,w1,w187,w12,w319],[w189,w183,w176,w1,w12],[w183,w344,w176,w1,w187,w222],[w183,w176,w1,w218,w187,w12],[w183,w176,w1,w218,w187,w222],[w223,w183,w176,w1,w218,w187],[w183,w176,w1,w218,w187],[w176,w247,w1,w5,w12,w49],[w176,w247,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 177 [4746528071442719455,3402221004897267186,18090729359728961010,7812761285572026240,6913305631947552783,2298512241872908526,7059595513932277238,5043713134303247967,15264605380475761423,12733022016671629507,17874600201597976824,4412702974591315941,8205344163734838107,15266745228042951128,1098207185826330035,18329381777866326267,4398676579540753280,7124665121151487806,3314191215809757429,17826056020096400742,4433281434171412096,18379050401707191055,16572982681375073069,18090820031074070559,12752332532762959792,15131284529424825103,17456479324771607263,18357307460118319057,17456478894723951825,15127889188772503505,18135908816791469343,38445]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w345,w176,w1,w5,w311],[w248,w176,w5,w12,w163,w222],[w109,w193,w176,w5,w186,w163],[w183,w99,w193,w176,w163,w222],[w183,w193,w176,w1,w186,w163],[w223,w183,w193,w176,w1,w163],[w241,w183,w193,w176,w1,w12],[w183,w176,w249,w1,w163,w222],[w241,w176,w249,w1,w5,w49],[w193,w176,w1,w250,w163,w222],[w241,w257,w193,w176,w1,w49],[w183,w193,w176,w1,w243,w163],[w241,w183,w193,w176,w1,w163],[w241,w183,w193,w176,w1],[w346,w99,w193,w176,w1,w222],[w340,w183,w193,w176,w1],[w183,w99,w193,w176,w325],[w248,w176,w5,w12,w222,w325],[w248,w176,w1,w5,w186,w12],[w223,w248,w176,w1,w5,w12],[w223,w248,w176,w1,w5],[w193,w176,w347,w12,w222,w325],[w193,w176,w1,w347,w186,w12],[w223,w193,w176,w1,w347,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 125 [1220773722944416571,10092831814543293757,14900927082553752460,5443508770940792318,17359333433379064971,18003754815765749562,7406468246118839853,2264694249813140191,1081421787627880690,2270078230292655832,1075518020208493040,10016560515658151951,16094510603073625870,12335628529447169378,13453113214852512015,17946616903542452474,3527930228327518000,16356563250649979739,18107844648919692047,844]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w223,w193,w176,w1,w347],[w183,w193,w176,w1,w341,w12],[w340,w183,w193,w176,w1,w12],[w183,w99,w193,w176,w1,w186],[w223,w183,w99,w193,w176,w1],[w183,w193,w176,w343,w1,w12],[w183,w193,w176,w343,w1],[w183,w193,w176,w1,w12,w319],[w183,w344,w193,w176,w1,w222],[w183,w193,w176,w1,w218,w12],[w183,w193,w176,w1,w218,w222],[w223,w183,w193,w176,w1,w218],[w183,w193,w176,w1,w218],[w183,w176,w1,w348,w186,w12],[w223,w183,w176,w1,w348,w12],[w223,w183,w176,w1,w348],[w349,w176,w1,w5,w308],[w183,w176,w1,w5,w186,w74],[w223,w183,w176,w1,w5,w74],[w223,w176,w1,w5,w74,w224],[w183,w176,w1,w5,w350,w74],[w351,w183,w176,w1,w5,w74],[w351,w176,w1,w5,w74,w224],[w351,w176,w1,w5,w352,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 116 [18157108453511855375,1083976609955003709,17469990219804095688,11380028828793966337,15568664567677271357,5899575839770669241,1125057612737118463,1126737532437917944,1130683946393067224,9290960124699935227,17874507576889110559,13454058245794319488,11330303483444195578,3697724739359034187,7691884264858645775,7689549769994842582,30033943612535254]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w79,w176,w5,w186,w12,w163],[w79,w176,w5,w186,w163],[w223,w79,w176,w5,w12,w163],[w79,w176,w5,w12,w243,w163],[w241,w79,w176,w5,w12,w163],[w79,w176,w218,w5,w12,w222],[w223,w79,w176,w218,w5,w12],[w79,w176,w218,w5,w12],[w79,w176,w218,w5,w222],[w223,w79,w176,w218,w5],[w79,w176,w218,w5],[w183,w176,w26,w5,w186,w163],[w223,w183,w176,w26,w5,w163],[w260,w353,w5,w163,w49,w222],[w260,w176,w5,w163,w354,w222],[w260,w176,w253,w5,w163,w222],[w260,w176,w5,w163,w224,w222],[w183,w260,w176,w5,w163,w222],[w183,w176,w26,w5,w243,w163],[w241,w183,w176,w26,w5,w163],[w355,w26,w163,w49],[w241,w176,w26,w5,w163,w224],[w241,w176,w26,w5,w165,w49],[w223,w176,w26,w5,w168]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 171 [14398227764072296317,10024463164799764432,5408274345242692364,1012216026859572748,3526690002248499679,4340586088667864284,2161395020763827212,6777051152545287208,2093079937413823548,2151608019697390351,14902924097181519372,17502044523927227853,881593079100619824,14924433134434704604,3535197665668675774,17739107979946168125,10061297253584517338,4575955251531681675,7971599629915041984,10024635297808042635,4577869129850275375,1026491270557798272,67431641996]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w109,w176,w289,w5],[w183,w176,w289,w1,w5,w12],[w183,w176,w26,w218,w5,w12],[w183,w176,w289,w1,w5],[w183,w176,w26,w218,w5],[w176,w289,w1,w5,w12,w224],[w79,w176,w218,w5,w12,w49],[w176,w26,w218,w5,w12,w224],[w176,w356,w289,w1,w5,w49],[w109,w176,w289,w5,w49],[w176,w289,w1,w5,w224],[w79,w176,w218,w5,w49],[w176,w26,w218,w5,w224],[w1,w5,w12,w357,w49],[w1,w5,w358,w256,w49],[w1,w5,w358,w359,w49],[w1,w5,w297,w12,w256],[w183,w360,w5,w12,w222,w325],[w183,w360,w5,w12,w325],[w183,w360,w1,w5,w186,w12],[w223,w183,w360,w1,w5,w12],[w223,w183,w360,w1,w5],[w254,w1,w5,w12,w49],[w203,w5,w12,w163,w224,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 218 [14826076201273051626,1106755273380244928,12258424271406354939,18090943206441155343,18090827890289306864,9294039508767809489,12890374225838935868,2159809498350070453,14173199521352453912,11586181820252360579,7130059338020792844,3671295632639987693,13455365270053910847,18064213717992321274,14448607287771336624,3530492133268897984,17127458072570348303,17370333129661806863,17370296848921607344,15045135732866779312,13023795232604868813,14756624313160360132,15122186777043252668,13040693697259886721,8277418264159271950,17357386662407029696,16058105441849982002,13889639813165472209,16113143866981311216,582985200128610418]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w183,w203,w5,w12,w163,w222],[w203,w5,w186,w163,w49],[w183,w203,w1,w5,w186,w12],[w223,w183,w203,w1,w5,w12],[w223,w183,w203,w1,w5],[w223,w203,w1,w5,w12,w224],[w223,w203,w1,w5,w224],[w223,w183,w176,w1,w5,w162],[w223,w176,w103,w5,w162,w49],[w223,w176,w1,w5,w162,w224],[w176,w129,w5,w186,w163],[w176,w129,w5,w12,w291],[w223,w13,w176,w129,w5],[w176,w129,w5,w292,w222],[w183,w43,w176,w5,w186,w163],[w242,w176,w1,w5,w186,w163],[w242,w176,w1,w5,w12,w243],[w241,w242,w176,w1,w5,w12],[w183,w176,w1,w164,w186,w163],[w183,w176,w1,w164,w12,w243],[w241,w183,w176,w1,w164,w12],[w242,w176,w1,w5,w186,w12],[w223,w242,w176,w1,w5,w12],[w223,w242,w176,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 157 [7884996966157295523,8277487942737161523,15481324782668835313,5484817453349651254,15052086455944819516,17374625614468554289,1220773527852298193,1108727936876346655,15119447010919310077,6573766386700937916,12839589872148869942,10043863591203857144,3976101652350940719,4304231174835404851,17116891325655875646,7049736327869806771,15758616740763175734,13454058249011906145,15399411582932075466,3292]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w183,w176,w1,w164,w186,w12],[w223,w183,w176,w1,w164,w12],[w223,w183,w176,w1,w164],[w255,w1,w5,w186,w163,w49],[w241,w255,w1,w5,w12,w49],[w176,w1,w5,w250,w186,w163],[w241,w176,w1,w5,w250,w12],[w257,w183,w176,w1,w186,w163],[w241,w257,w183,w176,w1,w12],[w257,w1,w5,w256,w163,w49],[w215,w257,w176,w1,w5,w49],[w183,w176,w361,w5,w186,w163],[w183,w176,w362,w5,w186,w163],[w223,w183,w176,w362,w5,w163],[w363,w176,w1,w5,w250,w222],[w257,w183,w363,w176,w1,w222],[w241,w183,w363,w176,w1,w5],[w241,w242,w176,w1,w5],[w241,w183,w176,w1,w164],[w241,w255,w1,w5,w49],[w364,w176,w1,w5,w250,w163],[w241,w176,w1,w5,w250],[w365,w176,w1,w5,w163,w49],[w257,w258,w176,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 156 [14608188910696646220,11357252521949553603,802190982855717407,18307004071961122205,10031962675570501421,14174665052941415135,2519045869946020336,14054686799821033951,13218873268153218224,17922272549948487864,2137143650932722672,11598034887580728461,7812770004737997995,9683798899260576447,17560589191921860312,17617879427012632321,2159602326681452291,11599223910252556085,4606316952560839492,4266349158872942800,11596991208049736207,8277393042889536223,9]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w257,w183,w364,w176,w1,w163],[w241,w257,w183,w176,w1],[w183,w366,w176,w5,w163,w222],[w183,w176,w362,w5,w243,w163],[w241,w183,w176,w362,w5,w163],[w223,w367,w176,w1,w5],[w368,w176,w1,w5,w347],[w303,w349,w176,w1],[w251,w176,w1,w5,w12],[w176,w1,w5,w369],[w183,w370,w5,w12,w325],[w183,w370,w5,w12,w222,w325],[w183,w370,w1,w5,w186,w12],[w223,w183,w370,w1,w5,w12],[w223,w183,w370,w1,w5],[w223,w371,w183,w176,w1,w5],[w183,w176,w1,w5,w186,w372],[w223,w183,w176,w1,w5,w372],[w183,w176,w1,w5,w373,w372],[w374,w183,w176,w1,w5,w372],[w183,w176,w1,w5,w12,w375],[w183,w176,w362,w5,w12,w319],[w183,w176,w376,w1,w5,w12],[w183,w176,w362,w218,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 191 [13310592601723288079,4340376176950819002,17617879364477707974,4543713962104929283,17566443777969140912,16999946196710304515,12339243118717786931,14702858382716124587,14725588099359755325,5834611044921551677,6821613730128563083,4398622154044257551,15264035242384244059,1007311939529543155,4466197178223639979,12330486043700362045,11321674996480961707,14108457379821211549,5493449461306872275,13966559280581835293,15121356724970771395,13767306479238818492,15450362427877742186,18206834505093514417,325092038747]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w183,w176,w376,w1,w5,w222],[w183,w176,w362,w218,w5,w222],[w223,w183,w176,w376,w1,w5],[w183,w176,w376,w1,w5],[w223,w183,w176,w362,w218,w5],[w183,w176,w362,w218,w5],[w260,w178,w26,w5,w186,w49],[w252,w260,w178,w26,w5,w49],[w178,w289,w103,w5,w49],[w223,w1,w5,w377,w49],[w3,w378,w5,w186,w163,w49],[w223,w3,w1,w5,w352,w179],[w351,w79,w3,w1,w5,w352],[w351,w3,w1,w5,w352,w179],[w183,w3,w103,w5,w186,w74],[w3,w5,w74,w276,w49],[w351,w183,w3,w1,w5,w352],[w351,w3,w1,w5,w352,w224],[w183,w3,w67,w5,w186,w163],[w3,w5,w275,w163,w49],[w183,w3,w1,w5,w12,w275],[w183,w3,w67,w218,w5,w12],[w183,w3,w67,w218,w5,w222],[w223,w183,w3,w67,w218,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 107 [12370099675585276957,17424939239291868867,1130683950402572208,14632175058795546319,17565103003860286774,17364489540793470896,3312150346048196367,7785649157709990839,15208561594010296172,15470800351593675454,14496944111714694866,12718692068289524933,914786770975675572,14183200497266569695,4746668238826347705,31]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w183,w3,w67,w218,w5],[w3,w67,w218,w5,w12,w224],[w3,w67,w218,w5,w224],[w79,w3,w289,w5,w163,w49],[w241,w379,w3,w26,w5,w49],[w79,w3,w380,w5,w163,w49],[w79,w381,w3,w5,w165,w163],[w241,w79,w3,w26,w5,w165],[w79,w3,w356,w289,w1,w5],[w79,w3,w59,w5,w186,w163],[w215,w79,w3,w5,w163,w49],[w215,w79,w3,w5,w49],[w79,w3,w5,w186,w165,w163],[w79,w3,w218,w59,w5,w12],[w79,w3,w218,w59,w5,w222],[w223,w79,w3,w218,w59,w5],[w79,w3,w218,w59,w5],[w85,w79,w3,w218,w5,w12],[w85,w79,w3,w218,w5],[w264,w3,w382,w5,w49],[w264,w3,w5,w12,w261,w49],[w264,w3,w289,w5,w49],[w264,w383,w5,w186,w12,w49],[w223,w264,w383,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 141 [1130952228018425148,17302743966199820792,8277505193124355872,17608869978275585532,17514440805323050784,2161009699132215072,1130952228017934120,13943068683078303507,10020931229147271408,11204137964845658495,3314019372052763151,17811159349116211175,17349225659034424079,15208410694955097136,2160955826119768247,868122648667593972,1004882462878155279,18288118489769250666,15505316338677714689,17514459420786102028,4396058727777767169,12522999000943283164,9430275582933995484,16032444352]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w223,w264,w383,w5,w49],[w260,w3,w5,w261,w163,w49],[w260,w266,w26,w5,w186,w49],[w260,w3,w5,w261,w49],[w260,w3,w289,w5,w49],[w215,w257,w3,w26,w5,w49],[w3,w26,w289,w5,w165,w49],[w3,w26,w186,w163,w267,w49],[w241,w3,w26,w12,w267,w49],[w280,w3,w26,w186,w163,w49],[w215,w3,w26,w5,w165,w49],[w3,w253,w5,w163,w179,w222],[w241,w3,w26,w253,w5,w49],[w260,w3,w5,w384,w49,w222],[w252,w260,w266,w26,w5,w49],[w385,w379,w3,w26,w5,w49],[w379,w260,w3,w5,w49,w386],[w385,w3,w26,w253,w5,w49],[w260,w269,w5,w163,w49,w222],[w260,w270,w164,w5,w49,w222],[w387,w3,w253,w5,w163,w222],[w260,w3,w5,w210,w49,w222],[w241,w183,w3,w26,w5,w165],[w3,w26,w5,w163,w49,w388]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 102 [10840125411677682602,9430294565415279836,14669589267025543361,12520428180085595306,9158063317410106265,10031818703474064305,12741459459590590427,16103171133130088697,15490332275255279218,9046284800195854092,1229247475608502655,9430397427901723857,13311048603111911892,3300394888902836]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w3,w26,w380,w5,w165,w49],[w381,w3,w26,w163,w267,w49],[w389,w3,w26,w163,w267,w49],[w241,w3,w26,w165,w267,w49],[w241,w3,w26,w267,w49],[w280,w389,w3,w26,w163,w49],[w241,w280,w3,w26,w165,w49],[w241,w3,w26,w5,w384,w49],[w241,w3,w26,w5,w165,w179],[w241,w3,w26,w5,w165,w224],[w241,w3,w26,w5,w210,w49],[w241,w3,w26,w5,w390,w49],[w183,w3,w289,w103,w5,w12],[w183,w3,w289,w103,w5],[w3,w289,w103,w5,w12,w224],[w3,w289,w103,w5,w224],[w178,w26,w391,w5,w49],[w183,w3,w356,w289,w1,w5],[w3,w26,w392,w5,w12,w49],[w3,w356,w289,w1,w5,w179],[w3,w356,w289,w1,w5,w224],[w393,w271,w3,w26,w5,w49],[w271,w3,w26,w5,w272,w49],[w3,w26,w392,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 104 [1949971758735890426,12749938000846228363,1081976952401752335,1085632392403874753,5709592050274120889,2159954513884149951,17364507083353821480,18095377479967403116,7795998201583177522,3360547003890339692,1147593177591123724,15127811308053918907,7506928886689340703,2158291912546708239,1094641958169677661,759992094971]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w394,w1,w5,w186,w163,w49],[w241,w394,w1,w5,w12,w49],[w241,w394,w1,w5,w49],[w99,w394,w1,w5,w186,w49],[w394,w343,w1,w5,w49],[w273,w59,w5,w186,w163,w49],[w273,w5,w186,w163,w49,w224],[w273,w5,w12,w210,w49,w222],[w85,w273,w5,w186,w163,w49],[w183,w273,w5,w186,w163,w49],[w214,w273,w163,w49],[w215,w273,w5,w49],[w223,w183,w3,w103,w5,w162],[w223,w3,w103,w5,w162,w224],[w223,w3,w1,w59,w162,w224],[w223,w395,w1,w5,w162,w49],[w223,w3,w396,w5,w162,w49],[w223,w397,w1,w5,w162,w49],[w223,w3,w398,w5,w162,w49],[w203,w129,w5,w186,w163,w49],[w3,w129,w59,w5,w186,w163],[w183,w3,w129,w5,w186,w163],[w215,w3,w129,w5,w49],[w203,w129,w5,w186,w163]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 156 [1097564853066315551,4337231314806879924,1080935347481157483,1005380060926104276,1670264480474057610,16102671031220155245,11226186585632348290,11198759818736308123,14636306395559795693,14666969914071018782,16419049150625211166,15371874946937331953,13175477672598548675,1124716699065040600,5425691427851778226,16135568698564099787,15136336235622970226,3414557752048820478,13159262122304037618,7131647066097279736,3311098947815485323,152]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w203,w129,w5,w12,w291],[w223,w13,w203,w129,w5],[w203,w129,w5,w292,w222],[w274,w3,w129,w5,w12,w222],[w3,w67,w129,w5,w186,w163],[w205,w129,w5,w12,w163,w222],[w102,w3,w129,w5,w186,w163],[w214,w3,w129,w163],[w215,w3,w129,w5],[w3,w1,w129,w5,w12,w275],[w205,w129,w5,w12,w222,w325],[w205,w1,w129,w5,w186,w12],[w223,w205,w1,w129,w5,w12],[w223,w205,w1,w129,w5],[w43,w176,w391,w5,w49],[w3,w204,w12,w163,w224,w222],[w3,w204,w5,w186,w163,w49],[w183,w124,w3,w5,w186,w163],[w214,w124,w3,w163,w49],[w183,w3,w103,w399,w186,w163],[w3,w5,w399,w276,w163,w49],[w183,w102,w3,w103,w186,w163],[w102,w3,w5,w276,w163,w49],[w102,w400,w5,w186,w163,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 140 [9430320137795993651,4544111263129254841,16099234741600432131,801530281809722242,14684037110100261919,17056796114710924187,9136429486004496563,17144555026112851443,3314580931480515087,17296373142908587208,17946565226497031152,868820738759266049,11208852739656176618,2674567247808356251,13021232438172425020,10055251363454442684,17994336497020116891,14671334328881586172,9430319602205708187,2161087]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w205,w5,w12,w163,w224,w222],[w102,w205,w5,w186,w163,w49],[w183,w205,w5,w12,w163,w222],[w205,w5,w186,w163,w49],[w102,w3,w164,w186,w163,w49],[w257,w102,w3,w186,w163,w49],[w183,w102,w3,w5,w186,w163],[w215,w102,w3,w5,w163,w49],[w215,w102,w3,w5,w49],[w242,w3,w103,w5,w186,w163],[w183,w3,w103,w164,w186,w163],[w183,w3,w103,w164,w12,w243],[w241,w183,w3,w103,w164,w12],[w3,w164,w5,w276,w163,w49],[w257,w183,w3,w103,w186,w163],[w257,w3,w5,w276,w163,w49],[w215,w257,w3,w103,w5,w49],[w215,w3,w62,w5,w49],[w401,w1,w164,w5,w186,w49],[w183,w3,w1,w164,w186,w165],[w3,w1,w164,w186,w267,w49],[w401,w1,w5,w402,w163,w49],[w214,w257,w401,w1,w163,w49],[w215,w257,w401,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 140 [16071427295833789151,3313558458193869954,12913745179758652697,16071427295786153689,15481324782842466706,13380415160009300406,16108050924229025561,5466414794699026834,17632914784940781899,7916238489494150944,13912198833062628828,1003473826851176640,13983566389614451595,12649232276760345020,5448118920875019765,13091727919147167939,11262677154118119916,16209069836015301391,18066174372647607947,3434877558432185378,3195746]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w403,w1,w5,w186,w163,w49],[w241,w403,w1,w5,w12,w49],[w214,w401,w1,w163,w49],[w215,w404,w3,w1,w5,w49],[w215,w3,w1,w5,w250,w49],[w215,w257,w3,w1,w59,w49],[w215,w257,w183,w3,w1,w49],[w3,w59,w5,w275,w163,w49],[w405,w59,w5,w186,w163,w49],[w3,w59,w5,w406,w163,w49],[w215,w407,w3,w1,w5,w49],[w183,w408,w5,w186,w163,w49],[w215,w183,w3,w1,w5,w165],[w215,w3,w1,w5,w267,w49],[w268,w3,w1,w5,w163,w49],[w389,w183,w3,w1,w164,w165],[w389,w3,w1,w164,w267,w49],[w409,w401,w1,w5,w49],[w241,w403,w1,w5,w49],[w241,w183,w3,w362,w5,w165],[w241,w3,w362,w5,w165,w49],[w241,w183,w3,w1,w165,w267],[w241,w280,w183,w3,w1,w165],[w279,w3,w1,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 115 [6155255822972667679,7885146689176013926,2157447108183056140,4958692738789649279,1518861885613498564,16112716034631758559,13677866517046016160,18210503902221452473,13309912960398625641,4048160680338742260,12369281184374164461,4296645421539502916,2519401924759303183,4543019579645586244,6426071790878803440]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_27 : List (List Nat) := [[w241,w3,w1,w410,w267,w49],[w241,w411,w1,w5,w165,w49],[w280,w281,w1,w163,w49,w222],[w241,w280,w404,w3,w1,w49],[w241,w281,w1,w5,w165,w49],[w223,w1,w5,w412,w49],[w223,w3,w1,w204,w12,w224],[w223,w3,w1,w204,w224],[w183,w3,w1,w399,w12,w276],[w183,w3,w103,w218,w399,w12],[w183,w3,w103,w218,w399,w222],[w223,w183,w3,w103,w218,w399],[w183,w3,w103,w218,w399],[w223,w183,w102,w3,w1,w134],[w183,w102,w3,w134,w222,w325],[w183,w102,w3,w1,w413,w134],[w414,w183,w102,w3,w1,w134],[w183,w102,w3,w1,w12,w276],[w183,w102,w415,w3,w1,w222],[w183,w102,w3,w391,w1,w12],[w183,w102,w3,w103,w218,w12],[w183,w102,w3,w391,w1,w222],[w183,w102,w3,w103,w218,w222],[w223,w183,w102,w3,w391,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_27 : LevelN true stop_T 5 stop_d_5_27 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 56 [17729611087259960031,17565178173192331131,3310940482765832163,3310725856710758224,15840266200575774544,18363091439893880316,18095446789152599217,8965659847095704077,18235602643782009567,2160355295352548529,729041]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_28 : List (List Nat) := [[w223,w183,w102,w3,w103,w218],[w183,w102,w3,w103,w218],[w277,w102,w1,w5,w12,w49],[w102,w205,w218,w5,w12,w49],[w223,w205,w1,w5,w12,w224],[w102,w205,w218,w5,w49,w222],[w223,w102,w205,w218,w5,w49],[w102,w205,w218,w5,w49],[w223,w205,w1,w5,w224],[w183,w205,w1,w5,w186,w12],[w223,w183,w205,w1,w5,w12],[w223,w183,w205,w1,w5],[w205,w218,w5,w12,w49],[w205,w218,w5,w49],[w183,w102,w3,w218,w5,w12],[w183,w102,w3,w218,w5,w222],[w223,w183,w102,w3,w218,w5],[w183,w102,w3,w218,w5],[w102,w3,w218,w5,w12,w224],[w102,w176,w218,w5,w12,w49],[w102,w3,w218,w59,w12,w49],[w183,w102,w3,w218,w12,w49],[w102,w3,w218,w5,w224],[w102,w176,w218,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_28 : LevelN true stop_T 5 stop_d_5_28 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 218 [2247563461631537183,12822328616572400112,142742662290566252,7863550478997007859,17442277479905556143,17786604674788352045,3593627271576906704,17302550479785438704,17348086830925356944,16793792366129581825,1121660325581603009,2377340814076289273,3450586411310813919,14180951017078591742,17983682267772956159,9293902267540836336,2192053528583526415,1726803699207990664,15481566682332713487,9288314065880872670,17946565209304987919,3314317337690705665,8277520655144521609,17829505665477455356,8007664153952522192,17138217424654270711,17874541661749572111,2283882598435170605,9563581953948185056,2252224083842225263,6849448338201182704,3527179891513044468,16056563166704889887,143797233825816830,895209759743858925,2237176895584000012,139646295962747376,7917]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_29 : List (List Nat) := [[w102,w3,w218,w59,w49],[w183,w102,w3,w218,w49],[w183,w3,w1,w5,w276,w134],[w223,w371,w183,w3,w103,w5],[w183,w3,w361,w5,w12,w276],[w183,w3,w103,w5,w186,w372],[w183,w3,w362,w5,w12,w276],[w183,w3,w376,w103,w5,w12],[w183,w3,w376,w103,w5,w222],[w223,w183,w3,w376,w103,w5],[w183,w3,w376,w103,w5],[w374,w183,w3,w1,w5,w352],[w183,w3,w356,w376,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_29 : LevelN true stop_T 5 stop_d_5_29 := levelStep_fast (nl := 126) (nx := stop_x_4) (decHints stop_P 60 [1102709473260139023,4760284933519057138,3526352734628512223,2373431096818844431,2300614199744786959,2277498472368307920,13524823355283944187,14325686196650324219,6566162436848558326,60731]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6))) ++ (((stop_d_5_7 ++ stop_d_5_8) ++ (stop_d_5_9 ++ stop_d_5_10)) ++ ((stop_d_5_11 ++ stop_d_5_12) ++ (stop_d_5_13 ++ stop_d_5_14)))) ++ (((stop_d_5_15 ++ (stop_d_5_16 ++ stop_d_5_17)) ++ ((stop_d_5_18 ++ stop_d_5_19) ++ (stop_d_5_20 ++ stop_d_5_21))) ++ (((stop_d_5_22 ++ stop_d_5_23) ++ (stop_d_5_24 ++ stop_d_5_25)) ++ ((stop_d_5_26 ++ stop_d_5_27) ++ (stop_d_5_28 ++ stop_d_5_29)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append (LevelN_append stop_l_5_3 stop_l_5_4) (LevelN_append stop_l_5_5 stop_l_5_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_7 stop_l_5_8) (LevelN_append stop_l_5_9 stop_l_5_10)) (LevelN_append (LevelN_append stop_l_5_11 stop_l_5_12) (LevelN_append stop_l_5_13 stop_l_5_14)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_15 (LevelN_append stop_l_5_16 stop_l_5_17)) (LevelN_append (LevelN_append stop_l_5_18 stop_l_5_19) (LevelN_append stop_l_5_20 stop_l_5_21))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_22 stop_l_5_23) (LevelN_append stop_l_5_24 stop_l_5_25)) (LevelN_append (LevelN_append stop_l_5_26 stop_l_5_27) (LevelN_append stop_l_5_28 stop_l_5_29)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 709 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w282,w3,w5,w12,w163,w49,w222],[w282,w3,w1,w5,w186,w12,w49],[w223,w282,w3,w1,w5,w12,w49],[w223,w282,w3,w1,w5,w49],[w21,w3,w5,w186,w163,w49],[w416,w3,w1,w5,w49],[w417,w3,w1,w5,w49],[w418,w176,w1,w5,w12,w222],[w203,w418,w1,w5,w12,w222],[w4,w418,w1,w5,w12,w222],[w1,w5,w284,w12,w206,w49,w222],[w4,w1,w5,w186,w206,w49],[w1,w5,w187,w12,w206,w49,w222],[w183,w176,w1,w5,w12,w206,w222],[w176,w1,w5,w186,w206,w49],[w3,w26,w5,w186,w206,w49],[w3,w1,w59,w5,w186,w206,w49],[w183,w3,w1,w5,w186,w206,w49],[w1,w5,w284,w206,w49,w222],[w1,w5,w187,w206,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 442 [8011250066084262493,12956792097361803980,14539509321841332437,12955097900197987253,15192248693403341030,15191586415337387444,15471750205054302658,1023684752534983122,8020120270726450509,11184358963388378428,15337504744072387405,13097512002856998871,13454136558414968547,12753021978108671674,13097512002857406397,16912902171713582819,15925007377606757297,7044127083289411599,3709924342127062182,12666550871220797674,16875968895059140835,13973037402629375936,11593303142009682055,16123144171263346634,12432765679411505871,10212471466736881210,12886596033021480828,14672495956971997690,13454990672870979632,3078971274654608057,16578017958543905984,17295728786496535616,6537733658167291191,12746146454980052581,12871053507821091514,7398195368353819498,3512817309541217491,13527604711430769920,9042589905715837881,13174501503799835579,17561985554035760345,2450047199712484137,13066366734449250150,4683708225906790833,3447140543127981453,1955130750217293598,1031605651485191451,5835738294911324405,4680382478183025611]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w183,w176,w1,w5,w206,w222],[w223,w3,w1,w419,w5,w49],[w223,w3,w1,w5,w420,w49],[w207,w3,w5,w12,w163,w49,w222],[w183,w207,w3,w1,w12,w222],[w207,w3,w1,w5,w186,w12,w49],[w223,w207,w3,w1,w5,w12,w49],[w223,w207,w3,w1,w5,w49],[w183,w190,w3,w5,w12,w163,w222],[w190,w3,w5,w186,w163,w49],[w183,w190,w3,w1,w5,w186,w12],[w223,w183,w190,w3,w1,w5,w12],[w223,w183,w190,w3,w1,w5],[w310,w3,w1,w5,w49],[w6,w5,w284,w12,w163,w49,w222],[w6,w1,w5,w284,w186,w12,w49],[w223,w6,w1,w5,w284,w12,w49],[w223,w6,w1,w5,w284,w49],[w223,w6,w1,w5,w421,w49],[w223,w6,w1,w5,w422,w49],[w6,w5,w187,w12,w163,w49,w222],[w6,w1,w5,w187,w186,w12,w49],[w223,w6,w1,w5,w187,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 489 [18259420269054066022,13046735649852082876,14106698248252601528,13096471786793911238,7739131807247087043,1157538039072222155,4268230864128529664,13114497763016137728,13165811053073492838,13618985353154774630,6739551445541703695,8983692529120517362,18230004075338693884,12812630975787629821,9293881087338017001,4236430248801007503,6664601392788901677,3518807567017966651,4277426760271597419,13166572148525579100,15470663784703185622,6583063306315288852,7723036938786845629,18217319792050507534,5585077038346119385,16488469116669719763,3950563202444369456,18334399941140237723,15553133869896925741,2512905435455933492,17426554735572408760,1025727925338185489,2097852774663527709,2241967916550311219,15707378056760644049,6790053513282915869,12339506111158434652,13483402813323832094,14783895563675810716,13903669714357262600,17345248995624745887,62042749213085632,13905093538922589035,10190515021985573739,1791809051224257387,3725271700225310385,1061649649024348987,3941501708419197884,62200486976961475,4272716260146418108,13527893118299616179,3941611775542946795,12913709856677704523,2309167588796587060,18239352951902112968,946564943160871991,1221438378373619563,230808683]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w223,w6,w1,w5,w187,w49],[w183,w6,w176,w5,w12,w163,w222],[w6,w176,w5,w186,w163,w49],[w183,w6,w176,w1,w5,w186,w12],[w223,w183,w6,w176,w1,w5,w12],[w223,w183,w6,w176,w1,w5],[w6,w3,w289,w5,w49],[w223,w6,w3,w132,w5,w49],[w303,w423,w3,w1,w49],[w3,w1,w5,w424,w49],[w176,w209,w5,w12,w163,w49,w222],[w208,w176,w1,w5,w12,w222],[w176,w1,w209,w5,w186,w12,w49],[w223,w176,w1,w209,w5,w12,w49],[w223,w176,w1,w209,w5,w49],[w3,w286,w5,w12,w163,w49,w222],[w208,w3,w5,w12,w163,w49,w222],[w3,w209,w12,w163,w49,w224,w222],[w85,w3,w209,w12,w163,w49,w222],[w3,w209,w5,w186,w163,w49],[w223,w13,w3,w209,w5,w49],[w3,w286,w5,w12,w49,w222,w325],[w3,w1,w286,w5,w186,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 447 [2238553888609233771,15473171757790193341,12913719756358857427,12740067278961208127,18144208145574076351,2512951742751632363,7172742733594957534,2282037955305530221,13311156941122878130,7691623558644889786,14714217295052123100,14763413057465965372,5433086335076051741,7830541428499488541,2097952008194243613,3692163470186057276,2238002261813619707,15267118984149185969,16118699704534028755,17053931039403740689,12330499173415240426,13487906898282535982,12752293895148907281,3459587731069399823,15883840463080995267,17055956095680382684,13600222044657229380,16915444007171932653,18091499257519662001,14992445218195870689,18045302414591590653,14393698690894791469,16699609960084390337,13310405253842794674,17425446330313985992,789737078045789320,292640211194673916,7870591980309626304,13747816801519743853,7722946777542475466,15912312509818352398,3457507758588356030,15777751132043694837,14973100761493657995,9452477049541438964,3473084058056123275,12615035330035960593,1268831590034390269,14648505119380731087,15046830503184026507,1085716888121377040,14615807724982558418,13667313652935416565,1039]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w223,w3,w1,w286,w5,w12,w49],[w223,w3,w1,w286,w5,w49],[w208,w3,w5,w12,w49,w222,w325],[w208,w3,w1,w5,w186,w12,w49],[w223,w208,w3,w1,w5,w12,w49],[w223,w208,w3,w1,w5,w49],[w223,w3,w1,w209,w12,w49,w224],[w223,w85,w3,w1,w209,w12,w49],[w223,w3,w1,w209,w49,w224],[w223,w85,w3,w1,w209,w49],[w213,w1,w5,w12,w287,w49,w222],[w223,w2,w1,w5,w287,w49],[w193,w1,w5,w12,w287,w49,w222],[w183,w176,w1,w5,w12,w287,w222],[w223,w176,w1,w5,w287,w49],[w223,w3,w26,w5,w287,w49],[w223,w3,w1,w59,w5,w287,w49],[w223,w183,w3,w1,w5,w287,w49],[w223,w3,w1,w5,w287,w49,w224],[w223,w85,w3,w1,w5,w287,w49],[w190,w212,w5,w12,w163,w49,w222],[w190,w1,w212,w5,w186,w12,w49],[w223,w190,w1,w212,w5,w12,w49],[w223,w190,w1,w212,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 386 [2377013115968294908,15626381430958675213,14199669559953438152,15626609666890585013,15839671075911032500,5483149783581055964,12974621677071675309,2093422916452468163,15255314498413895629,16050462736217522401,2115385386356249810,16273915364633328913,12813301402430135249,15788701866032583423,1104223102944614671,1085645820018098098,13814000191324420881,1085648653768438495,14825231760537755569,17360548707455335197,15839965895942803201,18139862742412104411,16092149881746027823,12360194306102655538,3312035446851003190,7408438355344743587,5071158403593812837,13295668122510528444,15794932494663134058,16948132154634032482,10329558621059497654,1995394690171234009,1431034188680911873,7399760588637784833,14689641058926971723,11478333056248171349,13138607309965780661,16370004428886594998,17706412871558642616,13441908919587832877,17510096072728645515,13455466764438418224,12011639245977479339,3332336850185072863,3527229824847553295,205]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w213,w1,w212,w5,w12,w222],[w2,w212,w5,w12,w163,w49,w222],[w2,w1,w212,w5,w186,w12,w49],[w223,w2,w1,w212,w5,w12,w49],[w223,w2,w1,w212,w5,w49],[w43,w176,w212,w5,w12,w222],[w176,w212,w5,w12,w163,w222],[w176,w1,w212,w425,w5,w12],[w303,w176,w1,w212,w5,w12],[w176,w1,w212,w5,w186,w12],[w223,w176,w1,w212,w5,w12],[w223,w176,w1,w212,w5],[w3,w26,w212,w5,w186,w12,w49],[w223,w3,w26,w212,w5,w12,w49],[w223,w3,w26,w212,w5,w49],[w290,w3,w5,w12,w163,w49,w222],[w183,w3,w212,w5,w12,w163,w222],[w3,w212,w5,w186,w163,w49],[w13,w183,w3,w212,w5,w12,w222],[w223,w13,w3,w212,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 504 [6697640036632347260,18216147793945735394,13100754672364252012,14946589381158042571,13454709545587065080,7885071619770552240,1099153986093235131,4592775409257065380,15919075946453329587,14835687510247535418,9449194411987624120,18037181366510192808,12731925366587444304,5450498520767400832,3614822102259821838,6569957600517135610,15630812112208202587,1127824991930057426,13046721606339064532,16099539832213142202,1128337154989860674,13166957006628208884,12451550183872705973,18066951932331433758,818348007149080400,15241039771352116525,4680317341929517954,3273384872639729453,838698960786672685,13450916157679633163,3663033668231417002,12960302262847977139,3951581445469167551,12820203912140072659,11791319560033550586,3272759423941716587,4196733539433790059,14208852211480591578,13527555240878214912,13898613998016643073,2167655635961899773,15900764057909240591,1143030372057721564,10931048826920829168,18213614402496286557,4051215683222221869,3719126328401795275,14659776125508320687,3313726546596979147,17423217693035651012,2070731274565964845,18352413783830166705,15830382613813461498,3679212251683753488,1090138556594339267,67365105938]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w290,w3,w5,w12,w49,w222,w325],[w290,w3,w1,w5,w186,w12,w49],[w223,w290,w3,w1,w5,w12,w49],[w223,w290,w3,w1,w5,w49],[w183,w3,w212,w5,w12,w222,w325],[w426,w183,w3,w212,w5,w12,w222],[w183,w3,w1,w212,w5,w186,w12],[w223,w183,w3,w1,w212,w5,w12],[w223,w183,w3,w1,w212,w5],[w7,w213,w5,w12,w163,w49,w222],[w7,w213,w1,w5,w186,w12,w49],[w223,w7,w213,w1,w5,w12,w49],[w223,w7,w213,w1,w5,w49],[w293,w2,w1,w5,w12,w49],[w7,w225,w5,w12,w49,w222],[w7,w316,w5,w186,w12,w49],[w223,w7,w316,w5,w12,w49],[w223,w7,w316,w5,w49],[w216,w1,w5,w12,w49,w222],[w7,w193,w5,w12,w163,w49,w222],[w7,w193,w1,w5,w186,w12,w49],[w223,w7,w193,w1,w5,w12,w49],[w223,w7,w193,w1,w5,w49],[w183,w7,w176,w5,w12,w163,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 436 [12442651215914701403,14102393380066340081,17369632853961969919,4277359012971098064,1081419228398021903,13164826351011353309,6583063207682093333,14775956132613525949,16126283677270227993,1423332223788055362,16271821768587332555,15191784214636848064,1013834181640379601,15122191317096975805,13627297592436186321,3311288143658733005,5971563059699583765,4376132342162831793,15852808087471841275,7727117494069717867,2191912977659804974,15194791876668665805,12952281819209916338,1025328414757598141,4450210501321878764,3368937852769526286,14970159499250239346,862672781044464895,15695294484685458187,3805545044552563956,3288658738532242131,13455520639530896907,3330907851617639339,237922419087093983,3951577955489468419,1056599590065288045,11793302595974982331,17997749471493599455,14816171853158081291,12733177045799865099,7290750536550142192,14533311876790160162,13281923903689457615,455671750849801718,15515709737802642955,7781319590821278941,5971650994525888267,16933706585294633160,2264109651319315676,10749514032083603696,1039079021660147307,3255343444986273261,14826077291914722283,13820979890378305741,15361211808559646305]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w7,w176,w5,w186,w163,w49],[w217,w176,w1,w5,w12,w222],[w183,w7,w176,w1,w5,w186,w12],[w223,w183,w7,w176,w1,w5,w12],[w223,w183,w7,w176,w1,w5],[w427,w176,w1,w5,w12,w49],[w293,w176,w1,w5,w12,w49],[w293,w3,w26,w5,w12,w49],[w7,w3,w289,w5,w49],[w217,w3,w5,w12,w163,w49,w222],[w223,w13,w7,w3,w59,w5,w49],[w223,w13,w183,w7,w3,w5,w49],[w293,w3,w1,w59,w5,w12,w49],[w217,w3,w5,w12,w49,w222,w325],[w217,w3,w1,w5,w186,w12,w49],[w223,w217,w3,w1,w5,w12,w49],[w223,w217,w3,w1,w5,w49],[w183,w293,w3,w1,w5,w12,w49],[w293,w3,w1,w5,w12,w49,w224],[w85,w293,w3,w1,w5,w12,w49],[w223,w2,w1,w5,w28,w49],[w3,w428,w5,w12,w49,w222,w325],[w3,w428,w1,w5,w186,w12,w49],[w223,w3,w428,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 408 [3723122512003256547,17787476743015162726,2191769442867441100,1008334487186811819,9055573826759483355,2030045957984791467,18292493505525540380,10052299250496146190,2106543138190121867,6614920600663188191,18064462354776525659,13145655141069497901,13456491026899858613,15052087486597682890,2106864587266569169,3683376111751601659,2241963973993631483,15123003796073206737,13812856699232260593,3216360451110314463,16269899774608169819,17072226703532363424,809370235667933948,13094984175300918030,7724705862969416501,3332046686704587487,15785454407982998239,4450084420161749217,13740392417794502673,16914890088935764971,4589442069784370705,16088597235148632313,1006111555015392464,1151504054247017437,14631314234453082303,3169895135791000924,6645977082516234975,13820734774568631515,13898622702668074707,13029721582561513699,13092475782043066046,2097857388195470293,854583037835070971,4257503302958173531,12816378584804226351,3412333700813954060,7688545878708958133,18116832658446837299,15768723140616383286,13247841583208907479,5827038754102428605,213]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w223,w3,w428,w1,w5,w49],[w429,w3,w1,w5,w49],[w223,w176,w1,w5,w41,w49],[w223,w3,w1,w5,w430,w49],[w223,w3,w1,w5,w431,w49],[w335,w3,w1,w5,w49],[w223,w432,w213,w1,w5,w49],[w213,w176,w1,w5,w186,w12],[w223,w213,w176,w1,w5,w12],[w223,w213,w176,w1,w5],[w213,w3,w1,w5,w186,w163,w49],[w223,w2,w1,w5,w422,w49],[w2,w1,w187,w186,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 456 [11284960033602571771,11311893471526898989,18090076576484686748,5592645817511664429,4268635424047209549,12374605602360089662,13483403296557964987,4268844265445964700,12370258098473614251,15470937889381083830,1024115256275129698,6586184411836757739,14102107455336015374,1084869710429873077,15424090772888093620,11316821354414002390,6629363777508556045,7739073121037802555,461256906185750107,15840773722278461697,13178580600185140571,13167041754402829291,14825096789952803306,15470097881897986923,5814358018048115632,15470380063827250027,13740693572776539827,13812752000139310260,3260876290960766399,15038313923966325775,14326162495062979282,13165907187536478943,4326564697893191930,3700651768418204779,7883055710269692763,2120468842377210731,7740348533842996492,3272827398108441515,6587408694789303147,879278474801273707,7722896398090976573,7740330323949218605,975958501631016204,13312017834562376415,13744084202074452916,13529007601294032560,12748501649659379718,13890012560003347636,1093597549727318256,68630268970458544,15192559919838576655,1081133715568787698,202856265384637136]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w223,w2,w1,w187,w12,w49],[w223,w2,w1,w187,w49],[w223,w2,w1,w5,w312,w49],[w223,w60,w2,w176,w1,w5],[w294,w3,w5,w12,w163,w49,w222],[w294,w3,w5,w12,w49,w222,w325],[w294,w3,w1,w5,w186,w12,w49],[w223,w294,w3,w1,w5,w12,w49],[w223,w294,w3,w1,w5,w49],[w3,w27,w5,w186,w163,w49],[w3,w433,w1,w5,w49],[w223,w176,w1,w5,w28,w49],[w223,w3,w1,w5,w434,w49],[w223,w432,w1,w5,w284,w49],[w176,w1,w5,w284,w186,w12],[w223,w176,w1,w5,w284,w12],[w223,w176,w1,w5,w284],[w3,w1,w5,w284,w186,w163,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 486 [3255534544448445403,7723105377208437515,13911457685085842221,15478889489999779536,13164820740930324185,12885333719948639686,16120272850739451574,18424454459164112562,13891864116293799680,12949168409702103512,246206164335113146,13021795943506372144,12388253589375955700,14064935952255203014,16999714636302805684,2177162446313504099,6658059618086645094,18187274657400869549,15371018417545131164,13097512019669340624,12887553651438051795,1087256152050425534,14828313724733948144,15241087998898786768,16090573002006269060,3808273807053534818,13483279536535457180,2210102135152884651,13505797599849626427,1130677555963862062,13454129173341384947,5428620283873768250,13742430020561167206,12948101878027575231,14988229929701064707,7408657601860261478,6125160269620252688,4255122154200001387,13063653175178550379,12685515130171342036,12818053504081116852,14064938245701023157,16127037008055952080,15943538921921765314,15855779469075508582,15193650789072305259,12886684014713681586,16050467129834001206,7549842594828176854,14318828700528989910,15759982318937630397,12886688262989731506,14246771102196094646,10091508831961009616,16861122815544122835,15947482810996281542,35804]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w223,w4,w1,w435,w5,w49],[w223,w4,w1,w5,w422,w49],[w4,w193,w1,w186,w12,w49],[w223,w4,w193,w1,w12,w49],[w223,w4,w193,w1,w49],[w223,w4,w1,w5,w312,w49],[w223,w60,w4,w176,w1,w5],[w223,w67,w1,w5,w436,w49],[w223,w79,w1,w5,w436,w49],[w79,w1,w5,w12,w295,w222],[w260,w26,w5,w436,w49,w222],[w26,w5,w295,w163,w49,w222],[w223,w26,w103,w5,w436,w49],[w223,w26,w1,w5,w295,w49],[w1,w5,w296,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 454 [16573454148321360699,13575553574621148850,5421044478888508365,13613233563221314492,13577028406788254652,13604612836650863374,18202755188194545164,3245860777280535597,1021486559956512011,1011952480657698060,15472414534928235565,7722901463792399058,15697911598707075885,15479097385413640118,12886688263024597462,12885958992925357030,14317742245537034966,18130820352376369352,13312862396987973021,3459726256649843636,17632919335658738150,7812266229941232434,795918242935475883,12819016322602716211,7879992498399362750,13673967330400821731,13905102253223104723,1142944381679734157,16353095568169285341,15253924694409928239,130608584870388673,15980705238463040331,18217580834778632664,3194492543771178541,134893017368394796,9653799211996552688,17427012996701125692,2163917805146021266,5773034234823031554,18071727851902257954,3387321549930422306,17649834594334810866,13519817882522599247,13520628218564686560,4399537427593280030,18103868915813440512,3674426997748063293,4318018298432437952,11343738497005236704,3670685154559225245,229419354731765709,18157162342723224367,16635205678991661824,14825204911858765232,8970192089705273287]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w223,w1,w5,w437,w49],[w223,w1,w5,w297,w436,w49],[w1,w5,w297,w12,w295,w222],[w223,w8,w1,w5,w295,w49],[w362,w5,w436,w163,w49,w222],[w183,w1,w5,w295,w163,w222],[w1,w438,w5,w295,w163,w49,w222],[w439,w1,w5,w295,w163,w49,w222],[w1,w299,w5,w12,w49,w222],[w223,w102,w1,w5,w436,w49],[w223,w183,w103,w1,w5,w436],[w1,w5,w300,w12,w49,w222],[w223,w151,w1,w5,w436,w49],[w223,w362,w1,w5,w436,w49],[w223,w183,w1,w5,w295],[w223,w440,w1,w5,w295,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 453 [13527471582815695840,4466407614429707067,15479954263369399803,15253924694409666483,13319625202105118648,3312077378327431940,4412804069936851846,13672857796668804603,18388127978599002301,13670621349906731037,17852531464630093149,8977413454129237490,13748060553790352508,18117152336553684995,9668655415790149533,7124639613683760123,15263000265824800697,16091117635362758147,17806983604780331553,16522383173324127345,17651982843827761617,2446051891185666876,2445966800175709244,7124509545916549948,13978081574134264778,2446051887146672880,13974923463677312031,2192477845657554541,12744279697182647007,2274581831262384339,10222127718855528688,16099686905926193005,58815852277861218,3450599744818244879,2098045335968363251,2153548417205079612,18316107738091761408,2153549455514652957,2157835684949143490,13052891664397492033,994394867098901949,10176742682437344315,5404402625498844301,15983114394471730541,2159719876108726275,953597892307521026,872869554130980125,16964220545471954188,2106907395451874795,13813861477638855709,14173885571557217459,1005639399642542547,18087529352459537287,18152670806788607563,15217414432704249339,17022834733219045297,2162782024823978811,3672368522441076411,2237733563329082080,3443652308]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w223,w1,w438,w5,w295,w49],[w223,w439,w1,w5,w295,w49],[w301,w1,w5,w12,w295,w49,w222],[w223,w3,w441,w5,w49],[w3,w1,w164,w421,w49,w222],[w302,w176,w1,w5,w12,w222],[w223,w176,w1,w435,w5,w49],[w223,w302,w3,w1,w5,w49],[w223,w3,w1,w348,w5,w49],[w44,w176,w1,w5,w422,w222],[w223,w176,w1,w5,w422],[w223,w442,w3,w1,w5,w49],[w223,w432,w1,w5,w187,w49],[w223,w432,w193,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 509 [18357717526647331855,15433255580260363344,16634562925508876496,18117257006062563248,4340322408024731131,16634562901184626285,15119097624706612432,13050936123690301142,14395438170012433844,14760035346727027191,11293828005047808956,13599671014286671036,14104213844888632507,1102744448645512251,71452608666324992,14731027470975242205,651226576863323062,2239341027578328400,13963554417681416479,13606483807627686065,4599285639462862606,17020012542626556877,7731273317330185451,7380269200519744444,13575594253592085436,13813876847396412348,14905731433141351887,13743805963372908779,16989085617148204244,13568216323348745424,266763355959578044,16960557174684366272,6982462778121087846,13572542766449168400,13566168514050117053,13570809568489596004,13568126611813950379,13530138257827609675,12951157035725208516,13568145819294244404,13550006418445978572,7723071288992542187,6585781472878881581,13561389833329361676,4277359012665424828,15052631856175365308,6583079326513945547,14208783965920937307,12745133922858097627,14317998418827653334,18139474302609635005,868578661744914283,5470743031016394672,953367898383706955,13821484279546972987,18142024709024010416,56910083713231824,17632929266827186368,18157331774314376098,205]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w223,w432,w183,w176,w1,w5],[w223,w432,w441,w5,w49],[w223,w432,w1,w5,w443,w49],[w223,w432,w302,w1,w5,w49],[w223,w432,w1,w5,w444,w49],[w223,w442,w432,w1,w5,w49],[w26,w5,w422,w163,w49,w222],[w223,w26,w1,w5,w422,w49],[w1,w5,w12,w304,w49,w222],[w223,w8,w1,w5,w422,w49],[w1,w164,w5,w422,w49,w222],[w223,w445,w1,w5,w422,w49],[w223,w103,w1,w5,w422],[w223,w1,w5,w422,w444,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 437 [795918655256476989,13617684872708242492,13093566241509850363,15267131333443129844,13020820976810573747,18091522377133265396,16167566129218915248,3448645553894591434,994185822574346170,15401411036480998715,13973487513235733596,14969883021550816256,15834889097525121515,14253149326620214192,13604756260133977179,13570670266857557022,1061902819110407612,18103077674430500300,18109514854074494779,917699635152467275,14824931137870037184,4255122151376729595,5976528200652295868,5425531106768191685,18141958414267513797,13527408108213484626,13023201622308401711,15865825025258140851,5462229577541337312,14826091869552823627,2469928499493871117,6873302143578858767,517333629203793653,12951142742093991765,991614063944711620,15854691544274353166,15910455847516159196,14173880000984734432,14716421958147448316,5421132439811902523,13888026734755531708,16164841874431714045,62150092525722705,13020957332380304687,12984404717041746875,843505415143273659,5787140642907930699,17609018527080045568,13568145821458550085,16988621433834519371,5977507118102369008,14761903389657730748,381481422688113403]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w223,w442,w1,w5,w422,w49],[w1,w446,w5,w422,w49],[w223,w432,w79,w1,w5,w49],[w432,w26,w59,w5,w163,w49,w222],[w432,w183,w26,w5,w163,w49,w222],[w223,w432,w26,w1,w59,w5,w49],[w223,w432,w183,w26,w1,w5,w49],[w223,w447,w1,w5,w49],[w223,w432,w1,w5,w297,w49],[w432,w1,w164,w59,w49,w222],[w432,w183,w1,w164,w49,w222],[w432,w183,w1,w59,w5,w163,w222],[w432,w183,w362,w5,w163,w49,w222],[w432,w1,w448,w5,w49,w222],[w223,w432,w1,w5,w399,w49],[w223,w432,w102,w1,w5,w49],[w223,w432,w183,w103,w1,w5],[w223,w432,w183,w1,w59,w5],[w432,w449,w1,w59,w5,w49],[w223,w432,w183,w362,w1,w5,w49],[w432,w449,w183,w1,w5,w49],[w450,w432,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 431 [2214870225580145483,6612744115532333276,5977507867877788491,18144119788635762620,13495963716023106386,14752770088117156795,1025637963923242188,16281551501126327839,14829716250350648540,2165110694952566796,13598110959325700045,14792922555207131899,901597334892949696,13541123120495377616,13532105084950527163,16149552970036282859,14832323572960830197,6689317749540113612,18288235023437645244,12703260419620342946,14974239014834141956,17277303571635961036,10807734056435629250,14757170723120205004,14497030089449733372,2517698008220561356,10806774114067143436,6727758121593568123,18090340455790005452,6612757578076994317,12740067279114329276,13893517211709977791,15853497844470103248,14973835645163485965,14683384446870076511,17297213785090261757,13889106126861730589,18220493028481432784,17363962394959528221,926845284071099596,14059658511644933328,18216159156204928783,1138649066512272380,14761609691971839167,14895302509618122075,16416945209880924111,18089847876838798512,13572658829196086221,14321091461099870511,13835308605685806780,4463345256101098672,953370294168010059,4260119438543469371,2232763675443968827]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w432,w449,w1,w5,w49,w224],[w85,w432,w449,w1,w5,w49],[w3,w225,w5,w12,w49,w222,w325],[w3,w225,w5,w12,w49,w325],[w3,w225,w1,w5,w186,w12,w49],[w223,w3,w225,w1,w5,w12,w49],[w223,w3,w225,w1,w5,w49],[w183,w316,w3,w5,w12,w325],[w183,w316,w3,w5,w12,w222,w325],[w183,w316,w3,w1,w5,w186,w12],[w223,w183,w316,w3,w1,w5,w12],[w223,w183,w316,w3,w1,w5],[w231,w3,w1,w5,w49],[w3,w237,w5,w186,w12,w49],[w3,w237,w5,w12,w49,w222,w336],[w3,w237,w5,w49,w222,w336],[w223,w3,w237,w5,w12,w49,w222],[w223,w3,w237,w5,w12,w49],[w223,w3,w237,w5,w49,w222],[w223,w3,w237,w5,w49],[w3,w1,w5,w240,w12,w49,w222],[w3,w1,w5,w187,w186,w163,w49],[w3,w1,w5,w240,w49,w222],[w3,w338,w1,w5,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 473 [5428162818780121931,13020997031228128197,18353504064944649398,5405639912949828421,13569597138222232528,13836384885548561739,14208652254604219568,13906751383827431375,16973378277633514274,17920434310897119899,12746798519054463680,1052633914523570905,13459812122406784333,6632407643521335541,5827034307136318267,4277449383931654357,16986991950644919132,13807066261398207789,15470166917637725136,15266025047020262612,11331612860072182996,11204264877329451965,2250845004812426120,2117241330406122438,15687094626179337245,16274636798143344817,17361888767871534016,13483528088694108957,3323020720003478965,16408236002837249807,13673749468535241654,2373937661672665578,4398694454365363613,11190771340971674636,1011987876307376973,15044768301669170509,5570280941544592339,5574343895459414287,14541490843370705167,15042217046129097145,13313728799210192819,18086737276856550623,15043105541802475535,4417253932562183380,5570109345175063869,882137341652475293,17298321002397978076,4417341418101340928,881862133082311948,14992287425996012940,71452608599218628,17487831254374027165,17370218792182315792,17354816108549049593,17446817259918931757,13236676412655472144,18383449527736471799,6655212997095644944,1013579579423584527,2246751905320598399,1034720659125942269,18167470302619041391,940672944202022672]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w3,w1,w5,w451,w12,w49],[w3,w1,w5,w311,w49],[w193,w3,w1,w5,w186,w163,w49],[w223,w3,w1,w452,w5,w49],[w223,w176,w3,w1,w5,w171],[w207,w176,w5,w12,w163,w49,w222],[w183,w207,w176,w1,w12,w222],[w207,w176,w1,w5,w186,w12,w49],[w223,w207,w176,w1,w5,w12,w49],[w223,w207,w176,w1,w5,w49],[w1,w5,w187,w12,w219,w49,w222],[w183,w176,w1,w5,w12,w219,w222],[w176,w1,w5,w186,w219,w49],[w223,w176,w1,w5,w219,w49],[w1,w5,w187,w219,w49,w222],[w43,w176,w5,w219,w49,w222],[w183,w176,w1,w5,w219,w222],[w176,w1,w5,w306,w219,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 492 [17348091298399931709,16490733593348230609,15403934540487442929,16983568703672341712,14606268369779800755,4292972446559103672,71443944980592955,958445049961516957,10078100542204999323,1025514750173264699,7881535562734163456,15046762566720226925,13453161066933760947,6824620010505462970,16991352172197405675,6582912366600314550,17686444027824276658,14972155215873009453,14974406916442474439,13242778387728877516,13310405253835206136,1118913575859465720,3257720761314913784,7743708660856184780,4024655522546052221,7724507561085068875,12388420706054103004,13199479925954554860,912557728947445355,15052647143761054771,12886609624640322222,15059209273425850598,13846724834885496269,8277553640447610452,8277588824728800877,3255477105773168063,3514607999562948523,13311156917538892558,7740208310169303226,12338568491614174635,13162802812829788987,7770730191046226154,7364472147589617002,16071145808453882083,17429509317210845042,1955242974773248592,1031596752044518683,5834049445051060469,17707898845612072811,1022565828637977408,2518130117856670571,7482689197839814434,13242385930796611526,8970106327815145142,13262972584205546767,7802536884966586552,1742312542757552863,7303355019932937517,13452502104166772934,12388393998511713016,440966806909]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w307,w176,w1,w5,w219,w49],[w309,w5,w12,w49,w222],[w183,w190,w221,w5,w12,w222],[w190,w221,w5,w186,w12,w49],[w223,w190,w221,w5,w12,w49],[w223,w190,w221,w5,w49],[w185,w1,w5,w12,w49,w222],[w453,w190,w5,w12,w49,w222],[w190,w5,w187,w12,w163,w49,w222],[w183,w190,w1,w187,w12,w222],[w454,w190,w1,w5,w49,w222],[w190,w1,w5,w187,w186,w12,w49],[w223,w190,w1,w5,w187,w12,w49],[w223,w190,w1,w5,w187,w49],[w190,w5,w312,w163,w49,w222],[w183,w190,w1,w5,w12,w312,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 463 [12352022733288876859,6624806831630497451,3736974264567687787,7506927554604884838,16289063446537143007,13046703597824368821,16191246373390307808,9812774743113069265,795909944642121210,13242765342642211720,1083972650590791616,9430288494377091256,8659845036460863963,3256897329367559469,14038515194579323699,12887677519102001884,14600917054135652576,15601277485150417836,15219584933903643442,11776128917065122294,18044673165457532602,11593227708597639213,11331612864279716771,17415895507141844941,13046658788819531088,18226855071764664560,17343558044269349666,3313748617463794512,2967298972040784649,9982241253751922187,12745762136303782952,2175444006713998267,10583403036108589994,13884795459218679859,795763281249562807,10052299250526773131,13799299269420518283,9463000766402756855,14753986663087803267,4268094085316414268,809556178829882316,819919774053877007,8277485470532951853,16093945307056779468,13343596779689163154,8277362325333259823,7418334308382656189,1039145338288912431,16097820990919335900,15471750218460348050,7721753572557940466,15881645902679556367,3255276733194465075,3433625064728047565,2531906045239038206,7924415537262775115,3523745785964280863,17347745777393060971,7027493421]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w223,w190,w1,w5,w312,w49],[w190,w176,w5,w12,w162,w49,w222],[w43,w190,w176,w5,w186,w12,w49],[w223,w43,w190,w176,w5,w12,w49],[w223,w43,w190,w176,w5,w49],[w183,w190,w176,w5,w12,w163,w222],[w190,w176,w5,w186,w163,w49],[w183,w190,w1,w5,w12,w222,w308],[w183,w190,w176,w1,w5,w186,w12],[w223,w183,w190,w176,w1,w5,w12],[w223,w183,w190,w176,w1,w5],[w223,w60,w190,w176,w1,w5],[w310,w176,w1,w5,w12,w49],[w190,w176,w218,w5,w12,w49],[w310,w176,w1,w5,w49],[w190,w176,w218,w5,w49],[w183,w176,w221,w5,w12,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 468 [4272626642354649931,2159110344366535139,16419013969583237890,16105893313797813973,15470061132614154833,9789361917448039929,3648724122547832367,14189235137375431246,3722801298997747117,17092247345487404509,16090036931516840173,11736323505748046738,16099644532839600949,17357721915458246306,2177163667832728922,18334399872956591469,9042504422188210733,1106539903615382381,16102389518090580152,17780013310162614178,14704812184112683309,16400471504905085663,18407020142500118449,11736235474113481489,1111489161972355568,7787276580876653048,16085873742164586783,4443589646394575778,3732694478833655603,1085914868664487373,1293623481386078719,9430288107773812717,17775675779490902492,13169490604078472977,12734691861466887898,7258174002691907120,3949907162169582435,3417403326720740461,13745180348592092888,13093576802894268099,13527318914575741162,4268193283431804411,3448820167385758635,12370100711264532182,12352681283063832429,17778077761150872846,16738532573410207533,7762285944652923056,7876387591198860139,7897675463930113331,13419507724680876259,7758554984185508794,13455255589456931755,17776506780964856538,868820255977097517,14600886195750750940,3098092673060100768,16625155803357306829,3312035476977167858,16082634485489626073,9852647692443910050,3719302089894759182,14650081621920615304,14246491684542657475,963]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w183,w176,w221,w5,w12,w222,w325],[w183,w176,w1,w221,w5,w186,w12],[w223,w183,w176,w1,w221,w5,w12],[w223,w183,w176,w1,w221,w5],[w176,w1,w455,w186,w12,w49],[w223,w176,w1,w455,w12,w49],[w223,w176,w1,w455,w49],[w176,w192,w5,w12,w163,w49,w222],[w183,w176,w1,w192,w12,w222],[w176,w1,w192,w5,w186,w12,w49],[w223,w176,w1,w192,w5,w12,w49],[w223,w176,w1,w192,w5,w49],[w176,w192,w12,w163,w49,w222],[w208,w176,w1,w192,w12,w222],[w176,w1,w192,w186,w12,w49],[w223,w176,w1,w192,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 462 [15399415470064578232,836943839304561105,795954187515661116,5422891965839829811,14106331564816142109,4543866156176818646,16073324202927707091,15122105543580318169,18363948507634462961,3590446282929151297,3252194809671963347,16393898153380872237,7857424496004879057,3661677381722297299,12162684083288587187,228993548121334947,3951032964408344624,16387770247916009171,16898495000418695840,7740330593595861187,11791422872026377005,15987211182552621882,1958489063724609787,16763438911649395423,13240840723625998273,10028159541529002160,3314596311767453454,7723094836141563211,789748165517696972,18035559687199390972,292730311077837632,7870591980309626304,3700602060696153395,13748010587538504635,7722946778826096298,3331038896152865581,15604917651893906893,17101004182213820124,2486586091355955149,12022837351545697133,3723120069579715362,4681423541683266280,3312594234374782003,14972420061859318683,17428001329363234303,12716728906537773,16405256590269954099,12253719278959910849,4680382601438671583,4303958465282518317,4680383108448166120,14187300899696881066,17848573933329911357,4000920470670125]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w223,w176,w1,w192,w49],[w193,w1,w5,w12,w315,w49,w222],[w183,w176,w1,w5,w12,w315,w222],[w223,w176,w1,w5,w315,w49],[w226,w225,w5,w12,w49,w222],[w226,w316,w5,w186,w12,w49],[w223,w226,w316,w5,w12,w49],[w223,w226,w316,w5,w49],[w226,w193,w5,w12,w163,w49,w222],[w183,w226,w193,w1,w12,w222],[w226,w193,w1,w5,w186,w12,w49],[w223,w226,w193,w1,w5,w12,w49],[w223,w226,w193,w1,w5,w49],[w183,w226,w176,w5,w12,w163,w222],[w226,w176,w5,w186,w163,w49],[w183,w226,w176,w1,w5,w186,w12],[w223,w183,w226,w176,w1,w5,w12],[w223,w183,w226,w176,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 453 [12121590381928954794,1024202600466756526,17667565484863273530,6186589077055179565,4676431854551638966,9816505149369822714,16946472222509938347,7151089919176562221,17348674375547424310,16289063441970101037,49735509775163570,3313748553808792768,4336395600323906844,15052006518310505227,3310367625121115634,15219580702286482460,805479870768136914,12374409482861751566,9812778177255914188,15186947032033916131,7868753041585877046,15905493677812142957,4144120745245257962,14826071734798427050,1054092160413843661,13261710912904863181,16701250532730076363,862489840458383536,16192630678479666187,13262835419339159729,10101002284653476024,18289279575847204879,7795151250542865453,13559758720640147404,12889174698331016971,14042185001421620926,1081416671714260664,11343205363988096697,909143345988427115,15059706394956307932,15914893206116633651,11784987410243051230,818579761234359007,3310395784427659212,4450365042024701755,14042062684203048750,15124052289128945366,12745165152640874198,15552862194601045501,17572134513036965591,8948078238612015917,3313736579910131467,18090466793897094157,5412758501966852831,2120101539018752735,14789008698329865580,3589896332847386397,1224095998369931022,15267118975827386141,15068794890394402513,17364124105314275825,29]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w456,w176,w1,w5,w12,w49],[w317,w176,w1,w5,w12,w49],[w109,w176,w225,w5,w12,w222],[w176,w225,w5,w12,w49,w222,w325],[w176,w225,w5,w12,w49,w325],[w60,w176,w225,w1,w5,w12,w222],[w176,w225,w1,w5,w186,w12,w49],[w176,w225,w1,w5,w49,w222,w336],[w223,w176,w225,w1,w5,w12,w49],[w223,w176,w225,w1,w5,w49,w222],[w223,w176,w225,w1,w5,w49],[w457,w176,w225,w1,w5,w12,w222],[w183,w176,w1,w5,w12,w320,w222],[w176,w1,w5,w186,w320,w49],[w223,w176,w1,w5,w320,w49],[w229,w176,w1,w5,w320,w49,w222],[w183,w176,w1,w5,w320,w222],[w176,w1,w5,w320,w49,w222,w458],[w176,w1,w5,w323,w320,w49],[w228,w176,w1,w5,w320,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 479 [6560514005851484346,16269899774608169898,13901129615095303840,6985624828136828108,13405821067789536059,1016876024110365370,216977362085688235,17425235568538534704,16191539973976821037,17637440589140378421,3312630428578164013,4421165856436377677,17009531471987076187,5702319058416994482,13021226910581568043,17859218673243317688,7052508425351822772,17713465908146454768,17781819137166372141,15114888730262832669,10173055232670806201,10173840232970113759,16108791318789721501,13456404657980694208,13673824853919194928,2251005965043545700,13319915805839589076,1006789532206871509,14609340479436594668,3286833875716524734,15981267111006547674,15979932483223039480,15042241228371974361,13893534201730678492,17099373932778675648,13393359765335449501,15194939314024636640,12732640883669544442,3907632672829780154,15909736212541334284,16193464071145467385,14065780540342430384,48147664300849852,3921040319549654047,16087418441368134502,2355635554452491218,12384105114231573283,795955146931491551,14708491179063446323,10037269075529425084,3313748614511053963,2357289991012314126,14542137267613060332,7149012855901827248,12325839781334003939,12949655086467563206,12351890247908569312,7259173811825348107,7985132167466997093,13555322454963727862,241231558]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w457,w176,w1,w5,w320,w222],[w109,w316,w176,w5,w186,w12],[w223,w109,w316,w176,w5,w12],[w223,w109,w316,w176,w5],[w183,w316,w176,w5,w12,w325],[w176,w326,w1,w5,w12,w49,w222],[w223,w316,w176,w1,w5,w40,w49],[w327,w176,w1,w5,w12,w222],[w183,w316,w176,w5,w12,w222,w325],[w183,w316,w176,w1,w5,w186,w12],[w183,w316,w176,w1,w5,w222,w336],[w223,w183,w316,w176,w1,w5,w12],[w223,w183,w316,w176,w1,w5,w222],[w223,w183,w316,w176,w1,w5],[w316,w176,w1,w5,w227,w12,w222],[w223,w60,w316,w176,w1,w5],[w231,w176,w1,w5,w12,w49],[w231,w176,w1,w5,w49],[w183,w176,w1,w5,w12,w328,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 469 [13144916172414520235,809253485638562272,14608585699525110542,873196747521539790,796044433710830303,922126094202309388,13449489961866377932,15870190045614612656,3678557086599598815,1054873896021650845,11791510960720764892,13892986653261407139,10060211011271339517,10054342782174672942,5425583606482045756,10066944544087400331,3678066765368872861,5633426159840926731,16347897377531341772,2036768373164881460,1011986168252491292,16090319262753622860,16347940676735391202,13040689176989311959,4422022427559654943,5453065257207652300,4435466176539320221,17874678760717268682,3310346708623281392,17364704644738317166,13703889681902739275,15399714528375442796,3312052485127991769,14920263792011972558,4412468740486066422,13767290198041759725,15695294418016792831,4463332346471502297,11321224768572615997,6714291578668851181,808573105977328628,12979281132420784863,3678046351561717450,11773364575657184460,2249214741290283235,17357837773225642180,14322485512943730497,12748201487352119246,13167318848495536821,4268193551608839099,12369994732961348523,13456428235088375242,2282812587639053818,11361351414972476084,13752514188745051307,13392221752851836410,15470083224980863674,14559188445814183609,16347857717073456576,16348046432050732754,3310412767508346477,7101215]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w176,w1,w5,w186,w328,w49],[w223,w176,w1,w5,w328,w49],[w183,w176,w1,w5,w328,w222],[w176,w1,w5,w329,w328,w49],[w330,w176,w1,w5,w328,w49],[w198,w1,w12,w49,w222],[w60,w333,w1,w187,w12,w222],[w333,w1,w187,w186,w12,w49],[w223,w333,w1,w187,w12,w49],[w223,w333,w1,w187,w49],[w223,w333,w1,w5,w312,w49],[w183,w333,w176,w1,w5,w186,w12],[w223,w183,w333,w176,w1,w5,w12],[w223,w183,w333,w176,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 477 [13603882243002064640,1024070506659535546,17681659132429249451,1099153971734056749,13165071416756452020,7714291686620250931,6152716092912369835,7380570991088782166,13145197169574338379,14295568143289835749,13242778366790514359,16140052840860152040,30518384814113778,13455852656066519519,12325848855902315866,4552564599054662827,13453394758621644459,14065786944255932010,48249931767134911,5428620283839115999,16090066712287142758,6982486445066680050,16126404201098109454,16081804292858444018,16099079761819785970,13034030897385626866,16072902726424646112,3317796124499558130,13241233660114045803,2661882220431000032,15154343413509000060,2192441626434847222,3312910794971153375,15195937907260861919,14326162495063576771,2323280000151900352,3272827396259945837,15882906628579461899,1012020383056685931,16065148614982003563,15620963691190736562,14544055901038366150,15621253000876504792,2191895122708842198,7749672876150319917,7772204899754519870,14967351347142167659,14542343961332799680,15699471171416801480,13165345207991189433,13836943523758064564,10174465773330355901,18117192896035544429,3311749930218769643,16090512628626836239,14195274414151877635,3457439679382740811,2270085584201388531,1294434283620941297,2304577467287992335,18126420314948886193,17361888734592449806,18091521621318676767,4819123005]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w223,w60,w333,w176,w1,w5],[w335,w176,w1,w5,w12,w49],[w335,w176,w1,w5,w49],[w223,w459,w1,w5,w187,w49],[w60,w176,w237,w5,w12,w222],[w176,w237,w5,w186,w12,w49],[w176,w237,w5,w12,w49,w222,w336],[w176,w237,w5,w49,w222,w336],[w223,w176,w237,w5,w12,w49,w222],[w223,w176,w237,w5,w12,w49],[w223,w176,w237,w5,w49,w222],[w223,w176,w237,w5,w49],[w453,w176,w460,w5,w12,w222],[w453,w176,w5,w186,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 444 [7884865535134715245,14326058025256463212,5433265619913630916,1039764146822671725,16108370659919298355,13745180348647919619,16912623789092681859,18139297193029973424,12338521210499085853,12370101385585965883,16099712995690339437,7858406885525681667,4299648173274369707,7758413167519640427,3290912431654267819,16099011233691057003,13889359321280732001,14758522262479814861,14795159321869221085,13165355147401167839,15882854081911632820,910561354202213739,3245458161756068878,795840486484856109,17730402401000682063,17782112256941493088,17943431082262258724,846744878256726077,4412697078527691532,4452948202090159628,868643926654585917,4465830070845693853,14110860429808831632,13891878414309381600,6985278784727817712,17350966248337050781,17131940046737032733,17357076101893770432,883255418557354045,926629899729231068,18148816956551892188,279114929184476411,11316996785303320778,4412697254939091423,927140142944976396,15285108335395577100,15618696734606999753,17927098153162034653,11357247704520253501,11316573950551325691,11383866059322559628,9529811116340542429,12974319733574632324,17357792284652535984,2178230267752282720,13389406054549522904,15909489889545075152,1012075867428609225,13213]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w223,w453,w176,w5,w12,w49],[w223,w453,w176,w5,w49],[w109,w176,w5,w187,w12,w163,w222],[w183,w176,w1,w187,w12,w163,w222],[w176,w1,w5,w240,w12,w49,w222],[w60,w176,w1,w5,w187,w163,w222],[w176,w1,w5,w187,w186,w163,w49],[w223,w176,w1,w5,w187,w163,w49],[w176,w1,w164,w187,w163,w49,w222],[w183,w176,w1,w187,w163,w222],[w176,w1,w5,w240,w163,w49,w222],[w176,w1,w5,w240,w49,w222],[w176,w1,w5,w187,w243,w163,w49],[w241,w176,w1,w5,w187,w163,w49],[w176,w338,w1,w5,w49,w222],[w183,w99,w176,w1,w187,w222],[w176,w1,w5,w187,w12,w168,w222],[w109,w176,w5,w187,w12,w222,w325],[w109,w176,w1,w5,w187,w186,w12],[w223,w109,w176,w1,w5,w187,w12],[w223,w109,w176,w1,w5,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 466 [11794024428919831432,278251812031172107,18148718750627332144,4226661483953753339,4225360151439981224,10135978385960772522,15983525270621363596,13885373905282654137,17634424397842298044,4463269281334755645,16082703848305843985,2157821605256090643,16136465591973120788,4467225266348929555,17446823176797675377,14713508811834280720,5124521030977000415,4463924901902861743,11618711663655488257,2447915056842150879,15914768269807692619,10465789475276272371,2157805836692069734,18043303836820582164,1144179187730603792,17501585607496348862,2447177953039343457,17429528560145339359,17874507911234842941,15077477692720943677,2467393218864543307,2446051692889973727,4773244417846869519,17446894366534725903,16212417557649297185,17028741246591565327,17370139666065794015,13889698337733545761,2467403740250103680,12342996555840004342,16108757686009191563,3620313712331848723,8003161586253725542,6061270336776117758,18333891235577852991,4465393732609332253,17025609837477885554,2292878732320206606,16447095244967058940,18167314171967639025,10055205326067535117,7057828770975796043,6864598809032332255,13340752266318020862,16096415094860280296,4567202112856782449,795879117177963508,16937543084339935759,4425926193324539074,17513386292531686158,3799951627818631485,1079565347828239244,14055413452560916459,18239330074047493309,17782681694302703376,4466336151643327504,17572962014703767823,1147077873905484560,14465774275927019761,15892090984024555725,10101789316201876492,49347]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w183,w176,w1,w187,w12,w325],[w176,w1,w5,w451,w12,w49],[w183,w99,w176,w1,w187,w12,w222],[w183,w176,w1,w187,w12,w222,w325],[w183,w176,w187,w12,w222,w325],[w426,w183,w176,w187,w12,w222],[w183,w461,w176,w1,w187,w12],[w183,w176,w1,w187,w186,w12],[w183,w176,w1,w187,w12,w222,w336],[w183,w176,w1,w187,w222,w336],[w223,w183,w176,w1,w187,w12,w222],[w223,w183,w176,w1,w187,w12],[w223,w183,w176,w1,w187,w222],[w223,w183,w176,w1,w187],[w454,w176,w1,w5,w186,w49],[w223,w454,w176,w1,w5,w49],[w454,w176,w1,w5,w462,w222],[w454,w176,w1,w5,w49,w463]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 480 [5502091846148393867,13311320584687029068,7057346564251673080,4464881283417373503,15149530714224803234,10537851450220738575,17348089304979278860,17349472910443482321,884708820491439297,12969029836601035933,1016701133400050763,13885948354476326668,2157527548781523927,15568666001651523431,17570810881744353225,4412783657320521344,16418391476525677981,9292003381117550836,3331992315019279630,6574478428694396236,15429118180782194011,3737721871219421667,1026149590081158642,5502091555200169503,15696613564024212541,17569616042073830361,4463933504391824189,12746265789151985138,6574479181440343999,15265471933940841819,4465335787368539097,4431823199326322019,4463261521165932559,12957946567496818547,18425316463980429247,18001204351778168699,4701194030161829137,4466231603768459023,15568729771209143263,11349337021818974435,1089375907027434909,2251232445254697208,10609909040764541393,17363949281152218079,11330489294016871419,18103902320738385403,17374706205999185213,5736814041551052138,3846003385871429564,837068318594345830,16405262581002603435,12957943316183956144,1011967870859534522,12324957637179093819,7738137868959864165,3728061715912746166,5815831550136585356,7767519733066523403,1011918280999570230,16117082283507888611,5432921519707305073,1039318088047539766,7389435242155330502,13813071169496746811,52548661543750335]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w454,w176,w1,w5,w464,w49],[w176,w1,w465,w5,w187,w12,w222],[w223,w60,w176,w1,w5,w187],[w176,w1,w218,w5,w187,w12,w49],[w176,w1,w5,w311,w12,w49],[w176,w1,w218,w5,w187,w49],[w176,w1,w5,w311,w49],[w223,w176,w1,w5,w466,w49],[w467,w193,w1,w186,w12,w49],[w223,w467,w193,w1,w12,w49],[w223,w467,w193,w1,w49],[w223,w467,w1,w5,w312,w49],[w223,w60,w467,w176,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 485 [15984179351943275349,12913615336476684473,4453123027104370234,17460187109641661245,13407045351516451856,5899446181395501300,12352402274734856183,17370170035188575084,4423858460156574992,16108370097301572587,13870960154939674627,14090703321468504056,18284820726612323640,17639790302163950778,5436757279285752637,8439178009766546227,795795233995617839,4268193342756186939,18066952414508592029,13454731239893208151,12748201508911168986,13454726747820570037,15649443309995866586,13676806158979751019,7759978203788148438,13892794565613325419,1224355477849935309,14068677540798656783,12758434930224583160,18135908816791467702,14631929574338372413,11343333711286812366,13315409866991776799,13901120814343377850,7131558838923025880,7131671942877726891,11383866058498366891,16108438587626486749,12370098119402306867,7256817795383192371,13814464634958341686,18001680347055220447,11317033268583194413,908949818008349963,7722842183518916141,822869198178561387,7713271075465583627,7722946781040735263,18426154456554769515,7916356645005585729,7722947044080119197,18387621269457329214,15856202381620243245,2278150690526006429,13023786427753287876,482679929830618291,3672323579524332992,15955476597187611757,12352472645081279340,7261147101552118539,4426276913829080395,9165685528970730781,10092123695957460688]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w223,w176,w1,w5,w468,w49],[w223,w459,w193,w1,w5,w49],[w109,w193,w176,w5,w12,w163,w222],[w183,w193,w176,w1,w12,w163,w222],[w60,w193,w176,w1,w5,w163,w222],[w193,w176,w1,w5,w186,w163,w49],[w223,w193,w176,w1,w5,w163,w49],[w176,w249,w1,w5,w163,w49,w222],[w257,w193,w176,w1,w163,w49,w222],[w183,w193,w176,w1,w163,w222],[w193,w176,w1,w5,w243,w163,w49],[w241,w193,w176,w1,w5,w163,w49],[w183,w99,w193,w176,w1,w222],[w248,w176,w1,w5,w12,w222],[w193,w176,w1,w347,w12,w222],[w109,w193,w176,w5,w12,w222,w325],[w109,w193,w176,w1,w5,w186,w12],[w223,w109,w193,w176,w1,w5,w12],[w223,w109,w193,w176,w1,w5],[w183,w193,w176,w1,w12,w325],[w183,w193,w176,w5,w12,w222,w325],[w183,w193,w176,w1,w5,w186,w12],[w183,w193,w176,w1,w5,w222,w336],[w223,w183,w193,w176,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 469 [12370258098467507003,3432569794714450614,3919088926671070394,13592701706392988430,813862265217410486,7740522324557515579,7768984438780398540,15042023623796419549,7395742595150734034,16126725036111105036,1083972456435125811,5832371746955338938,17384984195892626143,1109208512335782973,2662957853455405305,5443527090424045388,4463280669332352502,13022366960306850803,7258165867237286394,4890782673580826076,13135630061955774930,10039717588635721972,10048724814237261602,2200927875856736094,16108005833188700703,17874650847757512771,12254193697160139837,9529037103121066511,7987329788229159787,7750973986813787638,1122590339327061468,17431388257925173497,17302690062190445629,2200960563838967680,10043579257673610783,831912299869139423,15455584383725673486,17357082729531299431,3737843983209663312,5511699938216568798,17317431080898518860,3695142489638035408,16768111755064035916,4463599993686932976,4466743195488554805,14245540790955925333,16086651020324679862,796023720426124115,831988306046869260,4989411166036496139,15873837709849858029,17783887463593086734,1081419228398817232,15056401335242133309,4467497228010598643,13891872882546441045,909055383458520381,926857571129363596,7059591173063097615,13497160114864102813,16767095059923384792,18003664268975087088,17874634355072001341,17570448405092615229,13093314806126714292,15500826691768464336,18005199854500600683,8069601769590422400,18107828010919902936,70911885433828143]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w223,w183,w193,w176,w1,w5,w222],[w223,w183,w193,w176,w1,w5],[w469,w183,w193,w1,w12,w222],[w183,w99,w193,w176,w1,w12,w222],[w183,w193,w176,w1,w12,w222,w325],[w183,w193,w176,w12,w222,w325],[w426,w183,w193,w176,w12,w222],[w183,w461,w193,w176,w1,w12],[w183,w193,w176,w1,w186,w12],[w183,w193,w176,w1,w12,w222,w336],[w183,w193,w176,w1,w222,w336],[w223,w183,w193,w176,w1,w12,w222],[w223,w183,w193,w176,w1,w12],[w223,w183,w193,w176,w1,w222],[w223,w183,w193,w176,w1],[w193,w176,w1,w465,w5,w12,w222],[w223,w60,w193,w176,w1,w5],[w193,w176,w1,w218,w5,w12,w49],[w193,w176,w1,w218,w5,w49],[w183,w176,w1,w5,w312,w163,w222],[w183,w470,w176,w1,w5,w12,w222],[w60,w176,w1,w452,w5,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 486 [17570150486092724335,14969641733430418850,17123516120388379382,18365607673643667437,16122059409074240902,1089059605613631961,15695361283123253759,17148577018445545395,827548575492541308,16848219226996702332,4958271735627849202,8205281710281318301,9293698260311293434,13434764887282809679,13392423120019716568,11363973746346154456,11352340462990528270,11330279984395525771,11352251524196420765,795902429926104331,18038006186414677405,16072937627585459517,15333020369683078257,18001092016721671123,16072112368406723629,6043571481221913683,11382036602756069848,9293702787210999823,15697313056641858973,18003156680047926777,18180892031366455168,5520710528786232605,8448188112195947340,18153441933759847837,11743657401394133997,1295296301271741471,4467306003708186525,18003156557127475093,15265478393577971078,5899485290886785491,16121153902249368031,11349346143394562302,4465335600418509087,18177618265896115974,11357510096057789936,18130912656073142559,11318107781097954811,1119665413367657503,17776993009906181301,7830364520808553936,5528443703420390315,13160351865846937164,14969891562031012308,13900034997160638664,854707764872136408,833439075065350923,1121675367518691292,16135805094132834249,13900519613798472257,13166572064816873677,7748602523229806278,2234340733005246495,2234345950396995248,10444073819458418352,140149314091491292,16588470732773576735,5833225636711219696,6968278614376075132,15259251853694906554,2282030113976239665,12330346408226895468,13170430518374740147,1226]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w223,w176,w1,w452,w5,w49],[w223,w183,w176,w1,w5,w312],[w176,w1,w5,w227,w312,w222],[w183,w176,w1,w348,w12,w222],[w223,w176,w1,w348,w5,w49],[w223,w459,w183,w176,w1,w5],[w183,w176,w1,w5,w163,w308],[w176,w1,w5,w347,w12,w308],[w176,w471,w1,w12,w49],[w183,w472,w176,w1,w5,w12],[w183,w176,w1,w5,w12,w74,w222],[w176,w1,w5,w186,w74,w49],[w223,w176,w1,w5,w74,w49],[w183,w176,w1,w5,w74,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 474 [3363041769908550459,5435050127285497088,3951458795932085613,15052638363391681292,13022926601440968630,17523245502208220660,4416706542836966962,733522546824931053,13020803301651968815,15266870542794092788,3799365789709284318,1109229538003269150,13020159540516402362,795866632894347204,13262835419881196668,17874547493783455928,4268082303832372797,5404370868789570611,17090434132607757675,878416385362586413,17081691513289061132,4466689979213725645,12379494510847594310,14736058420835322699,13915924922810449356,2097852744126415835,17572961981773774607,2237845724314201361,1296771787500335921,7057398029529788174,13022804335747877707,15429083167790670328,15258709850231977137,13604461681407734225,13095553931175313584,14755216979261021093,16117064729185164964,14592787365112116579,3472331519056598223,5547392734544671976,14721209683217213516,14738255094743841868,18161622409301658379,2164906832667921468,1036890175910497484,17754279674824946884,14608765749408003645,879955318584031932,2158573046506107363,9055573826643156744,14716544478977174397,15054045552880399163,16385844122430397111,8520239177886557856,9042439901117003469,14180925715977751654,16209801654444801228,7824509524270518268,29104956383]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w176,w1,w5,w350,w74,w49],[w351,w176,w1,w5,w74,w49],[w79,w176,w5,w12,w163,w222],[w79,w176,w5,w12,w222,w325],[w79,w176,w1,w5,w186,w12],[w79,w176,w1,w5,w12,w222,w336],[w79,w176,w1,w5,w222,w336],[w223,w79,w176,w1,w5,w12,w222],[w223,w79,w176,w1,w5,w12],[w223,w79,w176,w1,w5,w222],[w223,w79,w176,w1,w5],[w183,w176,w26,w5,w12,w163,w222],[w60,w176,w26,w5,w163,w222],[w223,w176,w26,w5,w163,w49],[w473,w176,w26,w5,w12,w222],[w260,w176,w5,w163,w49,w222],[w183,w176,w26,w5,w163,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 463 [12369996427456588748,12364137930172640252,13144523761197432518,13456688838584023731,15881499520250325866,4464393697252238182,16629196643608289206,16320216340188958304,16072456731722115251,17326437438188289635,6623646637492526981,14461271581998789467,13744618966651733488,14296625098730754533,16198533945385337024,13889328179163053554,7912192071640793295,13965876325001522886,13902262206986108605,13965875573114719936,14899704337884953277,12357221021089826288,17565010376725932925,868346991132559165,15448208520462986219,926629766058014316,14826078001155607772,15761113044476678621,872867149922562241,17072052225340861419,2093079939863342109,15978994390233953039,16085845484808224961,15619008802685310835,13893237470693215953,13313151520994603472,15892127814979532997,6853647526837148684,8349545378554200885,3696088547574889976,5702950461335158287,2662512431643697906,16499042287724574255,14680252492080869603,15900659410455280301,12523889185535954140,4048620882334179293,6987479425936755363,4555538424853902863,6986034057453456296,9811782142648005098,9358417619724787490,15509825968197001897,16752695854149563359,15375161084272783009,13695317886933436375,16662739078619292152,17359320308159286923,535655942917715773]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w303,w176,w26,w163,w49],[w241,w176,w26,w5,w163,w49],[w176,w26,w5,w12,w168,w222],[w303,w109,w176,w26,w12],[w109,w176,w26,w5,w186,w12],[w223,w109,w176,w26,w5,w12],[w223,w109,w176,w26,w5],[w183,w176,w26,w5,w12,w325],[w223,w183,w176,w26,w1,w5,w12],[w223,w183,w176,w26,w1,w5],[w355,w26,w1,w12,w49],[w223,w60,w176,w26,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 402 [12123304834682908906,912178941673639592,14678333495584787339,15747552613018348477,15865760158682097623,16080170571594059208,10048078223318577283,13246291377856313119,12158183265063654580,11760169523471419531,1028767445523549278,13973756932057107370,15042900495252189412,14708206756963599155,16365531512517217292,11791761675643044033,11975032560329915706,16077357782541159438,14064954863211721859,10102679919045690173,11926622375780748963,11816217869272982366,13892972359826063562,10054301826712391112,7058046441293471627,13310587370604994443,10033091950624887988,4464974350273756220,7196553253923847288,17145478057462329591,17361536952305446395,18379028386510570463,17362442556666546461,4410430379207040285,18378928394453267411,4412948190868737809,5498046447624195613,14753809750979038460,11872825691748434172,18179990441019360458,12253253332675349580,5524380776985919055,14715000708380543564,573868886368939212,4200816540278565740,18132305065777594166,17546855514003076819,998555078655751]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w176,w289,w1,w5,w12,w49],[w176,w26,w218,w5,w12,w49],[w176,w289,w1,w5,w49],[w176,w26,w218,w5,w49],[w223,w474,w176,w1,w5,w49],[w475,w5,w12,w49,w222,w325],[w475,w1,w5,w186,w12,w49],[w475,w1,w5,w12,w49,w222,w336],[w475,w1,w5,w49,w222,w336],[w223,w475,w1,w5,w12,w49,w222],[w223,w475,w1,w5,w12,w49],[w223,w475,w1,w5,w49,w222],[w223,w475,w1,w5,w49],[w476,w1,w5,w186,w12,w49],[w223,w476,w1,w5,w12,w49],[w223,w476,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 486 [4268193143597042443,9866380368240458667,2065844972642065323,18063316519110880014,16133295445120528226,17359896961913584259,926857977247214384,868787670640242691,9502330078092968163,16497598939844263419,1026345142941680607,926804374461494031,15856290332378180316,15762258313918287531,18066961229241100990,15856225177721088816,6358518091263642794,18362037664585289709,894822198438299709,10218035119726313960,15866460491555068958,8349402396023262988,1087968899140255367,9490129687909629651,7161676506352761528,4579141460852782813,16933811654607029864,16072374054861742827,13884809522588406673,14754883982763315376,14465777317823171776,15055750504923574472,881928438748539788,12734153410900434397,12739855466073290067,14756342769294303411,14220626824415723724,923502694364730704,14969892425266941199,17348080941297949144,4412786619483622608,909055374879743244,1084306535653022988,15964148595982045437,3318181634046201053,11316593596529708189,908896495449476331,3313485621462162828,15192139983433752350,15479083999670685891,12885875886504329938,4281580935444616886,3255482867401898859,6137655785987730244,904499550599474027,7925204417221848429,3272774885726514653,7722985529920940859,2191895583028767533,904251612079066363,15987211182558416093,251]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w176,w1,w5,w186,w358,w49],[w223,w176,w1,w5,w358,w49],[w303,w176,w1,w358,w49],[w176,w1,w5,w477,w358,w49],[w478,w176,w1,w5,w358,w49],[w176,w5,w297,w12,w222,w325],[w176,w1,w5,w297,w186,w12],[w176,w1,w5,w297,w12,w222,w336],[w176,w1,w5,w297,w222,w336],[w223,w176,w1,w5,w297,w12,w222],[w223,w176,w1,w5,w297,w12],[w223,w176,w1,w5,w297,w222],[w223,w176,w1,w5,w297],[w8,w355,w1,w12,w49],[w223,w60,w8,w176,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 485 [7303355026177501964,13452502104166772934,10118097235296827578,14103782779119527083,16477381011860304829,14297193058840795824,13815467279459443512,10038788440282851535,13308348070895333391,10029033387034456264,13453676007411205391,12325311716282055347,912874239246502827,14295932350097514411,13455261327398997552,12388393995575278264,13673978174649315556,12746501320252896051,4091078005837096634,14969888634911471203,3368325425688112232,15551831958025717890,16936925642293637319,14754009618158767339,14178233092375166416,7368104547416327360,10163514867563924492,15928683139456306316,15986947665922120539,10127765348738141932,10163758385390811828,12343325190196612108,13744362367998406884,13094436702608277710,14832820021533135045,14832157624247045592,13740729616375132352,11664540419254051022,14901796268545003715,13891596870562532830,15985738867422382288,14607651730747869389,15045902660442903264,14832817366956560061,13312857917549496512,1081132044801400277,17358222820819139504,1009075422258548224,14600892800978390954,14179037677266991776,14607648277695127796,14178242902164424902,15052054026889249636,1024787549532417331,61082185612]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w479,w176,w1,w5,w12,w49],[w479,w176,w1,w5,w49],[w360,w1,w129,w5,w12,w222],[w360,w5,w12,w49,w222,w325],[w360,w5,w12,w49,w325],[w426,w360,w5,w12,w49,w222],[w183,w360,w1,w5,w12,w222],[w360,w1,w5,w186,w12,w49],[w223,w360,w1,w5,w12,w49],[w223,w360,w1,w5,w49],[w203,w1,w129,w5,w12,w222],[w203,w5,w12,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 442 [7848908200191331131,2065844972642065323,4299595396714113806,12325380816009681979,13816439727340972715,12736437847178524879,12018612910289699770,13454726803536653292,15042245547362270682,912190859346755789,13681331627150592202,9273114547676110303,5493974601979408588,11759092934101184744,3503143063259991070,9933210876263304880,4074027760917667741,6987856719858870862,2178421921632793128,11352200485423871208,3740372797604092751,17501757385136924734,13307768137447932512,795916897523444190,13024667735350250376,16098466452213122528,9889341624666339219,11360679643965546269,13057516113564395987,15220088128866792254,11334608070492556857,11316151260382008287,14593979746941647411,4752214574039278511,16423277553186583891,2270926088242938355,16401281034984439284,9485741056268635808,11379938970562062979,12315953251177111004,17123594200017418915,9847470225007845277,1119723413670709760,1025409475200366532,14501014025258721962,3705674292317230047,7862901117622500858]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w183,w203,w1,w5,w12,w222],[w203,w1,w5,w186,w12,w49],[w223,w203,w1,w5,w12,w49],[w223,w203,w1,w5,w49],[w183,w176,w1,w5,w12,w162,w222],[w223,w176,w1,w5,w162,w49],[w176,w1,w5,w12,w480,w222],[w176,w129,w5,w12,w163,w222],[w13,w176,w129,w5,w12,w222],[w176,w129,w5,w12,w222,w325],[w426,w176,w129,w5,w12,w222],[w176,w1,w129,w5,w186,w12],[w223,w176,w1,w129,w5,w12],[w223,w176,w1,w129,w5],[w183,w43,w176,w5,w12,w163,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 460 [13901059759407612392,1084958325406741223,2159825665212856504,3255286959011046367,4047953433199455692,16123695639785192947,11794808537394050242,13165063166600941357,18031001865449323427,13065880620836851520,17785619624220184118,7858278669538503229,9845893232368197859,7722946779766516355,18217968911106941155,11808382590046691174,4281897720148018785,13162803076173282219,6209675136332442298,11808216548539979109,17772294069475352117,6128942682628508221,9994306068179763910,17053631154838248476,3432357603245075214,9815798457745181490,16731851447221107339,1024749096143434656,12746515937715417096,13742903853899985128,13417168162927542414,16914319027842820280,16999866530082840368,14117635903186120712,17546921404588319484,6582911880450488418,18187308133079461708,14680110035120408111,13027429443625003964,15270557568754953130,4464442938545602620,15448303558280459162,12374391744337493726,12302333013236353187,14789455308185547566,4195722779010370700,4557622325374848205,13420151071238388291,29]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w183,w43,w176,w5,w163,w222],[w223,w13,w43,w176,w5,w49],[w183,w43,w176,w5,w12,w325],[w183,w43,w176,w5,w12,w222,w325],[w183,w43,w176,w1,w5,w186,w12],[w223,w183,w43,w176,w1,w5,w12],[w223,w183,w43,w176,w1,w5],[w363,w176,w1,w5,w186,w163,w49],[w241,w363,w176,w1,w5,w12,w49],[w109,w176,w164,w5,w12,w222],[w176,w1,w164,w40,w49,w222],[w176,w1,w5,w171,w163,w222],[w242,w176,w1,w5,w12,w163,w222],[w183,w176,w1,w164,w12,w163,w222],[w176,w1,w164,w5,w186,w163,w49],[w242,w176,w1,w5,w12,w222],[w183,w176,w1,w164,w12,w222],[w60,w176,w1,w164,w5,w222],[w223,w176,w1,w164,w5,w49],[w255,w1,w5,w12,w163,w49,w222],[w176,w1,w5,w250,w12,w163,w222],[w257,w183,w176,w1,w12,w163,w222],[w257,w176,w1,w5,w186,w163,w49],[w183,w176,w361,w5,w12,w163,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 492 [13297081002628189067,10055196886635843240,10033047052077284879,4220399766511434891,4457931290221198155,14113275240112975134,16056240472505257520,10055280986112440510,2200986150016879411,14463516084090391371,6593540969441128675,4292457369140288364,18184401964997271372,14322785881883402044,16111977246710035407,2110813055057440931,2097951875048218093,15219139913768046140,3394902662195658035,4463382915613015539,18094880540627647770,17633513650452766189,18285229346621974049,7257563584379405937,4928768569929811126,9857434883720262120,2208104357410130978,7260334241845372467,16594722273926794316,7398195158665964212,5418784213375300143,13423976386854086283,2046472267634731700,11808189502448714934,16087924525855555069,17416509423348735907,4464396216832298018,14306790300309687242,17205939024557540034,10055277862777448384,4268833909080325372,6981925801871793949,13604464907223066188,10053706625382662320,15398897828567469195,5082228475363540465,13144506609462298188,7367390622854725808,5524697850061810859,17053984483821964459,15217554485144268459,13753103082296944238,2228520120225812709,17920913155921785823,2046478703254281680,12961321853128668342,12961144927909596267,14462148961147015644,18065028044796136496,4466642703139203901,17922717601751862267,130819752884689213]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w183,w176,w362,w5,w12,w163,w222],[w223,w183,w176,w1,w5,w163],[w176,w1,w5,w227,w163,w222],[w257,w363,w176,w1,w5,w49,w222],[w183,w363,w176,w1,w5,w163,w222],[w241,w363,w176,w1,w5,w49],[w242,w176,w1,w5,w163,w222],[w183,w176,w1,w164,w163,w222],[w241,w176,w1,w164,w5,w49],[w255,w1,w5,w163,w49,w222],[w176,w1,w5,w250,w163,w222],[w257,w364,w176,w1,w5,w163,w49],[w257,w183,w176,w1,w163,w222],[w241,w257,w176,w1,w5,w49],[w183,w176,w361,w5,w163,w222],[w183,w176,w362,w5,w163,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 455 [14114075317301737656,12361162218609065457,15121038831119356447,13020684835464795745,4467243604684952532,3394901657023405889,2156462582571417075,13813054430277776351,4471969928001757684,17747672602459211851,1036360841995963296,17918200304300608331,10062878012005305405,5493813335912935967,12367164723496862687,18361712683430676651,14415578680431771395,17906565952199757518,10020096537918693191,17921153650838113099,13900556165307937085,7799656009152194739,7389107265659767654,11664194537935399563,10032910060624139200,16077021897984523278,18359696599341578179,18363062990000794528,16057133570269757757,17108117249342891726,17446700823643152158,2445488690859413472,18235040746767970847,17446817679323106960,16108644022896955169,9862337397716997059,15304992851413297368,4463604746137871544,1090468836056227756,14114153260373380906,7909411264773873580,17446700856520259211,16208974821857377504,10044869817127156838,2111130442583304843,17023028063187616735,4296709938371865580,13455271931001680431,17617804625525885624,16747597304038394941,16627359110503334898,17311744874659120112,16158685116382999613,4336556908458294769,17503434473178237832,12954807403565386720,15052095075217631412,10051327969528629425,17923780657143515964,10087005370308763489,8002120251367886606,31928958455]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w241,w183,w176,w1,w5,w163],[w355,w1,w5,w163,w49],[w367,w176,w1,w5,w12,w222],[w223,w176,w1,w132,w5,w49],[w223,w176,w1,w5,w133],[w223,w13,w109,w176,w5],[w223,w13,w183,w176,w1,w5],[w364,w176,w1,w5,w347,w12],[w176,w5,w347,w12,w222,w325],[w426,w176,w5,w347,w12,w222],[w303,w176,w1,w347,w12],[w349,w176,w1,w5,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 425 [13966260216072473515,9495386548573090755,4324569124120551182,4463106675391741030,16094807285486325652,4464139068614361219,17023030173550525564,13020727220680307178,5417444989536505508,5425583345984911886,2036801501731797643,10020082624484894236,9511549399029268238,13745887334557277982,15695851527147798218,5433203087050097150,4606395014057833651,18221230827555837544,5421114919073164605,13453583260047850411,14608187055418948276,15045893920049382192,17513440949248093884,1138666545828023171,2158248948315258803,5450686283073577929,14259385937298206266,2161462920402226624,4412484457255906281,4463347672828272399,5409385071380602875,4527928331439378251,17090862569712717582,5534022672352595114,17360467333623827595,13884805238828031842,11942637696227003052,13046835009842122526,15752814301774338746,15053365448967141507,16900377193056378419,9847784129160783040,15220059915666950973,16896849633223712419,11864920701853113840,14199792798150188708,15267109545725017676,13899830564019758660,12330365274727149262,16374596671975448491,4959553541242043058]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w176,w1,w5,w347,w186,w12],[w223,w176,w1,w5,w347,w12],[w223,w176,w1,w5,w347],[w223,w176,w1,w5,w168],[w481,w176,w1,w5,w12],[w482,w176,w1,w5,w12],[w183,w176,w361,w5,w12,w325],[w183,w176,w362,w5,w12,w325],[w176,w1,w483,w5,w12,w222],[w223,w484,w176,w1,w5],[w223,w44,w176,w1,w5,w171],[w223,w176,w1,w5,w171]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 432 [15266298748499910461,12924023873459182787,15331331485710144389,4421758518266378419,13901073475541034550,18102970749574424756,17524736787072963551,6572359066128219011,3919252340929967075,12357499386877066598,13417251143792962474,18110449644984054751,3745767972354784061,13428390877520896826,4049768831420927541,16387111040966150968,3345845080660246225,7329153072389551036,12594892136881481142,11867805376908627564,13028012967515015966,5412948358155271364,14677476639955529962,13747995128544671924,3596884186084329162,16392309010590983083,17359322414636906635,1048129215286709172,4362646893966871371,14464224496568863627,10037132186332214211,3187488869990484875,1045829366210609964,8939342515709101194,12343076536508625380,13025733812683557803,16639514978004153530,4412959317044684336,5418739903035991035,7164336621614771019,13020810758109678435,3797584196075697343,12343147545223736094,14838573305697094571,16962504315693272204,5418935583399003117,6291073227595]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w223,w44,w183,w176,w1,w5],[w44,w485,w176,w1,w5,w49],[w183,w176,w486,w5,w12,w222,w325],[w183,w176,w486,w1,w5,w186,w12],[w183,w176,w486,w1,w5,w222,w336],[w223,w183,w176,w486,w1,w5,w12],[w223,w183,w176,w486,w1,w5,w222],[w223,w183,w176,w486,w1,w5],[w183,w370,w1,w5,w12,w222],[w183,w176,w361,w5,w12,w222,w325],[w371,w183,w176,w1,w5,w12,w222],[w183,w176,w1,w361,w5,w186,w12],[w223,w183,w176,w1,w361,w5,w12],[w223,w183,w176,w1,w361,w5],[w183,w176,w1,w5,w12,w372,w222],[w183,w176,w1,w5,w372,w222],[w183,w176,w362,w5,w12,w222,w325],[w183,w176,w362,w1,w5,w186,w12],[w183,w176,w362,w1,w5,w222,w336],[w223,w183,w176,w362,w1,w5,w12],[w223,w183,w176,w362,w1,w5,w222],[w223,w183,w176,w362,w1,w5],[w223,w183,w176,w1,w5,w487],[w223,w176,w1,w5,w487]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 481 [16479005209359236413,16073085381271032306,5418787250239500753,3905453983395609419,13453156357233855334,14893654464004799156,6587813372139658942,11338668847403952957,17000221344858397451,12392599321694641469,13575745848470277100,17098976969956208635,17000223191424912333,6587759495674010941,15477978221066890220,16122802913114117838,4589484658466406067,2097900336271192307,2098059076657954205,18426994326847340303,14429263875273329604,1047999556535362756,5515655538672194527,2138433507021807436,10177563479255012319,14178523622613408620,14109001354698319286,17566804780448085188,14577058307677883453,11808417555502515395,16077089726559763952,16411629251845209299,15218175336166900176,12817158585185326040,11808188710898163647,13534406621680226769,7049740626646261471,4466959361306313742,7385196623672663021,14755143424815337036,5539696684595198140,7786228936028184396,8024126231731473260,17704182158366421223,2035049667159121213,17781819647341099852,16419927409332547488,13816726668024084163,3187973212691316212,3955250554292010767,15523726961801895229,4467306390254702526,16420107709242633358,17365615441459672009,17271818944098012701,14829774066400694768,15399425279937941499,18364189144545219537,3745848541646241042,18361492262746999789,12816979685790658321,4230211235313857972,16387111040966150974,16410042195966410449,1607922851458657]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w488,w176,w1,w5,w12],[w183,w176,w1,w218,w5,w12],[w183,w176,w1,w218,w5],[w489,w176,w5,w12,w222],[w223,w176,w1,w5,w227],[w60,w176,w1,w446,w5],[w178,w1,w5,w74,w49,w386],[w260,w178,w26,w5,w12,w49,w222],[w178,w26,w5,w12,w165,w222],[w260,w178,w26,w5,w49,w222],[w223,w13,w178,w26,w5,w49],[w490,w178,w26,w5,w12,w49],[w178,w26,w289,w1,w5,w12,w49],[w178,w26,w289,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 407 [13262726985622989739,12343147956485794698,12342992516022029086,5408448541637757867,14900243252407651211,5480463777727975043,3724744343124143212,16071952050114392367,1521652692856731443,14376580092259401487,14106334721869132739,16412724200911127759,4373275454980945328,9803840444596209724,14428474025249589308,14673535984959503491,4369404211993048547,4464123752973852653,5325539827787906200,4171636124226347806,2183063068147862334,13092215581831377379,16083377870452667572,17502324830943297250,5418757563020999489,5452534971915455283,13022919986584898475,13453858175928613557,17060960002475607220,16483379947167726257,13971507086089697969,18229483861647016166,14240909771092734946,4976334093066971134,4093199362204416,13022908318104846888,11593971015577378292,2261071900991542046,16321303221114117767,12155825220167936128,1025617445042945326,3800951102291251019,13899006686170660110,9588027074211279664,9287126154466591246,2880820189885938466,4515626820816220408,16361312099129666060,1129013357373876385,163]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w178,w289,w1,w5,w49],[w491,w5,w12,w49,w222,w325],[w426,w491,w5,w12,w49,w222],[w303,w491,w1,w12,w49],[w491,w1,w5,w186,w12,w49],[w223,w491,w1,w5,w12,w49],[w223,w491,w1,w5,w49],[w303,w178,w1,w358,w49],[w479,w178,w1,w5,w49],[w1,w5,w377,w12,w49,w222],[w223,w178,w1,w132,w5,w49],[w3,w378,w5,w12,w163,w49,w222],[w3,w1,w378,w5,w186,w12,w49],[w223,w3,w1,w378,w5,w12,w49],[w223,w3,w1,w378,w5,w49],[w32,w3,w5,w186,w163,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 409 [12388465429608201899,16924032563229404140,16623726670877681,16878718413384608573,18352775249601138625,9287262519434603328,13668682417357783101,4821818679063591869,15842321926986849054,1098105308988744164,15191718881229075412,14114214403515092531,4268643053346534367,4877339607930483727,13168454620962698196,4455058650892553791,4051615748841225130,16119467885880114856,11761770532758860765,15842324134640826938,12959305671021277199,4313106415446016490,13106634536646925275,14608185918057855674,18133955142922193598,4680194242161530346,1969758225129189603,17167152992302705435,13745887346115130383,17960195568565927626,16419031802350136893,17495740577250426579,2305348185294339008,6544873743111607740,14104165710127954957,15371029373754332597,6659534950549743280,12949474787548467003,13318748103981062358,15623786137474619061,15843310253240540852,15479174619136717522,16419962834062746358,11184358963925235423,7916262521377233773,7175549]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w303,w0,w26,w12,w49,w222],[w303,w0,w26,w12,w49],[w0,w26,w5,w186,w12,w49],[w0,w26,w5,w12,w49,w222,w336],[w0,w26,w5,w49,w222,w336],[w223,w0,w26,w5,w12,w49,w222],[w223,w0,w26,w5,w12,w49],[w223,w0,w26,w5,w49,w222],[w223,w0,w26,w5,w49],[w3,w26,w5,w186,w358,w49],[w223,w3,w26,w5,w358,w49],[w303,w3,w26,w358,w49],[w3,w26,w5,w477,w358,w49],[w478,w3,w26,w5,w358,w49],[w479,w3,w26,w5,w12,w49],[w479,w3,w26,w5,w49],[w79,w3,w1,w5,w186,w74,w49],[w223,w79,w3,w1,w5,w74,w49],[w260,w3,w5,w74,w49,w222],[w3,w26,w5,w352,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 458 [5457714804120402907,11880437134592699828,18206842652536884542,12818648271358298876,16446860233725949421,3733695256191098293,16124258602553959635,15708640223948294596,5594373274056039588,15824710439144838362,1070655278583291906,4921675716751039675,18125929670670040332,12686635324061535539,13527560790270017791,11878988196790463053,5570159599607784666,14608283747902705066,12662434377349507529,68638816526191325,16932194346811002026,15925007394134676688,219551425573531663,11221768836194481360,13478793995941026747,13527047240462429619,2166235321099043851,14630432370246660236,15789138418559925168,13482858865265195870,13838923611133329819,13525664342590947376,12746518504400468411,13518571036593806139,16213021063875150011,873341646710442177,13525665515074895547,13514177663018711499,1998396175128771549,10140700021507071121,18031745273809329595,1017736604342602240,18289135531236121933,12415828171922329600,12743269383409466780,13508304694977284949,13383778598333394063,13526509808186870012,540009871804]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w3,w26,w5,w74,w165,w49,w222],[w223,w3,w1,w5,w74,w49,w179],[w223,w3,w26,w1,w5,w352,w49],[w79,w3,w1,w5,w352,w74,w222],[w79,w3,w1,w5,w350,w74,w49],[w351,w79,w3,w1,w5,w74,w49],[w3,w1,w5,w352,w74,w49,w386],[w264,w3,w5,w74,w49,w222],[w3,w5,w74,w49,w179,w325],[w351,w3,w26,w1,w5,w352,w49],[w351,w3,w1,w5,w74,w49,w179],[w183,w3,w103,w5,w12,w74,w222],[w3,w103,w5,w186,w74,w49],[w3,w1,w59,w5,w186,w74,w49],[w223,w3,w1,w59,w5,w74,w49],[w183,w3,w1,w5,w186,w74,w49],[w223,w183,w3,w1,w5,w74,w49],[w223,w3,w1,w5,w74,w49,w224],[w223,w85,w3,w1,w5,w74,w49],[w223,w3,w1,w5,w352,w49],[w3,w1,w59,w5,w350,w74,w49],[w351,w3,w1,w59,w5,w74,w49],[w183,w3,w1,w5,w352,w74,w222],[w183,w3,w1,w5,w350,w74,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 276 [12952295899568796147,12750780833748340172,13477689543223524533,2076427567545174861,2251231124980091725,3457862070795254653,1089657795117405657,15735381160228519091,13524312031040877111,16337789585202133708,16069014562578245585,8605372610487244625,13477689543969570125,4463898321348250445,14750344086870610207,13169356402115505613,16374874912914234716,5709996656629136305,13383497082328890299,843285694487853499,13695371405795638172,14644576230308596563,7196535930340726205,14644437073075846646,15120664086759935484,15890456452276405692,5824769181738797510,6871179930059422667,16408235998477267898,16961602729408976320,989961790239334070,4314718222133693885,13676090649062711541,6862910533150788437,7462033767244]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w351,w183,w3,w1,w5,w74,w49],[w3,w1,w5,w352,w74,w49,w492],[w351,w3,w1,w5,w352,w49],[w351,w3,w1,w5,w74,w49,w224],[w351,w85,w3,w1,w5,w74,w49],[w223,w3,w1,w5,w144,w49],[w264,w75,w3,w5,w49,w222],[w183,w3,w67,w5,w12,w163,w222],[w3,w67,w5,w186,w163,w49],[w183,w3,w67,w5,w12,w222,w325],[w183,w3,w67,w1,w5,w186,w12],[w183,w3,w67,w1,w5,w222,w336],[w223,w183,w3,w67,w1,w5,w12],[w223,w183,w3,w67,w1,w5,w222],[w223,w183,w3,w67,w1,w5],[w3,w67,w218,w5,w12,w49],[w3,w493,w1,w5,w49],[w3,w67,w218,w5,w49],[w79,w3,w26,w5,w186,w163,w49],[w223,w79,w3,w26,w5,w163,w49],[w379,w3,w26,w5,w163,w49,w222],[w260,w79,w3,w5,w163,w49,w222],[w79,w381,w3,w5,w163,w49],[w79,w3,w26,w5,w165,w163,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 377 [7196694297070848827,9023925491077083610,1025514749904817723,7982132797856513372,13645068838732292076,6862912934467452253,7911526980838489173,6185073329846481052,2158727038200724427,4277359012422040379,463251560133998094,15401384647711895643,6707534384397114331,13984181642081295819,6854138978166624815,7876091227408403345,213028930679885068,10083811186138107213,17993245782022430541,15337511853260791626,16113666113183994087,16139983578344376307,17572959970640468723,4466405197134925083,2139767411157180367,15986954025658007997,18162890906689846717,17999779250640260288,14184580521787366592,15337511848727597273,4465986575816138996,3527180138715537391,14045234013768236847,13097511993461566141,14825059406557460195,10163583581227346765,15856203473110207756,13905367202754530445,13903678343121706140,15208530326601863053,15208655108189438200,13032888511470869502,17295193918265612745,12795024683007066498,11393985032387000827,15051449407808188797,3323506430823174695,17158586605475044110,2174709817155800560,17399607703254047613,1131258073264205]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w79,w3,w26,w5,w243,w163,w49],[w241,w79,w3,w26,w5,w163,w49],[w79,w3,w289,w1,w5,w12,w49],[w79,w3,w26,w218,w5,w12,w49],[w79,w3,w289,w1,w5,w49],[w79,w3,w26,w218,w5,w49],[w79,w3,w1,w5,w186,w163,w49],[w79,w3,w59,w5,w12,w163,w222],[w79,w3,w5,w186,w163,w49],[w79,w3,w5,w12,w165,w163,w222],[w223,w13,w79,w3,w5,w49],[w79,w3,w59,w5,w12,w222,w325],[w79,w3,w1,w59,w5,w186,w12],[w79,w3,w1,w59,w5,w222,w336],[w223,w79,w3,w1,w59,w5,w12],[w223,w79,w3,w1,w59,w5,w222],[w223,w79,w3,w1,w59,w5],[w79,w3,w218,w5,w12,w49],[w79,w3,w218,w5,w49],[w264,w3,w5,w12,w49,w386],[w264,w381,w3,w5,w12,w49],[w264,w3,w26,w5,w186,w12,w49],[w223,w264,w3,w26,w5,w12,w49],[w223,w264,w3,w26,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 407 [17564526299906624433,351241811368288333,3674008980573721028,11284895101099982044,14496978195255591115,12757760595573137913,5553273628471858099,15896665778272841969,14019477975830040332,15208462762486907849,13632665288280693198,10649257263296416957,11262743540285805513,13892974894911339580,17999133799665093059,3526898209573850416,14534474722253984977,1645738030264530905,8788737424674125777,14852838533186770095,5400042881560539331,351153098632077211,351122776236444406,10398246525871186424,16113002026469627055,5425673039063865348,14055466488191610221,12514712755727560909,7831123874673909629,14813459413643295933,15654350323006173711,1139496407766420988,5574239572776460530,15946415104444816268,4340462251367325005,17955624050203959193,14852640933951573296,16412370346750899139,2300656607780129217,1144475077213965822,12746249845865394419,11282576734040679366,8592288181993225230,1094652906829631036,12806960988652850675,1849991861182243372,18163505185117293337,13532078534223080370,13478793954403011515,12760069501278233275,13914918588091517708,14114578972210306573,15901588664520625657,1272482002410980321,208888097791388]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w264,w383,w5,w12,w49,w222],[w264,w3,w5,w186,w12,w49],[w223,w264,w3,w5,w12,w49],[w223,w264,w3,w5,w49],[w223,w474,w3,w26,w5,w49],[w3,w26,w289,w5,w174,w49],[w379,w260,w3,w1,w5,w49,w222],[w260,w3,w253,w1,w5,w49,w222],[w260,w3,w26,w5,w186,w163,w49],[w260,w266,w26,w5,w12,w49,w222],[w60,w260,w3,w26,w5,w49,w222],[w260,w3,w26,w5,w186,w49],[w223,w260,w3,w26,w5,w49],[w257,w3,w26,w5,w186,w163,w49],[w223,w3,w26,w59,w5,w163,w49],[w223,w183,w3,w26,w5,w163,w49],[w3,w26,w494,w5,w163,w49,w222],[w3,w26,w289,w5,w163,w49],[w223,w3,w26,w5,w165,w49],[w3,w26,w12,w163,w267,w49,w222],[w280,w3,w26,w12,w163,w49,w222],[w3,w26,w5,w186,w165,w163,w49],[w3,w26,w495,w5,w12,w49,w222],[w3,w495,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 413 [11216700529943186984,16114140816113344522,14201221420823847700,13383779669973613772,14752864241137267596,2067403789729189050,17515626753657700795,14068686456378573133,16216530747584990008,2167661746404433935,4092147234565381516,1157442546113043002,14684831882656226225,16901159553000583392,2399839829280611344,15784858152754867612,13481825615011193083,1698507431611153437,11298137524187959227,2485314762324397553,4895424276707582720,1504074469970234647,9927298918038704327,5553428988766473549,13031645823024553805,1014665510192264409,1807315211826790733,16275074239214492430,15042886618433159921,17922660617686923696,13959995411653573620,17974955797831023027,17632787869077090048,12520473752556515744,5618743101600940513,18090704460517710080,10020985594187985229,3434576894628452305,17883543560236213048,18426529556596726813,1220783566333415298,67852792298127839,17613456034496320735,17843065154750636365,16234909398320517197,10542689091779021693,9659940307148348592,16265608454025818241,1166081]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_48 : List (List Nat) := [[w3,w26,w253,w5,w163,w49,w222],[w252,w260,w3,w26,w5,w163,w49],[w260,w3,w5,w163,w49,w179,w222],[w260,w3,w26,w5,w165,w49,w222],[w260,w3,w26,w5,w243,w49],[w241,w260,w3,w26,w5,w49],[w260,w266,w26,w5,w49,w222],[w379,w260,w3,w26,w5,w49,w222],[w260,w3,w26,w253,w5,w49,w222],[w252,w260,w3,w26,w5,w49],[w385,w260,w3,w26,w5,w49],[w303,w260,w3,w26,w49],[w260,w270,w5,w163,w49,w222],[w379,w260,w3,w5,w163,w49,w222],[w260,w3,w5,w163,w49,w354,w222],[w387,w260,w3,w5,w163,w49,w222],[w260,w3,w253,w5,w163,w49,w222],[w260,w3,w164,w5,w49,w222],[w260,w3,w59,w5,w163,w49,w222],[w260,w3,w5,w163,w49,w224,w222],[w85,w260,w3,w5,w163,w49,w222],[w183,w260,w3,w5,w163,w49,w222],[w257,w381,w3,w26,w5,w163,w49],[w241,w257,w3,w26,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 392 [1717824349048819586,11281824728574036923,2646148789853801085,13970045256192592770,9157826085551323924,1502391139721877947,2158580888290510878,5552401585090022732,11172890057705920641,5616527343788523901,2892042744835137296,9371571013225227487,17503841325221552687,5555673865966790769,2656995490783306975,12618510284414580774,1502096509311169745,5552513162832320782,14861299057393083615,4970215738663293153,17429454671887564185,11232450012172468813,1015634142787985809,11212589407174008459,17806989419829173131,3073075487053045617,17906960770812665614,12253880205515054109,11509819493735106335,15576671139071652311,17474454176757812120,13341033676658123341,4465368987757050036,17910046029239122375,9804549554882183757,1016047390229534859,15050916373752155035,17959312477029907216,2656980343466415933,13020394266504051610,16121506475219081657,1123563073402617459,1949810259513120955,11086892786196454174,9241254511119407483,3824172953]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_49 : List (List Nat) := [[w241,w3,w26,w59,w5,w163,w49],[w183,w3,w26,w5,w165,w163,w222],[w241,w183,w3,w26,w5,w163,w49],[w381,w3,w26,w5,w165,w163,w49],[w3,w26,w165,w163,w267,w49,w222],[w3,w26,w163,w267,w49,w222],[w280,w3,w26,w165,w163,w49,w222],[w280,w3,w26,w163,w49,w222],[w389,w3,w26,w5,w165,w163,w49],[w241,w3,w26,w5,w165,w49],[w241,w3,w26,w5,w163,w49,w179],[w241,w3,w26,w5,w163,w49,w224],[w241,w85,w3,w26,w5,w163,w49],[w223,w3,w26,w496,w49],[w223,w3,w26,w5,w133,w49],[w3,w1,w5,w497,w498,w49,w222],[w499,w3,w1,w5,w498,w49,w222],[w3,w26,w399,w186,w12,w49],[w3,w26,w399,w12,w49,w222,w336],[w3,w26,w399,w49,w222,w336],[w223,w3,w26,w399,w12,w49,w222],[w223,w3,w26,w399,w12,w49],[w223,w3,w26,w399,w49,w222],[w223,w3,w26,w399,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_49 : LevelN true stop_T 6 stop_d_6_49 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 388 [17311559863219502927,1998231402206402832,593905483279997756,13529461965408042559,351133400538359007,1124564067254685171,17370120107072835057,17564337304416358368,5241943548113260529,17433980841911783668,17946581798558044432,11208108507510661072,13308446622101510555,2205515844604068344,13623123391487731983,5620251402887305400,9014149392912814371,4052668473037349245,17367251543211479528,3810014446971999053,16133005698577681904,13023600442407253556,16092291628737027099,9502519458033275956,16096795190890368450,11369508306297132852,14644777775193928927,14641417126457089054,16211604900076600499,13385802800091223248,1084483713045152748,13330878102117404675,2664918757326657721,882102227099655563,15687133509322620172,4961218311828593076,11245757448234814734,16487695060486143244,1221835448084598546,5553207518023572380,11212727894789774331,935617587226889549,5619257564278414556,71969701753539996,5570121772623060364,15263777568294490383,1085384201731110100,4398976551330073872,5557050848439975419,15987089261915541499,17298112094880484748,18103639535581412608,15968723991640382620,16633871]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_50 : List (List Nat) := [[w3,w26,w5,w186,w134,w49],[w223,w3,w26,w5,w134,w49],[w303,w3,w26,w134,w49],[w3,w26,w5,w413,w134,w49],[w414,w3,w26,w5,w134,w49],[w223,w183,w3,w26,w103,w5,w12],[w223,w183,w3,w26,w103,w5],[w3,w26,w500,w12,w49],[w3,w289,w103,w5,w12,w49],[w3,w26,w391,w5,w12,w49],[w3,w289,w103,w5,w49],[w3,w26,w391,w5,w49],[w223,w3,w26,w5,w168,w49],[w109,w3,w26,w289,w5,w49],[w109,w3,w289,w5,w49],[w490,w501,w26,w5,w12,w49],[w490,w3,w26,w5,w502,w49],[w3,w289,w1,w59,w5,w12,w49],[w3,w26,w218,w59,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_50 : LevelN true stop_T 6 stop_d_6_50 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 474 [1061526800389356339,844912811501663440,12818295378365234076,9059847976288635835,1225243651685473283,11226237589589302219,14671544218526878896,18139293543596542875,11208067907293941600,13526015292429015995,5457040036702928060,13383494933620773051,12818295378365233931,9059847976288635835,1261835398657858563,18315916456697847756,17365369492082466800,12824621024259457503,1239891910347005214,2115385480414465164,12230258891369188381,13277139247165127323,12964091783324943564,13383768909601106364,14750639740558097593,16130947098501564868,13961699502156336033,13484042377441817809,3809960957141180347,16983298164737665017,15067298052796570786,13484043279084010420,14678092908561182651,12520229736756788144,16114102513185114636,18137906404939587043,13488557623734287136,1090135961604299853,11767341583844986355,11586279403409164877,15226100847571159564,15051483626625350477,13272032377187916228,1094640855986963195,3527166236455673555,14627914795176985567,1088667976221899952,1922407085931548955,11736715953181793310,9502382603940513761,2214396708372626942,9811130190350454765,15051912323503490259,3512813060077997572,13597980001315035392,11082249448028156851,18208067263276572491,32]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_51 : List (List Nat) := [[w3,w289,w1,w59,w5,w49],[w3,w26,w218,w59,w5,w49],[w183,w3,w289,w1,w5,w12,w49],[w183,w3,w26,w218,w5,w12,w49],[w183,w3,w289,w1,w5,w49],[w183,w3,w26,w218,w5,w49],[w223,w3,w26,w494,w1,w5,w49],[w3,w289,w1,w5,w12,w49,w179],[w3,w289,w1,w5,w12,w49,w224],[w85,w3,w289,w1,w5,w12,w49],[w271,w3,w26,w5,w12,w49],[w3,w26,w218,w5,w12,w49,w179],[w3,w26,w218,w5,w12,w49,w224],[w85,w3,w26,w218,w5,w12,w49],[w3,w289,w1,w5,w49,w179],[w3,w356,w26,w289,w1,w5,w49],[w3,w356,w289,w1,w5,w49],[w503,w3,w289,w1,w5,w49],[w3,w289,w1,w5,w49,w224],[w85,w3,w289,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_51 : LevelN true stop_T 6 stop_d_6_51 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 484 [17125795936796408127,9358220660499204415,1086723541123798082,15208583034307337938,15567959625838951387,14704056799478137086,18162891461502782873,11245435827973656352,1135184249940086676,17514412036997460211,14644364356720725808,16076825565847223055,14749302786058418484,14905494057105505779,1500045275761916592,12753028503737267409,14632108295760899342,2300744908566091462,18149184477279944411,12749911000439831984,16937823352411782431,14520695832811716848,13829905678896911299,3526576958663864825,1501114791257787323,13961657725664215855,1097694391865821637,12762176237760691707,13597419170985889267,4308709068589877939,11284292808250215227,5591656303262452992,905162983277042688,11262251208219230991,14428964823220931388,3809830808013027548,15888922740965183391,16090113508671011273,17351746774645538308,15866446207788047408,17782123049129807019,14182874518800761933,15104119105641568713,17415685556264963860,13624744901631430064,12817051360193470349,1129233892313852603,13533628985608221619,4265173708070170851,13705824844295942527,12948710794059641578,2006859078882433979,18139008063648283601,16407474653988891440,1058626094887547120,914506770364101391,12371663813609376527,12750025832863329388,1094642694190994353,1102591304275283443,3529645290867726795,13533541025211682749,2157536335723483370,15691908691852611003,17514380148016738539,1062058907623255088,783]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_52 : List (List Nat) := [[w271,w3,w26,w5,w49],[w3,w26,w218,w5,w49,w179],[w3,w26,w218,w5,w49,w224],[w85,w3,w26,w218,w5,w49],[w303,w504,w1,w358,w49],[w504,w1,w5,w12,w505,w49],[w479,w504,w1,w5,w49],[w0,w1,w5,w186,w358,w49],[w223,w0,w1,w5,w358,w49],[w303,w0,w1,w358,w49],[w0,w1,w5,w477,w358,w49],[w478,w0,w1,w5,w358,w49],[w479,w0,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_52 : LevelN true stop_T 6 stop_d_6_52 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 404 [3526957184071877352,2201634493466276623,1090145733686120681,14055467103711736051,904593569567797453,15064431704230342904,14055624696126884292,17956126394447548915,5570174950806064928,12750134606870801167,1117113557774813967,1130668556719165323,14055506837912891635,18239315686352269555,1122597934659870512,18090732083027316635,17350978692419894448,1102779428694452272,11038597310434971283,18090872824803686671,1022581131380854576,16077341527632836879,18090732036041080580,12819984191453335472,4313106209287586282,13527509542940959963,1030547012229877036,13741842415995899919,16052199951234413790,13453301822876860100,16915180171243991994,15414304893870587919,13030283370139812093,16378763039871124829,11255860739475560880,13669477873529971789,5993521672881812275,15196162171888554987,13487958992609911606,13669467127472742043,15975926073271406003,1023675908937856212,15687402772807869261,3728333693877766708,3842532847765797299,4332232192386714197,4288209951976033443,15337511861881916040,12737221756016935636,11880418643835868083,15618501078448847437,576989]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_53 : List (List Nat) := [[w479,w0,w1,w5,w49],[w394,w1,w5,w12,w163,w49,w222],[w394,w1,w5,w163,w49,w222],[w99,w394,w1,w5,w12,w49,w222],[w99,w394,w1,w5,w49,w222],[w394,w1,w5,w12,w49,w222,w325],[w394,w1,w5,w12,w49,w325],[w394,w5,w12,w49,w222,w325],[w426,w394,w5,w12,w49,w222],[w461,w394,w1,w5,w12,w49],[w394,w1,w5,w186,w12,w49],[w394,w1,w5,w12,w49,w222,w336],[w394,w1,w5,w49,w222,w336],[w223,w394,w1,w5,w12,w49,w222],[w223,w394,w1,w5,w12,w49],[w223,w394,w1,w5,w49,w222],[w223,w394,w1,w5,w49],[w0,w1,w129,w5,w12,w222],[w43,w383,w5,w12,w49,w222],[w43,w0,w129,w5,w12,w222],[w43,w0,w5,w186,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_53 : LevelN true stop_T 6 stop_d_6_53 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 498 [9982876440023874474,14834251134151928397,912542921744098520,15752551338091494796,14992445384646589348,13967145544940060925,4679928265322741063,14018341281129964559,14318007352760513059,12974727029253338803,4962898567117390813,4340415557853639128,16317090959685235650,2243493600994226672,13976877294379213772,32073243571958738,16324180922267215647,14757237297325588976,15295287234915291615,4681126597391273987,9037434988794768189,3225398868972661538,7727370181030013710,4452973524212256573,17388924888509303869,4395580569664984141,15280499409841017058,4408229351711916275,5617471835021851709,18103779174635129988,18116641362337349115,1111049263605693757,12957919028578603988,6031375117449418422,4269680400474035893,15266301978054210575,13814039607927624771,15208406562939844278,14834251083411611569,1038990364939187128,4425748969316760893,4425748969589271326,1097747372205370173,4331736318775195316,7780930692746919019,4466230651263937501,2106908353137371934,15942141376307498235,9808364836189142077,16376493076652887683,4680382990354909856,13669037030767108328,3784229356267245117,11965958711782443656,17891972539582989516,15780877045196535808,71987293950172416,264862059608828]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_54 : List (List Nat) := [[w223,w43,w0,w5,w12,w49],[w223,w43,w0,w5,w49],[w0,w1,w5,w186,w163,w49],[w223,w44,w0,w1,w5,w49],[w0,w465,w5,w12,w49,w222],[w223,w60,w0,w1,w5,w49],[w223,w3,w1,w5,w506,w49],[w3,w1,w5,w402,w358,w49],[w303,w3,w1,w506,w358,w49],[w478,w3,w1,w5,w506,w49],[w223,w507,w1,w5,w49],[w508,w1,w5,w186,w12,w49],[w223,w508,w1,w5,w12,w49],[w223,w508,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_54 : LevelN true stop_T 6 stop_d_6_54 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 438 [4877339826222513032,216242823964134964,10088330620434957264,13522827170935946707,4225392530812450282,12960748230793179626,879556593795005919,4050096456689520205,5592148691312130125,17640854641782771099,4194776305536054016,13315107653195850541,8970138602784374719,6986034074352603098,14065783646307220794,3836314079665249484,14326948977636684501,6646058508225294568,7184441744666936379,14307068964489836267,17352385912985669640,13114757777374008576,845758335926449075,13597180624593001403,4270604089734836451,1138004416249441163,16096140761010911920,13599661702646708289,4005650844896443,12949076276720450443,13271948427532678211,15406916582171528902,280266957286867189,16603415449142442814,1143070970636966913,15263496685520870832,3264350028198379764,3272827397835954989,14104627235339292900,12885997907177027257,13389121113038181718,18086727506074387679,13164823009394348047,16625537987416086195,12886684018960413400,14186258230463083222,5610726453827928313,1090117426588]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_55 : List (List Nat) := [[w509,w3,w1,w5,w49],[w3,w1,w5,w297,w186,w163,w49],[w264,w273,w5,w12,w49,w222],[w264,w3,w129,w5,w12,w222],[w479,w43,w3,w5,w49],[w510,w479,w3,w1,w5,w49],[w511,w1,w129,w5,w12,w222],[w273,w59,w5,w12,w163,w49,w222],[w273,w5,w12,w163,w49,w224,w222],[w85,w273,w5,w12,w163,w49,w222],[w183,w273,w5,w12,w163,w49,w222],[w273,w5,w186,w163,w49],[w223,w13,w273,w5,w49],[w273,w59,w5,w12,w49,w222,w325],[w273,w1,w59,w5,w186,w12,w49],[w223,w273,w1,w59,w5,w12,w49],[w223,w273,w1,w59,w5,w49],[w183,w273,w5,w12,w49,w222,w325],[w183,w273,w1,w5,w186,w12,w49],[w223,w183,w273,w1,w5,w12,w49],[w223,w183,w273,w1,w5,w49],[w223,w273,w1,w5,w12,w49,w224],[w223,w85,w273,w1,w5,w12,w49],[w223,w273,w1,w5,w49,w224]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_55 : LevelN true stop_T 6 stop_d_6_55 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 407 [13505797599849635387,11293654212701760286,864970198516326075,11244781950580609222,1738390425670002813,700515548568362418,13481543112355355568,12817594988931059220,10101191203624980971,13677449510203019754,1277857548484143795,13487782874178449851,10136349575067089693,2199949046536390843,17206677523946671747,17999492021847312320,10655388781181120848,14145238277859096620,4962715760522173369,16129991691633100989,2168549961019309636,13381017691648245235,11839384947518623228,2181114222488536287,14666832876592296395,16185392067521011998,1147609703331409465,4962962739102949074,18429872882429153530,57175690613734336,13481763924191645131,1209459299503496113,15842779283382325516,4467514432197475099,18166309075250634745,11808382275832302396,16411365375834005200,12736479650133496272,1890945396832460735,2304943325162839581,12872377707279661853,13479496940103986486,1138004204518445052,18239330074003198717,18139122375400165136,1221500103847645115,4590062158388318479,1207489145909342479,16118910539292987899,3035]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_56 : List (List Nat) := [[w223,w85,w273,w1,w5,w49],[w183,w3,w103,w5,w12,w162,w222],[w223,w3,w103,w5,w162,w49],[w223,w3,w1,w59,w5,w162,w49],[w223,w183,w3,w1,w5,w162,w49],[w223,w3,w1,w5,w162,w49,w224],[w223,w85,w3,w1,w5,w162,w49],[w512,w1,w5,w12,w480,w222],[w203,w129,w5,w12,w163,w49,w222],[w203,w129,w5,w12,w49,w222,w325],[w203,w1,w129,w5,w186,w12,w49],[w223,w203,w1,w129,w5,w12,w49],[w223,w203,w1,w129,w5,w49],[w3,w129,w59,w5,w12,w163,w222],[w183,w3,w129,w5,w12,w163,w222],[w3,w129,w5,w186,w163,w49],[w223,w13,w3,w129,w5,w49],[w3,w129,w59,w5,w12,w222,w325],[w3,w1,w129,w59,w5,w186,w12],[w223,w3,w1,w129,w59,w5,w12],[w223,w3,w1,w129,w59,w5],[w183,w3,w129,w5,w12,w222,w325],[w183,w3,w1,w129,w5,w186,w12],[w223,w183,w3,w1,w129,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_56 : LevelN true stop_T 6 stop_d_6_56 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 368 [1081410286507465649,13622891699680248313,18090604612717144877,6115832282190247535,1995125082412881601,12762269188490199091,6582878704854425356,5617314045148246331,18218147588946869045,3403941838986365501,6115717134680735221,6614439086601358834,5616381595825673485,6148251167650831221,14127663057092655718,12369904568835156663,5618437818676379819,14895860472798219141,5522753262212931388,16056178107109132475,12374682232639902518,11790674423775666408,3737087632820380579,12775780082567212493,10655440975277936123,10655381813228555773,11808417278770512702,13311717665447685687,10073316291132660924,5620158001707278097,9064562654570466213,1969444140527569803,15919437295494680785,14182648428147691747,1936215855660593433,4921499349579322555,14760777903322742188,2201638997131600120,15831301383922441231,10150299730567747804,6565594438596398301,1133518336302627009,14579524155284960456,57206473766329028,4183443380625355]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_57 : List (List Nat) := [[w223,w183,w3,w1,w129,w5],[w203,w129,w5,w12,w163,w222],[w13,w203,w129,w5,w12,w222],[w203,w129,w5,w12,w222,w325],[w426,w203,w129,w5,w12,w222],[w203,w1,w5,w12,w513],[w203,w1,w129,w5,w186,w12],[w223,w203,w1,w129,w5,w12],[w223,w203,w1,w129,w5],[w3,w67,w129,w5,w12,w163,w222],[w102,w3,w129,w5,w12,w163,w222],[w3,w129,w5,w186,w163],[w223,w13,w3,w129,w5],[w3,w67,w129,w5,w12,w222,w325],[w3,w67,w1,w129,w5,w186,w12],[w223,w3,w67,w1,w129,w5,w12],[w223,w3,w67,w1,w129,w5],[w205,w1,w129,w5,w12,w222],[w102,w3,w129,w5,w12,w222,w325],[w102,w3,w1,w129,w5,w186,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_57 : LevelN true stop_T 6 stop_d_6_57 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 435 [2093676908099869617,13672116003106796317,15119045605673766028,4074593111577572785,18200135860452782304,10024635125610043709,6115786604859130763,5618865621364015932,10043579257026261973,3524272050712294283,7132013547857246734,12157671924456526303,16082612361366222899,3714215150325743444,13166210528256180714,13976897716647344075,3701573947736359402,3675162021454032844,17526977167437999928,5504230866976475421,3457747464544896559,4303958881901716678,4250288249169944808,5634899236622683406,738012699597624543,12286650184772084685,12585371325028870843,12600178059732990515,4467250681939704371,16125999184290499898,16105264653738381412,3913057093485900388,9496740897975782899,11911456754850722273,1363667907945653471,12998760490072984350,17298702536475889180,16523130468021917261,14628272054222321123,12739388456105270193,13545910326932164092,14627915395303850225,15112881585845230367,15625480866519431963,15620959439812791611,612748883136336347,1052477054265577408,13824584973920199903,1118667296987926758,17917093916823670269,14751651489226913357,208547710651898]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_58 : List (List Nat) := [[w223,w102,w3,w1,w129,w5,w12],[w223,w102,w3,w1,w129,w5],[w43,w3,w59,w5,w186,w163,w49],[w183,w43,w3,w5,w186,w163,w49],[w43,w3,w5,w134,w49,w514],[w223,w183,w43,w3,w103,w5,w12],[w223,w183,w43,w3,w103,w5],[w43,w3,w103,w391,w5,w49],[w43,w3,w391,w5,w49],[w3,w1,w5,w399,w186,w163,w49],[w102,w3,w1,w5,w186,w163,w49],[w3,w204,w5,w12,w163,w49,w222],[w183,w124,w3,w5,w12,w163,w222],[w124,w3,w5,w186,w163,w49],[w183,w3,w103,w399,w12,w163,w222],[w3,w103,w5,w399,w186,w163,w49],[w183,w102,w3,w103,w12,w163,w222],[w102,w3,w103,w5,w186,w163,w49],[w102,w400,w5,w12,w163,w49,w222],[w102,w205,w5,w12,w163,w49,w222],[w205,w5,w12,w163,w49,w222],[w102,w3,w164,w12,w163,w49,w222],[w257,w102,w3,w12,w163,w49,w222],[w183,w102,w3,w5,w12,w163,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_58 : LevelN true stop_T 6 stop_d_6_58 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 319 [14669998544711044017,13479853432241113856,2274581828005329841,18220386394016960752,15621820658952808013,2287210400912956379,15106284794245012443,11231164648362692084,18210503759319072463,11221349566922089549,13599951371331406829,2742451037683889332,13596872069998504370,17424801751436675515,17426891866051059090,15986966264984375635,1013889960570096669,11607683623118027676,1124810263994489886,16257042555301064978,2209970951878208435,15136577598368325307,9051279833846559966,140967952228487366,18186906788127677595,16025179444245157453,2159149317739212084,9476537961562336549,7898026884931467373,16025179506016740575,12988220236102491190,1679262322025516532,11246818355156672411,12737067386916522877,212642109836278196,14464479919431016347,5618726194827446011,16078688195623313239,5618726184948737652,15614588735670509399,2263919101268062438,8421477377967781564,4598450599411394745,8421620920229951679,11]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_59 : List (List Nat) := [[w102,w3,w5,w186,w163,w49],[w3,w104,w5,w163,w49,w222],[w242,w3,w103,w5,w12,w163,w222],[w183,w3,w103,w164,w12,w163,w222],[w3,w103,w164,w5,w186,w163,w49],[w183,w3,w103,w164,w12,w222],[w257,w183,w3,w103,w12,w163,w222],[w257,w3,w103,w5,w186,w163,w49],[w3,w62,w5,w186,w163,w49],[w3,w1,w164,w515,w49,w222],[w401,w1,w164,w5,w12,w49,w222],[w257,w3,w1,w164,w5,w186,w49],[w3,w1,w410,w5,w186,w163,w49],[w242,w3,w1,w5,w186,w163,w49],[w3,w1,w164,w59,w186,w163,w49],[w183,w3,w1,w164,w186,w163,w49],[w183,w3,w1,w164,w12,w165,w222],[w3,w1,w164,w12,w267,w49,w222],[w3,w1,w164,w5,w186,w165,w49],[w223,w3,w1,w410,w5,w49],[w223,w242,w3,w1,w5,w49],[w223,w3,w1,w164,w59,w49],[w223,w183,w3,w1,w164,w49],[w257,w401,w1,w5,w186,w163,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_59 : LevelN true stop_T 6 stop_d_6_59 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 371 [16099637827430834029,3430338812676724852,3913063816613902768,17307055123344395281,17991932858087689985,14963014020764769026,17307312457749884158,10051193230971619149,8609610413659664253,13524556640455539611,5616444435103988664,5426019849078104055,5448030810713715935,2377747629833352415,14743461697034164619,16840283629627715532,17409156811423882739,11190683164861587267,16112551591599726411,12934869792406238084,14671544284116987788,13383779717393224091,16076923434775419324,13142854723484563076,14102112716821891475,5493067987095188820,7686345733644303163,5823568069476765178,16208689086200394139,10037706297523821837,17121532730516168461,12830577283187822987,13795897824416992024,17564414065633705689,1220995039192890517,6994364570384011051,5618668105770961681,13635593583087815560,3308788084215995451,13622629167396670955,4277359015601446158,3308996930750389533,13672178282685862221,15839689668105850141,7186570434063755483,13534740040497290966,15119625950492087733,13623669046773007297,15123606191242812861,12127614093594711483,5619231054318854059,921544]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_60 : List (List Nat) := [[w403,w1,w5,w12,w163,w49,w222],[w401,w1,w5,w186,w163,w49],[w404,w3,w1,w5,w186,w163,w49],[w3,w1,w5,w250,w186,w163,w49],[w257,w3,w1,w59,w186,w163,w49],[w257,w183,w3,w1,w186,w163,w49],[w223,w401,w1,w5,w49],[w3,w67,w59,w5,w186,w163,w49],[w405,w59,w5,w12,w163,w49,w222],[w71,w3,w59,w5,w186,w163,w49],[w407,w3,w1,w5,w186,w163,w49],[w223,w183,w3,w1,w59,w5,w163],[w183,w408,w5,w12,w163,w49,w222],[w183,w3,w361,w5,w186,w163,w49],[w183,w3,w362,w5,w186,w163,w49],[w223,w183,w3,w362,w5,w163,w49],[w3,w362,w5,w186,w163,w49],[w223,w3,w362,w5,w163,w49],[w3,w1,w448,w5,w186,w163,w49],[w223,w3,w1,w448,w5,w49],[w223,w183,w3,w1,w5,w165],[w183,w3,w1,w5,w186,w165,w163],[w223,w280,w3,w1,w5,w49],[w3,w1,w5,w186,w163,w267,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_60 : LevelN true stop_T 6 stop_d_6_60 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 383 [15311145648010706005,16911234731124215283,9994476089257095360,12362132464866626659,15882707663696397535,7914702147990003627,10727445727707729164,10021875536887859376,15963881126906355215,13081594957442118043,16084691816898595608,11797946939296232340,12662638548771111811,1036366896900121771,4592259207799728941,1143070970599418426,17727539539171266320,17994118979007630816,16121502447900327200,17631396112134354324,14691016127401388365,15046744655900818897,17921956930258006228,14627708897842761204,13031329210939866033,5616204100179721400,4464431387699415973,13310352250392272668,17493070572757652424,868716493897846016,2255593072510440623,14538984867828652478,15052087499384411353,15552289444806117825,17427172515565846727,12740917343649009408,14106331564883237048,16047133281911948213,6582944155299008990,13310586275069541333,7480734839843443155,1031839662371574230,15399410042924768701,4903845547109768411,6672450053569044363,17302778078681586747,7723036807792504065,13095295352412246363,13677712292858649557,5458729971581967631,17355347802079492273,1267448141]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_61 : List (List Nat) := [[w280,w3,w1,w5,w186,w163,w49],[w401,w1,w164,w5,w49,w222],[w241,w3,w1,w410,w5,w49],[w241,w242,w3,w1,w5,w49],[w241,w3,w1,w164,w59,w49],[w183,w3,w1,w164,w165,w222],[w241,w183,w3,w1,w164,w49],[w3,w1,w164,w165,w267,w49,w222],[w3,w1,w164,w267,w49,w222],[w389,w3,w1,w164,w5,w165,w49],[w401,w1,w5,w516,w163,w49],[w241,w257,w401,w1,w5,w49],[w403,w1,w5,w163,w49,w222],[w401,w1,w425,w5,w163,w49],[w241,w401,w1,w5,w49],[w241,w404,w3,w1,w5,w49],[w241,w3,w1,w5,w250,w49],[w241,w257,w3,w1,w59,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_61 : LevelN true stop_T 6 stop_d_6_61 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 453 [16234902278032265414,12542490836710068123,7199270021354356559,18383659533569553478,8889013359235754737,14319113414432505359,13031082890364896958,17442225994144358647,4331684642248416288,5591585538288937788,18362240910245676741,10169394105348287549,15448394366377212702,13983490773935036638,11004092424655009478,4362596163322439865,15616430406232869662,4331684641704070641,10169393009315636796,2373928925725191484,16073620921340006252,12758434896246037908,13771742175970300136,10020809277208615096,18272475470491226398,14848100131570174285,13771914893143476384,11838475918182839018,13452510374712459179,7227784458528129971,4568581375517429446,17311669858829551102,2297944388506894083,8212066677512474407,1097999738658890690,5124889400904217086,8214447932644813628,9863147937447962399,5616528297772689932,13422041845252693993,12302325549944775610,9994794530222759851,14481691782434317902,16425858494915108493,4358230293737077596,4353648830910839837,12953714508588584684,4544411571860009191,16776979807870384350,13097695062182639793,14317012945354967251,16069961531124532926,15658326527636462275,12952614484123675796,4916539102115453369,286276561048453005,16427329135994891372,60]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_62 : List (List Nat) := [[w241,w257,w183,w3,w1,w49],[w241,w407,w3,w1,w5,w49],[w241,w183,w3,w1,w59,w5,w163],[w183,w366,w3,w5,w163,w49,w222],[w183,w3,w362,w5,w165,w163,w222],[w183,w3,w362,w5,w243,w163,w49],[w241,w183,w3,w362,w5,w163,w49],[w366,w3,w5,w163,w49,w222],[w3,w362,w5,w243,w163,w49],[w241,w3,w362,w5,w163,w49],[w241,w3,w1,w448,w5,w49],[w183,w3,w1,w165,w163,w267,w222],[w280,w183,w3,w1,w165,w163,w222],[w389,w183,w3,w1,w5,w165,w163],[w241,w183,w3,w1,w5,w165],[w3,w1,w410,w163,w267,w49,w222],[w389,w3,w1,w410,w5,w163,w49],[w241,w3,w1,w410,w5,w165,w49],[w389,w3,w1,w5,w163,w267,w49],[w241,w3,w1,w5,w165,w267,w49],[w241,w3,w1,w5,w267,w49],[w411,w1,w5,w165,w163,w49,w222],[w280,w404,w3,w1,w163,w49,w222],[w280,w389,w3,w1,w5,w163,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_62 : LevelN true stop_T 6 stop_d_6_62 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 338 [2106624196224981899,17565565041561058364,4570147448353144035,10224295125842118254,6637809886139793212,1120707221417080260,14471952681342724316,8897790612552806638,4579410114109598797,5693658509665892560,13708712006962444223,10055407936016529332,15616524512885520825,16427227685841616372,13881466121570475836,4332981396411480867,2093677386441595682,5591566435887119741,9042555483966880782,5592234459246960188,11041942330712882509,4330859746048097436,8889115400600296764,8884824632443268203,4347536419137616717,12944716742894941967,10055196328816875704,9011292995237788731,14174148149414280294,12848193334057832019,1092771561626954812,11880290220664049138,15964006263153118708,6507125058834051387,18385064871809561103,12774664920269451680,11880377826548846835,17675380534368265205,14463504884251561744,5638290525810069749,18358570691605762292,1391047406747979523,7824668174394126607,6791151153615474937,7660043304744348780,16112606567083597707,10059652655482386596,37019531]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_63 : List (List Nat) := [[w241,w280,w3,w1,w5,w165,w49],[w241,w280,w3,w1,w5,w49],[w281,w1,w5,w165,w163,w49,w222],[w389,w404,w3,w1,w5,w163,w49],[w241,w404,w3,w1,w5,w165,w49],[w1,w5,w412,w12,w49,w222],[w223,w517,w1,w5,w49],[w223,w3,w103,w132,w5,w49],[w223,w367,w3,w1,w5,w49],[w223,w3,w1,w518,w5,w49],[w223,w91,w3,w1,w5,w49],[w223,w13,w102,w3,w5,w49],[w223,w13,w183,w3,w103,w5],[w223,w13,w3,w62,w5,w49],[w3,w1,w204,w5,w186,w12,w49],[w223,w3,w1,w204,w5,w12,w49],[w223,w3,w1,w204,w5,w49],[w183,w124,w3,w1,w5,w186,w12],[w223,w183,w124,w3,w1,w5,w12],[w223,w183,w124,w3,w1,w5],[w3,w1,w5,w399,w186,w134,w49],[w223,w3,w1,w5,w399,w134,w49],[w3,w1,w5,w399,w413,w134,w49],[w414,w3,w1,w5,w399,w134,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_63 : LevelN true stop_T 6 stop_d_6_63 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 449 [5409094340455216049,11880250570962866421,1097572344214998520,14487916182341931257,7825405036147568878,10445754922515878415,17359423751690194773,8812980555465166368,13319149170564579796,7244906092989303480,14472547908611319007,2480091587525207027,16140052357941951740,11880332402858833410,13599942597953439690,15450921474377071795,5617874220449191602,13635971457249168298,17057890174636905775,13681616589407766978,17442383144359239180,14789481682142190624,5417245324801174317,14829169767028706065,15905795640581677005,13097511977623993307,16963860704634036451,13597862615157496934,13097512032790164917,13597175135610203315,3527826330872493493,8421621364852249359,7911641316208988381,1086727459092414991,1147815424349511922,2160355210222817506,12824879483749261214,12823355336205266379,17632924183117615631,17298905674473738161,3593891250393147469,17514389330682122014,14247923423368969264,13907049744853241338,960689335861853020,13905093538915606363,16946266240183987051,16955363663578786605,1034629159616113485,13675828933927181757,15690089060938599613,14779985203462992833,18220670403349519645,15842491090554920720,13029439490892100049,5439360561529461508,6102394129231879227,15693271947745218773,17442165077728081863,1565870978]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_64 : List (List Nat) := [[w183,w3,w103,w399,w12,w222,w325],[w183,w3,w103,w1,w399,w186,w12],[w183,w3,w103,w1,w399,w222,w336],[w223,w183,w3,w103,w1,w399,w12],[w223,w183,w3,w103,w1,w399,w222],[w223,w183,w3,w103,w1,w399],[w3,w391,w1,w5,w399,w12,w49],[w3,w103,w218,w5,w399,w12,w49],[w3,w391,w1,w5,w399,w49],[w3,w103,w218,w5,w399,w49],[w183,w102,w3,w1,w12,w134,w222],[w102,w3,w1,w5,w186,w134,w49],[w223,w102,w3,w1,w5,w134,w49],[w183,w102,w3,w1,w134,w222],[w102,w3,w1,w5,w413,w134,w49],[w414,w102,w3,w1,w5,w134,w49],[w183,w102,w3,w103,w12,w222,w325],[w183,w102,w3,w103,w1,w186,w12],[w183,w102,w3,w103,w1,w222,w336],[w223,w183,w102,w3,w103,w1,w12],[w223,w183,w102,w3,w103,w1,w222],[w223,w183,w102,w3,w103,w1],[w102,w3,w391,w1,w5,w12,w49],[w102,w3,w103,w218,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_64 : LevelN true stop_T 6 stop_d_6_64 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 287 [10131699818249379723,2291737368717130892,5616249174362836475,12824878566000500491,15987160534119816844,1097499213049007309,2254961164277959104,16111286541012236749,1012349787762376356,1124946552359161003,11284979682412430066,17396304516504227661,7812651188370067744,18286880034604829121,17643354862561238225,17370274434141625376,17641964700726796241,10499262840861171488,18265642486748073247,7053163868523705695,14533168005446348812,992558797836040153,5618464671239197965,11212834073369869355,11185619834389888124,4251616143689954527,15691865871585955995,6705233428331345079,5618292353820281685,7732110690037849947,8992979605813097695,15929759215107224799,12343798267697122812,16126775767410128095,18095422955598961844,15208600630959532877,1048438354835463132,14828867895640773135,9435405412087829429,14450729526458239247,10446499880045876941,16112475363613842588,2484]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_65 : List (List Nat) := [[w102,w3,w391,w1,w5,w49],[w102,w3,w103,w218,w5,w49],[w519,w102,w1,w5,w49,w222],[w102,w400,w5,w12,w49,w222,w325],[w102,w400,w1,w5,w186,w12,w49],[w223,w102,w400,w1,w5,w12,w49],[w223,w102,w400,w1,w5,w49],[w102,w205,w5,w12,w49,w222,w325],[w102,w205,w1,w5,w186,w12,w49],[w102,w205,w1,w5,w49,w222,w336],[w223,w102,w205,w1,w5,w12,w49],[w223,w102,w205,w1,w5,w49,w222],[w223,w102,w205,w1,w5,w49],[w183,w205,w1,w5,w12,w222],[w205,w1,w5,w186,w12,w49],[w223,w205,w1,w5,w12,w49],[w223,w205,w1,w5,w49],[w183,w102,w3,w5,w12,w222,w325],[w183,w102,w3,w1,w5,w186,w12],[w183,w102,w3,w1,w5,w222,w336],[w223,w183,w102,w3,w1,w5,w12],[w223,w183,w102,w3,w1,w5,w222],[w223,w183,w102,w3,w1,w5],[w102,w3,w218,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_65 : LevelN true stop_T 6 stop_d_6_65 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 510 [2143939651083308812,13912198789449464635,2375304390263493846,17999040453152607249,11262802219279096976,2377014185655487900,14826105682516562447,5579002730160127424,14526658627678304589,18284826460018377209,2376152125707099280,17946722401091624013,14248367452037385760,18229457486503364347,14902041798719356864,224604315644317374,2742636085031735036,17558667626907881144,13748322824787852109,14297739940140883450,14609327612107755323,2274581828542200510,17526275532390256880,4312711059287686608,1147803260213514483,16135250737554848733,12460170637053130897,16139922834029928364,1119458962288854644,5620433832333718237,5617919306746424076,16131010493436714780,12888474790192394948,15472168659944920758,16109643893999178747,14897080450535191748,8051799576849273072,7268754538408726006,13622277064638906570,18234630678542929166,13219436667296591100,16117446950780989673,16105144692412315332,3846006873100634308,9749720144776712387,16117307383976062317,3272827397049546897,13818098928942502927,14318836320486618803,7722946862706252490,15929070474644237653,13647867123497095366,8029210384881999725,12886684981033490134,16625817438880065203,12886684018960413401,15055748419390513878,18148610177535622412,10110014759631118182,17639352755099334751,18148041351272098893,14686768209889922934,8957084887739551231,18147468071443234351,18147272088668326989,17302790520882454498,10141416009003691085,16073894540318425021,15841635834319452356,17775924193720187083,15136489068263414861,17946003328802943184,2237885466538933325,15338980986940461296,1081419989096763632,17425798061947307762,3399459037469736013,1191108304]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_66 : List (List Nat) := [[w102,w3,w218,w5,w49],[w183,w3,w103,w1,w5,w186,w134],[w223,w183,w3,w103,w1,w5,w134],[w183,w3,w1,w5,w134,w514],[w183,w3,w103,w1,w5,w413,w134],[w414,w183,w3,w103,w1,w5,w134],[w223,w3,w1,w520,w5,w49],[w414,w3,w1,w520,w5,w49],[w414,w521,w3,w1,w5,w49],[w3,w1,w5,w522,w134,w49],[w223,w523,w3,w1,w5,w49],[w223,w3,w1,w104,w5,w49],[w223,w3,w103,w1,w5,w171],[w371,w183,w3,w103,w5,w12,w222],[w183,w3,w103,w361,w5,w186,w12],[w223,w183,w3,w103,w361,w5,w12],[w223,w183,w3,w103,w361,w5],[w183,w3,w103,w5,w12,w372,w222],[w183,w3,w362,w103,w5,w186,w12],[w183,w3,w362,w103,w5,w222,w336],[w223,w183,w3,w362,w103,w5,w12],[w223,w183,w3,w362,w103,w5,w222],[w223,w183,w3,w362,w103,w5],[w183,w3,w103,w391,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_66 : LevelN true stop_T 6 stop_d_6_66 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 383 [1081419228398401807,10446878749496200697,16845372522520125292,16793708940685279728,2274591655145372048,5618538511269335280,1049602731543633741,17946565209314357279,6723295965005549313,14186318558062239725,16104113573053943294,661843292540482624,13244168101671646431,16841145646340097204,13033288702095085041,17854179557611752948,12949755159177146198,16960806566489341955,13642824943336873654,4277294000489958669,499315094221372252,13967304946628284509,12682386937433088949,9435303755194098617,15370929499374880438,6954391816994411985,12703452832963672246,12949172438762239155,4277297000685483188,11221595932132588380,7725976901876139195,12775882070028932443,16193599320066102709,6638576105986313137,2375002212943180603,67782834300237147,12951142059257957709,15009147061897772251,14772090516483152859,16090390934680090033,18217575922106218964,1228952515112701261,15986967364496006540,15339149607062785420,14536446279418770634,16010240935078707672,14835686057573331452,12826204321003525343,13969270843480267551,13968131628637935816,8037603704999714008,2985669573]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_67 : List (List Nat) := [[w183,w3,w103,w218,w5,w12],[w183,w3,w103,w391,w1,w5],[w183,w3,w103,w218,w5],[w3,w524,w391,w1,w5,w49],[w525,w3,w391,w1,w5,w49],[w526,w1,w5,w186,w12,w49],[w223,w526,w1,w5,w12,w49],[w223,w526,w1,w5,w49],[w303,w349,w3,w1,w49],[w3,w1,w5,w369,w49],[w223,w3,w1,w59,w5,w171],[w3,w1,w59,w5,w186,w328,w49],[w223,w3,w1,w59,w5,w328,w49],[w3,w59,w5,w328,w49,w222,w325],[w3,w1,w59,w5,w329,w328,w49],[w330,w3,w1,w59,w5,w328,w49],[w335,w3,w1,w59,w5,w12,w49],[w223,w335,w3,w1,w59,w5,w49],[w335,w3,w1,w59,w5,w49],[w3,w1,w59,w5,w186,w527,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_67 : LevelN true stop_T 6 stop_d_6_67 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 434 [7803696569868413244,4390326834890399596,12627520263765438286,18141871057076659423,13381256001365815217,17955606462630310857,14829524664954511136,2192353400793648401,7799175265112755917,4366607333870739308,13900010484012134905,2376141049386421219,18353539714063119583,17094308123633314893,12951139885971017643,17560585752689056979,16914308604019686176,13525349887120212722,15254740647453593115,1133565339036864796,15795174489236497330,3463053903394450733,3242858719007485240,15797269657206536843,3766043699280862011,13814429796909003475,7869706162582400575,16898494966058433187,15471750180111295287,4195845927546631858,15789122219051847645,2181962897663380270,7945708598623215323,14608186131853521377,4476491368632237560,1143070970637029657,13110558841424176048,5443934461751936059,13640096344345762635,15762833146534614619,15327638953486205179,7185132222646446934,1111452853738999597,6155659190341976004,10661914457447598941,13607977487454399949,13097513037407368118,7750006447864724158,14813451561361687611,12352174406846229293,13478353448479866301,1134271372517510845,138253588845502]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_68 : List (List Nat) := [[w223,w3,w1,w59,w5,w527,w49],[w3,w59,w5,w527,w49,w222,w325],[w3,w1,w59,w5,w528,w527,w49],[w529,w3,w1,w59,w5,w527,w49],[w3,w493,w1,w59,w5,w12,w49],[w3,w67,w218,w59,w5,w12,w49],[w3,w493,w1,w59,w5,w49],[w3,w67,w218,w59,w5,w49],[w530,w1,w5,w186,w12,w49],[w223,w530,w1,w5,w12,w49],[w223,w530,w1,w5,w49],[w531,w3,w1,w5,w49],[w405,w59,w5,w12,w49,w222,w325],[w405,w1,w59,w5,w186,w12,w49],[w223,w405,w1,w59,w5,w12,w49],[w223,w405,w1,w59,w5,w49],[w3,w1,w59,w5,w186,w157,w49],[w223,w3,w1,w59,w5,w157,w49],[w3,w59,w5,w157,w49,w222,w325],[w3,w1,w59,w5,w532,w157,w49],[w533,w3,w1,w59,w5,w157,w49],[w3,w1,w59,w5,w12,w406,w49],[w534,w3,w1,w59,w5,w12,w49],[w534,w3,w1,w59,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_68 : LevelN true stop_T 6 stop_d_6_68 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 366 [8863318657209416700,14611846784808630367,6725490392407459798,6862144141696715071,351081885192536314,18041174912648934474,14829697218898603837,13097748940499807340,15911476812364625107,15045417776671612123,13903192321229902024,6723295965525675405,5250088652943315471,1135184249822167284,17442331400577429747,3266550283902324528,5570123901869837629,3305041360120983036,13165062745985215339,15195092120198428339,13165520161923585090,15480237258653159350,15985202284239310294,12948647945996261574,12886684028420867766,15471750205071078102,14538989424439441074,15622386609798632664,13097512002857258461,16913482713853048547,15126388020283558833,17696014374725685741,13907049746229152592,14627914932240830907,12806857285042118285,869415578843820763,18148341960095624145,14180668373452192781,12685890059195061183,12428619679698729751,15930873850980158572,7830824461850285279,12685717478412913436,13635593732181660748,13625871284667496659,208622898191630]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_69 : List (List Nat) := [[w183,w3,w1,w218,w59,w5,w12],[w183,w3,w1,w218,w59,w5],[w183,w408,w5,w12,w49,w222,w325],[w183,w408,w1,w5,w186,w12,w49],[w223,w183,w408,w1,w5,w12,w49],[w223,w183,w408,w1,w5,w49],[w223,w371,w183,w3,w1,w5,w49],[w183,w3,w1,w5,w186,w372,w49],[w223,w183,w3,w1,w5,w372,w49],[w183,w3,w1,w5,w352,w372,w222],[w183,w3,w1,w5,w373,w372,w49],[w374,w183,w3,w1,w5,w372,w49],[w183,w3,w376,w1,w5,w12,w49],[w183,w3,w362,w218,w5,w12,w49],[w183,w3,w376,w1,w5,w49],[w183,w3,w362,w218,w5,w49],[w3,w362,w218,w5,w12,w49],[w3,w376,w1,w5,w49],[w3,w362,w218,w5,w49],[w223,w535,w1,w5,w49],[w223,w3,w536,w5,w49],[w223,w537,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_69 : LevelN true stop_T 6 stop_d_6_69 := levelStep_fast (nl := 709) (nx := stop_x_5) (decHints stop_P 414 [12415122004040683356,7808235068035108699,1130956314964070252,12752803404156214258,12750270291060408847,14756972720871795820,13483017012019958751,18217584616375831745,1017174818479213117,1228406496188763708,11808382274793044748,13047980150983090641,5619599390819552604,12487916428193385613,6128779295708802459,6178046649258204957,4464110396220853324,2113698732153990397,7786246519120782303,18090939066830877897,11300902677869510205,16419909757990525711,913011420440687796,5601276504932301597,18361434130999208719,17108168591855816253,18364307008809466639,1084999168887356749,4365047696537665731,17081656548841426718,17357944797734298591,1058614072099990961,13889351667917697807,15337452500769686477,14108019310954076608,2376509862589028809,3400484968694938383,16911557262998365113,14102392984732089794,17432231029497062325,14318309973610401568,14105489265627934912,13890171903542346688,5592508474631766979,16413866756600551836,5425496357166063862,16479202423782198075,3662750632327298243,3513903606337296051,12911339871436222479,14073060865995590452,5419154932541635888,4286946358691419315,3273636662822521675,882225500706466611,8526939019751619]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7))) ++ (((stop_d_6_8 ++ stop_d_6_9) ++ (stop_d_6_10 ++ stop_d_6_11)) ++ ((stop_d_6_12 ++ stop_d_6_13) ++ (stop_d_6_14 ++ (stop_d_6_15 ++ stop_d_6_16))))) ++ ((((stop_d_6_17 ++ stop_d_6_18) ++ (stop_d_6_19 ++ stop_d_6_20)) ++ ((stop_d_6_21 ++ stop_d_6_22) ++ (stop_d_6_23 ++ (stop_d_6_24 ++ stop_d_6_25)))) ++ (((stop_d_6_26 ++ stop_d_6_27) ++ (stop_d_6_28 ++ stop_d_6_29)) ++ ((stop_d_6_30 ++ stop_d_6_31) ++ (stop_d_6_32 ++ (stop_d_6_33 ++ stop_d_6_34)))))) ++ (((((stop_d_6_35 ++ stop_d_6_36) ++ (stop_d_6_37 ++ stop_d_6_38)) ++ ((stop_d_6_39 ++ stop_d_6_40) ++ (stop_d_6_41 ++ stop_d_6_42))) ++ (((stop_d_6_43 ++ stop_d_6_44) ++ (stop_d_6_45 ++ stop_d_6_46)) ++ ((stop_d_6_47 ++ stop_d_6_48) ++ (stop_d_6_49 ++ (stop_d_6_50 ++ stop_d_6_51))))) ++ ((((stop_d_6_52 ++ stop_d_6_53) ++ (stop_d_6_54 ++ stop_d_6_55)) ++ ((stop_d_6_56 ++ stop_d_6_57) ++ (stop_d_6_58 ++ (stop_d_6_59 ++ stop_d_6_60)))) ++ (((stop_d_6_61 ++ stop_d_6_62) ++ (stop_d_6_63 ++ stop_d_6_64)) ++ ((stop_d_6_65 ++ stop_d_6_66) ++ (stop_d_6_67 ++ (stop_d_6_68 ++ stop_d_6_69)))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_8 stop_l_6_9) (LevelN_append stop_l_6_10 stop_l_6_11)) (LevelN_append (LevelN_append stop_l_6_12 stop_l_6_13) (LevelN_append stop_l_6_14 (LevelN_append stop_l_6_15 stop_l_6_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_17 stop_l_6_18) (LevelN_append stop_l_6_19 stop_l_6_20)) (LevelN_append (LevelN_append stop_l_6_21 stop_l_6_22) (LevelN_append stop_l_6_23 (LevelN_append stop_l_6_24 stop_l_6_25)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_26 stop_l_6_27) (LevelN_append stop_l_6_28 stop_l_6_29)) (LevelN_append (LevelN_append stop_l_6_30 stop_l_6_31) (LevelN_append stop_l_6_32 (LevelN_append stop_l_6_33 stop_l_6_34)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_35 stop_l_6_36) (LevelN_append stop_l_6_37 stop_l_6_38)) (LevelN_append (LevelN_append stop_l_6_39 stop_l_6_40) (LevelN_append stop_l_6_41 stop_l_6_42))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_43 stop_l_6_44) (LevelN_append stop_l_6_45 stop_l_6_46)) (LevelN_append (LevelN_append stop_l_6_47 stop_l_6_48) (LevelN_append stop_l_6_49 (LevelN_append stop_l_6_50 stop_l_6_51))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_52 stop_l_6_53) (LevelN_append stop_l_6_54 stop_l_6_55)) (LevelN_append (LevelN_append stop_l_6_56 stop_l_6_57) (LevelN_append stop_l_6_58 (LevelN_append stop_l_6_59 stop_l_6_60)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_61 stop_l_6_62) (LevelN_append stop_l_6_63 stop_l_6_64)) (LevelN_append (LevelN_append stop_l_6_65 stop_l_6_66) (LevelN_append stop_l_6_67 (LevelN_append stop_l_6_68 stop_l_6_69)))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1358 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w6,w1,w5,w538,w12,w49,w222],[w6,w1,w212,w5,w12,w49,w222],[w3,w1,w5,w539,w49,w222],[w282,w3,w1,w5,w12,w49,w222],[w21,w3,w5,w12,w163,w49,w222],[w223,w21,w3,w1,w5,w12,w49],[w223,w21,w3,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 409 [9422306368592918811,1216455745088789292,689834884497205544,13668426731895755417,13672877757399178681,13959219010757205533,1945585282887758530,12882877141869103150,1049533227966472896,1275007637395331985,16216901215131122462,5828139620331581620,16263537162835598142,16646684640139755121,2178613762048400977,6180563035802123180,3178163709981571899,14443538540852423804,8983968203272847809,1980589523959811676,1953291320884599676,17431964620312528631,8970266619362110216,17836360619439916839,9378889334203471814,3997678291349153826,9055065957449311101,3726106764201638748,9023714649778135272,3517543103586842298,13093847377628189525,12914650509497055733,7868753068813413174,11487340857786815341,16877866581383339170,7758131568550906416,6570007948321164858,13448772835472088939,11791448200902523446,67576511443]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w3,w1,w5,w540,w49,w222],[w223,w23,w3,w1,w5,w12,w49],[w223,w23,w3,w1,w5,w49],[w418,w3,w1,w5,w12,w49,w222],[w418,w3,w1,w5,w12,w222],[w4,w24,w1,w5,w12,w49,w222],[w24,w176,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 369 [12983344730231452135,8626495241058431969,6180317193589125198,13165065988688168389,12144535301957395907,16387231197501340412,15471363720257524432,4183343525682131152,3705668894022383283,12950765535439015951,11791473156467334390,4586555488380063395,6587476721215892386,11791446248071584557,11793302594110333803,12805915239816166867,14371745860397335233,14604479229928894913,4106454424771608805,16731128410647623624,16405144266349398180,6812397594660851364,5489502995034688684,16763497543349368808,16910068699491526712,1956057031646002737,12806579259981903899,18234659695420949185,2886295782958008207,1026184900122912782,4810655532832583914,16269398130161726148,14478047350663117952,12804608793411696334,3325923862691584897,4513420120789201448,125]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w4,w1,w5,w12,w206,w49,w222],[w176,w1,w5,w12,w206,w49,w222],[w3,w26,w5,w12,w206,w49,w222],[w3,w1,w541,w5,w12,w49,w222],[w3,w1,w59,w5,w12,w206,w49,w222],[w183,w3,w1,w5,w12,w206,w49,w222],[w3,w1,w5,w12,w542,w49,w222],[w4,w1,w5,w206,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 436 [13065419389457334299,11464787024715822417,14007927816163471805,12416695106481431234,7368160557320088246,8058816283633967019,12884546791829892790,13065190687877976289,2427929145579871057,2486517149548570152,5827453704018552429,8057416623644093948,12350816291045932302,6582888681785687146,13531835450310706924,9370022852828497786,700165383491363458,12446484524935368944,1125824042637942647,13520088657480952752,7118715134585608960,1025525817269447366,13065007450409367479,13961663279005755223,12491961333561611191,11795461016387240165,6182048097118151610,15145029113721760971,14659324217366698893,14104346881373752149,16006601913276612563,6196214244534503361,7476757966130392091,8626369134832007982,14031744661030297723,8462767531644482234,6501823849361275932,13451598131181169365,4475170715309128611,14624280582965801398,7098484581632511515,15687180983594421798,9829221270630808255,18290036267772038]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w176,w1,w5,w206,w49,w222],[w3,w26,w5,w206,w49,w222],[w3,w1,w59,w5,w206,w49,w222],[w183,w3,w1,w5,w206,w49,w222],[w3,w1,w419,w5,w12,w49,w222],[w3,w1,w5,w12,w420,w49,w222],[w223,w543,w3,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 407 [1946449985145936667,12745668592139351342,13701680870335832508,15554396133852546664,7388912660066798335,13145141485213615720,16321647476696891050,8206263181386063361,11204964799916730119,13492408157310262141,16914114509424560136,13185802760630033328,2233097110618750929,5408430657019706765,6124222581833436571,13822602649390871566,1080190164350651308,18261089943747926939,15427954699681199375,15528359704940099183,15258160176350353375,18269761442205641919,18233650954204337423,10038793018443381774,18269849405515103563,14199846994901310461,13222533144533780163,12805452466503770817,13194169473988408657,13067108449583049586,14617228326767545031,6540270485610285765,1974674194991889166,12882032279355595605,16647304351368045025,3147021085386240448,4490587030119197612,12746813994354380603,1005775322539023059,7301992732551953285,16517497978908201045,2189840722668770736,15411489456836535915,55080595708]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w207,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w219,w49,w222],[w43,w190,w3,w5,w12,w49,w222],[w190,w3,w5,w12,w163,w49,w222],[w183,w190,w3,w1,w5,w12,w222],[w223,w190,w3,w1,w5,w12,w49],[w223,w190,w3,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 420 [12877777169357253659,13964194026656304754,14611307607395699393,13898595266211796421,8192540036030378431,1057351314213547790,16099045932993335164,5506632971755894578,1016513556757577067,1962177573435847653,16680057017058125598,8978908254131316484,14219487887318785595,5827441851891406277,830975096289092540,32284626941282318,2892017428954841319,9011316803932631592,9762532370364954407,2892017020929693575,8133370856549286530,16114861568895437297,15197975838398298674,8973438186161080263,12731930962330127115,3349619270648056512,18265487372059507965,9291182993237252875,2132720347313544859,6675957212113126815,11216793780422226747,18116634070250883898,6138635896078131051,16387242456314721619,14115297415861580704,17618327402380594745,7726951873606020504,4196129766382645983,7750316969541298746,12889221554358610858,11791447347428193974,11288899422684363427,17514443097532703651,98942407624717]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w544,w3,w1,w5,w12,w49,w222],[w4,w545,w1,w5,w12,w49,w222],[w545,w176,w1,w5,w12,w222],[w545,w3,w26,w5,w12,w49,w222],[w6,w546,w5,w12,w49,w222],[w6,w1,w5,w284,w12,w49,w222],[w4,w43,w6,w5,w12,w49,w222],[w4,w6,w5,w12,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 409 [2025618979323824155,14347373813364668551,16766158540758506202,3668358816886983362,2209798240851239144,1983851147081720035,13241059761988705154,9422306723652901793,9433784387811108524,11178640209391706754,3178163696294301242,2432537595374939163,13972532609340164226,2319320515904815870,16365562412055537710,9881929191483149217,1263101377390897026,9737488842985998200,2209498828813072183,16265061334101434595,425939927711199236,13820913670887643113,13393987995168783133,10358527356656726459,1980473448668700443,10565402927958069006,13990065052974193394,12803751125798728386,17775781259022049233,7728448199409494876,18167529871504278027,4679442761301631250,16323312443506591755,11593351603668329088,2368909218310966286,9359061811999149718,12353310672501760550,7392674158782254698,3020274400627467]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w223,w4,w6,w1,w5,w12,w49],[w223,w4,w6,w1,w5,w49],[w6,w1,w5,w421,w12,w49,w222],[w6,w1,w5,w12,w422,w49,w222],[w223,w432,w6,w1,w5,w49],[w6,w221,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 393 [4229135393334492347,795989157949911272,16999798926639566355,13100807948352881453,12928536720688201406,3950743617519475766,17058420167970051795,17053599930955779002,14622254275605858467,12013935922445479086,12885061002480259491,13406911993956456118,14601694099677618998,7421858328099830333,12745676987833523195,1016460780148956045,16181601823895862075,12745427854922219554,15842534480364617965,13531012007758732721,5886683117329101243,1953209502705654542,12804607968507992963,10583498379007996721,13844067500816372368,16153335152588348171,12745675245042203570,4265153767339503803,2165883646540432312,13528474334363582700,15063701876627979979,2162010455769355520,7723935816449132495,3796784534812799203,15361588099857570819,4475183634576421308,16190969083509409257,11389623114374691601,11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w6,w1,w5,w187,w12,w49,w222],[w43,w6,w176,w5,w12,w49,w222],[w6,w176,w5,w12,w163,w49,w222],[w183,w6,w176,w1,w5,w12,w222],[w223,w6,w176,w1,w5,w12,w49],[w223,w6,w176,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 442 [796604812008033051,12745662152974332344,15789092592419922352,12732283966741780747,15783721530097298208,12757338936948165595,17777751581418909968,2369095886120387629,17045782095495456270,9405818573282355602,15789922118095712808,11036019116111232219,2918581471321417762,16792551783679193640,17783702080996139184,7481014077057079053,14294619491104783030,10210975081980161134,15819134673916479560,14825510141992241931,12992234773077410247,16127583376705049789,14577990354232079551,13672281821469327318,13310591073501571832,15871493355477007805,7822410071728729585,12325934069577399211,13452499179624381642,12928686550670007062,12913709343421697590,7714122878628345524,12682981193956147935,4451304716496715446,3311413323122306318,17072076804177948100,12595062689793607843,10288625351038528699,16928093032900390058,13408161282888119984,7758073483332657390,11749507929011346227,9524540034925597457,4196732593207208749,9286194819094950826,14580873769204]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w303,w6,w3,w26,w12,w49],[w223,w6,w3,w26,w5,w12,w49],[w223,w6,w3,w26,w5,w49],[w6,w3,w164,w5,w12,w49,w222],[w6,w3,w59,w5,w12,w163,w49,w222],[w183,w6,w3,w5,w12,w163,w49,w222],[w6,w3,w132,w5,w12,w49,w222],[w223,w13,w6,w3,w5,w49],[w223,w6,w3,w1,w59,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 462 [1919005894817974945,1880847344322908554,3363271597123234318,14604525887336139675,14617496895031655871,14609624194428415420,14752891548258319039,14680521921824614460,1272218171729488569,1025065064376218603,13385801150802690976,4450642764902947902,3731225445149134097,1768279899065057275,17999403484283345576,1880844496483247149,12942411546989563418,4195606850892870574,12266375168543077290,14182083319534756828,11507559046055576793,3206986833389297289,7836271031267545030,11649417005003006230,11991425659966570497,11290679461429348267,9852064951541896463,11478473807602845223,13515548552947025076,14279919581344460912,8602454052303154210,66459644445002640,18212468704764801375,9443230935448991253,1995582136900616401,1002910051127243195,7416037387853983408,3522202353223992928,7908855438131782556,15208428282847325638,7717969159231684862,7776392527796188851,3571268294004109]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w223,w6,w3,w1,w59,w5,w49],[w223,w183,w6,w3,w1,w5,w12,w49],[w223,w183,w6,w3,w1,w5,w49],[w3,w1,w547,w5,w12,w49,w222],[w3,w1,w547,w5,w12,w222],[w3,w1,w5,w538,w12,w49,w548],[w303,w3,w1,w538,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 372 [15476856291381316972,5835452963715347176,18126299909887825167,15937462634589007355,14825249492805866347,3313397591811382107,10226385907857722859,15654253718944992717,14829785254187826392,3941705990080150523,14627915461089998515,15120195349069503819,7834886427753328124,2170009602232171549,3591254359551053372,3313359796093255923,2111394291591801707,15623250688499232993,14992202782773334481,6582887558521082321,2160352594572950813,16275923093258690509,13957430270942572464,13957139601059490946,14612233456955497617,15110060214293545409,1129468568242379802,13505753086277700292,16262566542382840753,4682276388530597526,1288235299970788476,1982113478005154235,2887055545479195406,10419618279854908137,4680382405873998121,2163370339862294971,16999887915560271197,7931983598583136604,2067962754029949209,13596910106866803009,3133964255052381773,2180554416533224254]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w423,w3,w1,w5,w49,w222],[w223,w3,w1,w5,w538,w12,w49],[w223,w3,w1,w5,w538,w49],[w3,w1,w209,w5,w12,w49,w548],[w176,w1,w209,w5,w12,w49,w222],[w3,w209,w5,w12,w163,w49,w222],[w13,w3,w209,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 404 [6655848432884094437,16446630434581103964,16158399990616613811,373222315249370038,12817694315049641003,88870319776601547,12844260700900757012,2284323590439693118,12961899719615576862,13317070090663938828,15050103411393482972,1210074942405982400,1014929893501770078,12285275881156055388,12908442092283012091,12800254390475373230,12820356289238097439,17928231638905212446,17707544262042508544,1953413368536365824,13396961006320726448,26206975856483998,12532317085208739165,1099142255048245596,16265789161753746356,14135745561962945283,2480126744751705634,2039141394572581659,14246503878336728078,1142595942688411598,3696522680524816628,17749494962923524831,1009055304637532736,557524516778356216,13512256797265598843,11025035143253709149,649048018032087775,1229079294859219147,115420069350203579,8897873860947354231,26280300866407323,1157648428335602571,196915647]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w3,w1,w286,w5,w12,w49,w222],[w208,w3,w1,w5,w12,w49,w222],[w303,w3,w1,w209,w12,w49],[w223,w3,w1,w209,w5,w12,w49],[w223,w3,w1,w209,w5,w49],[w2,w1,w5,w12,w287,w49,w222],[w176,w1,w5,w12,w287,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 406 [1079875440961417927,16112521211019969223,11212790090561075026,13239106147282824364,15762851354946030279,16514121399314074330,5497905842132008845,11036945188334042236,1953291323574065963,6664392505741235579,8970323269746785294,3312608425061895119,7124566635449125765,14611870475476318385,17425380093632851450,16253937325845530157,1085872384051845840,14689558753971949076,2169287709641333518,4308760936139972907,9304097212802481099,6635422227165154840,3583459831678483377,3512583271776957419,1013801414531161777,993981624071556555,14642941771780374285,17681941150194207920,1843908542076773933,12312302349436325401,18030904012617461427,1017445048991835437,13644760337933328875,3314574371634277723,1955054511909223798,7124442938541716822,14033888393829605817,2000155354938352418,7421270477386081819,13453395553513555692,5886685592055388961,12948097100945248693,2525994675540747043,12384039916836111554,7124601351219297311,14246488597893769165,13977981438711884910,43964]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w3,w26,w5,w12,w287,w49,w222],[w3,w1,w59,w5,w12,w287,w49,w222],[w183,w3,w1,w5,w12,w287,w49,w222],[w223,w3,w1,w5,w287,w49],[w3,w1,w549,w12,w49,w222],[w3,w1,w550,w5,w12,w49,w222],[w3,w1,w550,w12,w49,w222],[w3,w1,w5,w12,w551,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 339 [16299097728556871906,12876373122366411568,17366172206719769522,13532036984305929035,13597839580974798363,7808105056199329116,2067914375894361359,16106857976065424699,3321714092062126194,5901587078054810901,3311848999833898326,5824594767527405270,16558418485715195371,7634009149603183794,6150603955393032927,3322317680122867227,10584934854599958964,1518133491101438334,5900193531829531694,3355948267133952437,12428621584863923861,13933202306716408860,15763741827621639621,12745484169564066751,16264237798839935411,2186939066881482387,5900061994832367532,7041689433360634238,12882032279355595605,10777741801943360481,13458386886415468828,13241725576085158594,14645244956770638867,1034731517878855115,16628682637290811]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w3,w1,w5,w12,w551,w222],[w3,w1,w455,w12,w49,w222],[w3,w1,w192,w5,w12,w49,w222],[w3,w1,w192,w12,w49,w222],[w3,w1,w212,w5,w12,w49,w548],[w190,w1,w212,w5,w12,w49,w222],[w2,w1,w212,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 354 [16263594892221558299,16509794447019350882,17852803059417185938,2184774938169446208,16263539360162702795,5035499488844589970,11032949640378011163,13957954936984624683,13266226822245433778,1218510573685354929,13964193176289915321,6655218310346160065,13509862377289539757,9087062479664454577,16791364713656476080,8983626802436020504,13519260800373365681,1360570992490703643,1050160228409981195,18434376754279882384,12805376259351665984,1147268962814009009,12757305835099242452,17416194578401243568,1016555735066090320,17441046355584924603,2355577090749624912,8949633757622707890,14400200713969605403,5129028056741007607,12253000658362772986,800312252534233867,1016537180216091056,13991570430187322299,2453066577469431596,15438611089837466219,18297070849251979711,16087139192761472015,13507104155602233714,195301280]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w176,w1,w212,w5,w12,w222],[w3,w26,w212,w5,w12,w49,w222],[w43,w3,w212,w5,w12,w49,w222],[w3,w212,w5,w12,w163,w49,w222],[w13,w3,w212,w5,w12,w49,w222],[w290,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w552,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 424 [13698591186509127195,3324431546278947874,5633285011251426015,1101064417229005419,4680382832299685828,3309200351944571437,8277384465831351311,9430305820180871854,2465087071461550640,3225107301227349799,187217008957111054,3110616329374183968,5834858683977106703,2071953574261248241,9430277597558459340,10939749372598083348,795897993274593038,634024931815395561,9331766482073275424,13483242495183694635,8914278487724641484,1011206747851027167,9428054886771009944,13151319556250671121,1050481764960291591,1007060346754622929,12745345394175827835,12731932408084820236,1011917984683331216,16073348035120843520,2170738471171266224,13596503183285489187,16100926880015497623,7777999191300356482,1021380450609574347,12442351314444950444,12401818999392523643,6677814248496438043,1079809427646491996,13271528563510796187,16117446815274277787,14974747499549490306,7052708442020921599,2189892240529056783,2163151692516178747,8943673886887678693,13046679886352151567,12949357855212596819,531837465870579]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w183,w3,w1,w212,w5,w12,w222],[w303,w3,w1,w212,w5,w12,w49],[w223,w3,w1,w212,w5,w12,w49],[w223,w3,w1,w212,w5,w49],[w7,w213,w1,w5,w12,w49,w222],[w7,w43,w2,w5,w12,w49,w222],[w7,w2,w5,w12,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 455 [8970213316131322907,8992504329276231195,14397958426793066721,13963348800098525143,8659845719437390279,16138699789667238623,16702381828971151506,10583209643326885057,1013504191373373906,13933082764146755865,2166425698428498197,13460234153657848058,13094971774449003708,2075246746801007390,3110769207124544286,14644387620970265516,14685337660605692795,6634058497735569867,124712501882633137,12924019410534797489,3692392294060612405,6623487951985570703,16243340561745108971,15906013357459319792,1211710971057602768,185455970526170289,11055792602711378891,1445445409605476753,8277521561369821532,3313061243126438710,11771269846814401463,2211649079398308410,5977332019755320031,15051589559651126779,10583403405501223676,16076514426806657459,1979101103385590114,14371790642252587231,13672293714166284994,801835219906911022,7735264352083781298,3110873586273269695,12876478403559828268,3183062154295255842,14447745581315416615,15784603986516176014,14703866733917895694,9740707840605430386,2748992374937103298,8054296214198166959,11244919506034649771,773190246560631654]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w223,w7,w2,w1,w5,w12,w49],[w223,w7,w2,w1,w5,w49],[w7,w316,w5,w12,w49,w222],[w7,w193,w1,w5,w12,w49,w222],[w7,w43,w176,w5,w12,w49,w222],[w7,w176,w5,w12,w163,w49,w222],[w183,w7,w176,w1,w5,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 462 [1070655166449841067,13744633989955486651,4521248104320282800,3721726338397234171,3308996971401474783,4451737224756604931,7885015066876458510,13469320822433527507,12172254130508377803,12266376770569940682,12263564228940676971,13199481212643484667,12885061018344203178,4196732988533429942,13257281186433311658,13897842484411505521,1043026275967558077,15123286625605115504,17497013086072777138,3313164083014117677,800245503410353097,12988857074061251295,1948681069602402737,1977281931061080159,12881069749378789403,17508902637192265392,12837143548367399213,17955288557153005744,800002421360353131,4766816304089017355,3038930154096042788,1012050291942361986,16321609082660777096,11737418352043998128,7360339684068871182,1004551397166990946,3310394538630242171,6968769616920053481,16099460942546013734,7862839282815072176,795745580258143078,5385120691186494566,13669791856813145563,12735538240186016461,18265715998299371104,4961571558448238108,14976074872043555803,12731887071174579910,13668619197829135801,17565100808829006797,6498128828572372864,34390463870066461]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w303,w7,w176,w1,w5,w12,w49],[w223,w7,w176,w1,w5,w12,w49],[w223,w7,w176,w1,w5,w49],[w303,w7,w3,w26,w12,w49],[w223,w7,w3,w26,w5,w12,w49],[w223,w7,w3,w26,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 412 [796766360840415980,7903464097533839886,13166852244821303482,17632946907792453310,16126441274246216385,13545979524670992242,2242419672939752379,15842480762382978732,14529420791252475852,12747504376142869310,12325802063185038506,10105724305763359539,4423343401587641331,4103639470330033062,13516110857719874271,7710215352256966134,16419107609276902379,15466169506095904464,14604837979436168038,14680306226203082446,12595139525179116094,6582871376442206956,10135967713176757683,6582871375272082083,4195848243562325427,15471750230304597690,4452387584528479922,10327594879658732090,1854946084830139123,6781489879996599833,13672008021465615052,14676592213864853740,2218901309875813579,12745618014593015569,1374084977432337339,16081814129972739067,16155498450354029698,14684881642016988211,18288239631466744576,18091517231440706093,4245550614952408545,4196733231956798187,13348629768338935322,16487423]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w7,w3,w164,w5,w12,w49,w222],[w7,w3,w59,w5,w12,w163,w49,w222],[w183,w7,w3,w5,w12,w163,w49,w222],[w13,w7,w3,w59,w5,w12,w49,w222],[w13,w183,w7,w3,w5,w12,w49,w222],[w223,w13,w7,w3,w5,w49],[w223,w7,w3,w1,w59,w5,w12,w49],[w223,w7,w3,w1,w59,w5,w49],[w217,w3,w1,w5,w12,w49,w222],[w223,w183,w7,w3,w1,w5,w12,w49],[w223,w183,w7,w3,w1,w5,w49],[w427,w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 459 [14037660190774585705,1590171715359931490,3971095366928790,17994995435868769532,14631086204260152621,10217838521858740473,12811787320338195167,14025017704816963771,1006496293554355395,12698758925130512877,16103949492190952220,10965697405992353744,2207572607232253771,16216636581178564353,12961618116748378381,3319644605008387596,16077408403623536319,16134759142601915810,10093054677260619682,13022403938287823857,57379311322717878,15856943997941279947,1517462063914096856,10167951463906381243,15258122476342840541,15912824663950876123,16048221935949037496,14473681745602993842,13623333405775170576,3183059485780324831,12808731788465849015,15763093234566649777,15977323282867539930,10024690932219108799,10019152308735877855,15110385835163114379,16128431361880698353,1423338438179888063,13673328601266827999,5412490221130133516,7651049320083545947,13967575258545169119,1225244978121400790,18094619924522540539,3313258353830727965,13673156827294796907,17425504281348853999,15052632844514889472,2106907396401921233,15120733356022373883,1016917343762243505,3175367788718021724,1211698212866469137,13424687060335267102,13901695936304557769,18166092282386898862,1151796703170182113,126128]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w293,w3,w1,w5,w12,w49],[w2,w1,w5,w12,w28,w49,w222],[w223,w4,w2,w1,w5,w12,w49],[w223,w4,w2,w1,w5,w49],[w3,w1,w5,w553,w49,w222],[w3,w428,w1,w5,w12,w49,w222],[w15,w3,w5,w12,w49,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 379 [1351609148806381793,2169286762045890860,3311075989208699309,14042483330096819337,16074451249430454078,16139262731516517026,2163050393690305970,3178149706093146651,12948097092356428485,14033975867003265635,12889208736857580210,4970300526666998855,12326030760515402923,16936643931556064392,17756336447124909547,13166485607749090093,13127424907361042111,69482592144961766,13747456518642470845,14318841825884817078,13747957805078721246,17201145587601686214,3246791226688723664,12279958890072599403,3272827395482844011,909949230272805739,16590821290714136026,7184281432628287009,8896715339973733947,15789122347318794215,4275540872596350267,12880772238528970043,12890106072886260417,3101697845458295597,8983968203272817451,3350035654401330780,11181859453118493407,8987828028192251789,16969194954251074941,3348347068161634535,2886373841565088635,12431018780127257566,33959064040]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w223,w15,w3,w1,w5,w12,w49],[w223,w15,w3,w1,w5,w49],[w176,w1,w5,w12,w41,w49,w222],[w223,w3,w1,w5,w41,w49],[w3,w1,w5,w12,w430,w49,w222],[w3,w1,w5,w12,w431,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 406 [3726106764204850012,3722176347540857064,2212229644124220395,14218802116689190577,12334785115291963609,15870055316038071011,16203737277769071043,16112819150072778547,4195731586099752114,12964635785419043050,4518138169580493998,5574221158937239969,12266180563175447643,12266184473958851491,18103902304609739676,1949585512531603517,13554534919377212686,12836136513140300571,1953188790462065773,15793555110237368550,17031306601864218236,14708681895201656518,4299876881771248315,266854900440479006,959501352272258622,16149465928816447973,963406510777323601,17671556756495228597,13114575965671254829,3205466912230323549,42668769452713596,15815247139541200955,6323547442069060571,6191092637435788302,8984027300829625517,5887923265547804475,1958048522066571701,8750583899646703134,13964468150439976457,12962798240075594442,1034839098302082547,255494827323]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w223,w554,w3,w1,w5,w49],[w3,w1,w5,w328,w49,w222],[w223,w333,w3,w1,w5,w12,w49],[w223,w333,w3,w1,w5,w49],[w432,w213,w1,w5,w12,w49,w222],[w213,w176,w1,w5,w12,w222],[w213,w3,w1,w5,w12,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 374 [6188988088635315125,16554199792638551397,7197028379346556336,13645346010135161630,7125169715956923899,1016514862427475483,7928919548149766971,8983626802436309051,14219487887319899707,1005345119345006021,6646023577808026446,15882803953058667627,7713271075469831275,15047331607383642382,12740919420098270896,15470663759067729846,15481245895523899126,13814470660897296584,13165643339440637663,6659518088833005235,1038973678989949741,7722947044080249820,6875707575666659691,12888676180163999420,15471750213994206902,18089982197360932530,18139809959146994956,1968549907312393723,8942753696123564612,13979210290665938715,13669935287513231538,12746838101372024759,4529251693982365629,4327386068868336395,13957130993140948843,2020721219287040434,13974026272140800452,18310470447622996734,5598504763103920642,17497852187189818587,17776766417436879917,13237583125735623725,2577659306119853405,13967284082992880395,1073975906487]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w213,w3,w1,w5,w163,w49,w222],[w99,w213,w3,w1,w5,w49,w222],[w213,w3,w1,w5,w12,w49,w325],[w223,w213,w3,w1,w5,w12,w49],[w223,w213,w3,w1,w5,w49],[w2,w1,w5,w12,w422,w49,w222],[w432,w44,w2,w1,w5,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 493 [8218674282388567586,12837710109237529447,12837431266712606903,12745816040909454376,14462116037872729128,10055405530915260083,10026070759425411963,13124118695383874620,2487311590032353384,2484715456596642683,13975481341692797579,6566964636289802812,8584117674896481163,2484580151654570987,1102608887166799693,2576774917069337124,16324177224218151726,11186130209596031472,12954239019145538715,13096662058037986246,12949471873824669939,12410861717799624895,6587634904811257260,16977464058793647099,6195560062902819675,18116691629841274173,13816959916717356991,17776782789060595190,13969550002780036998,12961276026139034077,13098364205521493951,13165908145631310783,4331737138320553663,7780930692746919019,6574529758620380044,11258272752334535485,4461727600277180701,4404076143705800027,13813620549964753915,14042090557349814198,15267132040931619796,12816620849541730771,1946034287576080319,13957135411050492338,8942753696818770363,16301688263805704987,15272465810308869060,12733413422943448252,13957137668281121888,3173643268458086091,6319315215912217643,7838060721188600619,8875517699689899691,17035969915485271656,15801965594663387190,3709694900164221819,14973273513481057212,2748]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w223,w432,w2,w1,w5,w49],[w2,w1,w187,w12,w49,w222],[w2,w1,w5,w12,w312,w49,w222],[w60,w2,w176,w1,w5,w12,w222],[w223,w2,w176,w1,w5,w12,w49],[w223,w2,w176,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 423 [4313106673996402411,17042725155930574316,14972989689157307064,15836180972065307326,11772651072439506608,14683624827407590310,3273041588585786219,3246791713301398379,14042060133791132523,13606232302786719937,12804492601675436799,2585826917977874866,3106963334081940286,16624970813251914718,12887546073535229424,12803929119129711584,1031801179352010321,1953167074173586203,2453096457869925195,2003164136179786275,12406848186156256027,11592243501823896620,7907677047315554495,14270512232686955550,2176395428599088830,13170442677011221259,6970388886140073402,1037176698513899747,14825210876998639531,14450556833623621054,13452499179624382415,13673826660995413686,12889133584869416638,7740363171863159517,3691876339581390427,12886688288426949483,16963770493742276454,17148420074651676139,7892268928145816429,7740540886079896790,17035828678613658860,7776776390458501933,7740540330682641388,6570007879601711917,14317482436431932205,15399409005752282813,15331061852280370610,16139611797679972002,11583520685149051330,13815014648902109708,264222927]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w2,w3,w1,w129,w5,w12,w222],[w223,w44,w2,w3,w1,w5,w49],[w223,w2,w3,w1,w59,w5,w12,w49],[w223,w2,w3,w1,w59,w5,w49],[w223,w60,w2,w3,w1,w5,w49],[w3,w1,w5,w555,w49,w222],[w294,w3,w1,w5,w12,w49,w222],[w3,w27,w5,w12,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 433 [9834925891791722564,13527595082315411459,16764794234175290760,12465307153300777008,13669463730049125946,13561371347600126163,16999770135819806140,7738889413875055629,7772322955526551094,3961843085874704387,7844072063589858662,13024046964461716491,16120281646815820767,13535234114118380492,14144327363357375711,13689744252927208526,3268307021270429179,4399662706188835675,16946426437093363291,15995637350041250781,13632610532577820125,15468525231304228285,12343297489920644016,5421601011086920636,13180746821521991013,14320712161791733438,6583081119107999947,14042168003490363085,16583976014940370539,8625491759656580017,14972181510088456119,6150877312687662012,12746233490269625436,10570442842364363457,14616282736398773035,4767001771866383815,16081928495800919106,17428581871511895490,16317738624300743725,10890409901865969792,3312265015369562039,13771782928312162252,9024053528756859570,10363814304019249715,8235550]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w3,w27,w5,w163,w49,w222],[w109,w3,w27,w5,w12,w49,w222],[w3,w27,w5,w12,w49,w325],[w223,w3,w27,w1,w5,w12,w49],[w223,w3,w27,w1,w5,w49],[w223,w4,w3,w1,w5,w28,w49],[w176,w1,w5,w12,w28,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 398 [8616203291269669351,12157950814683954808,13245907334598879899,9982079258232046001,8576990188778299918,5377547838275656732,6784741209001604980,8876163545921166888,2177506318583822203,16725860940944997787,6646077453886351415,4877339713904817610,4450464827067067188,958456100065555420,11244658809709613837,11593281663448079195,18425133444217674803,13900987221567323661,14581708720097213349,12942967339900091301,4195729996316883630,16979039449557646794,13030525373108010675,11789485090855057861,13617632910309041052,7740195974336461883,15473354776141049334,2190638623730747056,7162621949333386987,13145275994102021174,1953248439218477857,4255368666879957845,16438756720699909691,7224250654874419904,16268202326943800932,7848770046036173920,1270932571]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w223,w3,w1,w5,w28,w49],[w3,w1,w5,w12,w434,w49,w222],[w223,w556,w3,w1,w5,w49],[w223,w467,w3,w1,w5,w12,w49],[w223,w467,w3,w1,w5,w49],[w432,w1,w5,w284,w12,w49,w222],[w176,w1,w5,w284,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 392 [13059121582908128827,5901539799050617315,3311848999833898326,16146219424217687613,13316780217209261393,13068132008413083855,3198331669933196629,5828702708410645531,8875322746432223600,12890756908400264235,1034839098290679283,4484269891983879483,12987048595906868192,13570754035981837651,13131943207192867045,1143173242675736166,6646023577806110160,4353588906990197867,7713271075475094635,940458455055733006,7713836491397223787,7884446130513865612,872974828094303739,15955410153013996909,6659481806291438701,1038973678989949741,7722947044080249660,18116692245583417707,7722947044080118635,3313359793681018363,17298058967727827819,1143101821507345664,1972508132512955856,13956850635090539803,16285582350751949239,14970739985369671344,13237583161062178239,13240531115214090673,17779895629098388983,12733562974750072109,5179617591432497633,805093329681769070,14145457765952531467,16072902236798374990,50084384782290]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w3,w1,w5,w284,w12,w163,w49,w222],[w3,w1,w5,w284,w163,w49,w222],[w99,w3,w1,w5,w284,w49,w222],[w3,w1,w5,w284,w12,w49,w325],[w223,w3,w1,w5,w284,w12,w49],[w223,w3,w1,w5,w284,w49],[w4,w1,w435,w5,w12,w49,w222],[w4,w1,w5,w12,w422,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 506 [8939399732930634159,6720883330265888985,18289320160027402107,2747911615551634957,16317088880273027574,10171794793231874256,10084112754864986914,12836510130939137419,15544093982905430519,16203788239441326584,2943305590571661503,15543183747862475405,12745962061307492568,8210592665648128552,2852783625600553186,5441670152083075735,17848373047107482102,17921995239272111473,2932655397254143937,16339329614954046898,17441246121911546354,17357602110134261696,16959391961804705729,18229497128716069723,2861957432224456571,16203745661867017426,17343568939422119614,1135187347865733910,6648936219974553548,1654456084479204667,10113795429132635276,16098986519187647323,16108368694541680352,15979224587443812306,15622623988092034504,15046764741831547085,13164251361989674333,1654710817949341894,13905099969106242411,13314538078289530731,6648938902415332806,14946194183263304588,15964252525645184950,6619601420298287979,7740381042963082091,14967351338115194764,2150971061819005128,15622386605448010973,16050219658480833981,64950066835602909,13817524513180883739,1955332231990983617,16999889016409828379,13608712234491898812,12689969453439573790,12803985645194910497,13020383417671464116,13020383400491528628,2502961408156742068,14036538336994970812,1953362868425180770,12145827560683]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w432,w44,w4,w1,w5,w49,w222],[w223,w432,w4,w1,w5,w49],[w4,w193,w1,w12,w49,w222],[w4,w1,w5,w12,w312,w49,w222],[w60,w4,w176,w1,w5,w12,w222],[w223,w4,w176,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 382 [7836516769051520044,7776711286770686734,15801964949498869484,8897946343551237116,14681996193273461811,13452497007175974095,13452498106419756995,17054002507395382979,13571223560112635051,13118348458791365389,13577169555970340406,18142395318448349116,15882791824070130989,5417068851528273643,3513665537896013675,1953431197291696908,18305793396258511627,2164892361106383362,15937659530135133997,13165113194581253995,16262693632950251696,1949585512408095568,5411949111728085771,2355987590904748875,2003164000905093667,18243513303228418843,795988195581570092,14034452722479270844,17035969915484653186,795787159186185286,5434795492783711812,13550827968910809924,17009583397357887043,12370100635063614635,16999959379994938891,1034538649587157931,5417245325040750187,13165760301451602763,14317195788322911414,10092122409424203256,16128198847747707615,11586193851398450018,7925204417221848371,63859138850508246]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w223,w4,w176,w1,w5,w49],[w4,w3,w1,w129,w5,w12,w222],[w3,w1,w5,w557,w12,w49,w222],[w558,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w559,w12,w49],[w223,w44,w4,w3,w1,w5,w49],[w223,w60,w4,w3,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 435 [7723089436168940780,10010493916721933292,7776709319729129708,7722946778830204011,3272827396762196827,12885061032756767339,14318831844965331174,15882975888154635768,16108368075259013933,11586086875935194834,13681337249585340618,1031259427519940687,15603771715959931648,1045748301850756239,7683390849747502218,7071185967057214238,9404121282355342094,8911145670573999394,13241077477598695030,14748545907696523994,12881070891972866534,13343088804551049905,6677385913266845015,4774422692963941390,1023515755123576356,17018754361532236970,2490141348337143490,3086059272462410476,17031747950146890450,16123417786774962659,4594181526216753360,12349909026431478558,13165829083621014579,15473351698317831022,13814337759575116909,13153904467960710324,953544016235509967,14606514148402204108,6104847368924676283,16964697740840982102,14306915735457457899,6583009650852194507,1021746202163307404,102]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w560,w3,w1,w5,w12,w49],[w67,w1,w5,w12,w436,w49,w222],[w79,w1,w5,w12,w436,w49,w222],[w26,w5,w436,w163,w49,w222],[w26,w103,w5,w12,w436,w49,w222],[w223,w26,w1,w5,w436,w49],[w26,w1,w5,w12,w295,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 374 [4277553627523705915,4317928312423037214,2178525804298460219,13491408148920744877,17076712710701051067,3331516569555299499,13523162529266445292,18171526618381433630,13817292276252818222,14033993224442406183,8897741660251454511,2232697611375257074,16347940916362370850,2866484846152107969,13067106405314595595,15548592122360940487,2297385324041978085,14109249737916031950,17428401821175652847,16700441292714028589,17447774009186811395,3413178468377866786,14680534071053907186,6786349459575716366,13599406029014052832,802254269985795003,156990129436303883,14709539221079458334,12889527309220690892,13527899452449107451,11591337159700492508,13527893770539612941,845757249132104636,16130768974898323707,17523308084648407522,16347906186066013741,17364635514790960646,13899566461302636077,14734788467728599820,14894497842143694347,12686286913917992652,14703338014971465229,13536654777635288288,3313440828461677755,13532397468339929214,187]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w1,w5,w437,w12,w49,w222],[w1,w5,w297,w12,w436,w49,w222],[w223,w8,w1,w5,w436,w49],[w8,w1,w5,w12,w295,w49,w222],[w1,w59,w5,w436,w163,w49,w222],[w183,w1,w5,w436,w163,w49,w222],[w1,w5,w295,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 349 [17129406801591012784,16348025986904808199,712377687444286904,3295985028844993467,8052702390988616203,17127201480673056509,10245123693109139377,8969801407572794156,15956009918545006173,17856133581169874680,134982078077582893,13525360474215401422,12961425402145856691,13527881698116418492,16937684936959921084,13816959930191515568,1130595019056788436,14856794894763949038,5408173225908482528,16347922452653530075,3312342210522758584,16995437429653236670,13118945082912857067,3313440826251260653,135033001842835662,1048532702974426046,6164666252809554763,17930254045676539277,16562224796932194589,13785392623205978608,18435723501696775348,16090109447485870365,1009864192509400593,6036148128231403343,8903041366206170053,17651779253039947037,13785305413086547516,14975526307034297588,13034489220344913395,16069440632576586692,16347958916780262882,17430354622817444351,2158549209782636829,16517974057843613521,18359457205245424564,136157179063547250]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w102,w1,w5,w12,w436,w49,w222],[w183,w103,w1,w5,w12,w436,w222],[w223,w103,w1,w5,w436,w49],[w151,w1,w5,w12,w436,w49,w222],[w223,w1,w59,w5,w436,w49],[w362,w1,w5,w12,w436,w49,w222],[w223,w183,w1,w5,w436,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 429 [18193229107033735179,140420816055446780,8897982569959328764,17946600953337478237,3387543714987519746,2521167501715083504,17500936406997987375,14727048737841990850,12733857611196194940,13884799706790672320,14757385479377110991,14174151580717126387,3395031287149153475,957996218824126937,12743512712374074299,13496086642286265275,16130773119803263920,17883789571842568674,17573304194329227053,1287816208470535725,3313824551559492797,12682332409248346175,3180240055640074160,12731872199719703054,18169693197022603197,8948422836674031842,16131926791252079346,3426662013496968209,17509434460149250271,1120635224205413390,13339395239446639804,17353793288913244403,17931432986923449235,16347947839511424913,10186911391519017169,18157261963631760368,16481156709093597069,18356600336710341616,16483091850407800723,13021237752992087984,5943344892114769663,12887943326807339534,13236658048056410288,1021722140353899959,15790344842450027227,16077167812211057371,15329352360656684786,15326791666375049136,13020984807885419457,18103659388787093983,16480626930211868701,12960994546700760016,2097900337847464175,4552573051540946237,13813072022579661643,12393835482577953983,1131493898619187935]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w183,w1,w5,w12,w295,w222],[w223,w1,w5,w295,w49],[w440,w1,w5,w12,w295,w49,w222],[w1,w438,w5,w12,w295,w49,w222],[w439,w1,w5,w12,w295,w49,w222],[w3,w1,w561,w59,w5,w12,w49,w222],[w183,w3,w1,w561,w5,w12,w49,w222],[w223,w3,w562,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 401 [15784566779435604955,805031472298571227,13748846653884783404,10808325605657195501,11598951230545669963,12767600425108582219,12733000979467776749,17631926015619282880,13407017625308966674,1062865732820578480,4268264813974252603,4317891271293877228,16072470617716350779,337781787576961266,17500779193743388144,16117244774385953786,13670607059021641714,793953481186610381,13541281658676379824,793162068274244587,8938374272329506830,16121512279405219003,13524838252718110962,16132702057606875072,1039700358826803382,13022088939430415115,14397653625544424884,12817454265833276606,13886779906077864125,8943598688302917335,850055370456702475,854289590806502155,13672581842518062927,795866567008976574,12889510701019438972,17430856630500634861,8957109336275660589,10171873408369511179,14651817918758202383,3139767286831305649,4351026741170522962,12906572627006212878,12748289493387928499,12949222128615447566,269287700786099132,1058360209573851149,3953094892307299843,1012114612734190902,1090143652795494588,15544563]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w3,w441,w5,w12,w49,w222],[w563,w3,w5,w12,w49,w222],[w3,w1,w5,w421,w163,w49,w222],[w223,w3,w1,w5,w421,w49],[w176,w1,w435,w5,w12,w49,w222],[w3,w1,w435,w5,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 354 [2586229332542403047,8600878902692162366,13529020792033295915,16806942117967154123,13356719219024257715,13265420957574366178,20795067780173282,6153741626154640934,8246093120559004514,16095800540717975929,1098416289844911602,14256065128041854142,13563450458167956955,12948893719141825468,13563500384554262027,16950348729032653627,4304574540492266684,16989267180958469060,13896925129612226480,14685875605022138587,1084751490666227915,933054073995530160,995449568479660993,14681752227106640101,1948875313887165384,1969511039961381902,2503031768278090166,2070736923605080859,13095287884036750350,13670225554757635781,17500740471511372797,8891929757775686607,1025525650634467250,22764434921978151,13237126816037848037,14102274246669223383,65681797877339]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w302,w3,w1,w5,w12,w49,w222],[w223,w3,w1,w435,w5,w49],[w3,w1,w348,w5,w12,w49,w222],[w223,w459,w3,w1,w5,w49],[w176,w1,w5,w12,w422,w222],[w3,w1,w5,w422,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 397 [10888345710803753852,13581543089406854521,15770830801039306172,17852528200875236298,11204037279229996845,13606494648150199996,13606484894057488206,4259855163981183803,16950243589009136828,4304380471606459324,16960797840630823868,14685875605007613116,16121878219997494379,14682017272856080370,991034888847872265,6610258471915770076,1133745728955604924,7039901243190024987,12804773561245175323,6125934395615967601,4304346253606212987,6173692217293319597,4464106156137872556,4274958060263575312,4484295756165276597,5840700690808912651,1170356348736393230,7399667536714841173,14798272455120415502,6116365680050522955,13958092662358783259,5444330944962224562,5413394880678638050,15274537904396090556,13559323328396413771,14176142764096097803,13568115281615518667,16193995376199741420,7472170410444203553,13131197329331840270,13555277466682008291,16554171600049125151,4255441762011470786,4255427417723992955,3914940]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w44,w3,w1,w5,w422,w49,w222],[w442,w3,w1,w5,w12,w49,w222],[w223,w3,w1,w5,w422,w49],[w432,w1,w5,w187,w12,w49,w222],[w432,w193,w1,w5,w12,w49,w222],[w432,w44,w176,w1,w5,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 433 [816642218182115813,14730361650477284181,14728595680816052150,16408367596113626079,14101811338757750274,14101023165368746939,8195074552267649979,2040629061277697945,6682317848126420252,13599934900818718044,15272247062912812047,4629126385116347564,5432383164246736828,13530136757081422651,13741526744622675123,13024044743947239088,12624631751976727475,14297853476473282051,12742015707989801931,13118348056779774820,279212163724590021,994106171349224291,15062794458704363740,14965720775314312652,5425656386593766907,5887852997432632781,12732151898773239067,12829363494348452065,1955242896643522736,854517394806922011,12732458678086892411,15407014263338873536,4464955639450826677,13050113069412977488,12732151898790173473,1954755800024679921,12882464617363344155,13103143610398982624,18168201692744898000,863842356398066684,279060144077901579,14135746725875343542,4928684805832005202,8283445864236368358,5433177681662010726,247353552226279606,14734483842079128624,3797066080345329245,14757253625959668699,2881277116]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w432,w183,w176,w1,w5,w12,w222],[w223,w432,w176,w1,w5,w49],[w432,w3,w1,w164,w5,w49,w222],[w432,w3,w1,w59,w5,w163,w49,w222],[w432,w183,w3,w1,w5,w163,w49,w222],[w223,w432,w3,w1,w59,w5,w49],[w223,w432,w183,w3,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 454 [14394715786277927876,15820016713414783425,5723227793950235460,12745976075733948106,14825206130605602957,854384305881664462,13020159544050572043,3423000901485027828,16051091541759852785,12731921065756048048,7776779286295266234,840849235852913835,15836181684703398892,7255532876591060400,10141098580109599595,14174718084299605686,18401634119632401851,15882791824070094909,13164818873367358253,3513665392497147382,13789823928732693260,6901020296224832724,1570646166714973198,14970746007843636561,14730360579531668578,5899851280842187702,18184793837194490037,6400664707790486476,7089339783251215804,18430899926727397131,12955666165767574045,15908156607987773904,4542949208846546869,12731879690643280378,17559776907337978036,14971004015436708688,17931324722498285759,6761518076100597024,14825249492814314940,1656429041089862491,14784732421377740077,18219927803951704939,54057271399533986,4466246241213958987,994184168222690621,14774985513336785723,68973515411045436,70867902522178501,18153197686835858364,14797521940893462543,17004444216835386875,5407697305902906347,4538447530879220555,16119719749151350733,83542683676924]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w432,w3,w1,w446,w5,w49],[w432,w441,w5,w12,w49,w222],[w432,w1,w5,w443,w12,w49,w222],[w223,w432,w1,w5,w421,w49],[w432,w302,w1,w5,w12,w49,w222],[w223,w432,w1,w435,w5,w49],[w223,w459,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 333 [1025434992080784909,1025671786524261355,13541404594859293692,4264042686362414094,17076712093541788686,17063201843103706027,12698809183899528107,4268020522450355123,14834891241229597451,13844730621573910027,13536502155586772491,18138213258626849723,15054332663117676605,13572659039918087119,206425321570556860,13063768180115058434,13606497890444754000,6754409725359248763,4463607948714524430,2163200467698367632,4255263988536556603,16502004177519328235,14258603327549168579,13415957594141375995,13531350814894564095,6612828361565977540,13600023962904739035,6751094990511717500,14683907127087857019,8897938520402544571,4543776130139408735,16991306586261343181,4277644553598549492,1025428441483910661,4304381225367976717,6611536849373517198,1061739349179153502,11743703237793659979,4265458267394913566,17723318551881180510,257903435]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w432,w1,w5,w12,w444,w49,w222],[w442,w432,w1,w5,w12,w49,w222],[w223,w432,w1,w5,w422,w49],[w26,w1,w5,w12,w422,w49,w222],[w8,w1,w5,w12,w422,w49,w222],[w1,w5,w422,w163,w49,w222],[w445,w1,w5,w12,w422,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 373 [13532678947644097551,17635450405533736381,197157759558270016,13636634398407745282,13239399563363602925,16077494830421989309,15544101224164580099,14255014080725507509,13979214204204528827,17657219235368647627,8889364303102835667,1061795015644417980,4548279871283643407,6826564231112936397,16164463409630020575,15052068799412683697,1031340068133843888,6103885754016730704,1061724703089314606,13599956347201979359,5971809277257141197,804950542614462990,12948452237146553355,2369122368449683459,14680521800600650272,16158347792348609468,5971821195764764416,17311260888519082510,2573737577211018274,175079888932457291,2160519525433017615,1080865276296486931,16199515963795766197,14348312264029786197,12912346927950192475,13564593842272728244,14119833650442489427,13046687392409445301,816574320735216896,4261050983539605680,16150521802985964091,849979405429882914,18139303039320701774,806325304128]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w103,w1,w5,w12,w422,w222],[w44,w1,w5,w422,w49,w222],[w1,w5,w12,w422,w444,w49,w222],[w442,w1,w5,w12,w422,w49,w222],[w223,w1,w5,w422,w49],[w432,w79,w1,w5,w12,w49,w222],[w432,w26,w5,w163,w49,w222],[w432,w26,w1,w59,w5,w12,w49,w222],[w432,w183,w26,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 369 [9095507542417440,4468377880541398277,1115799811046444546,17632924848860455158,1432069356536156957,13407017568514477827,4556391942445139291,18140503354032266844,4308901732416277584,4255430765891537966,17357924934045994811,6985118361306578033,14199775768588567567,4574667724231340267,6105690039041256397,4701181779996898571,13051075757454135228,13530136765083373744,13555837987870454964,818463327265295292,5457319566245098763,1133852656312204107,14757114274723414262,14789676573573005563,14682877986625944043,12683470529109967099,1431928400838390963,13024044761092437174,17356941080787202995,6846056232252342589,18140769730325200383,5473557745999233341,14014113876562370379,8866937511860702759,18234615284543683413,2513557123316743035,16284115509345897676,287684880258817822,2163383696353985503,10465792823507031007,15203234451905297339,13532133509580710075,5475615511522839298,13600641631818746383,3593816020566921163,15328388066914795559,8500847622837548223,194879792400687]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w223,w432,w26,w1,w5,w49],[w447,w1,w5,w12,w49,w222],[w432,w1,w5,w297,w12,w49,w222],[w223,w432,w8,w1,w5,w49],[w432,w1,w164,w5,w49,w222],[w432,w1,w59,w5,w163,w49,w222],[w432,w183,w1,w5,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 359 [993953817341660080,13528756912176249787,363591709444783036,15856615594364110094,14173044346814775776,15856626464363462141,16088533935415226848,14114847206537038611,846923158524018219,13527647046637784862,4466365631855115227,5931499901056430273,1019998087210844754,2510460894816445711,15842345127654764619,8872789822944638223,17109029281860574717,18253358738764283377,13491582776633962749,16157713756322646843,14680533894038879409,1432105100439702459,15852692540836087052,14173044346814775776,13416062820308565501,1242413229456180735,16554677732885136357,13101221716100435904,16230409848147533763,14043278155151375564,17509765751858459583,16137232333693279173,4463102591725925169,3410899413541793665,13102615863813619199,17509940460996722631,2234416486342144479,5472705573144436217,18142113763713163743,3593755944489148309,16072794218222822387,16558774808170602787,161551397544131776,13051166040488655135,17632922055013693367,14921515825692548961,3683369107612210684,2275999375873613643,11266968253621]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w432,w1,w5,w399,w12,w49,w222],[w432,w102,w1,w5,w12,w49,w222],[w432,w183,w103,w1,w5,w12,w222],[w223,w432,w103,w1,w5,w49],[w432,w44,w1,w59,w5,w49,w222],[w432,w44,w183,w1,w5,w49,w222],[w432,w183,w1,w59,w5,w12,w222],[w223,w432,w1,w59,w5,w49],[w432,w183,w362,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 441 [15798105289983665445,3417966231587324130,8897739419006262046,13668437011071327669,17795892382730147767,17461879970549980958,2742463208985312352,14230103770106167474,8498486798467970399,6727810896795270144,2450786000745587323,18229856571993488636,3444200648850026492,18265611619034494448,13024357413976858638,13024362554329198548,17824999924109995988,13020159546012082037,16072945687798440436,957872197668305937,12889367808102316987,5457161307430319291,16138085079135047710,4466952633164956435,2162893165434768434,17722998035227992284,14198531264014699851,5835764409901759579,5439037414124483855,14175398545046043723,17632928649731575759,6772424123865582481,15801807123601161230,6903117712830778364,14825205368786631879,17635450405591773420,13420528757811956882,13817305051704442052,8500464847029657015,1070539447876599756,15842272384801233739,5417508385071037949,2584873771001035407,5455535580690494960,17432131368812150235,13196637151168520765,10516139021469192692,2304799829522205499,3444442601717101753,6691166890044357855,14817683738037435597,15910643524819009375,1431877353246493231,5425656619561100026,5905947405467929549,7079092163417431883,13822876974496668448,10592414800604624052,533471]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w432,w183,w1,w5,w487,w49,w222],[w223,w432,w183,w1,w5,w49],[w432,w449,w1,w5,w49],[w432,w1,w446,w5,w49],[w3,w225,w1,w5,w12,w49,w222],[w3,w1,w5,w320,w49,w222],[w316,w3,w5,w12,w49,w325],[w183,w316,w3,w1,w5,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 362 [18265611468946497493,8884211027101670397,15842480740378607067,11816548054030105403,13669747502992018251,18301964732237921485,17353698827887047967,994184234518985553,5427388084709440507,12818577994222926796,18220385097205206367,11745317171024088466,18155695463309729741,15889330540529659868,16109927976020020811,2585010742373628691,2585010995612398773,6128850762797737142,17202101168166899280,16119014147980484101,4317665869900413987,15414609741176102798,13605318191992778976,826177579890291393,2164859994952510967,13067107350746984626,15762804033380724919,3349224318390618842,13222045000218310411,16108797790022975968,10164073586293788723,12962779342587553547,8609543766370662624,2178367877866317691,6180563035802123163,9129050479299079691,3348347030303205355,9360550911550126971,16321652384410249250,17922562142181727792,13027198613529830205,12448143676532375776,800545667521760270,11172194060128226172,11172130987007418123,2205395191508229902,16077097770297865183,1587]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w223,w316,w3,w1,w5,w12,w49],[w223,w316,w3,w1,w5,w49],[w3,w237,w5,w12,w49,w222],[w453,w3,w5,w12,w49,w222],[w3,w1,w5,w187,w12,w163,w49,w222],[w3,w1,w5,w187,w163,w49,w222],[w99,w3,w1,w5,w187,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 401 [3726106764204850012,795794199382986251,3942256858474918747,15047881176165186460,4517340059989660976,10583210904180185947,4450642971072912443,4746568748845210670,4166746601640903152,6676362008091928010,4048993600812066250,11290159140503781032,18130538057210420059,3741138014326004813,4195734991745170011,11807499490159681450,11761654253295477724,18363942187825166899,2441146585240265533,6662454317756952075,3737791007182170999,12915754407069695480,16011387198603277279,14837441210617159860,12690593161623751061,13538577704273450208,17449424405050429920,1223134263905464848,13777601405864586188,1220550125642525522,2742173976183435279,1084840909105735862,10923242374941516273,1085633463445524751,1090426056946426353,6993902277649251825,1107176852183993163,12758533989983442385,2382159078551698422,1222640503901712655,1221113077113622395,12962153534988446478,1018111658291498536,1123532826395930895,17599819047942353553,13510628134487821239,10050729647705282487,139]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w3,w1,w5,w187,w12,w49,w325],[w454,w3,w1,w5,w49,w222],[w223,w3,w1,w5,w187,w12,w49],[w223,w3,w1,w5,w187,w49],[w193,w3,w1,w5,w12,w163,w49,w222],[w193,w3,w1,w5,w163,w49,w222],[w99,w193,w3,w1,w5,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 460 [16959407598501148130,17343558779784732555,10923243203870198737,3016602243238632735,18171758394210386162,13236907095581576204,13096106733031448327,14070335183430483637,17777255074353697269,6439673237203807185,6653441473957997326,16191534338933787477,135303576076465076,18103920188591192878,14973659322704137739,13813584334248981967,8371611924010303731,13814432054126537723,15474296532466253749,15349357523903692723,4467493657268697283,15857453297554801091,1151515228005380367,6125160273121622208,13096099177330333179,13165913737747025589,15127889578703632063,13164038663324901227,7726770641436001983,15471065249196276572,7727477868585338553,17997193331857947453,18112189053211994880,13741561868897488731,14969881421124519615,18426971486046585085,2286069456793756477,15052921981615260155,13393617397928229069,3364205807802188030,7282132630283582329,802237968518438267,1104575929689109019,1019618581203515869,11198498808782813591,6736113575034309451,1020541277354941851,11186416041656984095,12747923696927281394,17778257958689946040,10446020982850095877,13334922166757464955,12867055371699290617,13381921248398681705,13103143649150612660,12817977974547928537,2490767804784512808,13555706903854255771,9159160]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w193,w3,w1,w5,w12,w49,w325],[w223,w193,w3,w1,w5,w12,w49],[w223,w193,w3,w1,w5,w49],[w3,w1,w452,w5,w12,w49,w222],[w223,w3,w1,w5,w312,w49],[w176,w3,w1,w129,w5,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 464 [8585468044718611291,16968156549907847609,11172282697778944923,5702205137281047563,10025735084748508715,1020542374984093451,1052607709919116319,13515034942531939467,13096662025267548406,428036250495333824,14612227581162753547,13742951625590954458,7754092021670462718,6473179197543914859,6583132267286995701,12727980971442222111,11343403275979765958,6934975594618813327,14776045243786354589,13569340995681505533,14193615240889171903,13390827542116523115,12708994780868556467,13623266787160215798,429735146386014134,7776482816587291499,15118858594351955023,11379361568742235161,13741643123721591803,15105881751915452094,17926216271571367609,15472640297193565485,13681086827203511545,11368488286258306524,1945762090740063739,12397051516969290540,8750691652541211915,13971709024051191897,15768140997860571066,12397946698390488522,7223197322749652027,12961463335256788491,17752628858650841571,13071413342246448173,15372391971894418261,2163527381937157712,6216057453446096133,13056767326638045998,9914750357120290142,12413236150660797128,13527542305757278211,14424040237175390696,16764801910338506706,7357787270491113537,765862280763076298]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w183,w176,w3,w1,w5,w12,w163,w222],[w183,w176,w3,w1,w5,w163,w222],[w183,w99,w176,w3,w1,w5,w222],[w183,w176,w3,w1,w5,w12,w325],[w223,w176,w3,w1,w5,w40,w49],[w176,w3,w1,w5,w12,w171,w222],[w223,w44,w176,w3,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 459 [13241884435267616998,2250781608520968944,14106330387928044486,10062437611744649036,7366875841432236262,8212067582407621771,16839214899996167014,17425486654270808560,1097905839298874145,13966722106623510718,4362733832184852707,9850432083672710252,13286683677730773864,13023219045056690312,13971226745411716040,17359604926879548358,4362688355406061409,11599221085568731964,12953419120032566076,12749322108627366852,16999748202406830585,14066348804979309707,17566771613561581252,2261363031686486881,15614177548273174966,10055197923056939971,5431890651823611708,2236947659680910140,13093024818058802118,4353921374633316293,4255281580142705421,12343236603658593867,3459719691802162859,7401153593705762811,3906419812872836693,16964697717255008182,16594373120654797670,10105300641562977840,12442376237909861814,7181970560581446741,3198338325287337315,16594470093430598780,14605668111063681073,14395549361839694959,4255122151746220270,12370063587864700491,12886582303074903397,7980016714130044518,1034533013387699894,15204212039703461078,7986630596554112955,18157162459586225804]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w223,w183,w176,w3,w1,w5,w12],[w223,w183,w176,w3,w1,w5],[w223,w60,w176,w3,w1,w5],[w207,w176,w1,w5,w12,w49,w222],[w176,w1,w5,w12,w219,w49,w222],[w176,w1,w5,w219,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 470 [7785329211193642155,14108175693167397883,12749338382291685315,4593318400712683759,13142583912844080563,13814004467465827775,17374661898623730175,18116343027449650962,1364854242680982334,2157505373086876639,13169615699006578447,7828653402737789631,15476285540814735951,2106677731150046449,17004461061697191276,4466231607940562411,4461919320148798459,4493461253236014587,4467305973095723295,2304503783616150371,2160388427767472052,12961276025971909343,15263789576538272735,15474573588325000625,7405824781981495472,12379388443849092267,13118399732389751660,13742293078275132782,16550982597076000366,3909677342455045680,17358768719247323366,16263837124110192173,13142824989305880754,13947503237085809796,2717586817087288767,1953379224354822939,4463315836782517244,14178677163556004484,17730474907433975287,4464961980770001981,17415557658838793668,1969510464167334973,12329555820732437774,2357083714459147035,7227240521240027934,13977693592224075252,12330406976704748315,14268879141405148127,7981985690257595495,13455664608079211756,12777801956894814650,1016512663424553697,6043599948010439135,7408951813575419426,14401474629237231862,10046241641397042679,6043737681633377451,7408075401096588388,13244049524701096875,514742]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w190,w221,w5,w12,w49,w222],[w190,w1,w5,w187,w12,w49,w222],[w190,w1,w5,w12,w312,w49,w222],[w43,w190,w176,w5,w12,w49,w222],[w190,w176,w5,w12,w163,w49,w222],[w183,w190,w176,w1,w5,w12,w222],[w60,w190,w176,w1,w5,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 449 [13394187238117153563,12861729843128295856,16081803761692754096,16191246373390309203,10754027065452655313,795909944642977274,16071969708938300187,12777802670445542227,2310066168442958049,14212780646531320862,7719748152258280946,17344786079992716066,4463927099497702717,1084158176159206389,17776099015432486390,800245913163081277,5886693728085729051,12732151898840439566,2572595188957753777,12834708229619315491,1084049140493721824,1953380041119101109,816908512153242379,822763501819656750,7196486263933551308,13288869885518859462,9287026329593856550,2464256395296242216,8520233465805941288,9042548819770097146,2644933368101073122,17448269535221137887,802263323325420861,10046724425095258296,7901070703458241740,17786636314271165471,7890500853309486653,9055647756457877355,13242769300939851716,3508506181620512704,13884792160763226051,13349759240048101319,14394441055078315972,14577989800181298359,8448181913863436230,8999667553098468220,14284838265153642251,13430824305278323580,16126489265419907304,16105151972381883747,12732635353295581027,13416417574140479536,3895407502250679862,13170713015164341859,17344260146929845956,1084096943141649504,3895452284941585974,1944022286]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w223,w190,w176,w1,w5,w12,w49],[w223,w190,w176,w1,w5,w49],[w109,w176,w221,w5,w12,w222],[w176,w221,w5,w12,w49,w325],[w183,w176,w1,w221,w5,w12,w222],[w223,w176,w1,w221,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 388 [14321096568498531308,16106761988137728694,7722879292009054835,10118423340800216587,7400738767952404331,5425548285061387231,16099024325355942115,15376378978794647907,15592552471735266098,17785624071812967846,16590685436644289954,14787240076483031917,8349408090862416863,13166954303407778979,5133532291576573350,7740463704166546058,3304634334134580922,4890745828417497963,7758194993712017068,13164815987149319531,7196647522696957606,16082632285270745289,16194772597918987392,16725255258490211106,6776545316875397288,14564131780501430450,13039577037606690476,3325959074383667234,1019416994818567720,18004070926512087643,3596220226176261556,813054497067231294,16918954022651309102,2164952954907442368,16072850140158626764,13025472385195570803,13092164361215740736,18216151976951333088,4463586697876961085,12964887764268727191,4236949025305051312,3716945183156265146,13514558085645276,4090354909026050973,17632504887678028558,3688426015209927585,3755869314408743923,14916878]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w223,w176,w1,w221,w5,w49],[w176,w1,w455,w12,w49,w222],[w176,w1,w192,w5,w12,w49,w222],[w176,w1,w192,w12,w49,w222],[w176,w1,w5,w12,w315,w49,w222],[w226,w316,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 366 [14602983616656620458,6043732546689972798,7754596488436640314,14572013326397874077,10135981810122990397,3871507276944767651,18002048370532597427,3322287502990237490,13033896906701517236,12817858358543272891,8349441919958654502,4356071192073841210,9345444620001387492,4463878718635645723,7255775853382132439,17853606898705089718,7848926342675168444,4680585561922292827,8349528901117845727,3662775583403859918,4465891042787802611,9086928116921929496,4464441887008416176,1095302826763674152,8953433827083089861,14039068747412767711,3784113497147765559,3257936377026961322,1093718069315518714,1968556289149313460,7039606821553380181,6967673570679524891,7227240520088609291,13977687270022122996,10970199922212346651,17031306601864218236,13555741698897137350,1974052115654490810,16266369493378993054,12686090017571004593,3251048423314214368,16081542877771770572,9502503421168204675,759038872381]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w226,w193,w1,w5,w12,w49,w222],[w226,w43,w176,w5,w12,w49,w222],[w226,w176,w5,w12,w163,w49,w222],[w183,w226,w176,w1,w5,w12,w222],[w303,w226,w176,w1,w5,w12,w49],[w223,w226,w176,w1,w5,w12,w49],[w223,w226,w176,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 466 [4733478626490518299,800263562037670324,1955090767050465051,16337685108005842971,2355578517965450433,4463266306938577515,4464950229745847544,810894990516382489,16126301964992389300,3522393301148380274,57465470702193544,16402370202654794370,16129428703847124642,2357646547389129347,2644935518432243935,12732275243754970894,3952959466336553856,12021114418433489100,3695553114048115490,8955076812048740536,9275101604305686396,3678046150171851787,14393698682925017724,17635660593727540807,5723085958031378493,12731878206361552586,13800119221921822664,2249897606170591408,14754856773109400518,17426278394636090876,12594478946796206397,3290064976127699564,4749727135139866330,11870013024638061070,7767766778044932044,2210366646076029900,2219237754482371615,4524309887642945039,11594582871536022380,16387255501116910794,17330941204262418625,4144401699667400765,3567659290523808678,1818881114054276787,16419054876143649581,17550366340526521795,17014096713049008445,12374391702486434026,11793298754944338083,4463324776087129102,11943327385996484376,7723066696716233274,14559630256025316715,5979886652169534013,2132914268730255]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w176,w225,w1,w5,w12,w49,w222],[w176,w1,w5,w12,w320,w49,w222],[w176,w1,w5,w320,w49,w222],[w109,w316,w176,w5,w12,w222],[w316,w176,w5,w12,w49,w325],[w316,w176,w1,w5,w12,w40,w49,w222],[w183,w316,w176,w1,w5,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 414 [16078379200252087067,16191015752774498947,5407427989323057953,814041146254379878,7848926342675168475,10655247478413189723,802424951676329770,18272193355754261534,16071726388131916093,11808172189104861603,6128003952987463859,13065423053281514763,2429158900680565472,7407333086078307083,11808169144417796575,12350571556005268148,13144386609445446623,6582967479388192944,13452499158016378604,815398588435333856,7089477300494196917,4464875673448483618,18215574656816909178,13127442796334848573,13420158161917722106,849559597369158892,9788711791159512846,13248019480218076035,16191300528573904352,3732370333842323140,891990673632052751,16118000297434784735,13034201539519070115,16077329167721309364,9431156518947005312,10070597681321748514,867855491644739453,16721363846859525256,12973546060846206001,12914651697914789360,14054374607373414832,16072023308767071728,9286629967478342579,13603910666807193784,795813370375160032,5407428465961247711,795911138863067439,14703702525275233115,820201248918539019,10019169917214854795,7727602688540331147,699148156305650655]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w60,w316,w176,w1,w5,w12,w222],[w223,w316,w176,w1,w5,w12,w49],[w223,w316,w176,w1,w5,w49],[w176,w1,w5,w12,w328,w49,w222],[w176,w1,w5,w328,w49,w222],[w333,w1,w187,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 433 [9286622591688160011,1007171002157448696,16072010832980685788,5418024649079438739,6582867423470029659,16077299973044243979,14108717837261516865,13492204224377666764,14830015695904615404,9861772728133876406,16194311899306577100,10150105768361987568,7909645516808642444,5425673015172441055,13411616326567703531,13674089313496951606,3719370994786187734,4464227438236322316,296673331390705130,2278034296335627295,14900928191871793620,17054485137986424317,15856601145457536220,13898014487097493178,1007359419255287213,868749488917897180,11808399242052820188,11338670073354840994,12748119805248806876,7728733136242335654,13891929885148618204,16114969366132476589,699148578811148766,5887701018175725339,13122111977022349749,16313764522243504817,810847010672091697,13027434551877438964,12330402845615964593,14270849466242151391,7981985690257595495,12376448902249540844,4692173437926054827,16264202614792859163,7089477382371155440,14199680627231865058,16103817788058976503,14606517979488891331,7116777763423450727,12350786368310324204,7745151281050947435,800263195417907115,12961835497771287519,2788258331704042464,17498107289863588638,17777893416855366717,795847604661226557]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w333,w1,w5,w12,w312,w49,w222],[w183,w333,w176,w1,w5,w12,w222],[w60,w333,w176,w1,w5,w12,w222],[w223,w333,w176,w1,w5,w12,w49],[w223,w333,w176,w1,w5,w49],[w459,w1,w5,w187,w12,w49,w222],[w176,w237,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 425 [16508818593570467867,12732151898840543664,2572595188957753777,4664828448293920946,7857386185923939339,12889506384452480363,1012020249339764214,13884795889882543148,8974403151943087172,18353258631393053579,14245219097607150653,14725463996574791367,13886793103993736060,10055272365219166156,18141589469034438468,13135729401545351040,12990565294916979565,14143492811063279792,16608232036639241015,14174736529149441984,5027107078095091654,17785364789190270475,16077407696651709889,17072088417359023555,15882803953066011755,1012020383064063083,12888281150487993963,7737976649461183668,4336395173652810603,13166207400541907932,7723000725958472406,14827768405386882846,14114148152061249245,14802607976703514331,4463320937711649759,3272759497905171452,12568381139593268843,11734809887134935853,17777603697101757547,12888676179980246918,3344817228611109350,14465788230999525487,10126054353519038669,1966976968968888204,1084834294755171083,12685245010453594352,14754269232953876992,6103697719929385148,795794884791063819,7734922144413076299,3089670214371038175,16297976462984904203,4819047194682994369,4463280346450758478,15267006190288363309,10177563222285827573,4066060]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w453,w176,w1,w5,w12,w49,w222],[w453,w176,w5,w12,w49,w222],[w176,w1,w5,w187,w12,w163,w49,w222],[w176,w1,w5,w187,w163,w49,w222],[w99,w176,w1,w5,w187,w49,w222],[w109,w176,w1,w5,w187,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 383 [12988575602580523803,12732668481833804001,6583010719686517184,6043585189782669548,2355576166594830524,2488276307478191627,2488276730261670792,840517474933017480,2514351361854847502,9931526992131818376,6776581235885534376,801153515730952368,15267094103653147694,4383092791448676922,1955159467773345291,15942178010839523083,16090066570000069836,5449626351292170195,4463599252857025055,2458890603280141102,2382160245124401982,16348332600889319182,16419911135570436595,2449411885806641395,16419880118550586335,9376360429635124725,17753488022763254303,11867582376751796001,7745696514673015311,17370255927205749727,17502944075650764577,8035617472370339651,18333947348597556222,12962129345935010769,8063397036591057704,16123432996635106862,12555457298792588401,9299667471969061771,12988183005121954808,2252921451032147124,17430068600271583420,13708385325370357856,6986978302726567439,4910088941710991538,4463771682855395506,4662389783433110237,807000902315847860,17706583679651502859,17370364237596057149,65085]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w176,w1,w5,w187,w12,w49,w325],[w183,w176,w1,w187,w12,w222],[w454,w176,w1,w5,w12,w49,w222],[w454,w176,w1,w5,w49,w222],[w60,w176,w1,w5,w187,w12,w222],[w223,w176,w1,w5,w187,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 411 [5731719695236919778,843563671930139179,1020263175661285858,11317028896741653535,886099985411292962,4554463839488068812,15127843740724802363,17014386021640432619,5899631883587603263,845540614449354743,12732490051660483435,16072078516072526272,15267028946837880403,16082140921659801086,17362466451158719203,16086118163764170557,16104658910041913075,4466150122266163443,5887679828029857727,1953227879478244619,6610170863805391028,4662170487517269702,4255351157801946635,4229129687397506571,6968790506235015652,17572952729611795126,12733095666202315631,16190973066291317584,17010181531768999410,16071975214493124204,809343960502812499,16083386929276642382,12913071235580949617,13002419056765977312,820858063137141216,17777413119200144430,17585161681071205307,12848561170558966845,16082551129352519152,2288382016701788387,5425442400660416252,818347860291881739,9216323614801619979,1011975057584416501,14178674677467968895,5618463455938267342,17689873304101166432,8952585166591563325,4754066970857409643,13389434648379438111,7871721286434410431,4466950516270446787,7777221745190100014,18157261205853277291,7625918774833831820,5425603895679683724,14897555383877876255,16108346697793001672,1028]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w223,w176,w1,w5,w187,w49],[w176,w1,w5,w12,w466,w49,w222],[w467,w193,w1,w12,w49,w222],[w467,w1,w5,w12,w312,w49,w222],[w60,w467,w176,w1,w5,w12,w222],[w223,w467,w176,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 396 [7763069647269620587,13676235161607207871,15476847472357588438,16108456644492835017,13544794376279341060,4754066975253323627,15471756721286572907,18157279550616754377,10150003658366770316,14595195101188248543,10132409344953499128,13391679789094396895,2278148479458859487,13390813394584451546,1968552540760882879,4733763812339686229,2604877350822415899,12818382811876827698,351187442979848625,14246493538494825545,1966578682133539950,12733894637909904155,3317813858451633121,7755284263630583010,3296720649330155278,2427469933402865163,13021403735679240987,13021227799366709425,2788303274652185009,12807336568373955778,5617878618497659057,822784390274616272,5695658550195078324,14318834103497279426,795770390432204743,13169751589281621572,12732842693075776580,7908873803770235712,17068728289089152014,7758413993865931691,3264101940940443147,15867059357302352685,5617795556319267947,14318267812160089488,10092122409424203256,15009924535079863519,7857897814777293613,18157226774452100236,16108370284479606125,3588]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w223,w467,w176,w1,w5,w49],[w176,w1,w564,w5,w12,w49,w222],[w176,w1,w5,w12,w468,w49,w222],[w459,w193,w1,w5,w12,w49,w222],[w193,w176,w1,w5,w12,w163,w49,w222],[w193,w176,w1,w5,w163,w49,w222],[w99,w193,w176,w1,w5,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 401 [3272760046092282925,12568381139593268843,11734809887134935853,10118299238659775595,14317742245537174239,7764291488403862237,15928259968978713451,15995622446494125196,800245569565752285,12837554779016179723,4774292453261975776,13262568786416263963,6587900452882724992,13448279601453534987,815416171444281568,816588940830093541,16360317827725110062,17344518033955895984,18064472665792228176,6968772987009626189,818367520024409526,1964046673278380814,12803838310369397531,5814342495689703601,12745387323052217611,14709437178856923316,13604460458253421516,5617883809853272240,7371029244627782401,11598540701347220299,1948688781087596363,16088196064264261106,17587927847643165204,10017687643926253901,13141870908357796491,1120139064179225784,1020645465700743354,2446170526330184331,10024490437528040418,10052401544654427359,1504039072387632910,9853048114892895930,16079241412528632031,1006757603992085744,12708994943821614927,13297072396209507880,17632921527417544952,15056249465900950176,16767506079130186978,17923234764361387505,35777]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w109,w193,w176,w1,w5,w12,w222],[w193,w176,w1,w5,w12,w49,w325],[w183,w193,w176,w1,w5,w12,w222],[w183,w193,w176,w1,w12,w222],[w60,w193,w176,w1,w5,w12,w222],[w223,w193,w176,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 411 [13261847548991864075,6986439054701163232,1111135026381459339,801836507058069686,16192346894401581235,2170929300065269168,16234897085484102220,16127670730724494370,3326103096745062436,13741805401901531805,13884809549983049144,16335947970866233534,13308741565297862832,17357588875353166064,13389450856746770369,18179920072834675176,6875792622558874380,822763911299593904,811985904164466868,1011977636282649611,5832359478140384527,1012021680900098827,1084033668190505819,5495601056785150133,4956414469478485643,17603528899705979980,16096513733456511565,16192005314874046244,5495733277149121602,4463137465062179916,12731879714595933176,5618442934927052280,16119031751830200226,15935107172896993828,5620251402826829305,3809802627444956931,12734443844427533811,5616235807810826420,7737448801551912803,17344222031968120927,12745387116896979808,13092211192371720372,2661827555820781792,1005693458206029327,16484565379905757023,17356794851061905649,17053736559808040436,428089012713622443,11357511994660369631,15892231142227619935,3407900682520091699,11742044668035391338,4751550203833305931,7717267555188079135,18002782190064921484,14993855044929200056,5858603594404545017,14902451710470098908,7083595208460914392,11368488776483339343,8308574306904431695]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w223,w193,w176,w1,w5,w49],[w176,w1,w5,w312,w163,w49,w222],[w470,w176,w1,w5,w12,w49,w222],[w176,w1,w5,w312,w40,w49,w222],[w176,w1,w452,w5,w12,w49,w222],[w183,w176,w1,w5,w12,w312,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 464 [11379588031710227563,6875706929469370463,429734451191609008,6889781672402512860,15620957204319172272,16626671669434310089,11338757388399196624,15472714250230668635,13166786518144729593,13857005160841660886,10127712502804651933,18363951190088936924,11368486084012675661,2681013715262037900,2458721305503350258,7300815600152355359,4268042948990614286,3678919900493931058,17658453676366963250,13122208360465489697,17430701933037230945,5649702668296671136,13454274825190584139,5191255206635024826,795766808002831556,14246496225262571036,802169265291324558,16191479358329763083,9809418379420117025,13460330533635937058,11592470645313331376,7040897663087149835,5461805381109003547,3329908602519112652,13604466600045757259,7357504522697884858,13035243004643894852,840954650978710260,13970364788092481968,7862734459325427892,7868645539066315275,5480347810873258861,14821545114190524596,14246801863155758527,12736126715180664420,5616524043761945440,3732408817792453587,3317822962014096139,16126347706523995180,16191762139101312099,13308470752290321587,17632920406317723824,14754930422333623314,13705824886255040460,6603674261090842032]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w60,w176,w1,w5,w312,w222],[w223,w176,w1,w5,w312,w49],[w223,w1,w5,w312,w49],[w176,w1,w348,w5,w12,w49,w222],[w459,w44,w176,w1,w5,w49,w222],[w459,w183,w176,w1,w5,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 378 [17531935994900000267,7043824094695960806,5466819222882462478,5421826942039165707,11597297614401243955,14114485809193896875,5421114916340462326,13022916862273104715,13021066722155345082,6214394342597245620,11258425896981037827,2278206019789397917,14068616160876750004,3696104941922577005,7872844706608373613,17523307421772230540,13093572058559669069,2178403077813855668,16149435336818906037,17702511817374244433,1966962646627444129,13958374147204271150,1953192708736659900,5480348912457920692,14899514777640558460,14178677181793095375,13515134243508080119,7728442238676220150,6968206895975721804,2323290911809102667,5815567023957275830,13021701890835703350,14102566952669034086,2176280659427640508,14176422033365975883,8970126723706961100,14174152164809568991,13899371224330166775,8960768025528497351,13242190080271601516,7384789631717084000,2268824975652387964,795812570168604614,12746909928687078219,9291259315566539956,2494830801199]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w223,w459,w176,w1,w5,w49],[w176,w1,w5,w174,w12,w49,w308],[w176,w1,w5,w163,w49,w308],[w109,w176,w1,w5,w12,w308],[w472,w176,w1,w5,w12,w49],[w183,w176,w1,w5,w12,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 331 [809428897919364011,16378250075677870859,13603884338448218801,13453572276968142004,7741058454993461476,7715877783615212651,246340289843650411,15267039369884363523,13899798734288892624,13606276843438279728,12804372418580444660,11593007208224305584,18035690332251087522,10029130328737336195,9508805034783984364,3326509396397804106,2445993953986916906,11764773463530807115,16882768707880438667,5408441298650969265,16550938301775205562,4585984840784804512,12731885882189331112,2370495060619534526,12848219011117099566,3317898431121088756,16192042329733904447,12911403712568381057,828857772610273504,9803817617434128574,17501183741062590946,13741010998260360269,12746801898203170752,1011985532790295748,13694122706021845996,5618151797342080603,16081803942106111796,13024608845337769540,129034810080]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w176,w1,w565,w5,w12,w49],[w176,w1,w5,w12,w74,w49,w222],[w176,w1,w5,w74,w49,w222],[w79,w176,w1,w5,w12,w222],[w176,w26,w5,w12,w163,w49,w222],[w176,w26,w5,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 386 [9082453176516034059,18180051823633676079,14463508939033333704,12745390023872394416,17632934768981361844,800527049122777905,5489337416794524492,6153419084658585099,7353857438282461618,7260404183342401090,4962868882970566902,8027355151260629687,9533551628196318826,16268827495491414886,13172684678552559200,7413676690334463957,5529899339492681254,5511745102328762214,14866348236951143647,7482284858780480708,5619013245735926454,12031322263907003588,3180317763306409742,14131248629802976322,15548632068326410193,9042643645273917399,16077327623801422562,5484872269522939204,884047774244160708,17389769275060733151,16088350951347266893,2170737220458169684,5256346501363797544,2471118594381181154,18392495136240963467,17450973192210048333,16137509612088185828,5739980520077719380,1119251094670991278,5730259337584397814,16008004077501646334,13394449995947073064,13249378437197527176,12155473277207531000,9835167742545384671,15370216964614528506,15757883611342999119,2007]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w109,w176,w26,w5,w12,w222],[w176,w26,w5,w12,w49,w325],[w183,w176,w26,w1,w5,w12,w222],[w303,w176,w26,w1,w12,w49],[w60,w176,w26,w1,w5,w12,w222],[w223,w176,w26,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 440 [16084743638165111266,12141045134651264596,16303666216617845373,2480400121824600715,18035977820047684684,18060285862507509069,2359361902212683341,5425516110846365216,16497215791137403106,14419954092136674187,873276954455804797,878738550077732959,5206512241012931976,8938374518232335150,14144905675151297547,11839390870603057988,17781554593558907980,13024661203380366500,17359330736899182072,4956414470552283165,16725804424874445854,11917896701957137631,1030381366942649420,11943485350837862346,11874387638172157130,18179990442283386052,13532396721298656460,5714026672680921804,14178541432291512270,12739650766520361156,16090422804645989032,14764194602357673812,9476477647734502248,14068769847958394079,5702950625838874807,5696598207397547058,17781538174436854578,6115622436623571810,9652554633492508215,16096692879765299020,13748289870710421348,12352490786394078666,18229687874349928015,14318683803624606732,54058317083690685,13020121171381927360,15914701600780676548,4601568706976041803,18017838644122177013,15901592087193509860,17117316963781394227,10105601777240194956,33299762974868799]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w223,w176,w26,w1,w5,w49],[w474,w176,w1,w5,w12,w49,w222],[w566,w176,w1,w5,w12,w222],[w223,w176,w1,w5,w174,w12,w49],[w223,w176,w1,w5,w174,w49],[w475,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 381 [18288778041518439882,15919286133077096477,16108111289864948844,14622529154380770148,14664247563800550904,14826068435972179632,14828313707436223936,16901037485028396480,12737786947809689792,12273802075201876213,912783821454969996,4579189017273515946,795759816650311877,17609322783071176219,6582977080483797891,4948193701292037391,16593053543296435334,1029829961433610929,4487324965733057580,2180279077343342572,12171046464128983523,13604164643172377736,14081699149813169067,3943480135688862398,4052958395879932403,15939237681693953038,5617741783329143803,1022569674728747974,12302613785236005772,14097371012454169275,12163622091772620462,14600919864452555627,14570168649957128872,14626528160298950056,840540749173207864,1011950967220909438,2164892361165769516,801150226232373474,16595184917419451438,17398776482905416927,884761559834765133,15883]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w476,w1,w5,w12,w49,w222],[w176,w1,w5,w12,w358,w49,w222],[w176,w1,w5,w358,w49,w222],[w176,w1,w5,w297,w12,w222],[w303,w8,w176,w1,w12,w49],[w60,w8,w176,w1,w5,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 323 [16263639664839466523,2787976788958133827,7734736590302340126,3276172975953731342,5814624673754129380,7360080415038984629,12370897945099396642,8421638283960665231,16268205369631356520,7848770046036173920,7070160905189778523,2748291153175782757,4747437160920924710,12349966010398576606,14732646210534601951,4747432037322090190,16464635514042204718,3275488493111099845,14145456666227762206,18407583761508123726,16080188169238022221,14576098158830285700,13427567991350821116,12158215586400238792,17358082831623054475,14602094401908170568,5533715646334652668,5345291862190114011,15800393631741021998,4842653430080309304,3766805771102980875,5023119166618753867,2176421973269100047,10362815671628005855,114684024786484]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w223,w8,w176,w1,w5,w12,w49],[w223,w8,w176,w1,w5,w49],[w43,w360,w1,w5,w12,w49,w222],[w360,w1,w5,w12,w49,w222],[w43,w203,w1,w5,w12,w49,w222],[w203,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 420 [14469722026288131052,14450851412580219574,13010633554130945220,7749723159237871814,13020121192856974559,10127576080414894276,10127485448412220235,13838929220048422111,11585724689971789824,13816437610459118092,5618455891463190735,16108365544646691432,14595054152761256068,15756028747591756733,10511274711942073517,5138041788569137350,14372357963850222604,10150423118576732352,16108404849540619099,14469450704263103620,13973134777284151488,16122286172126486728,4039210453303279069,10974697007038040120,219771263032795368,3524150443817836160,4250356039952532680,795829680312871470,805069058910915413,830958672244384318,5618949580694534206,4554067798561518264,12271267576582168760,16739310075411930444,12900928347882519203,1020077582211326688,8973646506628757560,155953123209352415,9431250164050176032,3331252279018948648,16263935693581239018,16296642440779930496,17853693010774992570,15246056363315216192,4680145747701310658,10727479980232486195,16879766475480817573,4256464]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w176,w1,w5,w12,w162,w49,w222],[w567,w176,w1,w5,w12,w49,w222],[w43,w176,w1,w129,w5,w12,w222],[w176,w1,w129,w5,w12,w222],[w43,w176,w5,w12,w163,w49,w222],[w43,w176,w5,w163,w49,w222],[w13,w43,w176,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 436 [800457720736408543,9704074560748723029,12935244717173458498,16110816177477274762,12819017082780432276,2188997661511208442,13026018496455924571,16192159934389231098,2026167686179527520,14899697131198072334,6223069565150785222,9994587413439817317,12300709699211289798,9574596220180736698,9350005098731260041,14745040957799413836,5192166915092513512,11760104387193661512,9834922664366197790,14448330188798262476,14700597441057815682,16467549256529267324,17557650352034301120,18071060709672270157,5484330758389160269,18358020616275321724,5497843191108258370,12267406122162605220,2918948993175098591,5207431373641651423,9821095784418242792,18052716639765528626,6194776664379198242,4202385267265479903,11761873766511250190,16728817535277207354,3318906703085185056,2520373817252151947,16108121693582046184,16900494832484197028,17357585603149113525,3522559406726725472,5443608262441054946,11737258636785877048,2210618187949279]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_70 : List (List Nat) := [[w43,w109,w176,w5,w12,w222],[w43,w176,w5,w12,w49,w325],[w183,w43,w176,w1,w5,w12,w222],[w223,w43,w176,w1,w5,w12,w49],[w223,w43,w176,w1,w5,w49],[w363,w176,w1,w5,w12,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 388 [13295263938104115432,14116595158199962496,1029151853679921286,3617037306326168040,11839018064715328162,16119782204479103818,16731690713135745924,1046437000447899056,9440111242253693531,2159679095489856014,16374671138825669592,16466365525560426115,16072023791813411890,4916046194804833668,18179708404693775436,14725447437593107291,10020021867345396940,16072937133944448223,16088137199237592484,11880246753157568164,14679628037925670600,4250459127647284156,4577028595661803082,12915691389056841395,3797443109983221300,16139016447059879347,3688166826062919779,3721344604950465582,17532386029026030415,16396495986993625677,12302442904295485121,1054861183075105467,16098977386364531743,13092221667733288596,18017298966658046773,17117211163104613949,3697359365611364579,14466493893118145443,7357516619268640248,7388267387851946511,12271739257368454367,10]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_71 : List (List Nat) := [[w109,w176,w5,w12,w163,w222],[w176,w1,w5,w163,w40,w49,w222],[w44,w176,w1,w5,w163,w49,w222],[w176,w1,w164,w5,w12,w163,w49,w222],[w176,w1,w164,w5,w12,w49,w222],[w257,w176,w1,w5,w12,w163,w49,w222],[w183,w176,w1,w5,w12,w163,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 434 [1045337048290437250,17500211837135171403,829370361680367949,3904516365959170946,17431387201775482943,1020645465633730464,7786304720613538355,7359434170296724616,7360612645243369263,7406818257398544488,13309468124259612235,3407850959003854436,18018654051946127607,13199957648118343268,2767609728130312890,1102086985836946614,7659328679070709351,1037252025430024438,12962357410772203311,10037304810352690740,13199851832938040139,12819537410920069816,11600890969100432996,5617795208473339467,14748813623614138891,14721365630037728204,16737712457508019397,9653670645250688194,8954499826910128267,13958026870072941644,14246801863155758527,13033186752408641380,17637895787025051586,13033327503883582285,9393187161572680900,7732105192496587954,16097103180681842507,15953061274848765876,16072935530067043471,1109728156487826100,13025646412791592558,4465991792257115320,17734930476479799097,8938374306327405389,5617770902263934731,12767506192025750298,16210904516146742452,13033411059360075659,17431380799419337794,15073299364899606290,6582876129441041905,100764073045868]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_72 : List (List Nat) := [[w60,w176,w1,w5,w163,w222],[w223,w176,w1,w5,w163,w49],[w473,w176,w1,w5,w12,w222],[w363,w176,w1,w5,w163,w49,w222],[w176,w1,w164,w5,w163,w49,w222],[w257,w176,w1,w5,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 403 [14649633334359910502,12299583590792020710,5696558689589015014,1084072334457916914,16085373593960248506,5617745987748378452,3407900743547610683,8284026709219909879,13423888131316954294,12368215777045951418,12343042400133557067,11761901718205828989,13425597716459937756,5618819308288895590,5418855872671753093,17927324499859864115,13033287530795977609,7328682285692657579,7386156467197733542,7416412843363165284,3343376800246383080,12367153657729316927,12963662525434777080,13455083459995199620,1038830948618052788,7073099064773489122,5432741993416615966,2747796046620894394,17878771723208892902,11686818278056909645,16932212960947233311,4485014247888286193,12836097206121521035,10044855144445126696,10055213541548931256,13423976637791257823,5616807555923316644,18027494142630333212,2449411914794150989,16721353109002241247,1144187582949810417,16132173206884775102,18306934181162185924,16106865544098369440,16780682437497089460,7804159734065948855,5618819454933789323,145877628]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_73 : List (List Nat) := [[w183,w176,w1,w5,w163,w222],[w303,w176,w1,w5,w163,w49],[w241,w176,w1,w5,w163,w49],[w176,w1,w132,w5,w12,w49,w222],[w176,w1,w5,w12,w133,w222],[w13,w109,w176,w5,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 407 [5616244604728294927,10060001398282225804,13131485779017660175,16769748780790277368,16420090125271417792,4351031483550130420,4962717633992777532,5618450068872163795,1365649125396089781,12953417627657089327,5619946475688316408,15442715076889119596,14186089701955935729,17446850721573304010,9563574888473279565,13022902394029650154,12892200054119431588,3363156340832641512,13309801884370472523,11869882955913803956,13423888131316954298,13453583296151585722,13190900008247593608,10249627336239172516,17908148764721602524,13730724157839571789,17853640599763338463,14186189244174650231,7380422077643718538,12833863984354108040,5630665077312278705,5071662661497274188,17853606898705089638,17076783764211551309,7421083690629225324,5511803746300613087,6221281052704497484,2900192965058281698,12745780828238128678,15311530971410144804,17921147522702591943,7511805606201019296,17027538717838194751,14174006620002689270,801836597644206334,16099258333483234274,9476562643380347233,13700200236214596483,1120071720168911331,4382174887482]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_74 : List (List Nat) := [[w13,w183,w176,w1,w5,w12,w222],[w223,w13,w176,w1,w5,w49],[w183,w99,w176,w1,w5,w222],[w109,w176,w568,w1,w5,w12,w222],[w109,w176,w1,w5,w347,w12,w222],[w176,w1,w5,w347,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 468 [8954435119867021492,5495601331571526411,5723102451334582155,9478025963757942474,5443527636696124299,17735047110465653643,10037269624909433697,5616517802531441483,5425164084672703245,9460738161870846891,5452534972943140019,13890990947489786699,15881016868703362157,14329413866776595676,14055553454445544637,4449783776795041277,1039699078927142339,13890126954243546124,14186103659363087165,16135635684201643743,2254911513073856724,13297864061753264310,13423976271246845112,1364924163581605044,8138337936697859915,14173888749849620299,4362663835925202102,2282830180370844476,8859910943506561206,13406968198372921163,14559938907869590468,3030794229749883123,1011938493418484235,16053339490675953080,12732289725267414727,13885172836167977760,12901476715492061633,6560456089771117360,4236799286400156251,3334990830107142670,9054636423486388296,1126097866818799576,14131242033377215558,1027680845070612609,13093163908502336682,9789313638398870597,4662436266274342872,18037189457946407092,9503753334299444301,4072129556864156132,4417461882008930952,4959834988938060936,14145456666179401294,15339166008323554638,953474983]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_75 : List (List Nat) := [[w109,w176,w62,w1,w5,w12,w222],[w176,w1,w5,w12,w168,w222],[w109,w176,w1,w5,w12,w569],[w303,w109,w176,w1,w5,w12],[w223,w109,w176,w1,w5,w12],[w223,w109,w176,w1,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 404 [15746897980200732797,17730528249677293703,2025566234558122592,14586133741645478020,4080516572039175078,12936654392301364419,810200118694133240,1102119620939025254,3342659995771550394,5418824524019910248,5452628745410307720,15339167346561354571,9011288254312095337,9786577138637049544,1034474313222749454,3895468958614541032,9788586600915454494,14323049652637172590,12280309630904769670,5616246485771119667,823045642731023533,16553691568681699018,14602991384920827584,5617295646193806252,11869985285975196749,1138367596753374254,16880887018459669686,16088188602493609136,16085366296764795824,13168730283689036756,12018480594384284832,4188122315236288202,16392343925591225323,16090862716487786340,2657085220972252835,1607208390082419760,16394211930539948515,14586212980257227762,12018603739693935782,1034612625951570540,18030777840665157539,5619876487648574013,179921117641234]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_76 : List (List Nat) := [[w183,w176,w1,w5,w12,w325],[w176,w1,w570,w5,w12,w49],[w571,w176,w1,w5,w12,w49,w222],[w223,w176,w1,w5,w40,w49],[w484,w176,w1,w5,w12,w222],[w176,w1,w115,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 441 [16072937962581046815,6619532757947878612,11886322902004091662,13026871683152890988,12961231343873553352,10043573574233749680,17633316003967542495,17920027767585074340,13021213700563613261,8859904024438358980,14462387417753783899,13920428145078879940,10143437111033131238,13889036107780181192,3473600017062479055,6594613152670713008,5514719881293760764,3797854891033413740,7853206777301873484,5425795336031181900,5497888320614320947,1012045147992714315,4785182529063858616,13094476835650068932,6018233362394418885,9531358044581125902,7946779561512175238,13453576589986631222,3797584230720191683,5425618520267008798,13021235570824400043,16083377891927411530,7401886774099231411,4089521632673445516,4092145637273646045,13813874661939950771,13093572052896431572,3189952947413214644,17009610213374706372,16581763322394461231,1102109725334377202,3696116307517655738,14442996587116259812,3842729301664379324,7523409165286008405,2901527116523028712,1045083364742300744,12924024224448694363,4513419806147657960,76]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_77 : List (List Nat) := [[w44,w176,w1,w5,w12,w171,w222],[w176,w1,w5,w12,w171,w222],[w44,w183,w176,w1,w5,w12,w222],[w44,w60,w176,w1,w5,w222],[w223,w44,w176,w1,w5,w49],[w183,w176,w486,w1,w5,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 420 [2181068463512775878,3432013841239336476,16387117754430676161,18179812631039587506,18064191054366395467,8983356672773459533,6221242726197546035,13406983433049898059,3694162036108082372,14427212339832573430,5418690492808362036,11597266346626561124,12746425318827668556,1364924161557140212,18358014284470019295,5423658631204457282,10037550830116866940,7828653377267491915,2181464343799618380,16767443217470999627,5497556235013371056,13961411931399119151,1036028074371849281,14299763075212586595,3341922042166599270,14142641911062015915,4231711618092474612,13018676114266252100,3601389257860891828,13453575601339491551,5452534562227631283,12343042402813717323,3671594111094421174,1030159083232937579,6585869860151748854,15124459640183906285,1040006920944931646,10102501075517490157,12983400506603769675,5206359129319017280,17027753693300853580,13240830014317194316,8938250512836018400,13961356806267304971,13092166155059126449,17359324555658051808,17718532319474306637,16108898644242951757,2532]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_78 : List (List Nat) := [[w183,w176,w1,w361,w5,w12,w222],[w176,w1,w361,w5,w12,w222],[w183,w176,w362,w1,w5,w12,w222],[w183,w176,w1,w5,w12,w487,w222],[w176,w1,w5,w12,w487,w222],[w183,w176,w1,w5,w12,w572]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_78 : LevelN true stop_T 7 stop_d_7_78 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 377 [1028162446420132996,8956617616731163715,13886779853549554702,2183345064853261812,1048085604823523211,14162567167089566943,13023535870157472193,5023119725199541445,17428619254900346356,5512608806831980109,9287772832201395268,2036124485476581860,10288630312206885096,11809364717416494136,14043433411448949818,13240784958064477252,13899459527797360576,5616257975225893313,14178933818530745375,10035246317370647798,16072937623571313887,16088137201703842548,5617665350159954932,14138008994961481583,4955283697189998148,13884852483482427636,13025748128094798007,14131185436213950648,5516713769812565569,3871494156235594587,13141701514370501662,4231711618092474608,5417329173656920900,2037346969552438835,4495124919424301583,17034562255946309547,11593509326803439174,16450539210772103396,5532615825554781360,7817206052583853102,16768222905607416843,13026315330199794864,1365911080539987528,1263299692]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_79 : List (List Nat) := [[w303,w183,w176,w1,w5,w12],[w223,w183,w176,w1,w5,w12],[w223,w183,w176,w1,w5],[w355,w1,w5,w12,w49],[w176,w1,w573,w5,w12,w49],[w176,w1,w465,w5,w12,w222],[w176,w1,w5,w227,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_79 : LevelN true stop_T 7 stop_d_7_79 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 410 [5479592167408934491,1034504430533954668,14141636305905994860,4676338284092517188,13025223893232534724,13020439013926685892,17781420921718092008,13026322125282913188,5695764951008201407,11886912519075591882,5522810415014660687,18132046137152704091,12965386138008412139,18425546476126265151,13815342572311469842,7196491571961061231,8880525155215293950,16139703962616710111,1364924162099770916,17632231215995958495,8812981244664274706,1367885782025580363,12767506013405369567,14966784157723852735,7828663212820112630,5618890813140814415,7852989831080537295,13815389571686316623,18135965875097583102,18402797755123584506,16112540225395201853,17880662692314725571,5620421645784011597,17754561148562049930,3407901485184323328,16192462986747334135,16743832882635666609,3804640930640199859,5514673600977896195,9634802589640346088,2025642104087665438,14462963590372007020,4504504265262806214,5706146430981998603,17574368885357104626,16746220175287707296,3351177423558821959,12913619703790602476,5408319795698049268,12962673910040825706,5435621409331131456,4464438633080426318,5418757563070762486,14141804088712770318,13021292203398283713,121997994380132]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_80 : List (List Nat) := [[w223,w60,w176,w1,w5],[w574,w1,w5,w12,w49],[w176,w1,w218,w5,w12,w49],[w176,w1,w446,w5,w12,w49],[w176,w1,w218,w5,w49],[w223,w1,w5,w575,w49],[w178,w26,w1,w5,w74,w49,w222],[w178,w1,w5,w74,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_80 : LevelN true stop_T 7 stop_d_7_80 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 394 [12325063602605919835,12335912204798538604,7646913636520143724,5617314997244152811,3491379653607552751,4633638609348148723,3991560856079828191,2214364732892546271,2246798264336330299,810228417156341939,5619864534754528136,2247352290009805699,16759668791095070339,3352587341305145395,14437201774466295884,3599370182853401734,7824149797126927075,14081685057837070671,14605715384027606070,14178685953542242484,12951449501691593919,14459735161675887795,13454709172243580111,14462402851844180148,14175841559826968806,13961656677908723124,13027423560342487494,14322791310605731002,13021818258922452164,16737414679790220490,9886773219855039941,17503440397765864462,9712131818387958932,16110773111492482296,4306565773243895028,17022458765397146604,6854005705927680059,16524302925006419135,1018713067463271265,2878406896839340835,1018704922056590815,2882235742962115203,18331858142236970748,3639724552134484480,14402443327798719026,5650534015261390031,13248106548685465324,234]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_81 : List (List Nat) := [[w75,w178,w26,w1,w5,w49,w222],[w178,w26,w1,w5,w12,w49,w386],[w178,w26,w5,w12,w163,w49,w222],[w178,w26,w5,w163,w49,w222],[w13,w178,w26,w5,w12,w49,w222],[w178,w26,w5,w12,w49,w325],[w303,w178,w26,w1,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_81 : LevelN true stop_T 7 stop_d_7_81 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 376 [2892013970429822751,13997120202961725426,2644229682685021743,11599600430212653693,2485852795858464706,17040914068359479234,12259549958426472138,2450061493385994466,2718529128482622283,9378925035880320554,137434687000775306,2536123084409667712,18392561265425461887,3714231771147320051,3638664539013402127,9487452302030287741,2871786830261253647,6771135712288317672,16114629504696920112,13441975490975795617,2557251465356267176,9018601331587419714,3612731541670756258,12836581088441542691,4638138130249714600,9259504746555932029,2878680746802286120,16107077554329691315,9851580035593635077,12515761592903787326,9289337961298025230,12311621866677922442,15833436775392193243,12326066368372927163,12964451846578809852,5495601739472834216]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_82 : List (List Nat) := [[w223,w178,w26,w1,w5,w12,w49],[w223,w178,w26,w1,w5,w49],[w491,w1,w5,w12,w49,w222],[w178,w1,w5,w358,w49,w222],[w303,w8,w178,w1,w12,w49],[w223,w8,w178,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_82 : LevelN true stop_T 7 stop_d_7_82 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 364 [6943981897701372859,14600925330941865131,3459578063282783151,12912084993644966656,6049657183684224564,4187854742426180443,3716581659399708147,1057143268106731515,16100471999308802995,9960462293100439557,12316002127984896056,13464653081918782003,14247354296381268911,4592162219146409400,13317065801857318819,1070482655487572015,17127667553877581237,2442226605507493443,5226996773540978568,6769986544521312958,16167354010166797248,6219724103061225027,5201204451609961574,12375402745435140638,14298577961799845343,15829516848835358414,18281487676452940302,6771919485753667677,4750659576292304112,13815564564059563227,9456349461219159754,6770031652748590248,3733734762224497616,13813863849385157451,10102418595334636981,15940706193152205819,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_83 : List (List Nat) := [[w223,w8,w178,w1,w5,w49],[w576,w1,w5,w12,w49,w222],[w178,w1,w129,w5,w12,w222],[w178,w1,w164,w5,w12,w49,w222],[w178,w1,w5,w12,w165,w222],[w178,w1,w132,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_83 : LevelN true stop_T 7 stop_d_7_83 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 337 [17050652240968920778,13488538975600357066,18085240814315255866,12662692699601297501,15398886562388496611,18133956011838290125,4457787226540646883,15816221559658928616,9847095072886633704,14617555037331340723,3360717206126767551,9548076370964153359,9531943921442107012,4594885242557203262,11888557660481710622,7117425078687753034,16737705413761361182,16593064960985450592,6605509738656190401,18167069817046756443,16594826445674204412,5649033107395488433,16581833839761155611,16592138396848848514,12367157006792980417,16605037798960548683,11598099774371703476,3175422565395752619,2604877626134651590,5072085682852422180,13094980909341328486,14606974311610699461,772316852506005103]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_84 : List (List Nat) := [[w223,w13,w178,w1,w5,w49],[w178,w1,w570,w5,w12,w49],[w223,w178,w1,w5,w40,w49],[w223,w44,w178,w1,w5,w49],[w577,w1,w5,w12,w49],[w178,w1,w446,w5,w12,w49],[w3,w1,w378,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_84 : LevelN true stop_T 7 stop_d_7_84 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 407 [2189794425815657142,13453575363027579707,7976691788660652724,7067800443324261942,11412862386566486798,11664092360884564767,9866521791314075186,14478097451580164332,9566182233569029262,14442037601893909944,7853367302903705838,14325882124620295196,2189794381969244102,13022932124061393723,5423658547913865908,2192884574416954548,5432153888937599884,7329199803990326742,7184995188621764187,13022919960700336910,7976691788660652724,6561292441634104078,6787803828697654710,4317892031755799436,16950402121900768236,4301987935109770254,14119826534998679099,4274187379944660539,14609337161881992255,13456415640043305662,12950870175296175818,13453590101149073091,13022999104411380618,17206684538720530666,13094977538478159024,13022916739707882165,14325885267606563508,13453578951683522502,1958217205833381665,18162485117151083772,16078627418033801212,3183108300469052181,13238260464892017580,15771536513340985777,1576096323096145866,14127628738038199989,1991]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_85 : List (List Nat) := [[w32,w3,w5,w12,w163,w49,w222],[w223,w32,w3,w1,w5,w12,w49],[w223,w32,w3,w1,w5,w49],[w0,w26,w5,w12,w49,w222],[w3,w26,w5,w12,w358,w49,w222],[w3,w26,w5,w358,w49,w222],[w303,w8,w3,w26,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_85 : LevelN true stop_T 7 stop_d_7_85 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 367 [6769616655262390647,9287128877000675889,3997627701572723330,12253875908735116141,13099383878865083501,4227941129508677683,13740832926855510653,7734146565896219934,3825209041989864717,16387251812519786163,3950621613915717059,4195731586097587658,16891751680537407722,13468913238690491184,13092762047445389742,3943641323275378166,4195730477344860730,3107061209103060282,3115967454885454366,18150265055758676663,5556952352925122909,18164670624947639775,16136782285715263837,16150539393059573797,13221641511012279361,289403743114147554,2729105508192353200,16335091602962777090,13198711456811573281,10357763602931232370,16121483707053923836,16429503479232398373,14821869582611563187,14635768243783773210,13336812004529881409,3629334566078714546,15817800733324242475,6794468048067408868]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_86 : List (List Nat) := [[w223,w8,w3,w26,w5,w12,w49],[w223,w8,w3,w26,w5,w49],[w3,w26,w1,w129,w5,w12,w222],[w79,w3,w1,w5,w12,w74,w49,w222],[w3,w26,w5,w74,w163,w49,w222],[w223,w3,w26,w1,w5,w74,w49],[w3,w26,w1,w5,w12,w352,w49,w222],[w79,w3,w1,w5,w74,w49,w222],[w3,w1,w5,w74,w49,w386],[w3,w26,w5,w174,w74,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_86 : LevelN true stop_T 7 stop_d_7_86 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 479 [10068845652606950587,15337794448986454235,1288414321170826308,5558108178124444077,58459524788447680,14184584903839501020,15985738051179576281,6771657583944800461,14564564339779027314,1157166554746231837,12234763194582553021,12469922173093125181,15622376731724533985,10091616854064368804,14185728394896580810,14496665056172899801,11044036490328866948,13482566592307704544,15641539175252027803,16213488326797892295,14647144681110358785,6770255913172519995,2953832798779465602,8865062234951393282,17351120969638731527,17833462650995719153,122436873356358237,13248378307732172817,14644504478820802107,13523389518672191388,13570405375389883,11244657798436109763,11241145602237343199,1157596738643624192,8817855157877727179,4259833271388150987,5524838154544471867,8243319992483995127,8610132393049182238,4268143384805997883,16072973504335040994,16104294327899571889,15172377638652203061,2450061529406404567,9112426322153923110,5524929023983729580,3882027884384923820,6686679916466396082,15903577757905477579,8102577300607327415,14398010100473355760,698069816666012602,3298333289397022]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_87 : List (List Nat) := [[w109,w3,w26,w5,w74,w49,w222],[w3,w26,w5,w74,w49,w325],[w303,w3,w26,w1,w74,w49],[w3,w26,w1,w5,w352,w74,w49,w222],[w351,w3,w26,w1,w5,w74,w49],[w3,w103,w5,w12,w74,w49,w222],[w3,w1,w59,w5,w12,w74,w49,w222],[w183,w3,w1,w5,w12,w74,w49,w222],[w223,w3,w1,w5,w74,w49],[w3,w1,w5,w12,w352,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_87 : LevelN true stop_T 7 stop_d_7_87 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 441 [52644002028941344,16680496322070045298,73408592051497905,135686823572372753,12715640258578014750,11181878117098452855,12889461124106001277,14613260271091370700,12451269052197548042,12451252078247611568,14698900561228180683,5547586724241013963,12398070693674884860,13383486237219470110,5497993115108875036,11960636689677503675,266334563928504943,3408288902555000311,13524841283379395517,4262087279960110012,9059847976306586080,703648065567023971,11268954019958147854,4521233689425375,6007235315138937244,8224454788074451184,11171662096017092654,13383778588195530489,3882027046053308412,14679431312692068360,12994482289165202175,17957505021937513404,14651840491815674717,10807728421169444219,14181588331971167455,12810432196837072372,12961424853837264581,15124131240021834435,16567430563965567927,5899748949331242672,15354211493443079504,15230604624119270992,17536442743494948319,13957431164975928757,556048801374562242,17850799678024319920,13963224948735179872,17536440469435471223,12514723872399732053,4070461881212]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_88 : List (List Nat) := [[w3,w1,w164,w5,w74,w49,w222],[w3,w1,w59,w5,w74,w49,w222],[w183,w3,w1,w5,w74,w49,w222],[w303,w3,w1,w5,w74,w49],[w3,w1,w5,w352,w74,w49,w222],[w351,w3,w1,w5,w74,w49],[w3,w1,w5,w12,w144,w49,w222],[w223,w161,w3,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_88 : LevelN true stop_T 7 stop_d_7_88 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 428 [1010784593068709094,14611888059081621653,2185295594019480500,12410702568547462347,14278138927864997196,13381524560276418500,12415877994105596617,13460342361354419020,1057358193987601331,16099247569628745231,2158566483998196037,9042506802840894811,14649149300740478411,16090460123457964876,13022369221622155844,9055878984377088441,6770259130783137196,4926364885964508196,7398477178334964844,12739289975674816203,18069483744819995580,18207117383538887602,12370170654839524299,12392968621761706811,13532080671818558716,11226237452144048955,12451269050060549323,12029649222039718942,2282214525925538662,2620525914270513871,17559787273146088251,15371317404872954973,17561740867540819543,4268853567187467174,9015708734749293484,7981193712118128699,6723964266689086687,1032965976226124005,5034870855252172637,13899626179658538488,7072388760047656534,65051994513423118,4300000983898704759,5034808047269387436,15768141221300197241,4484419700286273482,6824619257152910304,6581360931477194070,15865726153593740789,3529645495598055910,60861]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_89 : List (List Nat) := [[w75,w79,w3,w1,w5,w49,w222],[w75,w3,w26,w5,w174,w49,w222],[w109,w75,w3,w26,w5,w49,w222],[w3,w1,w5,w527,w49,w222],[w3,w67,w5,w12,w163,w49,w222],[w183,w3,w67,w1,w5,w12,w222],[w223,w3,w67,w1,w5,w12,w49],[w223,w3,w67,w1,w5,w49],[w79,w3,w1,w5,w12,w49,w386]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_89 : LevelN true stop_T 7 stop_d_7_89 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 450 [1044306440664874363,17428401821176438653,8986005825029005864,2861958196054448055,12817211489305918750,8083037568790873974,3440998681360329904,13219413207695454322,17055518458266942652,2507320912708942257,3371920461880621003,2869323003661694722,1582862113564831858,2184780312676871883,16649310171837883942,16509756766305089459,13457287540080368321,12949357855212588627,17448948522823170003,8863918746112156325,2267773020254468983,16137516465834057086,11959264655965797189,18041224007566876493,4579454547817258917,5497784954698324191,4971126256511528004,11219695898699941036,6770117201937948430,6187670314303217636,14826113625762389489,17561164173230588853,14612432306776808613,14895302509492229338,14826063153462638800,15001224948381239517,15692041751952937172,15735467481373458640,6050810231365102020,15045638812079248863,6651214171171659256,14252138368893467548,13483207483177883081,15691906462288043932,15913690048321079499,16047687427098199732,14686459115116478660,11262750571243294144,11262931994839043870,10141433793056971853,14898511602831316287,13525947319476938542,5175777661325637083,2210210177147396812,4959183498195885599,18388]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_90 : List (List Nat) := [[w79,w3,w26,w5,w12,w163,w49,w222],[w79,w3,w26,w5,w163,w49,w222],[w79,w3,w26,w5,w12,w49,w325],[w223,w79,w3,w26,w1,w5,w12,w49],[w223,w79,w3,w26,w1,w5,w49],[w79,w3,w1,w5,w12,w163,w49,w222],[w79,w3,w1,w5,w163,w49,w222],[w79,w3,w5,w12,w163,w49,w222],[w13,w79,w3,w5,w12,w49,w222],[w99,w79,w3,w1,w5,w49,w222],[w79,w3,w1,w5,w12,w49,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_90 : LevelN true stop_T 7 stop_d_7_90 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 477 [2520803674512097483,6187818215673034530,10915914220632890870,8610206860688591741,2821465274100841915,8743139961171246366,16841868176562251645,9058249548358070736,2953611347578607071,13247720349067541885,9050350103079996312,1042785062009515890,10312811963823816223,15335816422903888306,16132454985001343927,3443847212365627221,2277856443863256515,12798276268981864910,11252518331123481371,10348191096954185183,3678487189858941378,17409875593454717964,5570143222301004080,1084484175493143964,5556613579243834819,11280407231134997660,15840021140406554012,15299229069709129627,6769973727294900149,7359602941708999974,6037509932170313074,13245339219296483285,8698459126061541303,2205422671703299900,15551649818219412796,8788695335501926951,17566238557169221439,15298164155896176609,7340739347764540402,2269107739660383219,18311603049709167102,2161199926694860381,9087998480942505835,8897715532433260063,3327631796645756279,6769453532339446397,4340479919751265638,1025726959683728322,13220680969065277026,2172907345341175767,16841056616167449213,6592551787128412113,12684310677541676814,8234783601812887415,13900232097312989756,14535846917708805059,9026424345423117002,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_91 : List (List Nat) := [[w79,w3,w1,w59,w5,w12,w222],[w223,w79,w3,w1,w5,w12,w49],[w223,w79,w3,w1,w5,w49],[w3,w26,w5,w174,w12,w49,w386],[w3,w26,w5,w163,w49,w386],[w109,w3,w26,w5,w12,w49,w386],[w264,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_91 : LevelN true stop_T 7 stop_d_7_91 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 424 [14610171715633467847,14978906560775112391,11184230051676979151,16095383180263415566,6771837000679815269,14102973535905767350,18193694642056579029,17567809730915728927,7729551342043966689,12798204690104577003,15371646501886170549,14815888454011909468,18311580208135544605,3840995711841562941,2277943940399579100,10154944929112415742,10145857870451674349,13966703747957378444,2097878020497063125,7340652064191136399,2129108785665655262,2120014330455662061,2133752310296944107,13312954531959217499,15119122440018835653,18288222915740359105,17428306867827040083,2133751974453943379,14469051713637424284,1883290874285937656,13596622320355602802,12429314621349262540,2067963238160079129,2441265599677428782,14047139655328864814,11204282070155610999,14992449699856880011,8582930143309664791,8174625059251888609,10489324949226605326,1954811587357499851,8875313808728271643,12514864830630624085,3109622820574183772,13199535326835507755,10914888735048439666,12982543675229312889,1165043805720351410,1070]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_92 : List (List Nat) := [[w264,w3,w1,w12,w49,w222],[w264,w3,w26,w5,w12,w49,w222],[w264,w3,w5,w12,w49,w222],[w303,w3,w26,w174,w12,w49],[w474,w3,w26,w5,w12,w49,w222],[w223,w3,w26,w5,w174,w12,w49],[w223,w3,w26,w5,w174,w49],[w3,w26,w1,w5,w12,w165,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_92 : LevelN true stop_T 7 stop_d_7_92 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 389 [12817375566786078754,16149470528117716041,11073914076049719843,3292775508296466919,12988382299072178958,8224769218872187673,16126113953233270571,9179988707295656517,12982518501827541943,8493526620205486306,17477828194784894738,16486271733304346461,13525938819468737457,9331779367226843618,16125987306679820984,8493532117753271669,12795172811078636551,12745540011951205138,12821099301597000173,14684879028431506876,13596898003671501740,914795753579954866,8354463193383312939,12694407668482235137,16335714918608215228,5221324603087178512,2169524328084899860,4090181069508444571,916049175164346129,914244677817453744,1762560032652458955,8493610848463139212,11617662210511339033,6769439807854387681,10150512799250247991,17928231638905199041,14174881194006069504,16821201048239912897,30447410791089]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_93 : List (List Nat) := [[w260,w3,w1,w5,w49,w222],[w260,w3,w26,w5,w12,w163,w49,w222],[w260,w3,w26,w5,w12,w49,w222],[w3,w26,w5,w163,w40,w49,w222],[w44,w3,w26,w5,w163,w49,w222],[w257,w3,w26,w5,w12,w163,w49,w222],[w3,w26,w59,w5,w12,w163,w49,w222],[w183,w3,w26,w5,w12,w163,w49,w222],[w60,w3,w26,w5,w163,w49,w222],[w223,w3,w26,w5,w163,w49],[w3,w26,w5,w12,w165,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_93 : LevelN true stop_T 7 stop_d_7_93 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 451 [8609606751098906658,8493645400876380649,8168505053772271387,8616766124065219102,13382404175872736889,13483340262195436312,16100855874830438401,6769694126261607541,12877887771398693591,873124448691497842,2316225555816630513,16070947326382169870,8948396772650023461,11176170107044362679,16671753902085884145,17422441203218308239,1116895445584250973,18208276543694704190,13695431008357235666,16183570718418123963,12897095505521212336,8895181060446359809,13371952326248208313,63332466891434866,4002978478108603,843815636285632667,13383778598980168491,10068003339634801084,13330860629028550578,67862261151215628,17634257842689211535,13524672292210816605,12863933566106055353,12766345719603484152,5432834257668011259,8943577881514821087,2369035105184482783,17433557323062042375,63332741765757360,16390092177557630907,13527637837853093889,9059885709557205963,16086321860836051915,1015512107411445125,16114409024291224122,1190602996891400276,16245994558087880604,2157718860686294962,2168067463777214236,16093153636568578048,561679680476673925,4331892998449683952,5759]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_94 : List (List Nat) := [[w3,w26,w5,w12,w165,w49,w222],[w473,w3,w26,w5,w12,w49,w222],[w260,w3,w26,w5,w163,w49,w222],[w260,w3,w26,w5,w49,w222],[w260,w3,w5,w163,w49,w222],[w3,w26,w164,w5,w163,w49,w222],[w257,w3,w26,w5,w163,w49,w222],[w3,w26,w59,w5,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_94 : LevelN true stop_T 7 stop_d_7_94 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 434 [423163510513410560,17579378668264331394,16073742851589273103,3125765005151105985,17393166804963210767,565149491391428455,17984709355152283263,2989683582965117280,10570717459049373177,17730531036566523792,1016881789228586317,16216530001614392251,6769448030646578098,15590895136936918405,2493066897636045553,6771136055058461208,11068516313068566421,9052100969367190399,1827882663371731353,10884675376490118425,15551938725863225751,1014882077348814327,16099842995210589663,4573290463055913733,13247815387853176436,6769362199778015417,9402809138268687737,8867191539468464654,6771889777288278247,9375953804246507449,1766126101008083330,10799384093630896174,1899939213038149118,5662220032090916081,13339242642332115345,16112103658742186376,13247823856835173781,11177532822847600825,1233591237707795355,10932930301501801099,16276281559850391993,9335416157377786354,11075096811285246185,10705585849132519182,13269901043700723982,16841625869237942456,17586156660272487920,11172896019601536224,11204282838532624315,8572252104513260814,10199399152093537759,125]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_95 : List (List Nat) := [[w183,w3,w26,w5,w163,w49,w222],[w303,w3,w26,w5,w163,w49],[w303,w3,w26,w163,w49],[w3,w26,w5,w165,w163,w49,w222],[w241,w3,w26,w5,w163,w49],[w3,w26,w496,w12,w49,w222],[w3,w26,w5,w12,w133,w49,w222],[w223,w13,w3,w26,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_95 : LevelN true stop_T 7 stop_d_7_95 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 370 [17858977453700753538,16252289957300509169,6115760703253756080,6769166098719357115,15690293774114331418,17922278890633943479,16102329929760987741,1765658983021344421,1717526888984418622,16221588425157503502,12747920198734649777,7933400385399613880,1291061181894496746,16252254704201340383,8761772767272511521,18012250030842281791,17994033213837008883,16112641820242337777,4582622763841092261,1051539804650102271,9050461677729739489,16248176143308362217,1845171936477190272,2204676841499250969,10799384043483123192,15374719368854215825,6770218518020223721,6771560466431205370,2162323941634468314,13683953764432756290,12739499189057821666,16285084697629684204,3132054728686577619,17055141692722732843,14684850575546998257,12905521700207898975,944009557204253467,13482565326645345180,15690783753925310912,18427811239624940544,14671615690775993181,13890117530994736304,3513894079194926141,5592516692049921503,3527179567408471964,237]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_96 : List (List Nat) := [[w3,w1,w5,w498,w49,w222],[w3,w26,w399,w12,w49,w222],[w3,w26,w5,w12,w134,w49,w222],[w3,w26,w5,w134,w49,w222],[w183,w3,w26,w103,w5,w12,w222],[w303,w3,w26,w103,w12,w49],[w223,w3,w26,w103,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_96 : LevelN true stop_T 7 stop_d_7_96 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 374 [8889668256784064999,11204282003667516279,15551973908933095819,13913239598127603191,2441709555785012677,13198711456810282418,5556952321388961394,17849418350383707615,16117079018555018077,2315481337777413045,43759786712396323,18210794082592273935,16121479828075411303,6985324218752699573,207762049526202633,12569677668955405856,9050934460202215243,13150336062657531803,6988388935141947833,18136294448214771664,13118842218515336285,12818539425958676443,2025719110934777033,7786331725570356379,11212588974301551468,17421576732602515935,13409953955264314397,17359601520397228825,2067656977440390237,11212742313843038644,2160827092603554234,16840307301331815300,11198193574610121792,11212636737322601371,11235177008690076619,13025620344845355931,5502828973139741835,13386323031626595228,14828599048001927611,15901577018935734432,14182145017844974911,14539226743476079881,11262830439558938553,17373138865335524848,14258207273151073312,9000314503921]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_97 : List (List Nat) := [[w223,w3,w26,w103,w5,w49],[w3,w26,w5,w12,w168,w49,w222],[w303,w109,w3,w26,w12,w49],[w223,w109,w3,w26,w5,w12,w49],[w223,w109,w3,w26,w5,w49],[w490,w3,w26,w5,w12,w49],[w3,w26,w59,w5,w12,w49,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_97 : LevelN true stop_T 7 stop_d_7_97 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 387 [16112786320527581089,14184581172557365457,8961593440087284761,13916388432604879297,12233142235685203736,12520229119676046348,6583027136155875852,14538975164467338061,14538984957687420345,16217071165877649337,14258269479610403008,4491460457166594098,13479778638841354371,14635487883778788528,14258132606397291697,16265818178003732344,2067455770070454683,17639091127542520622,13027995290106656077,2068362468140888812,1998385342365702097,2285789227423742734,16157159412146761742,12759596478584058675,14627915182941875724,16112856907513639115,2283633703713118917,4587543192189705262,11244954158738329077,2443417268577393548,15053696755209887218,17351346751024658868,2197149515215876039,8597474990702330594,13247813357368213113,11223234691278504185,10919975597269549698,5448119241535871835,11172968448094083995,12745358244249853339,1050635637000502457,13382404216003970260,212188826157305]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_98 : List (List Nat) := [[w183,w3,w26,w5,w12,w49,w325],[w223,w3,w26,w1,w5,w40,w49],[w3,w26,w115,w5,w12,w49,w222],[w223,w44,w3,w26,w1,w5,w49],[w223,w3,w26,w1,w59,w5,w12,w49],[w223,w3,w26,w1,w59,w5,w49],[w223,w183,w3,w26,w1,w5,w12,w49],[w223,w183,w3,w26,w1,w5,w49],[w3,w26,w573,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_98 : LevelN true stop_T 7 stop_d_7_98 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 478 [15554731485126404226,15678395594541370551,10043582626737148884,13310587374899782879,69161178516534452,11204282074367832079,13313167423290686589,6849196283636071224,12442543875040719058,3474023760615160779,12739291364365746944,263920450582732,18090027919014363393,5484830819488926860,5533532304159983640,3141589681363345836,13892198098838075691,12889584480894565060,15256985734829247419,14685036747556969424,15354192870534098992,12726046707440213168,4526177232117337100,14992154082273190077,14258356554049916683,17960263044841731789,6770231145781829949,11248415029295037859,13676025565871769055,15122925083485093772,13649492846441266131,13902847206684348895,14689529503483105807,14501472035108010968,15338659829044677680,15085751764610914763,16108457836553354523,1859376218996268133,1062159623238049164,18280598786076884475,3817577857982143837,12771645304165151132,5471243930629858527,16135615016143443423,18427517717566116293,6773089216800525341,14466089688918486077,872886807535902195,5548702265541069875,13689811800739082652,10092280058610580413,14992202782972667103,13644540581585342929,2089934174810823515,13658445892090907423,137393400655429115,16149515502388299838,14612707310994385602,503376580]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_99 : List (List Nat) := [[w3,w26,w494,w1,w5,w12,w49,w222],[w223,w60,w3,w26,w1,w5,w49],[w3,w26,w289,w1,w5,w12,w49],[w3,w289,w1,w5,w12,w49],[w3,w26,w218,w5,w12,w49],[w3,w26,w289,w1,w5,w49],[w3,w289,w1,w5,w49],[w3,w26,w218,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_99 : LevelN true stop_T 7 stop_d_7_99 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 452 [1102057023221157762,5477650242752451258,12948090490732271071,12817309467153585083,220118702999975115,381501251488076558,4786844135542021,17510949056406081787,14775757061990178643,13871914286354094939,12739480241919871673,14249694910463386347,12951149442292063161,11251677118837537715,16842307423267378655,12748487459176291248,16121509740755489868,13671692728419464581,12902737229094304699,13525087807512753083,13453292133615907098,2210007711632504291,1421232283546140987,12483480834239314833,12806894957794966331,13479620284583197467,2734735770766329311,15411278745941519931,2734724930880757239,16807015667208228411,10830585932776742529,15690574747825836520,6771655517843435008,16137908167183294261,2734494377326845285,18218713872016000479,10679419638132061,913014393019210829,11586314959565011899,8096902637443664396,5552403744975864033,17999133842817916060,13515752679971423837,18140171503146876316,1856848046660369200,13662898660497278161,12300372621926322959,15901007615843255007,14608099253972360363,6635422637056981693,4322714507344822075,17996837220420478431,6771942551705447517,15411087430910337020,10044398459784085123,6771656722246138142,16075139247277203285,6799855813765537381,332288943583]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_100 : List (List Nat) := [[w223,w474,w3,w1,w5,w49],[w223,w3,w1,w5,w578,w12,w49],[w223,w3,w1,w5,w578,w49],[w3,w1,w5,w579,w12,w49],[w504,w1,w5,w358,w49,w222],[w504,w1,w5,w580,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_100 : LevelN true stop_T 7 stop_d_7_100 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 305 [12746715374420890901,940778779786472286,6561270565264117973,7268579321534174645,13314295844903657068,14677680961154431183,12903940025273304085,12793663052662958910,13386316254573320981,58789511269494796,914530688575033429,1250943074022854859,11791452835740500292,11791422931352611642,6779519296020027585,11303291648741301213,3810603690062765533,3810098250580234526,1806387522730845067,11226117079525579918,2022588666980520222,16335091439697400257,16335653428545345121,16117184783879220851,14298577961530603493,2458449856384233166,16653796017952788000,16988110774836558794,4488908841182547648]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_101 : List (List Nat) := [[w504,w1,w5,w12,w49,w581],[w8,w504,w5,w12,w49,w222,w325],[w303,w8,w504,w1,w12,w49],[w8,w504,w1,w5,w186,w12,w49],[w223,w8,w504,w1,w5,w12,w49],[w223,w8,w504,w1,w5,w49],[w0,w1,w5,w12,w358,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_101 : LevelN true stop_T 7 stop_d_7_101 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 358 [17072057596793500135,16335346185852415684,16338691008305536627,17014109829061590710,8612970627812224188,9132692690763478835,9367636672268201196,15722926734677023522,9289288700269868919,3160167027721824906,3134045721987299883,4513702883947895646,16937533326195217892,13741842391048867149,15696412233150915390,3806399306426191316,16124258595449419790,13746341641615288756,1045868571513240010,4555888293053106363,7162477967376792002,3714515920412752326,18108474663736705792,13469320756093521715,13469332770821896650,16898495000411354026,5552439835005790663,16396724006734847388,4164320728291976097,1143070970599418398,12881739358979576352,3956178261926749521,3110814152055991159,15344673114349711844,3620662317734946271,1144868771]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_102 : List (List Nat) := [[w0,w1,w5,w358,w49,w222],[w0,w1,w5,w580,w49,w222],[w0,w1,w5,w12,w49,w581],[w303,w8,w0,w1,w12,w49],[w223,w8,w0,w1,w5,w12,w49],[w223,w8,w0,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_102 : LevelN true stop_T 7 stop_d_7_102 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 303 [4486238691523736039,2196999803913810914,16441461767723269675,6772656979864057041,12819283324184689390,4477673281393140194,16335092143773662763,5723414170906205771,12819283329749737389,4477673204083728866,13703079786495557163,18074336095930470884,12878521095141821725,13446528624453464813,11181078720199466569,16564192085552993759,13501469586805220028,6794429607017964763,5736653427197138170,13382599884750436813,17999144654834291929,17554077440843964765,15345692240899849821,864758252563106972,5619141709403012352,10088344296957387994,14470592941687365085,15623514446285987321,9992274583022840260,10136999110537882250,170567005896618218,15691905380299100394,12250059081974601933,11262934482740415500,71453196121256426,4061]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_103 : List (List Nat) := [[w223,w0,w3,w1,w5,w12,w49],[w223,w0,w3,w1,w5,w49],[w394,w1,w5,w12,w49,w222],[w43,w0,w1,w5,w12,w49,w222],[w43,w0,w5,w12,w49,w222],[w0,w1,w5,w12,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_103 : LevelN true stop_T 7 stop_d_7_103 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 412 [4277534935282826076,4877339609757091898,16938578328237061812,966960232516095277,3941181817634908941,3705111894532612971,3705668919523751610,14572423307209174333,9476451729092000677,16927692563168016362,7740330872732233392,11791448549619346779,3943644106528832163,11793302619611687850,12830433335548567475,15842359146425556557,17716918922312879643,17716949131826519537,17795375103315418692,17716947145064611677,6771995328854949449,17717125053867745215,4486658381737582078,3110609770992314395,495193847572431543,2501506025652883073,8578842111886115840,8613265435372582792,4947782751529216904,13198678789532270002,12142556575944639362,2367523286787262571,15842306406968348080,3748928934983810603,16444338647006109610,1955039792023528051,9808409470050885410,13771782928340584327,15264097143026844345,18247076296978834231,12165623956060670020,125]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_104 : List (List Nat) := [[w0,w1,w5,w163,w49,w222],[w99,w0,w1,w5,w49,w222],[w109,w0,w1,w5,w12,w49,w222],[w0,w1,w5,w12,w49,w325],[w44,w0,w1,w5,w12,w49,w222],[w303,w0,w1,w5,w12,w49],[w60,w0,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_104 : LevelN true stop_T 7 stop_d_7_104 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 339 [16662794110732476903,13247815390999377794,2160178067729524921,9731759973388429453,16099842994698096263,4501479231665874165,11216419071248689032,3118533500303038186,9835202460959081515,1042711347319539674,4947782758320049780,17573610911653851767,9821919978249678685,11204282002061555831,7963351378591070347,4001573307682605188,15221409877917437483,13669627037761610738,2173887986455982781,5696548069922890420,13670745780351167997,13380962569612360875,12962719796521835426,13669463828954526189,1576026340048391603,2182743588590510777,2180503279993822763,17885794534422172085,1027580153157947501,5926505335282611011,4332214576580908101,7925577841610338788,1339090080]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_105 : List (List Nat) := [[w223,w0,w1,w5,w12,w49],[w223,w0,w1,w5,w49],[w223,w8,w3,w1,w5,w358,w49],[w3,w1,w5,w358,w49,w581],[w303,w8,w3,w1,w358,w49],[w478,w8,w3,w1,w5,w358,w49],[w223,w3,w1,w5,w358,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_105 : LevelN true stop_T 7 stop_d_7_105 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 432 [4281757367054612154,13641315008563918906,17628369469906876121,7724794225471220692,18117230794926699371,6773333299104636779,7922847959943716079,14095320825149899600,9254321069707193657,5723507284392082285,13447869380128771133,13450185736236802998,10168559015707140015,16099149289784912491,11241105614966863732,11268127190817973727,4308814051444304330,15795166572144442299,3765215702915529486,17337941976197893731,14468307280895943261,2164476102861404361,16649192697442906369,2586207675442389681,6734899544480686690,16335092147967974775,10012858649468402875,5455483970572213451,14671371729955924798,11226272980110454987,3134045734888976868,17992639985678801694,12974355728103584349,12962727225275924706,4308641105193934011,15795166572144442299,3765215702915529486,17337994752756026979,14468312778454094429,2164476102861404361,4255286522919301377,4295091807164020286,4270455038168773918,16567439787391082976,6768943678219054770,58798640500695074,18125885746078340382,6581366199835556748,85]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_106 : List (List Nat) := [[w3,w1,w5,w12,w506,w49,w222],[w43,w3,w5,w358,w49,w222],[w303,w3,w1,w5,w358,w49],[w303,w3,w1,w358,w49],[w3,w1,w5,w506,w358,w49,w222],[w478,w3,w1,w5,w358,w49],[w507,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_106 : LevelN true stop_T 7 stop_d_7_106 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 347 [13958838543631260501,8896780821067424834,4807507629330938624,4995252969786225092,8983931047921299941,12961435240298647132,2173864280865123186,15842306406968345568,72080547077930539,11230690725856130020,3155626669927799755,16112537219050974011,3160166975057841158,12962726550378896174,14640686933952608690,16463976319114001195,4675496935463629489,15837785786393300523,12892886746575780911,15824394843288957875,4746753455168412619,13764653968970436088,7925407673056736187,6152586637302514896,12745275389308548676,17559785997271741443,17561240543295754349,16085483841637989314,16157573388329831942,12949321526472717235,6220005576960916291,16069378689115548782,6705391268603495717,13313016329173553632,7786264189380573391,3322317671532455765,2193444831277343156,5039648876557352491,62]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_107 : List (List Nat) := [[w223,w582,w3,w1,w5,w49],[w508,w1,w5,w12,w49,w222],[w3,w1,w5,w583,w49,w222],[w223,w584,w3,w1,w5,w12,w49],[w223,w584,w3,w1,w5,w49],[w3,w1,w5,w297,w12,w163,w49,w222],[w3,w1,w5,w297,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_107 : LevelN true stop_T 7 stop_d_7_107 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 343 [4268853773384766389,17750352298509460830,6561283640932036717,16612704123376915893,1143070970636966913,5887641891141000816,12570640247134895643,16081543155684599659,16098980456856727574,5900474068548899350,3102482492707562558,16646684640139769662,6655288204286747313,11266945909970976325,11285136722661948252,16977562636378807195,12747932524230712334,14219224504979215583,13813614042872336601,13389123368575156431,18086737276856550623,14250753499608956943,11267052103886554041,882137341651275100,17298076910816611804,7731991019790400256,11258413363399203901,70309116376440683,881946368357039004,10091507939267263821,14992373543281167421,18291867818580228548,15668630953701399808,6720809339891055480,16131128368188284795,16314243634107505409,2195736710261909457,10203920404147648923,9011242697938664789,134860106890050427,33702340571]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_108 : List (List Nat) := [[w99,w3,w1,w5,w297,w49,w222],[w3,w1,w5,w297,w12,w49,w325],[w223,w3,w1,w5,w297,w12,w49],[w223,w3,w1,w5,w297,w49],[w8,w3,w1,w129,w5,w12,w222],[w43,w264,w3,w5,w12,w49,w222],[w8,w43,w273,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_108 : LevelN true stop_T 7 stop_d_7_108 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 451 [9047023005329838733,9788052682446941837,16680620035649556962,10716170244585322450,15544026477467523403,15053237463572080087,13249223876395083736,13225790246070960382,13902866427963357141,6599389538210905103,8624401780680734681,15956050980896523479,5175837583699984632,13906007165252779375,13097695064423701403,7443879291425512915,8069269568929623019,15077485784140230141,13972631719858986235,14472819715182544313,15622381007386556873,14221752793715163069,15621238612486378840,18136028683576069597,10214437569173774221,14468040155636288527,15619531092352286165,16121137204369608157,8596800796107980253,16973200560731581405,14834246414779604108,14469465100979326904,13315400091194477000,13679905754165397957,13681321991680630229,9532371972365606367,14144761073300898888,12773019755240884631,209774277544141051,16230985914485641449,11086606170858840321,5300895721230265842,1049636225945651604,8134259619568138273,13264297175044277248,5867619823320568034,13988708865868165602,1102424245126962708,2139799298832928405,3140358158]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_109 : List (List Nat) := [[w8,w43,w3,w129,w5,w12,w222],[w223,w8,w43,w3,w5,w12,w49],[w223,w8,w43,w3,w5,w49],[w223,w44,w8,w3,w1,w5,w49],[w8,w585,w3,w1,w12,w49],[w8,w3,w465,w5,w12,w49,w222],[w223,w60,w8,w3,w1,w5,w49],[w8,w479,w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_109 : LevelN true stop_T 7 stop_d_7_109 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 415 [3489718026471137172,1050497684836291780,9295575632158721172,1998387539121097649,12772238989734713745,495184522979434271,16252642005611229461,14643668859504957888,18424473520194702080,8493542264627360109,1587201864531327655,10150270225542549262,4092147233243907553,842190572197108282,4255333257190259469,3516127189658504115,4089511508214616112,16194241044827278947,16194162270038966192,13501276092211187632,10489371419742010923,2139742861656837051,1282187022499507633,6987477638454710731,11206609083380559352,13483240481293919497,1290752440518246553,842486148039946443,4255211211399576333,6110061688533289907,339124915396984912,4222197716353806,7922830162897186956,4090875641650515104,1228929382845046668,16139665276434947164,5553327971319271397,4268210934943292619,13315394542205127580,14752591375844970123,11811728804855999417,1995582522030619532,13680731428105206779,11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_110 : List (List Nat) := [[w479,w3,w1,w5,w12,w49],[w8,w479,w3,w1,w5,w49],[w479,w3,w1,w5,w49],[w586,w1,w5,w12,w587,w222],[w586,w1,w129,w5,w12,w49,w222],[w586,w1,w129,w5,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_110 : LevelN true stop_T 7 stop_d_7_110 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 338 [1025461972812697147,4268028991532438977,12483480834239314780,1277679911726496571,12352876434541161403,6772202086341074859,4256388988058448226,12992668440119152955,17563960274066584291,13898455051980913476,12242437090237334741,14182105568937524651,15691896668370631113,13524530467441006797,1085855219051314091,15713529406795860912,18131714802649665443,15081733678128274509,12948898618963460349,1420253858851173306,4290869972058750897,18287640045692825882,13841214957685540941,14345898964747967993,837591258011638809,798510080602452457,16183993025623396833,1432340264568086705,1980503573939314192,17854553743165671468,1506739849928413549,2213961085974416169,8983639662273477406,9924556671821939131,16177033772156289513,11030697620407195668,13487737590685387948,1373302400160224]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_111 : List (List Nat) := [[w43,w511,w1,w5,w12,w49,w222],[w43,w586,w103,w5,w12,w49,w222],[w273,w1,w5,w12,w587,w222],[w273,w1,w129,w5,w12,w49,w222],[w273,w1,w129,w5,w12,w222],[w43,w273,w103,w5,w12,w49,w222],[w588,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_111 : LevelN true stop_T 7 stop_d_7_111 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 334 [5480460422791170952,7924022032030250600,14895915865626032273,16779020834555035788,18220398104526768176,2998151144584916538,1047527880083421584,12817486273552105952,124864507844368796,4468107523435246305,1089475483506625528,10483989326962114197,13480622528052076041,13501246401875214817,3208844978449134049,10958076038725748736,16153776013087510590,14180370340939438481,12806933400520474586,4469233400615018139,12436994837103346401,16193587539459505484,17479196797915216657,1052926698683640144,16153763255133809041,124864505273489697,6364967401413128929,1045541559409369528,9845447689083455538,12667074324797047267,18281486329832222]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_112 : List (List Nat) := [[w273,w5,w12,w163,w49,w222],[w13,w273,w5,w12,w49,w222],[w273,w1,w59,w5,w12,w49,w222],[w183,w273,w1,w5,w12,w49,w222],[w303,w273,w1,w5,w12,w49],[w223,w273,w1,w5,w12,w49],[w223,w273,w1,w5,w49],[w3,w103,w5,w12,w162,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_112 : LevelN true stop_T 7 stop_d_7_112 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 394 [10727330124226658946,10511624766276272770,1648231074546245406,651084725427990012,3323118722349058846,1050993182597781481,2306158370929775328,153440297288851486,1277838719760177950,1648053641289976779,13266403608384097039,12435017998714928257,16841798906148989993,14676295070014139888,13898579847889537792,14613541767828192186,17929435808101723642,2017046712282853997,14627707924157438856,13528163339793575131,18246701092008090827,13311821222959185020,10055203633126555608,15359209714575281883,16129403330163273201,16253935128685752607,5626138403590249392,4308603214991572410,4475655406720699083,12455739251269295051,10727921212091976667,1995393778244786457,382811809532470094,16071342790135832371,16126033522761539350,7924407760742904358,10871971847563161698,7587996075189737753,2801012941105767331,2162632886169267706,13372327145909080543,5899564933450943260,914399824663703033,1157456014349299969,12307308]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_113 : List (List Nat) := [[w3,w1,w59,w5,w12,w162,w49,w222],[w183,w3,w1,w5,w12,w162,w49,w222],[w223,w3,w1,w5,w162,w49],[w589,w1,w5,w12,w49,w222],[w3,w1,w5,w12,w480,w49,w222],[w3,w1,w5,w12,w480,w222],[w567,w3,w103,w5,w12,w49,w222],[w405,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_113 : LevelN true stop_T 7 stop_d_7_113 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 303 [17559894885722881291,6108787365061301533,18233732510782946251,13773942536520832223,1529884775943116485,5901437442058334485,5617936169581275990,940778248429758089,15405496980690825493,247132997479632464,6583336808140060383,3322317688695772597,10483978495323267510,4260364308127161945,6141553184872485345,7117424756321385499,14507133637588475772,14610181631154658449,14203249004921539265,12746807270542761553,2203299510449003219,1289757298477912550,11031542197419326254,16229591841812169189,12747785289356901969,1016846605803658745,12718592782982812057,124864507844368796,4475260494669396753,689488968946016696,16265620638818872350,12892971802113]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_114 : List (List Nat) := [[w3,w1,w5,w157,w49,w222],[w43,w3,w103,w129,w5,w12,w222],[w43,w203,w1,w129,w5,w12,w222],[w203,w1,w129,w5,w12,w49,w222],[w590,w1,w129,w5,w12,w49,w222],[w3,w129,w5,w12,w163,w49,w222],[w13,w3,w129,w5,w12,w49,w222],[w3,w103,w1,w129,w5,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_114 : LevelN true stop_T 7 stop_d_7_114 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 415 [7589092458644791785,9120604114868429086,12789286487130528145,6180563035802115603,13338616753015730913,9295575627729049865,4952585323816174745,5619586466496363441,9476920294204565656,4095449129160323,16731128030113877194,18179939482101663905,13900360441150443066,9850277143679346631,2921502922879846524,3280956112549430287,5511363802243058300,16083695107870325836,14354906767268226358,8939228291077416903,1648172912433227803,11882801390000584841,13295582948929617864,5547568237644803246,12088763446510517500,586194587873047116,1362525039573829646,16824176944910184312,7924524224026139921,1997688242563276675,3953896644746076304,52666280038011162,10025031332822966425,9478833528565138210,6758664421431019571,14680480910522694414,2070735773028586208,611397234931249611,3317679900854929424,5304028403649523915,2025653424142326201,33054533595617]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_115 : List (List Nat) := [[w3,w1,w129,w59,w5,w12,w222],[w183,w3,w1,w129,w5,w12,w222],[w223,w3,w1,w129,w5,w12,w49],[w223,w3,w1,w129,w5,w49],[w203,w3,w1,w129,w5,w12,w222],[w203,w1,w129,w5,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_115 : LevelN true stop_T 7 stop_d_7_115 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 407 [14974433337268829308,13274042810981718735,14532161190918746345,8983586264508549841,4613035413339917420,15940173320874445748,5210443627677052408,12682387979297723516,17854463254773765196,2088822490993015117,7922087626731916060,5172318735063288580,17425067832329399796,6634058497866675309,124712501882633137,5617737917433725969,3692393053394561881,6563348724172321615,6601201848237884129,5788533793110372187,18208067248089783477,164063854958994285,16216913312785419211,1567500455814699414,7587992762241908990,11791460367219732147,11761892806151320826,11298896040513592090,1014242221950262156,5732014668968812428,16760577555272956099,16261287693118622400,15053418431279511488,5659486137823591823,2207669557555498627,14738166850394979452,3474461999952806120,9785421261758254272,17907303944565589192,17909276764395488365,5511430077637354605,16392060552726695103,12287066605168870593,14602012246779563596,18060442130688467188,4073474139245]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_116 : List (List Nat) := [[w591,w3,w1,w129,w5,w12,w222],[w590,w1,w129,w5,w12,w222],[w3,w129,w5,w12,w163,w222],[w13,w3,w129,w5,w12,w222],[w3,w67,w1,w129,w5,w12,w222],[w102,w3,w1,w129,w5,w12,w222],[w3,w1,w129,w5,w12,w513]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_116 : LevelN true stop_T 7 stop_d_7_116 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 344 [12397998093370259580,8939111701643766852,16731972341663054779,14394043390901680288,9337333524591600559,11882800667850965102,3360217470551784584,12267297320334385996,16826820804313800579,7923344416691465745,1290786166870040467,13480374424921226030,16277255835104612833,1157441158294617746,9603608652683469279,9806609345746056067,14635768467287673755,14632683145360293041,13903858831468855499,14974433369533250698,13898298440840654415,13523199289336839354,7922088739396885435,5511469454142970629,15084489934645263436,14610617134265757176,11044047706236128906,12451046469571200155,14971315022804925371,11217618933114720202,6155841152378920859,1084888431368903579,18234904939279860934,11664751217309873517,1435723499584746698,1266041235720116286,17056474051037677513,12889772801496562451,7708]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_117 : List (List Nat) := [[w303,w3,w1,w129,w5,w12],[w223,w3,w1,w129,w5,w12],[w223,w3,w1,w129,w5],[w43,w3,w59,w5,w12,w163,w49,w222],[w183,w43,w3,w5,w12,w163,w49,w222],[w43,w3,w5,w12,w165,w49,w222],[w43,w3,w59,w5,w163,w49,w222],[w183,w43,w3,w5,w163,w49,w222],[w223,w13,w43,w3,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_117 : LevelN true stop_T 7 stop_d_7_117 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 343 [5480345392763142369,5521942880901116641,2070777588504347370,1066019321316395713,2168792822785248788,16082883139192873403,928083334727088710,17532273028503652063,12889525365917033581,10491537876475497228,11793302600489610209,5106858722200608275,13022046270595100147,12685724461354413554,10202181431518237852,1347346702851325835,10623413954117296059,15733007652335726396,11030697989905146097,12739417939045720576,12745217414214513330,2168925091122577532,11203156632609206715,10052740386214726555,15280313376174869899,13380442551900412744,11193125925453151163,1048086431896866078,13372252414187941695,13513910606246820280,11208205188716202939,14463506624495172763,13310873281394947011,13308648050599905721,941548171847205144,6776985066988965345,1855798704547881419,17502101330095169358,15136577598368463437,14]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_118 : List (List Nat) := [[w124,w43,w3,w5,w12,w49,w222],[w43,w3,w103,w5,w134,w49,w222],[w43,w3,w5,w134,w49,w222],[w43,w98,w3,w103,w5,w49,w222],[w43,w3,w103,w5,w12,w49,w514],[w183,w43,w3,w103,w5,w12,w222],[w223,w43,w3,w103,w5,w12,w49],[w223,w43,w3,w103,w5,w49],[w43,w3,w59,w5,w12,w49,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_118 : LevelN true stop_T 7 stop_d_7_118 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 439 [2383135378835732292,9847262287902242600,13604469030260975746,1040578680945959849,8071770910169018592,8104710882692638498,13527537526855481200,13245385642591624091,2441034208746356235,3617273777749885731,1124599157506454307,5623792779973606326,13527890501456367617,14661261843471854779,201337091866168907,2742448567299984135,13382301967721134514,17802185480180798969,10489180791425955763,8770515779745948273,13598473212920559515,4819356349763776892,5312472830841190836,13171262802978884020,14757299807614252745,16077109727527627188,1842282127034539094,124708926958657928,2800958703380733460,3738003294574550557,2068243820603716431,13571279945798257841,7925867913453554444,1016055502996496885,11793303037751155547,13315396124615353251,17926790389902064079,13905353505298484276,6583019888069680027,12746798506119379383,13776441957207619001,11172878431727237304,17586156990711450571,1052672561159713984,148429839]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_119 : List (List Nat) := [[w183,w43,w3,w5,w12,w49,w325],[w223,w43,w3,w1,w59,w5,w12,w49],[w223,w43,w3,w1,w59,w5,w49],[w223,w183,w43,w3,w1,w5,w12,w49],[w223,w183,w43,w3,w1,w5,w49],[w3,w1,w5,w399,w12,w163,w49,w222],[w102,w3,w1,w5,w12,w163,w49,w222],[w183,w3,w103,w1,w5,w12,w163,w222],[w124,w3,w5,w12,w163,w49,w222],[w3,w103,w5,w399,w12,w163,w49,w222],[w102,w3,w103,w5,w12,w163,w49,w222],[w102,w3,w5,w12,w163,w49,w222],[w44,w3,w103,w5,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_119 : LevelN true stop_T 7 stop_d_7_119 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 510 [13308849573572086667,13372253518164921528,13021226936130853048,10589024533156521400,13382649378731166524,14323894206735104440,2480904429142867386,13682619515761178033,13975506226971106123,14073690564824463576,10214429937299278038,13672289738680938893,3633834097527320571,12779909235367599581,16551269426223760821,13658729321546173392,11249377914544470211,14469459556479110365,13633795526239513560,6049404926570904509,7092606174050955771,7923437795474333515,17085947036625214756,13967575258545018591,17428844593679557078,2286069457014168915,15842502128754036751,7922343927442821585,2098109103412875122,16272427804562099803,14992217204576876736,15122338641908400369,10912803507830504401,13022076235830374671,1220588608549497682,8887145199958487055,8255368423845210955,17394836123058934007,17564488846533472208,2158520804434463585,7412686876338494878,1035029222842836914,9287128871659382818,7412778811614050008,5074987468499429075,17828957768452344627,17995225085123718914,11599385417254393453,10714146151023930865,16069676210688424267,7923915179946081505,3055375234400160646,13382366826029868767,11084605483503629495,17946600824492481947,1105059074391682818,7925322554839634169,6196503246714265558,211721458873244571,18222090887310042847,9853048421748804354,8595979708923878144,3913523566216279216,12745270077151918259,13527047121545520601,14666899135126616500,12307339]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_120 : List (List Nat) := [[w3,w103,w164,w5,w12,w163,w49,w222],[w3,w103,w164,w5,w12,w49,w222],[w257,w3,w103,w5,w12,w163,w49,w222],[w183,w3,w103,w5,w12,w163,w222],[w3,w62,w5,w12,w163,w49,w222],[w109,w3,w164,w5,w12,w49,w222],[w3,w592,w5,w163,w49,w222],[w3,w1,w164,w5,w40,w49,w222],[w3,w1,w164,w40,w49,w222],[w3,w1,w5,w163,w515,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_120 : LevelN true stop_T 7 stop_d_7_120 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 414 [5437166138908603575,8565733248556168927,1621080490213039890,5442684038987435163,12810473315669809995,1853708167510718873,5147039058545869211,5505640097407152539,11597221263882004556,8565566407796680415,1051932319750217493,14179786513041802719,3922059816579504308,5034758561750134588,16604199422390595067,17433961147007432463,7922525394892987933,2157762662079896391,7274843497985101726,2480391708329239007,14670899713381818504,1575061537089368187,4608301248667147613,7922127171993082815,3357604706999931255,5617334539855141275,13482682654377740474,1161396217117147361,16583976014940371889,8616203085425128369,13310872319290605173,13059170442453562083,7261260967877006259,6125059449434911670,15409846588055270859,2178419147668217013,13912152839505591212,5617710922293183412,16144907013572388554,5524892777450122833,6749835212378295468,4274223795938391355,7413190957035375675,5476543823021477691,8884330597003521525,6143725227855707935,17849270768886287956,4290658839202520544,62111247]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_121 : List (List Nat) := [[w3,w1,w5,w171,w163,w49,w222],[w44,w3,w1,w5,w165,w49,w222],[w257,w3,w1,w164,w5,w12,w49,w222],[w3,w1,w410,w5,w12,w163,w49,w222],[w242,w3,w1,w5,w12,w163,w49,w222],[w3,w1,w164,w59,w12,w163,w49,w222],[w183,w3,w1,w164,w12,w163,w49,w222],[w3,w1,w164,w5,w12,w165,w49,w222],[w3,w1,w410,w5,w12,w49,w222],[w242,w3,w1,w5,w12,w49,w222],[w3,w1,w164,w59,w12,w49,w222],[w183,w3,w1,w164,w12,w49,w222],[w60,w3,w1,w164,w5,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_121 : LevelN true stop_T 7 stop_d_7_121 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 472 [12948102753975579366,13022072424547981064,4492819713544771767,16535945950395206523,6103882982251295666,1217503470515734031,6986124149520754001,17488234070986438576,10032719194706284384,4278687587097775957,6321250050529508235,5959838093287298507,3426423989349994811,13102232969031809919,4259836110868803063,14203275133534828939,14890272103126775252,14394028287159922163,15704888451585270260,10220758765042084696,2186932317525963231,7922904476507567041,17829172437609032487,17750215680821681996,2038912736206494048,607411254004042539,9718580851783425964,18170928472779895057,11203680126128389373,14392038526969077518,12501056312029482618,2210332478559640748,14017136689705179743,12881070879307777223,6319988560056914609,13899735499016947637,5618178755660536535,8974420601149881371,17431966003480202139,8951025144979987937,18387932280799427708,1052603227562631485,1016786270075984716,1031863903786691269,5497958437017660588,16108631626461065695,14525908461791003782,16234540612929212644,14921515825527309504,18229529281716679884,14534372598866480011,12415382434978592948,16090319873193585692,9718519429430632161,6074324100658283717,16597191091563088910,13237118232655951040,5502619311637077511,4272855272336940381,238767180]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_122 : List (List Nat) := [[w223,w3,w1,w164,w5,w49],[w257,w401,w1,w5,w12,w163,w49,w222],[w401,w1,w5,w12,w163,w49,w222],[w404,w3,w1,w5,w12,w163,w49,w222],[w3,w1,w5,w250,w12,w163,w49,w222],[w257,w3,w1,w59,w12,w163,w49,w222],[w257,w183,w3,w1,w12,w163,w49,w222],[w401,w1,w5,w12,w49,w222],[w223,w257,w3,w1,w5,w49],[w3,w67,w59,w5,w12,w163,w49,w222],[w71,w3,w59,w5,w12,w163,w49,w222],[w407,w3,w1,w5,w12,w163,w49,w222],[w183,w3,w1,w59,w5,w12,w163,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_122 : LevelN true stop_T 7 stop_d_7_122 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 410 [1567500455872927201,11991655801257634526,15051494662807091814,16122058011656916496,7926007396940305030,18364516909910572344,18252921004097951853,7112987583440394093,7074397455288659450,2457665440225515046,2910000631456958175,18383525268731471910,5721448061158004589,7388276112270761837,13970073024859040427,8873968848806262373,17566208797070292919,16069109387030903957,8553707826933279217,15299232368244013273,18290380934516438965,10204927566176694045,17428892683701449189,17564367362349357275,16093452687226757013,17428650132545592454,1968321195584643516,7079143210018398645,12817925197892166242,18066873044092997090,1567602619301362388,1808632949458534321,16980446422489996126,16273878178235070187,17358315184058323153,14831954527826868992,7667600907825716760,15925001845355969306,16087971353728102415,6770121969950307173,17923911863091728308,5441313673626253421,7543695263506144432,6736167313948243890,10871578741736157069,10050783051547269329,13113151564136972111,10871460999399654572,11072946]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_123 : List (List Nat) := [[w223,w3,w1,w59,w5,w163,w49],[w183,w3,w361,w5,w12,w163,w49,w222],[w183,w3,w362,w5,w12,w163,w49,w222],[w3,w362,w5,w12,w163,w49,w222],[w3,w1,w448,w5,w12,w163,w49,w222],[w3,w1,w448,w5,w12,w49,w222],[w223,w183,w3,w1,w5,w163,w49],[w183,w3,w1,w5,w12,w165,w163,w222],[w183,w3,w1,w5,w12,w165,w222],[w3,w1,w5,w227,w163,w49,w222],[w3,w1,w105,w5,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_123 : LevelN true stop_T 7 stop_d_7_123 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 485 [17559765745172188557,11212620626656050144,10189630060109860237,11248242377057078779,10213352839785766385,15984783424381683423,16108739375120906440,9941917032622445702,15399422113523649355,18136324641487113080,5448033906869418349,2110338789656682283,12878253276678715772,5616309655102339250,6444073527982115755,16110203672520464095,8897268086098243042,9088114099848982759,13771897649101233501,9042651871054508722,15534849490746736447,14184252911428509169,1165860965467420615,14391136008548112479,7923476282014660531,14704303292228246937,6849636573083605964,3156122066946768377,10037481831726263163,14390439092405450847,8943054487179497076,12491960949461069132,18383115198134173260,12948082870367739677,16411631273617970104,15119104815667593680,1013830817683724247,5425581281532876511,6125165225218002959,10171782156433432045,5618415483072888093,13020420569632153019,1105754594112295380,12868719254874157520,13517237403651901940,4328774606374941141,6989435848747108703,17428744679286675167,6324378478189200993,13898527003458914245,14271732336252934087,17565363130794623939,6987276306337894240,15379543511854990863,16583580373669735921,17434473087781172403,6124984075172662128,4491413412319114572,6736113163064527739,12746665674703461707,5431986763175605427,43787602099649382,4286102257935470597,5439043630257765243,13021229994977475403,227]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_124 : List (List Nat) := [[w3,w1,w446,w5,w163,w49],[w223,w3,w1,w5,w165,w49],[w3,w1,w5,w12,w163,w267,w49,w222],[w280,w3,w1,w5,w12,w163,w49,w222],[w280,w3,w1,w5,w12,w49,w222],[w3,w1,w593,w5,w12,w49,w222],[w3,w1,w5,w399,w163,w49,w222],[w102,w3,w1,w5,w163,w49,w222],[w183,w3,w103,w1,w5,w163,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_124 : LevelN true stop_T 7 stop_d_7_124 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 432 [2209875690393940449,1233611964305775281,16216913731138982169,4290506831770476753,11176161729484389691,10033484617645338910,16238879711477962177,12589437182388606931,12278584337845906282,12757877177440558577,3398086851504966933,16122004406144270264,6599708376786662588,17835908040053821198,8887768860885751568,5891469935123197429,8729767713756278799,8886927161474897275,10446246529700794205,215345921149767596,13898894333395657183,14612705012434973114,6173340098693809489,12491961361777929644,13902546935303961772,1057391102596868538,17307281623018679420,5503663610139172816,1606753064379427867,10452455674997189435,8943054487180114773,6545355067727129915,1013561833500953285,2193860715102659131,12819233519955077019,5428260987089916153,11195240019534329017,9067982323663461725,11172991841759507069,13382887151070406551,13103143649168438452,2489098780385072601,1089440896094155239,13308393879919890681,9049698742358309305,11173035641007999883,12745621920378755467,16840018702740212152,1052501108791374788,7799279745737899068,10447932]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_125 : List (List Nat) := [[w257,w3,w1,w164,w5,w49,w222],[w3,w1,w410,w5,w163,w49,w222],[w242,w3,w1,w5,w163,w49,w222],[w3,w1,w164,w59,w163,w49,w222],[w183,w3,w1,w164,w163,w49,w222],[w3,w1,w164,w5,w165,w49,w222],[w241,w3,w1,w164,w5,w49],[w257,w401,w1,w5,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_125 : LevelN true stop_T 7 stop_d_7_125 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 386 [11177530371569819528,2242256845997964117,11074608337269601903,13310865756200916286,10199399035786964505,11208631108549195661,16562471108649192750,17431413159477361072,2765926559109552749,6391933296184301751,6740617175549826364,14186210443126344462,12952608387099048112,14462116037987449273,7389152627980882147,11212711336340065677,5429570505706150809,11190161895522359733,12761434126954849566,10032452005682264249,16767158197630504206,12745621920877480785,10055161714245166024,10059804874906483772,11212638827629460494,16413571927985064764,9828696667416555984,11002550674512176779,10037240400945304958,17920352381737585547,7922932044951153261,12024362607019395914,1567602950166748696,9808444033147978107,17899141554231611078,1051503555045108813,1904444363926661499,3057379920386682093,18361756142304883215,2518059645963491949,2301885484068970342,13771759904204222967,18077728246398086650,1110259488667934708,11594592139243155966,60392384223]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_126 : List (List Nat) := [[w401,w1,w5,w163,w49,w222],[w404,w3,w1,w5,w163,w49,w222],[w3,w1,w5,w250,w163,w49,w222],[w257,w3,w1,w59,w163,w49,w222],[w257,w183,w3,w1,w163,w49,w222],[w241,w257,w3,w1,w5,w49],[w407,w3,w1,w5,w163,w49,w222],[w183,w3,w1,w59,w5,w163,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_126 : LevelN true stop_T 7 stop_d_7_126 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 416 [12024397864677303522,12024478937018568235,2265863803834500704,5083069651906067135,7901248478455039560,1036886134018337451,9160056089552760607,10228229700863390199,17849945788212125051,16767714841372540128,10081991601181410369,17930674420127429259,10223437136435404768,10039849147152832407,6096619953752842123,6741179718931090757,4939684457633156878,12747677062922182285,1121675649973549272,7413198579100662206,16519740929308417551,4963231878297362240,12747676998766108301,17568295015375276888,17434758790419024881,13771742213374418717,12745621862201472344,5252260139316081608,10023726281002304572,1710789375615680907,13033767601450979676,7984539540538867993,16850901870538782956,6429554744126584753,17780281604958994190,9361288650555354339,10982141786604333158,823578462375880159,15139815511082401343,13221296861405449832,16210941414415643988,1115587989089385339,17359368922076346581,5312234166586084832,16211192559658136731,16072940104176209220,13310583212808721078,15053485957493405881,11237887688738191544,11232246038888406830,7795781505564745486,44040439707359]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_127 : List (List Nat) := [[w241,w3,w1,w59,w5,w163,w49],[w183,w3,w361,w5,w163,w49,w222],[w183,w3,w362,w5,w163,w49,w222],[w3,w362,w5,w163,w49,w222],[w3,w1,w448,w5,w163,w49,w222],[w183,w3,w1,w5,w165,w163,w222],[w241,w183,w3,w1,w5,w163,w49],[w3,w1,w410,w5,w165,w163,w49,w222],[w3,w1,w5,w165,w163,w267,w49,w222],[w3,w1,w5,w163,w267,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_127 : LevelN true stop_T 7 stop_d_7_127 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 471 [17561173120055741837,11212620970258676704,7554380995074782799,17986420099698859661,17929409689306352221,15005806548935842413,2374456618750012920,10161238794425524109,13177333822216255199,10054352746211735539,12747642789651068686,10055337007200999611,14107728936454556476,12953171341079001267,13308648050599904232,9042551545861540648,13031651199714639647,10084958921202716904,16767961104490546399,2237879565291318768,7924569218617956799,13177381836711496539,4588642348463650551,8698385434971422255,13247829921356356478,17643337188713806009,14535050370205187571,5581924451506550515,7089366739753729357,8698487436026264636,12952608404093253499,6463730571188852920,15409266063153084597,7922342896184375221,7922088190172433339,13380446879976197979,2178769212401038680,12818310763848771039,14464918649691663865,2098267568552439283,18117402755458840287,4277728453619039069,2133469531498946108,4367432148441726268,13454186799994630377,6038947628079903924,16121600185017390021,14186189236327732150,5425496603638350794,14106864885538044988,4282344588430861299,13177382923570478923,17566523197250324175,10203763047117438176,17370255310730675935,17433652821165574749,1223207559624042207,1102376909728368351,1108556270839872343,1124314407302467838,17947118815290552801,13233509819059605264,13771973571867578616,6103909111017044152,13068441104352756875,1222120058086446260,599340571997]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_128 : List (List Nat) := [[w280,w3,w1,w5,w165,w163,w49,w222],[w280,w3,w1,w5,w163,w49,w222],[w404,w3,w1,w5,w165,w163,w49,w222],[w241,w3,w1,w5,w165,w49],[w3,w1,w594,w5,w163,w49],[w223,w595,w3,w1,w5,w49],[w223,w3,w1,w5,w496,w49],[w517,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_128 : LevelN true stop_T 7 stop_d_7_128 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 431 [6273325925395099126,7924570240918286651,14330402327429614460,11172983941120159224,1104872415289775906,8906806813526825815,1124628172891708795,17994607433359079609,17359609712997022301,16793812627843095440,15055789443197686000,10059902446595864203,5172067452351394189,16221363797808832285,17848148059396062867,9011165953756593008,10288060380779287009,10990586729953029224,10930493011437397471,14330201598843084606,12424861579531283956,17633703510836889311,1217655723995908983,1291038735256468254,10453394289230733739,2166484110361172241,8897770489233083997,1852071323023260475,12949474136139308699,4279461666191268963,4308603212566233915,12685902263039507403,7832013513174739726,13764079105002254,15866716310217339110,5977736637969543216,915272744545536973,4268228527130360606,4268107099805539531,17743443673913965515,13171845747076544000,13599955766871642046,14684845014519602687,14632210355125603085,15925007356019912907,13095541638645461007,17573526350019542204,16312709524133506157,1129501248918006966,13127653259126758084,18189460469000686444,368241846]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_129 : List (List Nat) := [[w3,w103,w132,w5,w12,w49,w222],[w367,w3,w1,w5,w12,w49,w222],[w223,w3,w1,w132,w5,w49],[w3,w1,w518,w5,w12,w49,w222],[w223,w166,w3,w1,w5,w49],[w91,w3,w1,w5,w12,w49,w222],[w223,w3,w1,w5,w133,w49],[w13,w102,w3,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_129 : LevelN true stop_T 7 stop_d_7_129 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 452 [209173618045930279,1016911435726109879,11212556161606863819,6902625619753611615,12881077523520272321,6320551510621760369,17358505441708783541,16103883582307413269,6830577434996755652,2120620296986668204,4279461693943127755,12949481375729240891,12948900833620511923,12624641660600693692,13600508911112990735,16048291871502810302,7910252023051115627,62119112137119199,7925403833596689585,12748759146179637261,17130880915815644341,1955040277468802493,13198770360110376492,14662406999114788466,12419992831925099548,12410650277763177564,5493121804580139237,16408586925553040187,16960187745898806787,7922084610984400229,16635222121517897005,13606699097328229377,13598368508360704705,1582764702537437644,14676488314288909741,14117853956901993931,12958790576032315338,12948893719134410236,5421009294507843076,5420991844055726940,14798831928472189755,7403001579802684630,17027532543217159659,6772484347966375094,13091978735946346539,915551013599641820,13597447956649938635,17358859080591260892,16328688276468856578,11169098168446465904,12835310762647722845,214406660170035752,214124081989476126,125]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_130 : List (List Nat) := [[w13,w183,w3,w103,w5,w12,w222],[w223,w13,w3,w103,w5,w49],[w13,w3,w62,w5,w12,w49,w222],[w223,w13,w109,w3,w5,w49],[w223,w13,w3,w1,w59,w5,w49],[w223,w13,w183,w3,w1,w5,w49],[w13,w215,w3,w1,w5,w49],[w99,w3,w1,w5,w399,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_130 : LevelN true stop_T 7 stop_d_7_130 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 456 [1052465847921757387,10059752982713054991,12811360729390758144,11172975448422480312,4596870571452886910,13524796978019301830,1997839916225727771,217022366559744443,59872462805601739,13019921288770145180,14095226471448249788,12960247231235767744,14184590348564684596,16089990312655416825,10511504257290908321,38317986941890825,15832254646020768637,1997304309797477557,14658493244032987595,15064770822569726395,409841545673498128,1645748102833770587,18180454047813614017,1121957971710890723,1102135032987586034,15254271634165527740,14842733855807185136,15405650815839718219,13681335050258205533,15721488023904017357,13983481052293809676,17081626656674762009,13020486317309381451,2814185521966686452,5427388540441672461,13753066377801648956,4453438811639508316,67571506255482173,893415652220194285,13022656258784750925,1146779627588362484,17361058869300559583,1147769149479447985,16549899655914255538,6679090095907202400,4308553259777641230,4891032443292958,4531912562295526,15208428282845397404,8906731341382553854,3251350514242662671,8769044085016503822,16704397541626321726,13351848643887937969,15543564819974567865,2007]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_131 : List (List Nat) := [[w102,w99,w3,w1,w5,w49,w222],[w183,w99,w3,w103,w1,w5,w222],[w151,w99,w3,w5,w49,w222],[w183,w99,w3,w1,w59,w5,w222],[w3,w1,w204,w5,w12,w49,w222],[w183,w124,w3,w1,w5,w12,w222],[w303,w124,w3,w1,w5,w12,w49],[w223,w124,w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_131 : LevelN true stop_T 7 stop_d_7_131 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 429 [2776076815242432379,11068523297297917710,8889364161368914843,142348339345565967,12745909294784969999,11202581997481259560,1120142303929535246,11212146245396641757,12746252032412437323,7799227662257123577,7970046751295707964,8700803909721734219,10084165902713839086,10203904467946549474,10199519374088306045,11186418379284338879,11212630432815529853,1048632059215190925,5443527362170538877,13112706315032677259,16099442839521303364,11220149540394480256,11190223468173213470,1958066137536875339,14347091807519374363,2787976824023559282,14612711522631266738,14252444603957035234,14559565620717143498,13247021286676958892,13243352434330136054,14448083959177266374,2021689685121740983,18265752899817352220,7412710361969396604,4359757183613428211,13649831967839984539,6664338600149573405,15747551470624089546,13094897205242391970,13239108127502483134,12014092369706595251,11177561307600041658,13096724680254533866,16191350354431162307,795794199408444320,13814428737853567851,3842429257327144438,3681048042478070613,15868067610095641451,10334973263368537059,60281707130355]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_132 : List (List Nat) := [[w223,w124,w3,w1,w5,w49],[w3,w1,w5,w399,w12,w134,w49,w222],[w3,w1,w5,w399,w134,w49,w222],[w98,w3,w1,w5,w399,w49,w222],[w3,w1,w5,w399,w12,w49,w514],[w183,w3,w103,w1,w399,w12,w222],[w223,w3,w103,w1,w5,w399,w12,w49],[w223,w3,w103,w1,w5,w399,w49],[w3,w1,w5,w399,w12,w49,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_132 : LevelN true stop_T 7 stop_d_7_132 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 460 [4195731586097587658,12280065662110019818,13164819659544769371,1413406764458762166,13447998776989689267,4452551103890471478,10327594879658732090,8241865317895983859,3119669996589652743,15483337508249647029,2748900190696964350,699157020589303311,6987811905727230183,13019989351417478268,11190208446550743812,17358807077850898235,9034494324747632400,13381899897719957007,18405948891361671943,2193857815660822288,9182689423621613467,5425654045286890526,13102618065935776176,6989237990831151063,13212324486887903010,8628366883214023541,13242766430207178255,6563393631218356713,14252122356552675675,17370373803006686645,15053216066211931351,4908497291557980111,2192673480160763803,4498518676215208859,14332388460817868511,12794284535260802551,17996436460665602811,11247099945009605997,3392816562379744991,18007326024818871752,16112991034719312912,15693832743652281062,14466419832113061315,68919354931928536,15621231528940178588,1565499742855219652,5592588781163692379,6596672735032544333,16946676934464605198,6600903154499464479,15127845795729733047,10059765038697725215,13094632633555295899,6655365170318777237,2238567324674125659,1101]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_133 : List (List Nat) := [[w223,w3,w1,w5,w399,w12,w49],[w223,w3,w1,w5,w399,w49],[w102,w3,w1,w5,w12,w134,w49,w222],[w102,w3,w1,w5,w134,w49,w222],[w102,w98,w3,w1,w5,w49,w222],[w102,w3,w1,w5,w12,w49,w514],[w183,w102,w3,w103,w1,w12,w222],[w223,w102,w3,w103,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_133 : LevelN true stop_T 7 stop_d_7_133 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 468 [13627841892456520699,12949471489114360249,13816960369018598329,17361292862095277750,13389123368396251126,6627992412828163583,1223221046610171313,10088344296957385884,6896506429961534459,10094173911853629685,18103902320731151837,2238567324673756543,14969877264890575309,14105192394441556213,15267119009767480792,12957946500134010803,13741562939707162870,13387459738763253967,18130367230942862847,1085384397929815291,10150512801460762032,15925001845387935759,13679033022179946511,8884288470569255157,6877666185051129131,7925181815994724213,2934498690848972750,8104703510850889371,5425600626427251470,5448030892009914523,12819252664086969243,16275858836692492153,8978941240598443900,1152479473984005855,10051355956984376829,2859892380437712779,5447952465413259931,6736113576731974475,8083721704089410971,215344862637461262,16654980959679479055,11204001065101361904,11180139962224573851,8770579247621345004,11175079649645917617,6678094617048210267,17448650446529649836,8998719244231713376,14374788380656799502,15765635249616828855,10879868780306957044,12428980029689383092,14970222107344842364,7924017881955686351,2170157672885051326,2264731074232246171,16086697284282063771,13481233973819340022,4104713314237865852,1564068504806357980,11303592996228679727,87333760778287]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_134 : List (List Nat) := [[w223,w102,w3,w103,w1,w5,w49],[w102,w400,w1,w5,w12,w49,w222],[w102,w205,w1,w5,w12,w49,w222],[w205,w1,w5,w12,w49,w222],[w102,w3,w1,w5,w12,w49,w325],[w183,w102,w3,w1,w5,w12,w222],[w223,w102,w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_134 : LevelN true stop_T 7 stop_d_7_134 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 447 [10878952634568088497,14514992545399234460,14540376033604703993,14469433167794348272,12759277280211619769,2373649556544214229,13889323136556440593,15621238629815930589,5592516695319177668,2377014164025098767,800271220770394639,13459214635825761160,14902057926453280944,18170564138013478602,1079822395729276686,7922088727048854306,12442456272985103311,15059745645117961951,12415404877143865055,14328982935049216706,18436271005325392586,3246721957188355437,11992508439464180770,18234701203306836194,16077989143885360300,14178747657286972167,1968554065366114548,3127432517957826622,1129366644488039310,9079215946719099589,18243427522088578144,13188755422393201679,15638713883877568742,1093546138335097554,6582979396547353380,10930244780163692983,6583045056068541339,1090559796494249052,17359013843789460009,1052594330477858704,17307137297033702539,12397927153003990785,1057295107009430335,12414948360795447292,12465115452387542188,567188140820658612,17603105039583918522,16127528787031076989,4277483261266886151,17361306397633690460,10443873784848985858,12988433015180541999,12900524912806948342,11284994896391339510,17679959336896236989,16094557976279190786,17307281626207688534,1099509360836226861,3445518601733223677,13677701272025889216,567230297688292748,36865288073852157]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_135 : List (List Nat) := [[w223,w102,w3,w1,w5,w49],[w183,w3,w103,w1,w5,w12,w134,w222],[w223,w3,w103,w1,w5,w134,w49],[w3,w1,w5,w134,w49,w514],[w183,w3,w103,w1,w5,w134,w222],[w414,w3,w103,w1,w5,w134,w49],[w3,w1,w520,w5,w12,w49,w222],[w223,w3,w1,w5,w134,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_135 : LevelN true stop_T 7 stop_d_7_135 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 465 [13645010716211502269,1139684964367667003,17946729053727528701,15667913775180091773,3426268245728479435,13744976028902013912,16099049795025288158,13385187481615976711,15398739014090549701,1124793271709521339,15892232064785502461,5751370265306062013,14540955282576099779,3817015431450917320,14749347049591770301,2242218049785429975,17444656994890397455,5456988567670305149,267471168384777019,4025005012338588446,17996466839609161270,938083421691637101,97678070754876416,16107679045819237552,18078045326431425303,7922649103230758957,16671497271126095797,13527038562742990000,14177053310053015803,11190120830828903927,206969643419270221,13500767367326975159,13597694453404748619,8935278532956242868,4502697528738487164,17856463420624108699,8953576012287802454,2157481193951370108,9076658805330058015,4272714409830214753,2162772630389341115,3906832753877556155,7924576448726368310,26182330936695822,337771535655829660,7025043120797516303,16528986555901111297,16165591128319878337,8911513660402500528,6678184293457206444,14103797275752684716,13026406694729438410,12961424853870818499,15124131240021834163,16567430563965567927,15807054280535273136,60054572774412768,9943863200778679582,5824576336103951179,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_136 : List (List Nat) := [[w3,w1,w520,w5,w134,w49,w222],[w521,w3,w1,w5,w134,w49,w222],[w303,w3,w1,w5,w134,w49],[w414,w3,w1,w5,w134,w49],[w183,w98,w3,w103,w1,w5,w222],[w3,w103,w1,w5,w347,w12,w222],[w183,w3,w103,w1,w5,w12,w514],[w183,w3,w103,w1,w5,w12,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_136 : LevelN true stop_T 7 stop_d_7_136 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 419 [11170905352420676326,13242161068789260368,13381243091528697012,2185951828529319507,12950298334447787835,6985611278971514467,13241907505763407223,6985614843411390707,12698758989040532326,17559787034237406809,4268252409199825277,13382928202668419915,16410184979659404468,11636731562404983984,14671403341448039243,4299718954342656971,13453576692283976507,11212779909022804408,8884260090387602379,11185599639821437851,13020951125804403611,13381236693495669987,267913478780178915,8644356218545104414,15349707893630763494,6347787742551543381,9172508044722429742,13598554572311056727,8956335279912549388,14226868458989800267,6266413012309726967,16700671994387013484,13021226940492138928,5280488173670531305,1050670344972278939,10452450772457210308,1156884162197848078,13240890526147902494,863880221686220213,16103916854083214091,6582992153448673777,13168782260907740827,13879931697391842741,13373643262960273910,4367167889175066041,16550922926841174844,13022643966937655728,17994613578145249721,259513937042]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_137 : List (List Nat) := [[w523,w3,w1,w5,w12,w49,w222],[w571,w3,w103,w5,w12,w49,w222],[w223,w3,w103,w1,w5,w40,w49],[w3,w1,w104,w5,w12,w49,w222],[w3,w103,w1,w5,w12,w171,w222],[w223,w44,w3,w103,w1,w5,w49],[w183,w3,w103,w361,w5,w12,w222],[w183,w3,w362,w103,w5,w12,w222],[w223,w183,w3,w103,w1,w5,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_137 : LevelN true stop_T 7 stop_d_7_137 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 481 [2025242560605373211,13118835870488341291,13515797027817019319,780747564870577581,2179813392590779456,12746508000017047616,2025662198344378699,3110722096696170777,4632992224186666576,12743976670399299854,16157522811015117747,4903219004207053745,10089386479899075427,6127640207308156943,10088258319774053712,12703247242918215904,12880770315672521732,11176824011891946177,8565580451057616156,12877955976704757248,8897876098508371890,13478812558468170185,16168197246929644973,14561162150411185,16543908706453816371,10934901388638649488,1011545963455597312,13527421401125347259,1084588760601836336,3479958404108366034,414751119282341168,12682419795188796677,4402233232354291716,16122811694299665974,17442165039550230539,18265610658235324704,16699598641613864060,7812703984945513538,179565500645196876,13971428950265028381,14395703230061626564,1052472862376739265,9075952712261790828,2873105788206309170,13551858272527613430,17881506866021840832,11474207020291235593,16223212659778632112,9075052487559699952,10371100468794055506,3312730805960011257,6565494257903193407,17789023287227309915,18217931167641927156,15789555894582632278,15408748739768047345,9629577519345]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_138 : List (List Nat) := [[w223,w183,w3,w103,w1,w5],[w3,w500,w1,w5,w12,w49],[w3,w103,w391,w1,w5,w12,w49],[w3,w391,w1,w5,w12,w49],[w3,w103,w218,w5,w12,w49],[w3,w103,w391,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_138 : LevelN true stop_T 7 stop_d_7_138 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 446 [13879844928628780396,11708779173736214998,4326254821927591788,7785019322762209247,14758808182768757900,18217373927421639896,2094499140930905437,18217313067524403697,15195669433160637785,6772517624608244188,16078124202873293861,3196987425100265206,3218311589541022749,13446527729069640347,13602190629893328804,1567705237666842312,12470075588174699628,7825863395870707019,1424790110957060444,12762270146634029979,14534446104683047961,13386024957272241862,11739671195316567498,17998291513483284444,14174191382555295341,13385740136230403001,13382095452876399604,13962760746144480187,1268905391798598081,17744107469249014892,13526217113955983252,12761990522687636403,13453909852857428667,13923911425692833018,12483480828031753237,13933076474673118125,13524796858158791445,7790014678644628403,10733836229681607601,1025523238594112620,137393409240021868,10990690508569337352,14476503472531949932,980658921394892281,11074889200949261024,17501098036850924734,17964696825655545699,14989880479731192445,12739199950239017412,909949280320138171,14249637250973068508,5593028706840137958,17418531488464346268,18136575607726774697,15104031987529005954,15064794470666395412,731799537853986508]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_139 : List (List Nat) := [[w3,w391,w1,w5,w49],[w3,w103,w218,w5,w49],[w109,w526,w1,w5,w12,w49,w222],[w526,w1,w5,w12,w49,w222],[w303,w3,w1,w347,w12,w49],[w349,w3,w1,w5,w49,w222],[w223,w3,w1,w5,w347,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_139 : LevelN true stop_T 7 stop_d_7_139 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 329 [13675937946563984299,12352367265139310026,9075797516160317775,4299235313045158850,7922284845439360017,17782121520240368885,7824145531408738452,17678281775950432364,1260439408954093165,10733988104845457641,3102489426630748127,9835202446732002347,2892509584138848218,12253789094867428366,13046395055644744516,2585826918037068625,16335086272875979838,16116762557467663947,1014405236835462951,1346905150229635464,13032233280114404254,16334884801172791117,12769920713971441171,16334808280429642466,2163229502167862865,12890530622835269163,13177600864329360307,3103963053904015363,13524557728533976036,88870319776601547,12964722575290721044,15339133007558863678,1563131679774585655,18126086067621060955,993981624071556555,914454596764273677]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_140 : List (List Nat) := [[w223,w3,w1,w5,w347,w49],[w303,w3,w62,w1,w12,w49],[w223,w3,w62,w1,w5,w12,w49],[w223,w3,w62,w1,w5,w49],[w223,w3,w1,w5,w168,w49],[w481,w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_140 : LevelN true stop_T 7 stop_d_7_140 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 374 [16238878296028321249,11952873910085686720,12899292295020624435,5618463386953792174,2284980854553486221,14832290204113494363,17928231638905192696,1016054363147033344,10489194492523176328,5522517816816608993,12951434104102038084,14640668868998902716,6634233382958838753,1218526871035844033,16951182945978923806,6582876531616252131,13065035980994293985,16276560689147990236,18209144881255210755,6651272163950411603,12241225349258920161,11761746494043646778,1562997163633670707,13534927431979426139,14213287298397581557,16253937325165824984,6824471991582544210,11334982614213126926,5824594784821383910,16558418483299276123,15405511218009398450,2167006765732138320,1932292373574586652,13933030095214137553,11867526753921150485,1218905863176976346,14534437527634174333,1326864727004870]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_141 : List (List Nat) := [[w482,w3,w1,w5,w12,w49],[w151,w3,w5,w12,w49,w325],[w183,w3,w1,w59,w5,w12,w325],[w183,w3,w361,w5,w12,w49,w325],[w183,w3,w362,w5,w12,w49,w325],[w3,w362,w5,w12,w49,w325],[w3,w1,w5,w596,w12,w49],[w3,w1,w570,w5,w597,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_141 : LevelN true stop_T 7 stop_d_7_141 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 418 [1279334615919701009,1932573851167832894,16154445067256075713,16387592704407098163,7817627926813310224,13740736579355311468,13212169830463433598,8482348991906524791,6786695107487850254,11231304421824408383,12437732676763074429,17858983912293571549,17858132420504538547,6606036677432147392,17735064948658949211,12966401747264901032,13443046544421657499,14610988858111275493,2886234289554109946,916685620532447292,15616435752286076080,16108035094073619411,13094414604751650004,2932093779390358968,16104165937433951371,11212708731483108080,17955637572847569741,2201096169855524754,11194712046451788619,11204281876297505627,13220511332039408765,16095347401152182142,3348346689543875713,16072913550505900923,17356762115309419217,15687103722288568754,16412481740036998644,14755155583763272913,15331032431136654556,5497668025295614660,5569911829245488204,5453099719830883660,7812704714240134027,5434820470536686924,5425830863466875980,940491783493405709,7803414739188214861,2176983971011775340,10379035731569684960,14180369306267013600,8446357088358634]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_142 : List (List Nat) := [[w223,w598,w3,w1,w5,w49],[w223,w3,w592,w1,w5,w49],[w599,w1,w5,w12,w49,w222],[w3,w1,w483,w5,w12,w49,w222],[w3,w1,w446,w5,w40,w49],[w3,w1,w5,w600,w40,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_142 : LevelN true stop_T 7 stop_d_7_142 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 335 [13131154406524564934,13563467701983863731,14140102898687425532,1036110503294090059,13144721665598478059,7400230154261650277,18087303839922153142,4268114695321156413,16157514411860166080,12951424251461415861,220307911849739196,1032278062678631198,6559985507412004880,13970337570538522032,13050122071843590072,1794973525322990817,12974830931655045273,13393987995168783133,3207338858139599291,12810511468866783232,3132555807910179266,11059569423173531435,4632755803804516781,2214440474520715534,2178523115169717819,12947914053793828011,1419673175504894723,12987039565709385403,5493017894827408195,7286326248809176635,208711504370622949,71441935667957038,4270455038174629389,1988805]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_143 : List (List Nat) := [[w223,w3,w1,w5,w515,w49],[w223,w484,w3,w1,w5,w49],[w223,w601,w3,w1,w5,w49],[w3,w1,w114,w5,w12,w49,w222],[w223,w3,w116,w1,w5,w49],[w3,w602,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_143 : LevelN true stop_T 7 stop_d_7_143 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 377 [2163051305482533707,5425776845378046779,12949076306934053724,3725519552116929715,16962448210795673088,14288629454433840093,14830645805741574344,15984891154731155721,13813874661671679152,280266867344391636,4270455051053185854,16505944860216176869,4495120796423509248,13679085933257088908,6657362267476128948,232845105142577979,4304381023501433630,1036110503294090172,13144706413600093709,7399667076264516453,15001543342324869934,3178182460732276668,8943121167835233280,1218641576168692149,12746602793015620793,13478812005155977148,13105758295385943469,16166800832744602427,14644384391075988930,3475594995119672123,7142162220496654000,58562546469028707,409927663525626113,3527179567399738382,15122915909441808877,10584900118914342511,14180359568534101070,16235861837411456970,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_144 : List (List Nat) := [[w3,w603,w5,w12,w49,w222],[w223,w170,w3,w1,w5,w49],[w223,w44,w3,w1,w5,w171,w49],[w3,w1,w59,w5,w12,w171,w222],[w223,w3,w1,w5,w171,w49],[w223,w44,w3,w1,w59,w5,w49],[w223,w44,w183,w3,w1,w5,w49],[w44,w485,w3,w1,w5,w49],[w3,w1,w59,w5,w12,w328,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_144 : LevelN true stop_T 7 stop_d_7_144 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 421 [4259950478724326375,8486854201968932411,2178471925048417879,13059941200141040556,4268853773273849683,1217491335853958494,2163169647217934565,5457621685704913638,12947852999064783947,6221248874113380563,5408354437142630480,459618812399870181,6178303149779651902,11189984715608147116,2037123349243185934,4740817183441705685,14323631784609101300,4268114695345915588,12949172417287282763,12948893210053424580,15420381971040416692,7768123758771342444,5620087114423918262,13902023771930539550,14776482919402491144,957875354348623839,17925937030166960971,1033803229320393597,2373977073204059613,13020945372460366605,18147496440117574612,13093386176366892320,13536646977518088405,14320659006246080741,5425439800004742248,17298252824844303293,15357269485400296704,18103694226122035710,6596730343663672813,1081140967752043611,5618468940898677938,15329084084689042222,1031392874440217787,136146915058585101,3342198818933181758,71448327667049695,12397281658500288477,13046782075778436949,14323053441495301619,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_145 : List (List Nat) := [[w3,w1,w59,w5,w328,w49,w222],[w223,w333,w3,w1,w59,w5,w12,w49],[w223,w333,w3,w1,w59,w5,w49],[w223,w604,w3,w1,w5,w12,w49],[w223,w604,w3,w1,w5,w49],[w3,w1,w59,w5,w12,w527,w49,w222],[w3,w1,w59,w5,w527,w49,w222],[w223,w3,w67,w1,w59,w5,w12,w49],[w223,w3,w67,w1,w59,w5,w49],[w530,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_145 : LevelN true stop_T 7 stop_d_7_145 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 466 [1993998880422493692,15055471774949624518,7169151068316643279,5833303171537869723,14199686537599036539,17431964981371583178,14323355807195624317,7823735480834639047,6016233766868698123,15913820489449687997,11780843572257609926,18146915871928868797,4939441367925378451,13658782005490173035,14194180400269218319,14834783338849106877,14469465114081612504,16122800817387913416,14105207743524362443,14317190290714513349,12731872765259990717,15401957463368470758,15471363171137147090,13674820477853806800,7722854185430079686,15955528955523337246,10118987402220105100,4264166037817875501,7772102910414842669,15090272819254865294,3308856390585182994,3268324062654065643,7722947044080118619,3282116071266135516,926910895541283691,18148905666953940108,1104979490460392925,4026002429307083470,7089312791715347964,11190208153617628284,16519461585320556511,18069488211502960448,14610719230967812064,5178977889545218759,14395691083357406912,17600709318633881087,15940454920204963219,15136489000516056251,15654236730927339723,14071461564946183884,18162825080149035990,4939530840684053629,918116380157232268,13681334838747794572,16108458002458857917,15694434304087608421,13658499738095895019,16263935676401182653,8555404716677143363,7733944941930341406,3275381327578783502,996]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_146 : List (List Nat) := [[w3,w1,w5,w605,w49,w222],[w223,w151,w3,w1,w5,w12,w49],[w223,w151,w3,w1,w5,w49],[w405,w1,w59,w5,w12,w49,w222],[w3,w1,w59,w5,w12,w157,w49,w222],[w3,w1,w59,w5,w157,w49,w222],[w71,w3,w59,w5,w12,w49,w222,w325],[w71,w3,w1,w59,w5,w186,w12,w49],[w223,w71,w3,w1,w59,w5,w12,w49],[w223,w71,w3,w1,w59,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_146 : LevelN true stop_T 7 stop_d_7_146 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 451 [4268073533191373287,8609490987627111350,14187885022588859771,14142343948634801493,17561164173230588853,14541507225771310219,13386585150127262409,11285005258456678638,6168819940374286683,6583026860208969037,891481825280330892,5588013365127404764,10150423670713765276,6651127109220469981,14252142706810436508,9308369580364977609,10109770395186629773,5588085181275495901,930923423647665259,15693290805452041116,14183451308112860596,14184313344149011929,13891565040827683008,15986024787688345048,14538989424438987204,9347447379316301272,14492847242343335963,11238853789423944346,13459792235864776462,1016348656167333900,16077477371233156012,5179013902846450247,15041960941254395852,4258073581632969919,5506877481291696095,13379085070593148588,14535859587730064537,12428751076244372170,14101820195809803132,16099248806430427082,14394846671295398231,17897156793793388023,13093877502672893053,16106594053758503685,12850986047889529415,15932951389384506869,17635441703802410719,1653186169764853117,5178940920544577503,13964974027487624158,13658692864032055544,16779241007668811743,1446864606248943857,15842486393100942779,11294392201121136120,17540949678017723837,2148706908578038717,10141293885055098252,48573]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_147 : List (List Nat) := [[w223,w3,w1,w5,w68,w49],[w3,w602,w59,w5,w12,w49,w222],[w3,w603,w59,w5,w12,w49,w222],[w223,w170,w3,w1,w59,w5,w49],[w223,w183,w3,w1,w59,w5,w12],[w223,w183,w3,w1,w59,w5],[w3,w1,w218,w59,w5,w12,w49],[w3,w1,w218,w59,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_147 : LevelN true stop_T 7 stop_d_7_147 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 471 [12410581383770422843,4878589422342577723,1035464410247847995,3337257346906244843,960873164390604289,15352024311620389853,14397972579458139472,14324184296659271919,14676121068838243014,8983620301895806155,18301639653961047724,508621421706764898,1057390902496893703,2158270728091328341,13771634362011069648,15654247174199086072,4950656333747527932,15626326169001644980,13622908443312201979,14467405247707340684,15621813604985867224,12736097028553356475,4951133123127931069,1106578932546383020,1079523738954825648,13859228883036797791,13501546434165454328,70894155544122805,7782491528080920509,17780915978296425277,2886234267952556045,14687483366333382879,68627185361748214,1034696521119960893,13636331490371328941,17298112030181244411,14834244013896056064,16554053618189982680,14901778607340765424,10516164681457008333,16112872781174624141,11245375884030243399,17930162792317240799,18162899632517778880,12448223443742706112,10185835866628034476,7812650361698974735,148338356148818447,17565542537136804336,7824152364742291232,3417225591409598316,16779303412318664927,15982166686297800946,13905105808867262152,1039417789003516239,15372438388363349007,1124791156099256216,13905105808855490044,17009969814419340303,10179473246589851856,15857104988071248121,17081709791328125176,1039369401583163359,106422253]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_148 : List (List Nat) := [[w223,w606,w3,w1,w5,w12,w49],[w223,w606,w3,w1,w5,w49],[w183,w408,w1,w5,w12,w49,w222],[w183,w3,w361,w5,w12,w49,w222,w325],[w371,w183,w3,w1,w5,w12,w49,w222],[w183,w3,w1,w361,w5,w186,w12,w49],[w223,w183,w3,w1,w361,w5,w12,w49],[w223,w183,w3,w1,w361,w5,w49],[w408,w1,w5,w12,w49,w222],[w183,w3,w1,w5,w12,w372,w49,w222],[w183,w3,w1,w5,w372,w49,w222],[w223,w183,w3,w362,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_148 : LevelN true stop_T 7 stop_d_7_148 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 475 [4277534935282826076,18229563298927217515,11245785597430410541,7713836227628850155,6587373231245962581,7722947663602907995,2120627107627137901,10118812087048039692,6659481806291455341,1038973678989949741,7722947044080249660,7776359331419836779,7740330873708031323,18116624483889130843,7723105373752355629,935459190429396331,18094632196741348669,2995486973541350205,15842535234651295451,14978933653243801825,10087497453645942263,17921177346932709087,15851842599515813245,2131748476300025819,13479761317587474399,13712884546630789931,15120191120571647711,863982479029552065,18222935437225581420,14182117781077483901,14836228527790881972,17705003736537591283,15788410956605494381,12685718493193849916,5618573815942839804,17425746543510363630,13480877077067183485,15474879471233915825,2089936116476139201,13385225522331521019,4442095085300531439,16492054420848983325,16108281981899493855,15120191158893007143,6582887557890963649,5887750744635800349,10272832331458297371,2140353160426686865,18138776369126039995,13025750106975786481,2485407503892217027,8995234353501907788,9038732313574005532,14103507894144016253,5533863168011530468,13311739744087045343,11237031688195914164,14868598554208607101,14321561024341573108,1620730393760618454,17148576653885562732,6867417839775247867,386734243618217803,23219481565650779]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_149 : List (List Nat) := [[w223,w183,w3,w362,w1,w5,w49],[w3,w1,w5,w372,w49,w222],[w223,w3,w362,w1,w5,w12,w49],[w223,w3,w362,w1,w5,w49],[w223,w183,w3,w1,w5,w487,w49],[w223,w3,w1,w5,w487,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_149 : LevelN true stop_T 7 stop_d_7_149 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 395 [14124097654730124573,15475326956030930422,7484767352060303054,15118797055978296260,2089936144712077073,18103902320731102971,71986915869428750,10138150136367263759,17925933697013536223,14350684533013090048,5901437865697458376,1025522963591865886,12818790967024268263,6033048767388301273,15254735771124718670,15856852960495592375,4277465666046147420,11284989865345675743,7776427122684173211,3312730802724052203,14213320969822145647,13893838846083930569,13384927726282265945,16112838903460918709,4548244530522882033,10111706728614273269,2107735142222348172,16112819109574335500,15255052900394190439,14368698998333503940,2373924433556724169,12738067433439202333,13891850986396758222,13889612256637148608,11284979789218234845,5555688995808723277,16109266308081360028,14538984957673454020,18126139180382274777,18362618219565103947,18157219550912843601,18126138634020842752,13327522993899699005,13316811903115124671,14177248887466603956,4268853773386233272,2189277314327754014,18342992967047755109,1361500088805269325,14246307658017362400,15352020298013914296,1360]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_150 : List (List Nat) := [[w488,w3,w1,w5,w12,w49],[w183,w3,w1,w218,w5,w12,w49],[w183,w3,w1,w218,w5,w49],[w223,w607,w3,w1,w5,w49],[w608,w1,w5,w12,w49,w222],[w3,w609,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_150 : LevelN true stop_T 7 stop_d_7_150 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 381 [13334660607847971643,4277309394208373651,4268195417225538875,2209893831658978140,16090424320928230203,12820535286375566068,16409910632192389859,13025453313116914882,10649258086893863395,4347801001934708494,17782116523817625932,17296935290497994160,4360880096954617169,14106715691244260156,14322506520722380019,1025777537213357558,4364689498605108299,6582921990775811086,2025560024379231804,6160355911143585055,3417225316555902828,13899180215378174921,7484767711152817097,10649058446743042500,17750902665546316860,7840571209457482884,15411102482525207660,14324586881012196292,18362235364225639366,6658230440495441277,4268116894386903867,13021229999187014582,13020104111535928499,12746893457132245936,13140202788116696676,3595644083772984677,6404595740864163888,497997521715574043,2182871449882663145,13393987995168776433,9561152466107679156,8906197756076960641,2025576926131457616,12514835896039746891,10456958907122822297,3319186022646631168,75]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_151 : List (List Nat) := [[w223,w3,w142,w1,w5,w49],[w535,w1,w5,w12,w49,w222],[w3,w536,w5,w12,w49,w222],[w489,w3,w5,w12,w49,w222],[w223,w3,w1,w5,w227,w49],[w537,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_151 : LevelN true stop_T 7 stop_d_7_151 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 321 [6558859792966988723,13033517401870435760,13020949631582057651,16207098324655473411,64517376484718129,409841919950118987,16479199125024329819,1968549889708253617,7070136010763657653,12817890013520077410,17430256892331838946,2441709554728601213,16653796017952793056,289565369953973706,4654045742811335499,11050934711629244734,5617260037092325724,2165636276509926623,13131154333076881668,4272591388769825715,5430298041485314875,6578451991214381883,4422538387168443211,9691171038724227318,5470549646750564022,13135675678082943995,16090125939648696244,5410143686148295015,13020140601413534896,1970291511597053109,2751175874676253109,16480470601577492006,5425540909721428211,424665091073500342]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_152 : List (List Nat) := [[w223,w3,w1,w105,w5,w49],[w60,w3,w1,w446,w5,w49],[w3,w610,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_152 : LevelN true stop_T 7 stop_d_7_152 := levelStep_fast (nl := 1358) (nx := stop_x_6) (decHints stop_P 193 [2163051305482533707,4277376601305140027,5420991770772851547,13135675613899344699,11997014047938491582,5432665746648587958,851472544937600182,957875083765133452,4488696070910204747,4256940940757524027,4277027919214893838,2214379091287297038,14984847378730393147,4268009142165878470,12745428523523697584,14178373627966243043,10994070104400250566,2199102686811645982,2161956650918435993,12401976713027521964,14117313548322978537,31476740]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)))) ++ (((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ (stop_d_7_12 ++ stop_d_7_13))) ++ ((stop_d_7_14 ++ stop_d_7_15) ++ (stop_d_7_16 ++ (stop_d_7_17 ++ stop_d_7_18))))) ++ ((((stop_d_7_19 ++ stop_d_7_20) ++ (stop_d_7_21 ++ stop_d_7_22)) ++ ((stop_d_7_23 ++ stop_d_7_24) ++ (stop_d_7_25 ++ (stop_d_7_26 ++ stop_d_7_27)))) ++ (((stop_d_7_28 ++ stop_d_7_29) ++ (stop_d_7_30 ++ (stop_d_7_31 ++ stop_d_7_32))) ++ ((stop_d_7_33 ++ stop_d_7_34) ++ (stop_d_7_35 ++ (stop_d_7_36 ++ stop_d_7_37)))))) ++ (((((stop_d_7_38 ++ stop_d_7_39) ++ (stop_d_7_40 ++ stop_d_7_41)) ++ ((stop_d_7_42 ++ stop_d_7_43) ++ (stop_d_7_44 ++ (stop_d_7_45 ++ stop_d_7_46)))) ++ (((stop_d_7_47 ++ stop_d_7_48) ++ (stop_d_7_49 ++ (stop_d_7_50 ++ stop_d_7_51))) ++ ((stop_d_7_52 ++ stop_d_7_53) ++ (stop_d_7_54 ++ (stop_d_7_55 ++ stop_d_7_56))))) ++ ((((stop_d_7_57 ++ stop_d_7_58) ++ (stop_d_7_59 ++ stop_d_7_60)) ++ ((stop_d_7_61 ++ stop_d_7_62) ++ (stop_d_7_63 ++ (stop_d_7_64 ++ stop_d_7_65)))) ++ (((stop_d_7_66 ++ stop_d_7_67) ++ (stop_d_7_68 ++ (stop_d_7_69 ++ stop_d_7_70))) ++ ((stop_d_7_71 ++ stop_d_7_72) ++ (stop_d_7_73 ++ (stop_d_7_74 ++ stop_d_7_75))))))) ++ ((((((stop_d_7_76 ++ stop_d_7_77) ++ (stop_d_7_78 ++ stop_d_7_79)) ++ ((stop_d_7_80 ++ stop_d_7_81) ++ (stop_d_7_82 ++ (stop_d_7_83 ++ stop_d_7_84)))) ++ (((stop_d_7_85 ++ stop_d_7_86) ++ (stop_d_7_87 ++ (stop_d_7_88 ++ stop_d_7_89))) ++ ((stop_d_7_90 ++ stop_d_7_91) ++ (stop_d_7_92 ++ (stop_d_7_93 ++ stop_d_7_94))))) ++ ((((stop_d_7_95 ++ stop_d_7_96) ++ (stop_d_7_97 ++ stop_d_7_98)) ++ ((stop_d_7_99 ++ stop_d_7_100) ++ (stop_d_7_101 ++ (stop_d_7_102 ++ stop_d_7_103)))) ++ (((stop_d_7_104 ++ stop_d_7_105) ++ (stop_d_7_106 ++ (stop_d_7_107 ++ stop_d_7_108))) ++ ((stop_d_7_109 ++ stop_d_7_110) ++ (stop_d_7_111 ++ (stop_d_7_112 ++ stop_d_7_113)))))) ++ (((((stop_d_7_114 ++ stop_d_7_115) ++ (stop_d_7_116 ++ stop_d_7_117)) ++ ((stop_d_7_118 ++ stop_d_7_119) ++ (stop_d_7_120 ++ (stop_d_7_121 ++ stop_d_7_122)))) ++ (((stop_d_7_123 ++ stop_d_7_124) ++ (stop_d_7_125 ++ (stop_d_7_126 ++ stop_d_7_127))) ++ ((stop_d_7_128 ++ stop_d_7_129) ++ (stop_d_7_130 ++ (stop_d_7_131 ++ stop_d_7_132))))) ++ ((((stop_d_7_133 ++ stop_d_7_134) ++ (stop_d_7_135 ++ (stop_d_7_136 ++ stop_d_7_137))) ++ ((stop_d_7_138 ++ stop_d_7_139) ++ (stop_d_7_140 ++ (stop_d_7_141 ++ stop_d_7_142)))) ++ (((stop_d_7_143 ++ stop_d_7_144) ++ (stop_d_7_145 ++ (stop_d_7_146 ++ stop_d_7_147))) ++ ((stop_d_7_148 ++ stop_d_7_149) ++ (stop_d_7_150 ++ (stop_d_7_151 ++ stop_d_7_152))))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 (LevelN_append stop_l_7_12 stop_l_7_13))) (LevelN_append (LevelN_append stop_l_7_14 stop_l_7_15) (LevelN_append stop_l_7_16 (LevelN_append stop_l_7_17 stop_l_7_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_19 stop_l_7_20) (LevelN_append stop_l_7_21 stop_l_7_22)) (LevelN_append (LevelN_append stop_l_7_23 stop_l_7_24) (LevelN_append stop_l_7_25 (LevelN_append stop_l_7_26 stop_l_7_27)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_28 stop_l_7_29) (LevelN_append stop_l_7_30 (LevelN_append stop_l_7_31 stop_l_7_32))) (LevelN_append (LevelN_append stop_l_7_33 stop_l_7_34) (LevelN_append stop_l_7_35 (LevelN_append stop_l_7_36 stop_l_7_37)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_38 stop_l_7_39) (LevelN_append stop_l_7_40 stop_l_7_41)) (LevelN_append (LevelN_append stop_l_7_42 stop_l_7_43) (LevelN_append stop_l_7_44 (LevelN_append stop_l_7_45 stop_l_7_46)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_47 stop_l_7_48) (LevelN_append stop_l_7_49 (LevelN_append stop_l_7_50 stop_l_7_51))) (LevelN_append (LevelN_append stop_l_7_52 stop_l_7_53) (LevelN_append stop_l_7_54 (LevelN_append stop_l_7_55 stop_l_7_56))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_57 stop_l_7_58) (LevelN_append stop_l_7_59 stop_l_7_60)) (LevelN_append (LevelN_append stop_l_7_61 stop_l_7_62) (LevelN_append stop_l_7_63 (LevelN_append stop_l_7_64 stop_l_7_65)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_66 stop_l_7_67) (LevelN_append stop_l_7_68 (LevelN_append stop_l_7_69 stop_l_7_70))) (LevelN_append (LevelN_append stop_l_7_71 stop_l_7_72) (LevelN_append stop_l_7_73 (LevelN_append stop_l_7_74 stop_l_7_75))))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_76 stop_l_7_77) (LevelN_append stop_l_7_78 stop_l_7_79)) (LevelN_append (LevelN_append stop_l_7_80 stop_l_7_81) (LevelN_append stop_l_7_82 (LevelN_append stop_l_7_83 stop_l_7_84)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_85 stop_l_7_86) (LevelN_append stop_l_7_87 (LevelN_append stop_l_7_88 stop_l_7_89))) (LevelN_append (LevelN_append stop_l_7_90 stop_l_7_91) (LevelN_append stop_l_7_92 (LevelN_append stop_l_7_93 stop_l_7_94))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_95 stop_l_7_96) (LevelN_append stop_l_7_97 stop_l_7_98)) (LevelN_append (LevelN_append stop_l_7_99 stop_l_7_100) (LevelN_append stop_l_7_101 (LevelN_append stop_l_7_102 stop_l_7_103)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_104 stop_l_7_105) (LevelN_append stop_l_7_106 (LevelN_append stop_l_7_107 stop_l_7_108))) (LevelN_append (LevelN_append stop_l_7_109 stop_l_7_110) (LevelN_append stop_l_7_111 (LevelN_append stop_l_7_112 stop_l_7_113)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_114 stop_l_7_115) (LevelN_append stop_l_7_116 stop_l_7_117)) (LevelN_append (LevelN_append stop_l_7_118 stop_l_7_119) (LevelN_append stop_l_7_120 (LevelN_append stop_l_7_121 stop_l_7_122)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_123 stop_l_7_124) (LevelN_append stop_l_7_125 (LevelN_append stop_l_7_126 stop_l_7_127))) (LevelN_append (LevelN_append stop_l_7_128 stop_l_7_129) (LevelN_append stop_l_7_130 (LevelN_append stop_l_7_131 stop_l_7_132))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_133 stop_l_7_134) (LevelN_append stop_l_7_135 (LevelN_append stop_l_7_136 stop_l_7_137))) (LevelN_append (LevelN_append stop_l_7_138 stop_l_7_139) (LevelN_append stop_l_7_140 (LevelN_append stop_l_7_141 stop_l_7_142)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_143 stop_l_7_144) (LevelN_append stop_l_7_145 (LevelN_append stop_l_7_146 stop_l_7_147))) (LevelN_append (LevelN_append stop_l_7_148 stop_l_7_149) (LevelN_append stop_l_7_150 (LevelN_append stop_l_7_151 stop_l_7_152))))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1127 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w7,w6,w1,w5,w12,w49,w222],[w21,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w22,w12,w49,w222],[w23,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 344 [8006022510274219564,13740640097450254780,1021221912092283313,13742855690251633383,16686654169518116478,8617495710261307280,17004918733440681963,4472332944306921915,8194154105965505515,12819419328256112686,8980021281983199159,15769202119369586605,17501468978300272250,6120640062433401684,8554841719708261915,13460620253928860702,15275607045806148301,11718271905434643767,2845480738511204815,14029191000949438235,13272592444026839730,13295110442188911681,1020958304468085618,8392606925714959148,12686607957550491764,14029886547173630647,14031768184012522161,2182788647563211445,17416179194693067747,12877957246783007523,16336728147950145362,3147219280052007360,12478114867424549931,13668901721616803757,13467801566121248225,1005096447230287478,4486562671746524100]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w24,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w12,w206,w49,w222],[w3,w1,w5,w206,w49,w222],[w543,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 424 [1982061883830049563,3204736337382883551,2199929632574898407,2512966778448518172,6655344280394717320,9807462816200948440,9447294295079852827,16725111293033504539,1046954389858197936,9846855085526059063,14617467075058941363,3360717206126767546,17417216047537194828,3193533064317458153,1976973700492055237,8134540737375837030,6302039392241132255,8104145257068047472,16508495290449322096,1032087247659538930,18181277733130907435,17658178432174588717,1005342739374597401,14198425644323431813,6150891086952078417,1025593332485938268,4175321059370840071,7040965639164285366,15778189470492680632,506508755166789744,17568407284410187783,16085535140656170253,6357772434934769744,12748066934802103132,8265203846310333939,13900225522982319915,14374038119118216305,12963521012952757701,7125173881842393521,16646121289206664731,18274338439074801418,5328804979284844091,978041680821]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w190,w3,w1,w5,w12,w49,w222],[w545,w3,w1,w5,w12,w49,w222],[w4,w6,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 338 [3312163822598822775,2196405178099808163,6655325936280894331,1953223560773727687,6871960687130819935,17502991581701005757,5652216438089377688,827625437104564075,11181843236400446863,17497341121220418474,301171743884785677,12734681728731362003,14035480522492969392,14419412249551679922,9419325961968732273,1042504528340682191,12504346095012842200,13261723730394003373,806628166113914097,1953167494853106459,12734521135877699595,9471325620727426928,1046946963744929656,12087855703140829351,4225751986952333963,16077317454012919994,13970650720775552576,13389023687281324258,3178392463690805694,16857221563346197262,2011960511782040479,3327105555186313998,4478903355202552543,16943222545837859855,15824483599047834034,1098841723386960875,12587466651770809140,1147190917359123151,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w432,w6,w1,w5,w12,w49,w222],[w6,w176,w1,w5,w12,w49,w222],[w6,w3,w26,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 338 [1968556486056588571,3311238335969327899,16081821067069234100,16941164186094713922,3522293256745266203,12805171167838829339,12902279879222343601,13101452720948230078,16934341649167266238,18239017323323924960,14685037632212235279,12889560647862997215,12974813265611992571,13957149758657904316,1963817587368321457,10374589168417431310,2026086783735947704,9006512176392575772,12804911781878914027,16109624037657919153,12695115164251438658,1950535546197688545,16286474148654082843,1011938493944114672,3950478356216212258,18433441696906563827,18296871475730916653,11756943689806557963,859038836300889338,8248074349363919371,12747206141506515655,9056688470455954290,8355462496373682030,2688405075448218599,5696531601482403630,810214787495960101,14822432674496300007,14604540065863421375,5564148368360390575,16115659437178654943,35322531964335954]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w43,w6,w3,w5,w12,w49,w222],[w6,w3,w5,w12,w163,w49,w222],[w13,w6,w3,w5,w12,w49,w222],[w6,w3,w1,w59,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 456 [8656702625322406120,15632197205263517966,10514948469324021945,8649171342365263630,9331872426412177536,182187836156577815,9306832117618911262,18220434734989213921,3472343182077639643,14677690485277134355,556063128919936668,9628544848310797942,7531662747847719047,6919787452043550494,5971600233704114446,116827924595813985,3311950678923873888,13605118347962277781,17753296279496104635,437280232453857305,7056179750491961702,8896768408978962924,8268863433244879916,13219885376236480300,8088036468576763504,8299702773561914158,7070202220840312078,4048875910733318,13599388426862844342,12746882806323067324,13527889539383696378,4938105116436717530,13457515151836874567,17636060766623432660,7853533913809714321,15686237294343669839,13822025337040646335,796852863041647297,9211989726871934799,11212719721965146057,13382938396655815435,1138281520434032816,17004776492204146101,16140053182302378987,5971647577655402384,210921805902014]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w183,w6,w3,w1,w5,w12,w49,w222],[w303,w6,w3,w1,w5,w12,w49],[w223,w6,w3,w1,w5,w12,w49],[w223,w6,w3,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 487 [15792860247467669291,3183160019123952503,795861544203040539,11663175135552798939,12731884778349837745,229120445246517949,9006444941443847375,13241077477768311519,6583133923381268437,15851842597375826699,15974476500721393661,10055355961742045375,1006753592941153277,15783950163024513961,13771211553322885083,9638134942819987635,3236729327616895580,17199703006118681324,1205295228280158736,13671461784258484747,11182059353834438066,6603889606305233611,13672575185657260970,18143573309879212974,16927815732835362061,1282296286288805824,14634933667472456890,13820907064854110171,13940326109414277069,1419580037099174709,1999249477617239019,13482574533274732849,13477884708151815067,9155310751792935137,17667802963970432570,3869466136039732041,4521245560298746715,1062483850332943339,14933583134487151370,1375377854810504891,1373910105512284931,16076147733166682899,3167298134423240018,3873430042527668723,13468888409915005066,1880843387835363022,2087997779956341274,12899485787203631779,13740730866494299045,5971683748287802286,1880062490049228468,17618327917684695466,62867469]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w611,w3,w1,w5,w12,w49,w222],[w7,w3,w1,w5,w538,w12,w49,w222],[w3,w1,w5,w538,w12,w49,w222],[w612,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 363 [1986564341337361947,13050114194638458651,12808714260958001073,15110248410070774193,12805354101948920250,13285085671455382225,2164421137422783457,16149375764505877420,13578101207471099921,15788453897130875793,1088535959563253071,1274997406753206709,13267071861355749599,1953157922157674721,3180229533090505144,10491462507958145735,2170088575654173467,15783722501077250267,12889599765673405403,1957899400919839163,12881053868608933419,13259072299294965986,9347251476654830657,13198691047103643064,198917875064554162,11592152299757736089,13596898036631527184,3118230306422474210,6209888971141118734,12808995739999632171,14029475637175701986,1007874206803867077,8515727891587195146,12876269290227056960,12745949093765720978,3117249341857784503,3124419917171600301,12962126285209709867,13264474967302144433,2165073332524717026,4841729]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w7,w3,w1,w209,w5,w12,w49,w222],[w3,w1,w209,w5,w12,w49,w222],[w3,w1,w5,w12,w287,w49,w222],[w613,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 432 [12745664948235472411,17416758621060063677,1953302395271977808,14347194139412139505,1947839940897456562,14351884011597576219,10491462506438077586,13821741594306419483,17586276079727722171,10501183635613399872,3207039791089693211,1945585282870418203,6122673970293447552,3108268186586022171,7124581401916678857,11031894020898086666,16265193848371912927,18070619515506900144,7124496821553745116,14610059936577276861,13668438873797801413,11592173949693049548,5472344198810942908,1414376346178603995,13474896387722370830,7758271297033409,5887724355641859867,3194588343916895070,7006223770665262875,651112291573316379,3195221662697362149,3339862987250962576,17614386468616320459,4275936891584326413,8277364211983257915,12474497924889097558,4300187527116342701,6437081295275891889,16092816498067712798,5891206277940246642,15399828004509013276,12514752794596853082,16264157842174979611,16509794447019350883,18433767411347979922,2184774938304712512,1041105727841739]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w226,w3,w1,w5,w12,w49,w222],[w7,w3,w1,w212,w5,w12,w49,w222],[w3,w1,w212,w5,w12,w49,w222],[w7,w3,w1,w5,w12,w49,w548]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 429 [14352394433309781531,3313931203372591899,8870773729328307175,13957142130185935643,13464304597166306757,1946031918606422753,10407416970782816350,13241111327514626878,795731828179189936,12722417275317915664,17416843743034284945,1948666772923095888,1004613998805381422,13957437115983600475,16264800747883539586,3173642950041958416,15641257739824402066,14631265965652688319,18356315503882607387,12733330971734834496,17806060781489948913,3173660165929633837,1948677849375493471,12731705836372320011,12804209510246248881,12732151898947966448,14127559560635218864,4048157913295995058,6354009047371217193,10439547975534915056,10786366391807088921,17489661756532651977,6057068530950659904,8897776942913716959,6655265756092763675,57330379903448513,3312327975362067659,13505152983064624024,1007874802734320587,14424450954884604251,795749447040179120,7124428644900605467,1971762474968474035,16264399179945664944,1953345142995234288,10282209094663741163,12804224885990681371,1958198439658303934,4508224802804280555,200720156256365458,1995654565316263198,12567343915038]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w7,w2,w1,w5,w12,w49,w222],[w7,w176,w1,w5,w12,w49,w222],[w7,w3,w26,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 345 [3202537286306569755,2169375041195481870,16940340532430861023,13740959374679939867,12803983085714239921,13744631482572217089,14928917912805617889,2598363883796106799,13381015975930030862,11235315157863095101,16948188064696089307,16114040956062974175,1147190917359120786,8192542166367723956,17357352411539057691,12745669214687958573,12804228184795111860,13957136550895544305,8193654872083640758,16081821183065402907,1021206724661588882,13540947400987503595,16310118038111974114,7719991242763477170,863935709052070690,15051007397500862079,3509161719856036516,9884832336427482803,18017507842123705850,2958338181938522855,185618311908866347,8354767987805426217,16317323352022130985,2473870247824872690,2337624757814567201,2410001329254703216,14825794654337900913,3310704338687212991,15050971735061683113,906031784576093717,879312552379]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w7,w43,w3,w5,w12,w49,w222],[w7,w3,w5,w12,w163,w49,w222],[w13,w7,w3,w5,w12,w49,w222],[w7,w3,w1,w59,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 390 [9913206918779317401,17719696309835968745,3211845989558732845,11420859543376699881,16179226728187466062,583284426734415651,2169523203907255326,3357039603341070816,8905783504019284703,16081952705782321865,7608226140528743810,13900752638601822943,1289816397233441170,10583338044008830526,16103480279630290589,656993046846371760,1783670712532934153,12889743375132125486,505185403888143883,51522045675876464,1040333153004097559,650692863284252681,14995130980825565563,4468105356234298837,17428963961514157606,12800038771510676013,63400094186150844,13596872074083315185,15112604464218890203,14830262301038326863,18250606544070816442,7853533913809714251,12736133247811373135,15186615963686648240,801356462566658767,18264908590722010891,3314247864648793234,17081586103226174730,18287722856978501855,16050193265336504544,795971565484051999,3312627190180150491,1103646567323110714,49109]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w183,w7,w3,w1,w5,w12,w49,w222],[w303,w7,w3,w1,w5,w12,w49],[w223,w7,w3,w1,w5,w12,w49],[w223,w7,w3,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 386 [13088269748488837931,16342913106394135986,9056995979356650928,13825413895427240114,15852085661638991294,16090195072177081099,15051539955274732914,4570306291711211471,12731887071174579914,15842392453073064429,10583243752565574653,13046659827778596351,18234511738856558832,16130727334323673916,11736131495825363424,9956879201888940215,3182952781688083905,1074980499327364331,17202112375920833249,1237104937526828560,8867056264938831788,16938438357876584673,14676876862504677662,13468976736499583979,14663186654890299822,15784777888846103521,1567568006219619324,1014929892353171214,11037780415703335403,1202761193022087569,1613096868058673966,5841398313292848910,1211697965909308127,12761937863737694990,4518213275840877038,16086504598795971376,1986895662267938962,16198044750378299534,16084873865635691698,6633816204941919906,3323289198157742305,17357170844192838041,12745476314331444781,2227893992126765845,16116953352034770849,2058953286377978258,3311147625832701790,122]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w4,w2,w1,w5,w12,w49,w222],[w3,w1,w614,w5,w12,w49,w222],[w15,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w12,w41,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 385 [13898867298504871468,6785704377885831394,3110585525093973684,12803983064239385579,1016665536624442801,4891505318999825387,16335377331485076254,16135023413325643445,16099165999443914832,12805118087204355234,1958100130500123537,12682613855251253547,12759181674179309569,10449193990902362641,8904400602247277582,10504959021754702169,15678659076287999246,2170085341545761498,14371751377331294688,3179104002339449970,17687741794418913975,2021684913583413805,6662984933127975367,1958637968289023836,15790097626523900791,2431295203456000539,12573402440132574642,17127725919565439199,3666175619421659387,5562423688322801578,7599942440691674,13106912350388839963,1958033582559931473,13131119263888880351,8431553369417691571,15803135176429891813,15815325524572685029,17002466538472487710,12889114371220026597,14244231542175243348,16085516109738263893,14923712]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w554,w3,w1,w5,w12,w49,w222],[w333,w3,w1,w5,w12,w49,w222],[w213,w3,w1,w5,w12,w49,w222],[w432,w2,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 445 [13570877183508159317,15373932283724678117,12514752794596853082,16505159795866606363,2169392577284071859,2184249907549721056,4299844986669423532,17560578843984771045,1986570250577918784,12805899437904869134,8870713928824577873,1953345198546951035,12514688743855840348,5705527751993334555,13208791743190131127,2170929315624264161,15783784825829319275,14171891564658144267,7736636546522067127,3286270890780843790,13166209255407815469,15783757745532022960,11365356417773677612,14821843473378577266,13239938433313914290,13098101306044559585,12732163070738937293,12973492889256325565,12889051286155758401,13525118204052091066,12731871574847762864,12988956421089259965,1005106657416634157,8944343139291946812,16865417323298295282,5602091867172376050,13669791609466340571,15546620217011198797,1004516980455771635,13884799702848954346,8870819248301191351,1955039115773916443,1021221019007527742,17415910909001281051,12690611496562719245,1953290219527348449,12745670394253744981,1980435581602161076,8897736186493885723,3153134039244890850,4336392971751272114,17005237824055410139,1111209021687184603,14318891544483003332,14897543366453226491,4466426003707]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w2,w176,w1,w5,w12,w49,w222],[w43,w2,w3,w1,w5,w12,w49,w222],[w2,w3,w1,w5,w12,w163,w49,w222],[w2,w3,w1,w5,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 465 [3106107270763388443,1949544208435125787,16263818637753900814,6409099121741906369,13169002179555209951,2427921466105180593,12876272658201394715,1021206726448116193,12804225913249799147,2453090387590652350,5495731760449397483,4958108820772162372,15039083812341107819,16625285276771298815,13743230002735623664,16963770451261173950,14035798283342952715,12804312274885352306,17345758441110680241,13742923576486923096,10552693409098534606,4912776293362921998,17429735242073187035,16321751108436538108,9811107355371971248,5377548488503253794,2767348898354112036,13238245709520993147,3293861210332994401,2370532208012030539,2769576190697438075,12882032280266506726,7098343776605444961,7393541157187388966,17756192683689955151,7375785660179330795,16999793416071899819,3079032213304428268,6206539072704947998,3310394700822905430,2476176970407719643,7072919024063118203,9683449647143741470,7529499755699922466,16905294242363710342,17044132723461360304,629009619916407007]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w99,w2,w3,w1,w5,w49,w222],[w109,w2,w3,w1,w5,w12,w49,w222],[w2,w3,w1,w5,w12,w49,w325],[w44,w2,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 397 [9359185785358133170,8206272020513328770,16306142441364427410,2726316217390018032,9719478153599722077,10059667352173314274,4587984712730905499,13370012997171074045,2427918016910098865,12732154171204836123,16943164571314236288,10900096395088805576,13961653831273745273,802304130577147319,2356087083604904772,12837546686881343528,2818726360197948329,17203648182155291026,6561225352616770336,6642460010538280370,16999731487313816668,12837544733066530290,3364803214324739774,14894226964226164971,1020103284421570082,9852108767542578923,17204737815740214444,832814906622930048,12881074677748552117,12805438174255362487,12733412463800903777,7982560932514414544,13145356415020035051,12991415667079046503,7473650674113034173,5493316166752086883,3126549335553781990,14612985543207532075,1209200255114852]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w2,w3,w1,w59,w5,w12,w49,w222],[w303,w2,w3,w1,w5,w12,w49],[w60,w2,w3,w1,w5,w12,w49,w222],[w223,w2,w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 471 [12978208286664567595,12880789446928220865,5601015262530810560,7843964173455253956,2017009393561464027,3101621263952692268,18292226702440074027,13466008139669455371,1028525283418880441,13741868186069576491,12541949104566088382,18077694972302909663,6695739928389344301,6641785717757095387,16945968820955950571,16981082476420852780,14897833817328643086,15784601761914555214,1075194670200511404,15815476048471751643,15846776049125143724,16999696796536773595,13742664855643220955,3147131977217258701,13455800944291470123,3147131974005269577,5495724341059236532,12805517551089373621,7039903323932793697,14270512678340092520,16964716477555699387,6159529058037351659,6772705187612884091,811786161461373710,13117691023180419302,14606946260945690810,14042130241404930916,6695739649567735998,6691043843759618987,12881080122683964331,13325170451077317326,17202284647488868042,17778716812322193088,1374488450939468333,15473173076160733179,6248246601609601232,17775937388577993439,16139594206275144493,12723477338011676866,13743757768318382318,13160074601162304366,17779858062478142454,4452406277597531181,4452439105021424635,14042064994598372316,13290117879757257675,7525440790213688271,967391]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w223,w2,w3,w1,w5,w49],[w3,w1,w546,w5,w12,w49,w222],[w3,w27,w1,w5,w12,w49,w222],[w4,w3,w1,w5,w12,w28,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 399 [13100632395309866220,14896253815630859766,17053140070459772414,17043589990897937659,13411660514094465247,12804542960135445750,7736053428848603374,12258775790717500251,16099139349134807775,16977495233065303202,12523098437696088939,13814914984480471772,1988650515802591665,10498368786561628443,7742946290022700,16220701536489766939,2173990548561596848,8136060491868472553,10779278748649466923,15053594641933368213,12514827562461284762,13524638721460863664,16666099290975940882,13194173011627569856,2457651420474815153,1955155239885292059,3182686126860020514,2197689407681050519,3312147325847567227,8600878880686528269,15194897142255168941,16662524734804405745,18167086395905936880,13821479860499034923,5563154868898364578,16115518699690844383,17416180940061619922,13140988190698220077,13558978668619594594,12877510125722217468,14279821621437051314,16577217247383183794,3174522213213037088,18064191285621369899,14897545006346960173,1212423379872878]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w3,w1,w5,w12,w28,w49,w222],[w556,w3,w1,w5,w12,w49,w222],[w467,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w284,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 404 [13448556744340602907,3193533606393176754,5247501823637344965,16407095282998404635,1033382799348542209,5959024269566282071,3133188962025548587,4263566597551207468,17561757644050279420,14203327186556263725,14250890903394524753,3110654988967980373,3326876868812876571,3117249341857784501,3124419917171600301,6044587361963978027,12948892235103869758,16334559936747819490,6616596248370880093,3139258193112380388,1021000689446467342,14029481203341142907,13464305700972967365,2007227862744769249,2441722570469389406,2172618356047262782,16203719740168125995,15194982196754572989,17415614046367597277,3116973967233715100,1957952314781469483,8426430284163713819,16087334716617973531,15932399238687801298,5138568739353725707,16080462324556901163,16073080928648163554,17690384682208412386,15384541679266512429,13885374669895765501,3110653309216801457,12982545303443548939,16336728158193865799,15295847610397797696,6345006537195080410,16347881989344517918,6344992312263396821,2827]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w4,w3,w1,w5,w12,w49,w615],[w432,w4,w1,w5,w12,w49,w222],[w4,w176,w1,w5,w12,w49,w222],[w4,w43,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 425 [2369651028361161515,1021187003706445547,1075024278485609309,12876612789746736045,12807602585728052914,1967705519790603953,3232226545853328155,17018753477123382827,16433119433399872290,14176483821566294977,13236559907577053374,3322384506468546481,1949544540427051442,12745678146773376814,12686107729211601342,1953290219527348449,16264670553090366293,8929491467762775216,2011804030662941467,3365282258769574779,17755581977122188226,13669568206507576877,14894337314520795134,18142388844118850667,18144649654306827143,13961688483302718528,13983143733956297137,1016561369356546274,1953466145916721995,1953255932518331419,13092455262142607212,12550956352851337653,16339307645181565723,18352659623422377648,810846111876301837,3333485207266454308,13036546869734454283,17356850759675939648,16347903774375863991,16963668092427091646,10440102785377118987,4806232510138093099,13525069104539677739,12876268187929051579,9274049920261172002,17045788958186679796,3110617850011856568,16335268392745468594,4805948292311713824,4718573333291]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w4,w3,w1,w5,w12,w163,w49,w222],[w4,w3,w1,w5,w163,w49,w222],[w4,w99,w3,w1,w5,w49,w222],[w4,w109,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 424 [7358087905625581410,8897746541530822578,17735937480259188267,2860035211401498413,9524535314235919965,1973058387838919270,2442681778690595628,17449240900598392360,12334060580326303367,16117088331128895082,6967279552250145008,12776958349414416054,2491221917107923886,2694667845491305975,2441759199866064424,13236683840235053691,7090951014758638119,7360678566572468238,9685129709503046280,16117241735162232335,14305799015098132720,1056857264117172366,2860034813420052395,12745893000117823262,6711061784500833828,16321651669465420381,16323556922232832641,9839846787052135049,18122328731757572578,15275435518201462739,3139773237559020220,5301910226775236484,12732752428673176690,16232578464753057856,1954811587359103808,3920456810918251291,13742994237271108418,4910087444256997934,796618320391483570,840499898069033140,11]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w4,w3,w1,w5,w12,w49,w325],[w44,w4,w3,w1,w5,w12,w49,w222],[w303,w4,w3,w1,w5,w12,w49],[w60,w4,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 407 [3312154063984030178,8872126620783012685,2467460164780142818,16105476787441877740,16351421458099086066,2516142813092114096,13745776280556450539,2919707510211117774,18104222222564516482,14902349796415577969,10288489756444473486,13559037450479463438,9663365994600575414,7977012982941136422,3164882024080138220,6320715089752818358,3133171307357343275,3110689349628005981,7688850603071398582,3117021689431515950,3313154978930801678,3232436556932006975,17044696310775343916,13613463568112348072,12876930342988990591,17004481871173828018,8867073078400330510,13669598439545703979,17200006454900014777,3822990650098168497,3169455854804747499,3107002966858185758,13050942111802457118,7111945035862794930,7521489402303617819,7977107152033229634,7272164884242030572,12974400463943970820,1035062328256382903,1036965957252659124,16576355683688918516,810848174028361264,13565980412248502502,11]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w223,w4,w3,w1,w5,w12,w49],[w223,w4,w3,w1,w5,w49],[w26,w1,w5,w12,w436,w49,w222],[w8,w1,w5,w12,w436,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 377 [14263709244261620972,18356324337890346446,5827636120508968097,12393040496195813057,841025304267631596,11672101939728550892,6714301625675710315,3311848927270801131,15194959010092414333,15194981371577105355,5633432236967966924,16099139408278317811,13742372119632591778,3312537625249686014,13744391087020829598,9796243656194260662,18141497920992429734,14968773234394117767,14467400368565833656,17777342449398540491,13929879299670414605,13929879856115482302,1008471784926660782,17776078126884645909,1880948795460536877,3312029115293556700,16347939496649264349,17778557576107708325,3312039218803100205,18135373512933370862,1132883698862829002,3388120135950852315,2306617254613596091,16126276600940917471,2726328346789750770,986816614332349277,716881091833814846,13672873217295956862,15203237328156736443,16069036082489647323,13532134680760814578,5788533425108267195,13847491461747555760,13672280646665427714,15815285037602638624,13239947068155190747,15816091793790917383,16121670665117879166,13526527392422563570,806309577468]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w1,w5,w436,w163,w49,w222],[w103,w1,w5,w12,w436,w49,w222],[w1,w59,w5,w12,w436,w49,w222],[w183,w1,w5,w12,w436,w49,w222],[w223,w1,w5,w436,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 415 [1043496260047154672,6796186605896315360,17659141153384039391,17646646354794713149,6320188445136592957,1043530523092089630,8011325454290942813,3476205035362039311,13237837445498668976,12839202614335811591,11598407713796977847,13465937905494752187,5426275566054211760,13379925645156463840,13023207322136999872,16144009512885355764,836245320881798068,12732996316455559182,3314579716080712880,6934967358814367599,10517241920189612284,8428802587032028127,17852463226265996043,2279086276700228512,1287908511525691577,14391174678345401684,5763530049622603007,1287831012804455863,13339557598990816724,12735543952761206711,18283964541495721392,17820704127179291808,17632912714054979473,17951227119985970065,17357077125345800253,13208858744680222580,17634318956073366704,15784465846854421416,6753074733647397855,12880503556808750555,15815475811763204800,8924968282723540443,1170360992939301755,15783722355650770207,8978753448841568124,18018636352168704527,796815024569899857,13669866667495906062,2254986149874413748,5444920072492676277,795905947203525387,854517394857200603,940420040321862475,17500739720885756112,16072993783506198282,18356313773695763715,4466092725795807137,13411697357519200144,41470]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w1,w5,w12,w295,w49,w222],[w3,w1,w561,w5,w12,w49,w222],[w3,w562,w1,w5,w12,w49,w222],[w3,w1,w5,w421,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 449 [16091379004393386719,12735058103447343619,66146666783813376,4464392505981079115,836259973411048400,18354987490213935535,13066278112890407729,3602516110187214160,278996622191047157,13020100855786032827,13199823942673412286,1988650513438814708,1958106760889473307,1983302794086631803,9663425294099612933,16793456912320487707,10524509489507948882,14207895280205084971,10504959021754595730,15678659076287999246,18375776097134119642,2169522264401715057,16236287340703318096,8896781292494617522,1960784886137516743,3898817770554727266,3116057988527515163,14351895004206625463,8198552495114925938,15525534489931918704,137078925511523034,13525357213716688981,16163424581728324796,13532388570601225136,7039324327002223548,8875323066324560859,1957707028284255275,4259072756506386917,3108255272393186150,13343650167718590254,13858723803169897970,52965399317200971,12881059897528380971,3117255870224974514,3147362059685735196,6101580745840208732,14682785668098904292,267450924539]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w3,w1,w435,w5,w12,w49,w222],[w459,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w12,w422,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 396 [14035040646253445147,1953203687438922171,5888014706441042886,13574331280638719518,515164886485722651,4464474751672846121,13546892558952301937,5964309329146284994,2070560778300939052,14617237174237781948,14615225076879705547,4313231127635238491,13572657113356680511,16121967730828755893,6719154103533656339,3102512912444903861,15401235790115590837,12514752794596853082,13118452455177195035,1016512663437795553,266752385885528502,4268850255661032734,13884799694585066752,5814680637406307255,795795021522484046,17415614044902469435,1998484436522091565,9092189011425018591,13020102121093839883,14389480964255692721,17415897822233933755,12804213886753693493,13020100808555610292,167229068644758705,516718088261947394,265748321290225449,16092975873791829168,4466377520593550867,4286313089305656561,5892031831547886911,12881714524237642796,13572657085524522324,4259930412546833467,4277376606160047021,813756300544290236,11]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w432,w176,w1,w5,w12,w49,w222],[w432,w3,w1,w5,w163,w49,w222],[w432,w44,w3,w1,w5,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 353 [1953467653436847387,1016443394235412933,14272996895747006898,12808714260957999330,13096111559975236017,2011731462452593073,1954810384545962843,2467393022999125774,12805171167838829339,15110060254444046257,2861951520869561813,12835454698557679150,7142510197962224174,12925062638092828150,13020786042947370960,6980779582058885876,7724223901495066294,18140693632338174943,8434814443241360242,4701178454293715285,2185025877429842149,16072879842308310316,16696488369439882515,13899628116435164675,2370624390722563154,16149994555499772774,8889397008213796785,8232001661401167118,15125260337759254303,13101789030735828917,14218118791688598999,6128971573194206290,1431949323660901968,5901885774765733822,16501722487547309086,8897721228602697648,16097518864629070685,16072899443746038722,16696649362231419683,6736113311402145232,3349512626949074555,1043530055447051101]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w432,w3,w1,w59,w5,w12,w49,w222],[w432,w183,w3,w1,w5,w12,w49,w222],[w223,w432,w3,w1,w5,w49],[w432,w1,w5,w421,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 400 [6467132797663136587,13595448445502211500,2052527674935159724,15476707448984402972,13209054911051183551,13822025337040650193,1152166139360432833,15325951083834029237,5425442962212697279,2584786920709689099,833716463179108855,13238260533611559691,13240531115214093757,14973818609220964295,13340751843592024255,3110668752472985840,3110821163156954044,13312587807311387467,13963341035014894269,18261150869524690881,3183159946122058587,2306435765622287579,13239932980815399691,13668677609502793143,13020730880996399031,4467533162158603696,12734508330888452930,2270445322166645949,5905543723408752597,854517398282899163,795908146096054027,949182129062481165,4464721790069713933,5329233959803751858,7723098390412662032,18143827380439080892,13068246213180363069,16993257815713643461,13025218725681213664,11672971668253024766,6875767371443986283,13896997672144993983,4467394865426325261,6612792524782364066,16155007745880603742,16153943337244425157,5833540013476807607,6033629309677408219,5963545815883152316,13530147800576146555,15255864245183303092,9103942765311148981,4304380470027870011,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w432,w1,w435,w5,w12,w49,w222],[w459,w1,w5,w12,w49,w222],[w432,w1,w5,w12,w422,w49,w222],[w1,w5,w12,w422,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 280 [10258004669203632213,3340509969483097532,8897912327178008544,1061859207537840837,12952110497184595019,15410125735686813619,2184515086819242933,4464113850831871547,12560789756318037251,13249641032913408863,13020855531506454531,9102820684844447220,13199834158797676347,13550856351207281379,6103192556103516389,2440734524640803662,16610313619447301,13993773721548905413,5425709163151048187,3195221728806452221,4845296753859909557,13102620324551438821,14101816857848952275,7151136023646364603,850123722307007744,12723581487732503519,12682387995302573556,18141829930908238836,5419514581072458557,5425520464694042443,12881784962934881343,17677224419939104084,16091957387778019869,13023353814795574579,13263627891793599987,2166223796]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w432,w26,w1,w5,w12,w49,w222],[w432,w8,w1,w5,w12,w49,w222],[w432,w1,w5,w163,w49,w222],[w432,w103,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 291 [5998214504583848016,361783339069220064,4463316042712070066,2476176970407719651,17527433468762422139,16191268455882695392,4890753026538880497,3444078272260586417,13475407663248313277,2307263285050154955,16069685717923742687,6125030930761254451,1019133902473338960,15158374323475203039,144957422702146085,5836019768674766606,13560281079461166043,6070284639935382268,16554031337241885616,13201140322803208905,1095464329361610679,16091897694725765918,3683371941137110595,6709936302733865439,13103141558292702587,6846313681220076263,16072819462890536435,34632708756744515,8872338086871191637,556108954516413730,450093890821873154,4467523222237871390,1082258867556585396,5425443661753843210,3294947322935071]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w432,w44,w1,w5,w49,w222],[w432,w1,w59,w5,w12,w49,w222],[w432,w183,w1,w5,w12,w49,w222],[w223,w432,w1,w5,w49],[w3,w1,w221,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 434 [11762835862983093333,1031417835355470715,15543566872902700667,8889397009287604149,2440847772744933166,6736080121891143162,16082351033004396155,18257553100078183167,16667629805642972604,17537013973830205392,2279090487692315552,17365076484650119129,17635866690561442877,15645306720799154065,13776312940008617151,17848298281996710116,4890906426335024464,6724143313601909247,8897794523730365277,15293653822517878603,4467519036055309131,3593673815608659956,10517234573388783865,16478763256240480075,13443046107933266160,15807594902786363636,15851987890972130748,5419518999416606683,13420528569237372235,15783198242455396596,13669749495805853168,5430696090877776375,2302533478538261791,15806893225907043769,4890763489934184285,4464509015056825777,4890906248787337092,17634424871128970427,2254986172865334179,18437101648243457461,17632541743085515837,5466142844294340512,17662919078940319534,5427102416033275729,956238600391167819,5787215547264655214,3737794399461843935,18245171995303343601,14140722649620292669,17725991134472238576,11403923023300088799,3211569131851160347,12803929572110834715,1948653122158178480,12745498154680126219,832762280116554513,16801684158654519273,2058929512289507248,10792253748968985033,1288225071972587868,837124249707733435]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w316,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w187,w12,w49,w222],[w193,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 369 [2025624965197820359,13215036813383742439,8897738986657634167,3183050000695784135,12499560951689214679,1977804674751981485,12731871519036869387,795759493405936417,17181426857423014683,8670519775118550795,17501181948925811486,814478264681338173,6043736402865114398,12734559114304413610,3101584979167736240,12809331035458186011,12881053334013915586,797768192258781618,1088475877266361115,3108242271451001008,13343650872093226798,6043801279184322034,17446394127917674287,1150655376537149431,8907604440809994224,8875229538210950011,3182668533149150251,3110681310296615723,17298077729252138076,7196743354286022391,795760662491627764,800545667791194924,796604355045986487,3173765650941545339,3173642577486023435,818542072835017516,795760189194918923,12732152994038210331,12803939224185319856,800245600484438192,1949507899475303179,17486391319607688287,17649852295642306109,7196688373238167101,5389787985291167224,5389331825101419692,2217453071363255468,13392126254689903583,47442162656]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w3,w1,w5,w12,w312,w49,w222],[w176,w3,w1,w5,w174,w12,w49,w222],[w43,w176,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 357 [1948663365655113755,13703874982339592927,2048666274480065291,3194490652510147013,12803980794395668917,2162256358499475635,2164988358000181989,16092240177296290528,12817441012325243747,13251009703489356259,2040628900383833587,6653325569798001349,4661423199479321948,1964049010012952948,12973510615710247691,13524888102025494560,14135703299380485675,5199443995748155826,1027533346787836446,7220365464468464194,14246491476373651684,5377829318572371022,13333763773420882446,14035498042043511440,9377692555546471554,7196607622547014502,4925687611069782925,14029472024432840562,13524888102092603434,2475555798733681195,2488278944150202436,9431250258474074664,3331252895598413864,68068522]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w176,w3,w1,w5,w12,w163,w49,w222],[w176,w3,w1,w5,w163,w49,w222],[w99,w176,w3,w1,w5,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 380 [4463763851160023650,6154089392404034277,5814628823064061270,15166828369153446325,7012912926142701797,7065693040141328166,7116169115557062278,2370631056525499180,2765916119450919142,3598983206648570502,4465054350171119462,8210315493541325798,7686349657286029798,17031306601864218236,12374954761710141126,4463316212437381602,6221197757780124405,15158374323474982530,16312286761536959013,7521689099529496672,2487783770361571462,7538506954954672230,1112942228645810054,1055145095234731511,14451706543416436907,2819160177397613310,1020109494299034235,2173143812246530088,2333954283787594023,15143268544132931342,9863581902682531285,2173129630152818914,8006881764482489896,521840791173657779,5449630750409357839,513212154639010379]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w109,w176,w3,w1,w5,w12,w222],[w176,w3,w1,w5,w12,w49,w325],[w176,w3,w1,w5,w12,w40,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 379 [2482094771131941042,2462392027531364363,13287979452811709980,2055258572291229829,12857971214878732814,795829862512331552,16288128010905761202,2486182879363760304,6566952703110789131,2173002385942141707,17704181361212400219,12262797889849947165,17807957062981918299,17357460369129506109,16968191343525529149,6695828296399856142,1005125061978063026,2490122132649616030,13094474450235173099,17044132185866208702,9425672069347200690,12851910512832864812,12713413468451119333,14418060834919614197,9454660197106503372,2043346191281876675,235344261672606956,14703784920811222064,12876548561883069307,14734447620016747185,16457106845348859485,1958013337717120609,1109119040862994868,16377414962557269610,5076388796352967856,2036796078630757918,18358057858186494990,325358738242]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w44,w176,w3,w1,w5,w12,w49,w222],[w183,w176,w3,w1,w5,w12,w222],[w303,w176,w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 405 [1973996452861858229,14034953857875949083,7225099978784054114,7328328422363554246,235413528788611052,8897930528631270448,1035208319737484645,16592470916894260139,7234525093033292272,16365628830537158244,5452693509188760754,4466080883862686716,14821544611327755335,12732887523626365634,15842304682781491917,7904958763046833588,4913406147506723684,3665785021758397420,15842420207469969598,13886794134782741259,12733285559686246583,13240543163323854333,15842268270048636336,811279042898604335,8060276798591294427,18281322264596100530,17735164603729698657,8349435070837415698,15802482858851706609,8024108160925939124,7439368719504896482,17008701390297295963,16964194259116493660,14766226124554644684,14766193065079900908,14755409499402267723,12746801882182562241,5390749091525405110,14755961418545280043,13406912055507875516,14824951357423537848,16954728015899545268,13742088569201081548,8056073229541553909,11869945032075956171,13449360765649991866,13670030485949460292,3407918476299066181,7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w60,w176,w3,w1,w5,w12,w222],[w223,w176,w3,w1,w5,w12,w49],[w223,w176,w3,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 387 [8890880488387358902,3183025357532302182,1016703480194564582,14293277757435307611,13240784942734717153,13236273600757726048,13093605369090977973,14042054361507476320,12746888775481057463,6967268415590043232,3342202424381519030,7142536777786340787,13093986442041580318,14899516650526813797,13886232353060403893,3216131670025681589,4522792617190943532,12388465571621736136,2025682343700618188,12640212566026230875,16099142978634854705,3312031817506355378,966949653657690061,6248399502433187341,16937208281820763103,10583241558117380878,18354634546187730616,13160079677661866913,11671676482407756982,13744622278454408886,13094813346184274420,15870062899134119605,13267503194329784115,8349501220224981813,13267377954326044514,5428876011705696757,7328966413432240159,17777342460152742390,13172681668049038402,12593243150520918526,14136777527825960648,16551906672931632574,16130796664375867056,4464227881982540627,7196543287981730630,11672965552223088314,3312039222237015546,17000576181078059932,6583033357170752031,12523064302101326827,17705936751549593631,113515853470593]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w190,w176,w1,w5,w12,w49,w222],[w176,w1,w221,w5,w12,w49,w222],[w226,w176,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 316 [17357352411538861595,4465727907634579261,17415898181004041127,17780688197764239320,17445567660734421826,16266003356812293949,16266262080772324850,4463878799611137520,2356195106592187111,1111577834589130251,13888414105373571253,10046241639280164343,4465249475942382637,4463320889359805720,12732470902422203176,1948663820051871408,3317775356340859419,12732151894494982683,12731871976114291120,4470805734785933489,14131716060423778482,4674932174030734303,3174487023179402763,795760593202842379,823083458208934956,16192761951915039499,922299820283543026,18060494563558239755,11808635620702189629,17590526929387850507,4466026974797338685,12745675695004195768,13092445427577500084,6582888382768529841,16081821934952791579,16264800747775966851,1022180635011955636,2369089165085152223,8957927075614976814,3249696740424449803,8947853380830515679,11809878526611469067,12885723489377009146,194315838005424]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w316,w176,w1,w5,w12,w49,w222],[w333,w176,w1,w5,w12,w49,w222],[w176,w1,w5,w187,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 325 [16191582000947858955,17767790275039149552,13885476483600447805,12732169491245478066,17780405623258792640,800263437973064514,800471119354862347,2427634476372859659,12732268843659632139,9889325005111262752,2173430884593430754,793792405891702732,14703686314953531182,14741371394160643276,1008124478104538608,1005394191818416076,2369370858785016780,18416308621643815707,12804612573032548925,12805336535215855857,1971269446769243841,16262959908706693659,16264555638714678771,6783619635802410480,4954490015047528971,11808227896521868364,17345548322336981715,1005099467151248216,4464955796010986334,14235714642317749610,848715163043411639,1890935815820479259,1948663475132373787,792899280698844127,2355914923865479947,11114306502404595467,4466343634356395787,17501196663495520970,17870182028762343997,2179990432243382258,12962497988138384907,12961111286027169968,795778197989572081,3182931178987133980,3417139251393530635,11329717400941998260,4467429316513361791,49750149123775835]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w467,w176,w1,w5,w12,w49,w222],[w193,w176,w1,w5,w12,w49,w222],[w176,w1,w5,w12,w312,w49,w222],[w1,w5,w12,w312,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 375 [800263186827853339,13020154697546141211,12805336552932590001,1971269446769243841,12805901836949238318,17645582925137919473,811740977640300288,12890461184983187636,4464205503205215040,4463320914877951387,795803270544059307,849841080935821540,15798047915716489742,2020721141601734155,805066859335125788,6570201465055042315,12735761790504995611,12961150484024963505,858848262204993975,12735158416101284638,16139561800481128992,800582955987574979,4340903101390380846,14144898206598638687,4463265984081169220,3317821162386115676,14114033592851416031,17573250086649972215,12735462723342240709,12872377467197391280,1948663956435480752,16191937858936720155,16191761937840976309,2249156853854577441,16193470773481644211,17747335154414858802,14114012066389343293,18285704300904767676,16265330374312971424,17635748553565659312,16082903060047853105,2025506075021373379,795778326836485131,12732854187890269019,5899727656981881013,4268850255662829614,836246647518455040,16517922441544707851,6128622784892711409,795794898023408940,185273915]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w459,w176,w1,w5,w12,w49,w222],[w176,w1,w5,w12,w49,w308],[w176,w26,w1,w5,w12,w49,w222],[w176,w1,w5,w174,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 399 [12974337404540435995,1948681067036537057,1971199778686721819,13093567074598349851,4463315385581240545,5900206666582727546,2169435061377675701,3324698526507020107,5417303350835029542,12885888588854899170,15267057649400723396,1113221114850418931,2255008248935527610,5565875963684416355,7731399589163480246,800245569566739211,13199798767091125019,14710396713158685152,13199851662981690098,827886010555741616,5461866843492048686,13390291356967721739,6560437535517785584,6570201215499972363,12834233141088226076,4775190042357402401,4891565538838446562,15266954400986243598,2464019515999862267,16083464921108192292,7792405396737174995,16081827483621219106,2468610187942821587,16133284618840175423,4543644683944731107,16497895225042007107,3743685626232261708,17349242212326847476,18324997479009843229,895721509138423357,16304408274243896332,2356538469735149121,15267099693142704643,16086367772696632613,9404330245349327824,16467457246073789944,4487806100854583343,5252286842770037788,6576433497278625204,16116749818606203620,4946047757365258723]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w8,w176,w1,w5,w12,w49,w222],[w43,w176,w1,w5,w12,w49,w222],[w176,w1,w5,w12,w163,w49,w222],[w176,w1,w5,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 471 [4662560687475933620,16090871381926736308,3599697598983568867,4463318040737595876,12818444067025564926,2314865751487292853,16446622621480395812,5259610757952118306,17348415379755561951,17622401852115999005,882492176911511357,4466657901838660580,4463642850627619663,9287001083788335983,12943131991850480459,2036121542282264452,10084649267520331596,11830794079319733688,3423825482733187675,2371369512825308226,2603331422736100554,17239201700421820296,16074464743050703496,21941651635711987,17358056367100595698,14574990627367240723,15050804843798191940,18023491447612575219,1439538059916030029,10655273688673436842,2520676529159926304,2254989661562486262,12971738135413529379,2279087986994974304,3239178308844511011,13022213249679123634,5617976137637891876,2255045894749061712,17633568223528279907,17746030046247968561,17633579676576227133,18018814483036588912,12837124771377007409,1102098740239823092,3599708731290482279,11754196730039367247,7426278513754047711,16100639567621767622,7810848909678411268,13021514296336002891,8139335259746103540,9370933037635597026,7871722742967455218,10363872515920454898,2918950428765437826,17906335068719710856,5701924308881707341,7274180774000725494,5336196597421737743,17889131991893255880,17802635254233627248,112]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w13,w176,w1,w5,w12,w49,w222],[w99,w176,w1,w5,w49,w222],[w109,w176,w1,w5,w12,w222],[w176,w1,w5,w12,w49,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 369 [6981172199684776374,8138678616929362978,2457946981430093583,13989788346532078047,10242792704283394806,17239208598431749718,1881929472069740066,7255829286658446559,10037144910487401654,10037199257598432479,3599702545848908303,1503975720836870646,5436675016761232233,2896363350513726239,17884348759263904543,9813894134966302769,3324980540683611211,12830335066688037855,2893601379336745716,5415349078389719688,17541321773037088648,3407900221056721229,3432658668771582199,1503959562096190647,1504062507678728907,1504077197383650812,12961445459167933326,3423913581251714981,2631191946384504244,4463887732460568050,9024644499282997804,2886312522730567090,17460541485060406776,2828787817709597005,9508005083786723807,6562393345975508827,11683709255470407515,2474796105463964895,14114052138072642527,823069013964882723,9404048044392197996,17633987862856729823,1034570134658069106,6559200045441954635,5930664768129855599,12924006306606443628,7801062378465857077,9710262295705957423,7259]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w176,w1,w5,w12,w40,w49,w222],[w44,w176,w1,w5,w12,w49,w222],[w183,w176,w1,w5,w12,w222],[w303,w176,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 406 [7255831890210534671,12984428260612621279,11598004939895606081,2180621420738326347,16439319461267562339,12914651592692747762,5404880598856839396,2255008069194106671,5616867459680378723,1027317815027058290,7790741052113560799,13133677336897209391,17520721963509660865,1029956106630632013,4738289831501586660,2657009405788113948,14286252303325027179,14067193228090646774,17750429908401931468,5449620421015317821,7148414154897837004,3761784635414480095,5425486312582127859,2656917724600775140,17632934721460412668,10950049925495567474,5418382521123284191,4921148122474869535,16072857921820750623,16087882472813154084,16108881035656032308,5616891293732028980,2807344760343098435,12983671220509947103,16098184971249723125,16087882475178422675,3412670739107496115,6562575698351635953,2807346135184568943,17379127414042584031,3423102893905915981,4777741339802553841,16087191188321395311,5616674016411208740,8308562842401594211,3444246955332334191,3444140375987318964,12983715699376043716,5434801601309107640,6565153430715155231,2971809268081060892,16658758170440912076,4464416811302831280,8283444355459400766,6596492474610554079,5409471833020997855,1005908309616390900,3412404032544987946,1928639927]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w60,w176,w1,w5,w12,w222],[w223,w176,w1,w5,w12,w49],[w223,w176,w1,w5,w49],[w1,w5,w12,w575,w49,w222],[w178,w26,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 420 [3809823506273846454,14073173474164399979,5429949290413968886,17704828142436415279,16125488055493844785,4465798276867552419,3599703127943957356,16082905900833000283,351108362154226915,6561264391070806892,13023606239336199347,17705258923831538165,16082903060047853105,16072004853995781428,3417171375959756340,7801065989087645172,310172433875399727,12808738852221750875,4463775175601996229,11808395608091516792,8952587284734754293,16095798956628582219,3737799484700225747,6790848701480957105,12827623032654259167,17518950108704485876,2259542519258517837,3599697873614271928,16306957142165680927,17705936412889784139,2259542526102134657,17518803931243869624,14136591383111458689,4962758942006395638,7801068827026060993,3417206830998668335,5277647583617498612,17704740207523173343,16072962209942059837,5617101302287693539,17879109659415551792,2259542530412458573,2184296748468620792,4562405061666189792,16948721829619392092,6868238809289395771,2616014908259245651,16942082966362125803,2575693640057699307,9391397396003421228,17549881545688515919,2281088772452941937,3797113382578027143,2879528889974211807,14137910578684183775,5618903692045261889,18131738305241279588,2918583815655623197,5616697155680264072,9382115420555872404,14448250374078801912,12667118308402545487,11592041429304296671,18069653343798173179,309135090316989517]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w178,w1,w5,w174,w12,w49,w222],[w8,w178,w1,w5,w12,w49,w222],[w43,w178,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 272 [4810095280872375272,9529199566315323880,9957038643464143844,2030637509058297416,14145459376267084228,4225470594561655806,16493393487383938276,16097242021655397057,2021637117462859588,5494369848744886724,15792113446299583724,5601827579009663460,9431905255643002946,2159619087901296676,16117226964562866707,12266857465226608724,9503776453769123039,14033753229501720620,9693451213689327170,4577940089971689603,10288573797414292977,3351949495456272072,16455735021578125440,9529967618056684672,11888556217363630686,5351582209074807626,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w178,w1,w5,w12,w163,w49,w222],[w178,w1,w5,w163,w49,w222],[w13,w178,w1,w5,w12,w49,w222],[w99,w178,w1,w5,w49,w222],[w178,w1,w5,w12,w49,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 352 [16585647356102663142,5618309147500896960,7523377657331968116,7800067998842646776,1037065229402128174,12367156221819187444,16605037798960548683,16634641136210047216,7373764166100101809,7328959570487567900,5425530696584947436,7523411097986315450,7531831606817228392,9682756690173096168,12748241517520480015,17044132723461482634,8141013798370124255,7209809343945794246,2021667693808377700,17034403115461206470,6550023156183886911,9891276026890282582,2889655037878756226,10024564739708322360,13021237730922416971,13152004026027909368,359877528966911156,3452064072393853164,17541321860048258224,13407115711904604064,10282633702002107572,616633520847621816,16973731328281182443,6810338232910186732,12713413468451511899,17072184449560933813,14415719183422960520,127717903904983182]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w178,w1,w5,w12,w40,w49,w222],[w44,w178,w1,w5,w12,w49,w222],[w303,w178,w1,w5,w12,w49],[w223,w178,w1,w5,w12,w49],[w223,w178,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 384 [14152093788812493798,16446693271543746114,16365597459445132897,14120120619857294514,11911452240034809412,6582888548143992390,4487191357630467780,3523645484536062662,7044786805713161062,17036061774997842303,5973539217490008934,3765922308856636773,7364312546217767654,13021221130376339940,7227221204039679940,5423542775618448222,8065022227234220868,6604788934959890107,14120120483894520846,18080663998052457452,16985032337898793910,13564761795284660187,6896977830040286974,11553104430287945670,11940653097313610315,13093173854380225611,4318084851629247301,13743332314657454623,13564820824242273987,17009633814319382218,4518213700747467867,17792573833853149163,11670493404559439265,17565250174720057846,6115723832141747533,14120107936671988280,4560938394097896950,9364311970026324476,11664302056154734171,17051189739554382327,18358820389119388810,13468978250221648413,2237904180266134446,9365839391921294840,585286925162273627]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w32,w3,w1,w5,w12,w49,w222],[w8,w3,w26,w5,w12,w49,w222],[w43,w3,w26,w1,w5,w12,w49,w222],[w43,w3,w26,w1,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 319 [13218840829783880167,1969464687123939553,1016541498167335803,15113610716711230236,12805354101948920250,16264593587373267665,17717641760414061810,2821317104145144660,2821239256352944679,15797993903039623719,14617555178513816572,11664091261530267071,3559215485509675583,5632667170744891949,16337607178647391730,5107843272726171123,16653796249132011051,2586207675442389681,2196683144545381182,16441329757595876907,1953995504914134225,5616465783359929487,2996388167078399350,10610280132357710514,1218523769347110089,12833042330660860455,14359669169698861282,13227837069720622964,16174565331937367922,16265624942488836801,10929525409439736066,4469705975339789975,8759589129376858850,80503937556183406,768481]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w3,w26,w1,w5,w12,w74,w49,w222],[w3,w26,w1,w5,w74,w49,w222],[w3,w1,w5,w12,w74,w49,w222],[w3,w1,w5,w74,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 393 [2449995847006909031,554769923798102563,14661352373539501947,17302390460642721071,3130770501579286093,14640921654335664247,3444036331073409722,15851456861073241981,893083866156219136,15020614169160036356,16317173061244582839,16662794450027552770,8822286102446438146,5619699718027534094,7268660110169335782,17791358153663663743,8175405320662091597,14611888082228653086,18071482060064345012,15003546427034230738,5138039487758056199,13534152336677565425,7950632242347272061,4464804520614239062,508409107342026429,8625931526658684679,8072426856608412971,17502592292185927904,16103480662466688434,4284979308476692084,5829694019872829230,13779640861850491695,16072881379116523101,12514692276080630132,4268195655765546437,7360613523831110959,4962793533936182869,13074073371357373364,17295793376862908535,8049988600174323533,3448617930422462202,5617041173434462445,13098116931048109543,15200692575606885875,15114993597039]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w161,w3,w1,w5,w12,w49,w222],[w75,w3,w26,w1,w5,w49,w222],[w3,w67,w1,w5,w12,w49,w222],[w79,w3,w26,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 366 [14640764470166733031,17806232100053710199,6662448684314593357,16509746541866364279,8134545717472420451,15763132089665220814,15200698513512254151,12949283026654192955,8134260629988161491,11094532983086873391,9064528665894498791,18208558132449980363,16656317926775976229,16662796649053955875,2904242210911190194,8896682349573928887,9574492775242495867,15763135064138780276,12398070764160731847,13248659225766080459,14347187210761868796,2806550769636089458,4552703688689468462,12819311956187380593,14251494610545637303,5617369368363490421,5386840870403762024,14376861394495661228,15547630723625929418,6884629416547917300,10974701309814918650,16103803487401573453,12877792944536699825,12406057526934076786,1716291177127018699,16342480519062993789,7268659492142852050,2904256745831812601,8828427429873139943,9574387226332094967,18415069153351716347,14614056609026398285,10369623902048023748,1157123583]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w79,w3,w1,w5,w12,w49,w222],[w3,w26,w1,w5,w12,w49,w386],[w3,w26,w1,w5,w174,w12,w49,w222],[w3,w26,w1,w174,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 406 [13194177774673707442,2038297157382708290,14230666170938675652,15553981486594751831,15769309933440714183,3312329889929437818,17527766194533036671,14394124498238758205,10727421236666465319,10727418821143514608,8968715748971110899,17940081374302042359,5617190245133516319,14178541417298609257,2303870620582313028,18415070777224198398,8378881444425992525,3404201403494165518,8223890842803199533,16595198582238048558,17358962098085155303,5618094099567978573,7960838980368656281,16651199044143256799,12429280537390283953,14649525214353599564,17357196206298614653,5174989249207071091,12836018367573226023,13198690554814145202,535936587312081778,13524722072869619659,8618050390550343906,3141673716087756697,3110653309212602411,12694242934220045233,3110750472239328066,3140670589589698993,2513433296193325355,1146123559110118955,8760600337931626384,11037076635799173406,80504829399591211,18913]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w3,w26,w5,w174,w12,w49,w222],[w3,w26,w1,w5,w12,w163,w49,w222],[w3,w26,w1,w5,w163,w49,w222],[w3,w26,w5,w12,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 415 [16150438993633964583,3139774756587562113,574576132441300779,8391196627448063199,2160515547715727732,16335785290563988475,1895438073632972564,300461308647844651,11880229871317666564,7441094560515940114,2493061518451119986,8455362595653579288,17819464235814189854,8897829621265533261,8753161031218984855,14749302770888185721,916326263514960570,5354202582777659595,1834075113053591881,8617517933492496315,16655122324225167842,8138258901699753874,15408916278358700263,2195917665555930485,2195802206416500633,10059772298385287065,16255530751948102065,2879293239146280914,146634027615529000,16080148177248793567,9331783079649513171,8621664231906283160,16098765544324018123,9169162050419881892,15937983072456901855,17344202995847093621,18099909291018324557,5616756902572767666,18139554680919769018,16698171979474198962,806087106898361520,11095513947157931231,12894063353640906977,18011013161733301471,15200057733638331213,12897097477462398783]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w3,w26,w5,w163,w49,w222],[w13,w3,w26,w5,w12,w49,w222],[w99,w3,w26,w1,w5,w49,w222],[w3,w26,w103,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 337 [4463781443025400359,9806608548052347133,5617032030858375401,16075537632120272715,10787492859896363668,4608299199944674809,17357323742976101887,5619137372868418381,1675226495019383227,17578027605066298591,8626489155186045681,5616746193539479419,16688646073990952923,8592714092566498802,5617081778786431582,8876163543581581972,6734518509319877351,10059772300741364599,13632338463902374843,12893847500389813435,13479191082616119243,8751595227141864907,10488489492408747231,7937475489266984750,16666430759647718936,8490929581653052912,10873828563761198941,10059772297846821095,4910935594846001585,4549835064651673826,13194546085267717667,16669878242799515506,3120562171287466436,3192474785555793119,4543695789531317471,17358169604612387831,9172066302164943923,1100502147763124662,7493639994811151430,2159129535172231647,6986284602902241260,68]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w109,w3,w26,w1,w5,w12,w49,w222],[w109,w3,w26,w5,w12,w49,w222],[w3,w26,w1,w5,w12,w49,w325],[w3,w26,w5,w12,w49,w325],[w3,w26,w1,w5,w12,w40,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 453 [12406057528553187625,9014403055637432585,1737861723223171255,14396608811563028082,6582986197205238209,16688501395218331543,2169531705739831184,5264217760494530064,17981833107918207275,10898567169829772109,181342943057876799,2612338331663607838,17325604537222968312,5136441122703279949,8194666696470021916,12890428905808067505,13014362721952339147,16072803713232339980,4702245145173498564,8723048853377060468,3357484253823510393,12819215377506053746,10727422267786950583,2195952865067898741,10441482617249458073,11204282001277817063,11425792647216417163,16152204244671181428,11839391846616658561,1679262649045059986,9358330181735925751,16101491839904478652,16125120927291931844,5619509233186635204,17350107939935965164,8356876880433447111,3110616117755623131,8875190457374454856,12879371034120097360,13524562419140730444,622867899721365431,3101768345234320240,18208302556955521776,14186263020111573202,3104382788086016847,292786794795]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w44,w3,w26,w1,w5,w12,w49,w222],[w3,w26,w1,w59,w5,w12,w49,w222],[w183,w3,w26,w1,w5,w12,w49,w222],[w303,w3,w26,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 470 [6437819559288578176,8111216985560823675,1154258786348419847,244147746581255999,194426356384931331,5388477491900123056,13239370030850225348,43432843361856263,5477136566016139419,16162483153503239084,18161799330851060657,4890905365337406475,14156065640745382976,5425370016962605505,12442521415993057196,16089884694627819339,12424451667507132052,12877083566908332891,13237451196013853378,14186157535541873081,1026891413226895805,5386555929233402667,2160261901088146475,15122855886542987053,12996014070166277618,1020931682488953730,13597123799889797817,14677990624958556994,4463328574076665268,15842331079604493076,8421533713938787115,14204154540827561463,12978279295020752714,6582939309823149253,5619547715073216043,4921394205786082187,10055390412664856459,17637434120606722892,16090602774464539677,10001845254641023169,14617212976200422735,13914674541736237786,13915749122378620826,12412276893717044410,14622022493467826958,3144280882672550175,15204099349567691772,1021187759203482843,16128228964408537313,14391176522755657076,1347925138973870794,5616755862403342123,11190879027689361750,13024763733909543883,14639984871971404988,14649131706817362628,19524]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w303,w3,w26,w1,w12,w49],[w60,w3,w26,w1,w5,w12,w49,w222],[w223,w3,w26,w1,w5,w12,w49],[w223,w3,w26,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 436 [18075972758266134433,10898449060882132244,1495699875360403857,16073641716381035596,14756904903323134610,11219678309109720031,5619700462223975647,14785260208691949351,16128218321161733322,14186227852096879284,14649307560112397077,17327408311549431087,10912352760566086989,775378556752813968,5745187347117427470,17527782014197107505,16503353836747050557,8943054281024189168,556119447448661883,436568626488729664,14649307692028443422,15339184524719164719,17922973347545598792,17562831015544324436,14357295407390760269,13640833122736257973,12446572484091965841,13493149182511370187,3487158151423369116,4292738660642452459,17500717731211494364,16130947341387619338,16112969405907613155,15049284689900926564,11243364972390309632,13893836159309073909,17706400792229465593,3048357606383937613,6850428036691845020,13033177601247170034,16076093015784538399,17364839957058599620,4552380501726010701,17304514996836717557,18021387963205667667,8356217298368831859,8355797839896171743,5618649489435761756,8354586264618504685,16979080341030532081,8443680766321549276,15901588908452011793,11300743104818504671,17996632532383655135,5617600369015101517,11257395916460843000,13942104281513944287,17671910867970875161,97836883]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w616,w3,w1,w5,w12,w49,w222],[w8,w3,w1,w174,w12,w49,w222],[w43,w3,w5,w174,w12,w49,w222],[w3,w103,w1,w5,w174,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 278 [13898593451397287467,12804509660324479410,13898591898917622199,1953345197046874545,12514688743855840348,16263028983035665179,2169346207155886848,10563484917355457314,12694481425413018004,15785888266331630402,12727507765707408171,15051794519706309659,4890942365868352186,8768071655565222206,1288077609707383582,10570714870776634896,9431296184404258091,3135315948146269739,12789707557244503038,10552540075143536130,3110595850758258873,8984812100485642612,10921483887111640953,2195802206416499007,16793391484917256420,6778018160899896753,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w303,w3,w1,w5,w174,w12,w49],[w3,w1,w5,w12,w617,w49,w222],[w474,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w578,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 386 [1347017301430927585,12889847619927485227,12879647196116500764,5601547671206683326,3326764079643700030,16337985286099047089,13596616553656401073,3124138437079381938,12962800273001145387,4486360258708681138,10572532538049540833,13043266934023842091,3117252978027011666,3147362059685735196,16261701505188047708,8886082741750261058,13050916578918458773,14650707787102872247,12489990665041959637,16529726527031054509,1590815635211018084,660669162316643131,10642297915253494501,12982543686136703833,6680293773466121138,4905567566473064830,3189028209714039192,13492300827388035508,2036914227704791425,11045518548067796121,15122832263900371348,12876288499314870679,12876964699361520450,4990123913545692226,1933185719966843984,337116056236967364,16491915855922187012,4689395188163206928,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := [[w566,w3,w1,w5,w12,w49,w222],[w618,w3,w1,w5,w174,w12,w49],[w223,w3,w1,w5,w174,w12,w49],[w223,w3,w1,w5,w174,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 270 [3106123836704951851,1021000689446467883,14029481203341142907,11158462691759273413,16419922222776199966,2227379847311732296,1485642596049890201,5632664553895593998,10439696948970312369,4471725759033912094,9120555872048821220,16336199492664495659,3116740205589900032,10489975931543871531,6633263221381510113,16231272197997326561,3524926658332139060,17370915506528401120,14628048863062207053,15068966080503132896,2293703648708989136,12779826942774923473,6777931393017774357,9085379897437591833,18080560654000929338,1415501449754029629,18126139179493613470,4885223328075249]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := [[w8,w504,w1,w5,w12,w49,w222],[w8,w0,w1,w5,w12,w49,w222],[w0,w3,w1,w5,w12,w49,w222],[w0,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 353 [16336573637596425003,5619298139499716452,12876932812590951246,2173934934216061630,144715395560369131,16657533964766035522,16117224945195306490,4099647083127158756,16445708638575976362,5618006524592042675,14865814905437432614,1021154167073218091,5616621084091671220,12819254387681405934,12961991130748166626,12819254424860586722,2180516159317867490,17455687508156366669,13218314168589688653,16335331792074683073,13050114194638291377,12804228184780421041,13958280055805891005,1955045451540574645,15788246089164617499,1016646994545544731,13672279626874937780,15790379723197886945,8552941691980640807,12982543733340614882,5751868296550792626,11742256050542161204,12858984492726219999,13104098168900623217,15788297460261837649,13668914966474061023,6867411856120930173,10326182151723611359,17644949932209067255,4571786662613499770,4808987741475107042,2590328719947248683,17644897546457183455,16078976521824248830,4910036584128311301]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := [[w8,w3,w1,w5,w12,w358,w49,w222],[w8,w3,w1,w5,w358,w49,w222],[w3,w1,w5,w12,w358,w49,w222],[w3,w1,w5,w358,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 372 [13712882707638659883,4967591520863385387,12876552382501597227,4468198905618350844,13198690559111454754,14050308221368823410,39120280186268459,18136000114664529851,7053398156657099043,13611249310450836703,4968282603357434546,2173902587564010363,12626719150838774831,4486181173259345528,14049796161332753378,12899962736215241191,16121497480216985666,32620311272690693,1969883204113083239,16419951355624182469,17802231676445025357,8598909906141787725,506509098703222533,12877004439637396999,13054575753531929938,12948889840509956791,16337985481913643954,12626719326629810001,16072877603840269912,12514692276080629253,4916714002106897861,6224734114432894011,4962795604378854942,12998760123389600703,12715831595708121778,878056993673212023,12876964800066438384,423271278375045875,11555659095383982840,6769954524912399685,4954791111703682224]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_62 : List (List Nat) := [[w582,w3,w1,w5,w12,w49,w222],[w8,w3,w1,w5,w580,w49,w222],[w584,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w297,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_62 : LevelN true stop_T 8 stop_d_8_62 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 349 [3110628531565764139,3326878861727489819,3106405242475612917,14030337654155563700,2173864758142481077,12746231735901897701,4304925703552267234,6703009067026267183,16335933395376976868,3326878861758881569,4675497336117064783,6713562324263467819,2441709555755461419,3326821073614155186,13703079776106738359,12992826780816256971,5525936392599751452,3110908911324900158,3130761220187953963,3166133845614099230,13462020333669939998,15182397141697282738,16346696785439128282,16117947533923335744,17641132720805280465,17843170592885288221,5553323147368792413,1964742802317407204,4811000275522174452,4917353408521679404,15790435024126616795,8377454745135985371,17444094411409923143,5148764325119734109,16091746271926121591,11537656933169199617,12982517751203672516,4912067384043645762,8882582014325900331,6648937871742078507,11537656898319658308,7016042450382617967,17574415124884226527,4497437]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_63 : List (List Nat) := [[w8,w3,w1,w5,w12,w49,w581],[w8,w43,w3,w1,w5,w12,w49,w222],[w8,w43,w3,w1,w12,w49,w222],[w8,w43,w3,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_63 : LevelN true stop_T 8 stop_d_8_63 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 347 [2441713942602194475,16336595935167440095,12827905142023173585,1020981082987024866,16335092054267966132,2387228739880464929,16700186239016559282,14636209215012332209,12687166903598060623,13588731796866023756,13111349755302650546,13596414738717092722,1347333932402879298,8264864157987412411,6770204659749030187,12860476309818632577,3130766044478579378,8617523097389070094,4806513992863938457,193956817816070955,8587196043433034465,8266201773290743595,3116094511146776363,2585099664996624654,16688561699620922434,16080994490764041729,16130572441130760469,16336532628710799092,2174003997060246342,3130769294077057929,11074736263721978121,152606837434860273,13703195928171530270,16266190400258065073,4701988212392943088,1089]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_64 : List (List Nat) := [[w8,w3,w1,w5,w12,w163,w49,w222],[w8,w3,w1,w5,w163,w49,w222],[w8,w99,w3,w1,w5,w49,w222],[w8,w109,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_64 : LevelN true stop_T 8 stop_d_8_64 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 337 [3420342414768301687,8871657334560749947,2404349679647037307,186753679664469883,8723034976248472126,57270913239324958,8583328394239515595,3322761381069762763,3393904593910142479,16078386707912438172,17976002986287986932,6769164712201882701,8601160424650946353,3324194315603245947,10945883966341787160,5627724422543416094,8634211444514035689,2443064390206152599,16666430759648228575,8490929581652532720,16823605329655461725,2513438372781025560,12819383357938308071,8636181816710641625,17644865261602812921,12715632586541758330,6590755776910597244,667292204475689307,35212511936083721,1042997891663413826,4819135143341526649]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_65 : List (List Nat) := [[w8,w3,w1,w5,w12,w49,w325],[w44,w8,w3,w1,w5,w12,w49,w222],[w303,w8,w3,w1,w5,w12,w49],[w303,w8,w3,w1,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_65 : LevelN true stop_T 8 stop_d_8_65 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 358 [17644865290259837415,538100541563014779,6590368137982189168,8752487462499081719,2515685775077663246,3348839298256966631,11077038258437955081,14639800092774752334,288479623733780608,3108604901621436420,13615753705862948395,3110673612867840770,6713595195946662779,12988910033587350286,842701080628477373,332082259257582256,13380955690338597662,9357228496657391090,3105702641871723483,1463611728153619355,3149985029358371140,12879719751641410539,14047486689755183810,16336728147950568927,15785639248473011632,13560108521943194411,13070817396915912269,1446160232646119650,1021080225696131860,17992412860382241460,18022332426995752898,4740914579693441474,15792855391738706097,12776525560775959775,423271239027507954,3117260805561840313,12748617266243506596,18281308203574894077,4727391797730018637,3270790321]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_66 : List (List Nat) := [[w60,w8,w3,w1,w5,w12,w49,w222],[w223,w8,w3,w1,w5,w12,w49],[w223,w8,w3,w1,w5,w49],[w43,w586,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_66 : LevelN true stop_T 8 stop_d_8_66 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 410 [12875879659379798709,2729058718745890306,292175609277673616,811813396731932432,8867030142190567606,12978279320525213264,17595572229717777735,4664407619019218749,1009947661942066752,6635151413106565051,13921292692754480059,13311287256239850741,11173872202904483869,1314809184570290619,5617017851567412411,17645098852771949470,5618750660744793584,940580293118611302,6467257429377703408,11244658434563179999,17925938150677419487,14069161652370235741,4463309187486517773,17549457870970200916,16077312342263338317,1855792834173209621,1575995644349034908,18212478620407938238,1235638901670461508,2728901127303192412,6629613067813674484,11601587074931744668,17436549699196686815,17996403760863183133,16981420442055998072,423126494000504827,11244944352575617472,17925938150677485023,15902134399170933085,11251484982551770079,1859166269200622815,16107581158375080348,1049354747618696768,16077452809159253648,1867845515024922405,576997445387334377,2168502911164610638,2728915911898412009,12455738439432765082,11389623111895462363,187]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_67 : List (List Nat) := [[w43,w273,w1,w5,w12,w49,w222],[w273,w3,w1,w5,w12,w49,w222],[w273,w1,w5,w12,w49,w222],[w3,w1,w5,w12,w162,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_67 : LevelN true stop_T 8 stop_d_8_67 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 400 [1049354734186711193,17431659949456301712,3355514449847894621,16078941945776216209,16086462242761115379,11395759685773466133,5524875144998785406,13519260800373365681,13957413603757530651,13266245622565663154,16264663970677372849,1994280453841990080,12473593675342699547,1016442294746618797,9286897481252135352,12762668634371264027,10522828793975439841,16204708017940777,1296117346290367707,725939440512417210,2430003439857672635,1983021241799391259,2013775303583200223,6771602473926269825,10489607668251881475,14671008009680063993,18212499659255958272,6769224978894893917,4674678193600052035,447509020184350238,6981720697001996731,5964203304717516953,2191269359475942700,3339710510176231739,6769074596838996825,6454697345598163315,17849301870849484235,16110816198645482333,5644062226751142197,6680344809696454091,6180537022685496604,4259474217454912965,59]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_68 : List (List Nat) := [[w567,w3,w1,w5,w12,w49,w222],[w71,w3,w1,w5,w12,w49,w222],[w43,w3,w1,w5,w12,w587,w222],[w43,w3,w1,w129,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_68 : LevelN true stop_T 8 stop_d_8_68 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 347 [16076536943684534757,2039667940102855477,3882036212131808540,15372409903575838045,5644789231753009882,16806077088881655286,10479487337159536209,12775775688259743321,3320579534674533907,11037358152081324347,8904530357713755931,8897874096404952473,14527162799692529561,9361204261580215749,16251314107926317124,4746962339516311938,11389623111895462174,17878892660107452052,16789675820165214813,6600475082768750848,5196758788751300955,3321550140959088772,10466100071720304280,16265614150632837502,16265697902291110657,2729051181478283665,16791962910095314588,2990687644533473089,14411534761358253900,4561152545228013044,65655039776176017,13227457558599388313,1995905632628818610,3315136738704010427,196167393]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_69 : List (List Nat) := [[w43,w3,w1,w129,w5,w12,w222],[w3,w1,w129,w5,w12,w49,w222],[w3,w1,w129,w5,w12,w222],[w43,w3,w5,w12,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_69 : LevelN true stop_T 8 stop_d_8_69 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 401 [6771195678570807785,7268696669472090578,3355514393622220440,425630150799825041,17863831790792401214,12436995936497545565,16193587539459460172,14454730580973173521,3208801399506596279,18243031360866884476,18258683040138016836,17906663173146271507,8973448764804357907,669149769654114588,14525874472298602393,10491438748203769335,8978375686026239481,8920245428881202247,1935334981736550480,15768452176824523852,1437919720102694074,1246577442780615668,14627915065651409996,16076238644168987103,1230592387827043141,14149738942450088772,5034899339177969119,16156943136590671359,17975095334648527745,684931944618522899,1842348138842939289,17985566974273511321,6187827544230667613,1465322564001729715,18139566967840956347,18211348898622052637,6769303169062246685,3429776293352083573,10932905079182178715,5034829321952356651,10797826306092654069,17878895351155917288,16198049478730108733,6771491451580619954,13481901377218502533,57154867936924129,6187829207404245249,12862916492954]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_70 : List (List Nat) := [[w43,w3,w5,w163,w49,w222],[w13,w43,w3,w5,w12,w49,w222],[w43,w3,w103,w1,w5,w12,w49,w222],[w43,w3,w103,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_70 : LevelN true stop_T 8 stop_d_8_70 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 365 [16824056877789345257,16221554363446402697,6193962095087970690,16797884421458646495,8072436273319385367,32062870240560944,106346822197824263,16650755541291819152,40779338753276816,10795578098833573343,17572803718192174553,11177380677490541198,14684850508243114891,14631445180932035552,11339795141650750641,11027355120362295849,13094625338494357020,547599819589347605,8623314850433603616,1689157145791067904,8761605267634841531,13382894316196304761,11699780723095378873,17334609014375702313,1437933487246635869,11030544693141773340,16078581806672746177,4550920419615604309,13004286315640882241,16073160011502267250,8136058794748702821,13481416761482305009,4701492204251898335,13014014908775685620,16072805980975072268,4702245117809857637,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_71 : List (List Nat) := [[w43,w109,w3,w5,w12,w49,w222],[w43,w3,w5,w12,w49,w325],[w43,w3,w1,w59,w5,w12,w49,w222],[w183,w43,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_71 : LevelN true stop_T 8 stop_d_8_71 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 330 [6814712718520598761,16797460980799476543,16801684123365599506,9361031893714397441,18392121708421974084,1289188413816236100,16810214479051743675,10932792599662796464,10788662034647579406,9502628795311041806,16077289820509963487,6772712213038626405,13459790240395028854,12841416188828022000,2025654193822667442,13459066719553898311,14431186093135217732,14247918945360524730,15800020573113036751,12982660103681644507,13383385136165157298,13143156751592961097,3102488525408586169,4558400266387634987,6771398305353313089,13010070606947782022,1020947914923701442,13597123799889797817,13527453369709046594,16130570104160902107,6770232629275046709,17603460558052084883,7830752991726310493,16090720655428508492,12745948691155927300,13310595775702851064,5628928562391539529,3116740225141269983,2136498366473953067,72050143]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_72 : List (List Nat) := [[w303,w43,w3,w1,w5,w12,w49],[w223,w43,w3,w1,w5,w12,w49],[w223,w43,w3,w1,w5,w49],[w619,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_72 : LevelN true stop_T 8 stop_d_8_72 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 408 [11155799022224840129,16253941090854429101,16955511713752292273,3117438695694343023,2067569018221105422,12766031442637585166,12817703402493755669,12748773263513137853,1216729578249407661,12817696499386540331,12876964799995228860,6633263255741314124,10491502674084731153,16955511710362088673,16236424380159826463,6770336362572879090,12817540364195140003,16115108656670933493,7927181844075976277,6770002184672436019,16072816374783009217,16126033522759439461,12728964696396593253,6633263219849498124,1882482370961578209,1509516642017219051,6769215567048323553,4195699100258525108,6770002757801758202,10835082228642214353,1949596181792617295,1957970153555303212,5963247609418820366,1016454635838604571,12806779070450506524,15767579164597929409,5900197295979344314,12758164914484339995,2996464991136260577,5881535714567985449,12952304215320942181,4275058878489272602,12948307679953424726,10]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_73 : List (List Nat) := [[w13,w3,w1,w5,w163,w49,w222],[w3,w103,w1,w5,w12,w163,w49,w222],[w3,w103,w5,w12,w163,w49,w222],[w109,w3,w5,w12,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_73 : LevelN true stop_T 8 stop_d_8_73 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 405 [12747173193365020903,12747347548013530748,6736079984450539132,7054077821524065915,16649380513869143650,6736113538534636434,13310872319290584699,6714439464706757095,7426008475185667451,835736855578777458,6771098671550767490,13236615134085363670,13190583127408687479,10923367914815453111,12685718310624926071,13539612645430761916,12546449122632972145,10787732518108381921,6482855926510407449,577167199251586850,17881666507467032590,16098202593571377776,13197620524678606965,13238250012644151047,8490921710584762596,17295581011995397981,6295456641228420957,13190875486986035097,1114462748492394740,12747334224274613242,7202575703260729092,5694308124024763983,7201697553124520182,8138369112478783177,10965868234633474289,10931055962629725998,17983374353472014715,16760530386354760048,5617976137471249921,10511624766275905616,17632919716628100575,14636145773765177712,13900692388052930576,12889743375149943185,11]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_74 : List (List Nat) := [[w3,w1,w5,w163,w40,w49,w222],[w44,w3,w1,w5,w163,w49,w222],[w3,w1,w164,w5,w12,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_74 : LevelN true stop_T 8 stop_d_8_74 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 300 [17754004893961445856,16696488377509634125,8434814521035775744,16183005148147572213,8493596378362525617,1084939999292809051,6714440373735780862,16532966964879260539,6320194828011812164,16696346915723113951,16696481986664445396,6455161668024798800,17574500774902740766,16671746263828456842,6935116117629013627,351106933830083040,17297898860210495079,8493508417365776973,16514272525048028675,10059787691885941424,6770453256253288059,13103141558292702711,16523259947794157799,8336558755376617059,3421495156228160303,5142536388504530587,2186418165235912937,3121141736663665527,4262760352891110879,6681008502172646267,9646438126467795774,6680335650078088691,17658989631232890315,1538875466340194397,61955375]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_75 : List (List Nat) := [[w3,w1,w164,w5,w12,w49,w222],[w257,w3,w1,w5,w12,w163,w49,w222],[w257,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_75 : LevelN true stop_T 8 stop_d_8_75 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 381 [12424748436036070904,7398337086203545115,7079079058636596988,14308021764211621365,14284034917038088036,11073361453908474234,8493678505174800795,14409708562051341205,16093539261384083441,8913464477001669236,13964186645504057260,13956001775534759412,17711440430028860437,3443940654818113373,16090425013393291979,15200119393930688901,12132123224963009339,9646449126372695867,17502760818457000795,1043594694211586141,13239656407805633759,9646564698475667031,16090037555092467536,8897770421677965189,5617771482811786902,6138013375063070368,13335415126811318617,3121751580752952924,1419080142765813989,17428672570878285086,5698553632108123485,13970926568393872724,6769388195487593154,3133145775112858409,12633356406760847147,14029206394212836024,6655241815935632049,7609022529707662379,1419729416663477803,6435691781676219158,4967827702646346905,9091433608089840537,5709245894217155313,1464679089176514900,17428]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_76 : List (List Nat) := [[w3,w1,w59,w5,w12,w163,w49,w222],[w183,w3,w1,w5,w12,w163,w49,w222],[w60,w3,w1,w5,w163,w49,w222],[w223,w3,w1,w5,w163,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_76 : LevelN true stop_T 8 stop_d_8_76 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 423 [2261478716531626719,8231999593329588441,18233946300322019615,17852546066146594571,10799517104187853149,5448094812935085973,8139329133752323483,13023301038516533007,6168618539331074484,16075702201572900367,7592493195617191557,6764679005921172980,11232252038119034638,13296278908069137935,5436113071304260290,10047796754773303115,13622815269477355403,14289791179369815949,7807935061461942727,1120089558965891551,6770922769464783095,13357104376648362393,17679082336888507211,9646476736204592625,16090283202917483198,8140139640152521877,14950679225158175611,16091910971542023676,9529041902263726339,18330740150911106364,14107261335683522416,13022362101019725299,7340668704506819528,14343807546335129854,2273176487408743603,14031393308087809221,13228724856672875188,13310123847577202932,8133330444492959992,7277418833379455442,1088756608622630367,6582898221276840391,10055231352813010796,16544348668780962533,6769162141345834353,12809675631671735594,2162827014262084583,13857003273998717414,16069098238652166886,13236607132618329508,2187207763223360983,6709936219900655375,3349360655802099067,3349373064660745053,17717399794613620237,8138234122944199261,16958892251753287181,1903453660217520405,17501285076441146591,16084990834152683613,17431567155124107413,23480950409821]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_77 : List (List Nat) := [[w3,w1,w5,w12,w165,w163,w49,w222],[w3,w1,w5,w12,w165,w49,w222],[w473,w3,w1,w5,w12,w49,w222],[w3,w103,w1,w5,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_77 : LevelN true stop_T 8 stop_d_8_77 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 409 [7426265721576773270,6437220542724682014,8905788528952545145,14651840787400560473,17772857083703690719,1108155256000211037,6322129948764626423,6680341655524702990,1536293579987995406,1035009556893485905,17374417531183004475,10969394393017046371,13242305110921903465,8140189007615896673,4279912744396147558,814576096583594337,11049951831906672889,8969923356920454268,11045945298300521369,8956524266876452683,6770615768782898655,14174815169052114042,356090306368265719,5436116395460676411,5436114494438182684,7201560798176827151,5700101039400312305,15768860669464921536,17559841775673086906,10759580186736387440,16540135889046778085,6653441475932942578,7198192985302740309,12889634658574102774,9120604114835005331,14174155970653673873,1505832981508471575,2193945772925575505,16249799026430578297,6769164890125100834,8609608665579222954,3348346846557199709,15687138725194078073,11176709279788527863,9033686120243565025]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_78 : List (List Nat) := [[w3,w1,w164,w5,w163,w49,w222],[w257,w3,w1,w5,w163,w49,w222],[w3,w1,w59,w5,w163,w49,w222],[w183,w3,w1,w5,w163,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_78 : LevelN true stop_T 8 stop_d_8_78 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 469 [7522847985288511977,7521034328027256982,11069666799524392472,6579188939879971195,13387616166580596713,8140739078847618553,15094794482226683787,6166999620633612565,13312541403340496377,17964324211818100921,17369984702686239581,9693479826200275805,8740182796802062438,8553707435028347801,17436189937300822431,1148971027526956511,6706276657602224375,10932415466992685405,5618404746349406238,7732110338350810641,17694895593260859369,17437392339142565856,6435113842226279903,11195369293654611097,13382684722439597589,10203865597737340201,13190886017887485455,1120662894563883192,13374417367025907932,1052570512753531769,13382762479513982431,5736390725423643064,16112596298269180150,17645373388610919845,13190967845870414685,6745087524705195961,11952442890726209103,17921993215300974815,13105346758013554544,1109285984305527227,13622815268923816119,9581070338789043341,15053017371523479119,13131485731278600376,10059312439359933224,10086759109813467321,10041723144478193423,6771356403657036741,6740634629381230523,10050762832676199773,14465314873036979260,16100649472265089507,15496671298712023572,5618438188496569281,5905288205599411083,1120142564888458527,12953417627657091255,6773167047456808440,10047804253757475723,10055163078211860239,17922270180536284751,15475426534610517104,17564461718802554353,153429612399472]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_79 : List (List Nat) := [[w303,w3,w1,w5,w163,w49],[w3,w1,w5,w165,w163,w49,w222],[w241,w3,w1,w5,w163,w49],[w595,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_79 : LevelN true stop_T 8 stop_d_8_79 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 326 [12746833182222323293,15496707497135558887,5618836547389231333,13033306605692774961,13310872350908689946,7099509755116132537,9684726606204396166,16842140964983244902,6772544656691935602,14258198911849455420,10114512767373041141,17984370528556004831,1297844910063300208,15066705753579518238,8897740870495573461,1218603672126069077,1035107690715137503,16561900595250617734,1107143400188829170,10775258379859322327,10982137732155754901,17503537348709496031,16112575418385902429,17954829131996200117,8871661729622629469,12745670417782090779,12818700410494824882,7039620661746184897,6637000026522103067,8582483715713473307,13131963380492807707,8527337677704639713,6196996174491617056,6862356912643505509,7305882467593940145,17056176034417522235,1438640]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_80 : List (List Nat) := [[w3,w1,w5,w496,w12,w49,w222],[w3,w1,w132,w5,w12,w49,w222],[w166,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w12,w133,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_80 : LevelN true stop_T 8 stop_d_8_80 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 442 [3110908838344880135,7366550086372174862,3160205268381033394,3133113545679141694,8102112827087876793,3122369687430089472,4807507617937849246,12514692110037490731,12478168743491099691,13597419188946424916,13055362741647990268,2507575656467385088,7089277613417417499,16096539158493142614,12716887969229944660,14652188092296887154,8984805417095252743,8920239361349896960,14749782377542496741,12514882398030003377,12482672345813310667,13027441247419229643,6680469076785698291,6772495419809581883,16651483138483270925,13198711791064740544,13220052099415793522,15525534489931918716,16584011199312460506,16646121221026722737,8956335280413075210,6769956860043402811,4252791919000925485,2746727803300874014,2157825405718021659,1881930846912700186,8136682876699829819,13869816574865931440,31656071248509809,17056457064093890379,8947468549131907760,13021227445212957515,13065440277018489788,4308639395421140308,15253946289455352779,12949472588560381114,17560868331319909084,21]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_81 : List (List Nat) := [[w13,w3,w103,w5,w12,w49,w222],[w13,w109,w3,w5,w12,w49,w222],[w13,w3,w1,w59,w5,w12,w49,w222],[w13,w183,w3,w1,w5,w12,w49,w222],[w223,w13,w3,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_81 : LevelN true stop_T 8 stop_d_8_81 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 467 [8626394886159447015,13900202983188455214,2731157156901887089,2423463532451343911,3348346459609294654,8491358276685952891,1881929297748296887,5448125156245343051,17631675024829029195,16096980244860498019,12704596812830017493,506381239944789172,128101931038847088,40534011602210839,8906103417030611465,10796764487726117008,2157826618633093469,1734510527437397786,11599219528578490504,63400082695459259,13020411287427702257,12426756007755038683,12451235584627985591,8966938504502979371,14433874745256320028,7064509516002736566,12745058902047530850,11171664282053480947,11208222846677109659,16544953219396881227,15688210934759143856,13021236621347500261,13248136408131039465,14750048230748780728,13822306729952312500,14029474546151575728,13961659977596729524,6596485530690041271,8614137697858380379,8906883642072714059,16108104262764879243,16108076197641056674,13309579062876354580,6771366225595905208,11208134885477423981,17430372685993188171,15411050801476255069,6476415330847821308,15836309331309716639,14726204195940028640,16091596625768635893,15411260043026019029,7910056172329221940,16099742570300425948,16076093629964863572,16076093089067421013,2157965153522285013,198565674]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_82 : List (List Nat) := [[w99,w3,w103,w1,w5,w49,w222],[w99,w3,w1,w59,w5,w49,w222],[w183,w99,w3,w1,w5,w49,w222],[w124,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_82 : LevelN true stop_T 8 stop_d_8_82 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 451 [1795099478751540201,9719399607079695081,17359086684316574433,6727664790563974493,10914806263627347415,12929636184807281895,9051700553311975604,10201208223493492043,10518473019107637535,5445407991869950788,5458629812555135263,11190183894652504940,2611956747033349517,17541409789871503515,5449623209555741494,11203192323371744271,1035252042827383801,11599219528481487259,5425591932967194443,16564110848008714767,6720484138904670705,8897865991986170717,2188178432606826315,5449630103639800335,13318473621896530763,5408350331194357940,12865521657865535355,12746514655555980152,5439117966809390584,13310968542017707403,2250756729132595127,5427388093031379909,5905543701396671371,16099309062579764299,14463507856767627648,8000431378804750323,17565005340857159155,4368760691486232374,3959988708385435275,5450469026985283467,5412867124895551307,5425583699514322702,13021235508900663179,14351875988770266744,6769388191191458225,8870773729328306990,13645655272204275227,13096949052332948177,13218541782907408817,16266261999167861473,2870478923292726773,17752611559330148978,8223774177999916583,14199624693604379426,15268855835538223287,14039098687224819186,12266401167632806071,805360269296788959,12144739875339]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_83 : List (List Nat) := [[w3,w103,w1,w5,w399,w12,w49,w222],[w3,w1,w5,w399,w12,w49,w222],[w102,w3,w103,w1,w5,w12,w49,w222],[w102,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_83 : LevelN true stop_T 8 stop_d_8_83 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 447 [2742423070588432935,4559686483025797700,17832255472634034033,16129632670084095990,2196633875067140837,17803842521434714564,16706086218771138397,4613010156406382145,4709458206920678414,6772709878016620977,6985334665762406350,3106127130802987636,16081718417350863660,15793488041505306947,4479705375460240347,13342789168193612572,17795862181034975090,6772709552782431711,206885196647989230,1021045591071122108,2029747029189046965,3110681310296612395,16069109434918067292,16564229523126025218,2586193120934746111,3131143174708202395,8582756944047096263,14533364254037966923,1851361370834230775,17448650446912052123,2260229663083668064,8355829887490258399,17831147165325948431,6771051120038108930,8968803144347739927,17994613853756627867,17973707087266438685,1955794759552630621,2507030284436103164,4739949950853051871,17850792171884096555,17625619676423439712,4554649903959383059,1129750038681558513,12493255596185404870,16139822178444145191,4701529081766683395,18229497961049751492,6772681425147098231,213311713044717482,17973714446609995231,16069680677585403741,4557993862056562145,5389332383908361281,213374818705517740,16069680675598229983,1081707192493997557,5291554676445279302,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_84 : List (List Nat) := [[w3,w103,w1,w5,w12,w134,w49,w222],[w3,w103,w1,w5,w134,w49,w222],[w3,w1,w5,w12,w134,w49,w222],[w3,w1,w5,w134,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_84 : LevelN true stop_T 8 stop_d_8_84 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 393 [2355394846811910759,17717011288272302627,8576959287022079601,536055571371020107,8198538169862223631,17296557535799572252,13832207506761358176,16121479828104247739,14393504881450157826,12704390759264063937,6982756229709608917,8139097441990600487,16072917048820134882,2193384390371275509,3311185757018648655,8138259567687690096,12819220314234876903,14535103353993621513,13381900504311819767,8083393641630387129,13477759738928151312,12704509898458627453,7414443542786897883,7426262891175367093,14186181474557573918,2049233991943325442,16172549921329412021,7202070971593800560,1092983082958482933,12704406314482447543,16532979100310376051,7922871768462521265,16509160242478638416,15374264749627464401,16408600515320198074,1091653856899039345,8519445329816281703,13074061726826349791,8092687538331299959,495208356683710543,357757853192057079,1105368981774921807,16085552022863952727,17502975224315234566,118438660]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_85 : List (List Nat) := [[w98,w3,w103,w1,w5,w49,w222],[w109,w3,w103,w1,w5,w12,w222],[w3,w103,w1,w5,w12,w49,w514],[w3,w103,w1,w5,w12,w49,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_85 : LevelN true stop_T 8 stop_d_8_85 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 355 [8140084764240920354,13021612188164833143,7202576641429791929,2587079533220571633,11411545205332209518,8626587324276142311,16680061397496092119,8409600715514076658,7924018344327085086,11599501003572514720,13597687031701261131,1016877891991803860,17409046227743858585,16298089576711035140,1016729057504214529,16686935422608455655,530148873544525712,16214565804723362590,4477676613186516403,1298992016728662095,6769164357500346635,17831395035521804206,8601133248674193156,8243240083693561265,8135109903895252750,13381900158084279342,495251214434678724,13093288863745030588,17394011036670276789,12759191546854394793,10916363928867860933,2717273817341632743,6769164357500350104,538100713036769262,8207169818776510064,8135109905956632878,12713480994871633335,12690749823321503925,2058643889774462389,1858457]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_86 : List (List Nat) := [[w3,w103,w1,w5,w12,w40,w49,w222],[w44,w3,w103,w1,w5,w12,w49,w222],[w183,w3,w103,w1,w5,w12,w222],[w303,w3,w103,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_86 : LevelN true stop_T 8 stop_d_8_86 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 459 [3694089691964924771,1084893050573075460,3130761161846798262,17847780745943584555,3315910997001002336,288494731130279687,5417338049157679886,1648241657512853583,17366262084519337024,2355576448546528004,8093057689067390837,5406539870431180551,12832689911922541024,7161668278866473221,12878817469347339779,556117248411417282,13238255998123751344,1009965216649121289,13023206954649051211,7925123546546287801,8955342217845453873,2159271372916651972,16108047128231449753,16268434378589508630,5699508419064793920,8999087022663905600,14976667611455414140,4629128464056995799,15548613631699836925,8668857265551820223,16095686920306056692,13981108381104458997,11249417623569389303,11212870113433487071,11184230051673851103,13219718272749823455,6628557535277047289,13385225653813101023,5312490400519036409,6583026371590993051,13969991693964526047,6848738775673171449,16072954940002798365,13950915092756043798,13380491752325781782,2025664747927456532,17996025732918942811,11838197680628715101,14720865267488193099,14533368579087883147,13237410580198075210,13382930107359099321,16072954604961642932,5697418133123634628,1229019897042418864,11194616733870912587,1325691932619867]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_87 : List (List Nat) := [[w223,w3,w103,w1,w5,w12,w49],[w223,w3,w103,w1,w5,w49],[w620,w3,w1,w5,w12,w49,w222],[w109,w3,w1,w5,w347,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_87 : LevelN true stop_T 8 stop_d_8_87 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 449 [13527418126513978161,1648195890067518913,17371434577087650842,12782325775456926051,14245182882967133113,14894278052728128945,4450419817767132669,13857644157119247324,13267465939009658637,5618734102990501301,16113033246453129096,14176757542027128853,495202474475442393,15438140705871338501,11247393584079311056,13863189170878832113,6563346747892917241,6437667412316430,17705936449174705887,2255003163371199361,11649116892676875704,1648222882521422495,11267067240757947900,10511803924324883103,13092432447146142193,18288759663912142533,15901588036609797725,13267505227153506810,18295274906498744549,9177756691899092829,1712739619652433375,1217574280122724764,16105423913602482673,13957149693699012374,12876269282399535537,8870773729328307073,1982061856017200923,1971480820377656237,9431022620770151707,12758165056218213915,10522828791449002465,11034251820328335657,10068777778796048387,1014207165079730705,9874998774269151763,10610279797922982281,10939693952897683600,4665472887128620313,1462566928206824459,10504395665334987080,65611793532229916,14136250231521611328,1178568806079164865,1070]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_88 : List (List Nat) := [[w3,w1,w5,w347,w12,w49,w222],[w109,w3,w62,w1,w5,w12,w49,w222],[w3,w62,w1,w5,w12,w49,w222],[w3,w1,w5,w12,w168,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_88 : LevelN true stop_T 8 stop_d_8_88 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 452 [17487955332174678424,3110877021193568877,1504006238233484076,10656282534680931917,13898866849798892331,495195369425191601,16073367821640877211,12982517650809262098,13236328555331131362,13236838134820496055,12474455417845197634,3124473581969091501,1013330668551406765,1446785945290614495,16808253131426728260,15103240374270363905,16104168616554007335,10503308539917274644,13961659251649092636,16824703967697419191,8970045183156676867,14419308035199590843,9560167395675455426,9530531384030935172,2060305055065289535,362465763038806473,9015152866218196149,13933040874453447487,11045529757163046346,11064603147163793808,16074175962687293851,4845666619927139057,17414309367384325902,17428872301200560749,515344493614927378,7286367457449689531,17753964771571512549,7006244699931351581,5805307891003143089,127643755585689902,12890877987378501897,5443491915124558684,16518019333180066635,14651760371434413233,14244231778991362501,2067499319594173781,15163]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_89 : List (List Nat) := [[w109,w3,w1,w5,w12,w49,w569],[w303,w109,w3,w1,w5,w12,w49],[w223,w109,w3,w1,w5,w12,w49],[w223,w109,w3,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_89 : LevelN true stop_T 8 stop_d_8_89 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 356 [1049591291859353833,15053573527046252925,16838130365896317333,166061270580076161,15672820539425577819,16553277689894563479,13241110792752181696,6582857349350278581,1280624404403720208,6635422460654182748,6564297263005348577,2043258033591738638,16217000059200254433,18068743731714847409,1707112521165525613,2218950410400307633,11940644758970149451,14663185770115502350,17056340543256506849,5430034154575475776,13933040101430793665,16253941090846715413,2043258033393744820,16216999578163917281,1252684527700176368,1518137958175149325,16365544617620081934,2656985176779653889,16261458052248876466,12758234979227787016,6582998202664930053,1567534275690694687,6579223703364656142,1034598570616021339,8245511343058055393,2281700182503989009,16076225983898865144,9364585675405269956,136272731]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_90 : List (List Nat) := [[w3,w1,w59,w5,w12,w49,w325],[w183,w3,w1,w5,w12,w49,w325],[w3,w1,w570,w5,w12,w49],[w598,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_90 : LevelN true stop_T 8 stop_d_8_90 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 450 [17995274777526013851,3116468681100169517,5448146069409754011,500021926802160655,13170864001662278491,4582895972367267520,11077490450686778267,7376316651404582811,1102145786987105099,10024550544319575228,50660270901247579,16108104263451062427,6649222144098303014,5424672923155459164,1034428191780485951,14323358632692342667,2254978894174848250,14175167154654078665,3390631925956855222,13225709530229160114,7924287553590685176,8884210477990541282,7924285531043917963,14179242851505180610,16114993034542106053,10033032668264312886,10029250235873091807,16070801360999627851,17705255580530569587,14321647766901570566,16072937967168565427,14175277480548808549,16554395362474063027,12746797388264048368,13557769517606347764,7812703614992314597,17632918233088147276,1733312758097538129,14246787526210579531,14035657945662661617,14717303504421792911,12435931674884515039,11068609476119083737,14527374008063188317,6706825172622889189,2066057444685843726,6722937789062470988,1016566356521134878,13958822072104960439,1016454635886657970,12806779070450506524,15767579164597929409,1954046696627483066,13118452880379077915,2451476623571755489,13670113865764155456,13669465780889237074,7184664471711628722,4878844726590454629,281540]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_91 : List (List Nat) := [[w3,w592,w1,w5,w12,w49,w222],[w571,w3,w1,w5,w12,w49,w222],[w44,w3,w1,w5,w40,w49,w222],[w223,w3,w1,w5,w40,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_91 : LevelN true stop_T 8 stop_d_8_91 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 374 [8079020981033812199,7224372066825450162,13218314178636702643,17687741823150372786,14347358420241344475,8486853575017590897,16091897060335999703,137078375673920117,13525350592813380907,5776942929922538674,5996225948377481296,14035909938586010683,16335742080248261778,13373324412341893520,2021720105054787511,11158470261657801161,2204682275946010972,2656983172857901752,11033304061122733126,16857094286722045333,3117247761493301527,22565350884971188,4491265396897546580,1032544417140641360,16149480955229076347,13237174548000072369,8876039486294177239,3349303919497665915,12818005588296170333,13101226084214887143,3954017592252879079,15279883900154859734,16097830375295824096,18354065336492053046,5617831959819396925,3953880076155936677,103003404734779731,18126139179209132224,17679879086122917772,37741]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_92 : List (List Nat) := [[w3,w1,w5,w12,w515,w49,w222],[w484,w3,w1,w5,w12,w49,w222],[w601,w3,w1,w5,w12,w49,w222],[w3,w1,w115,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_92 : LevelN true stop_T 8 stop_d_8_92 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 427 [5052570676422270979,4268922906832192539,17654158004154223462,524958842199856989,4611937463054647369,14157957253947478708,4806101849860453041,13899327929838748340,2250485958582752577,7924399731054813017,6655269860255380867,5372581371696137668,12804493239860126388,3121806767565803746,13098089164171293739,3106932727886296514,3334956065443013918,3337698048220740411,6061385376684292064,1032419811421797198,13236562051038557979,5963249355451380417,1953451848238836494,14249866111917366044,16265553598366466485,4475203991020378978,6219473294684643766,6918130461491462688,13453305143374104149,7305882467594914765,18141543437507933755,3211544725961817152,64598955579445689,3321519525985222661,6436463060817874518,10470481907425383769,8905790384944806670,7924500790118787989,14527153247662229939,5787316482285016517,16265621665125874864,1526180417848593153,47918]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_93 : List (List Nat) := [[w3,w116,w1,w5,w12,w49,w222],[w170,w3,w1,w5,w12,w49,w222],[w44,w3,w1,w5,w12,w171,w49,w222],[w3,w1,w5,w12,w171,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_93 : LevelN true stop_T 8 stop_d_8_93 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 423 [3202184366599094503,2747760805811724775,8624929176772033334,12634698909545051947,8196805839352703864,6662448684314593052,16668076220561075575,11170422542420928259,11173091730571107197,16163424581728350155,13248661797066374064,1968852780124451772,16100902839072150901,5905718906893721142,12489990665041959637,10950008084233314477,2161978192955139652,2180275483784905445,17561757381228247867,10600897053455676269,13043837828797315899,4264438317644516948,16581785788005833279,16164457992174826690,3133145774462141366,8884541775809326252,16522628767184943948,6722883948834059188,18257596482024323854,14034935509779048004,10949222522765992375,4294171902220117215,16091365887146937190,8415265609250528885,12724907561969482896,5423834441143595011,7922988738752398459,14174037744761652244,5416512880526510916,4274467253681214549,4259932761886946591,4277376606152706989,19223054847421772]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_94 : List (List Nat) := [[w44,w3,w1,w59,w5,w12,w49,w222],[w44,w183,w3,w1,w5,w12,w49,w222],[w44,w60,w3,w1,w5,w49,w222],[w223,w44,w3,w1,w5,w49],[w333,w3,w1,w59,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_94 : LevelN true stop_T 8 stop_d_8_94 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 420 [11217511939138325420,8870996503482053957,1016762568079095732,5723138733665809580,18186743408246834888,15842331792569343758,5311068532504543404,3110715736929421236,3119722936184198267,12746360440033031211,4847807371301636804,854359203635695374,3119740327755045643,4570111676703163406,15792825050881902282,6320715089862373419,16560500764246216235,16091907847351677616,13669634490225245763,10037199256134662333,4955279977747458891,1032525285756391924,16502285433833856028,13065440718268458928,6796468080872904631,8887057073890985302,7052670531660373294,7227473519744968260,13105490838660283150,3349304020584224695,6736079984443358045,16200933158345842299,6824760130466090245,1159762621452121835,7923254571704381461,17313771400846020595,16099175557610284141,17789867190378259442,16069359002719221480,16072941363563269653,4919177633098953542,805030577876802476,8389632465121856270,6618969534840417452,14246498359183371436,4903042588333883359,4759176690209717756,11212738344795093700,15793643135565564683,16432239890122466476,9542558483738926576,8954294691247579615,11]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_95 : List (List Nat) := [[w604,w3,w1,w5,w12,w49,w222],[w3,w67,w1,w59,w5,w12,w49,w222],[w3,w1,w5,w154,w12,w49,w222],[w151,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_95 : LevelN true stop_T 8 stop_d_8_95 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 361 [13958641081629744667,12804228189089087921,12876274783504519607,1994280178980860609,12473593675342699547,1953228400519682989,5754841777892865871,1018951558704012871,7944547702795264619,1038978212456303371,12983231685162845919,841059374080082096,14145771016563067900,12772009296649277391,14613414292774320836,6586881643268666554,5023126322328595628,11189578076340569870,5387512116180868878,16477677412824689678,4696678348312431296,5712498648403560159,1986619730707119118,1433338763095544521,9121019119487195182,196219475263753873,6455832129695769630,14491621080314779033,6671455892696279953,8403171623689891225,7922314923117128734,2049902177627006725,8871652933894633399,12498739965849679739,8852624918405995639,16312105960495936030,13785083252289191488,2157478496040803832,15001459703360708591,13790354080371125748,3850003817385258488,75793790395469]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_96 : List (List Nat) := [[w71,w3,w1,w59,w5,w12,w49,w222],[w3,w1,w5,w12,w68,w49,w222],[w3,w1,w5,w68,w49,w222],[w170,w3,w1,w59,w5,w12,w49,w222],[w183,w3,w1,w59,w5,w12,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_96 : LevelN true stop_T 8 stop_d_8_96 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 386 [18431756318504889516,3743806807358063981,12422456047663295563,13278264588666620844,6583044862419323589,14974403133366092972,11194081675802088602,5527123704684142350,17790359910222807264,7924322511499396461,7286333678664344741,4810096380543854053,368733197505870654,13177696821804597989,6319988799964467203,4676216242016072988,17560068352761901541,13050395727852057965,6655288204496393554,16456156629998389973,5060827061850883410,265783060385300544,4614274130212232688,14142927102090536021,12413208229795091909,6259893173007158027,12991712218398247628,5106882694785746103,6605774071777641905,14971178883809061979,11190120225234488015,12746377915283032900,16493710096080006724,2066323319034693568,6980345412659849998,2223418511603762421,16077528642378157492,5599576246707928899,16112505262388511967,6772111587149739925,16123570516599462686,6980398372607341920,5021764665055699397,16094557878473137707,17681378382261118304,5965421]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_97 : List (List Nat) := [[w303,w3,w1,w59,w5,w12,w49],[w223,w3,w1,w59,w5,w12,w49],[w223,w3,w1,w59,w5,w49],[w606,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_97 : LevelN true stop_T 8 stop_d_8_97 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 450 [13886505643355724652,5389338473826536138,13962783625906410588,14175861308892304821,6565153442507125942,12415790638137263132,5423093391414939316,12992244123896184027,14128042808498341301,13020163485055759034,16463824218100554569,3116740220829321922,11592084207646256196,14149002996338767282,823161409135150326,1616220861302634575,4290906166134329196,7798973370818391108,13899721194437643436,15361205216136512950,9542548645487702383,11848399761428755167,8037954243522376047,17951091898954413233,17951227434592333885,13267465934228620605,16133140677595887029,7922490212626253956,7340740451320590741,2272450811543024824,6593825242256072185,977831634721578843,17951266123597777933,976238728126522733,17633879479941603085,5419077168377138321,16105418611880844172,2254929416800223062,5729975966110119624,9581059004369794760,7801506658517436495,14467471096832967772,5971610770548229366,5106825742421792510,5106955445765615097,17926804553612334843,17879109494264831766,13946689606822322049,15339007816261529080,13094250647261857987,463299148957581813,17879024831869335583,1986570237476800109,12808995739975923470,12805171153286050497,13668902889043583415,13096949052332948177,2169364692736856497,15807102369765465643,2500256585530150427,15789099889050979166,13669182100596316971,13884799698218103485,7412659366835122903,795779431639414451,723836]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_98 : List (List Nat) := [[w183,w3,w1,w361,w5,w12,w49,w222],[w3,w1,w361,w5,w12,w49,w222],[w183,w3,w362,w1,w5,w12,w49,w222],[w3,w362,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_98 : LevelN true stop_T 8 stop_d_8_98 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 409 [14030054117778569259,3117261367737723764,1070655748988145963,17127397949545307980,15799757026077938416,6771608302072507355,10035217810190142427,3137755301297940191,13215495675336924188,2025566265126372548,13093308565123548596,15593396136319181493,10685466174350061041,10577185783303319192,16177689315559786779,1046032708793530499,5661555491015983841,13190640400122977936,6438312444808049090,2060838691797571513,10792253748830346393,12982473308676921692,2162485465107737410,14029324009536610561,3119936997541424020,12877133575059942220,17127397949684630738,4909853732806934000,5416453883665570779,5498005012986912588,4739903227379916619,7828371902290992156,10799503448985000780,7923128668101762554,16315962019675849809,3310905162472328075,207137467801984929,1977855285896048116,1018572945227674311,16299637851030029279,8197309721627124403,12819223033184484217,8304481337877624759,15769202119369586605,16121019634695416698,206899996030566325,13380961616622939633,13380961650089405250,3311503894704812729,206954673926758305,2841195233110617584,4686870760781]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_99 : List (List Nat) := [[w183,w3,w1,w5,w12,w487,w49,w222],[w3,w1,w5,w12,w487,w49,w222],[w183,w3,w1,w5,w12,w49,w572],[w303,w183,w3,w1,w5,w12,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_99 : LevelN true stop_T 8 stop_d_8_99 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 381 [3119915932633445931,12876965043101191006,17128231387903870130,13668633442678428144,13672282244509552048,5443524532751352040,3106405242475613003,16077377829278495758,14246491750634636150,7052712176845767878,5964203373511453483,4918860951998311438,12875806982890828006,16182964966838691074,5959024453979472822,3116986511390419835,16335896920666124980,6086297393053376337,15767635680194548213,4880447738872159322,12745959631058387892,1034504163147440829,3124669295589285163,2223561118214059051,15802491447776321067,14821597454701645300,13672278372628084420,10036470441506550242,5506860472387001179,2187389384678845323,14204154512523136555,14246042699600021190,14821554996188931505,14323902809488863414,13169849976070977972,3116989784433906164,1021150722205149966,13236836755504685745,15799386944785528002,5600858488346389278,12746413293431551195,13382649378949477570,2173906404306012340,12996028490364889932,17845]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_100 : List (List Nat) := [[w223,w183,w3,w1,w5,w12,w49],[w223,w183,w3,w1,w5,w49],[w3,w1,w573,w5,w12,w49],[w607,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_100 : LevelN true stop_T 8 stop_d_8_100 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 383 [6299960575155723372,18116921351776001132,2256849556214953247,5906126175198115525,5499447991947674911,7790201632795135579,13744914318474010619,7921855796281241087,1688285153117319574,17662850617272110683,17725037042652755821,9363213239074919277,3314564386357466847,18428647346233342826,18024495676829982545,16105434894021418833,17705258947792991603,6773343147974921857,18344814200261397414,17879099157249384273,5440902638400659821,12990315718472873247,17358490718607376308,17632126595093977985,1733306967412993153,18426127684690730092,1733306967414020109,16099374082029576044,16099519209621287296,3314568811041440128,7412920502637558749,18093887561169502132,17358476562402799089,18425281065307791233,7439374972301834797,16726187989680388127,18115131349514669552,1045386749336280961,16815176505363556063,17887837155586839235,5618681326596563789,16793462958630037869,6705118418348726995,2188065286926175502,12818685301503003547,3102447364942142321,14203318316757101339,13957431189879046577,14249866111917470130,16265553598366466485,2315942806240829014,265724520458183936,13021706787093488176,4255421852567253168,13131200617442577238,17631786827046678004,12143135797549]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_101 : List (List Nat) := [[w3,w1,w465,w5,w12,w49,w222],[w3,w142,w1,w5,w12,w49,w222],[w3,w1,w5,w227,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_101 : LevelN true stop_T 8 stop_d_8_101 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 352 [3213730511699765641,16503025780824773049,9694116072743733249,10386953437972882145,1722990858453211481,16801684160911372521,8897873835710830512,11158085417861683129,12731022595841181129,2169062740057916756,16236287340694929488,512129182399886514,2184353994202051271,8519445329754612256,2051243878181710654,14374214266623477532,6655325936268287089,6045809249007138247,382839434726803175,265963865785441867,13217489521917035781,5425642579157103541,12804545961894038331,3174522256055823858,5617355729441008683,3126551157379622083,13343650950207944494,12705118402342514162,12682387995302576196,13238861843078534882,13236837700548604354,13236837704559409074,14029475637175702194,12949271994344584645,6878930995332729684,996]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_102 : List (List Nat) := [[w3,w1,w105,w5,w12,w49,w222],[w223,w60,w3,w1,w5,w49],[w3,w1,w218,w5,w12,w49],[w3,w1,w446,w5,w12,w49],[w3,w1,w218,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_102 : LevelN true stop_T 8 stop_d_8_102 := levelStep_fast (nl := 1127) (nx := stop_x_7) (decHints stop_P 379 [12881617398117654531,5387085843795325364,5432542593455904356,5444980275518596667,5955411617025542407,1029917193254778032,4739225345896539392,8884225758713301883,5425531656204012347,12988914913504877660,5425511605377633860,12949174163319575732,17632792886140335284,6560914819120844061,948128624367656461,16092783257607543822,18353679992518212371,1165691187679327905,5472838874297135125,7923161289778493151,7981187093115047192,2267349073292227295,2263093289996733944,9363003819980312056,10961580466623241051,16199984612874403480,5618255984155692288,11228845584364464371,17950800080514452766,15125682868378513773,15049074545633448144,63289111511407312,17964602100051660813,1012466456899018644,12883307298641656240,16202473486856405946,13895104442794130930,6115795164767473148,13527345689148502973,1012529666374818745,12469638734706097051,13464303700062691085,17357106892562875587,5524875144999035757,16743988219705503245,16109628488089357810,16113490337849056980,33616439778013798]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5))) ++ ((stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)) ++ (stop_d_8_9 ++ (stop_d_8_10 ++ stop_d_8_11)))) ++ (((stop_d_8_12 ++ (stop_d_8_13 ++ stop_d_8_14)) ++ (stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17))) ++ ((stop_d_8_18 ++ (stop_d_8_19 ++ stop_d_8_20)) ++ ((stop_d_8_21 ++ stop_d_8_22) ++ (stop_d_8_23 ++ stop_d_8_24))))) ++ ((((stop_d_8_25 ++ (stop_d_8_26 ++ stop_d_8_27)) ++ (stop_d_8_28 ++ (stop_d_8_29 ++ stop_d_8_30))) ++ ((stop_d_8_31 ++ (stop_d_8_32 ++ stop_d_8_33)) ++ ((stop_d_8_34 ++ stop_d_8_35) ++ (stop_d_8_36 ++ stop_d_8_37)))) ++ (((stop_d_8_38 ++ (stop_d_8_39 ++ stop_d_8_40)) ++ (stop_d_8_41 ++ (stop_d_8_42 ++ stop_d_8_43))) ++ ((stop_d_8_44 ++ (stop_d_8_45 ++ stop_d_8_46)) ++ ((stop_d_8_47 ++ stop_d_8_48) ++ (stop_d_8_49 ++ stop_d_8_50)))))) ++ (((((stop_d_8_51 ++ (stop_d_8_52 ++ stop_d_8_53)) ++ (stop_d_8_54 ++ (stop_d_8_55 ++ stop_d_8_56))) ++ ((stop_d_8_57 ++ (stop_d_8_58 ++ stop_d_8_59)) ++ ((stop_d_8_60 ++ stop_d_8_61) ++ (stop_d_8_62 ++ stop_d_8_63)))) ++ (((stop_d_8_64 ++ (stop_d_8_65 ++ stop_d_8_66)) ++ (stop_d_8_67 ++ (stop_d_8_68 ++ stop_d_8_69))) ++ ((stop_d_8_70 ++ (stop_d_8_71 ++ stop_d_8_72)) ++ ((stop_d_8_73 ++ stop_d_8_74) ++ (stop_d_8_75 ++ stop_d_8_76))))) ++ ((((stop_d_8_77 ++ (stop_d_8_78 ++ stop_d_8_79)) ++ (stop_d_8_80 ++ (stop_d_8_81 ++ stop_d_8_82))) ++ ((stop_d_8_83 ++ (stop_d_8_84 ++ stop_d_8_85)) ++ ((stop_d_8_86 ++ stop_d_8_87) ++ (stop_d_8_88 ++ stop_d_8_89)))) ++ (((stop_d_8_90 ++ (stop_d_8_91 ++ stop_d_8_92)) ++ (stop_d_8_93 ++ (stop_d_8_94 ++ stop_d_8_95))) ++ ((stop_d_8_96 ++ (stop_d_8_97 ++ stop_d_8_98)) ++ ((stop_d_8_99 ++ stop_d_8_100) ++ (stop_d_8_101 ++ stop_d_8_102)))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5))) (LevelN_append (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)) (LevelN_append stop_l_8_9 (LevelN_append stop_l_8_10 stop_l_8_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_12 (LevelN_append stop_l_8_13 stop_l_8_14)) (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17))) (LevelN_append (LevelN_append stop_l_8_18 (LevelN_append stop_l_8_19 stop_l_8_20)) (LevelN_append (LevelN_append stop_l_8_21 stop_l_8_22) (LevelN_append stop_l_8_23 stop_l_8_24))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_25 (LevelN_append stop_l_8_26 stop_l_8_27)) (LevelN_append stop_l_8_28 (LevelN_append stop_l_8_29 stop_l_8_30))) (LevelN_append (LevelN_append stop_l_8_31 (LevelN_append stop_l_8_32 stop_l_8_33)) (LevelN_append (LevelN_append stop_l_8_34 stop_l_8_35) (LevelN_append stop_l_8_36 stop_l_8_37)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_38 (LevelN_append stop_l_8_39 stop_l_8_40)) (LevelN_append stop_l_8_41 (LevelN_append stop_l_8_42 stop_l_8_43))) (LevelN_append (LevelN_append stop_l_8_44 (LevelN_append stop_l_8_45 stop_l_8_46)) (LevelN_append (LevelN_append stop_l_8_47 stop_l_8_48) (LevelN_append stop_l_8_49 stop_l_8_50)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_51 (LevelN_append stop_l_8_52 stop_l_8_53)) (LevelN_append stop_l_8_54 (LevelN_append stop_l_8_55 stop_l_8_56))) (LevelN_append (LevelN_append stop_l_8_57 (LevelN_append stop_l_8_58 stop_l_8_59)) (LevelN_append (LevelN_append stop_l_8_60 stop_l_8_61) (LevelN_append stop_l_8_62 stop_l_8_63)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_64 (LevelN_append stop_l_8_65 stop_l_8_66)) (LevelN_append stop_l_8_67 (LevelN_append stop_l_8_68 stop_l_8_69))) (LevelN_append (LevelN_append stop_l_8_70 (LevelN_append stop_l_8_71 stop_l_8_72)) (LevelN_append (LevelN_append stop_l_8_73 stop_l_8_74) (LevelN_append stop_l_8_75 stop_l_8_76))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_77 (LevelN_append stop_l_8_78 stop_l_8_79)) (LevelN_append stop_l_8_80 (LevelN_append stop_l_8_81 stop_l_8_82))) (LevelN_append (LevelN_append stop_l_8_83 (LevelN_append stop_l_8_84 stop_l_8_85)) (LevelN_append (LevelN_append stop_l_8_86 stop_l_8_87) (LevelN_append stop_l_8_88 stop_l_8_89)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_90 (LevelN_append stop_l_8_91 stop_l_8_92)) (LevelN_append stop_l_8_93 (LevelN_append stop_l_8_94 stop_l_8_95))) (LevelN_append (LevelN_append stop_l_8_96 (LevelN_append stop_l_8_97 stop_l_8_98)) (LevelN_append (LevelN_append stop_l_8_99 stop_l_8_100) (LevelN_append stop_l_8_101 stop_l_8_102)))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 405 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w6,w3,w1,w5,w12,w49,w222],[w7,w3,w1,w5,w12,w49,w222],[w2,w3,w1,w5,w12,w49,w222],[w4,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 405) (nx := stop_x_8) (decHints stop_P 459 [11493343968348630828,11495573784854568827,17832982973968227570,12532243395112978599,12514815850917420168,3231882363033034284,3183185955039403822,2512853298054225774,16104766201088935818,13319668409201888546,16983933977256392846,10367899807941597688,12300190395017451773,12905613500179559135,4177663675944078846,12902248585944034283,12648625299786592044,16101263622249594109,3310625796215912498,14879808703765655715,1936184586886300081,18353788842870190815,16342559385503730701,3310922807540194035,6697501549879241732,4247031859922139433,11091132776408126105,14672373134655332575,11312619948289805056,16966236209602945003,1013521984112079051,9159968418308834015,1958130096845875998,17476484140594307215,16130621846489711661,1980418234229308738,3314000346284408751,1971552836234636037,12618572330396543836,5971559992517649089,12641089742271857345,3310916427315331786,17466417301977874245,3313153901702541912,13811131285041229701,18283717129224977854,16116973194755955544,13788040257683241810,12321095273801252529,17694549472060527327,3111051601388759978,4319599597866396831,3310535913077673516,3133247445171907366,3311302597507572447,6658059675569613654,14617241555964799836,17790004469248612850,16341419958572185133,17488236351861296626,3126306996176983597,16993820771046193279,18356600817979228095,12982741028031725563,16139760594984840002,12786527777490645106,8277611676780395518,1385367274962611]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w1,w5,w12,w436,w49,w222],[w432,w3,w1,w5,w12,w49,w222],[w432,w1,w5,w12,w49,w222],[w176,w3,w1,w5,w12,w49,w222],[w176,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 405) (nx := stop_x_8) (decHints stop_P 410 [8897711479726568159,3310676519243117279,16696488377487913079,11167149746168128198,12882465172257075935,12740938092469793479,14660025119190494711,12880549702473856994,16094865470444753607,14862687312728230450,16121820337106529787,14681878680874176370,13463424786704899153,15544092508245312983,13839047642584369882,7124428718020096226,3196418714911171271,12818027051982479118,3312318018035507911,6736112916217363256,6354007003951492731,15125258546753958751,8866776755897165749,15053202052232187150,6377905558347900853,3888505682404147935,15544099909177716213,12753333056080766901,10583193574951483319,7961059551233662720,17536780751409877727,16696481986626379573,8888689153360244947,1957970913546427662,3665678691539663487,7705869721232208059,1984167622675193627,589392905590737787,795920365752449803,12514671426547702876,3171710550195490604,9668648831747809038,3196413217276366380,6853964453032762446,10583224459641086662,3599177843756687147,6627378847846142687,13141264427324929631,11736127938605573621,17704673639558558194,17501487006555770469,7651037313716935213,6862954061376648799,17988185646240481734,16125751974546090541,3602777309509975458,17488285610860917471,16097542583173193579,5417256816212308914,17848573924648268511,12889191280305954609,3310956941066318330,16600227741964393419,16135040612212012464,12736988085291712434,16268604679469819381,3310680498319928818,4475552512446193468,29476447]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w178,w1,w5,w12,w49,w222],[w3,w26,w1,w5,w12,w49,w222],[w3,w1,w5,w174,w12,w49,w222],[w8,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 405) (nx := stop_x_8) (decHints stop_P 444 [13962252608784543276,3312330315802735586,18069250687765766028,14042157653533113389,18357481063849255373,16124002266013961923,12817750585649266626,15195079155934436853,4569497713009345969,16081560405828836860,17815708354118284961,17810739075379020296,17461848243022504493,9430296220528865876,5703051687446598909,5703051729397624309,18375213545944470773,13225117138796113197,12478904826602532343,16119223998935192287,3746663797246901714,8134310155475076892,14365458196094603181,3327591517418099957,6714294534629745375,6786352330531328735,8710770362317988575,16103432868024935135,16348011869194419170,3310515085485625213,1093806464039188478,3743321282892133087,3310956406549377855,12894174478349717327,3320550348266140479,1511224714926224095,15819342352364027662,12881062337016507179,10583320449268600050,13509723526526610938,17573854085385847169,17500877044901957165,689260947152363419,2159917563775213465,134874451805073773,3117247594241142271,3310474948748489396,17361145609023663071,3098544663878696749,2157523554737964060,2323278360965131629,18208124536986754140,4463401748293315869,3215336230360952896,16078627692693750751,16102624725858907651,2160306011591996882,11546658814677429101,278989806593835999,17489649704653243645,1431935510989041725,14249692547746812592,15771326477967409845,18280914815904326266,7723095962665768749,12888135726765431620,12623012193330232765,8364274335542809567,16088255765897614303,18171875048211904275,16078972375519957309,4808177401396002561,17491701535622738987,4466497368740343746,4598524813849340865,5760136858557226482,17383330520236113396,1209665797222975]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w43,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w12,w163,w49,w222],[w3,w1,w5,w163,w49,w222],[w13,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 405) (nx := stop_x_8) (decHints stop_P 448 [14496009688740038905,2584822360567963522,15194983643319820179,4463203094758239734,2584951494683785538,2058639565729502198,18024495952864748511,14525729124839436861,9714152151439971781,17878731459311668175,16105223594507745581,17785523654052526530,17443531793939135789,2584952953926267197,16112157897555852796,4465622465736736547,1311637696232919315,4466638499144569055,18137178632533131059,917526183490455821,4463315209485594827,1242742466839179619,9005404437443829691,16696715384858160630,4048164003059301248,3737820254630502267,3310927080223747160,14042055479043219401,6786345091496130490,2584948623722144479,16090934390971033532,4465724723270908467,3737810099683163075,3737841987764484029,4464737586270977535,4890667568807010130,2196424276201926899,17359046921159605085,12742852973777812336,16103479248438955511,4890755529845487171,13349759262781283416,14256063014902618039,16696488377659667909,9851111778295519616,1119622656869398681,8889408401113800583,1432031306705677816,11834880273900887958,17977065235730231545,15293657278064473149,1006482240461403919,4465247853792288020,6707001102680783109,13237704113851948380,8160768245736994263,12849859777159520655,3836500345511440615,17848983443838352887,6043673748395758397,13138090601418443957,13098637902262811351,17297520087034156983,12889060136658020154,13103143662208901738,2584792450176348391,17802302249371756478,8897851989873947965,1881934357936896861,6709936444467683807,16103479248438509179,254768079944531]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w99,w3,w1,w5,w49,w222],[w3,w103,w1,w5,w12,w49,w222],[w109,w3,w1,w5,w12,w49,w222],[w3,w1,w5,w12,w49,w325]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 405) (nx := stop_x_8) (decHints stop_P 361 [12742626944175005307,11063010870607459783,16802359412733062648,13673737174255383263,17991368074094565303,13346129171302674749,4463603473894987703,16698876686501113813,9183094408288384465,2482266200754760746,3313909549289529127,12961867010608591479,16270765873967388149,7196477592899346288,7196512777274646385,16093118438311951219,4563621930459854435,7196502046240292342,14583745230836969929,15769971880571467205,4465265351967563642,4465939015244439538,7203318348312207268,6599530421632652255,12704496561497698383,16124643643685543413,13719054279038467427,7196476159736094197,4585541786681853375,16070881923133808118,5710032555109906993,14496114351214281152,2584944010438369154,279104927307349494,17328609415650557425,17422087834247460669,9745210895559857725,12515237238453918812,7124561925530818733,2087750418730713997,6564020314929148639,1432036804270108152,879292200510545816,2059901988247196639,17356621110755023662,6565716964970042810,2043393148236525791,8349407743041297182,17979462376762892058,9596601125214723597,3312311651679095800,14042083379771531018,16348047053491987918,13236699290234249119,16095156284723926487,8867215554091391843,8000359362671107421,16559300283060403696,16555467275918235569,457]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w3,w1,w5,w12,w40,w49,w222],[w44,w3,w1,w5,w12,w49,w222],[w3,w1,w59,w5,w12,w49,w222],[w183,w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 405) (nx := stop_x_8) (decHints stop_P 445 [7198922825910673411,3904043301585515487,7227911123262894790,17359043226828260063,4465239522827505453,16080955956569996243,1746817007672803058,8889397007778341855,12982543913725452142,17359043226795960242,12741219583159642173,17616736206189547751,4463825636521887805,8889115750392626008,6736113652691917917,3193833769084980859,4463292827998633462,8901432765879022968,17979459705143287582,9502498722777734295,14390625637850863547,3311834828757252021,3310963449071007381,3039357665590344520,12741491939987141343,17302598806083590071,8927047020526477629,8897715930090692366,17359039568180837213,13656004338936432701,4464166423848407783,16103479248438524904,3310400494197260163,665960240960196578,14361725490588045231,17820622741901200626,5704140935527368493,7563601411409437127,5679847448293838683,6430564758898054111,3737781185166058463,16128584280545661427,12817751774590007635,6561297140610459893,16088119635616056975,4465481618558940819,14525198536623735960,6658842278817879473,14428957688981017691,5084383218052096452,6565716486759773839,4464914106355410575,12808737133743070153,15793045464938851826,10655499392238064607,4463352962751217150,17848522756885569290,6358505102279387709,6565290848127792415,3124473715425427373,14626243328889281372,18280870365451898843,16098167417433217873,16076788738810557330,11816809585377919170,4463826666621229915,18321733193263554371,16076976824074085693,8349572509814869603,5904360808276468733,11042247680087809835,11813698840095829532,1005905675029947359,4464508725062082312,2043361262389223274,62]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w303,w3,w1,w5,w12,w49],[w60,w3,w1,w5,w12,w49,w222],[w223,w3,w1,w5,w12,w49],[w223,w3,w1,w5,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 405) (nx := stop_x_8) (decHints stop_P 276 [11808225313587727964,13894420417127441864,7999287875810215365,8049390466924555771,12818889114401582587,16120337735491399159,5705482190947021472,18092050277719208671,4464711778867069245,1008634652551503348,6736143959982137130,16080680789353659166,6736080452039078560,14218645140460986197,383895969351033538,11808166935103448031,17711036605881638747,12817752118182762557,13098092621620294087,17726232844926694855,17421022552858162715,12889797750733691437,17325116804220442551,8886796098856866109,7961059551235415054,15125253456824009695,12742850353455810485,2052491607066857703,3182934825415506750,4464727285578022492,1034733197395406091,16114433907811807407,1012643571840449874,9430271156418566687,17772012326709031127,3312995118992014381,1431916249238134573,15439429199003336190,17326437438581980656,16072799132082249601,16072518004997411715,966653205914188691,6695231900813369102,2250103154529263454,18023376219392699130,14042076501052962605,17569350983071277556,16136747058091495213,16105426554871215923,16105426557857561459,1955]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ ((stop_d_9_3 ++ stop_d_9_4) ++ (stop_d_9_5 ++ stop_d_9_6)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append (LevelN_append stop_l_9_3 stop_l_9_4) (LevelN_append stop_l_9_5 stop_l_9_6)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 29 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w1,w5,w12,w49,w222]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 29) (nx := stop_x_9) (decHints stop_P 70 [17495252188928330863,14927730167428885705,17492476602655240897,18275341949834472824,11491957192396866093,16297955018229676542,12514662435396897967,13298911960669802671,17431978194174270199,15506701778819984716,16921325267516781290,15389120]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18425069673733295935
def wit : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.not, [10]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 17) (p3 := 19) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129918__k13

theorem PEqualNP.Outside.V_meta_129918__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18425069673733295935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18425069673733295935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129918__k13.upper, PEqualNP.Outside.V_meta_129918__k13.lower⟩
