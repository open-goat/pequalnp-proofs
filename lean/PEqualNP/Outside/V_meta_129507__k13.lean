import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129507__k13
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
def w0 : Nat := 16927600444109941482
def w1 : Nat := 18229723555195321596
def w2 : Nat := 12297829382473034410
def w3 : Nat := 14757395258967641292
def w4 : Nat := 17940362863843014904
def w5 : Nat := 3038287259199220266
def w6 : Nat := 17361641481138401520
def w7 : Nat := 9838263505978427528
def w8 : Nat := 17216961135462248174
def w9 : Nat := 723401728380766730
def w10 : Nat := 11719107999768421026
def w11 : Nat := 11574427654092267680
def w12 : Nat := 4919131752989213764
def w13 : Nat := 18085043209519168250
def w14 : Nat := 6123863036051346684
def w15 : Nat := 12249977906276641280
def w16 : Nat := 12153149036796881064
def w17 : Nat := 18374966859414961920
def w18 : Nat := 6076574518398440532
def w19 : Nat := 868082074056920076
def w20 : Nat := 12731870419501494448
def w21 : Nat := 13889313184910721216
def w22 : Nat := 3472328296227680304
def w23 : Nat := 17213020425657839328
def w24 : Nat := 18422818335611355050
def w25 : Nat := 66992066674950382
def w26 : Nat := 18442521884633399280
def w27 : Nat := 18445336677350834170
def w28 : Nat := 70369817935872250
def w29 : Nat := 1229501458975559952
def w30 : Nat := 3689067335470166834
def w31 : Nat := 13527330841448594362
def w32 : Nat := 18374403900871474942
def w33 : Nat := 6147507294877799760
def w34 : Nat := 3688504376926679856
def w35 : Nat := 5497853135693827148
def w36 : Nat := 1160515805920295674
def w37 : Nat := 3674993371882992384
def w38 : Nat := 1224997790627664128
def w39 : Nat := 17284820871430538496
def w40 : Nat := 17216698429492559872
def w41 : Nat := 18442259238793253136
def w42 : Nat := 262705969688302
def w43 : Nat := 17212757779817693184
def w44 : Nat := 262645840146144
def w45 : Nat := 4203355644554990
def w46 : Nat := 18437755570445357312
def w47 : Nat := 4254277713131092746
def w48 : Nat := 17149969068787297792
def w49 : Nat := 13522827173100698538
def w50 : Nat := 17213005032495046880
def w51 : Nat := 18446462603027742720
def w52 : Nat := 1083695196212432650
def w53 : Nat := 1157701056152533754
def w54 : Nat := 2233819500556328704
def w55 : Nat := 18442240478376099840
def w56 : Nat := 1012762419733073422
def w57 : Nat := 17285079119224172512
def w58 : Nat := 275951648832250
def w59 : Nat := 1880844493789993498
def w60 : Nat := 289618982095613678
def w61 : Nat := 17216702844718941188
def w62 : Nat := 18437736878747680768
def w63 : Nat := 16204198715729174752
def w64 : Nat := 18084784918775861264
def w65 : Nat := 18438018216285503456
def w66 : Nat := 17429196506356838880
def w67 : Nat := 18446481294725419264
def w68 : Nat := 18156843543622717696
def w69 : Nat := 18437984131425034464
def w70 : Nat := 18084767257870336000
def w71 : Nat := 18086474799428669696
def w72 : Nat := 18441696220120224000
def w73 : Nat := 18374705175647490304
def w74 : Nat := 1013009672410427118
def w75 : Nat := 1157442765409226768
def w76 : Nat := 18446480263933267984
def w77 : Nat := 1513232564892996864
def w78 : Nat := 18152339943994298624
def w79 : Nat := 258290743306986
def w80 : Nat := 18370463191067066096
def w81 : Nat := 18370200545226919952
def w82 : Nat := 1223308914997203194
def w83 : Nat := 17433700174704734704
def w84 : Nat := 18442259170073776384
def w85 : Nat := 17221483504097755136
def w86 : Nat := 17217524094005735152
def w87 : Nat := 18442245975934240000
def w88 : Nat := 1225256150090447866
def w89 : Nat := 18014673391583296000
def w90 : Nat := 258247793634016
def w91 : Nat := 18446480306882940954
def w92 : Nat := 1160257558126661658
def w93 : Nat := 18084784961725534234
def w94 : Nat := 288493022058966752
def w95 : Nat := 17212762177864205312
def w96 : Nat := 18154028862574432528
def w97 : Nat := 4198957598042862
def w98 : Nat := 17153909778591706638
def w99 : Nat := 70644695842880250
def w100 : Nat := 17361394228461047824
def w101 : Nat := 1948399519008430858
def w102 : Nat := 1080880403494997760
def w103 : Nat := 3073040511068906
def w104 : Nat := 18440757967334325162
def w105 : Nat := 795460421947099914
def w106 : Nat := 16208702384077070576
def w107 : Nat := 18422743568820648874
def w108 : Nat := 2170205185142300190
def w109 : Nat := 18374123533996261376
def w110 : Nat := 18374141194901786640
def w111 : Nat := 18306848875653037582
def w112 : Nat := 1013027333315952382
def w113 : Nat := 3617008641903833650
def w114 : Nat := 18432388630850633676
def w115 : Nat := 16348316102861841120
def w116 : Nat := 17577817561837401072
def w117 : Nat := 4182219019564759562
def w118 : Nat := 13902824189954408688
def w119 : Nat := 18157101903085501434
def w120 : Nat := 14482108531202509050
def w121 : Nat := 17573313893489505248
def w122 : Nat := 4543638404483399438
def w123 : Nat := 17577605424812667648
def w124 : Nat := 18446687779573189836
def w125 : Nat := 5787213827046133840
def w126 : Nat := 18080539541171272426
def w127 : Nat := 18080263658241916928
def w128 : Nat := 16208139425533583598
def w129 : Nat := 12730181543871033514
def w130 : Nat := 795654623188401066
def w131 : Nat := 18442505391958978800
def w132 : Nat := 16932104112457837306
def w133 : Nat := 16931845752995053568
def w134 : Nat := 18441733603515577088
def w135 : Nat := 1229764104815706096
def w136 : Nat := 2236634293273763594
def w137 : Nat := 18062524867779689130
def w138 : Nat := 6124988953138320640
def w139 : Nat := 16927342153366634496
def w140 : Nat := 17366145149486297344
def w141 : Nat := 1008821709928664576
def w142 : Nat := 2237760210360737550
def w143 : Nat := 18441677528422547456
def w144 : Nat := 18374686483949813760
def w145 : Nat := 71776119077928960
def w146 : Nat := 17433962889264357600
def w147 : Nat := 2241137961621659418
def w148 : Nat := 18445055228143861760
def w149 : Nat := 17151094985874271748
def w150 : Nat := 16564492183560840672
def w151 : Nat := 18086174632754216960
def w152 : Nat := 18374386239965949678
def w153 : Nat := 16565894060886581472
def w154 : Nat := 17221746210067443438
def w155 : Nat := 17149970090989514478
def w156 : Nat := 17289037498524041216
def w157 : Nat := 18441958926089912302
def w158 : Nat := 281397667364846
def w159 : Nat := 18374967881617178606
def w160 : Nat := 18378642586917015054
def w161 : Nat := 18441940234392235758
def w162 : Nat := 67253750442421998
def w163 : Nat := 17433980618889359616
def w164 : Nat := 17216960113260031488
def w165 : Nat := 1229782865232859392
def w166 : Nat := 16864549087239399946
def w167 : Nat := 18370182884321394688
def w168 : Nat := 1220494122279768304
def w169 : Nat := 1291989857302614510
def w170 : Nat := 18441957903887695616
def w171 : Nat := 1225259474395135744
def w172 : Nat := 16204216376634700016
def w173 : Nat := 18370444568088866304
def w174 : Nat := 16204214169021509358
def w175 : Nat := 1225260496597352430
def w176 : Nat := 17357137812790505696
def w177 : Nat := 1084821113299406606
def w178 : Nat := 361695267847995374
def w179 : Nat := 18441683043160556804
def w180 : Nat := 1876340825442097674
def w181 : Nat := 17433452853307904256
def w182 : Nat := 17357136850717831168
def w183 : Nat := 1084821053169864448
def w184 : Nat := 17294086455919964160
def w185 : Nat := 17221464803810143998
def w186 : Nat := 18017488184300730890
def w187 : Nat := 1229764147765379066
def w188 : Nat := 17288761521105405184
def w189 : Nat := 67555025218437360
def w190 : Nat := 355226840940283118
def w191 : Nat := 18445073988561015056
def w192 : Nat := 360551775754842094
def w193 : Nat := 17433980550169882864
def w194 : Nat := 18369900232523579118
def w195 : Nat := 264913582878960
def w196 : Nat := 18446481363444896016
def w197 : Nat := 17216979904469336064
def w198 : Nat := 18446725308997431022
def w199 : Nat := 16924785651392506592
def w200 : Nat := 18446725248867888864
def w201 : Nat := 427848493050103280
def w202 : Nat := 280375465148160
def w203 : Nat := 17721670035387188480
def w204 : Nat := 18081952508102574080
def w205 : Nat := 18445060725702001920
def w206 : Nat := 18374691981507953920
def w207 : Nat := 18376093781524283374
def w208 : Nat := 17215834213352926720
def w209 : Nat := 1229501390256083200
def w210 : Nat := 17153663487987027470
def w211 : Nat := 18445331179792694010
def w212 : Nat := 16565618100647814628
def w213 : Nat := 1272849266824057258
def w214 : Nat := 13473286821273844474
def w215 : Nat := 13455342791504362234
def w216 : Nat := 18084972565897067194
def w217 : Nat := 1157705411249372912
def w218 : Nat := 1157690018086580464
def w219 : Nat := 1291988835100397824
def w220 : Nat := 18374388447579140336
def w221 : Nat := 18080539266293365418
def w222 : Nat := 1148435428713435120
def w223 : Nat := 12320347724212513530
def w224 : Nat := 18445261635682220986
def w225 : Nat := 12297917687000660730
def w226 : Nat := 1012994219118092512
def w227 : Nat := 17216945682169913568
def w228 : Nat := 3689067120721801984
def w229 : Nat := 52559653707102906
def w230 : Nat := 3684563667122271010
def w231 : Nat := 17361376567555522560
def w232 : Nat := 18302908165848628736
def w233 : Nat := 3602934678316659200
def w234 : Nat := 18070969245931993800
def w235 : Nat := 1085086035472220160
def w236 : Nat := 3689292520605548544
def w237 : Nat := 17216923606038006988
def w238 : Nat := 18360329937284300492
def w239 : Nat := 14771469222554815742
def w240 : Nat := 18374348710541708492
def w241 : Nat := 18432332555757604044
def w242 : Nat := 14771750482783227084
def w243 : Nat := 13455272147882261178
def w244 : Nat := 14916149568230969088
def w245 : Nat := 14954993707731570570
def w246 : Nat := 17411181832965255584
def w247 : Nat := 6148820867675914240
def w248 : Nat := 1157703263765724412
def w249 : Nat := 18350759642045021866
def w250 : Nat := 12369888076039367594
def w251 : Nat := 52355144544288954
def w252 : Nat := 13455066839855529984
def w253 : Nat := 13450768479534365354
def w254 : Nat := 17269879238550024106
def w255 : Nat := 4485090715960753726
def w256 : Nat := 18374176516712837168
def w257 : Nat := 6144129543616877892
def w258 : Nat := 17348130476094714048
def w259 : Nat := 1084258154755919628
def w260 : Nat := 12727366751153598624
def w261 : Nat := 13522620834281816064
def w262 : Nat := 17940925822386501882
def w263 : Nat := 18084954904991541930
def w264 : Nat := 1157705471378915070
def w265 : Nat := 14902075604643794638
def w266 : Nat := 6148895926524396612
def w267 : Nat := 18422724877122972330
def w268 : Nat := 12658122850304700330
def w269 : Nat := 18446650250148948650
def w270 : Nat := 1229764173535182848
def w271 : Nat := 360293467831665920
def w272 : Nat := 361695345157406720
def w273 : Nat := 18378907569219370766
def w274 : Nat := 18446478056320077326
def w275 : Nat := 17433715636587003904
def w276 : Nat := 18446742978492890880
def w277 : Nat := 17222027762353630976
def w278 : Nat := 16861734294521965056
def w279 : Nat := 18019177059931191824
def w280 : Nat := 18374399485645093626
def w281 : Nat := 16927618105015466746
def w282 : Nat := 17149987760484974336
def w283 : Nat := 1075813776603614958
def w284 : Nat := 17289019829028581358
def w285 : Nat := 1081144286285725440
def w286 : Nat := 18082228416801733360
def w287 : Nat := 18446738554676574970
def w288 : Nat := 360568345738673920
def w289 : Nat := 18445335603609009920
def w290 : Nat := 18014678889141436160
def w291 : Nat := 67818908009165040
def w292 : Nat := 18014674465325120250
def w293 : Nat := 16493559407081481444
def w294 : Nat := 17339123139398922400
def w295 : Nat := 13811061947366031274
def w296 : Nat := 280366875213566
def w297 : Nat := 18374138987288595982
def w298 : Nat := 18374402809949781504
def w299 : Nat := 6126114870225294596
def w300 : Nat := 18134583561346022314
def w301 : Nat := 6148825282902295556
def w302 : Nat := 17361656934430736126
def w303 : Nat := 17197820544983690922
def w304 : Nat := 18441942373285949664
def w305 : Nat := 18441694081226510094
def w306 : Nat := 18369883817158569984
def w307 : Nat := 17288772516221685504
def w308 : Nat := 16909585770718358186
def w309 : Nat := 18062249259728240640
def w310 : Nat := 384213343299502080
def w311 : Nat := 18446727516610621680
def w312 : Nat := 2233804107393536256
def w313 : Nat := 12320435685142756090
def w314 : Nat := 16208139365404041440
def w315 : Nat := 18062525211377072890
def w316 : Nat := 1075812814530940430
def w317 : Nat := 17072280789786094828
def w318 : Nat := 6510615555426900570
def w319 : Nat := 6485282420969986560
def w320 : Nat := 430663285767538170
def w321 : Nat := 6147506951280416000
def w322 : Nat := 18397292786619535440
def w323 : Nat := 3616445683360346672
def w324 : Nat := 275908699159280
def w325 : Nat := 13416428008381659696
def w326 : Nat := 18388250265551646768
def w327 : Nat := 3511172435728281786
def w328 : Nat := 3544386989794013488
def w329 : Nat := 13455119822572105776
def w330 : Nat := 13522676909374845696
def w331 : Nat := 17723336826295808240
def w332 : Nat := 13402917003337972224
def w333 : Nat := 13513819836404906890
def w334 : Nat := 18388477864458649392
def w335 : Nat := 13311154760749594810
def w336 : Nat := 18225219886847425772
def w337 : Nat := 14974134298210127822
def w338 : Nat := 18441902704967994572
def w339 : Nat := 14974412466062085324
def w340 : Nat := 5859201808270889216
def w341 : Nat := 18369619934367842304
def w342 : Nat := 18369845110913289420
def w343 : Nat := 382811809571145040
def w344 : Nat := 56281251459888
def w345 : Nat := 13474975696904305408
def w346 : Nat := 206407538359226
def w347 : Nat := 18446518884279202608
def w348 : Nat := 15914838024376868060
def w349 : Nat := 18158790778715962368
def w350 : Nat := 216176080698999552
def w351 : Nat := 9982943851654580874
def w352 : Nat := 3458817291183992832
def w353 : Nat := 9847833801217706154
def w354 : Nat := 18216212550151634124
def w355 : Nat := 14770906264011328764
def w356 : Nat := 14973571339666640844
def w357 : Nat := 18229670572478745804
def w358 : Nat := 17365863605790044400
def w359 : Nat := 5764695485306654720
def w360 : Nat := 12610271374108307200
def w361 : Nat := 16141147358858633216
def w362 : Nat := 72058693566333184
def w363 : Nat := 1152939097061330944
def w364 : Nat := 17365582190942810366
def w365 : Nat := 17298590124267859984
def w366 : Nat := 768438411859724970
def w367 : Nat := 17289300204493729518
def w368 : Nat := 17294102948594384640
def w369 : Nat := 17294087486712115440
def w370 : Nat := 17438203843052630528
def w371 : Nat := 17506321826814554866
def w372 : Nat := 2459565876494606882
def w373 : Nat := 17447774138291909154
def w374 : Nat := 3396328892856938274
def w375 : Nat := 13524516048731159472
def w376 : Nat := 1369115177760330496
def w377 : Nat := 12943542831852598176
def w378 : Nat := 12655308057587265440
def w379 : Nat := 18085032171453214960
def w380 : Nat := 14844090874664635904
def w381 : Nat := 3530875984750326016
def w382 : Nat := 3679497040230888208
def w383 : Nat := 8309268101867795280
def w384 : Nat := 17207390840222969548
def w385 : Nat := 18373840942327987964
def w386 : Nat := 1166450102105018416
def w387 : Nat := 216739039242486530
def w388 : Nat := 17578380520380888050
def w389 : Nat := 17341937932116357290
def w390 : Nat := 18445320141726740720
def w391 : Nat := 14766965554206919918
def w392 : Nat := 18230286513738808574
def w393 : Nat := 868645032600407054
def w394 : Nat := 13898320521606512864
def w395 : Nat := 3463320959531888656
def w396 : Nat := 3472891254771167282
def w397 : Nat := 17364456273855836410
def w398 : Nat := 47851476196393130
def w399 : Nat := 15982393049595305420
def w400 : Nat := 17721934948970067440
def w401 : Nat := 17721929451411927280
def w402 : Nat := 18374401693258284284
def w403 : Nat := 1157478087220277296
def w404 : Nat := 1225035174023017216
def w405 : Nat := 3617006434290642992
def w406 : Nat := 18014662396467015680
def w407 : Nat := 12297641735351828480
def w408 : Nat := 18062513142518968320
def w409 : Nat := 12657946198299774720
def w410 : Nat := 3544667365259161648
def w411 : Nat := 18445618178097414144
def w412 : Nat := 18445896337359437052
def w413 : Nat := 12321754755499010730
def w414 : Nat := 12659248767391674286
def w415 : Nat := 18445883091680293104
def w416 : Nat := 5859272520612467024
def w417 : Nat := 17577549349719638016
def w418 : Nat := 17577814263302516976
def w419 : Nat := 12659524727630441130
def w420 : Nat := 3612504973555937826
def w421 : Nat := 14911082941339586286
def w422 : Nat := 18062436906849446570
def w423 : Nat := 18216159773593488588
def w424 : Nat := 2531624570060940066
def w425 : Nat := 17072843748329581806
def w426 : Nat := 6147501797319659600
def w427 : Nat := 3688501078391795760
def w428 : Nat := 5788621201930014800
def w429 : Nat := 3473172721158008880
def w430 : Nat := 15046755950319947984
def w431 : Nat := 15924971278159633664
def w432 : Nat := 15986934255957377024
def w433 : Nat := 18420003542893920160
def w434 : Nat := 6845575888801652480
def w435 : Nat := 6872211557990727680
def w436 : Nat := 17654379923751630080
def w437 : Nat := 17723071912712929280
def w438 : Nat := 18397485201154441040
def w439 : Nat := 5787125522518507520
def w440 : Nat := 12659337080509235200
def w441 : Nat := 5832250510525092080
def w442 : Nat := 6196671613727866880
def w443 : Nat := 18422537230001766400
def w444 : Nat := 17316604797659443280
def w445 : Nat := 18398611856975790080
def w446 : Nat := 11596945995831746800
def w447 : Nat := 6124895494649937920
def w448 : Nat := 12321567108377804800
def w449 : Nat := 5787390436101386480
def w450 : Nat := 6125175870115086080
def w451 : Nat := 15987159432502824140
def w452 : Nat := 11574515958619894000
def w453 : Nat := 12250071364765024000
def w454 : Nat := 144680345676153346
def w455 : Nat := 18445899635894321148
def w456 : Nat := 18229445395933298688
def w457 : Nat := 217017207094444032
def w458 : Nat := 3472275313511104512
def w459 : Nat := 14974187289516638208
def w460 : Nat := 18432107379212156928
def w461 : Nat := 3674937296789962752
def w462 : Nat := 14771525306237779968
def w463 : Nat := 17293822573129236480
def w464 : Nat := 1152640029898506240
def w465 : Nat := 18378908608601456640
def w466 : Nat := 11577242446809702570
def w467 : Nat := 1080863910820577280
def w468 : Nat := 17365598692207165440
def w469 : Nat := 18446744069414584320

def s0_T : Nat := 1591483802437686806
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1],[0],[1,0],[0,1],[0,1,0]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,16]
def s0_QM : List Nat := [1,8,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[3,2,0,10,1,5,14,4,17,12,13,8,11]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w3,w4],[w5,w3,w6],[w7,w8,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 2 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w7,w2,w3,w6],[w2,w3,w8,w6],[w9,w2,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 4 [4402]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 3 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w2,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 12 [7612647020193090]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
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
def s1_d_1 : List (List Nat) := [[w10,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w11,w2,w3],[w9,w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12801]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 13744632839234567870
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,128]
def s2_QM : List Nat := [1,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 6 2 4 1365 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3]]
def s2_d_1 : List (List Nat) := [[w12,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w2,w3,w13],[w12,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 2 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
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
def s3_d_2 : List (List Nat) := [[w2,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 7378697629483820646
def s4_R : List Nat := [0,1]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4]
def s4_QM : List Nat := [1,8]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 2 2 4 5 15 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_1 : List (List Nat) := [[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 2 := lowSearch s4_B s4_l_1 (by decide +kernel)

def s5_T : Nat := 1638772320090592958
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5 : SliceProp true s5_R s5_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_6 : SliceProp true s5_R s5_T (6148914691236517205,2,[1,2],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(14757395258967641292,3,[3,2,0],true),(17361641481138401520,3,[3,1,0],true),(6148914691236517205,2,[1,2],false)]
set_option maxRecDepth 16384 in
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_6
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[(3,0,1)]),(0,[(1,0,1)]),(1,[(0,0,2)]),(2,[(0,0,2)]),(0,[(1,1,2)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1]],[1,2,3,4,5,7,9,10,12],[0,6,8,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,16,32,128,512,1024,4096]
def s5_QM : List Nat := [1,64,256,2048,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 12 12 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,3,2,4,6,5,12,9,13,16,10,14,15,7,8],[11,17]]
def s5_d_3 : List (List Nat) := [[w14,w2,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w15,w2,w3,w8,w6],[w15,w2,w3,w6,w1],[w16,w2,w3,w6,w17],[w18,w2,w3,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 1) (nx := s5_x_3) (decHints s5_P 12 [569822458442299]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 4 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w2,w3,w8,w6,w17],[w9,w2,w3,w6,w17],[w15,w2,w3,w6],[w2,w3,w6,w1,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 4) (nx := s5_x_4) (decHints s5_P 84 [3751854820337521681,4905319395793978212,1010305183646753633,13301393982095840738,16238734184308498752,9011606496293169]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 4 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[w2,w3,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 4) (nx := s5_x_5) (decHints s5_P 18 [1288059195713743729,98578731]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 434041037028460038
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4]
def s6_QM : List Nat := [1,8,16,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 63 2 6 64 65 4095 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w13,w1],[w9,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w2,w6,w1],[w9,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w2,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12306]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 1880844493789993498
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16]
def s7_QM : List Nat := [1,4,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1 : List (List Nat) := [[w2,w20],[w0,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w2,w8,w6],[w12,w2,w6],[w2,w21,w6],[w22,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 2 [16]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w2,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [12816]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 79377154631663898
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false),(6148914691236517205,4,[2,3,1],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,1)]),(1,[(1,0,2)]),(0,[(3,0,1)]),(3,[(1,0,1)]),(0,[(1,0,1)]),(0,[(1,1,2)]),(2,[(3,1,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[2]],[1,3,4,8],[0,2,5,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,256]
def s8_QM : List Nat := [1,4,32,64,128,512,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 11 11 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,0,2,3,4,11,9,12,13,14,16,17,21,15,7,8],[20,18,19,27,5,6,10,22,24,23]]
def s8_d_2 : List (List Nat) := [[w23,w6,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w25,w8,w6,w24],[w8,w6,w24,w26],[w8,w6,w17,w27],[w28,w8,w6,w17],[w2,w23,w6,w17],[w29,w2,w6,w17],[w3,w13,w24,w26],[w30,w2,w6,w17],[w2,w31,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 6 [2453781]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 9 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w8,w6,w13,w17],[w2,w8,w6,w32,w17],[w25,w2,w8,w6,w17],[w2,w8,w6,w17,w26],[w3,w6,w13,w17,w24],[w2,w3,w6,w24,w26],[w2,w3,w6,w17,w27],[w28,w2,w3,w6,w17],[w33,w2,w3,w6,w17],[w34,w2,w6,w17,w26],[w34,w2,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 9) (nx := s8_x_3) (decHints s8_P 38 [12365644609768986036,8217743493753320720,8915748583783268875,10]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 11 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w2,w8,w6,w17],[w2,w3,w6,w13,w17],[w2,w3,w6,w17,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 11) (nx := s8_x_4) (decHints s8_P 73 [8362635520480641249,267001261439825115,1490975915200349515,13155976632316133451,7004828580155767336,2464086793316426081]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 3 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w2,w3,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 3) (nx := s8_x_5) (decHints s8_P 19 [1369850890039465233,3310174]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 13599952493558414524
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,32,128]
def s9_QM : List Nat := [1,2,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,0,2,3]]
def s9_d_1 : List (List Nat) := [[w35,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w7,w3,w6],[w12,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 1 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w2,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12801]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 11140386617063807642
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,128]
def s10_QM : List Nat := [1,4,32,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,4]]
def s10_d_1 : List (List Nat) := [[w22,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w2,w21,w6],[w2,w3,w1],[w22,w2,w3],[w22,w2,w6],[w22,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 2 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 5 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w2,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 5) (nx := s10_x_2) (decHints s10_P 5 [274960]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 479077720507418278
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (14757395258967641292,4,[3,0,2],true) := mkSlice (w := 2) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (71777214294589695,4,[0,2,1],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (1085102592571150095,2,[0,1],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(14757395258967641292,4,[3,0,2],true),(71777214294589695,4,[0,2,1],false),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,3,[3,1,2],true),(1085102592571150095,2,[0,1],false)]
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
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(2,0,2)]),(1,[(3,1,2)]),(2,[(2,0,2),(2,1,2)]),(2,[(2,1,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,5,7,9,10],[0,3,4,6,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,32,128,512,1024]
def s11_QM : List Nat := [1,8,16,64,256,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 9 9 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,6,2,4,10,11,9,8,3,7,5]]
def s11_d_3 : List (List Nat) := [[w35,w2,w6,w17],[w19,w11,w2,w17],[w9,w19,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 3 [2596]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 3 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w11,w2,w3,w6,w17],[w9,w2,w3,w6,w17],[w19,w2,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 3) (nx := s11_x_3) (decHints s11_P 22 [7289076412189061488,37889154]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w2,w3,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 19 [7052658036457435616,320738016]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 12302896009364417212
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false),(1085102592571150095,3,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,7,9,11,13,15],[0,1,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,16,32,128,512,2048,8192,32768]
def s12_QM : List Nat := [1,2,64,256,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,4,3]]
def s12_d_4 : List (List Nat) := [[w2,w3,w6,w1,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [2]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w2,w3,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 1) (nx := s12_x_4) (decHints s12_P 8 [678942681568]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 1925881177268951738
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,128,512,2048,4096]
def s13_QM : List Nat := [1,4,64,256,1024,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w2,w3,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1504]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 1943895850660535034
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s14_QM : List Nat := [1,4,256,1024,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w2,w3,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1504]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 17000785054763248622
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,8,9,11,13,14,15],[0,4,10,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,256,512,2048,8192,16384,32768]
def s15_QM : List Nat := [1,16,1024,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 15 12 4 16 18764998447377 281474976710655 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w2,w3,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [2272]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 12298392341016521388
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s16_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w2,w3,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 211109453807616750
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,128,512]
def s17_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w2,w3,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 3327647950551526958
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32]
def s18_QM : List Nat := [1,16,64,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 15 4 4 16 4369 65535 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_2 : List (List Nat) := [[w2,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 3 := lowSearch s18_B s18_l_2 (by decide +kernel)

def s19_T : Nat := 79635402425297914
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (6148914691236517205,6,[2,3,1,4],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (18374966859414961920,6,[4,1,2,0],true) := mkSlice (w := 8) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (3689292520605548544,5,[0,2,3],false) := mkSlice (w := 16) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (280375465148160,4,[1,2,0],true) := mkSlice (w := 8) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SliceProp true s19_R s19_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_12 : SliceProp true s19_R s19_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_13 : SliceProp true s19_R s19_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_14 : SliceProp true s19_R s19_T (6148820867675914240,4,[2,3,1],false) := mkSlice (w := 16) s19_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_15 : SliceProp true s19_R s19_T (93823560602965,4,[2,1,3],false) := mkSlice (w := 0) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_16 : SliceProp true s19_R s19_T (6124988953138320640,4,[4,1,2],true) := mkSlice (w := 8) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_17 : SliceProp true s19_R s19_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_18 : SliceProp true s19_R s19_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_19 : SliceProp true s19_R s19_T (3472328296227680304,3,[4,3,0],true) := mkSlice (w := 4) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_20 : SliceProp true s19_R s19_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_21 : SliceProp true s19_R s19_T (3674993371882992384,3,[4,2,0],true) := mkSlice (w := 8) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_22 : SliceProp true s19_R s19_T (1080880403494997760,3,[4,1,0],true) := mkSlice (w := 8) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_23 : SliceProp true s19_R s19_T (5787213827046133840,3,[4,3,1],true) := mkSlice (w := 4) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,7,[0,2,3,4],false),(18446462603027742720,7,[0,1,2,3],false),(6148914691236517205,6,[2,3,1,4],false),(18374966859414961920,6,[4,1,2,0],true),(3689292520605548544,5,[0,2,3],false),(1085102592571150095,5,[0,1,3,4],false),(71777214294589695,5,[0,1,2,4],false),(281470681808895,5,[0,2,1,3],false),(71776119077928960,4,[0,1,2],false),(280375465148160,4,[1,2,0],true),(1085086035472220160,4,[0,1,3],false),(56294136361779,4,[0,2,3],false),(14355442858917939,4,[0,2,4],false),(217020518514230019,4,[0,3,4],false),(6148820867675914240,4,[2,3,1],false),(93823560602965,4,[2,1,3],false),(6124988953138320640,4,[4,1,2],true),(17361641481138401520,4,[4,3,0,1],true),(14757395258967641292,4,[0,2,3,4],false),(3472328296227680304,3,[4,3,0],true),(57421771435671756,3,[0,2,4],false),(3674993371882992384,3,[4,2,0],true),(1080880403494997760,3,[4,1,0],true),(5787213827046133840,3,[4,3,1],true)]
set_option maxRecDepth 16384 in
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_23
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(0,[(1,0,1)]),(1,[(1,0,2),(1,0,3)]),(0,[(1,0,2)]),(1,[(1,0,1),(1,0,3)]),(9,[(1,0,2),(1,1,2)]),(9,[(1,1,2)]),(1,[(1,0,1),(1,0,2)]),(0,[(2,0,1)]),(0,[(1,0,1),(2,0,3)]),(0,[(1,0,1),(0,0,3)]),(4,[(1,0,2)]),(1,[(1,0,1)]),(2,[(2,1,2)]),(2,[(2,1,2),(0,0,2)]),(2,[(2,1,2),(0,2,3)]),(10,[(3,1,2)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(10,[(1,0,1)]),(0,[(0,0,1),(1,0,1),(2,0,3)]),(4,[(3,0,1)]),(13,[(0,0,2)]),(1,[(1,0,2)]),(9,[(1,0,2)]),(0,[(0,0,3)]),(0,[(0,0,3),(2,0,1)]),(14,[(1,0,2)]),(14,[(2,0,2)]),(12,[(0,0,2)]),(16,[(3,0,1)]),(12,[(2,0,2)]),(16,[(3,0,2)]),(11,[(1,0,1)]),(4,[(1,0,1)]),(0,[(1,1,2),(0,4,0)]),(13,[(2,0,2)]),(11,[(3,0,2),(1,0,1)]),(15,[(3,1,2)]),(16,[(0,0,1)]),(0,[(2,0,3),(2,0,1)]),(2,[(2,0,2),(2,1,2)]),(0,[(0,0,3),(1,0,2)]),(1,[(1,0,3)]),(1,[(1,0,3),(2,4,2)]),(8,[(3,1,2)]),(8,[(1,0,1)]),(4,[(3,0,2)]),(2,[(2,2,3),(2,1,2)]),(14,[(2,1,2)]),(1,[(1,0,1),(1,2,3)]),(4,[(0,0,1)]),(4,[(2,0,1)]),(4,[(0,0,1),(1,3,2)]),(0,[(2,0,2)]),(1,[(1,0,1),(2,4,3)]),(0,[(2,0,3),(2,0,2)]),(11,[(3,0,2)]),(0,[(0,0,3),(1,1,2)]),(4,[(1,1,2)]),(0,[(1,1,2)]),(1,[(1,2,3),(2,4,1)]),(0,[(1,1,2),(2,4,0)]),(1,[(1,2,3)]),(16,[(0,0,2)]),(2,[(0,0,2),(3,4,1)]),(16,[(0,0,2),(3,3,1)]),(15,[(0,1,2)]),(16,[(0,0,1),(3,3,2)]),(4,[(0,0,2)]),(4,[(0,0,1),(1,0,1)]),(2,[(2,0,2),(2,1,2),(2,0,3)]),(1,[(1,0,1),(1,0,2),(1,2,3)]),(4,[(0,1,2),(1,3,0)]),(8,[(3,0,1)]),(9,[(2,0,2)]),(3,[(1,1,2)]),(1,[(1,0,2),(2,4,3)]),(1,[(1,0,2),(1,2,3)]),(1,[(1,2,3),(1,4,0)]),(9,[(2,1,2)]),(13,[(0,1,2)]),(1,[(1,1,3),(2,4,2)]),(4,[(0,1,2)]),(4,[(3,1,2)]),(1,[(1,2,3),(2,4,0)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,8,9,11,13,14,15,17,19,20,24],[0,2,10,12,16,18,21,22,23,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,16,32,64,128,256,512,2048,8192,16384,32768,131072,524288,1048576,16777216]
def s19_QM : List Nat := [1,4,1024,4096,65536,262144,2097152,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 109 109 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[16,13,12,4,2,15,5,6,3,11,0,18,8,7,19,9],[14,10,20,1,17,23,42,47,28,53,61,22,21,24,30,62],[69,45,38,29,55,26,36,41,31,35,46,40,110,33,34,109],[57,59,83,44,48,113,52,32,64,54,112,49,248,75,115,128],[185,249,111,39,56,114,118,119,123,126,77,90,135,141,165,122],[134,173,174,127,148,95,159,170,172,176,70,209,218,87,125,130],[132,142,149,151,164,177,210,211,423,86,120,124,131,136,139,143],[147,156,166,171,175,188,191,206,208,212,213,214,276,435,116,117],[121,129,137,140,144,146,155,157,158,182,194,236,242,243,271,351],[366,375,420,425,438,138,145,150,152,153,162,169,178,180,181,184],[192,195,197,207,239,259,278,296,301,312,354,362,365,379,388,399],[414,418,422,73,63,133,154,37,160,163,167,168,179,183,186,187],[189,190,193,203,217,223,228,237,241,255,258,266,273,286,315,318],[322,323,336,344,426,476,60,161,80,199,200,202,215,222,229,230],[232,233,240,245,251,252,253,254,256,261,264,267,268,272,274,277],[282,289,290,291,311,314,316,317,319,327,330,338,355,363,378,387],[393,396,401,415,419,421,424,429,431,432,466]]
def s19_d_2 : List (List Nat) := [[w36,w37,w23],[w38,w39,w13],[w36,w38,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [56283]) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 3 = s19_d_2.length := rfl
def s19_d_3_0 : List (List Nat) := [[w37,w23,w40,w13],[w37,w8,w13,w41],[w42,w37,w23,w13],[w37,w43,w23,w13],[w44,w37,w23,w13],[w45,w37,w8,w13],[w3,w8,w13,w46],[w36,w3,w23,w17],[w47,w48,w40,w6],[w49,w23,w40,w6],[w49,w8,w6,w41],[w42,w49,w23,w6],[w49,w43,w23,w6],[w44,w49,w23,w6],[w45,w49,w8,w6],[w49,w50,w6,w51],[w52,w53,w8,w17],[w54,w23,w13,w51],[w54,w8,w13,w55],[w56,w54,w40,w13],[w38,w57,w13,w51],[w58,w59,w48,w17],[w58,w38,w59,w17],[w60,w59,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3_0 : LevelN true s19_T 3 s19_d_3_0 := levelStep_fast (nl := 3) (nx := s19_x_2) (decHints s19_P 6 [241591723052507]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_d_3_1 : List (List Nat) := [[w59,w61,w8,w17],[w54,w8,w13,w62],[w38,w63,w13,w62],[w8,w64,w13,w65],[w8,w13,w46],[w60,w8,w13,w65],[w60,w13,w65],[w61,w8,w13,w65],[w54,w66,w13,w51],[w42,w66,w13,w17],[w66,w13,w17,w67],[w63,w13,w68,w17],[w38,w13,w69,w51],[w63,w70,w13,w71],[w56,w0,w64,w17],[w56,w13,w17,w72],[w56,w40,w13,w73],[w74,w8,w13,w73],[w75,w38,w13,w55],[w23,w13,w17,w76],[w77,w23,w13,w51],[w77,w8,w13,w55],[w6,w13,w78,w17],[w38,w0,w13,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3_1 : LevelN true s19_T 3 s19_d_3_1 := levelStep_fast (nl := 3) (nx := s19_x_2) (decHints s19_P 19 [15851522642411240880,18283964521063906267,3688621325]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_d_3_2 : List (List Nat) := [[w0,w6,w68,w17],[w79,w23,w13,w17],[w38,w40,w13,w80],[w8,w13,w81,w17],[w82,w61,w6,w17],[w83,w13,w17,w72],[w38,w23,w13,w67],[w38,w8,w13,w84],[w38,w23,w85,w13],[w38,w23,w40,w13],[w53,w38,w13,w26],[w28,w53,w38,w6],[w38,w40,w86,w13],[w38,w8,w13,w41],[w42,w38,w23,w13],[w38,w43,w23,w13],[w44,w38,w23,w13],[w38,w23,w70,w13],[w58,w38,w23,w13],[w38,w61,w13,w26],[w38,w8,w13,w87],[w45,w38,w8,w13],[w28,w88,w8,w6],[w38,w50,w13,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3_2 : LevelN true s19_T 3 s19_d_3_2 := levelStep_fast (nl := 3) (nx := s19_x_2) (decHints s19_P 15 [13191020420068617947,11509509946026356973,60859]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_d_3_3 : List (List Nat) := [[w8,w39,w13,w17],[w53,w23,w13,w17],[w23,w64,w13,w17],[w8,w89,w13,w41],[w42,w23,w13,w73],[w36,w23,w6,w17],[w36,w23,w8,w17],[w23,w13,w73,w51],[w60,w23,w13,w17],[w23,w61,w13,w17],[w90,w23,w13,w17],[w23,w13,w17,w91],[w58,w92,w23,w17],[w36,w23,w13,w17],[w36,w23,w17],[w23,w93,w13,w17],[w44,w23,w13,w73],[w94,w23,w13,w17],[w95,w23,w13,w17],[w8,w13,w96,w17],[w97,w8,w13,w17],[w45,w8,w13,w73],[w98,w61,w13,w17],[w42,w50,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3_3 : LevelN true s19_T 3 s19_d_3_3 := levelStep_fast (nl := 3) (nx := s19_x_2) (decHints s19_P 22 [8142435282528744733,18283980886315568859,13671695979982347120,13]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_d_3_4 : List (List Nat) := [[w99,w8,w100,w17],[w101,w48,w40,w6],[w102,w101,w40,w6],[w0,w80,w65,w51],[w103,w8,w6,w65],[w8,w6,w46,w104],[w105,w106,w40,w17],[w49,w23,w6,w67],[w49,w8,w6,w84],[w49,w23,w85,w6],[w49,w40,w86,w6],[w42,w23,w6,w107],[w44,w23,w6,w107],[w45,w8,w6,w107]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3_4 : LevelN true s19_T 3 s19_d_3_4 := levelStep_fast (nl := 3) (nx := s19_x_2) (decHints s19_P 1 [203]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_d_3 : List (List Nat) := ((s19_d_3_0 ++ s19_d_3_1) ++ (s19_d_3_2 ++ (s19_d_3_3 ++ s19_d_3_4)))
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := (LevelN_append (LevelN_append s19_l_3_0 s19_l_3_1) (LevelN_append s19_l_3_2 (LevelN_append s19_l_3_3 s19_l_3_4)))
def s19_x_3 := toC16 s19_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_3 : 110 = s19_d_3.length := by decide +kernel
def s19_d_4_0 : List (List Nat) := [[w38,w63,w13,w17,w51],[w38,w40,w6,w13,w17],[w49,w8,w6,w70,w17],[w63,w40,w8,w13,w17],[w63,w48,w13,w17,w51],[w63,w8,w70,w13,w17],[w56,w40,w8,w13,w17],[w56,w53,w2,w3,w17],[w56,w2,w3,w64,w17],[w42,w56,w8,w13,w17],[w48,w40,w6,w13,w17],[w2,w3,w6,w68,w17],[w108,w8,w13,w17,w51],[w8,w13,w32,w65,w51],[w63,w8,w13,w109,w17],[w8,w6,w13,w110,w17],[w8,w13,w111,w17,w51],[w112,w8,w13,w17,w51],[w113,w8,w13,w65,w51],[w99,w8,w6,w114,w51],[w37,w115,w13,w17,w51],[w40,w8,w116,w13,w17],[w42,w8,w116,w13,w17],[w117,w8,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_0 : LevelN true s19_T 4 s19_d_4_0 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 12 [13527442051562323376,59017772475]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_1 : List (List Nat) := [[w118,w40,w8,w13,w17],[w118,w8,w70,w13,w17],[w40,w8,w6,w119,w17],[w42,w8,w6,w119,w17],[w58,w120,w8,w6,w17],[w8,w121,w13,w17,w51],[w37,w63,w48,w13,w51],[w122,w8,w13,w17,w51],[w37,w48,w40,w6,w13],[w37,w40,w8,w13,w26],[w42,w37,w8,w13,w26],[w37,w23,w8,w13,w51],[w37,w23,w13,w51],[w37,w8,w13,w55],[w8,w123,w13,w17,w51],[w58,w28,w37,w8,w6],[w99,w37,w8,w6,w51],[w58,w59,w3,w8,w17],[w3,w40,w8,w13,w65],[w42,w3,w8,w13,w65],[w3,w8,w70,w13,w65],[w58,w3,w8,w13,w65],[w3,w6,w13,w17,w72],[w38,w3,w40,w13,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_1 : LevelN true s19_T 4 s19_d_4_1 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 37 [1089111970020333583,12947856690997424151,17560572901994454995,1111141109443727248,204503772477139]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_2 : List (List Nat) := [[w38,w3,w23,w13,w51],[w38,w3,w8,w13,w55],[w3,w23,w40,w13,w17],[w3,w98,w40,w13,w17],[w3,w8,w13,w17,w41],[w42,w3,w23,w13,w17],[w23,w13,w17,w51,w124],[w3,w43,w23,w13,w17],[w44,w3,w23,w13,w17],[w45,w3,w8,w13,w17],[w47,w48,w8,w6,w51],[w47,w40,w8,w6,w17],[w42,w47,w8,w6,w17],[w9,w37,w48,w40,w6],[w101,w3,w40,w6,w17],[w125,w49,w40,w6,w17],[w38,w22,w2,w6,w55],[w40,w8,w6,w126,w17],[w8,w6,w127,w126,w17],[w2,w49,w48,w40,w6],[w102,w2,w49,w40,w6],[w2,w49,w128,w6,w51],[w105,w40,w8,w6,w17],[w42,w105,w8,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_2 : LevelN true s19_T 4 s19_d_4_2 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 26 [18352694824871594911,13464530560933522288,13024661154262220470,33416920797]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_3 : List (List Nat) := [[w49,w63,w48,w6,w51],[w49,w63,w40,w6,w17],[w49,w8,w6,w80,w51],[w49,w40,w8,w6,w26],[w42,w49,w8,w6,w26],[w49,w23,w8,w6,w51],[w49,w23,w6,w51],[w49,w8,w6,w55],[w129,w49,w8,w6,w51],[w130,w8,w6,w17,w51],[w49,w8,w6,w131,w51],[w37,w132,w40,w6,w17],[w133,w132,w8,w6,w17],[w132,w40,w8,w6,w17],[w37,w2,w40,w6,w80],[w2,w48,w40,w6,w134],[w37,w2,w23,w40,w6],[w37,w2,w8,w6,w41],[w42,w37,w2,w23,w6],[w37,w2,w43,w23,w6],[w44,w37,w2,w23,w6],[w45,w37,w2,w8,w6],[w37,w2,w50,w6,w51],[w2,w3,w8,w6,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_3 : LevelN true s19_T 4 s19_d_4_3 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 42 [13905725849359333312,2257709893517557551,1138085795283926964,3407900134199309531,4752634461438308607,17631662501828447149,51364877]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_4 : List (List Nat) := [[w45,w38,w2,w3,w6],[w135,w12,w8,w6,w17],[w45,w2,w3,w6,w73],[w136,w8,w13,w17,w51],[w53,w8,w6,w17,w24],[w52,w40,w8,w13,w17],[w42,w52,w8,w13,w17],[w8,w6,w137,w70,w17],[w138,w63,w48,w13,w51],[w138,w48,w40,w6,w13],[w54,w2,w8,w6,w70],[w59,w0,w8,w17,w51],[w0,w8,w13,w65,w51],[w63,w139,w8,w13,w17],[w2,w63,w8,w64,w17],[w60,w2,w63,w13,w17],[w2,w63,w61,w13,w17],[w56,w53,w2,w8,w17],[w56,w2,w8,w64,w17],[w53,w2,w48,w6,w17],[w53,w38,w2,w6,w17],[w2,w8,w6,w68,w17],[w59,w8,w6,w70,w17],[w56,w59,w8,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_4 : LevelN true s19_T 4 s19_d_4_4 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 19 [13524365701054958923,6435889823344343997,7905240113002585997]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_5 : List (List Nat) := [[w59,w48,w6,w17,w51],[w38,w59,w6,w17,w51],[w59,w40,w8,w6,w17],[w56,w8,w13,w65,w51],[w40,w8,w6,w13,w65],[w8,w6,w70,w13,w65],[w54,w8,w13,w26,w51],[w56,w54,w8,w13,w51],[w54,w40,w8,w6,w13],[w54,w8,w6,w70,w13],[w56,w63,w40,w13,w17],[w63,w140,w13,w17,w51],[w102,w38,w63,w13,w51],[w63,w23,w13,w17,w51],[w29,w63,w13,w17,w51],[w63,w8,w13,w17,w55],[w8,w57,w13,w17,w51],[w59,w8,w13,w65,w51],[w59,w54,w8,w13,w51],[w59,w63,w8,w70,w17],[w59,w63,w48,w17,w51],[w38,w59,w63,w17,w51],[w59,w63,w40,w8,w17],[w59,w48,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_5 : LevelN true s19_T 4 s19_d_4_5 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 20 [17358015914780356027,1607512521246306404,287609437109]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_6 : List (List Nat) := [[w38,w59,w13,w17,w51],[w59,w40,w8,w13,w17],[w42,w59,w8,w13,w17],[w59,w8,w70,w13,w17],[w58,w59,w8,w13,w17],[w58,w59,w8,w17],[w54,w8,w13,w65,w51],[w63,w48,w13,w65,w51],[w38,w63,w13,w65,w51],[w63,w8,w13,w17,w62],[w63,w23,w13,w65,w51],[w63,w40,w8,w13,w65],[w63,w8,w70,w13,w65],[w63,w8,w13,w62,w65],[w40,w8,w13,w65],[w42,w8,w13,w65],[w8,w70,w13,w65],[w58,w8,w13,w65],[w54,w63,w48,w13,w51],[w38,w54,w63,w13,w51],[w141,w54,w63,w13,w51],[w54,w63,w40,w8,w13],[w54,w63,w8,w70,w13],[w38,w63,w48,w13,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_6 : LevelN true s19_T 4 s19_d_4_6 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 67 [6608240099274200048,16208476998398901173,1085918498684601631,13671729662245598942,16937681011808136635,18283979788514998095,13671715628774316965,1052922965853010877,12974830810625605135,1757]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_7 : List (List Nat) := [[w63,w48,w40,w13,w17],[w42,w63,w48,w13,w17],[w63,w48,w70,w13,w17],[w58,w63,w48,w13,w17],[w142,w8,w13,w17,w51],[w63,w8,w13,w17,w143],[w8,w66,w13,w17,w51],[w63,w8,w85,w13,w17],[w38,w63,w40,w13,w17],[w42,w38,w63,w13,w17],[w38,w66,w13,w17,w51],[w63,w66,w13,w17,w51],[w38,w63,w13,w17,w67],[w38,w63,w85,w13,w17],[w38,w63,w89,w13,w51],[w28,w38,w63,w13,w51],[w38,w63,w70,w13,w17],[w58,w38,w63,w13,w17],[w38,w63,w13,w144,w51],[w145,w38,w63,w13,w51],[w63,w8,w64,w13,w17],[w8,w146,w13,w17,w51],[w147,w8,w13,w17,w51],[w63,w8,w13,w17,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_7 : LevelN true s19_T 4 s19_d_4_7 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 31 [3387884751144348635,17312961450982759190,15822535332684119841,16078959921084350783,2848]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_8 : List (List Nat) := [[w63,w149,w13,w17,w51],[w150,w8,w13,w17,w51],[w63,w8,w13,w151,w17],[w63,w70,w13,w152,w17],[w60,w63,w8,w13,w17],[w60,w63,w70,w13,w17],[w60,w63,w13,w17],[w63,w61,w8,w13,w17],[w153,w8,w13,w17,w51],[w8,w13,w17,w69,w51],[w63,w154,w13,w17,w51],[w63,w155,w13,w17,w51],[w56,w8,w13,w17,w76],[w56,w8,w156,w13,w17],[w56,w75,w40,w13,w17],[w56,w139,w8,w13,w17],[w79,w56,w8,w13,w17],[w56,w0,w40,w13,w17],[w42,w56,w0,w13,w17],[w56,w139,w0,w13,w17],[w79,w56,w0,w13,w17],[w56,w48,w40,w13,w17],[w42,w56,w13,w17,w157],[w56,w8,w13,w17,w143]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_8 : LevelN true s19_T 4 s19_d_4_8 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 37 [12830189893600664340,1005813126525205087,15811385086996176853,13112317897909056319,13060363413777043537,103780861]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_9 : List (List Nat) := [[w158,w56,w8,w13,w17],[w42,w25,w56,w13,w17],[w56,w8,w13,w17,w67],[w56,w8,w85,w13,w17],[w56,w38,w40,w13,w17],[w42,w56,w40,w13,w17],[w56,w53,w8,w13,w17],[w56,w8,w13,w159,w51],[w56,w8,w13,w73,w51],[w42,w74,w8,w13,w17],[w56,w8,w64,w13,w17],[w42,w56,w8,w13,w159],[w42,w56,w8,w13,w73],[w58,w56,w8,w70,w17],[w60,w56,w8,w13,w17],[w58,w112,w8,w13,w17],[w56,w61,w8,w13,w17],[w8,w13,w17,w160,w51],[w56,w13,w17,w161,w51],[w162,w56,w13,w17,w51],[w8,w163,w13,w17,w51],[w56,w164,w13,w17,w51],[w56,w165,w13,w17,w51],[w48,w156,w6,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_9 : LevelN true s19_T 4 s19_d_4_9 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 14 [3457563122067906523,16101209104164085591,2848]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_10 : List (List Nat) := [[w38,w156,w6,w13,w17],[w75,w38,w13,w26,w51],[w75,w23,w13,w17,w51],[w75,w8,w13,w17,w55],[w77,w8,w13,w26,w51],[w139,w48,w6,w13,w17],[w38,w139,w6,w13,w17],[w0,w8,w6,w64,w17],[w0,w48,w6,w70,w17],[w38,w0,w13,w26,w51],[w28,w38,w0,w6,w51],[w38,w0,w6,w70,w17],[w0,w23,w13,w17,w51],[w0,w8,w13,w17,w55],[w166,w8,w13,w17,w51],[w0,w98,w13,w17,w51],[w74,w0,w13,w17,w51],[w79,w8,w6,w17,w27],[w79,w28,w8,w6,w17],[w38,w8,w13,w80,w51],[w48,w40,w13,w80,w17],[w48,w8,w13,w167,w17],[w8,w13,w80,w157,w51],[w40,w8,w13,w80,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_10 : LevelN true s19_T 4 s19_d_4_10 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 45 [18283875078401052635,9216039603717469601,13582640101063374075,15347632423684161325,17308981965238941680,6754765837734771633,186637245]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_11 : List (List Nat) := [[w42,w8,w13,w80,w17],[w168,w48,w40,w13,w17],[w168,w40,w8,w13,w17],[w168,w8,w70,w13,w17],[w58,w82,w8,w6,w17],[w38,w48,w40,w6,w13],[w169,w8,w6,w13,w51],[w53,w48,w6,w13,w17],[w48,w40,w6,w13,w170],[w171,w48,w40,w6,w13],[w172,w48,w13,w17,w51],[w8,w13,w173,w17,w51],[w174,w48,w13,w17,w51],[w48,w61,w6,w13,w17],[w175,w8,w6,w13,w17],[w40,w8,w176,w13,w17],[w177,w40,w8,w13,w17],[w8,w6,w13,w17,w72],[w42,w177,w8,w13,w17],[w8,w176,w70,w13,w17],[w8,w6,w126,w70,w17],[w60,w6,w13,w17,w157],[w178,w8,w6,w13,w17],[w8,w6,w13,w17,w179]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_11 : LevelN true s19_T 4 s19_d_4_11 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 27 [18095403919462030719,15837466320789306113,18284295314661253083,673998298036]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_12 : List (List Nat) := [[w8,w13,w157,w131,w51],[w99,w8,w6,w157,w51],[w25,w38,w40,w6,w13],[w25,w60,w6,w13,w17],[w8,w83,w13,w17,w67],[w8,w85,w83,w13,w17],[w38,w40,w83,w13,w17],[w40,w8,w83,w13,w17],[w42,w8,w83,w13,w17],[w106,w8,w85,w13,w17],[w38,w106,w40,w13,w17],[w180,w8,w13,w17,w51],[w106,w40,w8,w13,w17],[w106,w8,w70,w13,w17],[w8,w6,w119,w17,w67],[w8,w85,w6,w119,w17],[w38,w40,w6,w119,w17],[w132,w8,w85,w6,w17],[w38,w132,w40,w6,w17],[w132,w8,w13,w26,w51],[w132,w8,w6,w70,w17],[w38,w8,w13,w26,w67],[w38,w8,w85,w13,w26],[w38,w40,w8,w13,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_12 : LevelN true s19_T 4 s19_d_4_12 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 16 [13726931927019089328,18428377501301183229,56179]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_13 : List (List Nat) := [[w38,w6,w13,w17,w72],[w40,w6,w13,w17,w72],[w53,w38,w6,w13,w17],[w38,w40,w6,w13,w26],[w38,w40,w13,w26],[w102,w38,w40,w6,w13],[w38,w40,w6,w89,w13],[w28,w38,w40,w6,w13],[w42,w38,w8,w13,w26],[w38,w172,w13,w17,w51],[w38,w23,w6,w13,w51],[w38,w8,w6,w13,w55],[w38,w8,w86,w13,w51],[w38,w23,w8,w13,w51],[w38,w23,w13,w51],[w38,w8,w70,w13,w26],[w58,w38,w8,w13,w26],[w38,w8,w13,w55],[w38,w128,w6,w13,w51],[w8,w181,w13,w17,w51],[w38,w174,w13,w17,w51],[w58,w28,w38,w8,w6],[w8,w6,w13,w68,w17],[w88,w8,w6,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_13 : LevelN true s19_T 4 s19_d_4_13 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 83 [17870201672966258527,15842263801102577807,13244450710386229119,2295669266738302397,18428060635254260732,8358595125134263309,15981009121108297791,17807192665595165983,18027876321792613267,13271936576858816659,4674731856636132799,2289228628727193016,6399]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_14 : List (List Nat) := [[w38,w61,w6,w13,w17],[w38,w8,w13,w131,w51],[w99,w38,w8,w6,w51],[w53,w8,w13,w17,w26],[w53,w8,w6,w17,w27],[w28,w53,w8,w6,w17],[w40,w8,w182,w13,w17],[w183,w40,w8,w13,w17],[w40,w8,w184,w13,w26],[w135,w8,w6,w13,w17],[w23,w40,w6,w13,w17],[w29,w40,w6,w13,w17],[w23,w40,w8,w13,w17],[w23,w40,w13,w17],[w40,w8,w89,w13,w26],[w40,w185,w6,w13,w17],[w98,w40,w6,w13,w17],[w40,w8,w6,w186,w17],[w98,w40,w8,w13,w17],[w98,w40,w13,w17],[w40,w8,w186,w13,w17],[w187,w8,w6,w13,w17],[w149,w40,w6,w13,w17],[w8,w188,w6,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_14 : LevelN true s19_T 4 s19_d_4_14 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 32 [18428642792960827323,3672920636537143094,13204531959744366837,17131217836526386877,768945]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_15 : List (List Nat) := [[w8,w64,w13,w17,w26],[w189,w8,w64,w13,w17],[w8,w6,w13,w17,w41],[w42,w23,w6,w13,w17],[w42,w29,w6,w13,w17],[w8,w13,w17,w41],[w42,w23,w8,w13,w17],[w42,w23,w13,w17],[w42,w8,w89,w13,w26],[w42,w98,w8,w13,w17],[w42,w8,w186,w13,w17],[w42,w190,w6,w13,w17],[w8,w6,w13,w17,w191],[w192,w8,w6,w13,w17],[w42,w8,w193,w13,w17],[w8,w13,w194,w26,w51],[w43,w23,w6,w13,w17],[w44,w23,w6,w13,w17],[w195,w23,w13,w17,w51],[w29,w6,w13,w17,w196],[w29,w197,w6,w13,w17],[w45,w8,w6,w13,w17],[w43,w23,w8,w13,w17],[w44,w23,w8,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_15 : LevelN true s19_T 4 s19_d_4_15 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 50 [6638283429869105807,2259500704122975707,13069085752549923770,4605864098764150013,10316535556329916152,15132021856194502579,1643888053]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_16 : List (List Nat) := [[w23,w13,w17,w51,w198],[w42,w23,w13,w17,w51],[w23,w8,w70,w13,w17],[w58,w23,w8,w13,w17],[w199,w23,w13,w17,w51],[w92,w23,w13,w17,w51],[w43,w23,w13,w17],[w23,w13,w17,w51,w200],[w44,w23,w13,w17,w51],[w44,w23,w13,w17],[w23,w70,w13,w17],[w58,w23,w13,w17,w51],[w58,w23,w13,w17],[w201,w8,w89,w13,w51],[w60,w8,w13,w17,w26],[w61,w8,w13,w17,w26],[w8,w13,w17,w87],[w45,w8,w13,w17],[w8,w6,w186,w70,w17],[w98,w8,w70,w13,w17],[w58,w98,w8,w13,w17],[w8,w186,w70,w13,w17],[w58,w8,w186,w13,w17],[w189,w60,w8,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_16 : LevelN true s19_T 4 s19_d_4_16 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 87 [17694603196043097579,3678867568245411697,4302061063149010875,13670553376936885375,17432790324588113342,1070629591577254865,18354261862755728191,15812698728036293473,4268246869852805947,6412492136548779919,1126737488008837391,6150610026065825273,15787085578612988763,899215]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_17 : List (List Nat) := [[w189,w61,w8,w13,w17],[w58,w74,w8,w13,w17],[w202,w74,w8,w13,w17],[w8,w203,w13,w17,w51],[w8,w89,w204,w13,w17],[w61,w8,w6,w17,w27],[w58,w8,w6,w17,w205],[w58,w99,w8,w6,w17],[w28,w61,w8,w6,w17],[w58,w28,w8,w6,w206],[w8,w6,w70,w13,w207],[w8,w6,w70,w13,w71],[w208,w6,w70,w13,w17],[w209,w6,w70,w13,w17],[w50,w8,w13,w17,w51],[w210,w8,w13,w17,w51],[w42,w8,w6,w17,w211],[w42,w99,w8,w6,w17],[w195,w99,w8,w6,w17],[w9,w54,w40,w8,w6],[w9,w108,w8,w17,w51],[w9,w8,w6,w110,w17],[w101,w48,w8,w6,w51],[w9,w38,w48,w40,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_17 : LevelN true s19_T 4 s19_d_4_17 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 21 [11885935873508833423,4377744196217540189,55164969478373599]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_18 : List (List Nat) := [[w101,w8,w6,w17,w67],[w101,w8,w85,w6,w17],[w38,w101,w40,w6,w17],[w101,w40,w8,w6,w17],[w101,w40,w6,w17],[w42,w101,w8,w6,w17],[w102,w101,w8,w6,w51],[w9,w102,w38,w40,w6],[w9,w38,w128,w6,w51],[w212,w8,w6,w17,w51],[w213,w2,w48,w40,w6],[w54,w2,w139,w8,w6],[w0,w48,w6,w65,w51],[w38,w0,w6,w65,w51],[w139,w0,w8,w6,w65],[w0,w8,w32,w65,w51],[w0,w23,w6,w65,w51],[w0,w40,w8,w6,w65],[w0,w8,w6,w62,w65],[w54,w139,w0,w8,w6],[w54,w0,w40,w8,w6],[w108,w0,w8,w17,w51],[w63,w0,w80,w17,w51],[w0,w6,w66,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_18 : LevelN true s19_T 4 s19_d_4_18 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 29 [8970128962449538172,8036383025322008315,4540151164220527608,3260586175532830141]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_19 : List (List Nat) := [[w56,w54,w2,w40,w6],[w54,w2,w23,w6,w51],[w54,w2,w8,w6,w62],[w2,w63,w80,w65,w51],[w38,w2,w63,w6,w62],[w108,w2,w8,w65,w51],[w2,w8,w6,w46],[w54,w2,w63,w80,w51],[w54,w2,w6,w66,w51],[w54,w2,w8,w6,w55],[w108,w2,w40,w6,w17],[w2,w63,w40,w80,w17],[w42,w2,w63,w80,w17],[w214,w63,w48,w17,w51],[w42,w2,w6,w66,w17],[w49,w63,w85,w6,w17],[w2,w6,w66,w17,w67],[w38,w2,w63,w6,w55],[w38,w2,w57,w6,w51],[w38,w2,w6,w69,w51],[w215,w63,w40,w8,w17],[w2,w8,w6,w110,w159],[w56,w168,w2,w40,w17],[w56,w2,w6,w17,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_19 : LevelN true s19_T 4 s19_d_4_19 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 37 [15707780696504333327,13541132269006164464,13527665059697506127,15545256167024552907,18209829940843471614,2449322165]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_20 : List (List Nat) := [[w56,w2,w40,w6,w73],[w56,w215,w40,w8,w17],[w74,w2,w8,w6,w73],[w56,w2,w8,w100,w73],[w42,w56,w8,w216,w17],[w75,w38,w2,w6,w55],[w2,w23,w6,w17,w76],[w38,w2,w40,w6,w80],[w217,w2,w48,w6,w17],[w2,w8,w6,w81,w17],[w214,w48,w40,w6,w17],[w2,w48,w40,w6,w72],[w215,w48,w40,w6,w17],[w218,w171,w2,w48,w6],[w219,w2,w48,w40,w6],[w105,w106,w8,w17,w51],[w49,w106,w40,w6,w17],[w105,w8,w6,w17,w67],[w49,w8,w6,w26,w67],[w105,w8,w85,w6,w17],[w49,w8,w85,w6,w26],[w105,w38,w40,w6,w17],[w49,w40,w6,w17,w72],[w38,w49,w40,w6,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_20 : LevelN true s19_T 4 s19_d_4_20 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 27 [17883736105471374171,17302772421899263957,18392670056358051010,1943223783112112900,251]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_21 : List (List Nat) := [[w49,w8,w86,w6,w51],[w38,w49,w23,w6,w51],[w38,w49,w8,w6,w55],[w2,w6,w83,w17,w72],[w38,w2,w23,w6,w67],[w38,w2,w8,w6,w84],[w38,w2,w23,w85,w6],[w38,w2,w23,w40,w6],[w2,w6,w220,w17,w72],[w102,w2,w40,w6,w72],[w38,w215,w40,w6,w17],[w38,w2,w40,w86,w6],[w38,w2,w8,w6,w41],[w42,w38,w2,w23,w6],[w38,w2,w43,w23,w6],[w44,w38,w2,w23,w6],[w45,w38,w2,w8,w6],[w38,w2,w50,w6,w51],[w40,w8,w6,w221,w17],[w40,w8,w6,w137,w26],[w222,w2,w40,w8,w6],[w102,w223,w40,w8,w6],[w8,w6,w17,w41,w224],[w42,w2,w23,w6,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_21 : LevelN true s19_T 4 s19_d_4_21 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 52 [4610284133585459952,16716868668486565823,3598463838032183243,15838029365821247435,14682293404965466543,15131731151133028299,1138226952409172939,1085027928342730493,9244149]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_d_4_22 : List (List Nat) := [[w2,w23,w6,w73,w51],[w44,w2,w23,w6,w73],[w225,w23,w6,w17,w51],[w29,w225,w6,w17,w51],[w45,w2,w8,w6,w73],[w226,w2,w8,w6,w17],[w74,w2,w227,w6,w17],[w42,w2,w50,w6,w17],[w228,w2,w6,w89,w70],[w229,w37,w2,w6,w51],[w22,w2,w49,w6,w55],[w22,w2,w49,w131,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4_22 : LevelN true s19_T 4 s19_d_4_22 := levelStep_fast (nl := 110) (nx := s19_x_3) (decHints s19_P 12 [688900095880579647,57436232894951371]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s19_d_4 : List (List Nat) := ((((s19_d_4_0 ++ s19_d_4_1) ++ (s19_d_4_2 ++ (s19_d_4_3 ++ s19_d_4_4))) ++ ((s19_d_4_5 ++ (s19_d_4_6 ++ s19_d_4_7)) ++ (s19_d_4_8 ++ (s19_d_4_9 ++ s19_d_4_10)))) ++ (((s19_d_4_11 ++ (s19_d_4_12 ++ s19_d_4_13)) ++ (s19_d_4_14 ++ (s19_d_4_15 ++ s19_d_4_16))) ++ ((s19_d_4_17 ++ (s19_d_4_18 ++ s19_d_4_19)) ++ (s19_d_4_20 ++ (s19_d_4_21 ++ s19_d_4_22)))))
set_option maxRecDepth 16384 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19_l_4_0 s19_l_4_1) (LevelN_append s19_l_4_2 (LevelN_append s19_l_4_3 s19_l_4_4))) (LevelN_append (LevelN_append s19_l_4_5 (LevelN_append s19_l_4_6 s19_l_4_7)) (LevelN_append s19_l_4_8 (LevelN_append s19_l_4_9 s19_l_4_10)))) (LevelN_append (LevelN_append (LevelN_append s19_l_4_11 (LevelN_append s19_l_4_12 s19_l_4_13)) (LevelN_append s19_l_4_14 (LevelN_append s19_l_4_15 s19_l_4_16))) (LevelN_append (LevelN_append s19_l_4_17 (LevelN_append s19_l_4_18 s19_l_4_19)) (LevelN_append s19_l_4_20 (LevelN_append s19_l_4_21 s19_l_4_22)))))
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_4 : 540 = s19_d_4.length := by decide +kernel
def s19_d_5_0 : List (List Nat) := [[w230,w8,w6,w13,w17,w51],[w38,w8,w6,w13,w17,w51],[w138,w3,w63,w13,w17,w51],[w138,w3,w40,w6,w13,w17],[w22,w2,w8,w6,w70,w17],[w113,w2,w8,w6,w70,w17],[w58,w113,w2,w8,w6,w17],[w49,w8,w6,w13,w17,w51],[w2,w118,w8,w13,w17,w51],[w2,w120,w8,w6,w17,w51],[w37,w2,w63,w13,w17,w51],[w37,w2,w40,w6,w13,w17],[w37,w2,w8,w6,w70,w17],[w2,w3,w63,w40,w13,w17],[w63,w8,w13,w17,w51],[w2,w3,w63,w70,w13,w17],[w56,w2,w3,w40,w13,w17],[w42,w56,w2,w3,w13,w17],[w56,w8,w13,w17,w51],[w48,w8,w6,w13,w17,w51],[w2,w3,w48,w6,w70,w17],[w38,w2,w3,w6,w70,w17],[w53,w2,w3,w8,w6,w17],[w40,w8,w6,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_0 : LevelN true s19_T 5 s19_d_5_0 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 123 [2654127695540716091,6574002335314661405,13309177985307489115,4427302454492341171,9291906920401030420,10159334295257971596,15352225779657453931,14560062420404917466,12752140597183319864,1094639946582475793,3412533291181466555,6572149015859212991,1095273009841759579,15108448563676]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_1 : List (List Nat) := [[w2,w3,w8,w6,w64,w17],[w40,w8,w6,w13,w1,w17],[w42,w8,w6,w13,w1,w17],[w22,w40,w8,w6,w13,w17],[w63,w8,w13,w32,w17,w51],[w40,w8,w6,w13,w32,w17],[w42,w8,w6,w13,w32,w17],[w189,w8,w13,w32,w17,w51],[w8,w231,w13,w32,w17,w51],[w8,w6,w13,w232,w17,w51],[w8,w6,w13,w109,w17],[w233,w8,w6,w13,w17,w51],[w113,w63,w8,w13,w17,w51],[w113,w40,w8,w6,w13,w17],[w42,w113,w8,w6,w13,w17],[w189,w113,w8,w13,w17,w51],[w113,w8,w231,w13,w17,w51],[w63,w8,w13,w17,w114,w51],[w56,w8,w13,w17,w114,w51],[w48,w8,w6,w13,w114,w51],[w40,w8,w6,w13,w17,w114],[w42,w8,w6,w13,w17,w114],[w8,w6,w89,w13,w114,w51],[w8,w6,w234,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_1 : LevelN true s19_T 5 s19_d_5_1 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 69 [12928485490420575084,15058827825705389878,15830222178737830843,1007607510409130236,1097492590952845091,6751935864996729789,15002350143028270171,16049665452921259216,526]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_2 : List (List Nat) := [[w8,w6,w70,w13,w17,w114],[w58,w8,w6,w13,w17,w114],[w8,w6,w13,w144,w114,w51],[w37,w8,w116,w13,w17,w51],[w8,w116,w13,w17,w51],[w37,w118,w8,w13,w17,w51],[w118,w8,w13,w17,w51],[w8,w6,w119,w17,w51],[w120,w8,w6,w13,w17,w51],[w37,w63,w8,w13,w17,w51],[w56,w37,w8,w13,w17,w51],[w37,w48,w8,w6,w13,w51],[w25,w37,w8,w6,w13,w51],[w37,w40,w8,w6,w13,w17],[w42,w37,w8,w6,w13,w17],[w37,w8,w13,w26,w51],[w37,w8,w231,w13,w17,w51],[w235,w37,w8,w13,w17,w51],[w37,w8,w6,w89,w13,w51],[w28,w37,w8,w6,w13,w51],[w37,w8,w6,w70,w13,w17],[w58,w37,w8,w6,w13,w17],[w37,w8,w6,w13,w144,w51],[w145,w37,w8,w6,w13,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_2 : LevelN true s19_T 5 s19_d_5_2 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 141 [1445615052858854971,4558470884994385487,1923321692886729793,2286605906765419823,12844004400783141813,5555858046224438243,4269477889030697968,9170157675560772415,1438255969564037626,4251472761357221819,51211493277634875,1081905904988976687,13515566455780844793,4252438439971029237,13347352027867323451,10516946869726983091,53270362929969]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_3 : List (List Nat) := [[w236,w63,w8,w13,w17,w51],[w56,w236,w8,w13,w17,w51],[w59,w3,w8,w13,w17,w51],[w3,w8,w13,w65,w51],[w3,w63,w48,w13,w17,w51],[w38,w3,w63,w13,w17,w51],[w3,w63,w40,w8,w13,w17],[w42,w3,w63,w8,w13,w17],[w3,w63,w8,w70,w13,w17],[w58,w3,w63,w8,w13,w17],[w56,w8,w13,w17,w51,w124],[w56,w3,w40,w8,w13,w17],[w42,w56,w3,w8,w13,w17],[w3,w48,w40,w6,w13,w17],[w42,w3,w6,w13,w17,w157],[w3,w8,w6,w13,w17,w143],[w42,w25,w3,w6,w13,w17],[w3,w8,w85,w6,w13,w17],[w38,w3,w40,w6,w13,w17],[w38,w3,w8,w13,w26,w51],[w40,w237,w8,w6,w13,w17],[w53,w3,w8,w6,w13,w17],[w3,w40,w8,w13,w17,w26],[w189,w3,w40,w8,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_3 : LevelN true s19_T 5 s19_d_5_3 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 83 [2238320210952182635,7904304498675818260,17777604796614897670,481942269504225253,12830190601013475375,6249042707117530987,11055048370408571423,17321959944871308123,10446397697751924676,7202772020858948915,14154527]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_4 : List (List Nat) := [[w3,w8,w6,w64,w13,w17],[w42,w3,w8,w13,w17,w26],[w42,w189,w3,w8,w13,w17],[w3,w23,w8,w13,w17,w51],[w3,w23,w13,w17,w51],[w3,w8,w13,w17,w55],[w3,w98,w8,w13,w17,w51],[w3,w8,w186,w13,w17,w51],[w189,w3,w8,w70,w13,w17],[w58,w189,w3,w8,w13,w17],[w74,w3,w8,w13,w17,w51],[w3,w174,w8,w13,w17,w51],[w8,w6,w13,w238,w17,w51],[w239,w8,w6,w13,w17,w51],[w58,w28,w3,w8,w6,w17],[w8,w6,w13,w240,w17,w51],[w8,w6,w70,w13,w240,w17],[w8,w6,w13,w17,w241,w51],[w3,w6,w13,w17,w161,w51],[w162,w3,w6,w13,w17,w51],[w99,w3,w8,w6,w17,w51],[w242,w8,w6,w13,w17,w51],[w9,w40,w8,w6,w1,w17],[w42,w9,w8,w6,w1,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_4 : LevelN true s19_T 5 s19_d_5_4 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 98 [16952673508434602860,18180839920841965407,12817277778752659377,4313106935550009091,4268060018181730363,6507424053372795733,13075064438102113054,4258781435064080373,6501818601790702026,3404996558747579337,1886054148976983]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_5 : List (List Nat) := [[w9,w22,w40,w8,w6,w17],[w47,w8,w6,w17,w51],[w9,w37,w48,w8,w6,w51],[w9,w37,w40,w8,w6,w17],[w42,w9,w37,w8,w6,w17],[w9,w3,w48,w40,w6,w17],[w101,w3,w8,w6,w17,w51],[w9,w38,w3,w40,w6,w17],[w125,w49,w8,w6,w17,w51],[w37,w125,w2,w40,w6,w17],[w56,w125,w2,w3,w40,w17],[w42,w56,w125,w2,w3,w17],[w18,w8,w6,w17,w24,w51],[w243,w8,w6,w17,w24,w51],[w2,w244,w8,w6,w24,w51],[w2,w245,w8,w6,w17,w51],[w22,w2,w48,w6,w24,w51],[w2,w3,w6,w246,w17,w51],[w2,w3,w48,w40,w6,w24],[w38,w2,w63,w6,w17,w51],[w38,w2,w40,w6,w17],[w18,w247,w8,w6,w17,w51],[w247,w243,w8,w6,w17,w51],[w247,w49,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_5 : LevelN true s19_T 5 s19_d_5_5 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 73 [17363610892393727021,17651842226319290120,13092086995641995201,2575698619839201781,2650285630093598496,793990864531477522,8898019378093296508,12905825026465037180,131859]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_6 : List (List Nat) := [[w18,w2,w40,w8,w6,w17],[w42,w18,w2,w8,w6,w17],[w56,w18,w8,w17,w51],[w18,w40,w8,w6,w17,w51],[w18,w40,w8,w6,w17],[w42,w18,w8,w6,w17],[w145,w18,w8,w6,w17,w51],[w248,w2,w40,w8,w6,w17],[w2,w8,w6,w249,w17,w51],[w250,w8,w6,w17,w51],[w2,w243,w63,w8,w17,w51],[w56,w2,w243,w8,w17,w51],[w2,w243,w48,w6,w17,w51],[w38,w2,w243,w6,w17,w51],[w2,w243,w40,w8,w6,w17],[w42,w2,w243,w8,w6,w17],[w251,w243,w8,w6,w17,w51],[w252,w243,w8,w6,w17,w51],[w243,w63,w8,w17,w51],[w56,w243,w8,w17,w51],[w243,w40,w8,w6,w17,w51],[w243,w40,w8,w6,w17],[w42,w243,w8,w6,w17],[w145,w243,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_6 : LevelN true s19_T 5 s19_d_5_6 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 64 [13317675768026435891,801139050633810144,4697885488358155,1216173870507155763,845369768103948465,3709764377126861582,185293659]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_7 : List (List Nat) := [[w2,w253,w8,w6,w17,w51],[w253,w8,w6,w17,w51],[w2,w8,w254,w6,w17,w51],[w56,w22,w2,w40,w6,w17],[w56,w255,w2,w8,w17,w51],[w38,w22,w2,w6,w26,w51],[w2,w8,w6,w256,w17,w51],[w2,w40,w8,w6,w256,w17],[w22,w2,w23,w6,w17,w51],[w22,w2,w8,w6,w17,w55],[w257,w63,w8,w6,w17,w51],[w56,w257,w8,w6,w17,w51],[w257,w40,w8,w6,w17],[w42,w257,w8,w6,w17],[w42,w56,w2,w6,w17,w114],[w2,w8,w6,w80,w114,w51],[w2,w40,w8,w258,w6,w17],[w259,w2,w40,w8,w6,w17],[w42,w259,w2,w8,w6,w17],[w8,w6,w126,w17,w51],[w2,w8,w6,w114,w131,w51],[w37,w2,w49,w40,w6,w17],[w105,w37,w8,w6,w17,w51],[w2,w49,w63,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_7 : LevelN true s19_T 5 s19_d_5_7 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 99 [17443235275885265130,4275388546388015457,14064781908877903391,13598531924451441620,4016842242243997872,13740676766333066931,15903155254244654807,2397246999736528603,12734211876940149280,31332385180471]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_8 : List (List Nat) := [[w75,w2,w49,w6,w17,w51],[w2,w49,w48,w8,w6,w51],[w2,w49,w40,w8,w6,w17],[w2,w49,w40,w6,w17],[w42,w2,w49,w8,w6,w17],[w102,w2,w49,w8,w6,w51],[w260,w49,w8,w6,w17,w51],[w105,w49,w8,w6,w17,w51],[w105,w8,w6,w17,w51],[w261,w49,w8,w6,w17,w51],[w49,w63,w8,w6,w17,w51],[w56,w49,w8,w6,w17,w51],[w49,w48,w8,w6,w51],[w25,w49,w8,w6,w51],[w49,w40,w8,w6,w17,w51],[w49,w40,w8,w6,w17],[w42,w49,w8,w6,w17],[w49,w8,w6,w26,w51],[w102,w49,w8,w6,w51],[w49,w8,w231,w6,w17,w51],[w235,w49,w8,w6,w17,w51],[w49,w8,w6,w144,w51],[w145,w49,w8,w6,w51],[w37,w8,w6,w262,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_8 : LevelN true s19_T 5 s19_d_5_8 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 188 [8970011503781986224,16118577356957758219,18121214395472279491,17640529043037322364,17303734945054424226,4878436481510289174,9045059810079668,197067849771988722,2309795989733646991,4396088330203200270,1797252020327742331,13713455896254577787,4430212658019938480,8874046469040717067,2052323049884565727,5833409464366020848,12851287621267075106,472627802583801895,8872799411304935346,126103254796549902,266754576292535388]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_9 : List (List Nat) := [[w37,w2,w115,w6,w17,w51],[w37,w2,w40,w6,w116,w17],[w2,w40,w8,w6,w116,w17],[w42,w2,w8,w6,w116,w17],[w37,w132,w8,w6,w17,w51],[w37,w2,w118,w40,w6,w17],[w2,w132,w8,w6,w17,w51],[w132,w8,w6,w17,w51],[w2,w118,w40,w8,w6,w17],[w2,w8,w6,w121,w17,w51],[w37,w2,w63,w48,w6,w51],[w37,w2,w63,w40,w6,w17],[w122,w2,w8,w6,w17,w51],[w56,w37,w2,w40,w6,w17],[w37,w2,w8,w6,w80,w51],[w37,w2,w48,w40,w6],[w2,w8,w6,w17,w134,w51],[w2,w40,w8,w6,w17,w134],[w37,w2,w40,w8,w6,w26],[w102,w37,w2,w40,w6],[w42,w37,w2,w8,w6,w26],[w37,w2,w23,w8,w6,w51],[w37,w2,w23,w6,w51],[w37,w2,w8,w6,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_9 : LevelN true s19_T 5 s19_d_5_9 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 167 [17595340232708351226,4254533792033344273,3798721891432593948,17652904990369003899,12901590231451374011,3743114651176707568,5738227716647019760,7417493633369616568,3510471294583959737,2243343146303144159,16112273610251744444,3443924349733876928,16480860933883129750,5439076538299163377,10370088169775743199,130216772582567955,819438562758886543,14175573367398857200,4254098450943721217,5425589333787675215,307375]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_10 : List (List Nat) := [[w37,w2,w128,w6,w51],[w2,w8,w6,w123,w17,w51],[w37,w8,w6,w263,w17,w51],[w37,w2,w8,w6,w131,w51],[w2,w3,w40,w8,w6,w65],[w42,w2,w3,w8,w6,w65],[w54,w2,w3,w40,w6,w51],[w54,w2,w3,w40,w6],[w108,w2,w3,w17,w51],[w2,w3,w63,w80,w17,w51],[w2,w3,w6,w66,w17,w51],[w2,w3,w63,w85,w6,w17],[w2,w3,w63,w220,w17,w51],[w2,w63,w40,w8,w6,w17],[w2,w63,w40,w237,w6,w17],[w2,w3,w63,w40,w220,w17],[w54,w2,w8,w6,w51],[w2,w63,w48,w6,w17,w51],[w264,w2,w3,w40,w6,w17],[w2,w3,w6,w110,w17],[w56,w2,w265,w40,w6,w17],[w42,w56,w2,w265,w6,w17],[w56,w266,w8,w6,w17,w51],[w56,w108,w2,w3,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_10 : LevelN true s19_T 5 s19_d_5_10 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 79 [13020948525409771887,4585162175967679476,3417269737669460923,13645746119130789560,13526474510955953079,13207748769121089223,8884251296714808116,12324894758040314443,775891759283]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_11 : List (List Nat) := [[w56,w2,w3,w6,w17,w143],[w56,w2,w3,w85,w6,w17],[w56,w2,w40,w8,w6,w17],[w56,w2,w40,w237,w6,w17],[w56,w2,w3,w40,w220,w17],[w56,w218,w2,w3,w40,w17],[w42,w56,w2,w8,w6,w17],[w2,w3,w6,w17,w160,w51],[w56,w3,w6,w17,w267,w51],[w56,w2,w6,w17,w241,w51],[w2,w3,w40,w6,w110,w17],[w2,w3,w6,w80,w157,w51],[w2,w3,w40,w6,w80,w17],[w169,w2,w3,w6,w51],[w2,w3,w48,w40,w6,w170],[w2,w48,w40,w6,w17],[w2,w3,w6,w17,w72],[w42,w177,w2,w3,w6,w17],[w2,w3,w40,w6,w83,w17],[w2,w3,w40,w6,w17,w72],[w38,w2,w3,w40,w6,w26],[w38,w2,w3,w23,w6,w51],[w38,w2,w3,w8,w6,w55],[w38,w2,w3,w6,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_11 : LevelN true s19_T 5 s19_d_5_11 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 86 [12750635245438720853,12877602487274769243,14649295838907511302,4398745573051282299,13237153247317113679,12735818796056490960,18353271820166149072,9231530159597484899,125468432871521695,7060974742013063195,52171]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_12 : List (List Nat) := [[w135,w2,w3,w8,w6,w17],[w2,w3,w23,w40,w6,w17],[w223,w3,w40,w8,w6,w17],[w2,w3,w98,w40,w6,w17],[w2,w3,w40,w6,w137,w17],[w2,w268,w3,w40,w6,w17],[w2,w3,w8,w6,w17,w41],[w42,w2,w3,w23,w6,w17],[w42,w223,w3,w8,w6,w17],[w42,w2,w3,w98,w6,w17],[w31,w8,w6,w17,w51],[w2,w23,w6,w17,w51,w124],[w2,w3,w43,w23,w6,w17],[w44,w2,w3,w23,w6,w17],[w45,w2,w3,w8,w6,w17],[w45,w2,w3,w6,w17],[w2,w3,w50,w6,w17,w51],[w125,w40,w8,w6,w13,w17],[w63,w8,w13,w17,w24,w51],[w56,w8,w13,w17,w24,w51],[w48,w8,w6,w13,w24,w51],[w40,w8,w6,w13,w17,w24],[w42,w8,w6,w13,w17,w24],[w52,w8,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_12 : LevelN true s19_T 5 s19_d_5_12 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 118 [13217883740849828747,12959095518578129074,18355721162752513973,17489932747696466957,6571679208122463221,16713052487371432096,13022369013583916875,7754088007349695167,1008437636193581355,11033354373473998300,15119692474646826826,3243424898397977348,14050867688166644509,14049875505138711419,62107707]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_13 : List (List Nat) := [[w8,w6,w89,w13,w24,w51],[w8,w6,w137,w13,w17,w51],[w8,w6,w137,w17,w51],[w8,w6,w70,w13,w17,w24],[w58,w8,w6,w13,w17,w24],[w138,w63,w8,w13,w17,w51],[w56,w138,w8,w13,w17,w51],[w138,w48,w8,w6,w13,w51],[w138,w40,w8,w6,w13,w17],[w42,w138,w8,w6,w13,w17],[w138,w8,w6,w89,w13,w51],[w138,w8,w6,w70,w13,w17],[w58,w138,w8,w6,w13,w17],[w247,w63,w8,w13,w17,w51],[w56,w247,w8,w13,w17,w51],[w54,w2,w8,w6,w13,w51],[w2,w63,w8,w6,w70,w17],[w63,w0,w8,w13,w17,w51],[w59,w2,w63,w8,w17,w51],[w2,w63,w8,w13,w65,w51],[w54,w2,w63,w8,w13,w51],[w2,w63,w48,w13,w17,w51],[w38,w2,w63,w13,w17,w51],[w2,w63,w40,w8,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_13 : LevelN true s19_T 5 s19_d_5_13 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 94 [8897893212760327092,13708776102570107204,4540984138260923322,2091063256703831567,13528449068732992588,13455825702603722427,6558852712718646195,11598380628625084639,17929075562246156235,10311221003525631896,17370171661459849481,50277494983]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_14 : List (List Nat) := [[w42,w2,w63,w8,w13,w17],[w2,w63,w8,w70,w13,w17],[w58,w2,w63,w8,w13,w17],[w56,w8,w13,w17,w51,w269],[w56,w2,w40,w8,w13,w17],[w42,w56,w2,w8,w13,w17],[w75,w2,w8,w6,w70,w17],[w2,w0,w8,w6,w70,w17],[w168,w2,w8,w13,w17,w51],[w82,w2,w8,w6,w17,w51],[w2,w48,w40,w6,w13,w17],[w2,w48,w8,w6,w70,w17],[w2,w106,w8,w13,w17,w51],[w38,w2,w40,w6,w13,w17],[w38,w2,w8,w6,w70,w17],[w53,w2,w8,w6,w13,w17],[w53,w2,w8,w6,w17],[w2,w8,w6,w64,w13,w17],[w2,w8,w6,w64,w17],[w2,w8,w184,w6,w70,w17],[w2,w8,w6,w89,w70,w17],[w8,w6,w89,w13,w17,w51],[w60,w2,w8,w6,w13,w17],[w8,w6,w70,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_14 : LevelN true s19_T 5 s19_d_5_14 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 107 [6623583450005491935,17707538969527185967,10316325470049415949,4675748871676835258,16203893206449050043,13970412107317660848,14669034186577065908,13499769565870798163,16203717244864360677,3871894260670139888,15050848794482338907,6621406074617702651,17929900001326739476,4255439138353134496,5987291]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_15 : List (List Nat) := [[w2,w61,w8,w6,w13,w17],[w59,w8,w6,w13,w17,w51],[w59,w8,w6,w17,w51],[w8,w6,w13,w65,w51],[w54,w8,w6,w13,w17,w51],[w54,w8,w6,w13,w51],[w56,w63,w8,w13,w17,w51],[w56,w63,w13,w17,w51],[w63,w48,w6,w13,w17,w51],[w38,w63,w6,w13,w17,w51],[w63,w40,w8,w6,w13,w17],[w63,w8,w13,w17,w26,w51],[w102,w63,w8,w13,w17,w51],[w63,w8,w6,w70,w13,w17],[w59,w63,w8,w13,w17,w51],[w59,w63,w8,w17,w51],[w59,w8,w13,w17,w51],[w63,w8,w13,w17,w65,w51],[w63,w8,w13,w65,w51],[w8,w13,w65,w51],[w54,w63,w8,w13,w17,w51],[w54,w63,w8,w13,w51],[w63,w48,w8,w13,w17,w51],[w63,w48,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_15 : LevelN true s19_T 5 s19_d_5_15 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 238 [12773540317301265243,14718067851656032531,17631375876043104580,6553897518755446285,72340973479264481,1012108016265927601,428154092217306609,13481614403706851106,429442548516184287,4258064640971094383,12626751104587873041,14480954607791869700,17464702051519760751,18270826305022545677,4318404463860596237,1116626586865449837,17418535469802376113,1244325671370547040,13473273756350633216,1161361071050128559,17582580328334069691,17418621665563205610,1995559665782354266,18140411247772950491,2276846347648471069,18139286262228320532,13533349855696575259,5565127585475715003,11457622488527534703,12789956795593468913,75350708131150843,12745211115106726223,6845541931107180787,17803256324129930675,33053]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_16 : List (List Nat) := [[w63,w8,w13,w17,w157,w51],[w25,w63,w8,w13,w17,w51],[w38,w63,w8,w13,w17,w51],[w38,w63,w13,w17,w51],[w63,w40,w8,w13,w17,w51],[w63,w40,w8,w13,w17],[w42,w63,w8,w13,w17],[w270,w63,w8,w13,w17,w51],[w63,w8,w89,w13,w17,w51],[w63,w8,w13,w17,w27,w51],[w28,w63,w8,w13,w17,w51],[w271,w63,w8,w13,w17,w51],[w63,w8,w70,w13,w17,w51],[w63,w8,w70,w13,w17],[w58,w63,w8,w13,w17],[w272,w63,w8,w13,w17,w51],[w63,w8,w13,w144,w17,w51],[w145,w63,w8,w13,w17,w51],[w8,w6,w140,w13,w17,w51],[w56,w75,w8,w13,w17,w51],[w56,w75,w13,w17,w51],[w56,w40,w8,w6,w13,w17],[w42,w56,w8,w6,w13,w17],[w56,w8,w184,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_16 : LevelN true s19_T 5 s19_d_5_16 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 191 [14995779217504935408,17348180206620368650,18379716925708164884,17852106172917547549,3166277837891022605,2440742219552906203,5892668887314603509,12623864012094526939,13824656665614469881,2158560931615587251,10528848305305533393,16986426587430719163,18117895598881092031,13763297053870513961,13987602507973648136,16087453739156308411,6752321848383094305,17677670581275778837,135067925869342480,224600741428198845,17524032966994506207,13497547246419276061,13491442671322149343,134998844993765855,17735702553208535998,99956592317780765,17358836413846658549,5698095527336849350,13525329043155787253,8013508696327041299,3390853408718010873,3]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_17 : List (List Nat) := [[w189,w56,w8,w13,w17,w51],[w56,w8,w231,w13,w17,w51],[w195,w56,w8,w13,w17,w51],[w56,w8,w13,w17,w273,w51],[w56,w8,w140,w13,w17,w51],[w56,w8,w13,w17,w51,w274],[w56,w8,w275,w13,w17,w51],[w56,w0,w8,w13,w17,w51],[w56,w0,w13,w17,w51],[w56,w48,w8,w13,w17,w51],[w56,w8,w13,w17,w157,w51],[w25,w56,w8,w13,w17,w51],[w56,w38,w8,w13,w17,w51],[w56,w40,w8,w13,w17,w51],[w56,w40,w8,w13,w17],[w56,w8,w13,w17,w51,w198],[w42,w56,w8,w13,w17,w51],[w42,w56,w8,w13,w17],[w56,w270,w8,w13,w17,w51],[w56,w8,w89,w13,w17,w51],[w28,w56,w8,w13,w17,w51],[w56,w8,w70,w13,w17,w51],[w56,w8,w70,w13,w17],[w58,w56,w8,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_17 : LevelN true s19_T 5 s19_d_5_17 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 126 [11620786430941389045,13672728294159285183,4746517058913647379,16070425714129875889,6061269237268871953,349330097252986896,5861788818249481919,15804749407923338229,12978806501878513627,16110534707786675359,2160674348702169633,18155668290309936596,16103182601032561423,18356308923352068433,1133609811068304347,14939869334476632819,4313135305552098224,12740466996334689215,890488217843]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_18 : List (List Nat) := [[w58,w56,w8,w13,w17],[w56,w8,w13,w144,w17,w51],[w56,w8,w13,w17,w51,w276],[w202,w56,w8,w13,w17,w51],[w145,w56,w8,w13,w17,w51],[w8,w277,w6,w13,w17,w51],[w8,w156,w6,w13,w17],[w75,w48,w6,w13,w17,w51],[w75,w38,w6,w13,w17,w51],[w75,w40,w8,w6,w13,w17],[w75,w8,w13,w17,w26,w51],[w75,w8,w6,w70,w13,w17],[w278,w8,w6,w13,w17,w51],[w77,w8,w6,w13,w17,w51],[w139,w0,w8,w6,w13,w17],[w139,w8,w6,w13,w17],[w79,w0,w8,w6,w13,w17],[w0,w48,w6,w13,w17,w51],[w38,w0,w6,w13,w17,w51],[w0,w40,w8,w6,w13,w17],[w42,w0,w8,w6,w13,w17],[w0,w8,w13,w17,w26,w51],[w189,w0,w8,w13,w17,w51],[w0,w8,w231,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_18 : LevelN true s19_T 5 s19_d_5_18 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 174 [17677156079465943519,4295408594145983244,8439170673054703374,18037443814141180063,5841169701251298589,2160691942028734811,17486665591840657877,13641930095487337757,1413918971675352563,6909962178856454897,15256317339994824180,6563466446571110726,3661498924447808461,3727838303883254997,17498133662290214767,4382356339980715549,17681659495622048465,16076993953579910413,2271536010391135841,3263416152767683423,13788820593949496755,18281251176046410973,2492212387837328289,13536630936922165375,3401441434385]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_19 : List (List Nat) := [[w235,w0,w8,w13,w17,w51],[w0,w8,w6,w17,w27,w51],[w28,w0,w8,w6,w17,w51],[w0,w8,w6,w70,w13,w17],[w0,w8,w6,w70,w17],[w58,w0,w8,w6,w13,w17],[w48,w8,w13,w80,w17,w51],[w8,w13,w80,w17,w51],[w168,w48,w8,w13,w17,w51],[w168,w8,w13,w17,w51],[w82,w8,w6,w13,w17,w51],[w38,w48,w8,w6,w13,w51],[w48,w8,w6,w13,w157,w51],[w48,w40,w8,w6,w13,w17],[w48,w40,w6,w13,w17,w51],[w48,w40,w6,w13,w17],[w42,w48,w8,w6,w13,w17],[w270,w48,w6,w13,w17,w51],[w48,w8,w231,w13,w17,w51],[w235,w48,w8,w13,w17,w51],[w48,w8,w6,w70,w13,w17],[w58,w48,w8,w6,w13,w17],[w40,w8,w6,w13,w17,w157],[w42,w8,w6,w13,w17,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_19 : LevelN true s19_T 5 s19_d_5_19 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 179 [6128829915022569684,17825775048266486073,10634050762624555936,10633908272216890201,3266719835225464307,512831136950762425,2572161346740281090,17542047468084724658,4924437653272594205,267184990147590971,5841218130321808882,4736527995957042978,17443831628580876767,17614104980303765308,13093036953861144421,16075350336042233269,18406171936221361777,5541430840877106973,13499291376501381964,18181277948147850095,13672283833037348800,9736205965497327451,2158739210943009247,2159882699894635304,9212989679204360065,7502429455631523315,17130417677806778015]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_20 : List (List Nat) := [[w102,w8,w6,w13,w157,w51],[w8,w176,w13,w17,w51],[w177,w8,w13,w17,w51],[w8,w6,w89,w13,w157,w51],[w8,w6,w126,w13,w17,w51],[w8,w6,w70,w13,w17,w157],[w58,w8,w6,w13,w17,w157],[w8,w6,w13,w144,w157,w51],[w8,w6,w13,w17,w143],[w8,w6,w279,w13,w17,w51],[w25,w38,w8,w6,w13,w51],[w25,w40,w8,w6,w13,w17],[w42,w25,w8,w6,w13,w17],[w25,w8,w6,w70,w13,w17],[w58,w25,w8,w6,w13,w17],[w38,w8,w83,w13,w17,w51],[w8,w83,w13,w17,w51],[w38,w106,w8,w13,w17,w51],[w106,w8,w13,w17,w51],[w38,w8,w6,w119,w17,w51],[w38,w132,w8,w6,w17,w51],[w132,w8,w6,w13,w17,w51],[w38,w8,w6,w13,w17,w67],[w38,w8,w85,w6,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_20 : LevelN true s19_T 5 s19_d_5_20 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 170 [1160718687024124432,1421932975302435072,8655343997022437444,13043570465446277179,2161088463174851829,12949484693257272200,4304205649247235317,13788869899633656287,384412357386051061,5184208865888767568,16135196007859076111,4304043893130638913,16090562252352983964,16089424072797127569,18136809017262228881,1419048527091034397,11033244102875976159,18127515285330190267,9204016067158133021,17339385623699050277,13339094438224009757,16094571981653669307,6340102764158120593,42130194205]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_21 : List (List Nat) := [[w8,w85,w6,w13,w17],[w38,w40,w8,w6,w13,w17],[w38,w40,w6,w13,w17,w51],[w38,w40,w6,w13,w17],[w42,w38,w8,w6,w13,w17],[w38,w270,w6,w13,w17,w51],[w38,w8,w6,w13,w26,w51],[w38,w8,w13,w26,w51],[w102,w38,w8,w6,w13,w51],[w38,w8,w231,w13,w17,w51],[w235,w38,w8,w13,w17,w51],[w38,w8,w6,w89,w13,w51],[w28,w38,w8,w6,w13,w51],[w38,w8,w6,w70,w13,w17],[w58,w38,w8,w6,w13,w17],[w38,w8,w6,w13,w144,w51],[w145,w38,w8,w6,w13,w51],[w171,w8,w6,w13,w17,w51],[w40,w8,w6,w13,w220,w17],[w218,w40,w8,w6,w13,w17],[w40,w8,w6,w13,w280,w17],[w53,w40,w8,w6,w13,w17],[w53,w8,w6,w13,w17],[w40,w8,w6,w13,w17,w170]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_21 : LevelN true s19_T 5 s19_d_5_21 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 206 [6455982495109084597,17762724540696607502,18396942766423623965,9168479851951149341,14986848294953252340,16102934874601519098,15842468267597561233,14950962284666745295,13411149730357312955,13083483709426672095,6614942133276845051,17357395360523133407,66704964687422749,17761917318835346929,12817214981370142620,17897264743777980162,12817045656484764620,554469489113037573,12793352124430651153,12817063943383800661,2936130438042049289,2440734647845102047,12330289126979280372,17561148059433426747,7052387380646320669,2158839068535496184,17735702802815728603,16094645838503075825,2161656017337394977,13047983319985533179,12953959901496024669,17932132232906608219,12736706473966421789,15500812406964887035,5484807935217048892]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_22 : List (List Nat) := [[w171,w40,w8,w6,w13,w17],[w40,w8,w184,w6,w13,w17],[w40,w8,w6,w13,w17,w26],[w40,w8,w13,w17,w26],[w189,w40,w8,w6,w13,w17],[w189,w40,w8,w13,w17],[w102,w40,w8,w6,w13,w17],[w40,w8,w6,w89,w13,w17],[w40,w8,w6,w13,w17,w27],[w28,w40,w8,w6,w13,w17],[w271,w40,w8,w6,w13,w17],[w8,w6,w64,w13,w17],[w42,w8,w6,w13,w17,w26],[w42,w8,w13,w17,w26],[w42,w189,w8,w13,w17],[w42,w102,w8,w6,w13,w17],[w42,w8,w6,w89,w13,w17],[w42,w8,w6,w13,w17,w27],[w42,w28,w8,w6,w13,w17],[w42,w271,w8,w6,w13,w17],[w8,w193,w13,w17,w51],[w172,w8,w13,w17,w51],[w281,w8,w6,w13,w17,w51],[w282,w8,w6,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_22 : LevelN true s19_T 5 s19_d_5_22 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 188 [15845666755719142747,17780738363253279963,13970038629465186236,15784023769690783157,15813810570322097627,13457283295869794399,13670032199311556029,17014033976400813565,2161659509932250587,13524571028979702541,6602804380966960061,18227505981955366875,18213084327833624365,2158000336526851357,2440753450240170954,7801956376224472569,7862710806197984060,16108564392389316187,16114439933048633809,13411697612600292817,13627326017435409918,16995773548724920299,16121721025262738267,16121740003954636497,1017245887517933521,16094552241974786907,2160654273090474465,13092775418562067446,16501264068266769182,8205366176616485808,13060926396919586303,1291093]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_23 : List (List Nat) := [[w8,w6,w13,w194,w17,w51],[w283,w8,w6,w13,w17,w51],[w8,w184,w13,w26,w51],[w8,w184,w6,w70,w13,w17],[w23,w8,w6,w13,w17,w51],[w23,w6,w13,w17,w51],[w29,w8,w6,w13,w17,w51],[w29,w6,w13,w17,w51],[w8,w6,w13,w17,w55],[w23,w8,w13,w17,w51],[w23,w13,w17,w51],[w8,w89,w13,w26,w51],[w8,w70,w13,w17,w26],[w58,w8,w13,w17,w26],[w8,w13,w17,w55],[w8,w185,w6,w13,w17,w51],[w98,w8,w6,w13,w17,w51],[w8,w6,w186,w13,w17,w51],[w8,w6,w186,w17,w51],[w189,w8,w6,w70,w13,w17],[w98,w8,w13,w17,w51],[w8,w186,w13,w17,w51],[w189,w8,w70,w13,w17],[w58,w189,w8,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_23 : LevelN true s19_T 5 s19_d_5_23 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 329 [6582614357886835634,2399888618297107377,4251681427430436866,5853293796726079547,3521610346621132635,6885192355266157818,16275970502864122801,2158277226702708213,2735193107306789758,15122960134031073083,2158720516094292921,4268245993924976526,16085515704806388656,6548760931466842209,936849146141548037,13699372487296475340,12950489815444479829,2661674787388016115,16275916823151100383,15828462611445128701,12822274870121325023,15791013238144889779,17722191539577549279,9159756157564972829,16157683039201255227,13555254345394429425,12948041471806525919,12817204678408122371,12950085194613661172,5828702132736605619,15838911374588369755,11303786522360090171,17428714019060298207,573007966717993913,6439916571339995963,6565775330860195614,6490726978204799717,15861098314529484891,13969904068263276609,18383114305354615742,7052449000289407291,945190496850870300,206884305413001695,2292859001457683697,206919489554830401,207125266004049331,13536483671266276274,13536654242407495099,4264959406149656334,59]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_24 : List (List Nat) := [[w8,w284,w6,w13,w17,w51],[w128,w8,w6,w13,w17,w51],[w102,w8,w231,w13,w17,w51],[w8,w6,w13,w152,w17,w51],[w74,w8,w6,w13,w17,w51],[w285,w8,w6,w13,w17,w51],[w74,w8,w13,w17,w51],[w8,w231,w89,w13,w17,w51],[w271,w8,w231,w13,w17,w51],[w174,w8,w13,w17,w51],[w235,w8,w89,w13,w17,w51],[w190,w8,w6,w13,w17,w51],[w8,w89,w286,w13,w17,w51],[w8,w6,w89,w70,w13,w17],[w58,w8,w6,w89,w13,w17],[w58,w8,w6,w17,w27,w51],[w58,w8,w6,w17,w27],[w8,w6,w13,w17,w148],[w149,w8,w6,w13,w17,w51],[w28,w8,w6,w70,w13,w17],[w28,w8,w6,w17,w51,w287],[w58,w28,w8,w6,w13,w17],[w58,w28,w8,w6,w17,w51],[w58,w28,w8,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_24 : LevelN true s19_T 5 s19_d_5_24 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 174 [16085468179503644987,13090058770852214705,16214463964504462261,9177845518087230896,6189104708399651601,5770719720509932255,14703424119756742491,4268105889169334459,6607033107737575903,2157816012533906357,12951707734238036238,17680953685624208309,3727576277058297901,2440735064497795899,12818652282897404860,4403943015629011797,13387446552675242207,207125245883299259,15824752086649790300,6612706994417754012,12950859252414233435,3]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_25 : List (List Nat) := [[w8,w6,w13,w151,w17],[w288,w8,w6,w13,w17,w51],[w8,w6,w70,w13,w152,w17],[w60,w8,w6,w70,w13,w17],[w60,w8,w6,w13,w17],[w8,w6,w70,w13,w17,w289],[w288,w8,w6,w70,w13,w17],[w61,w8,w6,w13,w17],[w8,w6,w290,w13,w17,w51],[w8,w6,w13,w17,w161,w51],[w162,w8,w6,w13,w17,w51],[w8,w13,w17,w131,w51],[w291,w8,w13,w17,w51],[w8,w6,w17,w211,w51],[w99,w8,w6,w13,w17,w51],[w99,w8,w6,w17,w51],[w8,w154,w6,w13,w17,w51],[w155,w8,w6,w13,w17,w51],[w8,w6,w292,w13,w17,w51],[w293,w48,w8,w6,w17,w51],[w38,w293,w8,w6,w17,w51],[w293,w40,w8,w6,w17],[w42,w293,w8,w6,w17],[w9,w54,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_25 : LevelN true s19_T 5 s19_d_5_25 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 216 [12818877698994545119,10390331371760082355,16111975368575761212,6436261651333119746,6718303788611753269,16083231640179040093,9358318619952862033,3313507892367793658,4268323028042178368,1121666468004182940,2160518572554270009,2890743282912181077,16127141731790336479,1566411404883129602,1564324924654477115,2158729037849798971,17670771636534632408,1529832239539766433,13095153873097855711,4700401579014970027,16092568302913541467,16095779168475544578,17698116374222493202,12770901608627263899,12683644068524651957,6582974492306004821,16552236388727942229,31904561]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_26 : List (List Nat) := [[w9,w54,w8,w6,w51],[w9,w63,w8,w32,w17,w51],[w9,w63,w48,w6,w17,w51],[w9,w38,w63,w6,w17,w51],[w9,w63,w40,w8,w6,w17],[w9,w40,w8,w6,w32,w17],[w42,w9,w8,w6,w32,w17],[w9,w8,w6,w232,w17,w51],[w9,w8,w6,w140,w17,w51],[w9,w56,w75,w8,w17,w51],[w9,w56,w40,w8,w6,w17],[w42,w9,w56,w8,w6,w17],[w9,w8,w277,w6,w17,w51],[w9,w75,w48,w6,w17,w51],[w9,w75,w38,w6,w17,w51],[w9,w75,w40,w8,w6,w17],[w9,w38,w48,w8,w6,w51],[w9,w48,w40,w8,w6,w17],[w9,w48,w40,w6,w17],[w42,w9,w48,w8,w6,w17],[w38,w101,w8,w6,w17,w51],[w101,w8,w6,w17,w51],[w9,w38,w8,w6,w17,w67],[w9,w38,w8,w85,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_26 : LevelN true s19_T 5 s19_d_5_26 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 89 [1997367184133775121,3480477328753627871,16121539524040805629,1359835913956809234,4250007635036695609,16104324709348995103,16123218669930936850,5497981402651872274,2234339346014493531,16118715068606182592,12992624202752064786,2512739292775433139,1131004797901471664,8961339582787560159,33382339295]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_27 : List (List Nat) := [[w9,w38,w40,w8,w6,w17],[w9,w38,w40,w6,w17],[w42,w9,w38,w8,w6,w17],[w9,w102,w38,w8,w6,w51],[w9,w40,w8,w184,w6,w17],[w9,w102,w40,w8,w6,w17],[w42,w9,w102,w8,w6,w17],[w9,w8,w6,w194,w17,w51],[w9,w283,w8,w6,w17,w51],[w9,w8,w284,w6,w17,w51],[w9,w128,w8,w6,w17,w51],[w125,w2,w63,w48,w17,w51],[w38,w125,w2,w63,w17,w51],[w125,w2,w63,w40,w8,w17],[w56,w125,w2,w40,w8,w17],[w42,w56,w125,w2,w8,w17],[w125,w2,w48,w40,w6,w17],[w38,w125,w2,w40,w6,w17],[w54,w2,w8,w6,w24,w51],[w136,w2,w8,w6,w17,w51],[w2,w63,w48,w6,w24,w51],[w2,w8,w6,w232,w24,w51],[w2,w8,w6,w246,w17,w51],[w2,w8,w277,w6,w24,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_27 : LevelN true s19_T 5 s19_d_5_27 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 68 [8956746162223719135,8943440852550619871,17272654852312001404,2512863784065692865,3310517558367628786,13479627925011685186,1564264395216852405,4598259928024818399,2148775641555865420,18063987854598241227,279239]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_28 : List (List Nat) := [[w75,w2,w48,w6,w24,w51],[w213,w2,w48,w8,w6,w51],[w2,w48,w40,w8,w6,w24],[w2,w48,w40,w6,w24],[w42,w2,w48,w8,w6,w24],[w102,w2,w40,w8,w6,w24],[w2,w40,w8,w294,w6,w17],[w52,w2,w40,w8,w6,w17],[w42,w102,w2,w8,w6,w24],[w42,w52,w2,w8,w6,w17],[w2,w128,w8,w6,w24,w51],[w52,w8,w6,w17,w51,w269],[w138,w2,w63,w48,w6,w51],[w138,w2,w48,w40,w6],[w54,w247,w2,w8,w6,w51],[w247,w8,w6,w137,w17,w51],[w2,w0,w8,w6,w65,w51],[w54,w2,w0,w8,w6,w51],[w2,w63,w139,w8,w6,w17],[w0,w8,w6,w17,w65,w51],[w0,w8,w6,w65,w51],[w54,w0,w8,w6,w51],[w63,w139,w0,w8,w6,w17],[w63,w0,w8,w32,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_28 : LevelN true s19_T 5 s19_d_5_28 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 102 [12733865423999786443,8970170099570293948,13238251118941507275,17461067287182373093,13024612143519674611,12689330738135625959,1366063724021885884,17952156285141180363,10309083875399148077,2512933491045371929,16114492981920075292,1288799092209335842,12768513160793763313,15002299265092423515,13992105917617476342,1]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_29 : List (List Nat) := [[w63,w0,w48,w6,w17,w51],[w38,w63,w0,w6,w17,w51],[w63,w0,w40,w8,w6,w17],[w56,w2,w8,w6,w65,w51],[w56,w54,w2,w8,w6,w51],[w56,w2,w63,w40,w6,w17],[w2,w63,w6,w140,w17,w51],[w54,w2,w8,w6,w65,w51],[w2,w63,w48,w6,w65,w51],[w38,w2,w63,w6,w65,w51],[w2,w63,w23,w6,w17,w51],[w2,w63,w8,w6,w17,w62],[w2,w63,w8,w32,w65,w51],[w2,w63,w23,w6,w65,w51],[w2,w63,w40,w8,w6,w65],[w2,w63,w8,w6,w62,w65],[w2,w8,w6,w32,w65,w51],[w2,w40,w8,w6,w65],[w42,w2,w8,w6,w65],[w54,w2,w63,w48,w6,w51],[w38,w54,w2,w63,w6,w51],[w141,w54,w2,w63,w6,w51],[w54,w2,w63,w40,w8,w6],[w54,w2,w8,w6,w26,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_29 : LevelN true s19_T 5 s19_d_5_29 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 124 [16117583871178584287,5560295032242434866,15074357065288781659,3310250324599173407,17461350729577984851,8299560386674749562,3310216223595356091,10605412725270175619,13128801060720881887,16101263603207632282,16114774408029927730,16096760032063851810,17852180192666974258,3312171984480170541,7812825937272381331,13527489795239358284,16135006289724653259,13482646705994119986,17740487304967613214,16081213032958509869,16126011421177542194,5993714682931573042,3665784287606333663,3006]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_30 : List (List Nat) := [[w54,w2,w295,w8,w6,w51],[w54,w2,w40,w8,w6,w51],[w54,w2,w40,w8,w6],[w42,w54,w2,w8,w6],[w108,w2,w8,w6,w17,w51],[w2,w63,w40,w6,w32,w17],[w2,w63,w8,w6,w109,w17],[w108,w2,w63,w8,w17,w51],[w108,w2,w8,w17,w51],[w108,w2,w6,w17,w51],[w2,w63,w6,w232,w17,w51],[w2,w63,w8,w80,w17,w51],[w38,w2,w63,w48,w6,w51],[w2,w63,w48,w40,w6,w17],[w42,w2,w63,w48,w6,w17],[w2,w63,w48,w80,w17,w51],[w2,w63,w80,w17,w51],[w168,w2,w63,w48,w17,w51],[w142,w2,w8,w6,w17,w51],[w2,w63,w8,w6,w17,w143],[w25,w38,w2,w63,w6,w51],[w2,w8,w6,w66,w17,w51],[w2,w63,w8,w85,w6,w17],[w38,w2,w63,w40,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_30 : LevelN true s19_T 5 s19_d_5_30 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 117 [3313681186101623739,13525772991307955073,1246296119753292727,15834430750652757327,13600043326734806514,3665808248225849111,1202655583357761466,16078602371145509662,94333077184966722,301169139962039485,2455638268968660973,13455261528582468319,13455685722236123063,1287785688185712122,12762623171314316697,13551858327402766146,14686552809946369836,123]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_31 : List (List Nat) := [[w42,w38,w2,w63,w6,w17],[w38,w49,w63,w6,w17,w51],[w38,w2,w6,w66,w17,w51],[w2,w63,w6,w66,w17,w51],[w38,w2,w63,w6,w17,w67],[w38,w2,w63,w85,w6,w17],[w38,w2,w63,w6,w26,w51],[w102,w38,w2,w63,w6,w51],[w38,w2,w63,w6,w144,w51],[w145,w38,w2,w63,w6,w51],[w2,w63,w8,w220,w17,w51],[w2,w63,w40,w8,w220,w17],[w218,w2,w63,w40,w8,w17],[w2,w8,w6,w146,w17,w51],[w29,w2,w63,w6,w17,w51],[w2,w63,w8,w6,w17,w55],[w2,w8,w57,w6,w17,w51],[w63,w8,w6,w17,w267,w51],[w2,w8,w6,w17,w69,w51],[w2,w63,w154,w6,w17,w51],[w2,w63,w155,w6,w17,w51],[w18,w8,w6,w109,w17,w51],[w18,w8,w6,w109,w17],[w296,w18,w8,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_31 : LevelN true s19_T 5 s19_d_5_31 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 90 [17541497639232815839,17374312605023355949,3665650949377154818,4818828975169351165,17744991201917386532,9183435519020921901,14653709474200825340,2440893082886864053,10930278009777550394,4818819912754466293,10521413082640583414,11031640814020402677,16190978364112701887,185278003]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_32 : List (List Nat) := [[w42,w2,w40,w6,w32,w17],[w264,w2,w40,w8,w6,w17],[w264,w2,w8,w6,w17],[w2,w8,w6,w110,w17,w51],[w2,w8,w6,w32,w159,w51],[w42,w2,w8,w6,w110,w17],[w2,w8,w6,w110,w17],[w42,w2,w8,w6,w32,w159],[w223,w8,w6,w32,w17,w51],[w2,w8,w6,w111,w17,w51],[w8,w6,w263,w32,w17,w51],[w112,w2,w8,w6,w17,w51],[w225,w8,w6,w32,w17,w51],[w2,w8,w6,w297,w17,w51],[w296,w2,w8,w6,w109,w17],[w2,w164,w6,w32,w17,w51],[w2,w8,w6,w298,w17,w51],[w56,w299,w8,w6,w17,w51],[w56,w8,w6,w300,w17,w51],[w56,w301,w8,w6,w17,w51],[w56,w2,w8,w6,w17,w76],[w56,w2,w8,w156,w6,w17],[w56,w75,w2,w40,w6,w17],[w56,w108,w2,w8,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_32 : LevelN true s19_T 5 s19_d_5_32 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 75 [13527600213562461563,16085935187866136752,3310215044410096194,2943738832841542561,3772770896536386737,12192312475342463219,3593645222034817060,16085168138096474393,71954]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_33 : List (List Nat) := [[w56,w168,w2,w8,w17,w51],[w56,w2,w48,w40,w6,w17],[w42,w56,w2,w6,w17,w157],[w56,w2,w8,w6,w17,w143],[w158,w56,w2,w8,w6,w17],[w42,w25,w56,w2,w6,w17],[w56,w2,w8,w6,w17,w67],[w56,w2,w8,w85,w6,w17],[w56,w38,w2,w40,w6,w17],[w56,w218,w2,w8,w17,w51],[w42,w56,w2,w40,w6,w17],[w56,w2,w40,w8,w220,w17],[w56,w218,w2,w40,w8,w17],[w56,w2,w8,w100,w17,w51],[w56,w2,w8,w6,w159,w51],[w56,w2,w8,w6,w73,w51],[w42,w74,w2,w8,w6,w17],[w42,w56,w2,w8,w302,w17],[w42,w56,w2,w8,w100,w17],[w42,w56,w2,w8,w6,w159],[w42,w56,w2,w8,w6,w73],[w56,w8,w6,w137,w17,w51],[w56,w223,w8,w6,w17,w51],[w56,w8,w6,w263,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_33 : LevelN true s19_T 5 s19_d_5_33 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 85 [11492002404466815922,3759938628075400693,2158168994559383199,13778119029041298260,16126118665452910942,4818732517213207618,16442067426808640957,12913434497658500019,4818743036858342911,373221792860288447,4818704212421848563,17535615269177843519,12338636659458577693,15268]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_34 : List (List Nat) := [[w56,w225,w8,w6,w17,w51],[w2,w8,w6,w17,w160,w51],[w56,w8,w6,w17,w267,w51],[w56,w2,w6,w17,w161,w51],[w162,w56,w2,w6,w17,w51],[w2,w8,w6,w163,w17,w51],[w56,w2,w164,w6,w17,w51],[w56,w165,w2,w6,w17,w51],[w2,w243,w8,w6,w17,w76],[w2,w243,w8,w156,w6,w17],[w243,w8,w6,w17,w76],[w243,w8,w156,w6,w17],[w2,w48,w156,w6,w17],[w38,w2,w156,w6,w17],[w75,w38,w2,w6,w26,w51],[w145,w75,w38,w2,w6,w51],[w2,w40,w8,w6,w110,w17],[w75,w2,w23,w6,w17,w51],[w75,w2,w8,w6,w17,w55],[w75,w2,w155,w6,w17,w51],[w2,w48,w303,w40,w6,w17],[w38,w2,w8,w6,w80,w51],[w2,w48,w40,w6,w80,w17],[w2,w48,w8,w6,w167,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_34 : LevelN true s19_T 5 s19_d_5_34 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 93 [2160066761089563556,12917332112186485109,10643446235590156085,12731985731588776243,18181559019087006480,1012178579015584513,13239659038705311611,5899657736726494396,3831986811495067134,440782700856762315,17346941846224523999,18425443093218189096,3313721693867546397,14017472094037]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_35 : List (List Nat) := [[w2,w8,w6,w80,w157,w51],[w2,w40,w8,w6,w80,w17],[w42,w2,w8,w6,w80,w17],[w214,w48,w8,w6,w17,w51],[w168,w2,w48,w40,w6,w17],[w168,w2,w40,w8,w6,w17],[w38,w2,w48,w40,w6],[w169,w2,w8,w6,w51],[w2,w48,w40,w8,w6,w170],[w218,w2,w48,w6,w17,w51],[w2,w48,w40,w164,w6,w17],[w2,w48,w40,w6,w220,w17],[w218,w2,w48,w40,w6,w17],[w2,w48,w40,w6,w170],[w171,w2,w48,w40,w6],[w2,w172,w48,w6,w17,w51],[w48,w8,w6,w263,w17,w51],[w2,w8,w6,w173,w17,w51],[w2,w174,w48,w6,w17,w51],[w175,w2,w8,w6,w17],[w2,w40,w8,w176,w6,w17],[w177,w2,w40,w8,w6,w17],[w2,w8,w6,w17,w72,w51],[w42,w2,w8,w6,w17,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_35 : LevelN true s19_T 5 s19_d_5_35 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 123 [13516553587645444575,3311066214862701279,17504106564329529189,14660674702245045293,7348948471689671135,827268021586969311,1359872647394513631,9161020129079506876,12690997566340008706,10749511901735779127,14803859350676840268,8933958264840510644,16126118179976760187,5971715362121711217,16126035056862236154,13597274475706515585,849908522328047319,14643442880274483979,8880172134676913099,56607329958379]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_36 : List (List Nat) := [[w2,w8,w6,w17,w72],[w42,w177,w2,w8,w6,w17],[w2,w8,w6,w17,w304,w51],[w225,w8,w6,w17,w157,w51],[w2,w8,w6,w17,w305,w51],[w195,w2,w8,w6,w144,w157],[w2,w8,w6,w157,w131,w51],[w25,w38,w2,w40,w6],[w2,w49,w8,w6,w17,w67],[w2,w49,w8,w85,w6,w17],[w38,w2,w49,w40,w6,w17],[w49,w8,w6,w83,w17,w51],[w49,w106,w8,w6,w17,w51],[w49,w8,w6,w17,w67],[w49,w8,w85,w6,w17],[w105,w38,w8,w6,w17,w51],[w38,w49,w40,w6,w17],[w38,w49,w8,w6,w26,w51],[w2,w8,w6,w83,w17,w67],[w2,w8,w85,w6,w83,w17],[w38,w2,w40,w6,w83,w17],[w2,w40,w8,w6,w83,w17],[w42,w2,w8,w6,w83,w17],[w2,w106,w8,w85,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_36 : LevelN true s19_T 5 s19_d_5_36 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 173 [13742662479016561469,12901418180639206896,17103522925462096700,17998957196411896287,8938373126140583921,814038601225194363,14067064763230486475,14392976555390925607,4260440722642552759,3687694788167282160,9515528653836620255,17667041554966032562,445289641631366434,12829422927597322162,16085521006220802848,3310254439879539794,17344315300043819814,3313965289842660653,12998197745746213670,1598214174185762295,17826055767597671135,2962788793206300540,13286427089224634847,13238275656077876720,12733278269388748732,6336764452881898992,577314293]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_37 : List (List Nat) := [[w38,w2,w106,w40,w6,w17],[w2,w106,w40,w8,w6,w17],[w102,w2,w106,w8,w51],[w38,w2,w8,w6,w26,w67],[w38,w2,w8,w85,w6,w26],[w2,w40,w8,w6,w17,w72],[w38,w2,w40,w8,w6,w26],[w218,w38,w2,w6,w17,w51],[w38,w2,w40,w6,w17,w72],[w38,w2,w6,w17,w72],[w2,w40,w6,w17,w72],[w38,w2,w40,w6,w220,w17],[w218,w38,w2,w40,w6,w17],[w38,w2,w40,w6,w26],[w102,w38,w2,w40,w6],[w42,w38,w2,w8,w6,w26],[w38,w2,w172,w6,w17,w51],[w38,w2,w8,w86,w6,w51],[w38,w2,w23,w8,w6,w51],[w38,w2,w23,w6,w51],[w38,w2,w8,w6,w55],[w38,w2,w128,w6,w51],[w2,w8,w6,w181,w17,w51],[w38,w8,w6,w263,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_37 : LevelN true s19_T 5 s19_d_5_37 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 221 [10511257000082232031,10511221162992188599,12835506498590716089,10821576509075879863,13388944603925897163,5971750548653092348,13213538521686162616,18143871551874149887,8929366498123932383,12731878881379421131,16999817470589841591,13814650286178532219,14685066502973930687,7124636383821155195,13816307945168960318,8920360883712735164,13741824291954752507,9654538154929499644,14698375668169460812,14662536743059618763,8897958573904637819,8277558713979369887,18383455282418110705,122124226146658845,3106904545065726687,7124456213984763899,7124578259567939334,12930642671847722763,532233770148691900,15704328591794768447,4818587375055662320,8277611493640711670,12817000976756976821,14461585601248505335,914958296584859713]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_38 : List (List Nat) := [[w38,w2,w174,w6,w17,w51],[w38,w2,w8,w6,w131,w51],[w42,w2,w8,w6,w220,w17],[w40,w8,w6,w137,w17,w51],[w2,w8,w6,w306,w17,w51],[w2,w8,w307,w6,w17,w51],[w218,w2,w8,w6,w220,w17],[w218,w215,w40,w8,w6,w17],[w215,w40,w8,w6,w17],[w218,w171,w2,w8,w6,w17],[w102,w2,w40,w8,w6,w170],[w2,w40,w8,w182,w6,w17],[w183,w2,w40,w8,w6,w17],[w2,w40,w8,w6,w137,w17],[w40,w8,w6,w137,w17],[w2,w40,w8,w6,w306,w17],[w2,w40,w8,w184,w6,w26],[w135,w2,w8,w6,w17],[w2,w23,w40,w8,w6,w17],[w2,w23,w40,w6,w17],[w29,w2,w40,w6,w17],[w223,w40,w8,w6,w17],[w2,w40,w185,w6,w17],[w2,w98,w40,w8,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_38 : LevelN true s19_T 5 s19_d_5_38 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 131 [1058873351337614841,13489700420971585403,16515749928699664827,3312752527892370864,15842526791522770916,8277470754710091211,13496195139615192503,9740711728881808251,6637734598077517435,14120126009377911519,11249425331658342879,17637006961074228025,14750631054660303901,14280347859389463732,849785375921457931,6011403030199656315,14587967397647072091,8866386229925376182,18166947790796344075]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_39 : List (List Nat) := [[w2,w98,w40,w6,w17],[w189,w102,w2,w40,w8,w6],[w2,w268,w40,w8,w6,w17],[w2,w40,w8,w307,w6,w17],[w42,w2,w8,w6,w137,w17],[w42,w8,w6,w137,w17],[w42,w2,w6,w194,w17],[w42,w283,w2,w6,w17],[w2,w8,w6,w17,w41],[w42,w2,w23,w8,w6,w17],[w42,w2,w23,w6,w17],[w42,w29,w2,w6,w17],[w42,w223,w8,w6,w17],[w42,w2,w98,w8,w6,w17],[w42,w2,w268,w8,w6,w17],[w42,w2,w8,w6,w193,w17],[w102,w8,w6,w137,w51],[w308,w8,w6,w137,w17,w51],[w8,w6,w137,w26,w51],[w8,w6,w309,w137,w17,w51],[w310,w8,w6,w137,w17,w51],[w2,w8,w6,w194,w26,w51],[w222,w2,w8,w6,w51],[w2,w43,w23,w8,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_39 : LevelN true s19_T 5 s19_d_5_39 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 159 [2161096561011733451,14684843633741155341,17130984515548312287,15238835043519148811,12734966880653391294,6321840835721410491,13527603247534554041,2159425306000428542,18356315233252731821,9204156883009083181,16121687227594521528,14352407674016936562,3380982831409785651,12733856137702699743,13527629913709682174,17535833581259807539,8868250894636936477,13512819715943277179,17321089495426867728,12325809166241386013,13741535924024079071,925761468]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_40 : List (List Nat) := [[w44,w2,w23,w8,w6,w17],[w2,w23,w6,w17,w51,w198],[w42,w2,w23,w6,w17,w51],[w2,w43,w23,w6,w17],[w2,w23,w6,w17,w51,w200],[w44,w2,w23,w6,w17,w51],[w44,w2,w23,w6,w17],[w195,w2,w23,w6,w17,w51],[w42,w29,w2,w6,w17,w51],[w29,w31,w6,w17,w51],[w29,w2,w6,w17,w51,w196],[w29,w2,w6,w17,w196],[w29,w2,w197,w6,w17],[w195,w29,w2,w6,w17,w51],[w45,w2,w8,w6,w17],[w102,w223,w8,w6,w51],[w102,w8,w6,w263,w17,w51],[w74,w2,w8,w6,w17,w311],[w202,w74,w2,w8,w6,w17],[w312,w2,w8,w6,w51],[w2,w50,w8,w6,w17,w51],[w313,w8,w6,w17,w51],[w2,w210,w8,w6,w17,w51],[w2,w314,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_40 : LevelN true s19_T 5 s19_d_5_40 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 139 [17614387090309381305,16275964170806746653,17717687929143020446,16990758455227465501,2161653825073528523,13110506105533950799,16135047157987061996,8277386228846687969,10930374962690076148,557514029053709056,13742982614221581067,17847972790402072247,1050746650152967709,18077975955028238315,1177460399510253341,17474775501207632561,13492264426946639917,13527541678171978683,17758502097006026570,5889401771816273965,6333266059172]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_41 : List (List Nat) := [[w8,w6,w315,w17,w51],[w316,w2,w8,w6,w17,w51],[w12,w2,w6,w89,w70,w17],[w12,w247,w268,w6,w17,w51],[w317,w6,w89,w13,w17,w51],[w317,w6,w70,w13,w17],[w318,w3,w6,w89,w17,w51],[w318,w3,w6,w70,w17],[w319,w318,w3,w6,w17,w51],[w125,w3,w13,w17,w55],[w2,w3,w294,w70,w13,w17],[w2,w3,w6,w89,w70,w24],[w2,w3,w6,w137,w70,w17],[w138,w2,w3,w6,w89,w70],[w22,w37,w2,w6,w70,w17],[w2,w3,w13,w111,w17,w51],[w58,w189,w2,w3,w32,w17],[w112,w2,w3,w13,w17,w51],[w2,w3,w6,w70,w232,w17],[w233,w2,w3,w6,w70,w17],[w28,w113,w37,w2,w6,w51],[w113,w37,w2,w6,w70,w17],[w58,w113,w37,w2,w6,w17],[w58,w189,w113,w2,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_41 : LevelN true s19_T 5 s19_d_5_41 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 43 [11870174774439949738,12949738670120983483,13708691576147957430,9637156964231591346,1000053579]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_42 : List (List Nat) := [[w113,w2,w6,w70,w240,w17],[w113,w2,w49,w6,w17,w51],[w145,w113,w37,w2,w6,w51],[w2,w3,w6,w89,w70,w114],[w2,w3,w6,w234,w70,w17],[w58,w2,w3,w6,w234,w17],[w99,w2,w3,w6,w114,w51],[w2,w49,w3,w6,w70,w17],[w117,w2,w3,w13,w17,w51],[w2,w118,w3,w70,w13,w17],[w2,w120,w3,w6,w70,w17],[w58,w2,w120,w3,w6,w17],[w37,w2,w3,w13,w55],[w2,w3,w123,w13,w17,w51],[w37,w2,w3,w6,w89,w70],[w58,w28,w37,w2,w3,w6],[w99,w37,w2,w3,w6,w51],[w34,w2,w6,w89,w51],[w201,w2,w3,w89,w13,w51],[w2,w3,w13,w17,w87],[w2,w3,w6,w186,w70,w17],[w2,w3,w186,w70,w13,w17],[w58,w2,w3,w186,w13,w17],[w2,w3,w203,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_42 : LevelN true s19_T 5 s19_d_5_42 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 57 [8140471895414476843,4264353934425272217,4268159133331360335,1113225970453165375,13452739109925560329,12352084305145437683,16094558417221008299,17776555311502327793,32813]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_43 : List (List Nat) := [[w2,w3,w6,w70,w238,w17],[w2,w3,w89,w204,w13,w17],[w2,w3,w89,w286,w70,w17],[w30,w2,w6,w89,w51],[w320,w2,w3,w6,w89,w51],[w320,w2,w3,w6,w51],[w2,w3,w6,w89,w70,w289],[w288,w2,w3,w6,w89,w70],[w2,w3,w6,w89,w70,w17],[w58,w30,w2,w6,w17,w51],[w58,w30,w2,w6,w17],[w2,w3,w6,w17,w205],[w58,w2,w3,w239,w6,w17],[w2,w3,w6,w70,w17,w205],[w321,w3,w6,w70,w13,w17],[w228,w2,w6,w70,w13,w17],[w22,w47,w2,w6,w17,w51],[w2,w3,w6,w322,w114,w51],[w125,w2,w3,w114,w131,w51],[w37,w125,w2,w3,w55],[w37,w2,w3,w6,w322,w51],[w37,w125,w2,w3,w131,w51],[w22,w37,w2,w286,w51],[w323,w37,w2,w286,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_43 : LevelN true s19_T 5 s19_d_5_43 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 61 [12877342605134332639,4299718541505694725,16112790048087347935,13889166319733224834,12948447594245238784,4268020661852025383,16347287622470286114,242608]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_44 : List (List Nat) := [[w2,w3,w204,w286,w114],[w324,w2,w3,w286,w114],[w37,w2,w3,w204,w286],[w37,w2,w325,w6,w51],[w230,w2,w243,w6,w17,w51],[w2,w3,w6,w326,w24,w51],[w22,w2,w3,w24,w131,w51],[w230,w2,w3,w6,w131,w51],[w327,w37,w2,w6,w51],[w328,w2,w231,w6,w17,w51],[w22,w138,w2,w3,w6,w55],[w37,w2,w329,w6,w17,w51],[w22,w2,w330,w6,w17,w51],[w22,w37,w2,w331,w17,w51],[w18,w2,w6,w17,w241,w51],[w2,w243,w6,w232,w17,w51],[w2,w243,w6,w238,w17,w51],[w37,w2,w332,w243,w6,w51],[w2,w243,w239,w6,w17,w51],[w251,w37,w2,w243,w6,w51],[w2,w243,w6,w240,w17,w51],[w2,w243,w49,w6,w17,w51],[w37,w2,w243,w116,w17,w51],[w37,w2,w243,w118,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_44 : LevelN true s19_T 5 s19_d_5_44 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 65 [13992556649008837167,14538668272252990392,13813579859058864569,12804775771683926963,8897846549674864081,17420976544053244136,4288466612357974881,1051146]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_45 : List (List Nat) := [[w37,w2,w243,w6,w144,w51],[w145,w37,w2,w243,w6,w51],[w243,w3,w6,w17,w267,w51],[w229,w2,w3,w6,w17,w51],[w2,w243,w242,w6,w17,w51],[w22,w2,w333,w6,w17,w51],[w2,w253,w6,w194,w17,w51],[w22,w2,w49,w6,w334,w51],[w22,w2,w49,w244,w6,w51],[w22,w2,w49,w6,w26,w51],[w102,w22,w2,w49,w6,w51],[w22,w2,w49,w6,w144,w51],[w145,w22,w2,w49,w6,w51],[w37,w2,w335,w6,w17,w51],[w22,w37,w2,w6,w55],[w22,w37,w2,w131,w51],[w2,w3,w6,w127,w126,w17],[w2,w49,w6,w336,w17,w51],[w2,w49,w337,w6,w17,w51],[w2,w49,w6,w17,w338,w51],[w2,w49,w3,w6,w55],[w2,w129,w49,w3,w6,w51],[w49,w3,w6,w263,w17,w51],[w130,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_45 : LevelN true s19_T 5 s19_d_5_45 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 78 [9430392099841671903,3310670336971939990,1044903113667845240,17835062988824448059,8879859368101428065,13334640089247730585,762157385128907763,613299494015998747,11986611547268112156,1679]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_46 : List (List Nat) := [[w2,w49,w339,w6,w17,w51],[w2,w49,w3,w6,w131,w51],[w2,w3,w133,w132,w6,w17],[w340,w2,w3,w6,w17,w51],[w2,w3,w6,w137,w341,w17],[w2,w6,w137,w342,w17,w51],[w343,w222,w2,w3,w6,w51],[w2,w31,w6,w17,w51,w124],[w344,w2,w31,w6,w17,w51],[w2,w345,w31,w6,w51],[w346,w2,w31,w6,w17,w51],[w195,w2,w31,w6,w17,w51],[w29,w2,w6,w17,w51,w347]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5_46 : LevelN true s19_T 5 s19_d_5_46 := levelStep_fast (nl := 540) (nx := s19_x_4) (decHints s19_P 24 [13226799988791263033,11141909535021304584,505017]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s19_d_5 : List (List Nat) := (((((s19_d_5_0 ++ s19_d_5_1) ++ (s19_d_5_2 ++ (s19_d_5_3 ++ s19_d_5_4))) ++ ((s19_d_5_5 ++ (s19_d_5_6 ++ s19_d_5_7)) ++ (s19_d_5_8 ++ (s19_d_5_9 ++ s19_d_5_10)))) ++ (((s19_d_5_11 ++ (s19_d_5_12 ++ s19_d_5_13)) ++ (s19_d_5_14 ++ (s19_d_5_15 ++ s19_d_5_16))) ++ ((s19_d_5_17 ++ (s19_d_5_18 ++ s19_d_5_19)) ++ (s19_d_5_20 ++ (s19_d_5_21 ++ s19_d_5_22))))) ++ ((((s19_d_5_23 ++ (s19_d_5_24 ++ s19_d_5_25)) ++ (s19_d_5_26 ++ (s19_d_5_27 ++ s19_d_5_28))) ++ ((s19_d_5_29 ++ (s19_d_5_30 ++ s19_d_5_31)) ++ (s19_d_5_32 ++ (s19_d_5_33 ++ s19_d_5_34)))) ++ (((s19_d_5_35 ++ (s19_d_5_36 ++ s19_d_5_37)) ++ (s19_d_5_38 ++ (s19_d_5_39 ++ s19_d_5_40))) ++ ((s19_d_5_41 ++ (s19_d_5_42 ++ s19_d_5_43)) ++ (s19_d_5_44 ++ (s19_d_5_45 ++ s19_d_5_46))))))
set_option maxRecDepth 16384 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19_l_5_0 s19_l_5_1) (LevelN_append s19_l_5_2 (LevelN_append s19_l_5_3 s19_l_5_4))) (LevelN_append (LevelN_append s19_l_5_5 (LevelN_append s19_l_5_6 s19_l_5_7)) (LevelN_append s19_l_5_8 (LevelN_append s19_l_5_9 s19_l_5_10)))) (LevelN_append (LevelN_append (LevelN_append s19_l_5_11 (LevelN_append s19_l_5_12 s19_l_5_13)) (LevelN_append s19_l_5_14 (LevelN_append s19_l_5_15 s19_l_5_16))) (LevelN_append (LevelN_append s19_l_5_17 (LevelN_append s19_l_5_18 s19_l_5_19)) (LevelN_append s19_l_5_20 (LevelN_append s19_l_5_21 s19_l_5_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19_l_5_23 (LevelN_append s19_l_5_24 s19_l_5_25)) (LevelN_append s19_l_5_26 (LevelN_append s19_l_5_27 s19_l_5_28))) (LevelN_append (LevelN_append s19_l_5_29 (LevelN_append s19_l_5_30 s19_l_5_31)) (LevelN_append s19_l_5_32 (LevelN_append s19_l_5_33 s19_l_5_34)))) (LevelN_append (LevelN_append (LevelN_append s19_l_5_35 (LevelN_append s19_l_5_36 s19_l_5_37)) (LevelN_append s19_l_5_38 (LevelN_append s19_l_5_39 s19_l_5_40))) (LevelN_append (LevelN_append s19_l_5_41 (LevelN_append s19_l_5_42 s19_l_5_43)) (LevelN_append s19_l_5_44 (LevelN_append s19_l_5_45 s19_l_5_46))))))
def s19_x_5 := toC16 s19_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_5 : 1117 = s19_d_5.length := by decide +kernel
def s19_d_6_0 : List (List Nat) := [[w3,w8,w6,w13,w17,w24,w51],[w138,w3,w8,w6,w13,w17,w51],[w247,w3,w8,w6,w13,w17,w51],[w22,w2,w8,w6,w13,w17,w51],[w2,w8,w6,w32,w17,w51],[w113,w2,w8,w6,w13,w17,w51],[w113,w2,w8,w6,w17,w51],[w37,w2,w8,w6,w13,w17,w51],[w2,w3,w63,w8,w13,w17,w51],[w2,w3,w63,w13,w17,w51],[w56,w2,w3,w8,w13,w17,w51],[w56,w2,w3,w13,w17,w51],[w2,w3,w48,w6,w13,w17,w51],[w38,w2,w3,w6,w13,w17,w51],[w2,w3,w40,w8,w6,w13,w17],[w2,w3,w40,w6,w13,w17],[w42,w2,w3,w8,w6,w13,w17],[w2,w3,w8,w6,w70,w13,w17],[w2,w3,w8,w6,w70,w17],[w58,w2,w3,w8,w6,w13,w17],[w8,w6,w13,w1,w17,w51],[w22,w8,w6,w13,w17,w51],[w8,w6,w13,w32,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_0 : LevelN true s19_T 6 s19_d_6_0 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 503 [4253949873298935826,2382423019159096818,6587382360830715663,1852032522385047779,1202708745018227418,9212467296133387,4700431119671464114,11749786912391117732,1228246478123445259,1266418729867297002,827425430700768059,2616498217561682958,1927817493044327083,12975100553343405871,1213355196487938224,8138234214098214159,7786457788555094891,5093640907591255756,17409520927404407718,13014166254297943858,13267388634308322329,17359600550407115699,17350706257219174720,15378499269725723492,3266547079042829089,4751648585977891637,6138174641753764655,6905544723582507806,3845844477305467739,14467169174351590709,6604514936581568440,1110994036872432987,11149034390841133886,13374455959649516047,12747812248133278006,6123148569413790613,4123382680020294507,3272783172986097451,3527351180297876921,11978274747079433067,17662943206987557542,13421766012627562769,12770818845144949059,2144752329067021589,4587544132174560016,5696555523864468402,6853936314631404311,9580203276137870330,445640015424500255,14245929832064201648,83]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_1 : List (List Nat) := [[w113,w8,w6,w13,w17,w51],[w8,w6,w13,w17,w114,w51],[w37,w8,w6,w13,w17,w51],[w236,w8,w6,w13,w17,w51],[w3,w63,w8,w13,w17,w51],[w56,w3,w8,w13,w17,w51],[w3,w48,w8,w6,w13,w17,w51],[w3,w8,w6,w13,w17,w157,w51],[w25,w3,w8,w6,w13,w17,w51],[w38,w3,w8,w6,w13,w17,w51],[w3,w40,w8,w6,w13,w17,w51],[w3,w40,w8,w6,w13,w17],[w42,w3,w8,w6,w13,w17],[w270,w3,w8,w6,w13,w17,w51],[w3,w8,w13,w17,w26,w51],[w189,w3,w8,w13,w17,w51],[w3,w8,w231,w13,w17,w51],[w235,w3,w8,w13,w17,w51],[w3,w8,w6,w89,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_1 : LevelN true s19_T 6 s19_d_6_1 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 511 [41923146853651380,1352130331275539771,8284687135510100559,963676324837133883,4268862140740391940,7201454806067818753,17374130644759851010,17384405032930857137,16713410119339031511,2241732216863443279,17866188694392361235,13974791727935532193,2250406865658710079,1655688460607910390,1529838856749642127,1251244601026755381,13093569153206645615,5697285393440726461,13481313400644132631,5111605982785517297,13010680473673158881,4280941442147001334,4299595505517990174,13492568944757190446,12949976857104344307,17382497071082509331,12756005198522282576,77758820801966627,1418980260713623298,18347422504668159804,3825029688313594361,15052503970502206780,4206130270818882034,13975477094053114669,7802750989589888060,18397041969889461615,4349294225533130217,13897842626708388955,14776869847185998797,15366067331419395003,7740460671183992828,17757529724331407247,4277160689071250294,3315181145828807473,4296983464794779707,211902277324520411,12949045454032113408,14047537924438032659,17403299848022778865,16097794830062649745,1563036040003255488,7057662983686725422,12771177620865095089,7723202517572849925,12760109821019086699,13074499189308896693,10309783242733737397,12772934200750329625,3]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_2 : List (List Nat) := [[w28,w3,w8,w6,w13,w17,w51],[w3,w8,w6,w70,w13,w17,w51],[w3,w8,w6,w70,w13,w17],[w58,w3,w8,w6,w13,w17],[w3,w8,w6,w13,w144,w17,w51],[w145,w3,w8,w6,w13,w17,w51],[w9,w8,w6,w1,w17,w51],[w9,w22,w8,w6,w17,w51],[w9,w37,w8,w6,w17,w51],[w9,w3,w48,w8,w6,w17,w51],[w9,w38,w3,w8,w6,w17,w51],[w9,w3,w40,w8,w6,w17],[w42,w9,w3,w8,w6,w17],[w2,w348,w8,w6,w17,w51],[w75,w2,w8,w6,w17,w51],[w37,w125,w2,w8,w6,w17,w51],[w56,w125,w2,w3,w8,w17,w51],[w56,w125,w2,w3,w17,w51],[w125,w2,w3,w48,w6,w17,w51],[w38,w125,w2,w3,w6,w17,w51],[w125,w2,w3,w40,w8,w6,w17],[w125,w2,w3,w40,w6,w17],[w42,w125,w2,w3,w8,w6,w17],[w2,w8,w6,w1,w17,w24,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_2 : LevelN true s19_T 6 s19_d_6_2 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 480 [2081208506963202801,6436150802263117296,13066003908880841532,12950474278198792675,3403530494379899795,13388407205823994106,12956644176112826771,14101566220770985395,4265440691673609155,17563281237629711163,3705115263934828310,1005340996178500459,3571268695666660285,16085539808164575887,17308759790526075360,12255486061873009446,1006013811578518369,1418916541685796670,12975909645493948763,1519315316537955347,12617964738785292091,1441222261315010628,17371891585408645947,18103070477360594445,16203808582632816928,6558918203571834362,13065740130184420179,12610347103776993765,6582955267427401971,6558924276063038549,6571612066088858926,18126913026236636013,7740279004699016087,11983544293478099819,4116574054006218938,3182937387798585747,10452346288579088561,12331102859294359061,1297497120345722642,1851173732749336799,120264696597026545,12083750101485032784,7689468337674548907,795785629975389547,10878100438218640179,13092902219413140844,13170132073613408181,5500564263645066581,7713314909327705452,12754560898328606931,0]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_3 : List (List Nat) := [[w22,w2,w8,w6,w17,w24,w51],[w230,w2,w8,w6,w17,w51],[w2,w3,w6,w32,w17,w24,w51],[w56,w2,w3,w6,w17,w24,w51],[w2,w3,w48,w8,w6,w24,w51],[w2,w3,w48,w6,w24,w51],[w2,w3,w40,w8,w6,w17,w24],[w42,w2,w3,w8,w6,w17,w24],[w102,w2,w3,w8,w6,w24,w51],[w52,w2,w3,w8,w6,w17,w51],[w38,w2,w8,w6,w17,w51],[w138,w2,w3,w63,w6,w17,w51],[w56,w138,w2,w3,w6,w17,w51],[w138,w2,w3,w40,w6,w17],[w247,w2,w8,w6,w1,w17,w51],[w22,w247,w2,w8,w6,w17,w51],[w37,w247,w2,w8,w6,w17,w51],[w247,w2,w3,w6,w32,w17,w51],[w56,w247,w2,w3,w6,w17,w51],[w18,w2,w8,w6,w17,w51],[w18,w8,w6,w17,w51],[w2,w63,w8,w1,w17,w51],[w56,w2,w8,w1,w17,w51],[w2,w40,w8,w6,w1,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_3 : LevelN true s19_T 6 s19_d_6_3 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 392 [17356609159998751071,12259550254779239156,11838292964527473160,12731888216175711033,12703259591938113664,8366363713812760503,13583050157445851160,13219263381387665266,12804332049677119921,1445076826891713201,3798769651732394163,12732532888746111819,8863660699093253809,8221896214344059768,12394526359021663153,10524404982414488066,153317065346896421,153134530830315698,12070897087672881393,807124321549371152,8877919447253191547,13113731472117496652,17408023459073090741,17602793657395883789,4200362645612737293,13308902926456671008,12254489489198262450,10608546690973831435,10208388958375097313,18135743572407803819,12545368375009845706,18279842035621633679,6778128062460137501,16216105574351998331,13236279487733043377,1921542504173514928,1202656714552969998,10618102586578766603,2355]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_4 : List (List Nat) := [[w2,w40,w8,w6,w1,w17],[w42,w2,w8,w6,w1,w17],[w2,w8,w6,w349,w17,w51],[w350,w2,w8,w6,w17,w51],[w145,w2,w8,w6,w1,w17,w51],[w22,w2,w243,w8,w6,w17,w51],[w22,w243,w8,w6,w17,w51],[w2,w243,w8,w6,w17,w51],[w243,w8,w6,w17,w51],[w22,w351,w8,w6,w17,w51],[w22,w2,w6,w32,w17,w51],[w22,w2,w265,w6,w17,w51],[w352,w2,w8,w6,w17,w51],[w2,w244,w8,w6,w17,w51],[w22,w2,w63,w8,w17,w51],[w56,w22,w2,w8,w6,w17,w51],[w56,w22,w2,w8,w17,w51],[w56,w22,w2,w6,w17,w51],[w22,w2,w48,w6,w17,w51],[w38,w22,w2,w6,w17,w51],[w22,w2,w40,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_4 : LevelN true s19_T 6 s19_d_6_4 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 475 [795830081241292595,13345027841607839579,5814348057705308048,3510468707567580427,17718017662873810867,14624789637965254417,13093847265322176267,4012908138065868470,12628394761853646771,11708087033835622990,16117015906211471777,12845429468415796737,12759739747047543338,12760591580525203632,1202817005677919043,4256940940086796555,4268055721887719850,14752609836459227057,3045575332942035375,12626809254300586496,13766361254096401343,4878589279490253505,134892278886152113,17559732168051897278,13770302007396512043,1418927663182753971,5727377489078235451,1156884216255626001,4255350990461841723,13380803282541851105,4255917151375932233,2603661887415850417,2453090586240414911,797456624735359556,4255378766164140299,3035602211135708987,17371082481481626514,12799689329150488605,3174487410537614864,11174472710560103329,4254653830944788959,12731872684194967777,3177765285018001593,17409524262286498730,12445614979015217181,1017825739962223354,12835453135995122348,2475851501961678368,12762625591152492767,15354911633]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_5 : List (List Nat) := [[w22,w2,w40,w8,w6,w17],[w42,w22,w2,w8,w6,w17],[w22,w2,w8,w6,w17,w26,w51],[w145,w22,w2,w8,w6,w17,w51],[w257,w8,w6,w17,w51],[w2,w63,w8,w6,w17,w114,w51],[w56,w2,w8,w6,w17,w114,w51],[w2,w48,w8,w6,w114,w51],[w2,w40,w8,w6,w17,w114],[w42,w2,w8,w6,w17,w114],[w102,w2,w8,w6,w114,w51],[w2,w8,w258,w6,w17,w51],[w259,w2,w8,w6,w17,w51],[w2,w8,w6,w144,w114,w51],[w37,w2,w49,w8,w6,w17,w51],[w37,w49,w8,w6,w17,w51],[w2,w49,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_5 : LevelN true s19_T 6 s19_d_6_5 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 457 [6560349634265287515,2164924723070361493,4554118937440891733,13263627628993264370,13766196960777089207,796674287081692657,8866315579445435166,827460625553406771,1287849120673890363,16071967580598431933,2612333367338005568,17374318786071105066,14636731914696908555,153324422356317887,3327244368644714722,4621272737078702240,2594639221821067442,2317312749477951535,4764227993006560754,17523700450668941538,6560349771079044325,13333767147201956684,12733095962650063036,2440805636493062325,3508554120270229685,12733293217848196958,13312371650478388656,12732153015481446832,17343568562856505525,10529459574286807581,13195671024194269737,4777315489072359351,5917150341757608210,1815955744825152187,15135230615797948930,266320629448974368,2248178512512295391,8626942092352985355,10440357214021719840,767894660298449123,2432518981339980255,16076911807607923228,13988673988882869025,13556055812391050785,2308850189893091552,4632702915489503906,2161006275724915610,3593868044967928034,18096340648546475504,0]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_6 : List (List Nat) := [[w49,w8,w6,w17,w51],[w37,w353,w8,w6,w17,w51],[w37,w2,w8,w6,w116,w17,w51],[w2,w8,w6,w116,w17,w51],[w37,w2,w118,w8,w6,w17,w51],[w2,w118,w8,w6,w17,w51],[w37,w2,w63,w8,w6,w17,w51],[w37,w2,w63,w6,w17,w51],[w56,w37,w2,w8,w6,w17,w51],[w75,w37,w2,w6,w17,w51],[w37,w2,w48,w8,w6,w51],[w25,w37,w2,w8,w6,w51],[w37,w2,w40,w8,w6,w17,w51],[w37,w2,w40,w8,w6,w17],[w37,w2,w40,w6,w17],[w42,w37,w2,w8,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_6 : LevelN true s19_T 6 s19_d_6_6 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 455 [10588458817897504928,775213229171552735,17420998432769649600,662555951927069595,17568748576357657584,16130752592019065803,6481264932616917057,16292973057485172768,144682818990908848,17375465825806322443,2157316709079325911,4308242501735154276,1924080009064658091,770303598684867339,11101551075719511743,10672952918886435123,16087697834119394800,17447298227188472641,11685346800514363716,2157518423442723073,4746593617514249172,1299076329904337198,2159493037729726943,18021745781484097474,1045082558560264640,2158363869357323441,18068000809874008853,1014085144468836343,853138236335501704,2362051215207227659,3038278913873551839,16203679820315238442,17590490125930721319,49737859633777419,13763204491435188235,12736187383326736394,17598366058710085808,1050246135808152861,16072040409151523676,2159857599300501281,17357071656332888933,16072199114258205536,8969863121738808641,795743987173398835,13021226712800812923,18023932424122342896,12962687688762917661,5408330292280958448,17153639024951046987,3330586755350625355,17379917676867177227,6565697793750141899,2178529150189374299,9292967684694800447,2174086129851915]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_7 : List (List Nat) := [[w37,w2,w8,w6,w26,w51],[w102,w37,w2,w8,w6,w51],[w37,w2,w8,w231,w6,w17,w51],[w235,w37,w2,w8,w6,w17,w51],[w37,w2,w8,w6,w144,w51],[w145,w37,w2,w8,w6,w51],[w236,w2,w63,w8,w6,w17,w51],[w56,w236,w2,w8,w6,w17,w51],[w2,w3,w8,w6,w65,w51],[w54,w2,w3,w8,w6,w51],[w2,w3,w63,w32,w17,w51],[w2,w3,w63,w48,w6,w17,w51],[w38,w2,w3,w63,w6,w17,w51],[w2,w3,w63,w40,w8,w6,w17],[w2,w3,w63,w40,w6,w17,w51],[w2,w3,w63,w40,w6,w17],[w42,w2,w3,w63,w8,w6,w17],[w270,w2,w3,w63,w6,w17,w51],[w2,w63,w8,w6,w17,w51],[w54,w2,w3,w6,w51],[w56,w2,w3,w32,w17,w51],[w2,w3,w40,w6,w32,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_7 : LevelN true s19_T 6 s19_d_6_7 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 478 [2441373244864458780,5899452857645480706,5437285041939013386,2159759853052092235,8867060046985597125,17451975400642925023,4260986762476135131,17633765860298133819,6886818697102165021,11221160479105097476,17631946444741079218,9369776794681625457,18093478929338350138,10932936387212382361,4123485683865307961,2033821383440992526,2806274181858093552,11821372004593877184,8920283915959875892,2184152502425588532,16213206353341243649,9250700171194466562,17795609665764187912,16317229615398218603,2387232923228972976,16076997131153945211,1204626802194101345,1540757786160991070,8866760992716009649,7358308977784865247,10315602558700625398,6001316119086936099,12781742412585285043,3943760584003073719,17488377517278178187,3946098218054882845,7805598437288930395,14321653191695625269,804793220238590134,16103583701244082955,12929109319686681697,9154423153931559925,3945733175958566649,1271163679307156315,81375615274512653,1013513547293860112,16599841274510505311,12818948926386347633,13380728984872837601,1052447106554110233,47498771770635]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_8 : List (List Nat) := [[w2,w3,w40,w6,w32,w17],[w42,w2,w3,w6,w32,w17],[w2,w3,w8,w6,w109,w17],[w113,w2,w6,w32,w17,w51],[w2,w3,w6,w109,w32,w17,w51],[w2,w3,w6,w109,w32,w17],[w2,w3,w6,w109,w17],[w296,w2,w3,w6,w32,w17],[w145,w2,w3,w6,w32,w17,w51],[w56,w2,w265,w8,w6,w17,w51],[w56,w2,w8,w6,w17,w51,w124],[w56,w75,w2,w3,w17,w51],[w56,w2,w3,w48,w6,w17,w51],[w56,w2,w3,w6,w17,w157,w51],[w25,w56,w2,w3,w6,w17,w51],[w56,w38,w2,w3,w6,w17,w51],[w56,w2,w3,w40,w8,w6,w17],[w56,w2,w3,w40,w6,w17,w51],[w56,w2,w3,w40,w6,w17],[w42,w56,w2,w3,w8,w6,w17],[w42,w56,w2,w3,w6,w17],[w56,w270,w2,w3,w6,w17,w51],[w56,w2,w265,w6,w17,w51],[w56,w2,w3,w6,w17,w273,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_8 : LevelN true s19_T 6 s19_d_6_8 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 354 [805349433828715787,17775918156306152206,14774915420535851776,15039689387495328605,10950416597773236444,3356757440582064907,805740507783599419,10604623321816809657,4254577060542647187,1052570846172914401,11217124216054586251,8902379912407223054,12818667950069992267,5412811212442612194,6709847903937899294,796745343823457179,9347251244304633499,12948195386866739995,8205302463452524720,3971606696898962866,1203976086140084139,468781185030296497,16102090469237439159,115874747985753457,7430361106589158440,13073669303119336245,12910512859784933552,1850996674687871848,6581191847876178779,8866192571578920975,17523225733285759819,12731692643419021206,8205291271284137456,3870196497963236601,1120021966954790763,12817824634725439666,12746790522488009526,9159173662191586107,795935896083863538,4616008660747337659,13077046005731508651,836291540659426741,7904001]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_9 : List (List Nat) := [[w56,w2,w3,w6,w140,w17,w51],[w56,w2,w3,w6,w275,w17,w51],[w56,w2,w8,w6,w17,w51],[w56,w2,w3,w6,w144,w17,w51],[w145,w56,w2,w3,w6,w17,w51],[w2,w3,w8,w156,w6,w17],[w75,w2,w3,w40,w6,w17,w51],[w75,w2,w3,w40,w6,w17],[w2,w3,w156,w6,w17],[w2,w3,w8,w6,w80,w17,w51],[w2,w3,w48,w6,w157,w51],[w2,w3,w48,w40,w6,w17,w51],[w2,w3,w48,w40,w6,w17],[w2,w48,w8,w6,w17,w51],[w2,w3,w6,w80,w17,w51],[w42,w2,w3,w6,w17,w157],[w177,w2,w3,w8,w6,w17,w51],[w2,w3,w8,w6,w17,w143],[w25,w38,w2,w3,w6,w51],[w42,w25,w2,w3,w6,w17],[w2,w3,w8,w6,w83,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_9 : LevelN true s19_T 6 s19_d_6_9 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 478 [4295074547133547131,9201473857133124,4287976303394108306,6568489469705499051,17489930945955306999,9347254501040183069,6417962164039473947,3653276438936228585,13237787270405600107,12732436126909904052,16138400710104633531,13237403875822055537,13237980067057952448,5412871428404500880,2189845296553274142,11581607029103795755,7052413944251670283,2159203471130167734,16069655494695394072,339092142821613697,13535494693883435824,13650457969333678967,18396980947506264955,6015462990443163149,13653730425980007803,8866316062799150459,12912581345359367035,795849035102418866,18280661958243535,6886911073684496418,8878843056261040053,8840919332703873915,16657041108389966306,12876558482524975538,12957930018896916920,8015575384876692439,12957050461234904758,17775908629525881015,11578959305943771165,836274298673653537,1005122237843496779,10416985062545659212,9800032289836174366,16077898548189014832,2317014080403501697,10050779873316839454,3581260793938491321,13742653669924297595,16999812054815649974,12731878178631416699,12727349227747490599,7731894348701881]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_10 : List (List Nat) := [[w2,w3,w8,w85,w6,w17],[w38,w2,w3,w40,w6,w17,w51],[w38,w2,w3,w40,w6,w17],[w38,w2,w3,w8,w6,w26,w51],[w145,w38,w2,w3,w8,w6,w51],[w2,w3,w6,w83,w17,w51],[w2,w3,w85,w6,w17],[w38,w2,w3,w6,w26,w51],[w2,w3,w8,w6,w220,w17,w51],[w2,w40,w237,w8,w6,w17],[w2,w3,w40,w8,w6,w220,w17],[w218,w2,w3,w40,w8,w6,w17],[w2,w3,w40,w8,w6,w17,w170],[w2,w3,w40,w8,w6,w17,w26],[w189,w2,w3,w40,w8,w6,w17],[w2,w3,w6,w220,w17,w51],[w2,w40,w8,w6,w17],[w2,w40,w237,w6,w17],[w2,w3,w40,w6,w220,w17],[w218,w2,w3,w40,w6,w17],[w2,w3,w40,w184,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_10 : LevelN true s19_T 6 s19_d_6_10 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 454 [16814566070142539161,1959825777223241906,16072087158386110899,3653500441115801201,507707241357488819,17357067856064019323,8655338721234618397,13621994127180393483,13622205233412570783,8866315581755473163,2882804820186200843,16076545483511562143,2016244291312749441,1020826844619453099,8683757060361431707,3102581678397950763,8208124966402647326,533156516490783518,12803775243451637879,11930512286597973873,10021524664879200779,11244912001141822134,833369390387383861,5438953649930810063,16095032947087313739,3245741504343178337,13083813485170330419,17568739007158613702,17388643400499284812,12732532903731252104,9358300756920360849,795788342258349246,16099252792206603443,11640424829035855040,12876552972790839721,13382640780519699129,6580591777507807928,10778680589251074901,17847965842592494997,13598537775601879863,12746129859134273468,6785532871017061205,13057401352473588201,13898870088313418418,6139502173189751478,5901035899537561907,13021228903251227321,13170690131534984898,3509231322215972085,1029964541633186571,2065582971]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_11 : List (List Nat) := [[w102,w2,w3,w40,w6,w17],[w42,w2,w3,w8,w6,w17,w26],[w42,w189,w2,w3,w8,w6,w17],[w2,w3,w8,w6,w193,w17,w51],[w2,w3,w6,w193,w17,w51],[w2,w3,w8,w6,w137,w17,w51],[w3,w8,w6,w137,w17,w51],[w2,w8,w6,w354,w17,w51],[w2,w3,w6,w194,w17,w51],[w283,w2,w3,w6,w17,w51],[w34,w2,w8,w6,w17,w51],[w2,w3,w23,w8,w6,w17,w51],[w2,w3,w23,w6,w17,w51],[w29,w2,w3,w6,w17,w51],[w2,w3,w8,w6,w17,w55],[w223,w3,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_11 : LevelN true s19_T 6 s19_d_6_11 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 477 [795788822252216155,13237403884377649843,13236612257480955828,17518522593434110452,16135205535491242269,2157715362614557009,13083483905903496009,2159107370105113397,795803682400595305,12905264893197526458,11139992552656412914,10055178389697735578,17771943800476926507,3061086628828289916,12008399472698468282,4907546434506291050,7353854871810944545,800245966165816420,4119283074513115931,2355981504244485011,3110592579920533528,13423722146262879115,3132402529369984583,2860385145312742283,594545552069165236,4152612025192957982,9809292553684198035,16105136909213544626,11866210562737484880,2157286999522668548,4746874400421306280,5335109694715005514,18066957574212946496,2157403501798412573,14673587372153621429,17845546443977746294,13443772151495366941,9756896920234801336,3110592124719672184,13452451445899244000,10427329431152041472,16797963918555408729,689061268335278416,7753962067825807839,7850261791950929947,10511291106129523385,5371290953959740092,7832246904639328276,13083483906966550662,276]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_12 : List (List Nat) := [[w2,w355,w8,w6,w17,w51],[w2,w3,w185,w6,w17,w51],[w2,w3,w98,w8,w6,w17,w51],[w2,w3,w98,w6,w17,w51],[w2,w268,w3,w8,w6,w17,w51],[w2,w356,w8,w6,w17,w51],[w2,w3,w284,w6,w17,w51],[w2,w3,w128,w6,w17,w51],[w3,w8,w6,w263,w17,w51],[w2,w8,w6,w357,w17,w51],[w2,w3,w6,w152,w17,w51],[w74,w2,w3,w8,w6,w17,w51],[w74,w2,w3,w6,w17,w51],[w2,w339,w8,w6,w17,w51],[w2,w3,w174,w8,w6,w17,w51],[w3,w8,w6,w17,w267,w51],[w2,w8,w6,w17,w241,w51],[w2,w3,w6,w17,w161,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_12 : LevelN true s19_T 6 s19_d_6_12 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 512 [9242654250132127764,7391314777268199745,1157789091090860936,9755102504646938654,10055143285387365240,17891194670965383467,741476585128790301,7832058893275759777,2501952670727173649,12867311519441924282,4932483597782266433,3716219740447057675,4255374847434668473,9685138393896366651,10055143285387365224,2360928242363431723,2158036190490819402,3127231554601387733,6458603412868795275,7358481979542166170,3115412959920564842,6983189199460718916,2177854682071123526,1290654758676240954,9831792399690042201,3137754447089445783,2375959936080562852,12761154675623479972,13308716939239458936,1052911668844647096,12912076616718416273,11111405655666469715,10428007669434036880,194961728849547491,2989149600051804466,16103498520738503209,13236846191245229425,16809004267077850034,10688295873984458928,11791448092745720727,10563487154251470138,10992029646741793173,9395426265992]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_13 : List (List Nat) := [[w162,w2,w3,w6,w17,w51],[w2,w3,w8,w6,w17,w131,w51],[w2,w242,w8,w6,w17,w51],[w2,w3,w155,w8,w6,w17,w51],[w2,w3,w8,w6,w358,w17,w51],[w125,w8,w6,w13,w17,w51],[w8,w6,w13,w17,w24,w51],[w138,w8,w6,w13,w17,w51],[w247,w8,w6,w13,w17,w51],[w2,w63,w8,w6,w13,w17,w51],[w2,w63,w8,w13,w17,w51],[w56,w2,w8,w13,w17,w51],[w75,w2,w8,w6,w13,w17,w51],[w2,w0,w8,w6,w13,w17,w51],[w2,w48,w8,w6,w13,w17,w51],[w38,w2,w8,w6,w13,w17,w51],[w2,w40,w8,w6,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_13 : LevelN true s19_T 6 s19_d_6_13 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 492 [11212672867807939236,10054721072878041270,6128851507481381755,3332908977928181682,10528843872236944281,13166749298699821535,12875995542052790132,3318575891839554705,3720413892661560453,3653431401216453178,10497947380950387347,1949033896935663899,12770820627522652955,1519315797575081546,13047214318683099563,16080877220952603322,11310367276989677985,6846510472539267140,15199780623686104407,17706006782623759120,96182738423689485,12682419141016031261,17987189675659628035,18216792907109808669,15921731777656580637,6563241856370274528,6571057198684378549,2158426766640896821,6557316216479960875,940711552508179803,17373403797776174273,1444891728174340893,13478598519498411310,8871522520758607629,6463192191621783500,12817151209607180469,16941976313643343355,5382851263031390687,13064953834910256555,16116986815187694515,12848676330442242977,13969915484212080826,14705760904553347762,1211780233605091755,13970072288015750157,2157683675658110004,2160227149932374986,17852796117963628396,11249423092278922269,14681829047980206770,2354289624835890683,6175229921623547376,6232794414687671643,17667873767725317327,16126015866446793757,17852795637028475329,14662396902668741661,31691]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_14 : List (List Nat) := [[w42,w2,w8,w6,w13,w17],[w2,w8,w184,w6,w13,w17,w51],[w2,w8,w6,w89,w13,w17,w51],[w2,w8,w6,w89,w17,w51],[w271,w2,w8,w6,w17,w51],[w2,w8,w6,w70,w13,w17],[w2,w8,w6,w70,w17],[w58,w2,w8,w6,w13,w17],[w63,w8,w6,w13,w17,w51],[w63,w8,w13,w17,w51],[w56,w8,w6,w13,w17,w51],[w56,w8,w13,w17,w51],[w75,w8,w6,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_14 : LevelN true s19_T 6 s19_d_6_14 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 456 [3869536791081332315,1034697745170030427,14941742191388548045,2161078971471361465,16999781665027961644,16146662455964855163,17386004802479922673,13966189256042729388,2471683586072048165,2861951811941244448,185554879924802596,10524404982397673658,13052130438854980133,6535538533302228403,17702501274371447759,13970054670263991581,3870195372597861203,6561351842502136287,6175940687147376117,12370080985731782073,10096499928039932383,16110982922565045195,16552300497293979857,4277105791269150194,13285438217301732955,12338384899808108021,14606802838915234739,16099557163327494841,2157532986155800529,1679650637766320029,15122856765606842847,944559454990179837,1995409223848959473,11510389189503999931,16090831451945140730,17329321362356901345,12546458885428448797,1257904383898794833,18294149237714969055,16073098579952004637,17428855495570878961,8006826131717037555,18010422190607430111,2160586389483925277,17230204533153587151,268546074024491793,15122900312664251888,3310427398456647451,17438745974934330384,17560664004819103789,3311190274498842669,1128710060442008432,9236306365465183165,206976161964557232,16122937199232414650,206884305244503298,85004355800935921,17515307234394968799,16096197073805721901,13335966893260797714,3311195840783134195,16132225865090260929,4256221464051449618,2512744821691322129,1378909975245861138,17429229822403423729,13502405163685462573,2512932800700480705,3000]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_15 : List (List Nat) := [[w0,w8,w6,w13,w17,w51],[w48,w8,w6,w13,w17,w51],[w8,w6,w13,w17,w157,w51],[w25,w8,w6,w13,w17,w51],[w38,w8,w6,w13,w17,w51],[w40,w8,w6,w13,w17,w51],[w40,w8,w6,w13,w17],[w42,w8,w6,w13,w17],[w270,w8,w6,w13,w17,w51],[w8,w184,w6,w13,w17,w51],[w8,w6,w13,w17,w26,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_15 : LevelN true s19_T 6 s19_d_6_15 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 513 [1014507134250475281,2512905435280384735,6616401336007319387,17562915804638737724,16076190597126082605,3310201663539510818,3687869970190818323,7146634622774031071,3665815965962547935,3310427833430630201,15217086705587665843,16074395054451666417,6176041600237305650,18222091708101550559,3324464821249761325,3310147112842440178,4818627498252361476,16077294604043693556,3312752528670455618,17486615533496426404,18105278650875122733,16069358239264850989,13672720519327190594,14334980900964871677,3831985295706962704,13065751003718147840,4251683985773320965,5766387490955989216,17299135332481325915,9596590767068938992,5971733365064815327,4306899131771989498,3310679186619585247,17562120152461210101,16124045492771296813,4349129436172447810,2158740307727015771,1359822233992814590,16078679898819014129,17326805650263373090,16106611657876137517,820463276015876450,16586191603766158047,17398213532415124191,16088878717431916333,1217444494789948786,6153937946211455925,4818626343907488223,4349136227710414323,4340359936655865269,4347033317623972325,9740711325010449678,8277432990045449717,3311772101210746362,18041190438161997783,16096478540192489517,7074577967052607538,18105278935904436959,16538957217808745773,589407995103227376,17546832461851362015,16098167400521746477,4340444552713455490,4349136095082724443,14106879061225145055,3471698340739939251,3743356803492483807,18177336598662460365,18136248283811517741,13271540455408900141,18339466752183534303,13048535265358903341,3542413096441687539,16091452973643944763,3311537567495967890,13089199902706054001,4327499361247671237,3310452021162225137,72369573799600704,3310163408861608720,16121630121692029305,179425101852422369,12190664307053912799,3313684912507379456,8731899204210974711,4296983515519192577,16091380221416063035,5756783279506]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_16 : List (List Nat) := [[w8,w13,w17,w26,w51],[w189,w8,w6,w13,w17,w51],[w189,w8,w13,w17,w51],[w102,w8,w6,w13,w17,w51],[w8,w231,w6,w13,w17,w51],[w8,w231,w13,w17,w51],[w235,w8,w6,w13,w17,w51],[w235,w8,w13,w17,w51],[w8,w6,w89,w13,w17,w51],[w8,w6,w13,w17,w27,w51],[w28,w8,w6,w13,w17,w51],[w271,w8,w6,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_16 : LevelN true s19_T 6 s19_d_6_16 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 464 [16173039736555975391,3310402109639634418,18023133227382923513,45844196283834273,4258766965239186478,16093296863170394655,16074652049007838114,8803964025966564770,5777546915526062337,4786977680257553,1997525517076246785,12262721284577624320,5706955683115897056,13525016528912515352,3314000480131624443,2165594403559422906,16206816733928021819,16092968632761692224,7124646429324456417,1157438860464500221,805565089246227952,1586075355659219679,17366262084753671475,3310668087309708077,1424610889320215034,2252694752718614757,7124654871116902674,5840706182103545182,16130727606297486608,6561273815747614130,5023127348608056411,12951139885993248091,4304134316294880179,6031827424727088091,6076863627182399278,13491442337157735685,6194188905327641311,15797355555250264923,6582948998051222843,10533347863430110709,3310745557725975263,9430335506881896197,12683262539084985373,17632400935615651587,6176041730006088493,13487712105200812091,3187250210308288991,14496507453705880256,266241140799668959,12698758983364491103,1012662165484466403,17317402353416744437,4629719087930493485,16092968632488620052,128127050198153201,1117701296081695455,3310210600991931198,14041990739005726476,3187381052151442931,12953957497415381728,4291681911280980917,17428940650954546978,4268009127306550061]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_17 : List (List Nat) := [[w8,w6,w70,w13,w17,w51],[w8,w6,w70,w13,w17],[w58,w8,w6,w13,w17],[w272,w8,w6,w13,w17,w51],[w8,w6,w13,w144,w17,w51],[w145,w8,w6,w13,w17,w51],[w293,w8,w6,w17,w51],[w8,w6,w13,w17,w51],[w9,w63,w8,w6,w17,w51],[w9,w8,w6,w32,w17,w51],[w9,w56,w8,w6,w17,w51],[w9,w75,w8,w6,w17,w51],[w9,w48,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_17 : LevelN true s19_T 6 s19_d_6_17 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 471 [805569980979081695,1465100602233688413,12746836055519086004,3311558990928696259,6141884306613294444,13470793349605964860,16093651612554097587,3312611791047883810,12950438139040495004,5971654556074041235,14102268461512470002,1886431793001737811,1025760485954855647,12889227564138900981,4340444450043851706,12953396775575567451,6574229942827082693,3311187770845674300,12914981477562694609,13055358432081882619,3311196519489827551,13487704450556476202,14041990739206004539,5787941027108819892,17428733874013061855,15797320565344801724,16131645331383628005,18171460184433704466,6574222408402939381,3311571598876848475,17670811279344796957,6112193195408305453,6150609794575479749,4274292985041375967,13094166298226921701,230003401157375317,16501289482097881823,1878298212064515008,11325972558594960922,6616596386033774069,12951524687788856801,4679698765320389107,4988962935011613952,6131005563897643278,13093320773784833999,1270538830574080965,1225012168581247245,17660217077320700639,16348063546134883629,1419672791105285616,3310393370153770913,2525939826790948654,13093463522866946783,4268020576986445235,6786344100127905823,17396892935254291893,15122837722858749485,16073362547823919383,17371880291336002018,18150315387444620845,16069195596501339693,1419673050027067602,15194957906686370527,16131381427872607743,1093811634390040290,31]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_18 : List (List Nat) := [[w9,w38,w8,w6,w17,w51],[w9,w40,w8,w6,w17],[w42,w9,w8,w6,w17],[w9,w8,w184,w6,w17,w51],[w9,w102,w8,w6,w17,w51],[w359,w2,w8,w6,w17,w51],[w2,w360,w8,w6,w17,w51],[w125,w2,w63,w8,w17,w51],[w56,w125,w2,w8,w17,w51],[w125,w2,w48,w8,w6,w17,w51],[w38,w125,w2,w8,w6,w17,w51],[w125,w2,w40,w8,w6,w17],[w42,w125,w2,w8,w6,w17],[w2,w63,w8,w6,w17,w24,w51],[w2,w8,w6,w32,w17,w24,w51],[w56,w2,w8,w6,w17,w24,w51],[w75,w2,w8,w6,w17,w24,w51],[w2,w48,w8,w6,w24,w51],[w2,w40,w8,w6,w17,w24],[w42,w2,w8,w6,w17,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_18 : LevelN true s19_T 6 s19_d_6_18 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 485 [15194866909920046576,3310492325983034633,3310398287153942750,16122374228654642511,3314567905496927714,13326959505946369903,6544538461183236879,16505230108032455413,9092190278950727159,14979781524654449375,3312101617166054596,6045443627105930399,12953959721502482011,13322456105867784677,13254902857658740219,16073366582893199035,16081787964464629666,1563031515189685745,16608192935038997,71826643965108027,16109144902380926225,3387270976750090994,2491397837370297261,1018943874430368529,2450599977259499691,2484714999264125508,798291710658531617,1013311750614029329,2323277981721574901,13064943704749288379,16073640711387478714,2426213209678410499,5782041396032223154,2113790951489088178,433435250009440434,795792797288322431,14230191522415598493,17678235702838949302,16091429582546083901,6176039668317210115,3508501181540015707,10185871029268339547,12971457347541777243,1658414316732992446,1220915569822523296,5913484629938929039,12699581448075289691,198226484973838815,12812809063879482865,13988209158510494272,13550772587997105669,2450187161878912853,1431864572272116703,13071681704388615345,10760706685300071253,12687730642234766645,14630841389273439420,12903902691213489679,13093422461121068220,6601419253020318517,4517413751797545758,16986259746265805579,6278001975227]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_19 : List (List Nat) := [[w102,w2,w8,w6,w24,w51],[w2,w8,w294,w6,w17,w51],[w52,w2,w8,w6,w17,w51],[w138,w2,w63,w8,w6,w17,w51],[w56,w138,w2,w8,w6,w17,w51],[w138,w2,w48,w8,w6,w51],[w138,w2,w40,w8,w6,w17],[w42,w138,w2,w8,w6,w17],[w102,w138,w2,w8,w6,w51],[w247,w2,w63,w8,w6,w17,w51],[w247,w2,w8,w6,w32,w17,w51],[w56,w247,w2,w8,w6,w17,w51],[w75,w247,w2,w8,w6,w17,w51],[w247,w2,w48,w8,w6,w17,w51],[w38,w247,w2,w8,w6,w17,w51],[w247,w2,w8,w184,w6,w17,w51],[w102,w247,w2,w8,w6,w17,w51],[w2,w63,w0,w8,w6,w17,w51],[w63,w0,w8,w6,w17,w51],[w56,w2,w63,w8,w6,w17,w51],[w56,w2,w63,w6,w17,w51],[w75,w2,w63,w8,w17,w51],[w2,w361,w8,w6,w17,w51],[w2,w63,w8,w6,w17,w65,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_19 : LevelN true s19_T 6 s19_d_6_19 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 439 [770123318218670658,16077857001042551381,3391282955396444691,16081721714626675021,4116587207284470547,12340490818389344659,12723576200140689931,582054096926620419,1299851860101043167,10465787232219435249,4623967421611646986,16072823857739874978,10465790638325632161,5829832837168921467,1084095423351330131,6176041233832982454,13093472077021499259,8897882776321635669,13093471938950691660,13742649647958439861,6623139151663709111,8929366455936056155,5909421056187305538,8897717248976625666,4463114638375073210,1005309397928225713,10542702657984412079,13408114252424345907,4228760451560448565,4463794805886946089,10804608027934299329,15123437180856281921,15858542199606337296,1314470703119077852,6850418381804139025,16121534532722429721,7079083723711190051,1422504924225676255,2584927913677410783,12330323316066687673,13955443849606310817,134912390089847069,1203834438212990455,3045077843393427377,3715890951873044754,7934762010916927417,4466765846846627601,12696737038580572130,11]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_20 : List (List Nat) := [[w2,w63,w8,w6,w65,w51],[w2,w8,w6,w65,w51],[w54,w2,w63,w8,w6,w17,w51],[w54,w2,w63,w8,w6,w51],[w54,w2,w8,w6,w17,w51],[w54,w2,w8,w6,w51],[w2,w63,w8,w6,w32,w17,w51],[w2,w63,w8,w32,w17,w51],[w2,w63,w6,w32,w17,w51],[w2,w63,w48,w8,w6,w17,w51],[w2,w63,w48,w6,w17,w51],[w2,w63,w8,w6,w17,w157,w51],[w25,w2,w63,w8,w6,w17,w51],[w38,w2,w63,w8,w6,w17,w51],[w38,w2,w63,w6,w17,w51],[w2,w63,w40,w8,w6,w17,w51],[w2,w63,w40,w8,w6,w17],[w42,w2,w63,w8,w6,w17],[w270,w2,w63,w8,w6,w17,w51],[w2,w63,w8,w6,w17,w26,w51],[w102,w2,w63,w8,w6,w17,w51],[w2,w63,w8,w6,w144,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_20 : LevelN true s19_T 6 s19_d_6_20 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 501 [1157445161493544433,1015528589303602958,1728295797924570079,16072803034626464689,18136897161017553459,10168547424545227581,3737731367338303967,3737929682914524661,72562764836223926,17442717011577346993,2027709628223049005,2027710080739718111,1431890917113150960,3310573496037531422,12546449785448633053,13482564392331374817,3081794423540998523,10608547857994293284,4463855778026086178,8874263566565302128,6641597933567210107,2860495008288685554,6641597869142700667,16117571578222285026,13512221589444098128,1811537194961330107,16121615575750161375,1419420796783669315,16074541079267768143,18136633274879423795,17090584595855520829,16072014728024208097,8866199511710430531,6780926883076447755,17414200461149593515,3162053613319844925,4465232737094205968,4463828358962339732,12330276418669638226,18434042301140292063,16109725481802072125,2584920482214973219,4890851795288322061,18321733638166543036,18294148398637356093,1084228682298487069,6193020897516142065,13236341117205672315,13485252802092809719,801920138208302047,17605660650648454111,16123482559746102589,4890816473510836051,17484449269399115257,13483199002131456573,17357681169860055519,16071952648764330045,18211634625616154147,16128865794445522237,13345170588849356371,2257393661667130876,17706419959059274683,18208580425200508461,16077338241222573341,7348225185174819331,4466641965818776331,17527437708197088099,798894086581894075,4890640511799542751,575252645435227642,6609977190066626235,17428855632722056915,13509403649770580915,4465243970468044779,18105560168446757636,9162078636971349309,565127763596368688,18066115361190765023,17381147977910826301,3078972735821137469,12906282849918655984,16109611591550311925,60022286375786339]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_21 : List (List Nat) := [[w145,w2,w63,w8,w6,w17,w51],[w18,w8,w6,w32,w17,w51],[w2,w8,w6,w32,w17,w51,w269],[w56,w2,w8,w32,w17,w51],[w75,w2,w6,w32,w17,w51],[w2,w40,w8,w6,w32,w17,w51],[w2,w40,w8,w6,w32,w17],[w42,w2,w8,w6,w32,w17,w51],[w42,w2,w8,w6,w32,w17],[w189,w2,w8,w6,w32,w17,w51],[w2,w8,w231,w6,w32,w17,w51],[w195,w2,w8,w6,w32,w17,w51],[w2,w8,w6,w232,w17,w51],[w362,w2,w8,w6,w17,w51],[w2,w8,w6,w109,w32,w17,w51],[w2,w8,w6,w109,w32,w17],[w2,w8,w6,w109,w17],[w296,w2,w8,w6,w32,w17,w51],[w296,w2,w8,w6,w32,w17],[w2,w8,w6,w32,w17,w51,w276],[w145,w2,w8,w6,w32,w17,w51],[w141,w2,w8,w6,w17,w51],[w56,w2,w8,w6,w17,w273,w51],[w56,w2,w8,w6,w140,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_21 : LevelN true s19_T 6 s19_d_6_21 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 363 [4135394650514101705,2185335830685540187,16216074265137580814,12733855992988610736,13502882012883628215,3858753401797529776,840778585495802677,4470923175717286842,8866266165170541489,4167586656606424587,12623077358925720979,17347131149400273083,4463277666388928061,12733469499351501604,8349400196781158583,16092265087803905969,8349404497339006307,17527741251913727475,13478140022677782061,12733840752102813195,17758783682648076471,18066035834985582980,13363269957513507105,2464896372175224314,16079234904624068143,2308982902028708355,16333185492578710027,803331643693151120,12836826902565104306,12945102283694846899,12948887639581736432,4470855121885851834,827308538213632939,10440826032031861627,13452449191043160405,10427997765332166032,10778688120023398741,8349407675573067661,840830880212275387,13452780654366057439,14356904762445707184,833363007581926667,2860430782536021449,12338520623796527787,12808373109119236786,18335244435638317578,16117011641391013421,738587441410]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_22 : List (List Nat) := [[w2,w8,w6,w140,w17,w51],[w56,w2,w8,w6,w17,w51,w274],[w56,w2,w8,w6,w275,w17,w51],[w56,w2,w8,w6,w17,w51,w269],[w56,w75,w2,w8,w6,w17,w51],[w56,w75,w2,w8,w17,w51],[w56,w75,w2,w6,w17,w51],[w56,w2,w48,w8,w6,w17,w51],[w56,w2,w8,w6,w17,w157,w51],[w25,w56,w2,w8,w6,w17,w51],[w56,w38,w2,w8,w6,w17,w51],[w56,w2,w40,w8,w6,w17,w51],[w56,w2,w40,w8,w6,w17],[w56,w2,w8,w6,w17,w51,w198],[w42,w56,w2,w8,w6,w17,w51],[w42,w56,w2,w8,w6,w17],[w56,w270,w2,w8,w6,w17,w51],[w56,w2,w8,w184,w6,w17,w51],[w189,w56,w2,w8,w6,w17,w51],[w56,w2,w8,w231,w6,w17,w51],[w195,w56,w2,w8,w6,w17,w51],[w56,w2,w8,w6,w144,w17,w51],[w56,w2,w8,w6,w17,w51,w276],[w202,w56,w2,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_22 : LevelN true s19_T 6 s19_d_6_22 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 332 [3081691596688842530,8913254759459464364,12833765863410793218,12336966601549614634,10738901458536816531,3795163373446867859,1230676702433073717,3310471447604092731,12935427793459797760,3311627726246919675,16191214694851207534,1604371198000541969,12817590987525262110,17437975145154273050,6358513942915915861,17461545404390081503,16102688569232977965,13236668302031190147,12123109735800701447,18333874879852397535,16073679107629496381,16110283596517195139,18411805890185966098,6571597354290085421,12731816481377566409,17298045757776770992,16082686261770263581,2882167281150719970,13412809414745822175,4464901075328954544,17587364850176318424,4466085618622871325,6006475058457075497,16086721389153613107,4464861600380433811,10655386142621556585,3717707591121251833,16999816505811778395,3310921842142314363,279098029973364528,16102688618873666484,16097538590245632643,13444334947144963858,13516392628916071930,8349446846022545946,17726977012192375706,17533387175815513917,11150512315875160109,12392004011134260000,4229824643297485791,4196790884297752051,5995903760284820447,8927]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_23 : List (List Nat) := [[w145,w56,w2,w8,w6,w17,w51],[w75,w2,w243,w8,w6,w17,w51],[w75,w243,w8,w6,w17,w51],[w363,w2,w8,w6,w17,w51],[w2,w8,w277,w6,w17,w51],[w75,w2,w8,w6,w17,w76],[w75,w2,w8,w156,w6,w17],[w2,w8,w156,w6,w17],[w75,w2,w48,w6,w17,w51],[w75,w38,w2,w6,w17,w51],[w75,w2,w40,w8,w6,w17,w51],[w75,w2,w40,w8,w6,w17],[w42,w75,w2,w8,w6,w17],[w75,w2,w8,w6,w17,w26,w51],[w145,w75,w2,w8,w6,w17,w51],[w2,w48,w303,w8,w6,w17,w51],[w2,w48,w8,w6,w80,w17,w51],[w2,w8,w6,w80,w17,w51],[w168,w2,w48,w8,w6,w17,w51],[w168,w2,w8,w6,w17,w51],[w38,w2,w48,w8,w6,w51],[w2,w48,w8,w6,w157,w51],[w2,w48,w40,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_23 : LevelN true s19_T 6 s19_d_6_23 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 483 [2512828286588655049,4464654785661760433,3886906308523319658,1703451078621337521,8867787646584093617,1300180674442038795,797456375220480290,16079100943082070283,12838640896692843042,2455027476240314880,11808255970072761145,6607197470011230999,4463364148172993505,16229760343375863658,12758892022379255728,16091807122606226192,1815203064606708514,13376781037905108747,6420261331511850928,13331182093432828249,16125998812179591399,18078257329550203299,16144854339955707965,49837610963611824,8001676346163060912,17343564135316238525,4466963607386542637,16076158125634976698,13766361375044767859,16191412490603458739,823168121141135344,2165030540090417887,4463273598394794975,17419654509739359222,827267854575022365,13478723635691359611,9796846374132321147,11808361523290759115,12796355725437563070,14573077959415643632,16076511404454322850,14140725259368803122,2721497846191617968,13018564857320159922,16117121093209862474,12754388393379151171,7727599389998005754,2378565443220124639,627090596572649899,4890666010752299179,4904750037019082238,2968877177021403313,17357404225324981746,1995705665760221245,189759428489256434,16009716420374036706,10681975031744159490,49745977121966859,16068859001398227488,13239654775050974643,3718059660950942252,8477321052681]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_24 : List (List Nat) := [[w2,w48,w40,w8,w6,w17],[w2,w48,w40,w6,w17,w51],[w2,w48,w40,w6,w17],[w42,w2,w48,w8,w6,w17],[w270,w2,w48,w6,w17,w51],[w2,w48,w8,w231,w6,w17,w51],[w235,w2,w48,w8,w6,w17,w51],[w2,w40,w8,w6,w17,w157],[w42,w2,w8,w6,w17,w157,w51],[w42,w2,w8,w6,w17,w157],[w102,w2,w8,w6,w157,w51],[w2,w8,w176,w6,w17,w51],[w177,w2,w8,w6,w17,w51],[w2,w8,w6,w17,w157,w51,w311],[w195,w2,w8,w6,w17,w157,w51],[w2,w8,w6,w144,w157,w51],[w2,w8,w6,w17,w143],[w2,w8,w6,w364,w17,w51],[w2,w8,w365,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_24 : LevelN true s19_T 6 s19_d_6_24 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 506 [2607012145394326875,4524283572432855775,12961213953126492089,8924795220680290490,827369571911091167,2538820587376835451,14750921211331751410,8920324645816415429,16950982459883238236,6655418080565067979,12961214366481087435,13024445080029411793,17637295568317183180,4466646918526664237,4465242150077713153,4268840411654253819,1133567865395601275,12809327828348566710,14114135869753261239,6652762469015795635,15229825628028239739,4463334271728089022,13526481989000919825,8897718114733387952,5493811998344837899,7218693180257696512,4463965191209267231,10550876168627548252,17848499495507839801,17344713156678614077,13766181122818749485,4463274749445848246,13598072746607840140,13457845350045597175,14695803877773213879,8929243654094449531,810045666586575839,17347512511066030815,16192605287471844219,17023026808384634545,12716758503155305339,8876068011269827767,1497148925914648955,12324960328363216932,2385704678533894322,76562925495586817,5079379757740100,16085454551002980354,16117325270417936194,4464000148924534467,250794261122921468,3831787023910125043,16288965354813841186,4412955578232977328,224625496055335803,10729075343157684531,13295715763353418069,6165956287052463616,90142615685125529,16144976958943455152,3175109313791393825,554250276812231700,663034168125929392,1]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_25 : List (List Nat) := [[w25,w38,w2,w8,w6,w51],[w25,w2,w40,w8,w6,w17],[w42,w25,w2,w8,w6,w17],[w38,w2,w49,w8,w6,w17,w51],[w38,w49,w8,w6,w17,w51],[w38,w2,w8,w6,w83,w17,w51],[w2,w8,w6,w83,w17,w51],[w38,w2,w106,w8,w6,w17,w51],[w2,w106,w8,w6,w17,w51],[w38,w2,w8,w6,w17,w67],[w38,w2,w8,w85,w6,w17],[w2,w8,w85,w6,w17],[w38,w2,w40,w8,w6,w17,w51],[w38,w2,w40,w8,w6,w17],[w38,w2,w40,w6,w17,w51],[w38,w2,w40,w6,w17],[w42,w38,w2,w8,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_25 : LevelN true s19_T 6 s19_d_6_25 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 527 [34636956146987184,2453066519545908091,12731871120358593247,12933030857916890620,13597351868292627349,3312314790645841079,8920359600822897797,8877953722249579387,6571696869053549395,795866010484439931,13240229657684442091,17328456135185284599,2480707095781958173,189194975282520764,16078586509054000626,6639059282292779313,4463175941147579359,802216213084881613,16071952740056940722,17375605609604460243,16124344553508437309,2442040618605281378,12951599222119665184,13453443172373605194,12324857579186467002,1165908815144435184,13484528926138643346,16514119386688447455,17592718066496569615,2455610529372288029,1156896595071582687,3715890947537560235,17442770896289730745,3086055761243176509,6633287348916187659,16078962135143412261,12829385396638840896,2946443819758974400,12879518639675352514,16419878929489419296,12848538789565373988,6043561368454213823,11402550972089770170,16525446414471601810,3836496445994849568,10555042386902507275,4175623877844899221,13597985933107119071,17446365237714400704,13674018833083448255,13178622173729648864,17500819024483440560,4467491324966717365,17847959651277015877,17641689884899654461,6686540306419793469,17450519516841511883,14662870526456460845,12731899402145488843,13239656865710066864,4467496874097295292,16419846193763573629,4463278216159575549,13492212419256060702,2159419636183450495,16100137735114907564,13238269311749436931,13236628922328628732,4466646930268404927,17344984992081234735,13237704447642864701,4463314331988336112,16072200807935314750,17816485847385373026,13039011066045748541,7]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_26 : List (List Nat) := [[w38,w270,w2,w6,w17,w51],[w38,w2,w8,w6,w26,w51],[w102,w38,w2,w8,w6,w51],[w38,w2,w8,w231,w6,w17,w51],[w235,w38,w2,w8,w6,w17,w51],[w38,w2,w8,w6,w144,w51],[w145,w38,w2,w8,w6,w51],[w2,w8,w6,w220,w17,w51],[w218,w2,w8,w6,w17,w51],[w171,w2,w8,w6,w17,w51],[w2,w40,w8,w184,w6,w17,w51],[w102,w2,w40,w8,w6,w17,w51],[w2,w40,w8,w6,w220,w17],[w218,w2,w40,w8,w6,w17],[w2,w40,w8,w6,w17,w170],[w171,w2,w40,w8,w6,w17],[w2,w40,w8,w184,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_26 : LevelN true s19_T 6 s19_d_6_26 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 523 [3510468771908161072,819441761422192819,11974497531939457792,16126118662360497147,8015827962888654547,16069452479096307184,13059860442144176994,10321670350294459359,16082140950056656640,717163034848310515,17848013816690373152,17451975426980359997,2172955892430013147,13570435908242334431,16103600404146014135,4465663366452449345,2362995399853994191,206952211880327675,12883661836338151903,16299408920747858431,16121796100696255984,18143730934215064915,170287065011813243,414929696727107008,16078689658115983007,18143382211353576818,1032368411744467915,1372255104884741204,12364012289899052533,5857277332344143913,1164623678588326188,16507119359518519698,16420101417911705360,6105571651826203484,3606979964134622018,12849427738219075875,16109984293560482647,11219189071850352644,663041941543295283,1033420943111079362,16110959111760590171,16070600434286285572,17348955428716724371,14684967125196017469,6147499207101903739,17008700740766397787,17697270200917523353,10593838083279783725,10655259698758213461,11294097626516700657,13065881162189581817,14689402743709996446,13748573549003719647,8092401964333861680,11065430032342582495,8866236896254473555,11292702087902007051,5617531480561606430,4340897984252721504,16094593399202216827,13077146755780819460,10933536973161704951,827267581535323359,13620256894526099067,231]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_27 : List (List Nat) := [[w2,w40,w8,w6,w17,w26],[w189,w2,w40,w8,w6,w17],[w102,w2,w40,w8,w6,w17],[w42,w2,w8,w184,w6,w17],[w42,w2,w8,w6,w17,w26],[w42,w189,w2,w8,w6,w17],[w42,w102,w2,w8,w6,w17],[w2,w8,w6,w193,w17,w51],[w2,w172,w8,w6,w17,w51],[w2,w282,w8,w6,w17,w51],[w2,w8,w184,w6,w137,w17,w51],[w2,w8,w6,w137,w17,w51],[w8,w184,w6,w137,w17,w51],[w8,w6,w137,w17,w51],[w366,w8,w184,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_27 : LevelN true s19_T 6 s19_d_6_27 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 492 [16138418318944034636,13597973441214201986,13099724387135567045,18211639921323264924,17315763271555071549,18208260760513339339,16698423540841386317,2399843336517893296,13599124625066544075,1504144049497305276,7839583307578822132,5487686661256989804,16126118262927506252,6591987059235730964,12731878153845296633,3312322586129250231,6663956623711723320,4557065474990727035,4016005485393050491,17705830293807018939,13237691278536970573,5618153363343128501,13236286102676667313,13599939484085368763,16971801912463820798,16135030832023540959,16959182819281467778,16234901560011516763,18352378147864109035,13478846779931427405,13527629912897991611,13527600677671123803,8872739912025879989,16121738148444879739,4016009890533981058,17705820329383277404,8866192915852636749,9430392404646292347,12891471555334188540,4994934949201680315,12335652997094978483,4116292389774352211,16074922893924971667,2378632513780060818,17572848099943748409,10583346098843794261,1049667132200199508,4620738949237750067,2306091569573339819,16080678253175442352,12745258695324989956,16319773091596223530,5616591276312344496,12758170948267127378,2862708600053775863,12704074027595989546,5151862586716699515,16077868752832570369,5616551872949851428,2314895446817618818,8874263566187950594,63636596362187387]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_28 : List (List Nat) := [[w2,w8,w6,w194,w17,w51],[w283,w2,w8,w6,w17,w51],[w102,w2,w8,w184,w6,w51],[w102,w2,w8,w6,w17,w51],[w2,w8,w184,w6,w26,w51],[w2,w23,w8,w6,w17,w51],[w2,w23,w6,w17,w51],[w29,w2,w8,w6,w17,w51],[w29,w2,w6,w17,w51],[w2,w8,w6,w17,w55],[w223,w8,w6,w17,w51],[w2,w8,w185,w6,w17,w51],[w2,w98,w8,w6,w17,w51],[w2,w8,w184,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_28 : LevelN true s19_T 6 s19_d_6_28 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 458 [1216762645643976482,1951430533045755425,2306541896190308619,3045695120116766987,10520445748046341290,2158032814299294003,2504368611194810913,1307491807733621034,12844833564641666993,4261130071038917408,63633306531529216,1698665269577272817,351000030693445105,12331614777503521725,16071711954733514753,1345190770405931410,14001113444878716418,17455381731724882777,17572797319250684843,16126247108410072839,5619952336811978772,720751916985147378,18149780474175872782,3318770156471841341,3809767443266073567,2165302560521670129,801089552815991755,1162257118543814128,16071945814202846098,52548630189378450,17343556868215868190,3809764566311588685,2162682055692585734,14630932185326345995,13610099273051485407,1049867215937862332,9102798354150977765,16117164009651248729,17358449611469885347,10761796994567091021,1576281877019431072,14636137734120764383,14632843882861303007,13482565361848029185,135394561373376992,12757302675846770864,3509246438968273584,79404849640747155,12831037475551290079,4946948163508912,2656931700565873887,1315698905945615538,10529741073695836961,14817587]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_29 : List (List Nat) := [[w189,w102,w2,w8,w6,w51],[w2,w268,w8,w6,w17,w51],[w2,w8,w284,w6,w17,w51],[w2,w128,w8,w6,w17,w51],[w102,w2,w8,w231,w6,w17,w51],[w8,w6,w263,w17,w51],[w2,w8,w6,w152,w17,w51],[w74,w2,w8,w6,w17,w51],[w285,w2,w8,w6,w17,w51],[w2,w8,w367,w6,w17,w51],[w2,w174,w8,w6,w17,w51],[w2,w8,w368,w6,w17,w51],[w8,w6,w17,w267,w51],[w2,w8,w6,w17,w161,w51],[w162,w2,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_29 : LevelN true s19_T 6 s19_d_6_29 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 492 [2032494530230352561,18064185641798866865,6638880559826952525,4117488802046544800,16285071563010924435,12732290717202394610,12826288022914904618,17449841384449848720,8894958908534155821,9162485514007216418,17472694602715181969,5617000833561112381,16102407102180225235,13097557996352117907,4349170306443508924,3809795357482763545,6176042102234897309,10739728249125559193,4110543440613806350,3509246743376737035,12732689117459269011,3700056685249823290,16517846574422773993,10778203908128682257,4779712620701562079,10606233523473555634,8886300414986870542,8911229040979142930,5908759214457328907,13085671219052720985,12831654297941519867,12940253837150326283,4465252920986407739,4992692866220660191,3686114002098871218,17986168731934592657,11188165922219581,1005909883358894674,16513905940303456689,2718304065260575632,10803060118885456793,13355866838829828878,3860995569829851536,1843285727049757451,10751071977460575099,1035760702596528051,6436342586241441659,96474643782011]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_30 : List (List Nat) := [[w2,w8,w6,w17,w131,w51],[w291,w2,w8,w6,w17,w51],[w2,w8,w154,w6,w17,w51],[w2,w155,w8,w6,w17,w51],[w2,w8,w6,w358,w17,w51],[w2,w8,w369,w6,w17,w51],[w2,w3,w6,w370,w371,w17,w51],[w372,w3,w6,w89,w13,w17,w51],[w372,w3,w6,w70,w13,w17],[w58,w372,w3,w6,w13,w17],[w2,w3,w6,w373,w17,w51],[w372,w3,w6,w137,w17,w51],[w374,w2,w3,w6,w17,w51],[w12,w2,w6,w89,w13,w17,w51],[w12,w2,w6,w70,w13,w17],[w12,w2,w6,w70,w17],[w58,w12,w2,w6,w13,w17],[w102,w12,w2,w6,w24,w51],[w52,w12,w2,w6,w17,w51],[w12,w247,w2,w184,w6,w17,w51],[w102,w12,w247,w2,w6,w17,w51],[w12,w2,w6,w137,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_30 : LevelN true s19_T 6 s19_d_6_30 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 486 [13060972239119431065,16103600494713056755,12732033350135313363,11149040836811903162,17659902402374210307,4962703667922805837,17388654568997403027,16799195518676835629,830419323458498036,3610392327974393088,11117779113697711395,12370008911618321913,3700896019686240289,6633240073713630713,4991461290419799445,13838342344904929509,4117190117068201045,1446874074030804627,2998189084194573086,90170472006914611,15122871288868960008,12746793990072219316,12953396743019111155,14102377589451896502,9413269405771088825,13308901353412760708,1979088386273706680,3073559471809931803,10055178302710645922,94521845494784043,6030707888871043598,16409212222862315999,1034512577261688240,13205925429131751227,13068248293475820275,7790828624909822293,13353425447438478395,16407522960685122995,13093569084634752432,2466736998502496707,11606306214304154180,10539584230081051451,10788687383529503027,3387349330381921170,6980331074813600429,3716107538731712768,9]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_31 : List (List Nat) := [[w2,w375,w6,w17,w51],[w12,w2,w6,w17,w55],[w12,w2,w268,w6,w17,w51],[w12,w2,w6,w17,w131,w51],[w12,w2,w6,w358,w17,w51],[w37,w2,w317,w6,w17,w51],[w317,w6,w13,w17,w51],[w376,w2,w317,w6,w17,w51],[w102,w2,w317,w6,w17,w51],[w318,w3,w6,w13,w17,w51],[w318,w3,w6,w17,w51],[w11,w3,w6,w89,w13,w17,w51],[w11,w3,w6,w70,w13,w17],[w2,w377,w3,w6,w17,w51],[w2,w378,w3,w6,w17,w51],[w125,w138,w3,w6,w13,w17,w51],[w125,w2,w3,w6,w89,w17,w51],[w125,w2,w3,w6,w70,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_31 : LevelN true s19_T 6 s19_d_6_31 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 421 [16150154692077294560,1004884392123972370,1225299822389443366,16814629151476628242,11539885935297142363,9533540015094817442,6422857892214489092,2685625382197633513,12902410726869245586,4990245302030407987,3716088896137302245,6995854392415223881,16212978081830712593,2188884733109961088,5617649059124131297,16625676700759031956,7732986299069759557,1013325378058593643,6925995268256764171,437131077490731790,4962760210358997350,7765417379566825483,12685871450448585006,7054521446757951162,12992314574230154078,17992697148992338795,8388916769735820365,7683572015802880116,10055178563763676791,1130719825996341547,11608591051242108020,12877586718597220356,7351007502790736056,7734563355326973024,3128685310842071979,6587476895649713003,462436376171]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_32 : List (List Nat) := [[w125,w3,w13,w17,w26,w51],[w125,w3,w6,w89,w13,w17,w51],[w125,w3,w6,w70,w13,w17],[w113,w2,w3,w6,w17,w24,w51],[w230,w2,w3,w6,w13,w17,w51],[w2,w3,w294,w13,w17,w51],[w52,w2,w3,w13,w17,w51],[w2,w3,w6,w89,w13,w24,w51],[w2,w3,w6,w89,w24,w51],[w2,w3,w6,w137,w13,w17,w51],[w2,w3,w6,w137,w17,w51],[w2,w3,w6,w70,w13,w17,w24],[w58,w2,w3,w6,w13,w17,w24],[w138,w247,w3,w6,w13,w17,w51],[w138,w2,w3,w6,w89,w13,w51],[w138,w2,w3,w6,w70,w13,w17],[w138,w2,w3,w6,w70,w17],[w58,w138,w2,w3,w6,w13,w17],[w113,w247,w2,w3,w6,w17,w51],[w113,w2,w6,w1,w17,w51],[w2,w3,w6,w70,w1,w17],[w22,w37,w2,w6,w13,w17,w51],[w22,w2,w3,w6,w70,w17],[w189,w2,w3,w13,w32,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_32 : LevelN true s19_T 6 s19_d_6_32 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 331 [4655315606200256097,13710328816384522676,13050986673920571062,9809093673699989170,50187309636913938,5044284762659572610,5097869030063826446,4252898101142241435,13382455757145769823,12706026123158662393,12702199623477117441,16104949677804974201,8207285660327981396,7450225380186763703,13615147726906279030,382227323476565931,17634324504108130123,11176698542635592581,17799351744504470379,2520240845976732892,17418444306344790891,10677791694600742221,3119669816745237355,5452485082865814363,16098991645959887630,4263558001551126961,12802073180120000097,13094697200609078809,3139775922227997594,13384065915045590729,13164924744602106665,13342876430849390259,7753742481551176374,5616926477260339563,7749662852043525957]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_33 : List (List Nat) := [[w2,w3,w231,w13,w32,w17,w51],[w28,w2,w3,w6,w32,w17,w51],[w2,w3,w6,w70,w32,w17,w51],[w2,w3,w6,w70,w32,w17],[w58,w2,w3,w6,w32,w17],[w2,w3,w6,w13,w232,w17,w51],[w2,w3,w6,w13,w109,w17],[w233,w2,w3,w6,w13,w17,w51],[w113,w37,w2,w6,w13,w17,w51],[w189,w113,w2,w3,w13,w17,w51],[w113,w2,w3,w231,w13,w17,w51],[w28,w113,w2,w3,w6,w17,w51],[w113,w2,w3,w6,w70,w17,w51],[w113,w2,w3,w6,w70,w17],[w58,w113,w2,w3,w6,w17],[w113,w37,w2,w6,w17,w51],[w145,w113,w2,w3,w6,w17,w51],[w2,w3,w6,w89,w13,w114,w51],[w2,w3,w6,w234,w13,w17,w51],[w2,w3,w6,w70,w13,w17,w114],[w58,w2,w3,w6,w13,w17,w114],[w2,w3,w6,w13,w144,w114,w51],[w2,w49,w3,w6,w13,w17,w51],[w37,w2,w3,w116,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_33 : LevelN true s19_T 6 s19_d_6_33 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 294 [6729870920772424223,12918027925897881269,16841971370948998834,6115670272049263536,11075993989687850167,4255509859265100715,13387426759706615451,12112320601192030961,4896456349418649499,16504454281883661029,10040411616284559793,5700541846490151723,16841791466892030905,18038288239876879280,7045122924459701581,827000270143485743,12157100753195842433,7726929062843345707,4263619512277514681,17560859550815300459,12951601422752496544,13102531778766523891,4159553004794926003,3526804233358891867,17562272403364568891,1045042186258462029,13020109385754553499,836432627553881588,6115742313330080529,18398575640509422479,7201731226428801204,13569106318494850944,5410597715658989363,17996863211609758539,4254529026189370957,7220663606940923788,8134994004069168795,853422741045792240,1799]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_34 : List (List Nat) := [[w2,w3,w116,w13,w17,w51],[w37,w2,w118,w3,w13,w17,w51],[w2,w118,w3,w13,w17,w51],[w2,w3,w6,w119,w17,w51],[w2,w120,w3,w6,w13,w17,w51],[w2,w120,w3,w6,w17,w51],[w37,w236,w2,w6,w13,w17,w51],[w37,w2,w3,w13,w26,w51],[w37,w2,w3,w231,w13,w17,w51],[w235,w37,w2,w3,w13,w17,w51],[w37,w2,w3,w6,w89,w13,w51],[w28,w37,w2,w3,w6,w13,w51],[w37,w2,w3,w6,w70,w13,w17],[w37,w2,w3,w6,w70,w17],[w58,w37,w2,w3,w6,w13,w17],[w37,w2,w3,w6,w13,w144,w51],[w145,w37,w2,w3,w6,w13,w51],[w2,w3,w184,w13,w26,w51],[w2,w3,w184,w6,w70,w13,w17],[w2,w3,w184,w6,w70,w17],[w33,w3,w6,w13,w17,w51],[w34,w2,w6,w13,w17,w51],[w2,w3,w6,w89,w26,w51],[w2,w3,w6,w13,w17,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_34 : LevelN true s19_T 6 s19_d_6_34 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 448 [13014069987459939243,5135363274915295513,8136236080175994208,9157031097718076919,1035939398208610590,13454141481178042731,13406824300464018163,11207947548349926025,10055301615061801896,17826618671487983403,11592770182797624909,13308904944901057160,1985019495067136696,12686986750372039499,266752378861048307,266758045579133872,7666497659306113295,8210120856806032927,17887025762120872347,14852606156854769229,17995369121274220017,5618726211470452301,16083403567961616246,12983673551381117796,12877684391797896373,5475133939801830580,12818574172438744569,17418148432189646003,12951038471017825869,8879903912023707121,9238216976587362107,1167768574638583579,2742693160929432287,13164507383296188434,2519984524652904881,5617878524462308251,13021799247898172181,12818571318055449268,4900000588273225222,9262138311841981576,11225554056002968475,63332985152932667,641285701334961182,9293663491833049736,2307637420859085023,8680941504170960654,16085540310559169294,4962803328998071698,10644743375759521470,2184773950918343067,13068129671241762843,693]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_35 : List (List Nat) := [[w2,w3,w89,w13,w26,w51],[w2,w3,w70,w13,w17,w26],[w58,w2,w3,w13,w17,w26],[w2,w3,w13,w17,w55],[w2,w3,w6,w186,w13,w17,w51],[w2,w3,w6,w186,w17,w51],[w189,w2,w3,w6,w70,w13,w17],[w2,w3,w186,w13,w17,w51],[w189,w2,w3,w70,w13,w17],[w58,w189,w2,w3,w13,w17],[w268,w3,w6,w13,w17,w51],[w102,w2,w3,w231,w13,w17,w51],[w102,w2,w3,w6,w70,w17],[w285,w2,w3,w6,w13,w17,w51],[w2,w3,w231,w89,w13,w17,w51],[w271,w2,w3,w231,w13,w17,w51],[w235,w2,w3,w89,w13,w17,w51],[w2,w3,w6,w13,w238,w17,w51],[w2,w3,w89,w286,w13,w17,w51],[w2,w3,w6,w89,w27,w51],[w2,w3,w6,w89,w70,w13,w17],[w2,w3,w6,w89,w70,w17,w51],[w2,w3,w6,w89,w70,w17],[w58,w2,w3,w6,w89,w13,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_35 : LevelN true s19_T 6 s19_d_6_35 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 398 [698164457602151344,1109256728217891760,12321878385866021751,13383206827045609275,12948897543776221882,13381801546631137721,14534723051238045897,11193149252240460216,4263270522092025055,6600970471715072827,1953170922516749211,7717862558410677147,4491112335082055019,4295197349453382879,16509635369567646432,292283875540751793,1703168870708628984,324718383663046753,13308901353504924776,13166452589670036152,4900103509094891961,16079906687826543078,2832193267116127092,18132301288580291483,16625258759562866466,3985112505510181056,11297893125363374955,14217289343552940956,11850267219692559131,13230302168772370503,3311635933974022585,12950482927633505274,7722348772277832601,7726852784757910347,3111411986670292555,458042447808869559,17684306761877665461,12889050738010577709,5618945475386448119,8421450282178648919,266803211515328262,681414676340831455,13314236087179834591,10046252834324853945,2098104592451941048,7731296609873904863,6290958193123153119,13136420004147056121,13094432200249439563,12877691027572967625,5619494939253406137,13387432258989907927,441]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_36 : List (List Nat) := [[w272,w2,w3,w6,w89,w17,w51],[w2,w3,w6,w89,w13,w17,w51],[w30,w2,w6,w13,w17,w51],[w58,w2,w3,w6,w17,w27],[w2,w3,w6,w13,w17,w148],[w2,w3,w239,w6,w13,w17,w51],[w28,w271,w2,w3,w6,w51],[w28,w2,w3,w6,w70,w13,w17],[w58,w28,w2,w3,w6,w13,w17],[w58,w28,w2,w3,w6,w17],[w2,w3,w6,w13,w151,w17],[w271,w2,w3,w6,w70,w17,w51],[w271,w2,w3,w6,w70,w17],[w2,w268,w3,w6,w17,w51],[w2,w3,w6,w151,w17],[w2,w3,w6,w13,w240,w17,w51],[w288,w2,w3,w6,w13,w17,w51],[w2,w3,w6,w70,w13,w240,w17],[w2,w3,w6,w70,w13,w17,w289],[w288,w2,w3,w6,w70,w13,w17],[w2,w3,w6,w70,w13,w17],[w2,w3,w6,w70,w379,w17],[w2,w3,w6,w70,w17],[w2,w3,w6,w290,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_36 : LevelN true s19_T 6 s19_d_6_36 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 411 [5750916229459370207,4251428659777701894,16157679178341756400,700794359869278640,5425600636916364511,5473929627369970587,598408887214771355,13453294139216968619,8421620506879564601,12889085915112782271,6033024260318637662,13054575569742942213,11196144116921240406,11169354645426905372,11169097753747420383,3313933403476983963,6587442010320050956,1006749034490289947,5047965398126136134,11247825775890230043,17999121558671831475,5616808716576734477,16527135257290054598,12818717445809985970,10023723160075720905,12877586697364485931,13374349054133319350,17992026605333901545,2339493129791199053,4928213744240521371,16814637202745635510,3107081214761836112,15050852322923112222,15184602023354305436,7795156234541949013,16113264698453609333,17972629805857754452,9574436445825117229,18179825866342252484,11190155950782368587,13579724085025496907,13165628461590461268,1034512596055680693,13651782160362474651,7740369332153726132,13020155797038084585,12747818703391208116,7718689404309166934,2173864553113938841,7331230031968673355,122361674936399771]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_37 : List (List Nat) := [[w3,w6,w13,w17,w267,w51],[w2,w3,w6,w13,w17,w241,w51],[w2,w3,w13,w17,w131,w51],[w291,w2,w3,w13,w17,w51],[w2,w3,w6,w17,w211,w51],[w99,w2,w3,w6,w13,w17,w51],[w99,w2,w3,w6,w17,w51],[w2,w3,w242,w6,w13,w17,w51],[w2,w3,w6,w292,w13,w17,w51],[w2,w265,w6,w1,w17,w51],[w37,w2,w265,w6,w17,w51],[w2,w265,w6,w32,w17,w51],[w2,w380,w265,w6,w17,w51],[w381,w2,w265,w6,w17,w51],[w2,w265,w184,w6,w17,w51],[w102,w2,w265,w6,w17,w51],[w9,w22,w37,w2,w6,w17,w51],[w47,w2,w3,w6,w17,w51],[w9,w268,w3,w6,w17,w51],[w2,w3,w348,w6,w17,w24,w51],[w247,w2,w3,w348,w6,w17,w51],[w145,w2,w3,w348,w6,w17,w51],[w382,w125,w2,w6,w17,w51],[w2,w360,w3,w6,w24,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_37 : LevelN true s19_T 6 s19_d_6_37 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 485 [6197053535181306747,16081042992042282582,10595644527080552720,949683056010660763,13382926042011495253,13380956953887863011,388545855416587778,1612589738958875494,17560990061286872945,5817133021822004525,13382649176395385630,4408450877286025400,795910518301843285,17922172266711762026,17429176129315096077,7268588031997988141,1005881978003590749,3106236594363872046,12257486160778833395,13449061004068821780,5862307587967525193,11212577996747849732,13447760192646893793,794801429013037184,13382922250723832289,13094697182055477255,11212575351611065429,12745224696974606513,11212573306639594416,2449995948805652657,2340529305751183371,12754723263394955330,12734407334551360789,154630209974305721,2703531056417553166,12252184230125175730,3144643568479091126,14114363634350787467,12948125026373619185,4268136579702243343,9703905567204475460,1923038188114393115,1491161290389905665,9288428235774820609,7018542204792]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_38 : List (List Nat) := [[w230,w125,w2,w3,w6,w17,w51],[w52,w125,w2,w3,w17,w51],[w125,w2,w3,w6,w144,w114,w51],[w383,w2,w3,w6,w17,w51],[w125,w2,w49,w3,w6,w17,w51],[w37,w125,w2,w3,w116,w17,w51],[w125,w2,w3,w116,w17,w51],[w37,w236,w125,w2,w6,w17,w51],[w37,w125,w2,w3,w26,w51],[w235,w37,w125,w2,w3,w17,w51],[w37,w125,w2,w3,w6,w144,w51],[w145,w37,w125,w2,w3,w6,w51],[w34,w125,w2,w6,w17,w51],[w125,w2,w3,w6,w17,w55],[w125,w2,w378,w3,w17,w51],[w125,w2,w3,w17,w55],[w2,w3,w6,w17,w322,w51],[w125,w2,w3,w6,w17,w241,w51],[w125,w2,w3,w17,w131,w51],[w125,w2,w3,w242,w6,w17,w51],[w2,w384,w6,w1,w17,w51],[w22,w2,w384,w6,w17,w51],[w2,w3,w6,w385,w17,w51],[w2,w384,w6,w385,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_38 : LevelN true s19_T 6 s19_d_6_38 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 415 [2179988682237682614,17827584818276244309,14456918440286124109,10028294307128322177,17471322644835675019,8077969318313160918,8623036599411084135,5434531274797892011,1216084556616152243,16073364666567233566,6246502049949353824,9574504944405001904,2356421695956434874,13020619148266416896,6249502115477146394,13295108470885559147,17777233117654504113,13455267726682874957,6246610359770210054,73260873692505451,5617415263275246688,7712056705897903588,9574421974326400688,6155131330350497368,13445582408701138004,13297755771605617568,10811844231622604936,3110675313600214379,7675505372743090661,7040827397061831510,7089417057831922537,1970081235659400292,4675470079722013979,3072892124990173732,12745771972092355227,3110750909595032361,811223164532792203,2482082293696309940,22994845567373495]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_39 : List (List Nat) := [[w386,w2,w384,w6,w17,w51],[w2,w3,w286,w1,w17,w51],[w22,w2,w3,w286,w17,w51],[w323,w2,w3,w6,w17,w51],[w2,w3,w6,w286,w114,w51],[w37,w2,w3,w6,w286,w51],[w2,w3,w6,w204,w286,w17],[w2,w3,w6,w204,w17],[w324,w2,w3,w6,w286,w17],[w2,w3,w286,w385,w17,w51],[w323,w2,w3,w286,w17,w51],[w2,w3,w286,w114,w51],[w37,w2,w3,w286,w51],[w2,w3,w204,w286,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_39 : LevelN true s19_T 6 s19_d_6_39 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 415 [6278704946661604548,2860315775801301787,12870059179689855412,2854045910074802729,11189109386271372658,2861222942503760098,13512170171394663116,2370065662512350131,2356148658480056442,16287410851996903858,12804218358452877986,8918450750807585315,9852754139963189031,4299295765348725730,13338319721883704091,5428162854772887985,13374445944300613861,16264971824376664291,16814630889076144304,12804264484045936048,12804264469342564580,5425460129930784996,16551490790168079131,13381234311860434612,13322126757132448697,3004431653373850663,6464673696315466395,5166671460491178421,13050054406290072219,14433460535383215143,153650213580585787,2370896852076396770,2006439364810382107,8222195385029156635,16337971337231236039,16081828572787915520,2169600659213630596,6581365834350548315,16508889280145611605,5618453512803955634,5900207564231752664,1893169476021]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_40 : List (List Nat) := [[w324,w2,w3,w286,w17],[w2,w325,w3,w6,w17,w51],[w22,w37,w15,w2,w6,w51],[w18,w2,w3,w6,w17,w24,w51],[w387,w2,w3,w6,w17,w51],[w2,w3,w6,w1,w144,w24,w51],[w2,w243,w3,w6,w17,w24,w51],[w2,w3,w244,w6,w24,w51],[w2,w3,w245,w6,w17,w51],[w22,w230,w2,w6,w17,w51],[w22,w2,w3,w6,w144,w24,w51],[w2,w3,w6,w388,w17,w51],[w102,w230,w2,w3,w6,w51],[w230,w2,w3,w6,w144,w51],[w102,w2,w3,w389,w6,w51],[w2,w3,w337,w6,w17,w51],[w2,w3,w6,w24,w131,w51],[w2,w3,w6,w17,w390,w51],[w2,w391,w6,w1,w17,w51],[w22,w2,w391,w6,w17,w51],[w2,w3,w6,w392,w17,w51],[w393,w2,w3,w6,w17,w51],[w2,w394,w391,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_40 : LevelN true s19_T 6 s19_d_6_40 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 482 [12805956617610034715,12950586384898438577,7233992783232364977,2371723700374127227,13310585200031965412,4289688875479218978,5414025891741781490,2360698594218617419,9761633084469731131,12734407845814833016,12878246212184340921,1581243658256626608,2734130134684035188,7041110254136292418,11581697434296716790,10055178302716938907,799756143645166379,12874748220433500962,12736399350578133424,5618160448197150647,11212744442731277113,13382617312049928971,1018579569151215785,13143904447798739488,13022307257859682855,5438976482141059252,14448625902123540254,9809515271925822064,809274209718254347,3137754583947192458,5420449365678846437,14174155639117616351,13081713922980046000,10028279549153417816,12144971843721988280,5063747341101828938,6578396214723654667,16193172125325216603,13093570170529391680,12734677472838204068,8136228513552351555,11865369529401128840,12144690438027142299,12365542808231840555,17361870057856801691,12808730749592289732,13767259698306490544,1202954509382694324,1]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_41 : List (List Nat) := [[w2,w391,w6,w392,w17,w51],[w393,w2,w391,w6,w17,w51],[w395,w2,w391,w6,w17,w51],[w396,w2,w3,w6,w17,w51],[w37,w2,w3,w6,w397,w51],[w327,w2,w3,w6,w17,w51],[w398,w22,w37,w2,w6,w51],[w2,w3,w399,w231,w6,w17,w51],[w235,w2,w3,w399,w6,w17,w51],[w328,w2,w3,w6,w17,w51],[w328,w2,w6,w17,w51],[w236,w2,w3,w6,w400,w17,w51],[w2,w3,w231,w6,w400,w17,w51],[w2,w3,w6,w401,w17,w51],[w18,w138,w2,w3,w6,w17,w51],[w145,w138,w2,w3,w6,w1,w51],[w138,w2,w243,w3,w6,w17,w51],[w22,w138,w2,w3,w6,w26,w51],[w145,w22,w138,w2,w3,w6,w51],[w138,w2,w3,w6,w55],[w138,w2,w3,w6,w131,w51],[w2,w237,w6,w1,w17,w51],[w22,w2,w237,w6,w17,w51],[w37,w2,w237,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_41 : LevelN true s19_T 6 s19_d_6_41 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 464 [796024064290601739,6582937917684653086,2355578050892706891,12950862370987881096,850125626008521402,13093286314424459444,7368188885944308917,12877630174512396724,12950586384895359160,13962198723951578048,13419499506952569787,11846228320448722099,9701950872020032315,881522639477877608,12737750806790290380,2498385139958631923,5413903847671806779,2333439772302630219,534568720070735622,3132402694214402052,804369859007449995,3004098726296859362,2162766531878060046,7587987029571411970,3652454661287370651,10023721179154195243,11140385215725540651,13308901645500985831,9765628598525915832,17707914489916754417,12747513572060002637,12689738232300154881,17633093073431632721,13066270268944264153,5973783799582643380,9587630719109449042,7595790540934382008,13022071339095463012,11188080346235375796,4014031838907744489,4868970200548653358,12325020141987841024,10714250656864254731,13020808892329015441,823]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_42 : List (List Nat) := [[w2,w3,w6,w402,w17,w51],[w2,w237,w6,w402,w17,w51],[w403,w2,w237,w6,w17,w51],[w404,w2,w237,w6,w17,w51],[w2,w237,w184,w6,w17,w51],[w102,w2,w237,w6,w17,w51],[w405,w2,w3,w6,w17,w51],[w37,w2,w3,w6,w379,w17,w51],[w2,w3,w231,w6,w379,w17],[w2,w3,w6,w406,w379,w17,w51],[w2,w329,w3,w6,w17,w51],[w22,w37,w407,w2,w6,w17,w51],[w2,w330,w3,w6,w17,w51],[w2,w3,w6,w408,w17,w51],[w407,w2,w3,w6,w354,w17,w51],[w2,w409,w3,w6,w17,w51],[w407,w2,w3,w356,w6,w17,w51],[w2,w3,w331,w1,w17,w51],[w22,w2,w3,w331,w17,w51],[w410,w2,w3,w6,w17,w51],[w37,w2,w3,w6,w331,w17,w51],[w18,w247,w2,w3,w6,w17,w51],[w247,w2,w243,w3,w6,w17,w51],[w22,w37,w247,w2,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_42 : LevelN true s19_T 6 s19_d_6_42 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 456 [11077055807900662027,10059787210193340537,796744282165283627,13333833909320716473,4664819003868000946,12877960347640719627,16792683941167959600,12733000731675168944,12746043650968629434,5445055681417884340,4766133006768585022,13022075518676865088,12746509328084940724,13021235879724974151,5405641314856514743,5072194797683035003,13308901645627992475,7753803937816294072,6104757597286201783,12877676690955155129,4733763371528271285,13153637147560397643,4904033967841856616,13164787764169246842,5617315531134918550,8699145342378357129,5442683320405657483,4950768925101635242,13372559014827176634,10045472486683095521,13007663160300253622,12877836914642706868,12804367832954615992,795905713426184370,13310585194594732106,12876425426992476594,13166760159061187256,7726817052097946294,10606222498965404011,12203421508748310954,13310585200031968043,8482416698276418994,10028240986772397852,17356620843814497163,13013984808838859626,2360353831937947826]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_43 : List (List Nat) := [[w247,w2,w49,w3,w6,w17,w51],[w247,w2,w3,w6,w116,w17,w51],[w247,w2,w3,w6,w137,w17,w51],[w247,w2,w3,w6,w354,w17,w51],[w247,w2,w268,w3,w6,w17,w51],[w247,w2,w3,w356,w6,w17,w51],[w2,w3,w6,w1,w109,w17],[w18,w2,w3,w6,w144,w17,w51],[w145,w18,w2,w3,w6,w17,w51],[w2,w243,w6,w1,w17,w51],[w350,w22,w2,w6,w17,w51],[w34,w2,w6,w1,w17,w51],[w2,w3,w6,w1,w17,w55],[w2,w356,w6,w1,w17,w51],[w2,w3,w6,w249,w17,w51],[w2,w3,w6,w1,w17,w411],[w2,w250,w3,w6,w17,w51],[w2,w3,w6,w1,w17,w267,w51],[w2,w6,w1,w17,w241,w51],[w2,w3,w1,w17,w131,w51],[w2,w3,w6,w17,w412,w51],[w2,w413,w3,w6,w1,w17,w51],[w22,w37,w2,w243,w6,w17,w51],[w2,w243,w6,w32,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_43 : LevelN true s19_T 6 s19_d_6_43 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 358 [5381644303752935607,13021510391068930739,12879190885206297441,3137727095932395704,13092730144454664075,11173037830338841378,13022073357665409465,13352600836022679988,16620238774323387057,7683487373285473041,4260988172132039441,2927800022067294753,9331776333079583400,6537460479455507634,10441236657749013915,804905368840313662,1020763125959498162,1304666334644860695,3131206191990450730,11147987259367328651,13382595523949206286,2738715422977341842,16333326258248726962,12877836927106763424,818383528380250296,10429093047795030810,16399689227091482163,10860064001838782384,3141166708083632553,12342594787469765531,10054453893166373305,1419673698953628571,4268190756388343355,3820786911]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_44 : List (List Nat) := [[w2,w332,w243,w3,w6,w17,w51],[w251,w2,w243,w3,w6,w17,w51],[w2,w252,w243,w3,w6,w17,w51],[w37,w2,w243,w6,w17,w51],[w2,w243,w3,w6,w144,w17,w51],[w145,w2,w243,w3,w6,w17,w51],[w22,w37,w351,w2,w6,w17,w51],[w2,w253,w3,w6,w17,w51],[w22,w37,w2,w6,w334,w51],[w22,w34,w2,w6,w17,w51],[w22,w37,w2,w244,w6,w51],[w2,w3,w254,w6,w17,w51],[w22,w37,w2,w49,w6,w17,w51],[w22,w2,w49,w6,w17,w51],[w22,w37,w353,w2,w6,w17,w51],[w22,w37,w2,w6,w116,w17,w51],[w22,w37,w2,w116,w17,w51],[w22,w2,w6,w116,w17,w51],[w22,w37,w2,w118,w17,w51],[w22,w37,w2,w6,w26,w51],[w102,w22,w37,w2,w6,w51],[w22,w37,w2,w6,w144,w51],[w145,w22,w37,w2,w6,w51],[w22,w33,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_44 : LevelN true s19_T 6 s19_d_6_44 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 414 [8336835475722336379,134861238109639903,13691469577533503501,11880262083022573048,4201278163662146034,15987002510621489979,13294807380074487722,11880313632874280116,16085577816146311094,9347330658413803684,11880268557829070619,7366519730342013958,12805834229458871487,7225649630001029025,9828591115118015559,13593235089786806587,2493060408077586608,1419956079950828465,12838251950575926091,11734777488110133523,2815277090860699178,7531753788701096823,9286470309973288006,8010300583810548162,911098362748339133,15194339183475445232,5619047210208172845,13033148276262887402,11178157115530600193,4201280159168573730,13898691336217502219,3324002991995558945,1921261459174175131,1306538786545094130,2394657281289601250,4277292255192763182,12770838808846643425,12284995784121048979,5413911385355657410,11880363936536911691,13033191984334059445,16110429034217344544,3717786928688305332,14313811291864808921,2036768263251107376,12782814897692]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_45 : List (List Nat) := [[w22,w2,w3,w6,w17,w55],[w2,w3,w6,w17,w326,w51],[w22,w2,w3,w6,w17,w267,w51],[w22,w2,w3,w17,w131,w51],[w22,w2,w413,w3,w6,w17,w51],[w22,w2,w242,w6,w17,w51],[w2,w3,w6,w126,w17,w51],[w2,w414,w3,w6,w17,w51],[w2,w3,w6,w114,w131,w51],[w2,w3,w6,w17,w415,w51],[w105,w37,w2,w3,w6,w17,w51],[w2,w260,w49,w3,w6,w17,w51],[w105,w2,w49,w3,w6,w17,w51],[w105,w2,w3,w6,w17,w51],[w2,w261,w49,w3,w6,w17,w51],[w236,w2,w49,w6,w17,w51],[w2,w49,w3,w6,w26,w51],[w102,w2,w49,w3,w6,w51],[w2,w49,w3,w231,w6,w17,w51],[w235,w2,w49,w3,w6,w17,w51],[w2,w49,w3,w6,w144,w51],[w145,w2,w49,w3,w6,w51],[w37,w2,w3,w6,w262,w17,w51],[w37,w416,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_45 : LevelN true s19_T 6 s19_d_6_45 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 499 [1975791156565064555,13342462216191548296,13360890888267548339,8893364294218682006,13166190202247007737,13166176382778216086,5618393966552254646,13165068125423950714,16111542672625989526,11143230248444306324,13377062674528056939,10426739698533243776,16583035520794859961,9547880398235021857,13093335725433553508,153888440763069106,7531787161317280178,11034345899886873387,8617919519647915835,5421009363966577578,11909005432955882291,10054482678727752105,7207880059879195320,16118978940621060619,2024089217419293489,4836285949351425558,13383087807218359099,13205813845964732848,5989211062660544690,3593762120566258491,1953313685033056438,16119230806924008491,1953431038837502387,1956266450041371562,847767763068942094,17420206009500076046,536597816974305869,16072907746633375739,3593721987392764596,16079647855864561442,13033140373289025444,12876755283675472651,7722383822703098664,8300488014374483167,8252846807413895095,13033180620451483127,13814769101982250864,12905965240334687089,1010670109031071969,1953240564245246088,4746543841343740699,11655815295107337124,1920]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_46 : List (List Nat) := [[w416,w2,w3,w6,w17,w51],[w34,w2,w6,w116,w17,w51],[w2,w3,w6,w417,w116,w17,w51],[w37,w2,w3,w132,w6,w17,w51],[w2,w3,w132,w6,w17,w51],[w2,w3,w6,w418,w17,w51],[w37,w2,w3,w6,w55],[w2,w3,w6,w123,w17,w51],[w37,w2,w3,w6,w263,w17,w51],[w37,w2,w419,w3,w6,w17,w51],[w37,w2,w339,w6,w17,w51],[w37,w2,w3,w6,w131,w51],[w236,w2,w3,w6,w137,w17,w51],[w236,w2,w268,w3,w6,w17,w51],[w102,w2,w3,w6,w137,w51],[w2,w3,w6,w137,w194,w17,w51],[w420,w2,w3,w6,w137,w17,w51],[w420,w2,w3,w6,w17,w51],[w2,w3,w6,w137,w26,w51],[w2,w3,w6,w309,w137,w17,w51],[w310,w2,w3,w6,w137,w17,w51],[w2,w421,w184,w6,w17,w51],[w3,w6,w422,w17,w51],[w2,w6,w423,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_46 : LevelN true s19_T 6 s19_d_6_46 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 449 [8595683573408439195,13453018140320958580,1205473464853051834,3326665454712893922,10037199211842548360,16076858584278510363,4746570499040069953,2025527334844620571,8685020658655718251,13310028826382677215,12219749328093602488,3114383363756947881,13381565704632503179,2025277444826623217,16844902939027945755,17897550150610402048,5616808196188112973,12806282733261900603,2036091360383409649,9563984363688578548,12072875931488242570,17429408539342977672,5424011195262417741,8794218816402387130,13270850445441191416,11143233383404812729,13033192176391259320,4292038055800649598,13033200780365694175,1988182768545868196,3098583056701229326,6982605492371272371,12818971126247107464,16114075350400639409,7395486163791884740,10028236845244358842,8236504284725455755,1324535134944626193,12745294385785110542,3192473456449048054,10542355744835090610,2859981631138175787,2188997999356600850,11412652184447128985,6454192759432720871,2196039310566650089,31923755]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_47 : List (List Nat) := [[w222,w2,w3,w6,w51],[w2,w31,w3,w6,w17,w51],[w34,w2,w31,w6,w17,w51],[w2,w31,w6,w17,w51],[w29,w34,w2,w6,w17,w51],[w350,w34,w2,w6,w17,w51],[w2,w3,w6,w17,w55,w131],[w102,w2,w223,w3,w6,w51],[w102,w222,w2,w3,w6,w51],[w424,w2,w3,w6,w17,w51],[w102,w2,w425,w6,w17,w51],[w102,w2,w3,w6,w263,w17,w51],[w2,w3,w231,w6,w17,w131],[w426,w2,w3,w6,w17,w51],[w427,w2,w3,w6,w17,w51],[w2,w313,w3,w6,w17,w51],[w428,w2,w3,w6,w17,w51],[w429,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_47 : LevelN true s19_T 6 s19_d_6_47 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 455 [2198338398258589888,1955933407848110923,2190070695607789074,3098313357990731,9802095713064181515,9262395605510721184,2162259652857344698,10711389476020027,136146891536461835,4277379455160213278,611684374414037168,16068926487674532488,7804157741942834740,13241954249510613472,10110004685971594755,9809167303587389499,12732890967354422450,27951716066702512,801083628616133387,12831322397285663967,12862549577397116970,16522393756882744244,3110609771189025170,1957801090750491419,14073169401092292620,14377854034844018193,13958655774456705136,13436386869118118576,10028236844798948384,291365855588723595,2715919075587961410,873713858848731685,13023623831341810779,12878407465189030228,13310585179251782321,8684988972645005913,4676314578199218987,4072282633079622459,2997630484618119979,11988883770046768793,10028205238881905169,11651294604515052395,12877630149877173003,12978841248236484792,7531892737937457331,1988824168087128875,27]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_48 : List (List Nat) := [[w2,w3,w6,w315,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6_48 : LevelN true s19_T 6 s19_d_6_48 := levelStep_fast (nl := 1117) (nx := s19_x_5) (decHints s19_P 32 [2169361047826521877,9735487286854294042,196109657238058360]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s19_d_6 : List (List Nat) := (((((s19_d_6_0 ++ (s19_d_6_1 ++ s19_d_6_2)) ++ (s19_d_6_3 ++ (s19_d_6_4 ++ s19_d_6_5))) ++ ((s19_d_6_6 ++ (s19_d_6_7 ++ s19_d_6_8)) ++ (s19_d_6_9 ++ (s19_d_6_10 ++ s19_d_6_11)))) ++ (((s19_d_6_12 ++ (s19_d_6_13 ++ s19_d_6_14)) ++ (s19_d_6_15 ++ (s19_d_6_16 ++ s19_d_6_17))) ++ ((s19_d_6_18 ++ (s19_d_6_19 ++ s19_d_6_20)) ++ (s19_d_6_21 ++ (s19_d_6_22 ++ s19_d_6_23))))) ++ ((((s19_d_6_24 ++ (s19_d_6_25 ++ s19_d_6_26)) ++ (s19_d_6_27 ++ (s19_d_6_28 ++ s19_d_6_29))) ++ ((s19_d_6_30 ++ (s19_d_6_31 ++ s19_d_6_32)) ++ (s19_d_6_33 ++ (s19_d_6_34 ++ s19_d_6_35)))) ++ (((s19_d_6_36 ++ (s19_d_6_37 ++ s19_d_6_38)) ++ (s19_d_6_39 ++ (s19_d_6_40 ++ s19_d_6_41))) ++ ((s19_d_6_42 ++ (s19_d_6_43 ++ s19_d_6_44)) ++ ((s19_d_6_45 ++ s19_d_6_46) ++ (s19_d_6_47 ++ s19_d_6_48))))))
set_option maxRecDepth 16384 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19_l_6_0 (LevelN_append s19_l_6_1 s19_l_6_2)) (LevelN_append s19_l_6_3 (LevelN_append s19_l_6_4 s19_l_6_5))) (LevelN_append (LevelN_append s19_l_6_6 (LevelN_append s19_l_6_7 s19_l_6_8)) (LevelN_append s19_l_6_9 (LevelN_append s19_l_6_10 s19_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append s19_l_6_12 (LevelN_append s19_l_6_13 s19_l_6_14)) (LevelN_append s19_l_6_15 (LevelN_append s19_l_6_16 s19_l_6_17))) (LevelN_append (LevelN_append s19_l_6_18 (LevelN_append s19_l_6_19 s19_l_6_20)) (LevelN_append s19_l_6_21 (LevelN_append s19_l_6_22 s19_l_6_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19_l_6_24 (LevelN_append s19_l_6_25 s19_l_6_26)) (LevelN_append s19_l_6_27 (LevelN_append s19_l_6_28 s19_l_6_29))) (LevelN_append (LevelN_append s19_l_6_30 (LevelN_append s19_l_6_31 s19_l_6_32)) (LevelN_append s19_l_6_33 (LevelN_append s19_l_6_34 s19_l_6_35)))) (LevelN_append (LevelN_append (LevelN_append s19_l_6_36 (LevelN_append s19_l_6_37 s19_l_6_38)) (LevelN_append s19_l_6_39 (LevelN_append s19_l_6_40 s19_l_6_41))) (LevelN_append (LevelN_append s19_l_6_42 (LevelN_append s19_l_6_43 s19_l_6_44)) (LevelN_append (LevelN_append s19_l_6_45 s19_l_6_46) (LevelN_append s19_l_6_47 s19_l_6_48))))))
def s19_x_6 := toC16 s19_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_6 : 974 = s19_d_6.length := by decide +kernel
def s19_d_7_0 : List (List Nat) := [[w2,w3,w8,w6,w13,w17,w51],[w3,w8,w6,w13,w17,w51],[w9,w3,w8,w6,w17,w51],[w125,w2,w3,w8,w6,w17,w51],[w2,w3,w8,w6,w17,w24,w51],[w138,w2,w3,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_0 : LevelN true s19_T 7 s19_d_7_0 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 497 [15281860206375212260,12881498965073468740,12311346845030800058,17294599990948182699,13479102501646349620,838455059533250809,17295317243929439387,7724507547731562305,16209018169116083708,13911136783475900921,3215925212513455890,1526504369062756155,1521983767009242156,17370932156024237100,14568126049569453603,5707180440375344034,5709504690189705720,4547033888889026041,17811520007169840053,13717918232737692613,17565106512839832515,14141659802900251747,17427835784144195138,5886765189294834132,1419678510300093275,13096291092825954294,6131001334965856245,3391678991962561371,13885066501107609881,3716050390591037794,3319685175235911241,9157613894352977680,4594216979553881887,390523861193269080,2181099338080339217,8213088958919078466,724527628623101868,17349373587493945530,587428487908913058,17830499316379199368,1004793438849944374,4919884630232943396,2450568023632984405,9738894052218774799,2442238772106101418,12860910424631136834,5257868518121745959,4560874805125411451,369863280635130298]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_1 : List (List Nat) := [[w247,w2,w3,w8,w6,w17,w51],[w2,w8,w6,w1,w17,w51],[w22,w2,w8,w6,w17,w51],[w2,w8,w6,w17,w114,w51],[w37,w2,w8,w6,w17,w51],[w236,w2,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_1 : LevelN true s19_T 7 s19_d_7_1 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 488 [4225312777832145731,13378658536254573482,17528911229695529365,7562486000493216880,10328714039310676739,12876795964894066359,7276322824401947448,4664269823815733163,13454257026661217521,13135889543363508919,12469131742369217200,827267581124482059,11583151811937616095,16076358844952523022,3823748545433876928,16087289922137164574,17403875161224903872,211867181774785585,1055050878134907309,5900832272348332785,14136796004432458211,14734595541760595196,5693377583137591091,13371041165200005872,1007628598161487792,1346313221046219725,16909032221660361083,4765336312547373056,3675184544855887362,2356192803637038576,298406497471422687,17526760478847476750,1004948070334597946,12444356946379792510,136042574567371278,431185440646493221,4778003503153884303,14047365507306168448,1584579921084873071,17297945033839026410,847367202293489460,1004970893340847040,17469196807135234895,17730434311200472845,840751709537677069,4508044892948070987,17937893460131633907,3714119716501119811,1023740112044067637,1294040792523148853,12029646036937692507,12732159591115251467,12937491027537801399,404662041783]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_2 : List (List Nat) := [[w2,w3,w63,w8,w6,w17,w51],[w2,w3,w63,w6,w17,w51],[w2,w3,w8,w6,w32,w17,w51],[w2,w3,w6,w32,w17,w51],[w56,w2,w3,w8,w6,w17,w51],[w56,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_2 : LevelN true s19_T 7 s19_d_7_2 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 455 [1891874795090414865,4704601421661684977,13897842440481622554,6850503757113789972,2386289609189473042,3717160600285916929,18083748105196343481,17347595254737341452,2159113994267224859,12008362482698490336,13894421448114202182,5063917480602824896,16081812098814076582,7387742108979213552,7113025943239011319,3175812556562262878,12880489208019106577,8866315741538859696,2157517839098653707,13237783623557122928,12903339855927359408,147453352974078128,12795624512921602848,2168968866155248336,18065585962913247099,17492174668853068118,11172041653203546550,12797851016704925660,2159365553567528889,11209773875809345393,12878527712905354635,1892703375300474327,12341201213405705386,9201495281687620,2144237525050930066,12391640868367089905,17346378605009820843,12672054089140514564,1441679495229472200,2157962065512209163,10085740360830672881,2157804016828162527,5313244196309700450,10528839484388809387,3177845593038166852,2440820949144958875,17922559266995805051,13955484255693554205,18064095446127581981,10352404429584444182,10164058939914837015,1851502942190575041,2377374897561776539,4062048783]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_3 : List (List Nat) := [[w75,w2,w3,w8,w6,w17,w51],[w75,w2,w3,w6,w17,w51],[w2,w3,w48,w8,w6,w17,w51],[w2,w3,w48,w6,w17,w51],[w2,w3,w8,w6,w17,w157,w51],[w25,w2,w3,w8,w6,w17,w51],[w38,w2,w3,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_3 : LevelN true s19_T 7 s19_d_7_3 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 447 [1351275132879028929,3593750517812170785,1203271489400385808,17369000993937731851,3593603171601840937,822869053711523313,7451320200615832678,2157987732319341342,14390098182503600435,17501338217142005952,2442839847852535565,9198024077422420482,2639852808846842109,16203685547963260964,2860484124808777251,10608547859078705792,17441170257442488239,17740206128561804061,8008098443773549467,6120575819787472430,2169343530168157936,10317223892678559655,16102184930916116345,8698574305674295601,9040673721411371,3976796990220994,2233980991002381228,2157418563323869902,2918423946616048386,17568736436544386830,12683155867071171499,5378585690357338119,1667081747315296928,17437973573867147387,17852004138302251760,13596665245683710960,2861685148451860727,13021234443923273856,12404237872504108983,2455266581448499884,2315417685202101033,801688849283686190,10384720963268649138,13772203885218742027,12732157316395036860,306771588537168305]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_4 : List (List Nat) := [[w38,w2,w3,w6,w17,w51],[w2,w3,w40,w8,w6,w17,w51],[w2,w3,w40,w8,w6,w17],[w2,w3,w40,w6,w17,w51],[w2,w3,w40,w6,w17],[w42,w2,w3,w8,w6,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_4 : LevelN true s19_T 7 s19_d_7_4 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 391 [8449280075743341687,13220518516111603214,17297803965708377586,2169463718256177217,17830843512482099938,3682588186958161899,10764433491048325979,3788833113789147443,12951523442528482139,17020207121946775356,10491207760554964275,4764231982692668048,16090036982787420639,4148722539545112897,3862350827604890515,9511425753482327342,4125824565625829109,15270000692477975020,13326355616718778553,11002544230658783699,11259526401321050047,17515025664626958203,8872968610518261643,6480878564889639359,3709809535523872635,6177312183086161461,3653232022411064667,5435339196669801530,4746560235185817059,13270844450195694271,3328920017272222578,8789288330202362667,2256373039919504693,1521646277686414173,5448574705226399427,2157981575300184531,12993411913882479413,4168604699540190388,13352947451059985342,8888950033519470581,1004553379531414323,16116959075235849181,17735702088592571649,13766126902878892573,5899569392962369466,2071272950]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_5 : List (List Nat) := [[w270,w2,w3,w8,w6,w17,w51],[w270,w2,w3,w6,w17,w51],[w2,w3,w8,w184,w6,w17,w51],[w2,w3,w8,w6,w17,w26,w51],[w189,w2,w3,w8,w6,w17,w51],[w102,w2,w3,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_5 : LevelN true s19_T 7 s19_d_7_5 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 423 [10997676710529568995,3329764560454455441,806341194026277727,14335166529167831219,16369239991278861067,3140449243436364469,3975414823599126030,6581360920872211243,16479765375663334581,11897934269527514673,3027000746478738930,14047336550906065450,13142202073055629842,3337694160631226144,16090089851308806374,2388229079262409809,9016208656812290962,16158987896101253154,563759378574522320,17297095406670359471,13382107127628155717,16135262124370298729,13294775639516053601,1966749036685782784,2387272715573023199,1482581692828881166,17373375826254765552,799416052551341597,16102090440807178719,2378491262456178785,207448025611698721,8685017156932055297,8439167035190952415,10817070302891830043,2355138547661054530,12858466119667099562,2491397837104225783,12826852687273995808,14623436801568832295,9779401362209712050,1969513348935938574,36431172672379]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_6 : List (List Nat) := [[w2,w3,w8,w231,w6,w17,w51],[w235,w2,w3,w8,w6,w17,w51],[w2,w3,w8,w6,w144,w17,w51],[w145,w2,w3,w8,w6,w17,w51],[w2,w8,w6,w13,w17,w51],[w8,w6,w13,w17,w51],[w9,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_6 : LevelN true s19_T 7 s19_d_7_6 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 485 [5278640517303982899,11792028257028796761,3544673289939279763,17945549916967859147,10480403619346642461,4114965470487056614,2956910267125173035,4155191421891583545,3139777100875198943,2159109579737860971,6561244555536198455,12923982204240614115,13122994187051187002,3114550627499993529,16382738892789953419,5279469868281083122,4195801482011554393,17452391087612567033,13164552844142064490,16109577599233170935,9777569424056235633,10055192933203145230,16397856489935593363,10889127319541732497,9345164633187169593,3572057718221904777,1033082632229938067,3459673325554316723,18091486829285969667,4908344048251302429,10631744420970729911,5508429415190905059,16489681481107971572,16072858615885012464,13452676356846255985,15760971370523532794,396843647838956218,6582987350398737904,12817346729189343711,16116164206087484762,9358294000628272001,3782842498402082653,17334881999939233260,17551054590528536444,11727724884998965533,17839285241558372831,16116445699253438749,10511341185786956689,17339385836860280397,12463535621526198813,9654538731201182780,14770858860140689823,14902372678187826236,4805867760986747843,12817045656571225332,39157971441128949,17705262783196148191,12816963936900725533,1507822715755357]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_7 : List (List Nat) := [[w125,w2,w8,w6,w17,w51],[w2,w8,w6,w17,w24,w51],[w138,w2,w8,w6,w17,w51],[w247,w2,w8,w6,w17,w51],[w2,w63,w8,w6,w17,w51],[w2,w8,w6,w32,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_7 : LevelN true s19_T 7 s19_d_7_7 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 428 [12514273169676639732,16941962416922243569,3870034303617007872,5508429071568360753,13970073320257614222,17671031954570600209,96196132112911389,13092215998161530896,7948134121122579541,16072866655969215552,2159689186928359105,11592444526695674012,16094558556853194992,2157466242697419969,6176042558447345900,12923956909139382500,364545322766325045,4613602604880092970,4910125717118472718,15122892111563616735,16212099369210345392,15122906521158939936,13093473874846024276,3720891682151682645,13093536099317996377,3334270890643142037,17358060320330740803,16108564392389340445,11228000540008774097,15933154985124410165,12597095105467880249,1462295438050709983,16075631788707225114,16074668541554258065,15122820831743365313,16275847553702670544,17501514944449748464,2158598470353416497,17861802794363514974,5885674722093403677,2160568795686704059,16275743100316540878,16275989390736613137,3395135715238944255,13110505521150161375,16075583336866511803,18136482894504204529,16342421616073617181,13092491517610343088,8892072630064315066,16077281911801102815,16275936614261317547,17347568757641190908,8934893115761491741,1165851773681498891,12324997779121430283,207072656663379311,13115290991733897140,794797422427371450,6485992223706448607,3313526583456367327,13691751537888379856,15740407]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_8 : List (List Nat) := [[w56,w2,w8,w6,w17,w51],[w75,w2,w8,w6,w17,w51],[w2,w48,w8,w6,w17,w51],[w2,w8,w6,w17,w157,w51],[w25,w2,w8,w6,w17,w51],[w38,w2,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_8 : LevelN true s19_T 7 s19_d_7_8 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 431 [12311904230981590955,3887136301528249515,84999648501161899,16078182656373756639,17558184827895329554,2160244240343716141,6893666455407157032,13313167899488025273,18065647707101142522,12330325750205877533,17875595548182901215,16118715093417431341,3314107128287722514,2512747105607671793,3313158537750916594,8227507754451839826,2512887843230244779,15145038348628930042,1936532305065999423,8926747925417222623,16121569391697965072,5850984860997136434,5268636309493265119,14538146791900176332,17410104706071316412,8155455914532089373,3665784485174579935,3665722486294032563,13200859452219272693,13482565051708792592,3311316924498688891,6349494993289480867,3178970354828087775,414609282210848514,16086327844468871647,16069175466114546482,1149312851126385970,17158139931679638821,16103642111395488223,3310724070355436338,4818609906049540083,13061247457625910771,14358283890582629879,12397849034028348869,63296264608014080,842505117079035678,18208142301824560624,12983308465895871533,15289141035367849995,18393509894934098656,16146862555888551213,5831088407019970387,1012869013079892032,2162944839010964191,16069108384124830469,3312311703352248465,18208146949295602625,8443684430970316077,4674705686959087739,10749520920417537214,18312444367145070687,17871091648526525741,18389005614264075565,3669376322055721702,1017922227302227804,12816973586642771440,13847372636016614905,17428700888772501253,2608392376048021683,16070341963308544735,3311098861605220706,3310345162376088390,9668650088571798118,17484713136921076447,217900604503597]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_9 : List (List Nat) := [[w2,w40,w8,w6,w17,w51],[w2,w40,w8,w6,w17],[w42,w2,w8,w6,w17],[w270,w2,w8,w6,w17,w51],[w2,w8,w184,w6,w17,w51],[w2,w8,w6,w17,w26,w51],[w189,w2,w8,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_9 : LevelN true s19_T 7 s19_d_7_9 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 433 [16092963335221519689,3861092679212710545,15433261260907844917,17679167695891592537,206971097971291693,1454087853563784688,16075086483466437343,17698799004863443810,3859992661155579693,11440247193338823660,2159337342482633445,16092700534894359993,16091623993401891777,6085171596033479282,17366688712711566047,16079027105058255149,3311925696194802754,8277448087201570598,12923986721209003511,14117727941185949381,2158826089372991182,16121512232370691976,15122907005967513025,2462891764905614836,18105279004624237279,16115900323517658413,5637788613982681970,17811161867799623001,17679170805702395225,6178254652223579001,9159751217085896117,7218698116036484875,1023889841689688843,11039333948491019244,9430282730385320243,3311276586161417714,6338199781334000728,17346460589337812464,13151319582291391145,17848295485215354359,16070864312702419501,106862832111826546,13498018356393074464,2310531524100600611,16149956306098750175,16143748768725862352,12362132435431907400,532233094782181291,16081805075613975263,8587797959635045762,16072427272229353599,12378998458453723778,3528620840181217407,10583193060039901952,1266319636677320720,16156995647295381248,16068876546052654352,3310548151674859937,3313719001823240000,16148989565409672071,2165019462871887345]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_10 : List (List Nat) := [[w102,w2,w8,w6,w17,w51],[w2,w8,w231,w6,w17,w51],[w235,w2,w8,w6,w17,w51],[w2,w8,w6,w144,w17,w51],[w145,w2,w8,w6,w17,w51],[w2,w8,w6,w17,w51],[w2,w3,w6,w371,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_10 : LevelN true s19_T 7 s19_d_7_10 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 486 [2595989995510541122,3310824322220692191,3310724101762415488,6643431521146560392,15789040425642233381,6709785160753021611,8907871563947115968,3310722157419592619,6664086297204940678,1011202011300721375,13099485407106863839,3310397828050722858,17825059401326943129,3861092679208491948,10583277236202608979,17393515241196688795,3862226868783248429,16092927540655791811,4076565927050976402,5304892045999006700,11354383169208670549,6414631161973366613,6150525338410102261,6581360929606399871,3313447262037291925,14066318760613759876,13899051469118356382,13749302405606095166,5021692663419934037,17956860128444700997,6167600674625007389,17304398371470025439,14066319860114134317,5345197962986609054,1025110095486255705,6437131889234949465,16092933370242503771,16092935569265759906,17679740384463173794,6150603566866963229,16136448024986489657,14280337039817571106,6454565492130329433,10250842855570604259,65006562719748959,10583281841888777487,5995789968565202947,1351387633907182308,1352128902997873345,1153218669463022608,8764813381345810864,6596466320925753472,5889932309899]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_11 : List (List Nat) := [[w2,w3,w430,w6,w17,w51],[w2,w3,w431,w6,w17,w51],[w2,w3,w432,w6,w17,w51],[w372,w3,w6,w13,w17,w51],[w372,w2,w3,w184,w6,w17,w51],[w102,w372,w2,w3,w6,w17,w51],[w12,w2,w6,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_11 : LevelN true s19_T 7 s19_d_7_11 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 383 [5057061114450584804,1217680431576950430,7523278986829261598,6946287204004728423,16474418833775291230,8248094397459233405,16456407057392605966,8103993851951910512,5354289243627592462,11593289903440700555,13118470435146743267,5408338454720818034,7125861135500567326,4296781090239955268,4754637698810113,12262727090172934913,16094558548531690240,16077888421228797090,4777653858912846738,12805061437245427298,5666336610826855601,3716069075175150146,9197158589875151385,2317703046543327858,13157316828804494226,12805061341018617353,2390883652425753777,1351381983633031876,1351100520060863418,1459516220682349612,5862368653814536420,16091989418617548277,16094516734960046514,1507822782329778]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_12 : List (List Nat) := [[w12,w125,w2,w6,w17,w51],[w12,w2,w6,w17,w24,w51],[w12,w138,w2,w6,w17,w51],[w12,w247,w2,w6,w17,w51],[w12,w2,w184,w6,w17,w51],[w12,w2,w6,w17,w26,w51],[w189,w12,w2,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_12 : LevelN true s19_T 7 s19_d_7_12 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 381 [1503661402015981985,1376151012746858980,6777936741867079955,14027627261668842325,13880657700181901866,2180380107725757226,1215989814469463554,2370113542823816688,10751696891271259573,2647593368558822050,3643990721068797476,16285619764815237682,1025190337491721040,12747794222053278522,16438395217197993621,12889021118889911355,1020667379268607543,1307214540557315626,12889022174127579678,1338187232059724326,2387045249548423906,11673506853888852513,2472721565614016464,2368928660847743199,2382987210397713408,16149944415481475374,2955258570107707280,16303278046593555994,2310787724288786704,63368295949148449,1301859279564710113,33693202]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_13 : List (List Nat) := [[w102,w12,w2,w6,w17,w51],[w12,w2,w231,w6,w17,w51],[w235,w12,w2,w6,w17,w51],[w12,w2,w6,w144,w17,w51],[w145,w12,w2,w6,w17,w51],[w2,w3,w317,w6,w17,w51],[w2,w317,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_13 : LevelN true s19_T 7 s19_d_7_13 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 339 [16337702591739912866,2964251639245972032,2454526787868700146,17300030343270937311,2571901811017546541,71558476865024798,6561204872455739721,1049354745813358005,3330756338704791858,1023459050925993530,16379842065798332649,16381198623441638683,3329723875841882897,5284329142890401338,10512261507869919577,10600956278252691214,5306053602712983011,16851112943465589081,6177781250423644944,9538617090581851,11593577038740008498,1015106386737905988,1289913088696323600,1736163041388140133,7111618580611541783,5002209831296917857,7558442249425142948,7740298813718402577,6248299600648560741,355179]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_14 : List (List Nat) := [[w125,w2,w3,w6,w17,w51],[w2,w3,w6,w433,w51],[w434,w2,w3,w6,w17,w51],[w434,w2,w3,w6,w51],[w435,w2,w3,w6,w17,w51],[w11,w3,w6,w13,w17,w51],[w37,w11,w2,w3,w6,w17,w51],[w102,w11,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_14 : LevelN true s19_T 7 s19_d_7_14 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 348 [16577268704021734500,13153722245655725696,7718626493286739522,3450934253152396830,5434555345731457376,8494948352472605160,5073437430213669498,18321408043749795598,1979093583527028228,1973058735694112286,8246623197549670631,1638819569105006690,16459356698838151778,13164789355753719984,7389047490360025314,9215616872836413227,7053395562286771040,4819615086322955851,16088093603992039694,16221517137794953922,5489313889264985781,8495677595657673472,16435631118506597444,13165448194367176704,12254834643602899286,5418757751413675793,12745469386803777552,323183808051392799,6945085747829530944,16725913983089041174,1035845830243153760,1711673600]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_15 : List (List Nat) := [[w125,w2,w3,w6,w13,w17,w51],[w125,w3,w6,w13,w17,w51],[w2,w3,w6,w13,w17,w24,w51],[w138,w2,w3,w6,w13,w17,w51],[w247,w2,w3,w6,w13,w17,w51],[w2,w3,w6,w13,w1,w17,w51],[w22,w2,w3,w6,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_15 : LevelN true s19_T 7 s19_d_7_15 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 420 [7401291468060759574,16433992137243182187,1636050524893561028,703370144189047838,3344956461665663664,6780704305563197798,16626214460555796075,7753805046733469365,8205362008711611103,17311852638942015053,2216579338892251405,480510789111963408,5896020094982607583,9802151856601640437,7530121028849970679,13021233439443491720,4950090267416669681,4751319620385443412,9261202959364055137,5002209820855007671,5242998306190253853,2941658758927401695,16092956988887511675,13462067944809265618,12807343296019770868,6584638350076236977,7749399920224089358,6582210660278807435,16498688706841822645,5094852306976589490,12683348018665451316,3110669804196967861,7273783076693171083,1484852249151365345,3312874308667577886,5310053684077487853,11180926326565608362,12969573051969790175,7308052578426786617,14101023416549522244,17437211421136609389,12800939770895536450,13118473278125114105,12948425326835688371,1885897374969334]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_16 : List (List Nat) := [[w2,w3,w6,w13,w32,w17,w51],[w113,w2,w3,w6,w13,w17,w51],[w113,w2,w3,w6,w17,w51],[w2,w3,w6,w13,w17,w114,w51],[w37,w2,w3,w6,w13,w17,w51],[w236,w2,w3,w6,w13,w17,w51],[w2,w3,w184,w6,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_16 : LevelN true s19_T 7 s19_d_7_16 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 472 [11176443009627536299,12732006666216256481,17996154513215174393,8908429798311669293,6786354789516238747,9092193538203378399,16094098909099646875,4916628725328951778,1253204230454796603,6248380798042254842,12811680165943032335,13184763660970167827,1025622444728306097,4286085295813485279,16140388639258370783,4260174306357784818,13182240713280305675,13189813232958415148,10032659923083987843,806408977024518923,17018530907477971649,2149026041049152460,1203236336768462321,4256096308985782027,17849409864925385649,1157672116171063085,75330539573477390,10131797768052681729,16102761765459386252,17449681093400864242,3710735140940115757,6248380583062212939,3311834868565880308,14928862925432003503,12810399177534025206,17500737986087562745,5716957665783987711,1013327698066535107,13415274286297169084,85337477809638304,16069881413794475009,4629123189962375683,8684633190015763423,4464052659241288671,12699581418792760208,5960049796892542292,6007013231677780779,6581186164857855312,3173807083378924395,14246493869378175967,3121474704913029320,1571522673324624683,64814917122856319,27133825568018918,4463173224987584950,15005421698947278528,12804216090104422219,4]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_17 : List (List Nat) := [[w2,w3,w6,w13,w17,w26,w51],[w2,w3,w13,w17,w26,w51],[w189,w2,w3,w6,w13,w17,w51],[w189,w2,w3,w13,w17,w51],[w102,w2,w3,w6,w13,w17,w51],[w2,w3,w231,w6,w13,w17,w51],[w2,w3,w231,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_17 : LevelN true s19_T 7 s19_d_7_17 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 478 [3311834992061772720,4463071646017676988,4263134491366341616,1431867265317344176,11172875148295430144,17842025142662314176,5224246243718861117,11176609688352955208,2395339984639766299,16115270213108674667,310198355932086433,16157679179137942542,6200880215843945970,512855315640781883,12975960745656189956,7929067715918433785,1604975066907491829,7499583481965504022,1232330369076194144,6944868547763789926,17836636850058452998,7717880151401009469,16068867755283072587,96465014156560915,16144947336114557936,3310477975946180274,506873446035161550,16099079701959067406,12365548031977245715,11185556406386103263,5222407005515746817,11309588377611490916,12874572038003505979,1431869829367610153,13382315019328928190,5411949730218458612,7327609778850979605,3546040886677124398,161555668818136673,7931929009827047094,5887529288226006635,13054681375784512299,7283828770813728022,6581365833428392788,3310533949743609525,278968922855567678,6198467001852848915,16108403977174210229,13312577520172093987,6581692075608]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_18 : List (List Nat) := [[w235,w2,w3,w6,w13,w17,w51],[w235,w2,w3,w13,w17,w51],[w2,w3,w6,w89,w13,w17,w51],[w2,w3,w6,w89,w17,w51],[w2,w3,w6,w13,w17,w27,w51],[w28,w2,w3,w6,w13,w17,w51],[w271,w2,w3,w6,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_18 : LevelN true s19_T 7 s19_d_7_18 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 457 [7734564317471762100,13054681238877776654,13071252988646607026,7739072804772214771,4267639396663782246,6248352419494452075,3121474704913118827,12996029028047227691,13165547096011134646,13081629492194798405,3410732715235562758,6174688736561582839,13381238714201912667,13060507036360618937,6465139036328515254,13165526666383505077,3313470400079454038,16070183633409990570,11253921819324796098,1860794981195498207,12860920314780197855,4464304197936819703,1431873858113135698,14141854733802243,16071576218215496120,4465076998252463651,1991222093653729154,16336840574229536539,8392953643818802944,4408451698397663967,12044779476284977383,8392583119754437095,3346477848612796532,8266228991592439323,11171657028058984478,1421371339067088640,2165426436581688000,17337622216580133019,5448071985399620157,16302457122079873867,7712061572709933131,72114627250505212,34942337901921286,3317357985261860533,2039618197577056268,11186385138131854047,1386528811092315276,16088562063482434527,13021089456680989491,16148135515214707385,18188802340107033474,16085638868093999979,13454979541574597537,12836348682940095273,11174343204038736313,1989213842188940255,39707]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_19 : List (List Nat) := [[w271,w2,w3,w6,w17,w51],[w2,w3,w6,w70,w13,w17,w51],[w2,w3,w6,w70,w13,w17],[w2,w3,w6,w70,w17,w51],[w2,w3,w6,w70,w17],[w58,w2,w3,w6,w13,w17],[w272,w2,w3,w6,w13,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_19 : LevelN true s19_T 7 s19_d_7_19 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 434 [8795092992629399415,3132125416470669063,11169176033425961951,2193783112438020784,17662680002793512475,13093852757174116309,4463382063482291526,18315569442479231395,12996058413322715077,16572291214737982901,6571841817442432688,13129082853197495797,3110685274855687865,18267127720873807813,3311196459253944293,3313159855830684955,14042131476643964380,12950895535133482845,4274967402280892857,3311194228267022777,8087888472911592207,11227541984484563797,13480363924552684511,16095077677650735049,13382767210309484083,10895297781612887540,10028227035311171929,3107003680309818667,7753346066649625870,16479430499166763563,13308386183807558321,16335088785925286722,13270824846159429568,13020668157377325954,16111038457402331826,13457564236521624242,11228282335467320658,13371945831588942559,4463832507448249234,17632927364900715524,6587441529276330301,7740345719548762987,18389286958941301756,1106755674176164925,16094715107832973300,7735894686857149602,13245895036763855707,4281686962576633333,3311187631465691571,10393731486420253471,17777136955221020251,17992366649559990589,11187854014075101757,12746789293352971035,17677266113787377334,7735871192408912701,6582920811752876891,13021238185380121755,71050009393179481]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_20 : List (List Nat) := [[w272,w2,w3,w6,w17,w51],[w2,w3,w6,w13,w144,w17,w51],[w145,w2,w3,w6,w13,w17,w51],[w2,w3,w265,w6,w17,w51],[w2,w265,w6,w17,w51],[w2,w3,w6,w13,w17,w51],[w2,w3,w6,w436,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_20 : LevelN true s19_T 7 s19_d_7_20 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 404 [1021071068819565355,9419326392320045754,10779669439354943275,16335088796833245966,12818003085326128817,6191599905889497572,4464567026515143515,17400562827455124532,11546658741660238909,17682614138502011739,8599056201936102461,16093687895415453083,12876553813769017667,384695696906305480,6504287565276081003,12806082713620272721,12806904590876639673,6132528261052126902,2158162166859656027,6606848755413939121,12876553813876867163,5093689181586636744,16077219336532413070,1156793653610159171,12779908774605222064,13411090437884220757,10041667447007772787,1563095485893675867,11406004478598142805,18099846084942880732,6582943601486001213,6580414222785920501,5704950519019820379,1590164175047786050,3175058369145915834,11170616341886842545,9258314376106371926,4463840410188880768,13081703458880056084,8206133558225103698,542435382482596474,1027350339923339143,1958629020597268711]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_21 : List (List Nat) := [[w2,w3,w6,w437,w17,w51],[w9,w125,w3,w6,w17,w51],[w9,w2,w3,w6,w1,w17,w51],[w9,w22,w2,w3,w6,w17,w51],[w9,w37,w2,w3,w6,w17,w51],[w9,w2,w3,w184,w6,w17,w51],[w9,w102,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_21 : LevelN true s19_T 7 s19_d_7_21 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 392 [10860400312318475492,3110758883814192825,3124138643286597195,6569391890560134027,16461422085008727595,14042052400826671792,16433179182617747011,7736728853323816544,11609228564942710302,1446829869309893050,13345171316153381546,12976103746338311962,1268626473495945545,7117441504723966736,2754982590060510118,4270651266556902156,7738228699729117414,16589960430858585782,320994393842456081,11607869985897307932,198345304141852848,19337337415141495,7740369542108110852,13835339599164988421,12753028666703035901,1230958178492354483,13224950082838683682,1282151439920116148,6926080002148951044,5224253935340402283,2683568890866790472,13218080851292594688,6142330016466317748,13071135078878364672,432586485916522166,413989396576]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_22 : List (List Nat) := [[w2,w3,w348,w6,w17,w51],[w359,w2,w3,w6,w17,w51],[w125,w2,w3,w6,w17,w438,w51],[w125,w2,w360,w3,w6,w17,w51],[w2,w360,w3,w6,w17,w51],[w439,w2,w3,w6,w17,w51],[w2,w440,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_22 : LevelN true s19_T 7 s19_d_7_22 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 403 [1270345060580929297,8911327604505976342,1238040557501770667,11646667174725214566,13164779761819545926,7401127322098120376,17755533749953198955,8279481875318594861,2157825338882175206,7053114097644135147,6802421575727572766,6955878212440187367,27133817934755440,6947176117537145860,13143393104818103310,3342340972878717414,13453391484704988768,6936073025890575898,6944851782982190688,8594982716024777502,8505811018288586530,8823081294912372215,4933279457674399346,2750424727147147494,8603597239693244258,6224510264792217446,8540658769919907494,16479205461839129446,2182871853711876785,12878239821250043435,6983211183813210806,13164781137873496939,13000218854002762210,13270826846153521330,16480477994224659330,7257070736898122417,12393538230]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_23 : List (List Nat) := [[w125,w2,w3,w6,w17,w24,w51],[w125,w138,w2,w3,w6,w17,w51],[w125,w247,w2,w3,w6,w17,w51],[w125,w2,w3,w6,w17,w114,w51],[w37,w125,w2,w3,w6,w17,w51],[w236,w125,w2,w3,w6,w17,w51],[w125,w2,w3,w6,w17,w26,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_23 : LevelN true s19_T 7 s19_d_7_23 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 443 [523579492864566284,9252480867919511784,1966809964320950376,1170986758765300507,434047737266429712,1032526477421117638,12360244078018128747,4911095895023607671,12804213915721459719,770362246750540804,3310396787200967782,2187256145813496972,13310589409149280950,7743163249405899446,13164780050441155651,6174794297418100968,13071253077328878433,4930049913898949461,9327264966263236272,2416296104994959630,4611968459850593458,1590052212427329600,960356411648110870,6043568768789427893,13978983986804912510,1253090382827184388,11613681090187826785,16723855149967019546,1015349833211016976,4463314624627653648,7196486206004068646,3918895165830741492,4995677478102152043,1789342365659851627,1975791225221245803,1525466328634968907,12764958300925815659,1586971773399593190,14041949277887063590,14042048132971633511,6779625394145330699,7401109651451166192,3344914748942607979]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_24 : List (List Nat) := [[w125,w2,w3,w17,w26,w51],[w189,w125,w2,w3,w17,w51],[w102,w125,w2,w3,w6,w17,w51],[w125,w2,w3,w231,w17,w51],[w235,w125,w2,w3,w17,w51],[w125,w2,w3,w6,w144,w17,w51],[w145,w125,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_24 : LevelN true s19_T 7 s19_d_7_24 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 379 [6950850145755606512,7739073161129297670,7710232949559463425,5457834003140715,1037904751828340737,7756955530903860912,4676502521184059499,461252712829698790,2161975215849371878,14124983769679076971,2191957819633257136,7460327331167562166,12325332271857186331,4892693044239140369,13153693329826155403,7209810420726568552,16581808898178766262,7723216402700246545,16623927978428380523,7401198380281916245,10045479863452087915,13068132979987272043,12998478241023857126,8533031801737926374,8554142651218089654,13065708572367095822,16073599155787118262,7305929127485578339,12712367308647822699,7517042918631887078,5071537427273134520,13143387581487977557,6248381005991078742,9833247718129352179,13165909927555281591,1038931165052229301,59061]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_25 : List (List Nat) := [[w2,w3,w384,w6,w17,w51],[w2,w384,w6,w17,w51],[w2,w3,w6,w286,w17,w51],[w2,w3,w286,w17,w51],[w441,w2,w3,w6,w17,w51],[w441,w2,w3,w17,w51],[w138,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_25 : LevelN true s19_T 7 s19_d_7_25 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 321 [16072833480595384548,2172828988195352419,4463738285509517943,12859926079650980375,8225590698195857842,5351432432443830709,8349430115228837028,6269139440579846771,1080373215310977819,4464107525286894370,17562386478441144919,4465080934179759933,2163822271900267143,9259532041334773111,13435327491690329463,13081703161762265265,4463633471725050738,3347264310274290375,8072510680738512375,5873783646531894773,1036226375123169719,12747006115379023434,1217666239337761640,7717792534720112166,1036303893055013094,7089054920798746475,8225752455327737696,8395865780546286002,5048095886485123706,12556800520715560718,16725835883942661704,2097959279474]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_26 : List (List Nat) := [[w442,w2,w3,w6,w17,w51],[w15,w2,w3,w6,w1,w17,w51],[w22,w15,w2,w3,w6,w17,w51],[w15,w2,w3,w6,w114,w51],[w37,w15,w2,w3,w6,w51],[w2,w3,w6,w1,w17,w24,w51],[w22,w2,w3,w6,w17,w24,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_26 : LevelN true s19_T 7 s19_d_7_26 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 395 [12878653657813922020,16335033818935255729,16462779982010873696,1977560386766803071,8583345707127610923,7196508846090319659,2470011063285490223,4774224484207174678,5166798348888449298,8206256881474382763,4270649061007472520,13601121727158959602,12805061437158488903,2451996632423343281,2765814300755568298,2860316604824630162,2819999997465190206,16662746273377581730,12805734076403682855,5414144917614232100,1966814654194457371,9561618873521294107,13550902531407378206,16692326512141959655,9183929837091350434,13887976324722727790,16263487673939911099,5205585725036982775,11592478798153167531,13158228086377986571,9843482717329000569,13079543166069749889,7511435433326260660,14376579940987658463,868773370897632320,9694063484748709367,1953237980641543096,13970742380576980811,13887425186162936864,4279464233800318448,663032773918788620]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_27 : List (List Nat) := [[w230,w2,w3,w6,w17,w51],[w102,w2,w3,w6,w24,w51],[w2,w3,w294,w6,w17,w51],[w52,w2,w3,w6,w17,w51],[w2,w3,w6,w144,w24,w51],[w2,w3,w6,w17,w443,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_27 : LevelN true s19_T 7 s19_d_7_27 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 380 [6967324407948385440,2042450535176724252,12808999003375307398,1017544284497817784,10039613253125868226,13457401116361877692,5425498940736736032,13656003886005400075,2201842263858074580,16077431147843750983,17459078555609042819,12703297691564760872,2644089845990296586,13023710692006478507,1953237457873187249,6981120510743668811,15194897084325224292,7257188736749276768,13165343221748490602,1038194373701829814,16730420614051444363,12972508239646213121,6358512785707449257,14030041618459822651,17613299642885847216,17991980764265249821,12819713209132916013,13382925356339826164,9562183525043216003,6134439576487021374,5425508609538347611,16079171946418829428,9748968812239070851,8408697369125969710,12819579303877664587,13279747568540169396,1050914900551614084,5960710584001738075,1021000668060289835,13414977243338146281,16081055410700391394,12844511595369509523,31107970180352898]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_28 : List (List Nat) := [[w2,w3,w391,w6,w17,w51],[w2,w391,w6,w17,w51],[w2,w3,w6,w397,w17,w51],[w2,w3,w444,w6,w17,w51],[w2,w3,w6,w17,w445,w51],[w398,w2,w3,w6,w1,w17,w51],[w398,w22,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_28 : LevelN true s19_T 7 s19_d_7_28 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 321 [13767271946358401252,10655248372865777136,13092627514382835332,17421493319730578612,13022772444984469821,2198518273525986738,4946150756712143691,16107473675814411850,13093285629502814611,16738572887713023157,4268176162876620353,4464116832034224570,6582938608031951033,6582938066875376715,13309740762979126091,6967037968258480309,13165343221748490602,13153622967513400502,4749128469678926696,16806950783979028990,3144279086922804865,13126685780798990398,9849628070950319074,10655248075169260638,4703617952646869171,1924333663929998251,12342883033359764145,16195520553026267828,13022026871562301680,10655300167286436273,796189519853665101,4268122310524048351,14126890745924206790,12804213915952229040,13982589202851482820,4103235878056160]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_29 : List (List Nat) := [[w398,w37,w2,w3,w6,w51],[w2,w3,w399,w6,w17,w51],[w2,w3,w6,w400,w17,w51],[w446,w2,w3,w6,w17,w51],[w447,w2,w3,w6,w17,w51],[w2,w448,w3,w6,w17,w51],[w138,w247,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_29 : LevelN true s19_T 7 s19_d_7_29 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 466 [9847734707713256584,14392409816772154335,13194264633301592075,13550135818109893665,3391193967866092363,1953237652803026703,2170772726365228619,8074434191861360682,2483486846181552560,6981144992873034359,13308614852632289863,10655278262431459505,13194182458254406079,290486977773306369,12869915660930973816,118183249821960739,16076473149724730335,13016493050228011939,3099734419367899569,13194265635885648667,1036226368752870497,16592499655106109034,6998876544513566896,12804216112693700102,7717792534720093798,6301018682170963174,6502625461446088615,12747818706850504935,8208124966402874197,2193783747220744990,11061606712508910379,8192530775906389653,12804501329302727467,6981337753496297698,10441392924138351431,3106109539941988126,8586986930903822775,8698905483104974635,3580418996521438091,16767379375026974747,5430016521268277680,12747521714187252914,4734489178796869489,15510389660430]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_30 : List (List Nat) := [[w138,w2,w3,w6,w1,w17,w51],[w22,w138,w2,w3,w6,w17,w51],[w236,w138,w2,w3,w6,w17,w51],[w138,w2,w3,w6,w26,w51],[w102,w138,w2,w3,w6,w51],[w138,w2,w3,w231,w6,w17,w51],[w235,w138,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_30 : LevelN true s19_T 7 s19_d_7_30 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 413 [2821332111211014850,13345170791569977499,3076563980715013159,8684957351065844510,8537204154485644107,11808235304591041462,2371280928576849848,12259011813535599479,4116961016692273378,2172901250513927059,8587144297544524767,13061409973281173939,17434770198582991684,12257473390613067911,12804758344181014962,12849535790252929462,12745667092229173681,3368534359345783220,13194271510685484663,13279009207532707873,11114306272289206708,5442464573426021352,16769784287230368539,4820900435026251378,8578936945568023015,16078447112600559218,2169515707900765649,13804622700320240098,1977562942181631793,12804215443916976358,4995251412954296754,5412001957010557765,5436321614859553563,16263819544071614696,8586986918660650161,8582500910577163083,1016446512331508564,5411949388174243959,13122252789231795699,1954090241651552689,3322331730712152859]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_31 : List (List Nat) := [[w138,w2,w3,w6,w144,w51],[w145,w138,w2,w3,w6,w51],[w2,w3,w237,w6,w17,w51],[w2,w237,w6,w17,w51],[w2,w3,w6,w379,w17,w51],[w449,w2,w3,w6,w17,w51],[w450,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_31 : LevelN true s19_T 7 s19_d_7_31 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 365 [13225817867345686760,5919832964909134968,8362749605465927906,8206035602246853047,2169417465753910775,1963151685467615976,1953278126555951848,1984812765463409079,16264006052987909458,16265493183040053025,14864773460781657669,16878911839864221923,6791326941509365987,6983125058019996652,4166836230374837113,16391778056306664250,1962999470849565765,4268837078855007737,4463839926232932139,12912582865774660427,12746466425924956850,17994860985032867400,5446738570711206717,4807230530967035723,12961126197823761166,4463826717419942584,16081080726904420251,7749405318503903299,12982553136557951996,16474420421879082568,13153622973961735776,13022473195987676008,16594469588648536852,16468329806303507125,13215708546806216882,10049977074900668020,12819260120454021815,3102545524556935602,759655882955595]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_32 : List (List Nat) := [[w407,w2,w3,w6,w1,w17,w51],[w22,w407,w2,w3,w6,w17,w51],[w37,w407,w2,w3,w6,w17,w51],[w407,w2,w3,w184,w6,w17,w51],[w102,w407,w2,w3,w6,w17,w51],[w407,w2,w3,w231,w6,w17],[w2,w3,w451,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_32 : LevelN true s19_T 7 s19_d_7_32 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 428 [13162389873378957875,10667688285121889945,12337937966297584020,7714165945009482563,1966748242571835059,12990132541134154553,1028710137368666006,5425459923959180236,11759658849404662555,7740397633929469753,12939373670683970710,5131485894437441078,1977563794938048948,1993717160330592484,3687095355820860267,17634586784650179770,9821092334787066685,3796784397591524535,12913141620550644703,5425459979114295732,5062649289662259067,7040282138031102795,122924886573935374,16950972076445614144,12804213890874651059,13020154688936917170,1981500132685464689,882128565486633399,12804492067366613787,13020383378765099240,13124135051136464820,5437844824243266745,1966748254956355611,10023687976238586699,4890678483386282766,5435329677322674865,12890064280507094419,3112865076369274198,13020833645971319603,3869491363148116200,12890912590100380190,10852517501946148020,8756326209813539163,8884277682706293571,1507]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_33 : List (List Nat) := [[w2,w3,w6,w331,w17,w51],[w452,w2,w3,w6,w17,w51],[w453,w2,w3,w6,w17,w51],[w247,w2,w3,w6,w1,w17,w51],[w22,w247,w2,w3,w6,w17,w51],[w37,w247,w2,w3,w6,w17,w51],[w247,w2,w3,w184,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_33 : LevelN true s19_T 7 s19_d_7_33 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 443 [7714203728388089273,10041696453794229083,3128712200098368347,14114118031003065195,4340895797579463314,7740327991023285433,3110750715319623211,5441675851964574571,13310028843586385336,7545295377466600258,9504460973694928523,1821296381168875142,5429949605739598171,7361993870121065291,7740327752497696353,8265429895727212075,16666549486674742132,8367254962160756640,6568822980421924747,12804211688455501598,1957674357479346834,8264582172248582939,16112637719648348974,13382775676749844931,10619733735625167541,14114076101376013202,5411975912788059029,7737947464509102923,16087617316735116729,13020382488508675779,7652637090991780276,14512404957295933113,3941181371186385552,13020389395025616654,14114073092455603061,1989533243692237240,12946193307795514219,8163702578521721652,4269188934261598283,12933280339010997019,5411949283530972721,13092444287175641979,8524024429241610674,5094380049507071880,17513966010284819423,12804213890874588221,248166208813234]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_34 : List (List Nat) := [[w102,w247,w2,w3,w6,w17,w51],[w2,w3,w6,w1,w32,w17,w51],[w454,w2,w3,w6,w1,w17,w51],[w18,w2,w3,w6,w17,w51],[w22,w2,w6,w1,w17,w51],[w2,w3,w6,w1,w17,w26,w51],[w102,w2,w3,w6,w1,w17,w51],[w235,w2,w3,w6,w1,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_34 : LevelN true s19_T 7 s19_d_7_34 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 423 [1977563314122355383,16083510733273574187,3106106377394830787,5439023554772044683,17416747455676652386,13020386698777845021,1202941247278592225,3312873627231296286,11174727127653212653,12861043764262279601,12761287760996982681,13950792759754612505,1445859111540063010,1519315728864254388,1448494548704629441,3104976959840721434,17434825120048421041,16117055122512011622,16238922503443625635,15267076902771093583,16595378587100378720,8867042510676845362,6983512040782105612,3941445579406979886,1268637092028004019,7109947527002787995,11176274124530934397,1851228359030461407,9982257275059929457,11197720103297447722,3076683371478072825,1344925222590098091,4136180805246487207,2747946810458930067,9333554260922474726,7752587540793346936,13447998807474910906,13360942768837593912,1565477421211890534,5411935003168956643,4087214072145713995]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_35 : List (List Nat) := [[w2,w3,w6,w349,w17,w51],[w2,w3,w6,w1,w17,w455,w51],[w350,w2,w3,w6,w1,w17,w51],[w350,w2,w3,w6,w17,w51],[w2,w3,w6,w456,w17,w51],[w457,w2,w3,w6,w1,w17,w51],[w457,w2,w3,w6,w17,w51],[w2,w3,w6,w1,w144,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_35 : LevelN true s19_T 7 s19_d_7_35 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 386 [8390735031714242338,16293490456928900063,1041025750945736466,8176187849587498523,13225797444775582478,11217077555088268914,15267091815263808411,5436093824267005475,4022804743365898651,4463677127541732251,13345170821635445341,16073928583318974752,12804035086107157203,8362754409455974833,13225797444781831975,8186307244490158626,16658038710098336542,3595875929302360497,3117254763799962451,3653297030923240117,12944343334407518830,13198690610344933944,3653319469032811394,3330046249508976926,6463000488070068619,5425451301757193777,13054601276651420059,9419044554368303330,1023740101218449451,16482579930499732843,4464676596635885105,7511434268996663804,15267083605993262642,13636329692522062762,15267090275101151638,12876802370196543772,41064083055414072]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_36 : List (List Nat) := [[w145,w2,w3,w6,w1,w17,w51],[w22,w2,w243,w3,w6,w17,w51],[w2,w243,w3,w6,w17,w51],[w22,w351,w2,w3,w6,w17,w51],[w352,w2,w3,w6,w17,w51],[w22,w2,w3,w6,w17,w334,w51],[w22,w2,w3,w244,w6,w17,w51],[w2,w3,w244,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_36 : LevelN true s19_T 7 s19_d_7_36 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 463 [11198820231765900793,1984259745384011881,2158828997177455025,16084058447198247857,9736279588644730787,12963064216360104824,12746907947198856035,13897939586559392611,17382670122807779100,2360927057332539650,17095085161200694123,3208518743595159782,18214355366456770860,13167620016684431421,14975558633141321206,12987157200267035570,4465384386583307843,13164781352533604382,2107105606903576248,16419891225504604865,13131198772609248019,4464956968617864038,1289783508189034078,11990471630271152358,14026004647927542075,15272212572186289072,7234720398704764433,8279347176147510239,14047328355140284646,2189279048081760482,4278955650972758503,7739196440112928262,4268140840277750966,10249620666032744059,11991366030759434778,13131202058431555238,7039660730127376995,3035639505846696811,16312713144788199978,3705167983382773233,17818226042505160299,8602917309474389565,2857285590145598431,1949621545771366311,1040585116835358238,13147809850668398475,31923041]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_37 : List (List Nat) := [[w458,w2,w3,w6,w17,w51],[w2,w3,w459,w6,w17,w51],[w22,w37,w2,w6,w17,w51],[w22,w2,w3,w6,w17,w26,w51],[w102,w22,w2,w3,w6,w17,w51],[w22,w2,w3,w6,w144,w17,w51],[w145,w22,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_37 : LevelN true s19_T 7 s19_d_7_37 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 410 [1036359404702029382,16577245613552789608,2189280808063329457,3128641931574466531,3595198975027884724,3799036565840388907,3130769443669097038,5432667394485748408,1768194875823874915,4467240835445153576,1055781711445356862,16419886852346869682,16419883139363719962,3378789417935060476,2446544279149994975,3606999519873651679,6043564815438581235,10655248490004607507,14014144255358132014,3680834935129587184,4463281867216332815,9829157182499960431,4256657336115274343,16085516244030976198,17572777525663655923,16617787791910216099,4464953652945823264,875904114250658703,3039153428349198530,2739942735580934374,8884302126252458726,5709985857191420098,13093851857425229350,7634691631722401334,10055191650532505195,4465825558545643443,17446446028125057720,7740548526198120253,9694312903292139190,17971081628496915227,4464157094459330365,17776714016101198499,9831608036784561725,4463282361132092215,10877282768437818282,227]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_38 : List (List Nat) := [[w257,w2,w3,w6,w17,w51],[w102,w2,w3,w6,w114,w51],[w2,w3,w258,w6,w17,w51],[w259,w2,w3,w6,w17,w51],[w2,w3,w6,w144,w114,w51],[w2,w3,w6,w17,w460,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_38 : LevelN true s19_T 7 s19_d_7_38 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 351 [2750053532980879592,4794797209671831072,2462144682343410507,9404043916931555104,5421913810321558334,17437690689770507042,3057987175877978187,1977560411647412775,9296468730125951563,8655395879461892654,5412911706620933304,9083182250921237275,4495840321726603490,7091591299160388072,13165345419965898346,1038194787729966262,16730421713563072139,3036567647872295969,13022310648901150478,6553338567365659426,1005624227079590114,12836580448945877142,3683527443585121924,4463224658187925167,7940460250378057685,16090079315689186106,16378239343631052804,3833558034013913985,3121755589009597710,11762986487467127476,17489213613035200739,16369233013750042701,31114567256411009]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_39 : List (List Nat) := [[w37,w2,w49,w3,w6,w17,w51],[w2,w49,w3,w6,w17,w51],[w37,w353,w2,w3,w6,w17,w51],[w37,w2,w3,w6,w116,w17,w51],[w2,w3,w6,w116,w17,w51],[w37,w2,w118,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_39 : LevelN true s19_T 7 s19_d_7_39 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 440 [2049638118780765159,3089715047030698215,9270409206336053471,12038690110210482702,16078329170853633162,13218559350335306979,905131191806594673,6043560163683254956,1953163091479346303,12405196509843866591,18370991143011016618,12305912005631361101,3125583879490765834,14610287542736227099,2810811857149865002,17327323450042948524,11551162418599067725,13548199298492996379,4934467984922975089,1949620788687674992,16076340003024105911,3583326024327302660,65059125451686323,122080045176184615,1434158009462233975,17480424772420400663,5616019523332189997,4467539902529128432,13197649297011255823,16734145755413901745,9016689256421894768,13775941375900694447,3312877647813276059,13963130604115762159,9018955091786050417,9052832551979263953,2846579389695142043,12891313200191091314,9924378532961679129,13308614851780650881,2049620633947060401,4499490144542355911,15632279169756411675,9334451420730961394,3682724522212620200,13197643624777572891,116474868145]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_40 : List (List Nat) := [[w2,w118,w3,w6,w17,w51],[w461,w2,w3,w6,w17,w51],[w2,w3,w462,w6,w17,w51],[w37,w236,w2,w6,w17,w51],[w37,w2,w3,w6,w26,w51],[w102,w37,w2,w3,w6,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_40 : LevelN true s19_T 7 s19_d_7_40 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 347 [6850650435113317958,14343522753119130129,9702560211384627649,11990948797886146182,7018344798042656362,16603394255812175630,8463514630989407860,16668189420858848270,2184495755827471200,1023863243105251815,16513340024133170219,9485393539943308145,3106124071061128099,3979555564521403918,10053128875802735031,8092389851056878475,4085762180021636635,4057238258595259163,18424511811074040632,12818118973868156477,17422032431916298673,4280405917716414541,17857365647701411351,1161996820725702842,12805055253674419167,12123476827762926769,12804213903874230440,9820973216456737972,12081484837062528505,1047700966914320231,9288551421013242599,14623788217705916174,3324186151295324386,33851503583]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_41 : List (List Nat) := [[w37,w2,w3,w231,w6,w17,w51],[w235,w37,w2,w3,w6,w17,w51],[w37,w2,w3,w6,w144,w51],[w145,w37,w2,w3,w6,w51],[w236,w2,w3,w184,w6,w17,w51],[w102,w236,w2,w3,w6,w17,w51],[w2,w3,w184,w6,w137,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_41 : LevelN true s19_T 7 s19_d_7_41 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 402 [7435924234700119835,1977563408659427766,17549273266132816102,4464387200036156392,4195730000893292848,9563180716923243339,1022797272548055822,1966796689709931339,16090085052282252139,4185215371286198548,13224903350873701027,3581964495441828660,12626044625201772982,5411996609116626749,5412001970270732531,1045089926677754595,16403107351380570599,3531348994910009520,6214404235235162894,11772196081557553639,16695211018869252979,9345787482087504176,13200868662730418344,13190622958907837937,10308238940883327857,7367309205192052287,1005630804262254307,1960863203096284070,7257188193449128627,5616466452116371591,13020154712414706625,13310585174953865697,8300616985425851570,13624760080483949363,1953237445444281777,13502037196802853675,8685021155194247940,13020383387351456587,3310625881477918945,16573499663369237016,7358360770279749492,13122202975201542240,16264618621394126465,1]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_42 : List (List Nat) := [[w2,w3,w6,w137,w17,w51],[w366,w2,w3,w184,w6,w17,w51],[w2,w3,w6,w354,w17,w51],[w102,w2,w3,w184,w6,w51],[w102,w2,w3,w6,w17,w51],[w2,w3,w463,w6,w17,w51],[w464,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_42 : LevelN true s19_T 7 s19_d_7_42 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 424 [13050853939101375986,12889071935618843359,33546513375164008,7068026047255654519,16114676741495381922,12804422202704130084,9675089756979023345,5617965666446280256,8592938970669758177,17920307465630721247,172855810918662733,6714293107431722482,16077883773047768680,1979101552283100546,7040845197145679387,1252250032647841383,2482086121700271142,7765295490042379767,16263192194300404262,2837591719705478689,12859926079651668406,8194065500804264370,2442937308983715611,16234903127718374898,16263877206867031270,8661512199650807425,9664313645038466062,3310746847785038055,1977898687990391448,7502464209584793118,10779680725542855400,5063842918009554446,17768572028339516390,3107048227407819341,2194913467489773086,13414887257441219627,3137649422618505650,8614026589005907595,8533031982959530214,8533031987143187227,7383118746349935387,12234452565190187]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_43 : List (List Nat) := [[w2,w3,w184,w6,w26,w51],[w33,w2,w3,w6,w17,w51],[w34,w2,w3,w6,w17,w51],[w34,w2,w6,w17,w51],[w2,w3,w6,w17,w55,w51],[w2,w3,w6,w17,w55],[w2,w223,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_43 : LevelN true s19_T 7 s19_d_7_43 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 397 [2656954533112110866,12819512196394331746,9666103684096962996,17897841803422026558,16580959180985631309,16138352261955874432,9548764866710998658,13022352433634128942,12963626985038241282,16117164073270161412,1007786928778414067,14271338448192818005,833814590109378635,8249815655331925871,10032660198753609890,314982602883435275,16089987633172806944,2581652304818799184,13021232433326846333,2199081219663400432,11695267821216938827,1045644089128330463,15935106646959317983,4975901791495069319,16750643965073420363,5412909694753567921,10513736090055364831,3352203206975351129,13055419935300993717,10585829230806510418,3139821179453487659,3398963361092907705,13704187770882798270,10020096545525588722,16111056118201948904,17681481721958062770,11808207919904687677,16110734724203631291,13371950444376393971,3162369322683932290,661453421483660520,13021006472449229056,7052366625532982964,9549430028335976454,13310028843561825326,7740362979036717748,5433231152275187787,488]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_44 : List (List Nat) := [[w2,w3,w355,w6,w17,w51],[w2,w3,w184,w6,w17,w51],[w2,w3,w6,w17,w465,w51],[w189,w102,w2,w3,w6,w51],[w102,w2,w268,w3,w6,w17,w51],[w2,w268,w3,w6,w17,w51],[w102,w466,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_44 : LevelN true s19_T 7 s19_d_7_44 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 400 [2157577242411130642,13020443501384515942,16746108986637727414,1613613263347823795,12877121943614417450,7002678183312406710,2563356475561129579,9504361429629027854,9504466748537969438,10020060990661335838,10513704336728221878,16747592568683948377,7197513253066064561,13164789355115866987,7544292857423473570,10052797853327733430,5616046870641553640,3351010790074189954,1045523890757377670,1302827678996066743,5412874516499313126,4643279874734889755,8194047795846915879,16289080904857103031,1974389628592359521,7052392817708921374,12325141476619660793,536145319672222687,14568234257636591472,291081636893371632,13147137642259579080,2499718458824045242,16076473149724607147,12329478145120959764,4933750424774341047,13194155409431207536,9664199460860733297,2314317007352759912,31541080422903963]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_45 : List (List Nat) := [[w2,w3,w356,w6,w17,w51],[w467,w2,w3,w6,w17,w51],[w2,w3,w6,w468,w17,w51],[w102,w2,w3,w231,w6,w17,w51],[w102,w235,w2,w3,w6,w17,w51],[w2,w3,w6,w263,w17,w51],[w2,w3,w6,w357,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_45 : LevelN true s19_T 7 s19_d_7_45 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 474 [2603871288604786466,882132829335141138,16078429552985971483,12804427680477750739,11719060720229458465,3109930949512704615,13194266740339601959,1042999427590354033,16814631980856702842,3102545524624283312,12747240246573886238,16657437463146295778,4807229036204480913,5412045489068251947,10858937029114312475,12878653480115549881,12890060483482819442,1953286991809053368,12877604303458710199,1957789490906444472,3414206921393773324,1984727524924350910,5617704604279737227,5412002313367674931,8683193086473541147,12805530002877276598,9851825994842188657,1962221100107675691,12747634126394536371,13021794069397025457,12747521696957117622,13021799554171168625,13122189374045402289,10762364157136164241,5901041191735744101,1597418144265319723,13354767144566761833,3128712200736076980,17747389100926982326,13279836755499299661,7715860174223406468,13021226910442941323,10706764271948526386,8884277538036081119,10051529362650654435,10512270468373328803,4195681634790114487,62]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_46 : List (List Nat) := [[w285,w2,w3,w6,w17,w51],[w235,w2,w3,w231,w6,w17],[w2,w3,w231,w6,w144,w17],[w2,w419,w3,w6,w17,w51],[w2,w3,w339,w6,w17,w51],[w2,w3,w368,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_46 : LevelN true s19_T 7 s19_d_7_46 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 381 [16666549484891977543,8135343057705416352,10583222916029582094,5437926135377045804,8543999958405263591,7362007819367642295,16335372971935168103,10061297423766730419,16614787910153939726,3906369314708579923,10619031523966536502,6246744931393311637,5886456164831796779,12910472901683786419,3102570651199425330,13270844637241378830,5411970140563436002,13067491371882584907,3122319134174918037,16625718807547833131,10046276686644407120,13216803458523772011,7737950204698473138,7722425750060841246,7722383957188881259,16083246296653835115,7728430623132365425,12962339715818841785,5636840833198502706,13279838468419324730,13164930156755118980,3428047635149665460,8207449081731565353,8410374632717888286,1953202273155200890,7054756374394668843,1041659117162952887,194471906036632363]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_47 : List (List Nat) := [[w2,w3,w6,w17,w267,w51],[w2,w3,w6,w17,w241,w51],[w2,w3,w6,w144,w17,w131,w51],[w2,w3,w6,w17,w131,w51],[w291,w2,w3,w6,w144,w17,w51],[w291,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_47 : LevelN true s19_T 7 s19_d_7_47 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 426 [6174614168979502425,8598879343469747033,12804211696166456139,8859670743745532594,6527529914031622987,6290204260532597429,12804496073003622230,8379944863252837041,10023758345916299035,16091611431898921003,10901890320604025923,16086358229355978644,5436939259155987155,4149676540471711563,4048237130259073838,8410284791636179514,3984411987358889307,12745948801438480697,13297770112343765681,12806188411991013256,6026625022791616696,6144000175284891129,12795816481608949611,8376125435022663540,12804211706936929093,4464960303024158386,5618041524847949759,17562522130688223665,5437862470493102925,1957732465085966155,8668175232545992475,5616748184794057611,13312129343898224866,8590256979605547906,9812089631735478123,6299226740640914315,7443176500411976565,8264581278912179047,3809874205247744782,2191579980228726375,13153721935613822603,17753630953855621224,12877844446878000189,5425554309618250161,3343692249768768183,728872747]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_48 : List (List Nat) := [[w2,w413,w3,w6,w17,w51],[w2,w3,w242,w6,w17,w51],[w2,w3,w6,w358,w17,w51],[w2,w3,w369,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_48 : LevelN true s19_T 7 s19_d_7_48 := levelStep_fast (nl := 974) (nx := s19_x_6) (decHints s19_P 247 [6175942903351054568,12876549661371053032,16264217485636410273,13008850433023023952,17974632136236446386,12876328786424618301,3106106240011514289,4733533446548435432,17700340560393670171,3328415341010806333,1973055900353426399,12144951146815011086,16725860939469136099,12889185010547064721,4675215918045443773,1957688349690224411,1991073418567166747,12804552409933265422,1957706216661692850,9839108104311745307,9740031569533020971,17745898975302457630,1957692014875550541,2198854644105882395,10054483977841613611,4504363287197050504,1048752870]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s19_d_7 : List (List Nat) := (((((s19_d_7_0 ++ (s19_d_7_1 ++ s19_d_7_2)) ++ (s19_d_7_3 ++ (s19_d_7_4 ++ s19_d_7_5))) ++ ((s19_d_7_6 ++ (s19_d_7_7 ++ s19_d_7_8)) ++ (s19_d_7_9 ++ (s19_d_7_10 ++ s19_d_7_11)))) ++ (((s19_d_7_12 ++ (s19_d_7_13 ++ s19_d_7_14)) ++ (s19_d_7_15 ++ (s19_d_7_16 ++ s19_d_7_17))) ++ ((s19_d_7_18 ++ (s19_d_7_19 ++ s19_d_7_20)) ++ (s19_d_7_21 ++ (s19_d_7_22 ++ s19_d_7_23))))) ++ ((((s19_d_7_24 ++ (s19_d_7_25 ++ s19_d_7_26)) ++ (s19_d_7_27 ++ (s19_d_7_28 ++ s19_d_7_29))) ++ ((s19_d_7_30 ++ (s19_d_7_31 ++ s19_d_7_32)) ++ (s19_d_7_33 ++ (s19_d_7_34 ++ s19_d_7_35)))) ++ (((s19_d_7_36 ++ (s19_d_7_37 ++ s19_d_7_38)) ++ (s19_d_7_39 ++ (s19_d_7_40 ++ s19_d_7_41))) ++ ((s19_d_7_42 ++ (s19_d_7_43 ++ s19_d_7_44)) ++ ((s19_d_7_45 ++ s19_d_7_46) ++ (s19_d_7_47 ++ s19_d_7_48))))))
set_option maxRecDepth 16384 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19_l_7_0 (LevelN_append s19_l_7_1 s19_l_7_2)) (LevelN_append s19_l_7_3 (LevelN_append s19_l_7_4 s19_l_7_5))) (LevelN_append (LevelN_append s19_l_7_6 (LevelN_append s19_l_7_7 s19_l_7_8)) (LevelN_append s19_l_7_9 (LevelN_append s19_l_7_10 s19_l_7_11)))) (LevelN_append (LevelN_append (LevelN_append s19_l_7_12 (LevelN_append s19_l_7_13 s19_l_7_14)) (LevelN_append s19_l_7_15 (LevelN_append s19_l_7_16 s19_l_7_17))) (LevelN_append (LevelN_append s19_l_7_18 (LevelN_append s19_l_7_19 s19_l_7_20)) (LevelN_append s19_l_7_21 (LevelN_append s19_l_7_22 s19_l_7_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s19_l_7_24 (LevelN_append s19_l_7_25 s19_l_7_26)) (LevelN_append s19_l_7_27 (LevelN_append s19_l_7_28 s19_l_7_29))) (LevelN_append (LevelN_append s19_l_7_30 (LevelN_append s19_l_7_31 s19_l_7_32)) (LevelN_append s19_l_7_33 (LevelN_append s19_l_7_34 s19_l_7_35)))) (LevelN_append (LevelN_append (LevelN_append s19_l_7_36 (LevelN_append s19_l_7_37 s19_l_7_38)) (LevelN_append s19_l_7_39 (LevelN_append s19_l_7_40 s19_l_7_41))) (LevelN_append (LevelN_append s19_l_7_42 (LevelN_append s19_l_7_43 s19_l_7_44)) (LevelN_append (LevelN_append s19_l_7_45 s19_l_7_46) (LevelN_append s19_l_7_47 s19_l_7_48))))))
def s19_x_7 := toC16 s19_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_7 : 331 = s19_d_7.length := by decide +kernel
def s19_d_8_0 : List (List Nat) := [[w2,w3,w8,w6,w17,w51],[w2,w8,w6,w17,w51],[w372,w2,w3,w6,w17,w51],[w12,w2,w6,w17,w51],[w11,w2,w3,w6,w17,w51],[w2,w3,w6,w13,w17,w51],[w9,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_0 : LevelN true s19_T 8 s19_d_8_0 := levelStep_fast (nl := 331) (nx := s19_x_7) (decHints s19_P 402 [8139162644271219178,11749683938196116733,16880882191992678986,12592322672524439792,4598443634952449806,7274456349097800432,2281064771519509551,10032436075806265845,3396268614541325299,17526408542856102902,6863743611540414291,5440153048405279484,15347228920901290831,18338646673038244639,18410694302015627154,2292886638028680968,18360834005168737990,1653072451879430881,2805993810085605604,4677611586914398436,10348894694791201002,12273212041007132674,17598084172490910255,17766516860878320712,7418342621773655987,4945485065367109855,17603060098080882911,12618604298671088889,1005581761132136688,1254785604977550540,6946076108068425750,5002209831296919663,3234979275599535949,18248379927046145295,5417619451551760130,14933704246963227695,11727442814771660018,17492314296275226847,5535169326340685069,1007274881480449806,16203720621729832718,16089940555923765491,10007244141577828320,17153644246935003359,13659413873004575087,18180765555346503864,8002320712080076796,4688041234559135967,13009507642652903438,15417808403387440968,15900800460770703332,6176042347223960495,13066549686552235663,21941]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_1 : List (List Nat) := [[w125,w2,w3,w6,w17,w51],[w15,w2,w3,w6,w17,w51],[w2,w3,w6,w17,w24,w51],[w398,w2,w3,w6,w17,w51],[w138,w2,w3,w6,w17,w51],[w407,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_1 : LevelN true s19_T 8 s19_d_8_1 := levelStep_fast (nl := 331) (nx := s19_x_7) (decHints s19_P 380 [134855518010408255,8068469273667047265,2159171405095077514,8078884579769543520,15272906518130196436,2158626049895972911,13769212017418613904,7854804877561675536,7034389479443792351,1509569951376520127,13183243503083154283,2157757115790725599,2158841733189853057,13009507668469957809,17464476249724411720,9232906486045078057,13076350303013596151,14175074142885728689,5207562998028454138,2598001442495073924,3353140670112646324,1005626674387750538,17893397198612966436,16090079566666162717,8034672746607538752,9851777605968014988,2440847772594347592,16483770506595147339,5238965159997003504,18378941902638424543,17503243379143602717,12819579195055870749,2157971127139677620,2157497963974358819,8134700622797993779,16076596645322895839,5350035242047456817,9532014060428545071,3593642082641592756,17904833391705426041,11464787839317669945,16766973841008082804,2181324503281584704,4908344032724313258,13009584436162101476,3909651367014940232,11352312549888179903,18155334705604402827,6497132208011]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_2 : List (List Nat) := [[w247,w2,w3,w6,w17,w51],[w2,w3,w6,w1,w17,w51],[w22,w2,w3,w6,w17,w51],[w2,w3,w6,w17,w114,w51],[w37,w2,w3,w6,w17,w51],[w236,w2,w3,w6,w17,w51],[w2,w3,w184,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_2 : LevelN true s19_T 8 s19_d_8_2 := levelStep_fast (nl := 331) (nx := s19_x_7) (decHints s19_P 444 [2246104472195632779,4746613000649226802,17491490430316311229,4746595557081568029,17529768079079983295,13782338714516845656,2158202731805493433,2157761542575403797,11955003474586585909,1273110491017393402,1469613771098234356,17446372931918057951,4514752194534047343,5899461432494958751,1968599922715516697,2159503324934328799,12937487551464497125,16083230577676131832,7377423225572320353,2209191145930355727,9189183143151017462,10031965833455348976,5719829108744093547,2159687063634885360,5899491125469765379,2208276052455657121,12913516806810246646,18060122659157908982,16105082279281355440,8205422243974381601,16900505813543761075,9615712439351848577,1055165251692125998,9851772747572078072,17815388493443467403,17897832111545679697,2158455113803351837,584895169073111015,18059858775972198579,14626513874299448000,17803606705175491007,11916294407251526685,5546308843230636046,9358255004251815800,4071781294126784374,16085322556438941236,9358214216308112481,1058116314808727600,13021542724708142581,2890738021236976628,17632918341971128554,17325175084625405981,7853013171209564712,15928659006223909343,12806339443460370063,11738665356748987889,12860177591310884342,2158490244328780209,17417872267433276937,9183094972222023965,9313480743780]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_3 : List (List Nat) := [[w2,w3,w6,w17,w26,w51],[w189,w2,w3,w6,w17,w51],[w102,w2,w3,w6,w17,w51],[w2,w3,w231,w6,w17,w51],[w235,w2,w3,w6,w17,w51],[w2,w3,w6,w144,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_3 : LevelN true s19_T 8 s19_d_8_3 := levelStep_fast (nl := 331) (nx := s19_x_7) (decHints s19_P 407 [12613244987688043504,3351627963873405170,13011426556722316191,9049171976533369588,9982937549394371039,13155541751296920078,16733438842727424756,13704421731799211507,13297192323929566852,10511265253264242824,1047810252604706441,10054483980224166026,17368201871898516984,17726696856925107798,1253327492147701803,17503322876509101702,5124679345015150877,4657248706398844287,16763037690623816359,1974819336068824944,2284999141844629387,3318581658096125693,17835699143198768559,17457392454478053307,8205425510729295133,12114104318198019972,8500783019280844791,18036697122749750043,7230387727388063073,7329876540691710431,2159683551112156095,17772280524159486900,9358256495765210653,5442183124717201589,6873819641638599631,16769610109087377591,2734454227679789745,8010718592250819691,13279822218279828031,17549267676345355138,17559371562054262611,17632917663623066954,3941693239116860233,5434470959448716107,17541111006174564171,1005793714588172177,5037872072464069967,15850291824193379831,11751894682646552203,6882353580354034937,9004699564315113350,2662385901520158415,16769610108862162935,139365253]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8_4 : List (List Nat) := [[w145,w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8_4 : LevelN true s19_T 8 s19_d_8_4 := levelStep_fast (nl := 331) (nx := s19_x_7) (decHints s19_P 55 [17917642483930363976,16759566470251830045,3402671959807041008,13787963049257591287,16082891588033785476,9358249688490259553,16769204387561203896,2]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
def s19_d_8 : List (List Nat) := ((s19_d_8_0 ++ s19_d_8_1) ++ (s19_d_8_2 ++ (s19_d_8_3 ++ s19_d_8_4)))
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := (LevelN_append (LevelN_append s19_l_8_0 s19_l_8_1) (LevelN_append s19_l_8_2 (LevelN_append s19_l_8_3 s19_l_8_4)))
def s19_x_8 := toC16 s19_d_8
theorem s19_n_8 : 27 = s19_d_8.length := rfl
def s19_d_9 : List (List Nat) := [[w2,w3,w6,w17,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_9 : LevelN true s19_T 9 s19_d_9 := levelStep_fast (nl := 27) (nx := s19_x_8) (decHints s19_P 42 [11599829919536895194,18162930385555878671,15058420840573259762,12158277509241766906,17383686712332449823,10055220729358289746,287]) s19_cfg s19_l_8 s19_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 10 := lowSearch s19_B s19_l_9 (by decide +kernel)

def stop_T : Nat := 211131242110713598
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,35,43),(4,36,52),(5,6,38)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446744069414584320,10,[0,4,1,2,3],false) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
def stop_Z : List SliceD := [(18446744069414584320,10,[0,4,1,2,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,4,6,20,26,28,34,35,36,39,41,42,44,54,57],[0,8,16,24,32,38,40,43,45,46,47,48,52,58,59,61])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,16,64,1048576,67108864,268435456,17179869184,34359738368,68719476736,549755813888,2199023255552,4398046511104,17592186044416,18014398509481984,144115188075855872]
def stop_QM : List Nat := [1,256,65536,16777216,4294967296,274877906944,1099511627776,8796093022208,35184372088832,70368744177664,140737488355328,281474976710656,4503599627370496,288230376151711744,576460752303423488,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w2,w3,w6,w17,w51,w469]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [241632]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18235612831598838017
def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 0]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 38) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129507__k13

theorem PEqualNP.Outside.V_meta_129507__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18235612831598838017 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18235612831598838017 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129507__k13.upper, PEqualNP.Outside.V_meta_129507__k13.lower⟩
