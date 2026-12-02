import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129881__k13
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
def w0 : Nat := 17216961135462248174
def w1 : Nat := 17361641481138401520
def w2 : Nat := 12297829382473034410
def w3 : Nat := 2459565876494606882
def w4 : Nat := 14757395258967641292
def w5 : Nat := 16204198715729174752
def w6 : Nat := 15914838024376868060
def w7 : Nat := 11574427654092267680
def w8 : Nat := 5787213827046133840
def w9 : Nat := 11719107999768421026
def w10 : Nat := 723401728380766730
def w11 : Nat := 18082228416801733360
def w12 : Nat := 18229723555195321596
def w13 : Nat := 18374966859414961920
def w14 : Nat := 17364456273855836410
def w15 : Nat := 12153149036796881064
def w16 : Nat := 17940362863843014904
def w17 : Nat := 70932776479359228
def w18 : Nat := 17506321826814554866
def w19 : Nat := 18384537154654240546
def w20 : Nat := 18377781652132396810
def w21 : Nat := 2814792717434890
def w22 : Nat := 47851476196393130
def w23 : Nat := 12249977906276641280
def w24 : Nat := 868082074056920076
def w25 : Nat := 18432388630850633676
def w26 : Nat := 18442521884633399280
def w27 : Nat := 3674993371882992384
def w28 : Nat := 1080880403494997760
def w29 : Nat := 6076574518398440532
def w30 : Nat := 18158790778715962368
def w31 : Nat := 12288259087233755784
def w32 : Nat := 1084258154755919628
def w33 : Nat := 9847833801217706154
def w34 : Nat := 17577817561837401072
def w35 : Nat := 12295014589755599520
def w36 : Nat := 6147507294877799760
def w37 : Nat := 11577242446809702570
def w38 : Nat := 13889313184910721216
def w39 : Nat := 3472328296227680304
def w40 : Nat := 18085043209519168250
def w41 : Nat := 17294102948594384640
def w42 : Nat := 18446462603027742720
def w43 : Nat := 70369817935872250
def w44 : Nat := 18084767257870336000
def w45 : Nat := 10127619782104352904
def w46 : Nat := 1085086035472220160
def w47 : Nat := 18014673391583296000
def w48 : Nat := 361695345157406720
def w49 : Nat := 17723071912712929280
def w50 : Nat := 18085032171453214960
def w51 : Nat := 17723336826295808240
def w52 : Nat := 6148820867675914240
def w53 : Nat := 18374686483949813760
def w54 : Nat := 12659524727630441130
def w55 : Nat := 18379188984066604800
def w56 : Nat := 6124988953138320640
def w57 : Nat := 12297641735351828480
def w58 : Nat := 5497853135693827148
def w59 : Nat := 9838263505978427528
def w60 : Nat := 4919131752989213764
def w61 : Nat := 18428729679490842624
def w62 : Nat := 18429010879589711808
def w63 : Nat := 281200098869184
def w64 : Nat := 18378344610675883788
def w65 : Nat := 57421771435671756
def w66 : Nat := 13902824189954408688
def w67 : Nat := 14699973487531969536
def w68 : Nat := 17294086455919964160
def w69 : Nat := 67555025218437360
def w70 : Nat := 18446687779573189836
def w71 : Nat := 6147694899044089600
def w72 : Nat := 12297848144321839104
def w73 : Nat := 18442521884617670400
def w74 : Nat := 17361429550272098352
def w75 : Nat := 18445242875248640000
def w76 : Nat := 12297829382461893120
def w77 : Nat := 18442240478376099840
def w78 : Nat := 18442293461092663296
def w79 : Nat := 12297641778301501450
def w80 : Nat := 12297698060984647680
def w81 : Nat := 18422817858858843904
def w82 : Nat := 12297698056689680384
def w83 : Nat := 18422817854563876608
def w84 : Nat := 4503595332403200
def w85 : Nat := 18442293461076934656
def w86 : Nat := 70369817935216880
def w87 : Nat := 17361641477096079360
def w88 : Nat := 18422818335600213760
def w89 : Nat := 6147694899049332720
def w90 : Nat := 12252792698994076170
def w91 : Nat := 18446744069414584320
def w92 : Nat := 12299049174648750080
def w93 : Nat := 2814792727920810
def w94 : Nat := 6148895926524396612
def w95 : Nat := 18442465603366210560
def w96 : Nat := 17216961134889585868
def w97 : Nat := 18085043209350738160
def w98 : Nat := 18442240478360371200
def w99 : Nat := 1085155575035068416
def w100 : Nat := 12297829379609722880
def w101 : Nat := 14754017508565516272
def w102 : Nat := 18442428082547589120
def w103 : Nat := 6147507297740455920
def w104 : Nat := 18446744073692839680
def w105 : Nat := 12297923181695533040
def w106 : Nat := 18442521880339415040
def w107 : Nat := 18445242875264368640
def w108 : Nat := 3688504376926679856
def w109 : Nat := 12297848140026884912
def w110 : Nat := 13889313181676863488
def w111 : Nat := 3688504376923534080
def w112 : Nat := 12295014589745113600
def w113 : Nat := 225176545447116
def w114 : Nat := 3602876279344332
def w115 : Nat := 264913598607600
def w116 : Nat := 14754017507694136320
def w117 : Nat := 6151653278359687216
def w118 : Nat := 4275107383947312
def w119 : Nat := 18398836999161498820
def w120 : Nat := 12294883266835526448
def w121 : Nat := 18442505391958978800
def w122 : Nat := 4278470326616064
def w123 : Nat := 18442518586098515184
def w124 : Nat := 47907070253085498
def w125 : Nat := 12297698056689693488
def w126 : Nat := 18445843354639715532
def w127 : Nat := 17361588498421838064
def w128 : Nat := 18446515585744318512
def w129 : Nat := 18377781652131741440
def w130 : Nat := 17723342341202247680
def w131 : Nat := 281470681743360
def w132 : Nat := 6148820870539182080
def w133 : Nat := 18446515581449404416
def w134 : Nat := 17364456269812858880
def w135 : Nat := 18446687779573137408
def w136 : Nat := 18446674568253734912
def w137 : Nat := 18398611856975790080
def w138 : Nat := 12297652773417781770
def w139 : Nat := 18446479155831767040
def w140 : Nat := 3472328299461538032
def w141 : Nat := 3688504380361867248
def w142 : Nat := 14974415773995368448
def w143 : Nat := 18379189048490131200
def w144 : Nat := 1085102592318504960
def w145 : Nat := 264913582878960
def w146 : Nat := 281406257299440
def w147 : Nat := 12297818344407081120
def w148 : Nat := 17361588498421825728
def w149 : Nat := 18442465603381939392
def w150 : Nat := 48132195258925050
def w151 : Nat := 56281251459888
def w152 : Nat := 723401731075648170
def w153 : Nat := 6149102336926023680
def w154 : Nat := 3689348813882916864
def w155 : Nat := 71776119077928960
def w156 : Nat := 13455119822572105776
def w157 : Nat := 13455272145557925936
def w158 : Nat := 12320347721359687920
def w159 : Nat := 12297917684137390320
def w160 : Nat := 13455119819439341568
def w161 : Nat := 12294826985573580800
def w162 : Nat := 187647121205930
def w163 : Nat := 18446709855705088192
def w164 : Nat := 16204198715190198464
def w165 : Nat := 18420003542883434240
def w166 : Nat := 18446639212082954240
def w167 : Nat := 6510615557953351920
def w168 : Nat := 11574427651397386240
def w169 : Nat := 17723248521936568320
def w170 : Nat := 3472328295419215872
def w171 : Nat := 5787213829741015280
def w172 : Nat := 18422553765614718720
def w173 : Nat := 12295014586892943360
def w174 : Nat := 18446650250148904960
def w175 : Nat := 18442428082531860480
def w176 : Nat := 12295108388978753520
def w177 : Nat := 2459021677795750704
def w178 : Nat := 14970193588393135872
def w179 : Nat := 6148895929387699404
def w180 : Nat := 6148909175066849520
def w181 : Nat := 18374967954631622400
def w182 : Nat := 12249978636421081770
def w183 : Nat := 6151635620306288640
def w184 : Nat := 17216398176346229964
def w185 : Nat := 14970193589198454528
def w186 : Nat := 281406257299200
def w187 : Nat := 17365863605790044400
def w188 : Nat := 18445336677334449920
def w189 : Nat := 18445055228127477760
def w190 : Nat := 6147507297724727040
def w191 : Nat := 17216398176916664012
def w192 : Nat := 5787213827056619760
def w193 : Nat := 3002396888268800
def w194 : Nat := 6147507294872556800
def w195 : Nat := 12299236754509987840
def w196 : Nat := 12295014632694786730
def w197 : Nat := 18442293461092675632
def w198 : Nat := 18442293456798744576
def w199 : Nat := 3476550484494385152
def w200 : Nat := 3530593616420352048
def w201 : Nat := 13452457355156437552
def w202 : Nat := 6151635617454161920
def w203 : Nat := 18443647853249495040
def w204 : Nat := 18442293461080092720
def w205 : Nat := 3002396899453610
def w206 : Nat := 3476550420891906096
def w207 : Nat := 47850789001625610
def w208 : Nat := 6149046009861622980
def w209 : Nat := 18446687775278235648
def w210 : Nat := 12297641775438233600
def w211 : Nat := 18446727516610621680
def w212 : Nat := 6151710710662382796
def w213 : Nat := 18443872995435203652
def w214 : Nat := 18374967890207113200
def w215 : Nat := 18446518944408797184
def w216 : Nat := 18446674533894045888
def w217 : Nat := 18446538211632039108
def w218 : Nat := 12252868307598372558
def w219 : Nat := 1085367505901322240
def w220 : Nat := 18422817648405446400
def w221 : Nat := 12297698059552961338
def w222 : Nat := 18446687788163137536
def w223 : Nat := 12294826985584066560
def w224 : Nat := 6151723921981788400
def w225 : Nat := 4487038250250480
def w226 : Nat := 12295102894272740080
def w227 : Nat := 18446124829617540300
def w228 : Nat := 264913593364720
def w229 : Nat := 3096220448849920
def w230 : Nat := 12295108391830880000
def w231 : Nat := 12297923203170304000
def w232 : Nat := 17213020425643159040
def w233 : Nat := 17216961131453612032
def w234 : Nat := 6151917086693130240
def w235 : Nat := 18445242870970449920
def w236 : Nat := 12299330578053857280
def w237 : Nat := 12299236775968112640
def w238 : Nat := 12294826985584765610
def w239 : Nat := 900719066480640
def w240 : Nat := 18401426606743552000
def w241 : Nat := 71776995251257548
def w242 : Nat := 14757395255531667456
def w243 : Nat := 14902075604643794638
def w244 : Nat := 227384158637774
def w245 : Nat := 14902075601174134784
def w246 : Nat := 12297641735351872170
def w247 : Nat := 18443647853259980800
def w248 : Nat := 17723353379268198400
def w249 : Nat := 3544670675853639680
def w250 : Nat := 723390690314813440
def w251 : Nat := 723401728212336640
def w252 : Nat := 18443929280976060160
def w253 : Nat := 48132216722554880
def w254 : Nat := 12297641732488560640
def w255 : Nat := 71777214277877760
def w256 : Nat := 18446462598732840960
def w257 : Nat := 17723288258805613764
def w258 : Nat := 723672160996559370
def w259 : Nat := 723671950543224782
def w260 : Nat := 723455814735495168
def w261 : Nat := 13891565015850287104
def w262 : Nat := 3511171843022794800
def w263 : Nat := 47850746051952640
def w264 : Nat := 14754017507706719424
def w265 : Nat := 45317402541490160
def w266 : Nat := 14766965554204691660
def w267 : Nat := 18398611856986931200
def w268 : Nat := 47851476185251840
def w269 : Nat := 18446463333172183040
def w270 : Nat := 3511172435719237680
def w271 : Nat := 18388477864458649392
def w272 : Nat := 18446479160126668800
def w273 : Nat := 17216923606038006988
def w274 : Nat := 18397204482091909120
def w275 : Nat := 18397485888349208560
def w276 : Nat := 13455119820247806000
def w277 : Nat := 17361376567555522560
def w278 : Nat := 12252792696141250560
def w279 : Nat := 18374967950353367040
def w280 : Nat := 17361376567555584240
def w281 : Nat := 58266209237336064
def w282 : Nat := 4222189075169280
def w283 : Nat := 12320160764286075120
def w284 : Nat := 52986758885616
def w285 : Nat := 12299049171796623360
def w286 : Nat := 14758239693346701312
def w287 : Nat := 18446462663157350400
def w288 : Nat := 6193951373273333760
def w289 : Nat := 12302145541138677808
def w290 : Nat := 12297642766143979760
def w291 : Nat := 71776183485726720
def w292 : Nat := 18377781652142882730
def w293 : Nat := 18442521678474969024
def w294 : Nat := 17723071912881356800
def w295 : Nat := 17364456273855181040
def w296 : Nat := 18085032171284787440
def w297 : Nat := 262705969679564
def w298 : Nat := 17213020425085308096
def w299 : Nat := 6872211560685568000
def w300 : Nat := 18084855562229575920
def w301 : Nat := 1080880407521591040
def w302 : Nat := 18446473641093693440
def w303 : Nat := 18397485201164926960
def w304 : Nat := 187647121162240
def w305 : Nat := 1083695196211777280
def w306 : Nat := 281105609588480
def w307 : Nat := 6149008517660344320
def w308 : Nat := 17348130476094714048
def w309 : Nat := 17361652519204352240
def w310 : Nat := 8463724061724192816
def w311 : Nat := 15987159433075477708
def w312 : Nat := 17723336826464235760
def w313 : Nat := 18420003886480818160
def w314 : Nat := 1098613597359046656
def w315 : Nat := 18446462817776173056
def w316 : Nat := 723578337436019370
def w317 : Nat := 12297818341543772160
def w318 : Nat := 18446727512315658240
def w319 : Nat := 12297652770554511360
def w320 : Nat := 18446650207199232000
def w321 : Nat := 18442240478376165360
def w322 : Nat := 18446649562954137600
def w323 : Nat := 12297642419683328000
def w324 : Nat := 6148821214136566000
def w325 : Nat := 18446463633819894000
def w326 : Nat := 12297642422546596000
def w327 : Nat := 18388477864455503616
def w328 : Nat := 4222124667371520
def w329 : Nat := 18442520853841248240
def w330 : Nat := 1085139018188795952
def w331 : Nat := 18374967065573392176
def w332 : Nat := 52982716575792
def w333 : Nat := 8463671079007617024
def w334 : Nat := 67553994426286080
def w335 : Nat := 18446515582257868848
def w336 : Nat := 3530593615598321664
def w337 : Nat := 3530593616406786096
def w338 : Nat := 18378908608601456640
def w339 : Nat := 56294136348672
def w340 : Nat := 18442465603381952496
def w341 : Nat := 187604171532960
def w342 : Nat := 6151729482521640960
def w343 : Nat := 12295014589756254890
def w344 : Nat := 3688504376067883008
def w345 : Nat := 18442521944763924480
def w346 : Nat := 18446518884279202608
def w347 : Nat := 225125005839552
def w348 : Nat := 17207953798766456526
def w349 : Nat := 4955161099772380356
def w350 : Nat := 18445843354642861260
def w351 : Nat := 12252792698993420800
def w352 : Nat := 3688504388952784896
def w353 : Nat := 723578337435978250
def w354 : Nat := 3002396888924170
def w355 : Nat := 18379189044211875840
def w356 : Nat := 3689345503322124336
def w357 : Nat := 12249978593482549930
def w358 : Nat := 18445242875259824810
def w359 : Nat := 6147413492786790400
def w360 : Nat := 66429108131463404
def w361 : Nat := 17072280785811144704
def w362 : Nat := 17072280789786094828
def w363 : Nat := 18420003542893920160
def w364 : Nat := 18420003538605178880
def w365 : Nat := 26740530809405440
def w366 : Nat := 45036683478958240
def w367 : Nat := 6872211557990727680
def w368 : Nat := 6872316418017198080
def w369 : Nat := 6872295447291972684
def w370 : Nat := 57984729979158734
def w371 : Nat := 18377781647853486080
def w372 : Nat := 68962421561098240
def w373 : Nat := 18443929276697804800
def w374 : Nat := 18446473641093696010
def w375 : Nat := 723672160828129280
def w376 : Nat := 3544668468240449536
def w377 : Nat := 18446742978492890880
def w378 : Nat := 281251638476748
def w379 : Nat := 12297828652328593920
def w380 : Nat := 13898320521606512864
def w381 : Nat := 14766965550768717824
def w382 : Nat := 18446463290222510240
def w383 : Nat := 18446462645977415690
def w384 : Nat := 18398893323373772800
def w385 : Nat := 18446463333172183210
def w386 : Nat := 47851433246720160
def w387 : Nat := 11574427654260697770
def w388 : Nat := 47850746051952810
def w389 : Nat := 16204163393918124224
def w390 : Nat := 66991920646062284
def w391 : Nat := 17216923602029379584
def w392 : Nat := 70369774986199280
def w393 : Nat := 18085032167242465280
def w394 : Nat := 5787390436101386480
def w395 : Nat := 18398893327652028160
def w396 : Nat := 13511005043687472
def w397 : Nat := 1030792151280
def w398 : Nat := 14974415777431342284
def w399 : Nat := 17294087486712115440
def w400 : Nat := 264917625139440
def w401 : Nat := 17361652519204354810
def w402 : Nat := 18374967589559402410
def w403 : Nat := 66992066672722124
def w404 : Nat := 18374967589559402240
def w405 : Nat := 11574515955925053680
def w406 : Nat := 67555025202708480
def w407 : Nat := 18084954904823070720
def w408 : Nat := 723578337267548160
def w409 : Nat := 71777149870080240
def w410 : Nat := 17361658034195005440
def w411 : Nat := 280581623578416
def w412 : Nat := 18388477860177248256
def w413 : Nat := 18433233064374042624
def w414 : Nat := 71776325236359216
def w415 : Nat := 18446691086698020864
def w416 : Nat := 9982943849330245632
def w417 : Nat := 18433233068652297984
def w418 : Nat := 18446691090992922624
def w419 : Nat := 18442520853841248000
def w420 : Nat := 71776119061217280
def w421 : Nat := 17361641274979971264
def w422 : Nat := 18446743850371252224
def w423 : Nat := 17361376773713952816
def w424 : Nat := 13511009082863856
def w425 : Nat := 18446743854666153984
def w426 : Nat := 17348130476097859824
def w427 : Nat := 67554819060007104
def w428 : Nat := 11574438692158220970
def w429 : Nat := 17361601744100969676
def w430 : Nat := 17361588494379515904
def w431 : Nat := 1085086039514480640
def w432 : Nat := 17361588498674470092
def w433 : Nat := 17294086662078394416
def w434 : Nat := 71776995234545664
def w435 : Nat := 18374967074180038656
def w436 : Nat := 18446743854649507584
def w437 : Nat := 18374967078458294016
def w438 : Nat := 4222124651642880
def w439 : Nat := 18229670572478745804
def w440 : Nat := 14974412466062085324
def w441 : Nat := 17361376567808163840
def w442 : Nat := 14771750482783227084
def w443 : Nat := 12297923184558800890
def w444 : Nat := 2814795580091050
def w445 : Nat := 18442240478377082880
def w446 : Nat := 18446687778714209484
def w447 : Nat := 18446742978476179200
def w448 : Nat := 281410551218160
def w449 : Nat := 17216398176918761196
def w450 : Nat := 14757958217511128270
def w451 : Nat := 12297829339523361440
def w452 : Nat := 3689348801857008432
def w453 : Nat := 14758239683897969868
def w454 : Nat := 14758239696782675148
def w455 : Nat := 18446462667452252160
def w456 : Nat := 12252792699004562090
def w457 : Nat := 18446727516357980400
def w458 : Nat := 14766402595663432940
def w459 : Nat := 18446462809186172976
def w460 : Nat := 14770906057852898508
def w461 : Nat := 3689292726763978800
def w462 : Nat := 18446463629524992000
def w463 : Nat := 12297828695278266890
def w464 : Nat := 18433176980687932620
def w465 : Nat := 18446463629540720880
def w466 : Nat := 70932570320928972
def w467 : Nat := 18229670568234319872
def w468 : Nat := 4223219867320320
def w469 : Nat := 18442520853825519360
def w470 : Nat := 1085350949055099120
def w471 : Nat := 71777149853368320
def w472 : Nat := 58266196366000332
def w473 : Nat := 14974412462575583232
def w474 : Nat := 723390693009697450
def w475 : Nat := 18442521949042179840
def w476 : Nat := 14902075605182770926
def w477 : Nat := 18420003542894575530
def w478 : Nat := 228487965232332
def w479 : Nat := 58266209250705612
def w480 : Nat := 13902823983795978432
def w481 : Nat := 14771750479343910912
def w482 : Nat := 11577242403860029600
def w483 : Nat := 17365863601746739200
def w484 : Nat := 768437724664957450
def w485 : Nat := 47850748904123050
def w486 : Nat := 17361588497613373632
def w487 : Nat := 71776995247915212
def w488 : Nat := 12297818344238653600
def w489 : Nat := 71777149869097200
def w490 : Nat := 12297652770722941450
def w491 : Nat := 18374967890222841840
def w492 : Nat := 11574251045037015040
def w493 : Nat := 14766965554206919918
def w494 : Nat := 17316604797659443280
def w495 : Nat := 18398892593229332480
def w496 : Nat := 18422817605466914560
def w497 : Nat := 14757432788391882478
def w498 : Nat := 17361464872083148880
def w499 : Nat := 18446556422293422080
def w500 : Nat := 18446743854666219468
def w501 : Nat := 18432388626559008768
def w502 : Nat := 14355442855575552
def w503 : Nat := 12297791853048793224
def w504 : Nat := 1085099281151364108
def w505 : Nat := 18446744009285042160
def w506 : Nat := 17361376563513262080
def w507 : Nat := 1085086035219578880
def w508 : Nat := 17361640450346250240
def w509 : Nat := 1085102528146640640
def w510 : Nat := 18446742974197923840
def w511 : Nat := 187649984473770
def w512 : Nat := 17361658038237327600

def s0_T : Nat := 2170205185142300190
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16]
def s0_QM : List Nat := [1,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w2,w0,w1],[w0,w1],[w3,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 3182967604875373612
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32]
def s1_QM : List Nat := [1,2,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w4,w5],[w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w4,w0,w1],[w3,w4,w1],[w7,w4,w1],[w8,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 7957419012188434030
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32,64]
def s2_QM : List Nat := [1,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[1,0,2,3]]
def s2_d_1 : List (List Nat) := [[w9,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w7,w2,w4],[w10,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12801]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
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
def s3_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 552825289704212396
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (1085102592571150095,4,[1,3,0],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_4 : SliceProp true s4_R s4_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,4,[1,3,0],false),(14757395258967641292,3,[3,2,0],true),(71777214294589695,3,[0,1,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_4
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(0,1,2)]),(1,[(2,0,1)]),(0,[(1,0,1)]),(1,[(0,0,2)]),(0,[(2,0,1)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128,256,512,1024]
def s4_QM : List Nat := [1,2,16,64,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,2,3,0,7,4,5,13,10,11,8,6,12,9,14,16],[17,18,19,15,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44]]
def s4_d_3 : List (List Nat) := [[w2,w11,w12,w13],[w2,w14,w12,w13],[w15,w16,w12,w13],[w17,w15,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [4]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 4 = s4_d_3.length := rfl
def s4_d_4_0 : List (List Nat) := [[w2,w4,w1,w18,w13],[w2,w4,w1,w13,w19],[w2,w4,w1,w13,w20],[w21,w2,w4,w1,w13],[w22,w10,w4,w1,w13],[w2,w4,w1,w11,w13],[w23,w2,w1,w12,w13],[w24,w23,w2,w1,w13],[w23,w2,w4,w1,w25],[w23,w2,w4,w1,w26],[w2,w4,w1,w14,w13],[w22,w2,w1,w12,w13],[w22,w24,w2,w1,w13],[w22,w2,w4,w1,w25],[w22,w27,w2,w4,w1],[w22,w2,w4,w1,w26],[w22,w28,w2,w4,w1],[w15,w2,w4,w1,w13],[w15,w4,w1,w13],[w17,w2,w4,w1,w13],[w15,w2,w1,w12,w13],[w15,w1,w12,w13],[w29,w1,w12,w13],[w2,w1,w30,w12,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_0 : LevelN true s4_T 4 s4_d_4_0 := levelStep_fast (nl := 4) (nx := s4_x_3) (decHints s4_P 51 [12916773663894017538,1885359681409389360,16461265923201885200,573260832]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_1 : List (List Nat) := [[w17,w2,w1,w12,w13],[w31,w2,w4,w1,w13],[w32,w2,w4,w1,w13],[w33,w2,w4,w1,w13],[w33,w4,w1,w13],[w2,w4,w1,w34,w13],[w35,w2,w4,w1,w13],[w35,w4,w1,w13,w26],[w35,w4,w1,w13],[w36,w4,w1,w13,w26],[w37,w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_1 : LevelN true s4_T 4 s4_d_4_1 := levelStep_fast (nl := 4) (nx := s4_x_3) (decHints s4_P 12 [4049511291494919]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4 : List (List Nat) := (s4_d_4_0 ++ s4_d_4_1)
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := (LevelN_append s4_l_4_0 s4_l_4_1)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 35 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := [[w3,w2,w4,w1,w13],[w10,w2,w4,w1,w13],[w23,w2,w4,w1,w13],[w22,w2,w4,w1,w13],[w2,w4,w1,w12,w13],[w2,w1,w12,w13],[w24,w2,w1,w13],[w2,w4,w1,w13,w25],[w27,w2,w4,w1,w13],[w2,w4,w1,w13,w26],[w28,w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 35) (nx := s4_x_4) (decHints s4_P 233 [1022407902742253104,8193511181293519362,1162495300572668693,6578410015859873163,8768792286824215915,13452502035583775537,13925167498849533115,72389660023921696,1014454657051787778,336438144639585340,89511774843429134,2167000746945536286,2440989633627777824,13983169006215962912,3293538783224409034,4597838557320577536,1517169924287696183,1014719627994026261,4648214453]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 11 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 11) (nx := s4_x_5) (decHints s4_P 26 [4252369033928718384,1707263405923283083,155]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 7668058320836127338
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,8,32,64]
def s5_QM : List Nat := [1,4,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,3,1,2,5]]
def s5_d_1 : List (List Nat) := [[w2,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w2,w38,w4],[w2,w38],[w24,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 3 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 3) (nx := s5_x_2) (decHints s5_P 5 [274960]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 7378697629483820646
def s6_R : List Nat := [0,1]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4]
def s6_QM : List Nat := [1,8]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 2 2 4 5 15 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_1 : List (List Nat) := [[w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 2 := lowSearch s6_B s6_l_1 (by decide +kernel)

def s7_T : Nat := 3238137542137097456
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (14757395258967641292,2,[2,3],false) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,1,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,2,[2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,64,128,1024,2048,8192]
def s7_QM : List Nat := [1,2,4,8,256,512,4096,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 5 5 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,1,3,5,4,6,7,8]]
def s7_d_3 : List (List Nat) := [[w2,w4,w1,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [3]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w2,w38,w4,w1,w13],[w2,w4,w1,w12,w13],[w24,w2,w4,w1,w13],[w39,w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 1) (nx := s7_x_3) (decHints s7_P 12 [35528527446786]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 4 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 4) (nx := s7_x_4) (decHints s7_P 15 [1762669069537772032,126]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 434041037028460038
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4]
def s8_QM : List Nat := [1,8,16,32,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w40,w12],[w10,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w2,w1,w12],[w10,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12306]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 502721979333871354
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,32,64,128,512,1024]
def s9_QM : List Nat := [1,4,256,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_5 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 15 [16226770852801160160,7713]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 4485090715960753726
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32]
def s10_QM : List Nat := [1,64,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 5 3 8 4681 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,0,3,2]]
def s10_d_1 : List (List Nat) := [[w4,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w4,w0,w1],[w10,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 1 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [801]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 3327647950551526958
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32]
def s11_QM : List Nat := [1,16,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_2 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 3 := lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T : Nat := 465566715463730806
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (71777214294589695,4,[2,0,1],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (1085102592571150095,2,[0,1],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(71777214294589695,4,[2,0,1],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false),(1085102592571150095,2,[0,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(1,0,1)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,16,32,64,512,1024]
def s12_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,3,4,1,7,5,6,11,10,8]]
def s12_d_3 : List (List Nat) := [[w2,w6,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [3]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 1 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w2,w4,w0,w1,w13],[w2,w4,w1,w40,w13],[w39,w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 1) (nx := s12_x_3) (decHints s12_P 7 [51724385]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 18 [732153662550385009,1118]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 1079191527864536826
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s13_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1504]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 3237011625050123500
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s14_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1504]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 12465028069888666876
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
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
def s15_d_3 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 12304021926451391168
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s16_B s3_B s3_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,128,512,2048,8192,32768]
def s16_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 3381691970726276846
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s17_B s11_B s11_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s17_QM : List Nat := [1,16,256,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 12163282290579646668
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s18_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 465834979121101426
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,7,[3,2,0,4],false) := mkSlice (w := 2) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (1085102592571150095,6,[3,4,0,1],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (71777214294589695,5,[2,4,0,1],false) := mkSlice (w := 0) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (6148914691236517205,5,[1,2,4,3],false) := mkSlice (w := 0) s19_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (71776119077928960,4,[2,0,1],false) := mkSlice (w := 16) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (4222189076152335,4,[4,0,1],false) := mkSlice (w := 0) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SliceProp true s19_R s19_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_12 : SliceProp true s19_R s19_T (868082074056920076,4,[3,4,0],false) := mkSlice (w := 2) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_13 : SliceProp true s19_R s19_T (4919131752989213764,4,[2,4,3],false) := mkSlice (w := 2) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_14 : SliceProp true s19_R s19_T (281470681808895,4,[3,2,0,1],false) := mkSlice (w := 0) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_15 : SliceProp true s19_R s19_T (17361641481138401520,4,[4,0,1,3],true) := mkSlice (w := 4) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_16 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_17 : SliceProp true s19_R s19_T (12297829382473034410,4,[4,1,2,3],true) := mkSlice (w := 1) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_18 : SliceProp true s19_R s19_T (6148820867675914240,3,[1,2,3],false) := mkSlice (w := 16) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_19 : SliceProp true s19_R s19_T (11574427654092267680,3,[4,1,3],true) := mkSlice (w := 5) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_20 : SliceProp true s19_R s19_T (13889313184910721216,3,[4,0,3],true) := mkSlice (w := 6) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_21 : SliceProp true s19_R s19_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_22 : SliceProp true s19_R s19_T (225176545447116,3,[3,2,0],false) := mkSlice (w := 2) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_23 : SliceProp true s19_R s19_T (1095216660735,3,[2,0,1],false) := mkSlice (w := 0) s19_B s11_B s11_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,7,[3,2,0,4],false),(1085102592571150095,6,[3,4,0,1],false),(18374966859414961920,6,[0,1,2,4],false),(18446462603027742720,6,[0,1,2,3],false),(71777214294589695,5,[2,4,0,1],false),(6148914691236517205,5,[1,2,4,3],false),(6124988953138320640,4,[1,2,4],false),(18374686483949813760,4,[0,1,2],false),(71776119077928960,4,[2,0,1],false),(1080880403494997760,4,[0,1,4],false),(4222189076152335,4,[4,0,1],false),(14699973487531969536,4,[0,2,4],false),(868082074056920076,4,[3,4,0],false),(4919131752989213764,4,[2,4,3],false),(281470681808895,4,[3,2,0,1],false),(17361641481138401520,4,[4,0,1,3],true),(3689348814741910323,4,[0,2,3,4],false),(12297829382473034410,4,[4,1,2,3],true),(6148820867675914240,3,[1,2,3],false),(11574427654092267680,3,[4,1,3],true),(13889313184910721216,3,[4,0,3],true),(3674993371882992384,3,[0,2,4],false),(225176545447116,3,[3,2,0],false),(1095216660735,3,[2,0,1],false)]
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
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(0,[(1,1,2)]),(3,[(1,0,2)]),(0,[(3,2,3)]),(10,[(2,0,1)]),(10,[(1,0,1)]),(0,[(3,1,3)]),(0,[(3,1,3),(3,4,0)]),(0,[(0,0,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,4,5,6,9,11,12,13,14,15,17,18,20,21,22,25,26],[0,2,3,7,8,10,16,19,23,24,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,16,32,64,512,2048,4096,8192,16384,32768,131072,262144,1048576,2097152,4194304,33554432,67108864]
def s19_QM : List Nat := [1,4,8,128,256,1024,65536,524288,8388608,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 32 32 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[1,4,2,5,3,6,8,0,7,14,10,9,15,13,19,17],[12,20,16,11,24,32,33,18,39,21,23,34,26,29,27,28],[35,36,37,38,40,43,31,22,30,25,41,42,44,45,46,47]]
def s19_d_5 : List (List Nat) := [[w2,w4,w41,w40,w42],[w43,w2,w4,w1,w44,w42],[w45,w2,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 16 [8887196404102609771,1013263846267]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 3 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w28,w2,w4,w40,w13,w42],[w46,w2,w4,w40,w13,w42],[w2,w4,w1,w47,w40,w42],[w2,w4,w1,w47,w42],[w43,w2,w4,w1,w40,w42],[w2,w4,w1,w44,w40,w13,w42],[w2,w4,w1,w44,w13,w42],[w48,w2,w4,w1,w13,w42],[w2,w4,w1,w49,w13,w42],[w2,w4,w1,w50,w13,w42],[w2,w4,w1,w51,w13,w42],[w52,w2,w4,w1,w53,w13],[w2,w54,w4,w1,w13,w42],[w46,w2,w4,w1,w55,w42],[w46,w2,w4,w41,w1,w42],[w2,w4,w41,w1,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 3) (nx := s19_x_5) (decHints s19_P 387 [11529833124623241395,1959719657825088779,12806622450619364123,795730014359301025,13063653523109187099,1975850642588699472,18096960537204779803,1204050218353761126,7052931316402447678,1886535321234039070,12803932799704019173,12803933133157742256,1998467119263627403,14742387667336446025,5408419778154672176,1265760608152172409,8265006932994011369,1809198121003169579,16334626505874420002,10457949413844659056,1979248490604247296,14644632878049205911,2473336166322977092,12806430041104005174,8896662536652634513,5497773918341104704,9694116445001454517,4292748528966140081,830958690351420345,4313470430412710326,11581758098404096875,9827059586297849990,1753636374]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 16 = s19_d_6.length := rfl
def s19_d_7_0 : List (List Nat) := [[w2,w4,w1,w40,w13,w42],[w10,w2,w4,w1,w13,w42],[w23,w2,w4,w1,w13,w42],[w56,w2,w4,w1,w13,w42],[w57,w2,w4,w1,w13,w42],[w52,w2,w4,w1,w13,w42],[w28,w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_0 : LevelN true s19_T 7 s19_d_7_0 := levelStep_fast (nl := 16) (nx := s19_x_6) (decHints s19_P 398 [16154940295404173747,338697088176010546,12805804788525433520,6600970402893821369,913020027486995200,10122994797570577857,16166333709502301211,3544385868908662320,16401041341157552690,5635466643997852338,16166562957941952992,3104975817275481685,1445112398966006017,11579285791487964692,7053220206551638202,5868595902421214856,1445112398965985537,3323978910432310548,9827384401624519507,16361086936955624998,64172103652569968,16473661885231866643,4748234650497723187,10505973427984255374,5931628612901985456,3797426407559348578,12876287095015166795,16457655101324354227,1373053288271727298,1013837819364710158,770119614541992980,7053232979016016398,530299646510728]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_1 : List (List Nat) := [[w46,w2,w4,w1,w13,w42],[w2,w4,w1,w53,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_1 : LevelN true s19_T 7 s19_d_7_1 := levelStep_fast (nl := 16) (nx := s19_x_6) (decHints s19_P 126 [12882885099017550649,15570637171650419573,3174480084067320354,9827101480689818459,16149422865368751686,13571796618780401732,2387210271519192485,1013515115649229854,2183054078075410455,3039439237725389057,35937828]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7 : List (List Nat) := (s19_d_7_0 ++ s19_d_7_1)
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := (LevelN_append s19_l_7_0 s19_l_7_1)
def s19_x_7 := toC16 s19_d_7
theorem s19_n_7 : 9 = s19_d_7.length := rfl
def s19_d_8 : List (List Nat) := [[w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := levelStep_fast (nl := 9) (nx := s19_x_7) (decHints s19_P 28 [14249988183108026855,290693422295532614,37919963]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 9 := lowSearch s19_B s19_l_8 (by decide +kernel)

def s20_T : Nat := 265708718764588204
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,7,[3,1,2,4],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,7,[3,1,2,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,7,10,11,12,13,14,15,16,17,18,19,21,23,24,25],[0,1,4,6,8,9,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,32,128,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608,16777216,33554432]
def s20_QM : List Nat := [1,2,16,64,256,512,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_7 : List (List Nat) := [[w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [118752]) s20_cfg (LevelN_nil true s20_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 503847896420845310
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s21_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s21_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s21_B s11_B s11_L (by decide +kernel)
def s21_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s21_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2,4,3]]
def s21_d_4 : List (List Nat) := [[w2,w4,w0,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [2]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 1 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 1) (nx := s21_x_4) (decHints s21_P 14 [2167322265482445362,480]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 3454313622836097008
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s22_B s2_B s2_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[2,3,1],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[4,5,6,7,8,9,10,11,13],[0,1,2,3,12,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,32,64,128,256,512,1024,2048,8192]
def s22_QM : List Nat := [1,2,4,8,4096,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [2784]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 12681204150587666428
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s23_B s10_B s10_L (by decide +kernel)
def s23_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,13,15],[0,1,12,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,8192,32768]
def s23_QM : List Nat := [1,2,4096,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 15 12 4 16 18764998447377 281474976710655 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [1504]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 13599952493558414524
def s24_R : List Nat := [0,1,2]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,128]
def s24_QM : List Nat := [1,2,64]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 7 5 3 8 4681 32767 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,0,2,3]]
def s24_d_1 : List (List Nat) := [[w58,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_1 : LevelN true s24_T 1 s24_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 0) rfl rfl (by decide +kernel)
def s24_x_1 := toC16 s24_d_1
theorem s24_n_1 : 1 = s24_d_1.length := rfl
def s24_d_2 : List (List Nat) := [[w59,w4,w1],[w60,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_2 : LevelN true s24_T 2 s24_d_2 := levelStep_fast (nl := 1) (nx := s24_x_1) (decHints s24_P 1 [0]) s24_cfg s24_l_1 s24_n_1 rfl (by decide +kernel)
def s24_x_2 := toC16 s24_d_2
theorem s24_n_2 : 2 = s24_d_2.length := rfl
def s24_d_3 : List (List Nat) := [[w2,w4,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 2) (nx := s24_x_2) (decHints s24_P 4 [12801]) s24_cfg s24_l_2 s24_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 12172289627275438316
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s25_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 17099312781377468
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s26_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (71777214294589695,5,[0,4,1,2],false) := mkSlice (w := 0) s26_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (281470681808895,5,[0,3,1,2],false) := mkSlice (w := 0) s26_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (17361641481138401520,4,[4,1,3,0],true) := mkSlice (w := 4) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (14757395258967641292,4,[4,2,3,0],true) := mkSlice (w := 2) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_10 : SliceProp true s26_R s26_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s26_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_11 : SliceProp true s26_R s26_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s26_B s11_B s11_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(71777214294589695,5,[0,4,1,2],false),(281470681808895,5,[0,3,1,2],false),(1095216660735,4,[0,1,2],false),(12297641735351828480,4,[1,2,3],false),(47851476196393130,4,[1,2,4],false),(17361641481138401520,4,[4,1,3,0],true),(14757395258967641292,4,[4,2,3,0],true),(1229782938247303441,3,[2,3,4],false),(2459565876494606882,3,[2,3,4],false),(361700864190383365,3,[1,3,4],false)]
set_option maxRecDepth 16384 in
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_11
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(1,[(1,0,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[],[1]],[2,3,4,5,7,8,9,10,11,12,13,15,18,19,20,21],[0,1,6,14,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,16,32,128,256,512,1024,2048,4096,8192,32768,262144,524288,1048576,2097152]
def s26_QM : List Nat := [1,2,64,16384,65536,131072,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 15 15 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[7,0,9,2,1,8,3,4,6,5,10,17,18,15,16,11],[26,19,22,12,13,20,29,14,21,23,24]]
def s26_d_4 : List (List Nat) := [[w2,w4,w1,w61,w62],[w63,w2,w4,w1,w62],[w17,w2,w38,w13,w42],[w2,w38,w25,w26,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [8]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 4 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w2,w4,w1,w13,w62,w42],[w2,w4,w1,w62,w42],[w2,w38,w12,w13,w42],[w2,w38,w4,w13,w26,w42],[w17,w2,w4,w1,w13,w42],[w2,w4,w1,w13,w64,w42],[w65,w39,w2,w1,w13,w42],[w2,w4,w1,w25,w26,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 4) (nx := s26_x_4) (decHints s26_P 36 [4263548350208579092,12934531789919748130,130986585623297]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 8 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w2,w38,w4,w1,w13,w42],[w2,w4,w1,w12,w13,w42],[w24,w2,w4,w1,w13,w42],[w2,w4,w1,w13,w25,w42],[w65,w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 8) (nx := s26_x_5) (decHints s26_P 172 [11998841848206372,7608324842603619157,384127247827602181,12707390893972340800,7608328750851182592,770960099790348548,22520884390959459,9313801683326633403,8896595210551015281,8464066294701163699,7157539231294887017,6042466721966073463,30515]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 5 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 5) (nx := s26_x_6) (decHints s26_P 33 [12948606809513582913,16948902899933198256,6834208990203]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 3382254929269763824
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (14757395258967641292,2,[2,3],false) := mkSlice (w := 2) s27_B s6_B s6_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,3,1],false),(3689348814741910323,3,[0,2,3],false),(18374966859414961920,3,[0,1,2],false),(14757395258967641292,2,[2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [16,32,64,128,512,1024,2048,8192]
def s27_QM : List Nat := [1,2,4,8,256,4096,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 5 5 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,4,2,3,1,5,6,7,8,9,10,11]]
def s27_d_3 : List (List Nat) := [[w2,w4,w34,w13],[w2,w66,w4,w13],[w27,w2,w34,w13],[w27,w2,w66,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [481]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 4 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w2,w4,w1,w12,w13],[w39,w2,w4,w1,w13],[w2,w67,w1,w13],[w27,w2,w4,w1,w13],[w27,w2,w1,w13],[w2,w4,w68,w1,w13],[w28,w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 4) (nx := s27_x_3) (decHints s27_P 23 [1301933093681308177,53618801]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 7 = s27_d_4.length := rfl
def s27_d_5 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 7) (nx := s27_x_4) (decHints s27_P 20 [9383010289619698688,734121]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 7704087667619293930
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s28_B s2_B s2_L (by decide +kernel)
def s28_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384]
def s28_QM : List Nat := [1,4,16,256,1024,4096,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [2272]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 12461650318627745008
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s29_B s1_B s1_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,32,64,128,1024,2048,8192,32768]
def s29_QM : List Nat := [1,2,4,8,256,512,4096,16384]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [1504]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 9262356915991249034
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := fun _ h => by cases h
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide)) (by decide +kernel)
def s30_PM : List Nat := [2,8,128,32768]
def s30_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 4095 4 12 4096 68736258049 281474976710655 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := []
def s30_d_3 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 3382483696407871232
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,24,25),(1,24,26),(2,16,20),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s31_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (12297829382473034410,5,[3,2,4,1],false) := mkSlice (w := 1) s31_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s31_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s31_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s31_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (12297641735351828480,4,[2,3,1],false) := mkSlice (w := 17) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (11574427654092267680,4,[3,4,1],false) := mkSlice (w := 5) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (9838263505978427528,4,[3,2,4],false) := mkSlice (w := 3) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (4919131752989213764,4,[3,2,4],false) := mkSlice (w := 2) s31_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_11 : SliceProp true s31_R s31_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s31_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_12 : SliceProp true s31_R s31_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s31_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_13 : SliceProp true s31_R s31_T (18374686483949813760,3,[0,1,2],false) := mkSlice (w := 24) s31_B s11_B s11_L (by decide +kernel)
def s31_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false),(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,5,[3,2,4,1],false),(3689348814741910323,5,[0,2,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(1229782938247303441,4,[2,3,4],false),(3472328296227680304,4,[0,3,4],false),(12297641735351828480,4,[2,3,1],false),(11574427654092267680,4,[3,4,1],false),(9838263505978427528,4,[3,2,4],false),(4919131752989213764,4,[3,2,4],false),(18374966859414961920,4,[4,2,1,0],true),(3689292520605548544,3,[0,2,3],false),(18374686483949813760,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_13
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(0,[(0,1,3)]),(0,[(3,1,3)]),(1,[(0,1,2)]),(0,[(0,2,3)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[8,9,10,11,12,13,14,15,20,21,22,23,25,26,27,29],[0,1,2,3,4,5,6,7,16,17,18,19,24,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [256,512,1024,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912]
def s31_QM : List Nat := [1,2,4,8,16,32,64,128,65536,131072,262144,524288,16777216,268435456,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 18 18 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[3,6,5,2,9,0,1,7,4,11,13,8,15,17,18,14],[19,10,16,12,20,21,22,23]]
def s31_d_5 : List (List Nat) := [[w56,w67,w1,w13,w42],[w27,w2,w68,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 9 [1005629096418]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 2 = s31_d_5.length := rfl
def s31_d_6 : List (List Nat) := [[w4,w0,w1,w13,w42],[w56,w4,w1,w13,w42],[w2,w67,w1,w13,w42],[w27,w2,w1,w13,w42],[w2,w4,w68,w1,w13,w42],[w69,w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 2) (nx := s31_x_5) (decHints s31_P 194 [3976120116649525478,16245294325685957166,3328413348184399473,8233745855110318887,16302476390350681895,12889376764147409846,4798789507883937300,12890443444878656030,5094209051716493601,12799541419162580034,12733843710825572769,16758652168084455607,13151276827042730672,10376597114152619568,1205288568115007720,9487190202648]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_x_6 := toC16 s31_d_6
theorem s31_n_6 : 6 = s31_d_6.length := rfl
def s31_d_7 : List (List Nat) := [[w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 6) (nx := s31_x_6) (decHints s31_P 26 [1189018839537826662,14667014410464151984,32344]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T : Nat := 502994658217623290
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s32_B s21_B s21_L (by decide +kernel)
def s32_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26],[0,2,8,16,18,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864]
def s32_QM : List Nat := [1,4,256,65536,262144,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_6 : List (List Nat) := [[w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [126944]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 12321003935085952972
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,16,20),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s33_B s13_B s13_L (by decide +kernel)
def s33_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,18,19,20,21,22,23,25,27,29,31],[0,1,4,5,16,17,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,33554432,134217728,536870912,2147483648]
def s33_QM : List Nat := [1,2,16,32,65536,131072,16777216,67108864,268435456,1073741824]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_5 : List (List Nat) := [[w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [2528]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 9851774511022115000
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s34_B s11_B s11_L (by decide +kernel)
def s34_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,16,32,128,2048,32768]
def s34_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_3 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 9836064654521055408
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s35_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (71777214294589695,4,[2,0,1,4],false) := mkSlice (w := 0) s35_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s35_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (281470681808895,4,[0,2,3,1],false) := mkSlice (w := 0) s35_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (67555025218437360,3,[4,1,0],true) := mkSlice (w := 4) s35_B s11_B s11_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(71777214294589695,4,[2,0,1,4],false),(18374966859414961920,4,[0,1,2,4],false),(281470681808895,4,[0,2,3,1],false),(67555025218437360,3,[4,1,0],true)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[4,5,7,11,12,13,15,23,27,31],[0,1,2,3,6,8,9,10,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [16,32,128,2048,4096,8192,32768,8388608,134217728,2147483648]
def s35_QM : List Nat := [1,2,4,8,64,256,512,1024,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 5 5 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[5,0,1,2,3,6,4]]
def s35_d_3 : List (List Nat) := [[w59,w1,w13,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 1 = s35_d_3.length := rfl
def s35_d_4 : List (List Nat) := [[w59,w4,w1,w13,w42],[w2,w4,w1,w13,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 1) (nx := s35_x_3) (decHints s35_P 2 [0]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
theorem s35_n_4 : 2 = s35_d_4.length := rfl
def s35_d_5 : List (List Nat) := [[w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 2) (nx := s35_x_4) (decHints s35_P 11 [110102647541264]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 2233256542012841726
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s36_B s2_B s2_L (by decide +kernel)
def s36_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096]
def s36_QM : List Nat := [1,256,8192,16384,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [1248]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 17213583435740933870
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,18,22),(3,18,26),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (1085102592571150095,4,[3,0,1,4],false) := mkSlice (w := 0) s37_B s15_B s15_L (by decide +kernel)
def s37_Z : List SliceD := [(1085102592571150095,4,[3,0,1,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,4,8,12,16,18,19,20,24,28])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s37_QM : List Nat := [1,16,256,4096,65536,262144,524288,1048576,16777216,268435456]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_4 : List (List Nat) := [[w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [224]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T : Nat := 9838316282536573064
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s38_B s34_B s34_L (by decide +kernel)
def s38_Z : List SliceD := [(17361641481138401520,4,[0,1,3,4],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[3,7,11,12,13,15,19,23,27,31],[0,1,2,4,5,6,8,9,10,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [8,128,2048,4096,8192,32768,524288,8388608,134217728,2147483648]
def s38_QM : List Nat := [1,2,4,16,32,64,256,512,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_4 : List (List Nat) := [[w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 2 [224]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T : Nat := 12320910682756000508
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s39_B s3_B s3_L (by decide +kernel)
def s39_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s39_QM : List Nat := [1,2,256,1024,4096,16384]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_3 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 1 [0]) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 4 := lowSearch s39_B s39_l_3 (by decide +kernel)

def s40_T : Nat := 17213583384201326306
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s40_B s3_B s3_L (by decide +kernel)
def s40_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s40_QM : List Nat := [1,4,8,16,256,4096]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_3 : List (List Nat) := [[w2,w4,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_3 : LevelN true s40_T 3 s40_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 1 [0]) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 4 := lowSearch s40_B s40_l_3 (by decide +kernel)

def stop_T : Nat := 6150456709060034544
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,24,25),(1,36,38),(2,0,4),(3,0,8),(4,9,25),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[2,5,3,4,0],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446744069414584320,8,[1,3,2,4,0],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[1,2,5,3,4],false) := mkSlice (w := 1) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,8,[1,4,0,2,5],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348813882916864,7,[4,3,2,0],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (14757395258967641292,7,[2,5,3,0,4],false) := mkSlice (w := 2) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (71777214277877760,6,[1,4,0,2],false) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757170082422194176,6,[2,5,3,0],false) := mkSlice (w := 18) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3689292520605548544,6,[2,5,3,0],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (14355442858917939,6,[4,0,2,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (9838263505978427528,6,[2,5,3,4],false) := mkSlice (w := 3) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (2459565876494606882,6,[2,5,3,4],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (281470681808895,6,[1,3,0,2,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361641481138401520,6,[0,4,5,3,1],true) := mkSlice (w := 4) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1095216660735,5,[1,0,2,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (47851476196393130,5,[1,4,2,5],false) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (56294136361779,5,[3,0,2,5],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (187647121205930,5,[1,3,2,5],false) := mkSlice (w := 1) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1085102592571150095,5,[5,3,0,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (57421771435671756,5,[2,0,5,4],false) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (217020518514230019,5,[5,3,0,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (868082074056920076,5,[5,3,0,4],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (14757395255531667456,5,[2,3,0,4],false) := mkSlice (w := 34) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (2459528347070365696,4,[2,5,3],false) := mkSlice (w := 17) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (9838113388281462784,4,[2,5,3],false) := mkSlice (w := 19) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (217017207094444032,4,[5,3,0],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (37529424241186,4,[3,2,5],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (38281180957114504,4,[2,5,4],false) := mkSlice (w := 3) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (18446462598732840960,4,[2,3,0],false) := mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (730144440490,4,[1,2,5],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (14757170078986272768,4,[2,3,0],false) := mkSlice (w := 50) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (14355442855575552,4,[4,0,2],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (868068828377776128,4,[5,3,0],false) := mkSlice (w := 18) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (217020518463700992,4,[0,3,4],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (868082073854803968,4,[0,3,4],false) := mkSlice (w := 34) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (219043332147,4,[0,2,5],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (14355223815585792,4,[2,0,5],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (57420895262343168,4,[2,0,5],false) := mkSlice (w := 18) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (3689292519746568192,4,[2,3,0],false) := mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (57421771422302208,4,[0,2,4],false) := mkSlice (w := 34) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (6148914691236517205,5,[3,2,1,4,5],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (18374966859414961920,5,[0,4,2,5,1],true) := mkSlice (w := 8) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (281470681743360,4,[1,0,3,2],false) := mkSlice (w := 32) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (4294967295,4,[2,3,0,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (1229782938247303441,4,[4,3,2,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (11574427654092267680,4,[4,5,3,1],true) := mkSlice (w := 5) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (93823560602965,4,[1,3,2,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (6148914689804861440,4,[3,2,1,4],false) := mkSlice (w := 32) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (12297829379609722880,4,[4,2,3,1],true) := mkSlice (w := 33) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (3472328296227680304,4,[0,5,3,4],true) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (3674993371882992384,4,[0,2,5,4],true) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (858993459,4,[2,3,0,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (18374966855136706560,4,[0,4,2,1],true) := mkSlice (w := 40) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (3435973836,4,[2,3,0,4],false) := mkSlice (w := 2) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (67555025218437360,4,[5,0,4,1],true) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (17294086455919964160,4,[0,4,5,1],true) := mkSlice (w := 12) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56 : SliceProp true stop_R stop_T (18764712120593,3,[3,2,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57 : SliceProp true stop_R stop_T (1095216660480,3,[1,0,2],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58 : SliceProp true stop_R stop_T (17294086451893370880,3,[1,4,0],false) := mkSlice (w := 44) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59 : SliceProp true stop_R stop_T (67555025202708480,3,[1,4,0],false) := mkSlice (w := 36) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60 : SliceProp true stop_R stop_T (144680345676153346,3,[5,3,4],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61 : SliceProp true stop_R stop_T (3435921408,3,[2,3,0],false) := mkSlice (w := 18) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62 : SliceProp true stop_R stop_T (858980352,3,[2,3,0],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_63 : SliceProp true stop_R stop_T (3674993371027341312,3,[0,2,4],true) := mkSlice (w := 40) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_64 : SliceProp true stop_R stop_T (578721382704613384,3,[5,3,4],false) := mkSlice (w := 3) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_65 : SliceProp true stop_R stop_T (93823560581120,3,[1,3,2],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_66 : SliceProp true stop_R stop_T (572662306,3,[2,3,4],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_67 : SliceProp true stop_R stop_T (2290649224,3,[2,3,4],false) := mkSlice (w := 3) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_68 : SliceProp true stop_R stop_T (1229782937960972288,3,[4,3,2],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_69 : SliceProp true stop_R stop_T (3458817291183992832,3,[0,5,4],true) := mkSlice (w := 12) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[2,5,3,4,0],false),(18446744069414584320,8,[1,3,2,4,0],false),(12297829382473034410,8,[1,2,5,3,4],false),(71777214294589695,8,[1,4,0,2,5],false),(3689348813882916864,7,[4,3,2,0],false),(14757395258967641292,7,[2,5,3,0,4],false),(71777214277877760,6,[1,4,0,2],false),(14757170082422194176,6,[2,5,3,0],false),(3689292520605548544,6,[2,5,3,0],false),(14355442858917939,6,[4,0,2,5],false),(9838263505978427528,6,[2,5,3,4],false),(2459565876494606882,6,[2,5,3,4],false),(281470681808895,6,[1,3,0,2,5],false),(17361641481138401520,6,[0,4,5,3,1],true),(1095216660735,5,[1,0,2,5],false),(47851476196393130,5,[1,4,2,5],false),(56294136361779,5,[3,0,2,5],false),(187647121205930,5,[1,3,2,5],false),(1085102592571150095,5,[5,3,0,4],false),(57421771435671756,5,[2,0,5,4],false),(217020518514230019,5,[5,3,0,4],false),(868082074056920076,5,[5,3,0,4],false),(14757395255531667456,5,[2,3,0,4],false),(2459528347070365696,4,[2,5,3],false),(9838113388281462784,4,[2,5,3],false),(217017207094444032,4,[5,3,0],false),(37529424241186,4,[3,2,5],false),(38281180957114504,4,[2,5,4],false),(18446462598732840960,4,[2,3,0],false),(730144440490,4,[1,2,5],false),(14757170078986272768,4,[2,3,0],false),(14355442855575552,4,[4,0,2],false),(868068828377776128,4,[5,3,0],false),(217020518463700992,4,[0,3,4],false),(868082073854803968,4,[0,3,4],false),(219043332147,4,[0,2,5],false),(14355223815585792,4,[2,0,5],false),(57420895262343168,4,[2,0,5],false),(3689292519746568192,4,[2,3,0],false),(57421771422302208,4,[0,2,4],false),(6148914691236517205,5,[3,2,1,4,5],false),(18374966859414961920,5,[0,4,2,5,1],true),(281470681743360,4,[1,0,3,2],false),(4294967295,4,[2,3,0,4],false),(1229782938247303441,4,[4,3,2,5],false),(11574427654092267680,4,[4,5,3,1],true),(93823560602965,4,[1,3,2,5],false),(6148914689804861440,4,[3,2,1,4],false),(12297829379609722880,4,[4,2,3,1],true),(3472328296227680304,4,[0,5,3,4],true),(3674993371882992384,4,[0,2,5,4],true),(858993459,4,[2,3,0,4],false),(18374966855136706560,4,[0,4,2,1],true),(3435973836,4,[2,3,0,4],false),(67555025218437360,4,[5,0,4,1],true),(17294086455919964160,4,[0,4,5,1],true),(18764712120593,3,[3,2,5],false),(1095216660480,3,[1,0,2],false),(17294086451893370880,3,[1,4,0],false),(67555025202708480,3,[1,4,0],false),(144680345676153346,3,[5,3,4],false),(3435921408,3,[2,3,0],false),(858980352,3,[2,3,0],false),(3674993371027341312,3,[0,2,4],true),(578721382704613384,3,[5,3,4],false),(93823560581120,3,[1,3,2],false),(572662306,3,[2,3,4],false),(2290649224,3,[2,3,4],false),(1229782937960972288,3,[4,3,2],false),(3458817291183992832,3,[0,5,4],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_59
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_60
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_61
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_62
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_63
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_64
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_65
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_66
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_67
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_68
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_69
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(55,[]),(56,[]),(57,[]),(58,[]),(59,[]),(60,[]),(61,[]),(62,[]),(63,[]),(64,[]),(65,[]),(66,[]),(67,[]),(68,[]),(69,[]),(0,[(0,0,4)]),(0,[(0,0,4),(1,0,2)]),(2,[(1,1,3)]),(0,[(0,0,4),(1,5,2)]),(3,[(0,2,3)]),(0,[(2,0,2),(3,5,4)]),(0,[(1,0,2)]),(0,[(2,0,2),(1,5,2)]),(1,[(1,1,2)]),(2,[(1,1,3),(2,1,3)]),(4,[(1,1,2)]),(0,[(0,0,1),(3,5,4)]),(3,[(0,2,4),(3,5,3)]),(2,[(0,1,2),(1,1,3)]),(2,[(3,1,2)]),(3,[(0,2,3),(3,5,4)]),(65,[(1,1,2)]),(33,[(0,1,2)]),(3,[(0,1,3)]),(33,[(2,1,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(3,0,4)]),(0,[(3,2,3)]),(2,[(2,2,3)]),(25,[(2,0,1)]),(13,[(0,0,1)]),(10,[(3,0,3)]),(2,[(0,1,2)]),(0,[(3,0,4)]),(0,[(3,0,4),(1,5,2)]),(35,[(2,0,1)]),(2,[(2,1,3)]),(41,[(0,0,1)]),(13,[(1,1,4)]),(13,[(1,1,4),(0,0,1)]),(52,[(0,0,1)]),(3,[(2,2,3)]),(0,[(3,2,4),(2,5,0)]),(1,[(3,2,4),(3,5,3)]),(4,[(3,2,3),(3,4,0)]),(2,[(3,1,2),(1,5,3)]),(0,[(0,3,4)]),(1,[(0,3,4)]),(4,[(0,0,3)]),(34,[(0,0,2)]),(3,[(1,0,1)]),(0,[(0,1,4),(2,5,0)]),(1,[(3,2,4)]),(2,[(2,1,3),(3,1,2)]),(0,[(3,0,4),(3,5,1)]),(52,[(0,0,1),(2,0,2)]),(55,[(0,0,1)]),(4,[(3,2,3)]),(23,[(0,0,1)]),(25,[(2,0,2)]),(4,[(3,2,3),(1,1,2)]),(0,[(0,3,4),(3,0,4)]),(1,[(0,3,4),(1,1,2)]),(4,[(0,0,3),(1,1,2)]),(1,[(1,3,4)]),(4,[(1,0,3)]),(6,[(1,1,2)]),(58,[(1,1,2)]),(25,[(0,0,2)]),(2,[(3,2,4)]),(10,[(3,1,3)]),(33,[(3,0,2)]),(58,[(2,1,2)]),(1,[(2,3,4)]),(4,[(2,0,3)]),(4,[(3,2,3),(2,0,3)]),(1,[(1,2,4)]),(0,[(2,0,2),(1,0,4)]),(0,[(3,0,4),(1,0,2)]),(0,[(3,2,4)]),(0,[(3,2,4),(1,5,0)]),(1,[(3,1,4),(1,5,2)]),(0,[(3,2,4),(3,5,3)]),(27,[(0,0,1)]),(27,[(3,0,1)]),(4,[(3,1,3),(3,4,0)]),(2,[(1,2,3)]),(10,[(1,1,2)]),(0,[(0,1,4),(2,5,2)]),(0,[(0,1,4),(1,5,2)]),(4,[(1,1,3)]),(3,[(3,0,3)]),(4,[(3,1,3)]),(0,[(3,2,4),(1,0,2)]),(24,[(1,0,2)]),(15,[(0,2,3)]),(15,[(3,2,3)]),(52,[(0,0,1),(1,1,3)]),(34,[(2,0,1),(0,0,2)]),(63,[(0,0,2)]),(25,[(3,1,2)]),(23,[(3,0,1)]),(1,[(3,1,4),(1,1,2),(2,3,4)]),(1,[(3,1,4),(2,3,4)]),(4,[(1,1,2),(1,0,2)]),(27,[(0,1,2)]),(29,[(3,0,1)]),(56,[(1,0,1)]),(3,[(3,1,3)]),(2,[(1,1,3),(2,5,4)]),(4,[(3,1,3),(1,0,2)]),(58,[(1,0,1)]),(4,[(3,1,3),(0,0,2)]),(34,[(2,0,1)]),(2,[(0,1,2),(1,5,3)]),(4,[(3,1,2)]),(61,[(1,0,2)]),(48,[(1,0,1)]),(23,[(0,0,1),(1,3,2)]),(24,[(2,0,2)]),(48,[(1,1,2)]),(2,[(1,1,2)]),(10,[(1,0,1)]),(4,[(1,2,3),(0,0,3)]),(0,[(0,1,4),(1,5,0)]),(2,[(1,1,2),(2,0,4)]),(35,[(0,1,2)]),(32,[(0,0,2)]),(6,[(3,1,2)]),(4,[(0,0,3),(1,1,3)]),(24,[(1,1,2),(1,0,2)]),(7,[(0,1,3),(1,4,2)]),(6,[(1,0,1),(3,1,2)]),(2,[(1,2,3),(1,1,3)]),(35,[(0,0,2)]),(69,[(0,0,2)]),(58,[(0,1,2)]),(4,[(2,0,1),(0,0,3)]),(0,[(0,0,3)]),(24,[(0,0,1),(1,3,2)]),(15,[(3,1,2),(3,4,3)]),(4,[(1,1,2),(0,4,0)]),(0,[(3,2,3),(1,0,2)]),(1,[(1,1,2),(2,3,4)]),(30,[(1,0,1)]),(1,[(3,1,2),(2,3,4)]),(3,[(1,0,1),(0,5,3)]),(26,[(1,0,1)]),(33,[(2,0,2)]),(34,[(2,0,2)]),(52,[(2,0,1)]),(55,[(2,0,1)]),(36,[(0,0,2)]),(29,[(1,0,2)]),(48,[(1,1,2),(1,0,1)]),(6,[(3,1,3),(1,0,2)]),(48,[(2,1,2)]),(6,[(0,1,3)]),(3,[(0,3,4),(0,5,2)]),(29,[(3,0,2)]),(4,[(1,2,3)]),(3,[(0,2,4),(3,5,1)]),(6,[(2,1,2)]),(10,[(3,1,3),(1,0,2)]),(48,[(2,1,3)]),(48,[(1,0,3)]),(6,[(1,2,3),(1,0,1)]),(2,[(2,1,3),(1,1,2)]),(2,[(0,1,2),(1,1,2)]),(2,[(1,1,2),(2,5,3)]),(52,[(1,0,1)]),(52,[(3,0,1)]),(2,[(2,1,2)]),(2,[(1,2,4)]),(2,[(1,2,4),(0,1,2)]),(2,[(1,1,3),(1,2,4)]),(2,[(1,1,3),(1,2,4),(0,1,2)]),(10,[(2,0,2),(3,1,3)]),(6,[(3,2,3)]),(2,[(2,1,2),(1,1,3)]),(2,[(2,2,3),(2,1,2)]),(48,[(2,1,3),(1,1,2)]),(48,[(1,1,2),(1,0,3)]),(37,[(0,1,2)]),(2,[(0,1,2),(1,2,3)]),(2,[(0,1,2),(1,2,3),(1,1,3)]),(3,[(3,1,3),(0,2,4)]),(4,[(1,1,2),(1,0,3)]),(4,[(3,1,2),(1,0,3)]),(37,[(0,0,2)]),(2,[(2,2,3),(1,2,4)]),(6,[(2,1,2),(3,0,3)]),(4,[(2,0,3),(1,1,2)]),(34,[(3,0,2)]),(6,[(2,1,2),(3,4,3)]),(4,[(3,1,2),(2,0,3)]),(10,[(1,0,2),(0,4,3)]),(4,[(1,1,2),(2,4,3)]),(0,[(1,0,2),(0,5,4)]),(4,[(1,1,2),(0,4,3)]),(39,[(0,0,1)]),(0,[(1,0,2),(0,5,3)]),(3,[(3,0,3),(0,1,3)]),(35,[(0,0,1)]),(6,[(3,2,3),(1,0,1)]),(1,[(1,1,2),(2,5,3)]),(6,[(3,1,3)]),(1,[(1,0,3),(2,5,1)]),(4,[(2,0,1)]),(2,[(1,1,3),(2,5,2)]),(6,[(0,2,3)]),(34,[(0,1,2),(1,3,0)]),(6,[(3,1,3),(1,4,2)]),(63,[(1,0,2)]),(2,[(1,1,3),(0,5,2)]),(63,[(3,0,2)]),(0,[(1,0,2),(2,5,3)]),(17,[(0,2,3),(1,4,1)]),(25,[(0,0,1)]),(39,[(0,1,2)]),(3,[(3,1,3),(0,2,3)]),(30,[(1,0,1),(0,3,2)]),(37,[(3,0,2)]),(25,[(0,1,2)]),(16,[(3,2,3),(1,0,2)]),(0,[(3,0,3)]),(6,[(1,0,1),(1,1,3)]),(2,[(2,2,3),(0,1,2)]),(34,[(3,1,2)]),(2,[(3,3,4),(3,1,2)]),(1,[(3,2,3),(1,1,2)]),(1,[(3,2,3)]),(32,[(2,0,1)]),(17,[(3,2,3),(1,1,2)]),(7,[(2,1,2),(3,4,3)]),(29,[(0,1,2)]),(1,[(3,1,3),(1,5,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,8,9,11,13,21,23,24,26,33,35,38,49,51,52],[0,1,3,25,29,31,34,36,37,44,45,48,50,53,55,57])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,256,512,2048,8192,2097152,8388608,16777216,67108864,8589934592,34359738368,274877906944,562949953421312,2251799813685248,4503599627370496]
def stop_QM : List Nat := [1,2,8,33554432,536870912,2147483648,17179869184,68719476736,137438953472,17592186044416,35184372088832,281474976710656,1125899906842624,9007199254740992,36028797018963968,144115188075855872]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 302 302 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[14,25,7,6,27,13,29,20,33,10,23,12,19,15,17,18],[16,4,21,9,35,36,5,34,30,41,2,39,52,3,24,31],[1,32,22,61,40,58,37,26,0,8,55,48,45,50,51,53],[28,44,47,46,43,57,11,42,159,60,49,86,185,63,105,67],[69,206,56,102,95,65,131,80,59,64,54,103,114,104,72,148],[66,209,100,224,133,136,162,121,264,135,179,171,248,78,101,195],[38,221,83,184,236,76,68,112,88,196,117,149,192,97,156,115],[235,217,174,128,113,74,199,127,90,191,165,173,302,123,314,266],[87,139,222,106,172,160,319,124,303,307,228,82,315,320,321,331],[348,62,367,79,271,84,290,304,306,312,324,325,326,327,337,282],[166,375,434,622,75,305,308,218,313,316,323,333,334,288,345,346],[349,187,358,455,479,625,267,93,203,332,335,343,351,354,359,360],[364,365,366,382,387,393,412,122,416,418,436,437,261,473,554,557],[561,598,207,176,212,164,309,310,317,328,336,338,342,183,347,350],[197,352,355,357,363,371,372,388,411,422,424,425,429,442,443,444],[446,447,452,453,457,460,463,466,477,478,481,482,483,493,519,284],[524,541,543,547,556,563,587,588,615,621,626]]
def stop_d_3 : List (List Nat) := [[w71,w72,w1,w73],[w2,w74,w73,w75],[w76,w77,w78,w26],[w79,w80,w81,w26],[w79,w82,w83,w26],[w84,w2,w85,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 5 [441144887321228335]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 6 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w86,w57,w87,w13,w70],[w57,w87,w88,w26,w70],[w89,w90,w26,w70,w91],[w2,w92,w26,w70,w91],[w89,w76,w26,w70,w91],[w93,w71,w1,w70,w91],[w71,w94,w1,w73,w91],[w71,w2,w1,w95,w91],[w2,w96,w97,w98,w73],[w99,w2,w88,w26,w42],[w100,w2,w101,w13,w102],[w39,w103,w2,w77,w104],[w39,w35,w105,w13,w91],[w39,w2,w13,w106,w107],[w108,w2,w87,w13,w107],[w79,w109,w13,w26,w91],[w2,w110,w1,w73,w75],[w111,w112,w100,w1,w98],[w112,w4,w1,w73,w75],[w113,w2,w1,w73,w75],[w114,w2,w1,w73,w75],[w115,w2,w4,w73,w75],[w2,w38,w1,w73,w75],[w2,w116,w1,w73,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 6) (nx := stop_x_3) (decHints stop_P 37 [13897828036475832479,10734809923797055677,17995046560712619055,14647659678921731923,4752545612503672847,17370177188833087262,28429]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w117,w2,w73,w42,w91],[w118,w2,w98,w73,w91],[w2,w77,w78,w26,w104],[w99,w79,w13,w26,w91],[w79,w1,w119,w26,w91],[w120,w79,w1,w13,w91],[w79,w80,w1,w13,w26],[w79,w119,w26,w91],[w120,w79,w13,w26,w91],[w79,w80,w13,w26,w91],[w79,w80,w13,w26],[w84,w2,w121,w73,w70],[w122,w2,w123,w73,w42],[w79,w82,w1,w13,w26],[w124,w79,w1,w26,w91],[w79,w82,w13,w26,w91],[w79,w82,w13,w26],[w124,w79,w26,w91],[w79,w125,w13,w26,w91],[w2,w98,w85,w26,w91],[w84,w2,w1,w13,w85],[w84,w2,w1,w85,w73],[w84,w2,w121,w73,w126],[w84,w2,w127,w98,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 6) (nx := stop_x_3) (decHints stop_P 78 [7058785552791107743,1233594399218965274,18023302327555977231,70403778241630080,2280775147781594011,10518944841358864887,2270084828917002657,11500502219566703094,1368355267166461401,17987114865756600607,15568905510481239985,15617821]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 48 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w57,w20,w26,w70,w91],[w100,w1,w49,w13,w128,w91],[w57,w1,w13,w129,w70,w91],[w57,w130,w13,w26,w70,w91],[w131,w57,w4,w130,w13,w26],[w10,w132,w1,w13,w128,w91],[w10,w100,w1,w13,w42,w133],[w2,w1,w134,w13,w135],[w2,w1,w134,w13,w136],[w2,w74,w137,w26,w91],[w138,w4,w1,w137,w26,w91],[w138,w4,w137,w26,w91],[w2,w4,w137,w26,w139,w91],[w79,w4,w1,w137,w26,w91],[w79,w4,w137,w26,w91],[w140,w2,w137,w26,w91],[w141,w2,w1,w137,w91],[w22,w57,w142,w26,w42,w91],[w22,w39,w57,w73,w42,w91],[w22,w39,w57,w143,w42,w91],[w22,w89,w1,w26,w70,w91],[w22,w57,w87,w26,w70,w91],[w22,w144,w57,w26,w70,w91],[w22,w89,w26,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 149 [8212794325726536182,8138601587476296180,16145271683239907163,11357270118524044752,17490250124104666252,1090137095851544400,14684753742194776850,6997409353958845115,12374796433603992390,1109593860226198374,12773368095556416181,11204000930382682553,17414026246619929614,15968466920717684544,5311081675211360923,15441393639742349535,15688764299132233293,3898566474066365]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w22,w57,w1,w73,w70,w91],[w22,w57,w4,w26,w139,w91],[w145,w22,w57,w4,w73,w91],[w22,w2,w26,w42,w133,w91],[w146,w22,w35,w1,w70,w91],[w22,w147,w26,w70,w91],[w22,w99,w2,w26,w42,w91],[w146,w22,w2,w148,w26,w91],[w22,w79,w1,w26,w70,w91],[w146,w22,w2,w1,w149,w91],[w22,w79,w26,w70,w91],[w146,w22,w2,w149,w91],[w150,w79,w4,w1,w26,w91],[w151,w22,w79,w1,w26,w91],[w150,w79,w4,w26,w91],[w151,w22,w79,w26,w91],[w100,w87,w50,w13,w70],[w2,w50,w73,w70,w91],[w152,w153,w4,w13,w26,w42],[w57,w87,w97,w13,w70],[w86,w57,w1,w13,w70,w91],[w86,w57,w4,w87,w13,w42],[w57,w100,w88,w26,w70,w91],[w154,w57,w100,w88,w26,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 176 [17586482070401230065,12361127101832342029,3146697798141100518,11653432650478303387,13455244595033041434,267072526444728,1129191817545231259,3251864023753484976,10735093583240600475,13144524923140991649,12369996653083147210,1993882950480931805,15968552595888384795,6561179573884882824,2220925394000793037,5836119625911230705,14906581482787357889,17446925085977649400,17446876755720806164,1221685401171063060,15064449718153921295,2778]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w131,w57,w100,w4,w88,w26],[w39,w57,w88,w26,w42,w91],[w57,w1,w88,w26,w70,w91],[w57,w88,w26,w70,w91],[w57,w87,w1,w13,w88,w70],[w154,w57,w1,w88,w26,w42],[w154,w57,w88,w26,w42],[w155,w154,w57,w1,w88],[w145,w57,w4,w88,w26,w91],[w57,w4,w87,w88,w26,w42],[w131,w57,w4,w1,w88,w26],[w131,w57,w4,w88,w26],[w100,w156,w13,w26,w42,w91],[w69,w100,w156,w13,w42,w91],[w57,w157,w13,w26,w42,w91],[w69,w57,w157,w13,w42,w91],[w155,w39,w57,w100,w26,w91],[w57,w100,w87,w13,w26,w70],[w89,w100,w13,w26,w70,w91],[w57,w100,w13,w106,w26,w70],[w99,w57,w100,w1,w13],[w155,w154,w57,w100,w1,w26],[w155,w154,w57,w100,w26],[w57,w158,w4,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 204 [4922709953807266859,17632706098684505932,12823632660296342484,13006664307021497926,17430247419357213177,10097630356439371657,4826406185764963087,15289987797275723535,4913702977869254218,3694938722322273039,3528305620651624207,17630540286049353972,18059270490337587156,1100194745926126658,17501849495020661459,12793754632986922064,5711916525289213426,12823089943562953213,1102340523889463195,12145156027384639986,17061825382098910410,15068960751906713792,17524822621800844458,16450714042415033600,1129615366886056624,4595]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w57,w159,w4,w13,w26,w91],[w155,w57,w100,w4,w87,w26],[w57,w105,w4,w13,w26,w91],[w2,w160,w13,w26,w42,w91],[w69,w2,w160,w13,w42,w91],[w2,w156,w73,w42,w91],[w155,w57,w2,w142,w26,w91],[w155,w39,w57,w2,w73,w91],[w39,w161,w2,w73,w42,w91],[w93,w39,w57,w73,w42,w91],[w39,w57,w2,w98,w73,w91],[w155,w39,w57,w2,w143,w91],[w69,w89,w2,w26,w70,w91],[w90,w57,w26,w70,w91],[w152,w57,w13,w26,w70,w91],[w21,w89,w13,w70,w91],[w89,w2,w26,w70,w91,w104],[w161,w2,w1,w73,w70,w91],[w71,w2,w1,w73,w70,w91],[w93,w57,w1,w73,w70,w91],[w57,w2,w1,w95,w73,w91],[w89,w90,w4,w26,w42,w91],[w2,w92,w4,w26,w42,w91],[w89,w76,w4,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 133 [1093035198503893007,5836305361261825859,12775376205151964300,5481638081060753652,4679588885704756364,3255281260917735647,7070398236842495148,17396384368186691995,8133389880400081265,13195302789605095016,1117164420614445497,15417511449958591328,1217085450354962331,16500695472608312911,12811538027159547919,69460514009993721,5476645630706872108,3414907013409472180,4]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w145,w93,w57,w4,w73,w91],[w93,w71,w4,w1,w42,w91],[w71,w2,w4,w1,w98,w91],[w162,w99,w2,w13,w26,w91],[w162,w122,w2,w13,w26,w91],[w100,w2,w13,w26,w163,w91],[w112,w100,w96,w1,w73,w42],[w100,w2,w96,w1,w98,w73],[w2,w164,w13,w77,w26,w91],[w154,w2,w97,w165,w42],[w2,w4,w88,w26,w166,w91],[w154,w167,w2,w13,w42],[w86,w154,w168,w2,w13,w42],[w154,w168,w2,w88,w26,w42],[w2,w4,w169,w13,w26,w91],[w112,w100,w4,w97,w73,w42],[w100,w2,w4,w97,w98,w73],[w86,w2,w87,w13,w42,w70],[w170,w2,w97,w73,w42],[w86,w52,w4,w87,w13,w42],[w154,w171,w2,w13,w129,w42],[w171,w112,w100,w4,w73,w42],[w171,w100,w2,w4,w98,w73],[w2,w148,w88,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 74 [17993585097094067215,17712903192974417165,9894297445478752097,13578143954801586447,9524975579069713585,16217326121859821003,12430446584038148592,12460770417260939976,17901013768061325740,3593674915690588944,2487]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w2,w87,w88,w26,w42,w70],[w99,w2,w1,w13,w88,w42],[w154,w35,w1,w88,w42],[w154,w2,w1,w88,w77],[w138,w4,w88,w26,w42,w91],[w2,w4,w172,w26,w42,w91],[w154,w173,w2,w13,w26,w174],[w154,w35,w100,w13,w26,w174],[w154,w100,w2,w13,w102,w26],[w112,w100,w4,w1,w73,w174],[w100,w2,w4,w1,w175,w73],[w2,w4,w1,w102,w26,w104],[w69,w154,w132,w100,w2,w26],[w154,w176,w100,w2,w13,w26],[w154,w132,w35,w100,w13,w26],[w69,w154,w132,w90,w100,w13],[w132,w112,w100,w4,w1,w73],[w39,w176,w2,w13,w26,w91],[w177,w176,w2,w13,w26,w91],[w100,w2,w13,w26,w42,w133],[w69,w100,w2,w13,w42,w133],[w39,w35,w100,w87,w13,w42],[w39,w100,w2,w87,w13,w77],[w39,w103,w2,w13,w77,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 85 [17852485019785745656,5120500716769763251,1112660493368299060,17802618944938078450,2193520005894614128,1220492065829831416,1130667453970276267,70874262352818401,1035845151660040038,14029083313369088223,15132030340589955856,15489584865023608317]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w146,w39,w35,w100,w13,w91],[w39,w35,w100,w13,w106,w42],[w39,w2,w13,w26,w107,w91],[w39,w100,w2,w13,w77,w106],[w39,w2,w105,w13,w26,w91],[w100,w2,w178,w1,w73,w42],[w39,w112,w100,w1,w73,w42],[w39,w100,w2,w1,w98,w73],[w179,w147,w1,w13,w91],[w180,w2,w13,w26,w70,w91],[w147,w100,w13,w26,w70,w91],[w99,w100,w2,w13,w26,w42],[w2,w105,w13,w26,w70,w91],[w79,w100,w13,w26,w70,w91],[w146,w100,w2,w13,w149,w91],[w122,w100,w2,w13,w26,w42],[w112,w100,w1,w73,w42,w70],[w100,w2,w1,w98,w73,w70],[w100,w2,w1,w95,w73,w42],[w146,w154,w35,w100,w1,w13],[w154,w90,w100,w26,w42],[w154,w103,w35,w100,w13,w42],[w103,w2,w4,w1,w77,w104],[w103,w2,w4,w1,w181,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 95 [15419564459068056399,16127776671171157842,5707451676138739186,6583042589681907738,10021067730850708644,16081158129354490267,17920120939516839729,17807069233813755917,2374163705134701872,1895747445498527500,12876996686535055560,17298235652801071170,14773547572224]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w108,w35,w100,w87,w13,w42],[w146,w35,w100,w4,w87,w13],[w35,w105,w4,w1,w13,w91],[w108,w100,w2,w87,w13,w77],[w108,w2,w1,w13,w107,w91],[w182,w100,w4,w87,w26,w42],[w2,w4,w87,w13,w26,w107],[w2,w4,w1,w13,w106,w107],[w183,w2,w184,w13,w26,w91],[w79,w105,w4,w13,w26,w91],[w151,w2,w105,w13,w26,w91],[w151,w79,w100,w13,w26,w91],[w146,w2,w109,w13,w26,w91],[w170,w112,w100,w1,w13,w42],[w170,w100,w2,w1,w13,w98],[w100,w2,w185,w1,w73,w42],[w170,w112,w100,w1,w73,w42],[w170,w100,w2,w1,w98,w73],[w2,w4,w87,w1,w73,w75],[w111,w112,w100,w1,w13,w42],[w186,w112,w100,w4,w1,w13],[w111,w100,w2,w1,w13,w98],[w182,w100,w4,w1,w73,w42],[w100,w2,w4,w187,w73,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 81 [15226631978919679485,2161287814596992095,1111281836935803969,11464924462048075112,18067069287970713853,14199689857401140441,13962211213517276849,14478257835274619594,1139967929426137336,16365507168109198021,12813009341439407135,12]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w112,w100,w4,w1,w188,w42],[w100,w2,w4,w1,w73,w189],[w190,w112,w100,w4,w1,w42],[w112,w100,w191,w1,w73,w42],[w112,w100,w4,w11,w73,w42],[w192,w112,w100,w4,w73,w42],[w111,w112,w100,w1,w73,w42],[w112,w100,w4,w1,w98,w73],[w186,w112,w100,w4,w1,w73],[w111,w100,w2,w1,w98,w73],[w2,w4,w1,w73,w75,w42],[w2,w4,w1,w98,w73,w75],[w2,w4,w1,w73,w75],[w193,w2,w4,w1,w98,w73],[w194,w100,w4,w1,w98,w73],[w100,w2,w1,w98,w73,w126],[w100,w2,w4,w98,w121,w73],[w115,w100,w2,w4,w98,w73],[w186,w194,w100,w4,w1,w73],[w2,w195,w4,w1,w73,w42],[w196,w100,w4,w1,w73,w42],[w2,w1,w13,w77,w133,w91],[w2,w13,w77,w106,w128,w91],[w2,w13,w77,w26,w133,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 45 [868087468854931727,5711122119840714668,2158384289480308939,17926793958314483492,8016969596289572673,16437872630903554544,16972975657460035776,5308081]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w112,w2,w73,w42,w128,w91],[w2,w98,w73,w128,w91],[w2,w1,w13,w77,w78,w91],[w2,w13,w77,w78,w26,w91],[w146,w35,w2,w142,w13,w91],[w2,w87,w13,w77,w197,w91],[w84,w39,w2,w87,w13,w77],[w2,w1,w13,w77,w198,w91],[w2,w13,w77,w198,w26,w91],[w2,w13,w77,w197,w106,w91],[w84,w39,w2,w13,w77,w106],[w112,w2,w178,w1,w42,w91],[w199,w2,w1,w73,w42],[w84,w39,w2,w1,w98,w73],[w200,w2,w73,w42,w91],[w112,w2,w201,w73,w42,w91],[w2,w201,w73,w42,w91],[w39,w202,w2,w73,w42,w91],[w39,w2,w73,w203,w42,w91],[w2,w98,w204,w73,w42,w91],[w2,w204,w73,w42,w91],[w205,w39,w2,w73,w42,w91],[w206,w2,w73,w42,w91],[w39,w196,w2,w73,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 86 [1785148466332243697,18352556562152810993,10037481556134924112,13459791078690132363,1014102426823997881,4680578191046479691,14703676453763200271,4416955007198606607,5425865658070748076,12433395458036797771,20465115437]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w200,w2,w143,w42,w91],[w146,w35,w2,w148,w13,w91],[w146,w99,w2,w13,w26,w91],[w99,w2,w13,w106,w26,w42],[w79,w2,w148,w13,w26,w91],[w79,w148,w13,w26,w91],[w122,w2,w87,w13,w26,w42],[w2,w127,w13,w77,w26,w91],[w207,w79,w1,w26,w70,w91],[w208,w79,w1,w13,w26,w91],[w79,w1,w13,w149,w91],[w79,w1,w13,w26,w209,w91],[w35,w79,w13,w26,w70,w91],[w146,w35,w2,w13,w149,w91],[w79,w2,w13,w149,w26,w91],[w79,w2,w13,w26,w209,w91],[w207,w79,w26,w70,w91],[w208,w79,w13,w26,w91],[w210,w79,w13,w26,w70,w91],[w79,w13,w149,w26,w91],[w79,w13,w26,w209,w91],[w112,w2,w73,w70,w211,w91],[w2,w95,w73,w211,w91],[w122,w2,w1,w13,w73,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 197 [1005954981045591910,5740710854366902421,12802208695188582825,2238733346109333018,1950272010577107638,1273275123878459922,8138468218818741754,16222512498444253857,1084831803483316720,3247547784425989591,12763754063220814262,13452552141977337009,6921752185225806074,12371945285447560157,2237914570714427407,13808027596583016439,18023140292659100090,2240173554917118369,12824771603092799735,12370106086226784799,12823752624716247777,8213950061117305375,12322124260328844049,14632612432811521823,25628289451995532]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w212,w2,w1,w73,w42,w91],[w2,w1,w73,w203,w70,w91],[w2,w1,w73,w213,w42,w91],[w205,w2,w1,w73,w70,w91],[w94,w1,w98,w73,w91],[w2,w98,w121,w73,w70,w91],[w84,w2,w1,w98,w73,w70],[w2,w95,w123,w73,w42,w91],[w122,w2,w1,w95,w73,w42],[w122,w2,w1,w73,w42],[w146,w35,w2,w74,w13,w91],[w151,w35,w79,w1,w13,w91],[w35,w79,w4,w1,w214,w91],[w146,w35,w2,w1,w13,w215],[w146,w140,w35,w2,w13,w91],[w84,w108,w2,w87,w13,w77],[w90,w2,w26,w216,w91],[w90,w2,w26,w217,w91],[w218,w2,w26,w42,w91],[w219,w79,w4,w13,w26,w91],[w138,w4,w220,w26,w42,w91],[w79,w221,w1,w13,w26,w91],[w79,w1,w13,w26,w222,w91],[w151,w207,w79,w1,w26,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 151 [1026583193549884283,1102145937237918991,4540968531757233141,17372323237206048542,7944084536570208512,18320445386802390006,788377853370871862,17055352541842021323,12830628147113302480,9291179521862318284,14298886751366595755,14177640283523822017,13310231779933868756,5224477739448582424,17298163521951414449,5039838924353239040,10114364526606753274,766057216117694301]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w151,w223,w79,w1,w13,w91],[w223,w79,w4,w1,w214,w91],[w151,w35,w79,w13,w26,w91],[w79,w2,w13,w26,w222,w91],[w79,w221,w13,w26,w91],[w79,w13,w26,w222,w91],[w151,w207,w79,w26,w91],[w151,w223,w79,w13,w26,w91],[w151,w210,w79,w13,w26,w91],[w224,w2,w4,w73,w42,w91],[w225,w2,w4,w98,w73,w91],[w226,w2,w4,w73,w42,w91],[w2,w1,w13,w98,w85,w91],[w84,w170,w2,w1,w13,w98],[w112,w2,w185,w1,w42,w91],[w2,w1,w98,w85,w73,w91],[w84,w170,w2,w1,w98,w73],[w84,w111,w2,w1,w13,w98],[w111,w112,w2,w11,w42,w91],[w111,w112,w2,w1,w98,w91],[w100,w2,w4,w1,w73,w203],[w2,w1,w73,w203,w227,w91],[w228,w2,w4,w73,w203,w91],[w229,w2,w4,w1,w73,w203]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 132 [17015197163623072863,14635320791905719979,12384070678233161643,15973048940758948255,17677156154598326187,18066953099710160154,13455383131286592945,1229115423265108474,2282161362853109675,16942279752208743099,17414154193762516432,18289979576089190321,8911559051057277873,14159054685468614899,17372838648869767153,17992917492296249655,1131810612047518816,141610724680699]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w84,w111,w2,w1,w98,w73],[w230,w2,w4,w1,w98,w91],[w2,w231,w4,w1,w98,w73],[w84,w2,w4,w121,w73,w42],[w2,w232,w1,w98,w73,w91],[w2,w233,w1,w98,w73],[w234,w2,w4,w1,w98,w73],[w161,w2,w1,w73,w126,w91],[w115,w161,w2,w4,w73,w91],[w84,w161,w2,w4,w1,w73],[w2,w4,w1,w98,w73,w235],[w205,w2,w1,w73,w126,w91],[w115,w205,w2,w4,w73,w91],[w205,w84,w2,w4,w1,w73],[w2,w236,w4,w1,w98,w73],[w2,w237,w4,w1,w98,w73],[w2,w98,w121,w73,w126,w91],[w84,w2,w1,w98,w73,w126],[w84,w2,w4,w98,w121,w73],[w115,w84,w2,w4,w98,w73],[w238,w2,w4,w1,w98,w73],[w239,w84,w2,w1,w98,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 48) (nx := stop_x_4) (decHints stop_P 50 [17496826452400783887,14647672689969032289,9280524655138205542,2233927024880059423,6192544031412973764,701639816375695360]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6))) ++ ((stop_d_5_7 ++ (stop_d_5_8 ++ stop_d_5_9)) ++ ((stop_d_5_10 ++ stop_d_5_11) ++ (stop_d_5_12 ++ stop_d_5_13))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append (LevelN_append stop_l_5_3 stop_l_5_4) (LevelN_append stop_l_5_5 stop_l_5_6))) (LevelN_append (LevelN_append stop_l_5_7 (LevelN_append stop_l_5_8 stop_l_5_9)) (LevelN_append (LevelN_append stop_l_5_10 stop_l_5_11) (LevelN_append stop_l_5_12 stop_l_5_13))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 334 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w2,w4,w240,w26,w91],[w168,w2,w4,w13,w77,w26,w91],[w241,w7,w2,w26,w42,w91],[w7,w2,w13,w149,w26,w42,w91],[w154,w7,w2,w13,w77,w26,w91],[w7,w2,w242,w13,w77,w26,w91],[w146,w7,w2,w4,w13,w106,w91],[w57,w243,w1,w13,w20,w42,w91],[w244,w2,w1,w49,w13,w91],[w2,w245,w1,w130,w13,w42],[w39,w57,w1,w13,w20,w42,w91],[w57,w1,w13,w20,w70,w91],[w154,w57,w1,w13,w20,w42,w91],[w57,w4,w20,w26,w42,w91],[w131,w57,w4,w1,w13,w20,w91],[w2,w20,w26,w42,w70,w91],[w2,w1,w13,w20,w42,w209,w91],[w246,w4,w1,w13,w20,w42,w91],[w154,w2,w1,w13,w247,w91],[w21,w57,w1,w13,w70,w91],[w154,w2,w1,w248,w13,w42],[w249,w2,w1,w248,w13,w42],[w250,w100,w1,w13,w70,w91],[w250,w154,w100,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 355 [4469231221773663095,194464553595548391,12730284962574624830,13005060140600869303,5528085837372919879,4952467220903367009,14992320796864266705,14326298555433294257,12835365452333518670,13392785806797532556,15906669593041162476,7416743542174841305,4941646500000122538,6624027267516616409,1100337666480442459,2270081061617602147,2253511711565779191,4832196440064078071,4816454168543676943,12876964698481839972,11191080311788169400,7065943593186643020,14004817294637613583,12410578279768184247,2187513137993555116,7898077676539989196,6587998471142531298,5120326973252201819,11329714463965843214,6601040497691351980,4255510005292929371,18202315334653615419,11212780875347106715,4268020925578779597,4255456602485375930,4268105521693547366,14747826295767359436,3722806620950629995,12514003889294097612,261133974637]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w39,w100,w1,w49,w13,w42,w91],[w154,w100,w1,w49,w13,w42],[w2,w1,w49,w13,w128,w91],[w2,w142,w1,w49,w13,w42,w91],[w57,w4,w1,w13,w129,w42,w91],[w2,w1,w13,w129,w42,w70,w91],[w251,w57,w1,w13,w70,w91],[w69,w251,w57,w4,w13,w42,w91],[w57,w1,w130,w13,w70,w91],[w57,w4,w130,w13,w26,w42,w91],[w69,w57,w4,w130,w13,w42,w91],[w131,w57,w4,w1,w130,w13],[w2,w142,w1,w130,w13,w42],[w39,w2,w1,w252,w42,w91],[w2,w130,w13,w26,w42,w70,w91],[w131,w2,w4,w130,w13,w26,w42],[w253,w10,w4,w1,w13,w42],[w10,w39,w254,w1,w13,w42,w91],[w255,w10,w153,w4,w1,w13,w42],[w10,w57,w142,w1,w13,w42,w91],[w10,w39,w57,w1,w13,w256,w91],[w10,w57,w1,w257,w13,w91],[w10,w57,w13,w26,w70,w91],[w69,w10,w57,w13,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 332 [14101812524228628413,11801317539723001555,1129784323527762143,14754703615794660295,6567001764084829379,6912069529288183290,15614773602473054460,15568425336313003704,13174952741276951030,2265575486837413301,10151387101309899250,11597084675686856463,11064395401063476751,14469520167360592495,13096143123335061752,1135462113965620949,16145306743783614666,10143505007827342832,10127646657904282749,17926534167812578941,9046743730609807205,1047606344224181384,15697575295424313501,15622922042130882265,15622934119796300244,18433167114594480078,1088634165872369062,13964923557038047168,5531179816179182668,2615347536197266219,13449351138212744381,7921107470768152213,18363180750800268013,17645368777871510641,11188946178631353364,7647669234811990559,8211189103457091860,4908382748534927860,1255957915960995089,94708]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w10,w57,w148,w1,w13,w91],[w255,w10,w57,w1,w13,w70,w91],[w10,w57,w1,w13,w209,w91],[w10,w154,w57,w13,w26,w42,w91],[w255,w10,w154,w57,w1,w13,w42],[w155,w10,w57,w4,w26,w91],[w131,w10,w57,w4,w13,w26,w91],[w10,w57,w4,w1,w214,w91],[w131,w255,w10,w57,w4,w1,w13],[w10,w154,w100,w97,w13,w42],[w10,w154,w171,w100,w13,w42],[w10,w39,w100,w1,w13,w174,w91],[w10,w154,w100,w1,w13,w174],[w10,w39,w132,w100,w1,w13,w91],[w10,w154,w132,w100,w1,w13],[w10,w132,w100,w4,w87,w1,w13],[w10,w39,w132,w1,w13,w42,w91],[w10,w100,w1,w13,w42,w128,w91],[w100,w1,w257,w13,w42,w91],[w10,w179,w1,w13,w42,w91],[w258,w100,w4,w1,w13,w42],[w10,w2,w1,w13,w42,w133,w91],[w10,w39,w2,w73,w42,w91],[w259,w2,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 375 [16057319974398781730,17374625068635302875,11213057928483434865,17705637442223219852,15756062165126859888,8210369019496803291,5485156711666784716,15439706571794219258,1081128990614298222,1035844411099683600,1081141122555453354,2310300373770833728,13469576546046878658,4369558423537100727,16634529850923752479,17802462203340495232,15904476508388690032,7893887092668182150,14821811264718466317,1424198713847124931,14108387221348135387,7859831052448282323,15838100430233866605,17667460405718355419,14823277995603865444,13899147354786157507,15480793607013655036,17634377582129501904,8914592128948813268,15352590103217986427,13604452627147969976,12451534577945332924,14719058099809516379,5425567049649576795,14698618447614364924,13671464794503564492,15748434390957672877,11339409458661702828,15330504643972136093,17115020847691645650,18198713078810718539,13528460003182096609,2290833559049066971]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w260,w2,w1,w13,w42,w91],[w10,w2,w13,w26,w42,w209,w91],[w10,w246,w4,w13,w26,w42,w91],[w255,w10,w246,w4,w1,w13,w42],[w2,w242,w1,w134,w13,w42],[w2,w261,w1,w134,w13,w42],[w2,w4,w1,w134,w188,w42],[w262,w2,w1,w13,w42,w91],[w263,w39,w2,w26,w42,w91],[w113,w2,w1,w137,w26,w91],[w2,w4,w137,w26,w211,w91],[w145,w2,w4,w1,w137,w26,w91],[w145,w2,w4,w137,w26,w91],[w2,w4,w87,w137,w26,w42,w91],[w144,w2,w4,w137,w26,w42,w91],[w146,w2,w4,w1,w137,w26,w91],[w131,w2,w4,w1,w137,w26,w91],[w113,w2,w137,w26,w91],[w146,w2,w4,w137,w26,w91],[w131,w2,w4,w137,w26,w91],[w138,w4,w1,w13,w137,w91],[w2,w4,w1,w214,w137,w91],[w2,w4,w1,w13,w137,w139,w91],[w2,w4,w1,w137,w73,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 475 [11212762112509017036,14725587974811773853,11226237311543647180,11226227090806000475,5385657606810060575,13041753031764988971,13400682590266805179,3142741458474540445,11317064089850205324,3119257630583594892,4407725236026520619,12877023767952247252,13522863672811846754,13041577537285496251,5497784933364833097,13457962648431932084,16091629653645769673,4760193951330842417,12514695171344240414,1039448399944745487,4677476162916759083,770133938525615259,5313789798868823102,7688404010385840896,12365552704194985327,6946297726594887904,612507951575112448,48449928863267520,16179661169130253227,15114960990607424176,14608721844511643132,12514373802185048083,3117252095113940459,17503718045685684996,15267223491649331232,13722303905356210658,12745375628818858217,14533122622004834762,13114513021505096123,13381402530024219314,3703647866702244618,3463475490518138982,4268051510057672718,12949658103910972578,12254225223347038163,2513075258557450812,4323697376100266016,2295669291259739227,13817184131531896756,480918846]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w2,w4,w1,w143,w137,w42,w91],[w2,w38,w1,w137,w26,w91],[w2,w38,w137,w26,w91],[w2,w264,w1,w137,w26,w91],[w2,w242,w1,w137,w26,w91],[w2,w4,w87,w137,w26,w91],[w144,w2,w4,w137,w26,w91],[w2,w264,w137,w26,w91],[w2,w242,w137,w26,w91],[w265,w2,w4,w26,w91],[w2,w4,w1,w137,w73,w91],[w2,w4,w1,w143,w137,w91],[w2,w266,w1,w13,w267,w91],[w2,w4,w1,w267,w88,w91],[w268,w154,w2,w1,w88,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 352 [4806108970945343551,14614122258544499614,4806548902956319775,4760074574475707060,16441282273254195502,1459480860897167805,16839491355773037380,16840169246043011779,1288528555258278608,17442232436121682244,14533613110657035008,2374557309517646266,13964202576413990428,14132045028458762703,68313481023904977,17873020829422648475,16050473727301765123,284306236094005260,284220474221773327,4912095469277859100,3333159508171023403,3117664413623729729,15197874013759912932,2173864424803229250,5628341412942447585,2246524296475454996,8875822972947059140,16934695666484898795,13925691559440551600,13817838398578115057,2030502401214824126,1124457871363563,10213015975841586011,10199946234096434029,11269867082065812582,7898728717208538477,3110580407817313645,8138261620076495075,3705693320321351908,1133]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w268,w154,w2,w1,w13,w269],[w268,w154,w2,w1,w13,w267],[w39,w2,w1,w13,w267,w91],[w268,w57,w1,w13,w70,w91],[w268,w154,w57,w1,w13,w42],[w131,w268,w57,w4,w1,w13],[w270,w2,w1,w13,w42,w91],[w22,w57,w1,w271,w42,w91],[w22,w57,w142,w1,w13,w42,w91],[w22,w39,w57,w1,w26,w42,w91],[w22,w39,w57,w26,w42,w91],[w22,w39,w57,w87,w13,w42,w91],[w22,w144,w39,w57,w13,w42,w91],[w22,w57,w1,w26,w70,w91],[w22,w57,w26,w70,w91],[w22,w57,w87,w1,w13,w70,w91],[w22,w144,w57,w1,w13,w70,w91],[w22,w154,w57,w1,w26,w42,w91],[w22,w154,w57,w26,w42,w91],[w22,w89,w4,w1,w26,w42,w91],[w22,w108,w57,w1,w26,w42,w91],[w145,w22,w57,w4,w1,w26,w91],[w145,w22,w57,w4,w26,w91],[w22,w57,w4,w87,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 478 [3286802465539813062,7627367966020407197,3274388314506320582,3286903825753290285,18003661507482029981,1111594631045094768,13093319693215912663,13382967279608248757,13094696213441525177,13001167691917960389,4928362153491787077,14155082212000974406,3106998923937729240,5104500793146019564,8138255983855291501,14343716612230267108,12485965443383866440,6983063454033480772,12819087806101348550,3110652691321049023,886378982667764404,4342542888060105742,5493433987192462235,4369671358947040068,18108870447639808442,3151564958611512144,11172948749650201387,14145201403150092724,1120300960561345732,1091547610647310581,5494658792500190996,12982517945805867915,730741972818522114,8011421827183019204,15769716504410118879,13034696055965370810,8011342866628654146,12822280969576792064,15281246366276234669,17637438709081875702,7903044386938470422,10392634417265827604,14029856288213897164,3151564970932215620,17602796212223427252,4832252015722214448,4372390213813258676,4344201918571233759,13167570522091535515,309258102421237986,13677678797118700208,2661628422308608969,4292128581568947]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w22,w144,w57,w4,w26,w42,w91],[w146,w22,w57,w4,w1,w26,w91],[w131,w22,w57,w4,w1,w26,w91],[w22,w89,w4,w26,w42,w91],[w22,w108,w57,w26,w42,w91],[w146,w22,w57,w4,w26,w91],[w131,w22,w57,w4,w26,w91],[w22,w57,w4,w1,w214,w91],[w22,w57,w4,w1,w13,w139,w91],[w145,w22,w57,w4,w87,w13,w91],[w145,w22,w144,w57,w4,w13,w91],[w22,w57,w4,w1,w73,w42,w91],[w22,w57,w4,w1,w143,w42,w91],[w22,w2,w26,w42,w128,w91],[w22,w2,w87,w13,w42,w128,w91],[w22,w2,w1,w13,w42,w133,w91],[w22,w2,w142,w26,w42,w91],[w22,w39,w35,w26,w42,w91],[w22,w39,w2,w77,w26,w91],[w146,w22,w39,w2,w26,w91],[w22,w39,w2,w73,w42,w91],[w22,w39,w2,w143,w42,w91],[w22,w35,w1,w26,w42,w70,w91],[w22,w2,w26,w70,w211,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 461 [16095679184907121885,10956690312289862327,16086783770763123380,12695192942275639258,13262989886545071577,17356926812843699977,12876652286871400576,11189672977828985010,14534321129296818660,12730456849039215035,6945412277453761353,13531553030462180870,12342598155350225586,1009340898236803908,3529636541354738447,12661887301299874477,11533334781390016442,17514217736313084476,17586317898406867504,17514288938211904560,11457561135907289613,1005252347325838334,11174751952194035514,1118066172961141220,13046719980919626565,12363539800944851130,16078348814990000625,17352289966733048480,9418200116171084829,14135475617139018539,13309478626518549168,13957131104793833672,2182197097102622954,4922700287886175115,1017052982767469740,13927861516496496349,17753703043251166412,12442490960589688656,12402101714283240347,16990597859766439612,14040747108826767824,16274544275033409131,13025752285689723584,883252065121522388,14199721579474865228,5494659891290362576,14177543575260908556,5497802282067219796,3887401222475287564,17658503099868038159,11203671663249847444,13137273223102771686,13453676393774364265,343622366309036264]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w22,w2,w148,w1,w26,w42,w91],[w22,w2,w148,w26,w42,w91],[w22,w2,w87,w26,w42,w70,w91],[w22,w144,w2,w26,w42,w70,w91],[w146,w22,w2,w1,w26,w70,w91],[w22,w2,w1,w149,w26,w42,w91],[w22,w2,w1,w26,w42,w209,w91],[w22,w35,w26,w42,w70,w91],[w146,w22,w2,w26,w70,w91],[w22,w2,w149,w26,w42,w91],[w22,w2,w26,w42,w209,w91],[w22,w147,w1,w13,w70,w91],[w22,w99,w2,w1,w13,w42,w91],[w22,w2,w1,w73,w42,w70,w91],[w22,w108,w35,w1,w42,w91],[w145,w22,w35,w4,w26,w42,w91],[w146,w22,w35,w4,w1,w42,w91],[w22,w108,w2,w1,w77,w91],[w22,w147,w4,w26,w42,w91],[w22,w138,w4,w1,w26,w42,w91],[w22,w138,w4,w26,w42,w91],[w22,w2,w4,w26,w42,w139,w91],[w22,w2,w4,w26,w272,w91],[w22,w79,w4,w1,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 468 [1989272670546119467,3110662547428838171,13381368234005696075,12736431103179789554,16715595661432172977,2246532812780337819,770642679107724532,1004372553273973659,16095754133691741210,16098706968612487361,13240441802042288705,17965124671580620722,868239918924135415,4912093153850560139,15464026125369405446,5062625844955333330,12322123418318580494,11173712478184647563,12885333563936002790,12806744270487369465,5311005286309476273,4815109049120705326,13310865550462269876,11181764540406282425,11189107176107983727,17637270192293851620,11181078073545802784,13026866125060289039,2932320243554765240,7668121307813677838,15841614801109255789,8139803737398922411,11338677045612835050,1008383058709838716,17397305269341329691,12876013026990328740,3261779494314752178,14830868989483912004,995368979016102353,14757286910147494580,16941482130614754203,16271557326612020027,7116463468009607618,13594960085564242974,8842462362729838251,14036228876514778939,13584781660451704418,7767221081432252587,14461536070467276715,12878800812796603067,12813262914903521970,15120285722142818538,13121232887323425297,10]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w146,w150,w2,w4,w1,w26,w91],[w146,w22,w79,w4,w1,w26,w91],[w151,w146,w22,w2,w1,w26,w91],[w22,w246,w4,w1,w26,w42,w91],[w22,w79,w4,w26,w42,w91],[w146,w150,w2,w4,w26,w91],[w146,w22,w79,w4,w26,w91],[w151,w146,w22,w2,w26,w91],[w22,w246,w4,w26,w42,w91],[w145,w22,w2,w4,w73,w42,w91],[w57,w273,w1,w97,w13,w42,w91],[w132,w100,w4,w1,w50,w13,w91],[w100,w1,w50,w13,w70,w91],[w100,w4,w87,w50,w13,w42],[w69,w2,w50,w13,w70,w91],[w2,w87,w50,w13,w70,w91],[w2,w4,w50,w73,w42,w91],[w2,w4,w1,w274,w275,w91],[w2,w276,w1,w13,w42,w91],[w69,w153,w2,w4,w26,w42,w91],[w153,w2,w4,w87,w13,w26,w42],[w153,w2,w4,w13,w106,w26,w42],[w69,w153,w90,w4,w13,w42,w91],[w152,w153,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 424 [2018002627740225711,7688579007255399098,9153560429053262497,13448033199423872847,3183107594096200650,13839401603462926566,12374953921235258043,12351885849462766070,5899551352613299883,7398082315237898932,100769029985868971,13595081629751165158,7689409408776518827,1129108647347088054,1094639788032551603,14608492708181490632,12747064546487757499,5382381732696873658,15759592492982250254,1021508910225993922,3529373757945031724,18065834399592393472,12307950168104021296,6573867819826987551,12022040027738356955,13164267613604237560,1292849245361255861,18306880633208631530,12014123501789815825,9810236028335319915,4516084641803795708,16001048621514817039,13091981735022480604,13119532240546635541,15081512890657257656,17374853213463765238,17658364351691493146,15060599903549591816,1640734479810094783,8893619132644901551,13742383385717839553,3359933795329474510,273097389067943073,14830282915865168478,13382933014459824573,1984870280458206653,16988701187461042629,11285030010445843797,5579253216433773981,14193184245715660109]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w153,w2,w4,w1,w13,w73,w42],[w153,w2,w4,w1,w73,w42],[w57,w100,w96,w13,w26,w42,w91],[w69,w57,w100,w96,w13,w42,w91],[w57,w100,w1,w97,w13,w70,w91],[w154,w57,w100,w1,w97,w13,w42],[w131,w57,w100,w4,w1,w97,w13],[w57,w1,w97,w13,w42,w70,w91],[w57,w1,w97,w13,w70,w91],[w69,w57,w4,w97,w13,w42,w91],[w57,w4,w87,w97,w13,w42],[w86,w57,w4,w1,w13,w42,w91],[w57,w100,w1,w13,w88,w70,w91],[w154,w57,w100,w1,w13,w88,w42],[w57,w100,w4,w88,w26,w42,w91],[w131,w57,w100,w4,w1,w13,w88],[w39,w57,w1,w13,w88,w42,w91],[w57,w1,w13,w88,w70,w91],[w154,w57,w1,w13,w88,w42],[w57,w4,w1,w88,w26,w42,w91],[w57,w4,w88,w26,w42,w91],[w145,w57,w4,w1,w13,w88,w91],[w57,w4,w87,w1,w13,w88,w42],[w155,w57,w4,w1,w88,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 393 [11357253373041524045,17662903665347804477,5570175716341726660,5495738210021293885,5498012241254158577,967577630661356353,17950651571357994124,17427466065824612178,10154225125567576935,7884978308182420114,14848123820250886687,17617837619789379576,1123966921144752929,3103227669772312478,13966173813479295884,14467355910229850312,10127607640231786488,10095116785688767981,12650880180322012177,7873640404481769715,13025760971431735508,9154988382215004994,11461928659205124341,13019736645328834810,11801912418957472578,5480389093270549679,5066829061863031183,14179097833388787214,2252950031502603876,7875338411295318514,6560976900880134628,1028169622075840859,15762850127716466911,4907813064867132234,16355618386914265007,940560690904450772,17775580293166479100,1037111471973594746,6981532367086118927,12485691334872655887,1109716145295830340,10817077655144071416,3435350405906530548,10343717196668893182,4332335920743178994,15052756619723928675,8139807793011377258,12485228273397201951,48908459575408815]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w131,w57,w4,w1,w13,w88],[w57,w100,w4,w13,w26,w174,w91],[w69,w57,w100,w4,w13,w174,w91],[w154,w132,w57,w100,w1,w13],[w100,w156,w1,w13,w42,w91],[w57,w157,w1,w13,w42,w91],[w57,w100,w1,w13,w271,w42,w91],[w39,w57,w100,w13,w26,w42,w91],[w69,w39,w57,w100,w13,w42,w91],[w155,w39,w57,w100,w1,w13,w91],[w57,w100,w1,w13,w26,w70,w91],[w57,w100,w13,w26,w70,w91],[w69,w57,w100,w13,w70,w91],[w57,w100,w148,w1,w13,w91],[w57,w100,w87,w1,w13,w70],[w241,w57,w100,w1,w13,w91],[w154,w57,w100,w1,w13,w26,w42],[w154,w57,w100,w13,w26,w42],[w69,w154,w57,w100,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 499 [15771094917109700109,13897936252182775402,940804606930980337,10164177278102441741,71446338504425713,14531193514138595627,12949453985432616083,10649267862860313525,14106341438288350378,967444049739660460,12161143396126010733,17991781684057598348,3075322721986988561,13340291157997967762,13915956777490030527,1005373356566755523,973049967578766220,7052421830832341775,8714904311613905146,1460027647738240396,1120285769493716812,17405419684131251139,12619633847112545417,17632702084139524598,5504627503060422517,6949581322224670284,7052431817525972068,12975139091281736769,5391669801508605513,2182797562507905855,13925991244088959263,5072395436187457044,2182787749202575134,15910052876584232898,1043890412621733803,12967850290487017690,17924868314427725583,12821164375679117085,1091272491764682982,17099126414437718782,9214638382130973165,6705030315858512067,8501000430469024861,17926795877609823759,12996205513393609741,4904082003043138757,16702244273914652610,5192447027027124128,13897901952134609300,4985366226206579417,15973445407878202284,3102492831247026863,3523131334317719822,6337776177866683203,1437965346882854388,15929194145268814052,4957008402620617722,2175490052791872276,294968816100]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w154,w57,w100,w277,w1,w13],[w155,w154,w57,w100,w1,w13],[w69,w57,w100,w4,w26,w42,w91],[w145,w57,w100,w4,w13,w26,w91],[w57,w100,w4,w87,w13,w26,w42],[w155,w57,w100,w4,w1,w26,w91],[w131,w57,w100,w4,w1,w13,w26],[w89,w100,w4,w13,w26,w42,w91],[w108,w57,w100,w13,w26,w42,w91],[w155,w57,w100,w4,w26,w91],[w146,w57,w100,w4,w13,w26,w91],[w57,w100,w4,w13,w106,w26,w42],[w131,w57,w100,w4,w13,w26],[w57,w158,w4,w1,w13,w42,w91],[w69,w57,w158,w4,w13,w42,w91],[w69,w278,w57,w4,w13,w42,w91],[w131,w69,w57,w100,w4,w13],[w219,w57,w100,w4,w1,w13],[w57,w159,w4,w1,w13,w91],[w57,w100,w4,w1,w13,w214,w91],[w57,w100,w4,w1,w214,w91],[w155,w57,w100,w4,w87,w1,w13],[w57,w100,w4,w1,w13,w279],[w57,w100,w4,w280,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 458 [14541159696897313340,14741347884346457235,15906946760401763497,14532462667193020666,14757184618410644428,13746052918179180047,4371884679066992322,5237483022388880188,6277444230679145204,2159791666811048758,8644889221954335847,10444849376634571997,4210221818234404276,8717455404861211121,12956202832740416175,10516972607590666147,18289243291775405875,17637305898483177008,6921860269572558720,17358580381131149102,11173447172230428208,3527179611240724495,16117592498971165869,17423599154135779441,17489745766691691904,14831214589822682256,15297272924536007384,7161621597716864362,10817072681866747357,1293256532473147878,2239821594727117279,5391568201573331217,2247563461637653677,16614333381955957609,11302290122483841921,15433338721398393513,2478893395398257864,13473639412417151722,2158283884066520239,3295993696114253671,4366817685799611663,3292873002092393231,18031477983450034666,14572538612337839121,15847431580872871587,16057799819117976460,17925395378634668606,4265818400065532774,12747031705001081805,14815097627515604927,6822313987260995177,14532462669071633101,16096527293075]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w2,w160,w1,w13,w42,w91],[w2,w156,w13,w26,w42,w91],[w69,w2,w156,w13,w42,w91],[w2,w156,w277,w1,w13,w91],[w2,w156,w87,w13,w42,w91],[w144,w2,w156,w13,w42,w91],[w69,w57,w2,w271,w42,w91],[w57,w2,w87,w13,w271,w42,w91],[w144,w57,w2,w13,w271,w42,w91],[w155,w57,w2,w1,w271,w91],[w281,w57,w2,w1,w13,w42,w91],[w57,w2,w142,w13,w26,w42,w91],[w69,w57,w2,w142,w13,w42,w91],[w155,w57,w2,w142,w1,w13,w91],[w155,w39,w57,w2,w1,w26,w91],[w155,w39,w57,w2,w26,w91],[w39,w57,w2,w13,w73,w42,w91],[w39,w57,w2,w73,w42,w91],[w155,w39,w57,w2,w87,w13,w91],[w39,w57,w2,w13,w143,w42,w91],[w155,w144,w39,w57,w2,w13,w91],[w89,w2,w1,w13,w26,w70,w91],[w69,w57,w2,w26,w70,w91],[w57,w2,w87,w13,w26,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 389 [13541175551219923963,15827652372611443387,17430103924376722333,13009645123513132573,11187257968143846209,10055409373936305423,16472747154364481857,13425505856175936689,6980398714724159993,13316502829708407328,13020270740010814909,12745669759728558045,18253360554248293821,15842345123360931291,12775388174033427709,5520027875611987476,4913695534767869772,5583350952905939377,17374239816634909455,3527179481621744768,13033999629997017949,4378048377590495905,12263569032224714996,13497054626456634107,15821474592700440058,11212603121343525562,13950824228851532276,16089589334532180411,2253142101991693425,4681508628806793468,17586360059995958604,16080930724398620453,1243262745618725745,15126971083687909519,17641682505026012147,10127730306962284352,3321616965792482319,15500819054835240012,6858221649478518031,17402435956322606579,2157821671740322096,15968401012920810020,17586012149466642447,72529360142270616,12763751120199909855,1851431625824080562,2159190901073952989,1293394327153932127,1489]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w144,w57,w2,w13,w26,w70,w91],[w241,w57,w2,w1,w26,w91],[w89,w2,w13,w26,w70,w91],[w21,w57,w13,w26,w70,w91],[w241,w57,w2,w26,w91],[w57,w2,w13,w106,w26,w70,w91],[w282,w57,w2,w13,w26,w70,w91],[w90,w57,w1,w13,w70,w91],[w69,w2,w283,w13,w70,w91],[w69,w90,w57,w13,w70,w91],[w99,w57,w2,w1,w13,w91],[w152,w57,w1,w13,w70,w91],[w57,w2,w1,w13,w73,w70,w91],[w57,w2,w1,w73,w70,w91],[w284,w57,w2,w1,w13,w91],[w155,w154,w57,w2,w1,w26,w91],[w155,w154,w57,w2,w26,w91],[w69,w89,w2,w4,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 487 [5520076141836246792,10055233247869263711,162728892977320164,13975483302871518721,1080937644435983391,15952134009958095571,11169080505227852470,8000082115773062555,16616972135752994400,1009512061363232241,15053757190688477083,17733686739833829821,17993131694979609633,9358235873533697825,69822416857023589,12684581883627205108,17501058546016144968,5192402159371288704,1129749850865545460,12823069703784166600,4575921670890577693,17591606454375958968,14415773582389523473,7860386918482193112,10322556107010956123,1157431776213478937,2261195209281969966,14177641352548551521,1841762336455110660,1085923527754859550,13094879478053867886,13382923685809076421,6592244676082471141,17927926029186223195,11173883243941078813,7860389789505757851,7860700468059396955,1126171551144390509,14558814111064486132,9510000895156281588,3094274603195043585,9808267700648085745,1243262638261137901,1148965380462018063,1093838420723169486,6563186230670858964,2421629671326069083,6582992013222417842,6706312622177504273,17605409455270576748,14324178222201876224,17600316593136245579,4842231183935386672,16069622249760309263,9437591337796963201,164319]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w155,w89,w2,w4,w1,w26,w91],[w155,w108,w57,w2,w1,w26,w91],[w90,w57,w4,w26,w42,w91],[w57,w2,w4,w1,w214,w26,w91],[w57,w2,w4,w214,w26,w91],[w57,w2,w4,w13,w26,w139,w91],[w152,w57,w4,w13,w26,w42,w91],[w155,w57,w2,w4,w87,w26,w91],[w57,w2,w4,w143,w26,w42,w91],[w155,w144,w57,w2,w4,w26,w91],[w57,w2,w4,w1,w181,w26,w91],[w2,w285,w4,w13,w26,w42,w91],[w21,w89,w4,w13,w42,w91],[w155,w89,w2,w4,w26,w91],[w89,w2,w4,w26,w42,w91,w104],[w89,w2,w4,w13,w106,w42,w91],[w282,w89,w2,w4,w13,w42,w91],[w57,w2,w286,w13,w26,w42,w91],[w155,w108,w57,w2,w26,w91],[w57,w2,w4,w13,w26,w287,w91],[w131,w57,w2,w4,w13,w106,w26],[w57,w2,w4,w181,w26,w91],[w69,w57,w2,w4,w214,w91],[w69,w288,w57,w4,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 341 [4385832590416765344,8629446902158635628,9358305265526903148,10309139838261179067,13976534510316817945,16145407879923073274,17774316162110130864,11222015532849106816,3109446008426987708,17460363924635483076,3507196905751807261,5533597615049994929,770135296352132352,11459888823613316571,14535947927418899898,3209010162795884235,7570376052735139077,16609554526125488399,17807063980292076016,17501093771665860144,62377130340606336,13128265659256596019,13262873248126435577,9358254913465989306,3416013292003328252,1095373823046496004,14630241567394181363,12885290963585433848,10055211626445615346,4675497591939975604,14415911660458822068,17427439830476735684,17874519799766461232,3459047690425536387,7398113903923171075,11222015532849614863,135391308502117308,7016760711721290768,9291326351231618987,12910095]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w69,w2,w289,w13,w42,w91],[w69,w290,w2,w4,w13,w91],[w57,w2,w4,w87,w13,w214,w91],[w144,w57,w2,w4,w13,w214,w91],[w255,w57,w2,w4,w1,w214,w91],[w207,w57,w4,w1,w214,w91],[w57,w2,w4,w87,w214,w91],[w144,w57,w2,w4,w214,w91],[w291,w57,w2,w4,w1,w214,w91],[w145,w57,w2,w4,w13,w73,w91],[w145,w57,w2,w4,w73,w91],[w57,w4,w1,w13,w292,w42,w91],[w255,w152,w57,w4,w1,w13,w42],[w155,w57,w2,w4,w1,w73,w91],[w161,w2,w4,w1,w73,w42,w91],[w71,w2,w4,w1,w73,w42,w91],[w93,w57,w4,w1,w73,w42,w91],[w57,w2,w4,w1,w98,w73,w91],[w155,w57,w2,w4,w1,w143,w91],[w162,w2,w148,w13,w26,w91],[w162,w144,w2,w13,w26,w70,w91],[w162,w241,w2,w1,w26,w91],[w162,w2,w1,w13,w149,w26,w91],[w162,w2,w1,w13,w26,w209,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 341 [4806106890910141323,1101997288092398612,1783708995899437299,13168807210861467244,12790501880735268573,3400484966772046029,14823811395677629877,9292794972071962827,2030748163111685290,1110897939272606666,13974019702889984243,14825519088705347000,1156776233696869816,3448504474896489435,17128649375922834133,3448590942965027568,10092217845025926581,15600737458156518619,292520750769891838,7821642600570863888,17144514309898763985,4418592053771638465,2243193060262198705,15236653565731533109,8321369013554743539,9808273468804308465,8205549853574468063,14933910104663107839,17420083749590924310,11475441364056672285,12759174800335183354,1459925704809320881,7057441409276845588,12754314051421782372,12876269303602417145,1459695583220466353,6553019019792818702,1593055310694387185,12745588001369874892,1493]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w162,w241,w2,w26,w91],[w162,w2,w13,w149,w26,w91],[w162,w2,w13,w106,w26,w70,w91],[w162,w282,w2,w13,w26,w70,w91],[w162,w2,w13,w26,w209,w91],[w162,w69,w2,w13,w209,w91],[w162,w2,w1,w13,w293,w91],[w162,w99,w2,w1,w13,w91],[w162,w255,w2,w148,w1,w13,w91],[w162,w2,w4,w143,w26,w42,w91],[w162,w155,w144,w2,w4,w26,w91],[w162,w155,w2,w4,w1,w143,w91],[w2,w96,w1,w13,w129,w42,w91],[w2,w96,w1,w294,w13,w91],[w251,w2,w96,w13,w26,w42,w91],[w2,w96,w1,w295,w13,w42,w91],[w2,w96,w1,w13,w267,w91],[w2,w96,w1,w296,w13,w42,w91],[w100,w2,w1,w13,w163,w91],[w100,w2,w164,w13,w26,w42,w91],[w297,w100,w2,w13,w26,w42,w91],[w297,w69,w100,w2,w13,w42,w91],[w100,w2,w96,w87,w13,w26,w42],[w173,w2,w96,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 346 [16153076717682633537,5065448288465365776,6554937442317689118,5382281609595450799,11095381410538265371,17501344579138669515,1606704375784346721,11196502625086426188,15050832369371773121,11194533360869284630,7610990028189774260,3110655062119855819,7059871807071433745,5481281729406386913,13092267868441089041,14716421154544882101,4759763982769835067,4308884418574637842,1713551265519481777,13094433417467198459,14254140318621158597,5533671101612960968,12784328489169816678,13315115567280111882,13093850679843191742,15338060543717332693,12830610682922906550,4448233091331703217,14681381519182116276,15136353103680093388,6754175533430591719,7884410943067161786,9289337978933652139,15601473923887327853,1950332094028961237,10511133434413387021,1274817086202626515,14335347634343035151,18265521521060286708,53408963451]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w35,w100,w96,w13,w26,w42,w91],[w100,w2,w298,w13,w26,w42,w91],[w100,w2,w96,w13,w77,w26,w91],[w146,w100,w2,w96,w13,w26,w91],[w100,w2,w96,w13,w106,w26,w42],[w100,w2,w96,w1,w13,w73,w42],[w100,w2,w96,w1,w73,w42],[w2,w164,w13,w26,w42,w91],[w255,w2,w164,w1,w13,w42],[w2,w298,w1,w13,w26,w42,w91],[w2,w298,w1,w13,w42,w91],[w2,w96,w1,w13,w77,w26,w91],[w2,w96,w1,w13,w77,w91],[w2,w298,w13,w26,w42,w91],[w2,w96,w13,w77,w26,w91],[w132,w2,w4,w1,w13,w165,w91],[w154,w100,w2,w1,w13,w165,w42],[w2,w4,w97,w165,w42,w91],[w132,w2,w4,w1,w165,w91],[w154,w100,w2,w1,w165,w42],[w2,w4,w1,w13,w88,w166,w91],[w100,w2,w4,w13,w26,w166,w91],[w154,w299,w100,w2,w1,w13],[w167,w2,w4,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 355 [17921162887227831372,13911544554937326368,1220774274675618256,18141078839404486671,13911374006867905805,7801308842174759600,14644895143812974860,7799457272844562703,17623112595505102094,1066013140086208736,13314208263769475901,5412002163167705272,9303112242920995505,15568411181634936603,14662518943898786485,12804221639466600207,13599945988461868219,13576415475591327969,1564352575107942159,12951152741211424449,13592140532431637443,12805055027635522492,13529296729400197393,13983602517437641148,14683542116320604395,7876070537609408742,13598742915681573692,16001127932079484054,10141176074331495478,16050467959138585784,15624913141288720515,5570228832284821960,13224716887517928813,9857126905173215356,11357283899469068445,1111792033829867745,16132736928056115655,13299656879978567825,4277237451371638810,12819561467327757147,9366582106946521628,14666115109199858845,10140009252472482795,607898427198]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w154,w168,w2,w97,w13,w42],[w86,w168,w2,w4,w13,w42,w91],[w154,w168,w2,w1,w13,w88,w42],[w168,w2,w4,w88,w26,w42,w91],[w2,w4,w1,w169,w13,w91],[w132,w168,w2,w4,w13,w26,w91],[w154,w168,w100,w2,w13,w26,w42],[w154,w254,w2,w1,w97,w13,w42],[w2,w4,w1,w300,w13,w42,w91],[w154,w100,w2,w97,w13,w26,w42],[w69,w154,w100,w2,w97,w13,w42],[w86,w154,w100,w2,w1,w13,w42],[w100,w2,w4,w1,w97,w73,w42],[w100,w2,w4,w97,w13,w73,w42],[w100,w2,w4,w97,w73,w42],[w86,w100,w2,w4,w87,w13,w42],[w2,w87,w97,w13,w42,w70],[w86,w2,w1,w13,w42,w70,w91],[w170,w2,w87,w97,w13,w42],[w2,w4,w87,w97,w73,w42],[w301,w2,w4,w87,w97,w42],[w86,w2,w4,w87,w13,w42],[w171,w2,w4,w13,w129,w42,w91],[w2,w4,w1,w13,w129,w174,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 309 [15621734456727744744,10511309762163838342,18356314266883923591,18315914124783823133,17637411216197971329,11285135526724755440,7876157402544557421,17652861090281790877,15212223256842014619,15096082516059062781,17626434372437261766,7751900493799779792,12808477660290036627,1224055840622901388,15601543113281175311,1098183683129539763,14649432495393129425,14644951712794623435,4417410342121721291,8973649383451823307,10127531203797921293,13407157944527473611,2296714721979040236,10123544391313259790,18137597355196218571,9083197025455775047,10362722033128826909,14460089565346040008,10137902836632574202,17431443547533126686,18162609072548657368,14970266160349376760,14695526026399681727,10140077824411222248,9075019063622569742,1881928152744005973,2377779515710287020,3355051768470769436,4218682687468]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w132,w2,w4,w1,w13,w129,w91],[w154,w100,w2,w1,w13,w129,w42],[w100,w2,w4,w13,w26,w302,w91],[w69,w100,w2,w4,w13,w302,w91],[w154,w100,w2,w1,w294,w13],[w251,w154,w171,w2,w13,w42],[w251,w2,w4,w13,w26,w174,w91],[w69,w251,w2,w4,w13,w174,w91],[w251,w132,w2,w4,w13,w26,w91],[w69,w251,w132,w2,w4,w13,w91],[w251,w154,w100,w2,w13,w26,w42],[w69,w251,w154,w100,w2,w13,w42],[w154,w100,w2,w1,w13,w303,w42],[w100,w2,w4,w87,w13,w303,w42],[w171,w2,w4,w1,w13,w267,w91],[w268,w154,w171,w2,w1,w13,w42],[w154,w171,w100,w2,w13,w26,w42],[w171,w100,w2,w4,w13,w73,w42],[w171,w100,w2,w4,w73,w42],[w171,w2,w4,w13,w77,w26,w91],[w304,w2,w4,w88,w26,w42,w91],[w39,w100,w2,w88,w26,w42,w91],[w100,w2,w88,w26,w42,w70,w91],[w154,w100,w2,w1,w88,w26,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 241 [16787566858452556604,13817444092738982813,9435060378616786970,4268229764073601883,15698084631107575197,14730654933770349772,15904604986744270284,1053254042032136073,7858057367668961512,1007556611305204749,13785268112749325343,5520057505197101817,15763117802140146820,9808702516253741296,4543552791217879431,4543552928657193107,5483651087613009020,1860285182958595380,9507344076527366367,10137858450497897432,11664057557387895101,5340698016410734291,17315296953566534540,14135467787282288560,15314192425351510196,12758493780873098435,12982541551823181308,18001186419885404994,7763294762000]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w154,w100,w2,w88,w26,w42],[w305,w154,w100,w2,w1,w13,w42],[w100,w2,w4,w87,w88,w26,w42],[w131,w100,w2,w4,w88,w26,w42],[w100,w2,w4,w1,w88,w73,w42],[w39,w2,w88,w26,w42,w91],[w39,w2,w87,w13,w88,w42],[w2,w1,w88,w26,w42,w70,w91],[w2,w88,w26,w42,w70,w91],[w2,w148,w1,w13,w88,w42,w91],[w2,w87,w1,w13,w88,w42,w70],[w306,w2,w1,w13,w88,w70,w91],[w154,w2,w1,w88,w26,w42],[w154,w2,w88,w26,w42],[w155,w154,w2,w1,w88,w42],[w35,w4,w1,w88,w42,w91],[w145,w2,w4,w88,w26,w42,w91],[w2,w4,w87,w88,w26,w42],[w2,w4,w1,w88,w77,w91],[w131,w2,w4,w1,w88,w26,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 436 [4806101950941309764,15191136199907417118,1099706108450304450,2037174326874280177,2105495957756707064,1221234226750099213,1221055014461197635,5209874284716378867,4976279972156072628,1798111923469028398,10055301684320226372,13970381750749892141,14465773937483636929,14467451787663430864,13890175219543360728,5834179580723216671,1110612841276482015,7224570178103951559,4806514166233915871,5671228392790784844,877430975717149595,3106992013703431750,17637713242060979212,13889764555390679581,18351966854515848880,13885913887062920193,3452904884945115892,2374193649386544718,5741857815225091044,12430483842103802612,13794792675995206703,16468331827782931152,15307225939842450130,14856564024813760066,15695848174596051172,5120464733346874162,15296669034032099572,3102480732049228498,15342616024967474076,16127301743190820568,12991946070660012247,4825465731463912958,16405676800242330720,5389384745625960898,2026899860394625732,7357786965217066767,14040202628052117133,17420172760546459327,4824593251492980235,4823934956953889295,6295885]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w131,w2,w4,w88,w26,w42],[w138,w4,w1,w13,w88,w42,w91],[w2,w4,w1,w13,w172,w42,w91],[w182,w4,w1,w88,w42,w91],[w2,w4,w280,w1,w13,w88,w42],[w2,w4,w1,w295,w13,w174,w91],[w132,w2,w4,w1,w295,w13,w91],[w154,w100,w2,w1,w295,w13,w42],[w154,w100,w2,w1,w13,w267],[w268,w154,w2,w1,w13,w174],[w268,w154,w132,w2,w1,w13],[w2,w4,w1,w296,w13,w174,w91],[w154,w100,w2,w1,w296,w13,w42],[w307,w2,w4,w1,w13,w91],[w100,w2,w13,w26,w174,w70,w91],[w69,w100,w2,w13,w174,w70,w91],[w100,w2,w1,w13,w271,w174,w91],[w39,w100,w2,w13,w26,w174,w91],[w69,w39,w100,w2,w13,w174,w91],[w100,w2,w308,w1,w13,w174,w91],[w154,w100,w2,w1,w13,w26,w174],[w154,w100,w2,w13,w26,w174],[w69,w154,w100,w2,w13,w174],[w69,w100,w2,w4,w26,w174,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 350 [2017687687416314582,16072891609798554396,27327682396449121,18316117959281238044,16356453437261457949,11269770321391755743,7372039370935842460,7385336122354976468,6563500778016594861,4138152997038923068,4268229764073601883,14544887136465690013,12239045295510183116,1066347530125364428,1255832910754618396,11357346660022554013,965632470755695407,12752803320168279405,11343895718216656310,7857951687416024333,11804757616249212269,13525380302212142513,7190739816357247915,13839298807314976246,5504226736337122404,13550675179788115814,15770283543134023579,13454205781098434809,7017439260552663801,15256419884696991039,1248328108275129625,18045273886120595727,7412099144630079251,7408155296000892381,17370296837188156175,1220774334754918320,1081139955380522973,4589447137596349435,1287442482800296177,7017084244611823663,2211538344371192561,9435299671195177183,5612005059662095]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w100,w2,w4,w87,w13,w26,w174],[w173,w2,w4,w13,w26,w174,w91],[w35,w100,w4,w13,w26,w174,w91],[w108,w100,w2,w13,w26,w174,w91],[w100,w2,w4,w13,w102,w26,w91],[w100,w2,w4,w13,w106,w26,w174],[w69,w278,w2,w4,w13,w174,w91],[w69,w90,w100,w4,w13,w174,w91],[w100,w2,w4,w1,w13,w73,w174],[w100,w2,w4,w1,w73,w174],[w2,w4,w1,w13,w102,w26,w91],[w2,w4,w1,w13,w102,w91],[w2,w4,w1,w13,w106,w26,w174],[w2,w4,w1,w13,w106,w174],[w2,w4,w13,w102,w26,w91],[w2,w4,w13,w106,w26,w174],[w132,w2,w4,w1,w309,w13,w91],[w132,w100,w2,w1,w13,w271,w91],[w39,w132,w100,w2,w13,w26,w91],[w69,w39,w132,w100,w2,w13,w91],[w132,w100,w2,w308,w1,w13,w91],[w154,w132,w100,w2,w1,w13,w26],[w154,w132,w100,w2,w13,w26],[w69,w154,w132,w100,w2,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 311 [15974532657934459244,18204076991094811867,1088728781951078320,15073437637983196865,17370109619585334212,17357171937061637904,5610835260159882928,7786740369993101676,15064326422054486335,4340710534622392563,4399572895590726955,1428715371609968865,15619557796030247889,16417063175753622484,12958224697057924304,13595113879523346636,13898508817015969473,12802445231927376662,16096985173044734746,5610096813107568368,4399538609545055293,15109852792699592093,13924307413626535187,12374954627051469499,67802122131586219,6051447089740583339,17744095649204534031,1102629794783575891,6051447777005605105,10127664254390893327,15049263592987835483,2158588918293863920,17434830610082274576,8002316003744378637,16110209992538144061,5722337596039893744,17927927620386692607,1114345993104580368,7354652729674502385,135095860369620815,67571233028373969,17370293247324057871,1007346229798510352,1004601753914576702,17756915645083512621,510936428301]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w69,w154,w132,w100,w2,w13],[w69,w132,w100,w2,w4,w26,w91],[w132,w100,w2,w4,w87,w13,w26],[w176,w100,w2,w4,w13,w26,w91],[w132,w173,w2,w4,w13,w26,w91],[w132,w35,w100,w4,w13,w26,w91],[w108,w132,w100,w2,w13,w26,w91],[w132,w100,w2,w4,w13,w106,w26],[w69,w132,w100,w2,w4,w87,w13],[w69,w132,w278,w2,w4,w13,w91],[w69,w132,w90,w100,w4,w13,w91],[w132,w100,w2,w4,w1,w13,w73],[w132,w100,w2,w4,w1,w73],[w310,w2,w1,w13,w42,w91],[w132,w2,w1,w13,w128,w91],[w132,w138,w4,w1,w13,w91],[w132,w2,w4,w1,w214,w91],[w2,w311,w1,w312,w13,w91],[w132,w2,w4,w1,w313,w91],[w132,w310,w2,w1,w13,w91],[w132,w2,w1,w13,w271,w91],[w39,w132,w2,w1,w13,w26,w91],[w39,w132,w2,w13,w26,w91],[w69,w39,w132,w2,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 339 [17739416112141563439,2262673956587084642,2261635953893278458,17366155174476438232,4471500585565888541,1124511159516716879,2158070704014167809,12466262406042304315,1220774535864717558,14988506894144294735,4471495053403992308,3390636663743242063,12466238782216015345,4268864858835515167,13597723237214338381,2251109603729785820,7718590197701665749,13029992157415724319,14678842767888469951,13669486695475157939,16499600634005468605,6727633867372182331,16865482672764737978,2452779972727915456,14601216354760567552,13095831855138749603,13971776557613704117,153123284173500600,16573265358050327302,14535589592817527217,13314245535180832776,14535849064323593653,12819976640565721555,17994611430627326385,17994730014296980449,4345214545134574482,13382928555782691644,1035880259672733893,12682664268775669583,12695381935528997609,13381271849931874809,4439319951638378933,18023140082719628093,2279377462497352609,125370]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w176,w2,w4,w1,w13,w26,w91],[w176,w2,w4,w1,w13,w91],[w108,w132,w2,w1,w13,w26,w91],[w69,w132,w2,w4,w26,w91],[w176,w2,w4,w13,w26,w91],[w108,w132,w2,w13,w26,w91],[w2,w157,w13,w26,w42,w91],[w69,w2,w157,w13,w42,w91],[w2,w157,w87,w1,w13,w42],[w2,w157,w87,w13,w42],[w100,w2,w87,w13,w271,w42],[w100,w2,w13,w26,w42,w128,w91],[w69,w100,w2,w13,w42,w128,w91],[w100,w2,w1,w13,w42,w133],[w39,w103,w2,w1,w13,w42,w91],[w39,w35,w100,w1,w13,w42,w91],[w39,w100,w2,w87,w13,w26,w42],[w39,w100,w2,w1,w13,w77,w91],[w39,w173,w2,w13,w26,w42,w91],[w39,w103,w2,w13,w26,w42,w91],[w39,w35,w100,w13,w26,w42,w91],[w155,w39,w100,w2,w26,w42,w91],[w39,w100,w2,w13,w77,w26,w91],[w146,w39,w100,w2,w13,w26,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 397 [10590436314562140939,13141657647441558427,11171390019668543689,13141513812494211995,10588772710437921273,11214519120892225024,434140931742544351,17955580339427670448,17650145384308781072,3390818624899496239,13030278998126688688,10020022702767882930,17619255207646204299,868153542362089552,5084329970294623115,15048825720324493582,15568114333921414272,14482747953028075968,8970058911559965568,940140771909095640,9282156382589279116,12815851510274329868,13280284640831606045,14395982423487995325,15042235789046961367,5552398277414015168,8938550750395239438,1275942963097898108,15681779278483091867,13127739688110202356,15352663366770109426,12660457684891394729,18425874222273317743,11085002138013637405,18242716190782307257,6061279107646572212,5475267997092369916,16112749259407995389,2110934008832832992,2128878614072101707,12817068746243525515,13822098306161955517,13046788686990765045,13618054561963000497,6462878631401953782,2158930443724763615,3304905441129127708,6731757064107]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w39,w100,w2,w13,w106,w26,w42],[w39,w100,w2,w1,w13,w73,w42],[w39,w100,w2,w1,w73,w42],[w39,w100,w2,w13,w73,w42],[w39,w100,w2,w73,w42],[w200,w100,w2,w1,w13,w42,w91],[w314,w100,w2,w1,w13,w42],[w100,w2,w1,w13,w42,w315],[w179,w2,w1,w13,w211,w91],[w103,w2,w1,w13,w42,w70,w91],[w100,w2,w13,w26,w70,w211,w91],[w100,w2,w148,w13,w26,w42,w91],[w100,w2,w87,w13,w26,w42,w70],[w173,w2,w13,w26,w42,w70,w91],[w103,w2,w13,w26,w42,w70,w91],[w35,w100,w13,w26,w42,w70,w91],[w146,w100,w2,w13,w26,w70,w91],[w100,w2,w13,w149,w26,w42,w91],[w100,w2,w13,w106,w26,w42,w70],[w180,w2,w1,w13,w70,w91],[w147,w100,w1,w13,w70,w91],[w99,w100,w2,w1,w13,w42],[w255,w100,w2,w148,w1,w13,w42],[w100,w2,w1,w13,w73,w42,w70]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 439 [14911663618835881469,7718074776514685936,5595353963331883201,2200223655409913560,16057669194264100173,14415050505755017102,900936360834075784,15334973080523555016,1147587005137604803,5586927306213458116,5585827265282103373,1046195039988712664,1246737597535702333,15280692923932660029,15758632546244417742,10055512268521201584,11046481042772528891,11334235885247556459,11317029627778321565,6750819206246150907,12746798377303660795,12230855589573551540,14671422528598171406,10051045513766984539,2076192352828240395,9158553285135098079,10104893702286545656,12761893053790228300,11861343186459869881,15120658779334503156,1945989876480216141,543564402709699995,1088974036946500017,14177364555702092994,13555256174994268401,17421633072155251908,13454980040184683947,18285141465450590409,16072331064771415211,12737341868803740017,13092202404515985078,9199316897494686629,12852531896833285624,7758536513561436390,7902248690681633387,17924853437404290554,12289300139560341265,11023681368039029595,13242778383147376009,14744041486997648564,2818673841441131611,15639891877598055628,10128808227994537385,2585529868]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w100,w2,w1,w73,w42,w70],[w154,w35,w100,w1,w13,w26,w42],[w154,w35,w100,w1,w13,w42],[w69,w154,w100,w2,w26,w42],[w155,w154,w100,w2,w1,w26,w42],[w154,w100,w2,w1,w13,w77,w26],[w154,w100,w2,w1,w13,w77],[w146,w154,w100,w2,w1,w13,w26],[w154,w173,w100,w2,w13,w26,w42],[w154,w103,w100,w2,w13,w26,w42],[w154,w35,w100,w13,w26,w42],[w155,w154,w100,w2,w26,w42],[w154,w100,w2,w13,w77,w26],[w146,w154,w100,w2,w13,w26],[w154,w90,w100,w1,w13,w42],[w69,w154,w100,w2,w158,w13,w42],[w69,w154,w278,w100,w2,w13,w42],[w69,w154,w90,w100,w13,w42],[w316,w154,w100,w1,w13,w42],[w108,w103,w2,w1,w13,w42,w91],[w103,w2,w4,w1,w13,w77,w91],[w146,w103,w2,w4,w1,w13,w91],[w155,w103,w2,w4,w1,w42,w91],[w131,w103,w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 461 [15903565850243452296,14667345468232310260,10140078636121508845,14631383718804016587,2030440889419154568,13165267917528233743,6649299997620650674,16635396262363804764,1089386048369176384,12686502972256437377,4912067409813746360,4558143577765655688,17621362766442667073,17420380114201481042,14343913113627528985,14725428669641892300,6122097347650337595,18216177364848548892,14703532546621123952,2025510203641237452,3265940693504298700,4954463291490242476,2025636859578424349,4836105322449641951,16073612884769312643,12876989614373336048,14065923894999256642,14142098999534765105,4739186425079864817,4737803595963178524,3137657762913141188,4738986043201235851,4737803304748466703,16616906157851343572,2373891849994697136,5696540254740279823,14361728527077675255,2017878447696302529,1224365639290641678,16621410588963905245,13983426295906832144,3394831292551058145,4806104638828044737,14066036061134685256,13783386975635954892,5513329606633948236,9858648174917515396,16377387509765950452,12948023836741917393,14106181773285373622,9365978456669795251,11208205877801401453,794160049011159490,17008728901517254130,24995900498]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w108,w35,w100,w1,w13,w42,w91],[w35,w100,w4,w87,w13,w26,w42],[w146,w35,w100,w4,w1,w13,w91],[w35,w100,w4,w1,w13,w106,w42],[w35,w100,w4,w87,w1,w13,w42],[w108,w100,w2,w87,w13,w26,w42],[w108,w100,w2,w1,w13,w77,w91],[w2,w158,w4,w26,w42,w91],[w90,w100,w4,w26,w42,w91],[w317,w2,w4,w13,w26,w42,w91],[w180,w2,w4,w13,w26,w42,w91],[w147,w100,w4,w13,w26,w42,w91],[w100,w2,w4,w13,w26,w42,w318],[w2,w159,w4,w13,w26,w42,w91],[w319,w2,w4,w13,w26,w42,w91],[w138,w100,w4,w13,w26,w42,w91],[w100,w2,w4,w87,w1,w13,w77],[w170,w100,w2,w87,w13,w26,w42],[w155,w100,w2,w4,w87,w26,w42],[w100,w2,w4,w87,w13,w77,w26],[w146,w100,w2,w4,w87,w13,w26],[w182,w100,w4,w1,w26,w42,w91],[w2,w4,w1,w13,w26,w107,w91],[w100,w2,w4,w1,w13,w77,w106]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 246 [7862706394570708221,15122926049153893683,17708131034938023415,17720348658028715293,13785453946234598507,17348240819781226995,14202654272341896477,1129448774397705910,2025648633743878653,198946424488292831,9286916012698731312,17525870321502457399,1108380050119183312,9857195971634921712,12686508269520025668,12880779477236234417,15619011256444813070,16074176878452481997,15936834793148823153,3236833707570827743,7683668125322055429,17635843188143250902,1930571221449907552,3439938627427158724,17421408176405921201,14207152168224804125,2374484957998157649,13320763492292292911,2160813860139900403,17442740205427965869,2026045732606512603,6353311]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w2,w105,w4,w1,w13,w26,w91],[w100,w2,w4,w1,w181,w26,w42],[w100,w2,w4,w13,w26,w320,w91],[w103,w173,w2,w4,w13,w42,w91],[w173,w2,w184,w13,w26,w42,w91],[w173,w2,w4,w13,w26,w320,w91],[w183,w173,w2,w4,w13,w26,w91],[w131,w173,w2,w4,w13,w26,w42],[w103,w35,w100,w4,w13,w42,w91],[w103,w100,w2,w4,w13,w106,w42],[w131,w103,w2,w4,w13,w26,w42],[w131,w35,w100,w4,w13,w26,w42],[w182,w100,w4,w26,w42,w91],[w2,w4,w13,w26,w107,w91],[w2,w105,w4,w13,w26,w42,w91],[w210,w2,w4,w13,w26,w42,w91],[w79,w100,w4,w13,w26,w42,w91],[w146,w2,w105,w4,w13,w26,w91],[w2,w105,w4,w13,w26,w91],[w146,w210,w2,w4,w13,w26,w91],[w146,w79,w100,w4,w13,w26,w91],[w151,w146,w100,w2,w13,w26,w91],[w100,w2,w4,w13,w321,w26,w42],[w2,w158,w4,w87,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 244 [16105186662046814687,17572404495289983681,1641179218745187613,2030240528135271743,14897744957657521436,661919107910381846,1088758764059696144,4253337272651249,17740632441198346467,14029469715827658496,14272735994309927361,1036126316799090913,7295657540616189247,1221952257856172047,16941287835723444011,9303868115797083436,2007915571681812445,1026205053040257931,71454794831003889,17357400184509267933,7787057035875573650,1122225206104776939,17978615853027951329,15983573676434888717,1220774097864036605,17359994207066978607,2149079022082972946,936144781624593679,17369853788948470881,12473865935861363963,977836148585985197,14667300950987279544,232]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w69,w317,w2,w4,w13,w42,w91],[w69,w180,w2,w4,w13,w42,w91],[w69,w147,w100,w4,w13,w42,w91],[w69,w100,w2,w4,w13,w42,w318],[w69,w52,w158,w4,w13,w42,w91],[w69,w100,w2,w4,w13,w322,w91],[w69,w52,w278,w4,w13,w42,w91],[w69,w323,w2,w4,w13,w42,w91],[w69,w324,w2,w4,w13,w42,w91],[w69,w52,w100,w4,w13,w325,w91],[w69,w326,w100,w4,w13,w42,w91],[w152,w170,w100,w1,w13,w42],[w152,w100,w4,w1,w73,w42],[w100,w2,w87,w1,w327,w42],[w170,w100,w2,w1,w13,w73,w42],[w170,w100,w2,w1,w73,w42],[w112,w100,w4,w87,w1,w13,w42],[w100,w2,w4,w87,w1,w13,w98],[w112,w100,w4,w87,w1,w73,w42],[w100,w2,w4,w87,w1,w98,w73],[w112,w100,w4,w1,w13,w73,w42],[w111,w100,w2,w1,w13,w73,w42],[w155,w100,w2,w4,w1,w73,w42],[w100,w2,w4,w1,w13,w98,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 253 [2157482725039639323,1221691021757190944,543557942053441900,1089904027206622091,10518208683832119059,16058363241683138732,9932843496806030985,14642199407996345772,9499173797919666408,14460082911400447262,15675299162751486666,15051484727763074185,868219026548754825,4360753020103617932,17348091979352550460,868091495615044688,4345443626618163663,16081948347299133912,9860904737565099489,2159627551555558828,17909843818183454062,2085430249822912029,16072780805420744479,1079753636011111649,18433177334725868831,9087690170290703901,2160005844681045519,2159931347731291310,14685708368010493118,13623179934475758840,46139306435]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w186,w100,w2,w4,w1,w13,w73],[w100,w2,w4,w1,w73,w188,w42],[w190,w100,w2,w4,w1,w73,w42],[w112,w100,w4,w1,w73,w42],[w111,w100,w2,w1,w73,w42],[w100,w2,w4,w1,w98,w73,w42],[w100,w2,w4,w1,w98,w73],[w186,w100,w2,w4,w1,w73],[w328,w100,w2,w4,w1,w73,w42],[w182,w100,w4,w87,w1,w13,w42],[w100,w2,w4,w87,w187,w13,w42],[w100,w2,w4,w1,w13,w329,w42],[w90,w2,w1,w271,w42,w91],[w35,w2,w1,w13,w42,w128,w91],[w2,w1,w13,w77,w128,w91],[w2,w1,w13,w26,w42,w133,w91],[w35,w2,w13,w26,w42,w128,w91],[w2,w13,w77,w26,w128,w91],[w2,w13,w106,w26,w42,w128,w91],[w2,w13,w26,w42,w133,w91],[w69,w2,w13,w42,w133,w91],[w330,w2,w1,w13,w91],[w2,w13,w73,w42,w128,w91],[w2,w73,w42,w128,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 384 [1097930301048225039,9533536840546455793,14667893638904542923,1089291731905070111,18211626645569365069,17144428754331885521,2161043786693906911,11664058181417557818,18239433342957854207,18239556629434421021,14649487337377095648,13316213811637382603,1014669241981897916,16126137788540247885,13312989658376357873,2025648428305596300,2161325259774857695,18082479853364383562,10127547686105104157,6988726663447967247,18209759594274404543,17428911994940022624,6987559915945650383,8006826601734741020,17926120423405126367,10138168871945572397,16086009647656284879,10578810482525600993,13912156586744957771,5193006673517918151,4260881646528173236,1034461986277274548,16074958632270897105,10286169617201173250,1989883350518792927,13142928247103643979,1852404049091694105,18248636240691378609,13025834106325631711,18301797983613627896,11177356699629641643,16915157494956495116,13043233398659800960,3320474262678324426,9421296409456102315,12262761601835772843,1128628777495109153,6727680635787126949,12738643498614452424,17350259131070420148,3310449967386116432,5574915444746489696,1427382531839199372,567750744611507550]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w144,w2,w1,w13,w42,w133],[w2,w13,w143,w42,w128,w91],[w255,w2,w1,w13,w42,w133],[w2,w87,w331,w42,w91],[w144,w2,w331,w42,w91],[w332,w2,w1,w13,w77,w91],[w332,w2,w13,w77,w26,w91],[w332,w2,w73,w42,w91],[w170,w2,w1,w13,w77,w91],[w170,w2,w13,w77,w26,w91],[w333,w2,w142,w1,w13,w91],[w35,w2,w142,w1,w13,w42,w91],[w2,w142,w87,w13,w26,w42],[w2,w142,w1,w13,w77,w42,w91],[w2,w142,w1,w13,w77,w91],[w2,w142,w1,w13,w106,w42],[w35,w2,w142,w13,w26,w42,w91],[w155,w2,w142,w26,w42,w91],[w2,w142,w13,w77,w26,w42,w91],[w2,w142,w13,w77,w26,w91],[w146,w2,w142,w13,w26,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 447 [13262574913124288669,6731489597944159270,14465781958337151339,9820966247822049504,12817944364102454429,12804215145625991866,8943607964961391076,10253302494161435725,1578442137761079676,13284798464773899752,6706212744663711972,9114262075049147485,2213995697757283249,13602473740698999566,6120773815432321817,1038842465030065954,11217230390871436203,3430338812676385550,1013786802244078784,12690946905154893135,4683413823909731300,1290366513466896877,1419673025230530590,15066795710469618702,12446853989053241855,13600004170599283900,14977787962379010783,14681982985685301963,15051658951504191738,15975875036585709529,8996957651817710537,13456976696459336524,9358879610118898865,16284190842725076555,12948899794194319296,6122590774023411125,13618231051158355324,7746403463028583441,12738070960055314539,3119617180628407494,13595417494436306860,5484007228135499947,13311457913071151948,14610154038888176584,12370064934623562443,15057340922927729435,15586106179890970028,14613353669179710351,14978932553984692186,7421103963876367307,16992046046536248508,18301991908129028528]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w2,w142,w13,w106,w26,w42],[w39,w35,w2,w87,w13,w42,w91],[w39,w90,w2,w26,w42,w91],[w39,w2,w87,w13,w77,w91],[w2,w1,w13,w77,w197,w91],[w84,w39,w2,w1,w13,w77,w91],[w155,w39,w35,w2,w26,w42,w91],[w146,w39,w35,w2,w13,w91],[w39,w35,w2,w13,w106,w42,w91],[w155,w39,w2,w77,w26,w91],[w84,w39,w2,w13,w26,w42,w91],[w39,w2,w13,w77,w106,w42,w91],[w2,w13,w77,w197,w26,w91],[w334,w39,w2,w77,w26,w91],[w84,w39,w2,w13,w77,w26,w91],[w39,w2,w13,w77,w106,w91],[w2,w13,w26,w42,w335,w91],[w69,w2,w13,w42,w335,w91],[w39,w112,w2,w1,w13,w42,w91],[w39,w2,w1,w13,w98,w91],[w2,w178,w1,w73,w42,w91],[w39,w112,w2,w1,w73,w42,w91],[w39,w2,w1,w98,w73,w91],[w39,w112,w2,w13,w73,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 434 [5497518009939962892,868784373972601992,12991913021064105132,13024146041790742998,5425449781326820020,15331591343398237368,1280629441361875265,12415282656489177823,14971462404450349777,4309043643203701450,13453854467776289595,5832614506306335205,2292892755874110363,15972943331672924101,15121312737682729867,15052751356331471085,1249080591058386623,16132208264728227101,2264171644354612753,1268761149617269181,13555442793422175387,14174170260721081260,5493653760462130052,1428979276903886328,16842561858929925036,12365647974067978194,15997594685798067099,12755021948085349887,12761426052199005209,15760488802501241881,3311851966117294815,11190599561920637697,13961686390530768283,14610470679434937050,13064963270876316378,9808447536500527353,5411932625236114587,3110722403972092331,1133652637607762843,4268235968310984373,1564351191103658843,18167058077058707884,13912427720393579419,3335843835283250687,13025731816384777233,1851538322158720180,17658415474957400241,18229528181684769069,1517447083069667263,14465557719984897054,16283909460753194954,5425883158533765824,3990455377939691]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w155,w39,w2,w73,w42,w91],[w39,w2,w13,w98,w73,w42,w91],[w39,w2,w178,w73,w42,w91],[w39,w112,w2,w73,w42,w91],[w93,w39,w2,w73,w42,w91],[w39,w2,w98,w73,w42,w91],[w328,w39,w2,w73,w42,w91],[w200,w2,w87,w13,w42,w91],[w155,w39,w2,w143,w42,w91],[w144,w200,w2,w13,w42,w91],[w336,w2,w1,w13,w42,w91],[w337,w2,w1,w13,w42,w91],[w69,w35,w2,w26,w42,w70,w91],[w35,w2,w148,w13,w26,w42,w91],[w146,w35,w2,w1,w13,w70,w91],[w90,w2,w26,w42,w70,w91],[w2,w338,w26,w70,w91],[w69,w2,w77,w26,w70,w91],[w69,w2,w149,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 487 [5425449147739221323,12760033585993215277,14039066167365866692,13967665690651964624,13028545712509604040,15331046201922506996,12775387559019432724,1102327472034460868,13970530305854750964,10055149615684813028,1359894870299200273,17430073278185141430,18365348133406203949,15331594359978004872,16077359182962155219,12885941249700326592,1359824365075624660,1099145300700087000,8205327542780772597,12462571615270420735,11614212873505780751,9867690039097733451,13909400429568122861,5503666824376574200,16225640515102098632,1279354283020196544,15066457399574219595,15263496043848609042,13021280008919588372,1359818934283394484,877376246162066964,17374309915867091679,14208658964006849621,7722879015733555400,12736406326650666347,15842339111715086301,15806893464121768955,12370222272545012667,18148340651154709979,15833454924632218875,70007137385552859,12981611330282786486,13352938809582531250,12826371633431134942,8610023216683016041,13751661954010090379,11020664534049540535,7262946632070298385,16175746106108122353,3343841627815698449,1228927447233071280,13298199408529617376,10055137267006879676,6925077285310564528,12797827993095771665,13021234409465936665,3133321832630300897,10022965143554595627,13962428795851]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w147,w2,w13,w26,w70,w91],[w99,w2,w13,w26,w42,w91],[w146,w2,w148,w13,w26,w91],[w2,w148,w13,w106,w26,w42,w91],[w152,w2,w13,w26,w42,w70,w91],[w2,w87,w13,w77,w26,w70,w91],[w2,w87,w13,w149,w26,w42,w91],[w155,w144,w2,w26,w42,w70,w91],[w151,w2,w1,w13,w77,w91],[w2,w1,w13,w77,w106,w70,w91],[w339,w2,w1,w13,w77,w26,w91],[w339,w2,w1,w13,w77,w91],[w79,w2,w1,w13,w26,w70,w91],[w79,w1,w13,w26,w70,w91],[w146,w2,w1,w13,w149,w91],[w146,w2,w1,w13,w26,w209,w91],[w122,w2,w1,w13,w26,w42,w91],[w2,w1,w13,w149,w106,w42,w91],[w122,w2,w1,w13,w42,w91],[w2,w127,w13,w26,w42,w91],[w2,w1,w13,w340,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 481 [11188220210584270353,13823313011513511067,70568930065899370,9921685251211067894,9195025851867470619,5425581629951048126,13380731722913323931,11205275689318276889,12793866873037787368,9921741257138117393,11538125277980373345,1225592564579441073,9855518486644216031,13020226340153727819,1165741298174492865,13839312937380977435,13955418315043970330,13020384659178807537,3312323518355061428,111266507166060866,1025437328117570331,12745727471751599537,11169764564469600025,1274830522511110191,2124710131017064479,7716371511422808140,2212713135970802508,1217011101340472847,17060169411323468574,11226800017968404912,2261089281217620891,17395837073918765842,17731358893628138029,1904361158055997729,14920814122067176945,1305782341610442264,2448469593852848926,15409278477131722225,16100634618971945157,12760299849043220514,2234331995762219813,1016037919120399120,1301287066032804507,17927063983582220319,13103700172265460269,14133104644078666932,1985165876445098176,6564519505286377503,14666196193705196491,11173092156307631005,14671421141937773515,3110680417441389342,1954081868921037851,9303903890397508785,13265495781288369947,6988386718272513207,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w2,w1,w13,w340,w42,w91],[w341,w35,w2,w13,w26,w70,w91],[w342,w2,w13,w26,w42,w70,w91],[w146,w35,w2,w13,w26,w70,w91],[w35,w2,w13,w149,w26,w42,w91],[w35,w2,w13,w26,w42,w209,w91],[w151,w2,w13,w77,w26,w91],[w339,w2,w13,w77,w26,w91],[w79,w2,w13,w26,w70,w91],[w79,w13,w26,w70,w91],[w146,w2,w13,w149,w26,w91],[w146,w2,w13,w149,w91],[w146,w2,w13,w26,w209,w91],[w122,w2,w13,w26,w42,w91],[w343,w2,w13,w26,w42,w70,w91],[w2,w13,w340,w26,w42,w91],[w69,w147,w2,w13,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 477 [1964718409925112955,12761999696862083867,16264667267440883639,13118734045750696721,4872627277719628566,9894232524384723414,1279038911864832395,9180075034470005232,3110715326513151666,12839187403582057371,12830645162461592347,13383214511631838530,2376406271297960382,12807624706905288091,14632647282115326393,12369996652932632523,1129167292938840987,9365270176249997746,15686285008674954157,1246454835383591162,12365477798892583094,17358750269601258461,1255015703157274361,6995974744442794214,12366029160874748686,7936150747478668447,12802354655570042638,18289174022727020026,12329362279503093169,1057050823754256142,17446859171888698783,1923357196250390449,11217089370153492139,14684847069285391131,15191445435897490843,11173882769100618173,12327146092689945103,13380664650551177643,16841969104933985049,1090146808851281649,2277584590017773010,3665729920781576630,1853708098523017650,2376129035756155339,17994609564143260006,11212706103452963104,2373935425322425115,14631311310601707419,1138019389935426507,13983565933791788214,1950208982802807216,3116982080494185883,13022075522848646187,6988656137178560433,17994609134436032027,14684844258521428256,5481315650894881024,417133061708]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w69,w326,w2,w13,w70,w91],[w69,w94,w13,w325,w91],[w147,w2,w148,w1,w13,w91],[w255,w147,w2,w1,w13,w70,w91],[w2,w13,w73,w70,w211,w91],[w2,w73,w70,w211,w91],[w255,w99,w2,w1,w13,w42],[w2,w1,w13,w98,w73,w70,w91],[w2,w1,w13,w95,w73,w42,w91],[w112,w2,w1,w73,w42,w70,w91],[w93,w2,w1,w73,w42,w70,w91],[w2,w1,w98,w73,w70,w91],[w2,w1,w95,w73,w42,w91],[w255,w2,w127,w1,w13,w42],[w344,w2,w1,w13,w77,w91],[w146,w154,w35,w2,w1,w13,w91],[w154,w90,w2,w26,w42,w91],[w239,w2,w1,w13,w77,w26,w91],[w239,w2,w1,w13,w77,w91],[w154,w2,w1,w13,w345,w42],[w239,w2,w13,w77,w26,w91],[w35,w2,w1,w13,w42,w346,w91],[w35,w2,w286,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 482 [15066995627497939200,1294246206902127646,8897815335559886358,5648324540903909297,14636155518854435505,14393981278048330273,11685276389587657127,1144185058148183372,8896803393121280245,6580036925152944414,5482202135260126075,4502439595624954575,17851350523744924129,13298199380155384621,16221538471892424636,5425444046079988929,1953255584880622716,15608223533190525160,342605503827391957,5438990546230242065,3665854302396944283,8869700787798873525,71707811665818335,2098643283499612879,18054793664604353247,16212746731778944497,17372972972932723215,17393178561399877958,1225263666283983661,5513749611850817965,15087322640403935967,14631383688141471454,15543250200858648395,13237261138391447986,13598363304994520247,6989361083482058236,14141807566392177121,13164498573519925687,7787765756425786838,1301377696588546412,14683647668125695340,13678086259686362054,13026797287156402878,8624823963047080167,5099231685278184222,3313161419222728580,2742440850388806482,1039464666781268795,6582974693556100699,4277149278894136098,15878300972752870715,6601040982740720604,16977370367007707483,16839539186418359195,1994393112677130480,1129729567785425819,10501475924326332854,3106160464219685810,590303]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w69,w108,w35,w2,w42,w91],[w108,w35,w2,w87,w13,w42,w91],[w155,w108,w35,w2,w1,w42,w91],[w90,w35,w4,w26,w42,w91],[w35,w138,w4,w13,w26,w42,w91],[w146,w35,w2,w4,w87,w13,w91],[w35,w2,w4,w1,w214,w42,w91],[w113,w146,w35,w2,w1,w13,w91],[w146,w35,w79,w4,w1,w13,w91],[w347,w146,w35,w2,w1,w13,w91],[w151,w146,w35,w2,w1,w13,w91],[w146,w35,w2,w4,w1,w214,w91],[w146,w35,w2,w242,w1,w13,w91],[w146,w35,w2,w4,w1,w91,w104],[w2,w1,w13,w77,w346,w91],[w2,w286,w87,w13,w26,w42],[w2,w286,w1,w13,w77,w42,w91],[w2,w286,w1,w13,w77,w91],[w2,w286,w1,w13,w106,w42],[w108,w90,w2,w26,w42,w91],[w108,w2,w87,w13,w77,w91],[w84,w108,w2,w1,w13,w77,w91],[w90,w2,w38,w26,w42,w91],[w90,w2,w348,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 345 [12878239641009163147,5481255967002405704,2036145746657680460,3118945824360813023,13236606036060532983,13740994588073701847,3236939263445369086,15959945600551532391,16078376056419959531,4818592313873137730,4818678350185491490,9004427375646354928,142624336979276523,15995849007188598530,3314607264286441951,12887540792678984516,18236682040522683315,869774281200032177,8970267812498709276,13237417306284417388,14397364578576418503,15399412085393830164,18265558815936003775,7835415825684917372,14631219696156552556,14631293164838435771,15621804021234994299,8869684124432447410,5506895790963411835,7790863190556207948,7812639309513017025,7790147573948312605,2041657562611117035,15083731564573888284,6986563924307695311,14177640283523795787,9300445408401863348,1030027088268838072,9711662615409136088,13000853150884147896,1115708635431767884,1743]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w349,w90,w2,w26,w42,w91],[w90,w2,w264,w26,w42,w91],[w113,w90,w2,w26,w42,w91],[w90,w2,w242,w26,w42,w91],[w90,w2,w4,w77,w26,w91],[w146,w90,w2,w4,w26,w91],[w69,w2,w77,w26,w350,w91],[w146,w219,w2,w4,w13,w26,w91],[w219,w2,w4,w13,w106,w26,w42],[w79,w4,w277,w13,w26,w91],[w207,w138,w4,w1,w26,w42,w91],[w138,w4,w1,w13,w77,w91],[w2,w4,w1,w214,w77,w91],[w207,w138,w4,w26,w42,w91],[w319,w138,w4,w13,w26,w42,w91],[w138,w4,w13,w77,w26,w91],[w138,w4,w13,w106,w26,w42,w91],[w2,w4,w214,w77,w91],[w2,w4,w13,w77,w26,w139,w91],[w2,w4,w13,w106,w26,w42,w139],[w145,w2,w4,w13,w77,w106,w91],[w84,w2,w4,w87,w1,w13,w77],[w182,w2,w4,w87,w26,w42,w91],[w84,w2,w4,w87,w13,w26,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 426 [3310555256268224439,5481315652608255860,5147945911488163148,13218826613432039607,9759717624981143218,3102549421924905451,13310239679286441771,1614559582586454024,12912122735684471671,14661610504751069042,1084825277838117655,16603758197125022431,14041870355171929776,13964167206390885905,1013822077027803489,7787533112353145196,72310510885192091,4818665550577863857,9894654513270669577,1805687045582795564,13913327598255603958,4818599477602511894,13595212751147430169,4260793459716222012,7642392217636311611,13970618018008817942,13933581723666377755,14294666748704726033,10191470102179183291,12374954334397053896,4818701770011163662,1110906750733607274,13595167343283254192,8986852866695040534,16581694065173993606,12771657373314751249,138118317380212425,5830942969116277790,17668405088046529744,17345631654809496396,5313070943997136732,229736808040492]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w2,w87,w13,w77,w26,w350,w91],[w84,w2,w4,w87,w13,w77,w26],[w351,w2,w4,w26,w42,w91],[w144,w182,w2,w4,w26,w42,w91],[w155,w79,w2,w4,w1,w26,w91],[w155,w79,w4,w1,w26,w91],[w79,w4,w1,w13,w77,w91],[w2,w4,w1,w13,w77,w287,w91],[w2,w1,w13,w77,w106,w350,w91],[w84,w2,w4,w1,w13,w77,w106],[w207,w79,w4,w1,w26,w42,w91],[w79,w4,w1,w13,w26,w256,w91],[w151,w79,w2,w1,w13,w26,w91],[w79,w2,w4,w1,w214,w26,w91],[w151,w79,w1,w13,w26,w91],[w79,w4,w1,w214,w26,w91],[w79,w4,w1,w13,w26,w287,w91],[w146,w207,w79,w4,w1,w26,w91],[w146,w223,w79,w4,w1,w13,w91],[w146,w2,w1,w13,w26,w222,w91],[w352,w2,w1,w13,w345,w42],[w2,w4,w1,w181,w106,w42],[w353,w2,w4,w13,w26,w42,w91],[w35,w2,w4,w240,w26,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 399 [6985483981324795949,15056031920277967307,12881069002323446664,1045345355327803020,13008226336364874699,1157250359678249737,2369292191197346987,12325806888399061522,1591672188494922209,1272854131703222287,1324645893815820822,14246798534415879950,7803876190011175094,1359817800477095616,16121949475662029040,14045808783356130850,17447753833759772182,17446692734936485760,11620095407798530337,2026551598607606303,17058698226877743839,10156146759550431506,2512764435555220145,18064256904147554072,16258592438067647533,1234532900966963890,1641779586432415263,1130195557510267377,17036022009964466600,3321054147455495873,13912480248409797035,7795392076569230776,17343322088049598828,13595146886107092013,14047903707742288669,16234616550007335614,14543165215316761010,13971777626406762970,13607280708442242252,12736392793003710153,18167026935624163006,16999834166759385996,1227075665047588726,14333583644361344608,3110610951186615905,102]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w35,w79,w4,w13,w26,w42,w91],[w35,w2,w4,w13,w26,w320,w91],[w146,w108,w35,w2,w13,w91],[w146,w35,w79,w4,w13,w26,w91],[w151,w146,w35,w2,w13,w26,w91],[w155,w79,w2,w4,w26,w91],[w155,w79,w4,w26,w91],[w79,w4,w13,w77,w26,w91],[w207,w79,w4,w26,w42,w91],[w210,w79,w4,w13,w26,w42,w91],[w79,w4,w13,w26,w256,w91],[w151,w79,w2,w13,w26,w91],[w79,w2,w4,w214,w26,w91],[w79,w2,w4,w13,w26,w287,w91],[w151,w79,w13,w26,w91],[w79,w4,w214,w26,w91],[w79,w4,w13,w26,w287,w91],[w146,w207,w79,w4,w26,w91],[w146,w223,w79,w4,w13,w26,w91],[w146,w210,w79,w4,w13,w26,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 480 [7782488024270594348,13677952901023996593,18234619491787652574,13740883051168984043,373220227559838158,7020502599882332175,4635012823785857003,13914629017657594283,17732479768482286267,13114752598890575360,7789739352854805450,13162802768511702699,7398031877354924906,7830372031144194063,18142400821379974849,7690960755431051136,7402904874768199695,68364775732264107,6997111431813357846,13839281272723083179,12348887407109565115,13901132256823192508,1087279217582473467,15002298710003507560,1081135128037359869,13144818107735019107,3528112976141818826,16912730098142915345,3313164774839910640,11176770008748069141,16117218815276469213,2446051654722303313,2238814246318096349,9291114093853350582,1093999872294281608,12374782004216001000,14281190098227368380,16911338955163220939,13452632461786841328,3310685257004460826,15140857809783991109,12325822057129273853,17446859129744662443,16911417632275701681,7830372044022644978,2001499756884047553,2209875554616831147,1094650389371938831,14324755154221600611,14683642209040513995,12902720209189253403,16105147905876365162,4984906353078875217,13595148127000596395,1129203393606128043,17734538353445667064,9291395620576122157,7844479961746898390,62259782298075377]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w146,w2,w13,w26,w222,w91],[w246,w2,w4,w13,w106,w26,w42],[w354,w2,w4,w13,w26,w42,w91],[w69,w2,w231,w4,w13,w325,w91],[w69,w2,w231,w4,w13,w325],[w69,w2,w231,w4,w13,w355,w42],[w356,w2,w73,w42,w91],[w112,w2,w4,w73,w42,w211,w91],[w2,w4,w98,w73,w211,w91],[w138,w4,w1,w13,w220,w42,w91],[w357,w2,w4,w1,w214,w42,w91],[w145,w112,w2,w4,w73,w42,w91],[w145,w93,w2,w4,w73,w42,w91],[w170,w112,w2,w1,w13,w42,w91],[w255,w170,w2,w1,w73,w42],[w170,w2,w1,w13,w98,w91],[w2,w185,w1,w73,w42,w91],[w170,w112,w2,w1,w73,w42,w91],[w170,w2,w1,w98,w73,w91],[w282,w170,w2,w1,w73,w42],[w84,w2,w4,w87,w1,w13,w98],[w84,w2,w4,w87,w1,w98,w73],[w111,w112,w2,w1,w13,w42,w91],[w186,w112,w2,w4,w1,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 361 [1960523727290437291,14632775366848785323,2376419225194249393,2376417027321172326,3530453843975314347,8902579816776801101,16058071395557415853,12514906302568599054,4651177658834459392,13207775120238124955,2170189649677447655,10138132501597015499,17821551967403383992,14389401310767074317,1255393887027664822,2026252100104114911,4818819710115961756,10138198636517714986,13741625376770038909,8628531913327251319,5763284453543543263,10168878329544949434,13296513723171654104,12415312054261694742,16999696696222599880,5628930816560258833,14042694303759385004,5971576214747214570,5425815133997419212,1359838924543773516,1780246458118223026,1851450361211800395,1246560375341337646,14208278549721562911,18239418090898606860,13915369541928542534,1930575163215845818,12402379839542196929,1359957147169739487,1016072886006446546,10000432676093356189,6988270366054132908,16514125957156633280,13741291391759199260,16999855070105221009,4146128947429058]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w111,w2,w1,w13,w98,w91],[w182,w2,w4,w1,w73,w42,w91],[w2,w4,w187,w73,w42,w91],[w2,w4,w1,w279,w73,w42],[w84,w2,w4,w1,w13,w73,w42],[w2,w1,w13,w98,w73,w126,w91],[w115,w2,w4,w13,w98,w73,w91],[w84,w2,w4,w1,w13,w98,w73],[w112,w2,w191,w1,w73,w42,w91],[w112,w2,w4,w11,w73,w42,w91],[w192,w112,w2,w4,w73,w42,w91],[w202,w2,w4,w1,w73,w42,w91],[w111,w112,w2,w1,w73,w42,w91],[w111,w112,w2,w1,w42,w91],[w112,w2,w4,w1,w98,w73,w91],[w186,w112,w2,w4,w1,w73,w91],[w2,w4,w1,w73,w203,w42,w91],[w2,w4,w1,w73,w203,w91],[w93,w111,w2,w1,w42,w91],[w111,w2,w1,w98,w73,w91],[w205,w2,w4,w1,w73,w42,w91],[w52,w2,w4,w1,w98,w73,w91],[w2,w4,w98,w121,w73,w42,w91],[w84,w2,w4,w1,w98,w73,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 341 [16999800063519701819,15056332631810358033,14897545560853700587,2025752415467194054,14852294591465345759,12762124859472802015,1640121068686854071,4408264333305526129,15334968674289524508,15263496140259711444,4417220001175421747,55946247169580060,12754734098282582380,14939248496354596549,17428784376515068353,16101706498889826545,1098509297823838961,16209565425924689588,8155442591786059643,16965274007122683888,17804468748836528107,1021734293409290225,17321653321188045439,16209598538049068000,16077781868111249631,2288229842626147825,17832989184050524639,16999958844055319341,3310942249750970175,16103724291373997094,12748285106556425058,16938532722733743118,16047841557591684081,3277631981535428274,3305923386970877421,8875885874202984812,16135014476588433633,14897545582393542641,7362806777433409222,1359862644143234283,13741041112734445051,11668853447446027518,17542945185736343916,4417340823256995373,1006944703238386399,15253733]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w84,w2,w4,w1,w73,w42],[w2,w0,w1,w98,w73,w91],[w161,w2,w4,w1,w98,w73,w91],[w2,w4,w1,w98,w73,w358,w91],[w205,w2,w4,w1,w98,w73,w91],[w359,w2,w4,w1,w98,w73,w91],[w194,w2,w4,w1,w98,w73,w91],[w2,w1,w98,w73,w126,w91],[w2,w4,w98,w121,w73,w91],[w115,w2,w4,w98,w73,w91],[w84,w2,w4,w1,w98,w73],[w186,w194,w2,w4,w1,w73,w91],[w196,w2,w4,w1,w73,w42,w91],[w2,w4,w1,w73,w345,w42],[w182,w2,w4,w1,w143,w42,w91],[w255,w353,w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 334) (nx := stop_x_5) (decHints stop_P 264 [14989056917435129661,4435009840742650675,4417254211470576910,1785131398619470909,16088818027986896625,14655521744967092834,17756676103894136518,7811008626349403168,14280335802845044673,102727568692018895,2157624564122514463,3976099015363075263,5129021416890417516,8277365562934378992,17783166734355602933,8277453803963408198,1226879248124788934,16073007737367260333,8028898819626301298,3312057566147596532,14610222303155260519,1219077413605744154,1058623187199312320,16140048320595827713,1639710561427324913,16069009694029010161,13199476629982542833,6986330968220806573,3311851305646908127,1102644099676065073,10893636245937073654,18188940245538177472,3735589656628609473,14110574574151271135,15699195034933977809,14971042539945252057,57170142675808264]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)) ++ (stop_d_6_8 ++ (stop_d_6_9 ++ stop_d_6_10)))) ++ (((stop_d_6_11 ++ stop_d_6_12) ++ (stop_d_6_13 ++ (stop_d_6_14 ++ stop_d_6_15))) ++ ((stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18)) ++ (stop_d_6_19 ++ (stop_d_6_20 ++ stop_d_6_21))))) ++ ((((stop_d_6_22 ++ stop_d_6_23) ++ (stop_d_6_24 ++ (stop_d_6_25 ++ stop_d_6_26))) ++ ((stop_d_6_27 ++ (stop_d_6_28 ++ stop_d_6_29)) ++ (stop_d_6_30 ++ (stop_d_6_31 ++ stop_d_6_32)))) ++ (((stop_d_6_33 ++ stop_d_6_34) ++ (stop_d_6_35 ++ (stop_d_6_36 ++ stop_d_6_37))) ++ ((stop_d_6_38 ++ (stop_d_6_39 ++ stop_d_6_40)) ++ (stop_d_6_41 ++ (stop_d_6_42 ++ stop_d_6_43))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 (LevelN_append stop_l_6_6 stop_l_6_7)) (LevelN_append stop_l_6_8 (LevelN_append stop_l_6_9 stop_l_6_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_11 stop_l_6_12) (LevelN_append stop_l_6_13 (LevelN_append stop_l_6_14 stop_l_6_15))) (LevelN_append (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18)) (LevelN_append stop_l_6_19 (LevelN_append stop_l_6_20 stop_l_6_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_22 stop_l_6_23) (LevelN_append stop_l_6_24 (LevelN_append stop_l_6_25 stop_l_6_26))) (LevelN_append (LevelN_append stop_l_6_27 (LevelN_append stop_l_6_28 stop_l_6_29)) (LevelN_append stop_l_6_30 (LevelN_append stop_l_6_31 stop_l_6_32)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_33 stop_l_6_34) (LevelN_append stop_l_6_35 (LevelN_append stop_l_6_36 stop_l_6_37))) (LevelN_append (LevelN_append stop_l_6_38 (LevelN_append stop_l_6_39 stop_l_6_40)) (LevelN_append stop_l_6_41 (LevelN_append stop_l_6_42 stop_l_6_43))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1001 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w360,w2,w1,w13,w42,w91],[w2,w361,w1,w13,w42,w91],[w2,w362,w13,w26,w42,w91],[w69,w2,w362,w13,w42,w91],[w39,w2,w1,w13,w363,w42,w91],[w2,w1,w13,w363,w42,w70,w91],[w154,w2,w1,w13,w363,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 373 [1016453538513542297,1977557106132171563,8192524811954940190,16293585717854726939,15895978909974520241,12747240222909933033,8494476879976690100,2171218190373949115,8942878357547000295,12804218288921109004,3332965970150023608,1016453536334695963,1948962544393526059,1982060731006302014,9803418004805762062,1957688280589909004,1972138718082575131,16221433192104299291,1977557113045196353,4676056800858071454,18098765733923896139,5425505718209130891,10440668072705045828,9562463120641275019,13284249301305871179,13009507620517873334,8390971033875099976,13310311231588498299,8867940916425701303,1300145443945559163,6623403875369683746,14655126378004597595,8900374326904826747,13526486399283084155,4831870814124473110,13345354798320612419,2475647772263741239,2244331611]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w69,w2,w4,w363,w42,w91],[w155,w2,w4,w1,w363,w42,w91],[w2,w4,w1,w13,w364,w42,w91],[w365,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w240,w91],[w366,w2,w4,w26,w42,w91],[w367,w2,w1,w13,w70,w91],[w2,w4,w1,w13,w165,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 388 [8410319132279141047,12877734361401338894,12766556142573398898,16680056673657170706,16221545713272518578,3110622994854121057,7786185179995712360,2750620942052279265,16121128447226491681,15892280112420868019,14667025281856555963,14443822264989168104,13740738066752501186,9865991551582086096,13528195116174390589,13299045310996921276,9354232387018469920,3354814385842866958,16149410246643374939,338585474198266033,6609909913827871550,801079222650043182,4470700048508905246,16647290126492786551,3110711046666538754,3103752768124531383,8609526182899843761,2198286492964874107,801835019518652897,12734122425607827634,13164222606571779504,4268949681232654512,8896215315096133662,13900214145214449591,13815301728881987257,13536728079501063348,16680061699928931195,16945970619788785584,801220589085554476,19266246544162]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w2,w4,w1,w165,w42,w91],[w299,w2,w4,w1,w13,w91],[w168,w2,w4,w13,w26,w42,w91],[w255,w168,w2,w4,w1,w13,w42],[w368,w2,w4,w13,w26,w42,w91],[w7,w2,w1,w13,w271,w42,w91],[w39,w7,w2,w13,w26,w42,w91],[w369,w2,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 372 [2223035188385381239,13219385313688938526,9130898396968337015,13033615101071057294,12949456130697572539,6565750306819518693,4469737854823582510,1016538884502061543,3204289056372996279,8072555759592142636,8896715322597275576,2112056358860453755,1768991254961990670,9812233634839047297,12747662554856011820,10055277048610207884,16937619047073298459,8075238575524987592,13598773796983901367,9800102516853509772,10055213119031479837,12747635234534646964,5439304991253901746,4953888881679994520,13020967258665324107,13277070903420754308,13308896338095814836,5410313314002592436,10020028996587444299,9562484174562309451,14559667558720182596,11511123268243002755,6591962930199044025,16824109397232573486,8897839318770292657,12762738979862158939,64652775606929477]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w7,w2,w13,w26,w42,w70,w91],[w241,w7,w2,w1,w13,w42,w91],[w154,w7,w2,w13,w26,w42,w91],[w255,w154,w7,w2,w1,w13,w42],[w7,w2,w4,w1,w13,w77,w91],[w108,w7,w2,w13,w26,w42,w91],[w155,w7,w2,w4,w26,w42,w91],[w7,w2,w4,w13,w77,w26,w91],[w146,w7,w2,w4,w13,w26,w91],[w7,w2,w4,w13,w106,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 480 [8902344858594407547,8897713974493149956,8884612072616955419,8875235298290255051,8883270761185572651,7023218100852264031,8888728505099713483,15103185615085837147,13308393614658552043,153275818519030599,12747856120722979963,14673199034730831687,8870767984266431508,1043573403206515483,13238123797245557528,4014615705695845175,9819752054058992771,4166827856565722948,4937188857010145348,13672286578369513544,1283831237267719241,4254495786214471089,16517861054534978363,7789322157542429616,12878238532408423701,5423093407649280440,10049040058418297687,13170695177494035316,8760711527038170823,6679897905568443461,12877885966161830000,12762000793649157762,1095236799626918072,7404728591614915248,15835179390439085585,7350133395325303217,5901436368312399200,18324959397282539067,63421342775580373,16216988237570748641,63590262157220800,11897697771396911441,17660515453627617644,13890709807614104845,13235000809339697028,6283405786295]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w2,w243,w1,w13,w20,w42,w91],[w2,w243,w1,w49,w13,w42,w91],[w2,w243,w1,w130,w13,w42,w91],[w10,w57,w243,w1,w13,w42,w91],[w10,w100,w243,w1,w13,w42,w91],[w244,w10,w2,w1,w13,w42,w91],[w10,w2,w245,w1,w13,w42,w91],[w69,w10,w2,w243,w13,w42,w91],[w370,w2,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 430 [13400875735644973867,15831485014481978708,16522234852447997627,3226082681743299904,6176041302871039170,10177075835247768186,15910051703676556604,14554011820064230331,1969599542242559759,5583474855075630332,10937933752327486668,10076061694420310395,18215859601532632028,13598392437135084747,1044020743917623644,6182354648496307533,13650659489773997515,11250621462957629129,11258008028913958300,11594919222714342553,15259258519540438745,13652600387540338904,13900303869201891561,14972137571347861145,7896738260034572777,15718622408559684043,15779482361969585115,16824217831153322971,15051779939400479152,10932707756290645926,1043462757373603102,15892032980605721785,1090554024348621721,2160802929589402807,15479410112959478643,12445377319690423190,5829835774830099147,5011228138123512729,12879368619025322421,11059656612611049154,15856641970188175836,16262711223439724219,16302497519238274705,1953188040804911025,8087542652]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w2,w245,w1,w13,w42,w91],[w2,w243,w13,w26,w42,w91],[w69,w2,w243,w13,w42,w91],[w10,w57,w4,w1,w13,w20,w42,w91],[w57,w4,w1,w13,w20,w42,w91],[w39,w2,w1,w13,w20,w42,w91],[w2,w1,w13,w20,w42,w70,w91],[w154,w2,w1,w13,w20,w42,w91],[w2,w4,w20,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 438 [16797905346497207449,13960534012063500209,1061578880909885671,12817838050206599963,1954043027059623863,13308613751423638396,4748231351905857969,1984695834947492702,13050898508974631710,2002724265231522641,8896523199391982862,5888651889652905911,1980308091093628686,1449626414329072411,13596844125891276353,2286138461282290145,15653296311163798199,4927987062685032699,7953200754154184934,17748342121439493830,6875043026316510934,11272183292536796769,13722301801148116326,13536611355117044402,14142727512392448990,16571193534308213850,11003573006278856276,5574086738279321301,10049984543144635243,17488650716910022500,13009572811094226144,7053918243549745048,12995993394138450699,15471752399848124651,12877166952382002276,13505146755536432194,12818420210037341108,4738943555484989239,2716875453540550964,3110661150124660146,13252734182971585204,9651977247576702546,4678875985018104604,16128566733827236837,7115939389758569794,12964524941040860848,121899482718]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w2,w4,w1,w13,w371,w42,w91],[w372,w2,w4,w1,w13,w42,w91],[w131,w2,w4,w1,w13,w20,w42,w91],[w2,w4,w1,w13,w247,w91],[w2,w4,w1,w13,w373,w42,w91],[w21,w57,w4,w1,w13,w42,w91],[w21,w2,w1,w13,w42,w70,w91],[w21,w154,w2,w1,w13,w42,w91],[w2,w4,w1,w248,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 410 [4435961931430247757,15919076024848780539,4448391215212871099,3236939819376262477,6637247376519250901,15051660026037622213,13257466449878888627,4452859084453825998,12835461105316002811,16057796551855300272,15335564591808827843,12957364921478795986,15198279569953895666,15402885983975433980,16149434261289940403,12961428249005646001,17502601899499303088,801167809269851429,15119112474349862942,14399637234917693395,14546009689958238664,15335842747428752317,6180448229530391507,16968820665055140878,6128029152558546411,11285154667146526077,7073403063803571436,7866428514944581020,9037957224781474063,10195417820214391014,819904227589017828,15399417708310453003,16444320155558131384,8139971845744145072,8139729610551128804,9060040962808994740,13245335532126851300,3110752987645814261,7873454282215017156,13093006762286808388,13674425882029307331,12685440427387239877,2602514146711888053,924014062945551708,818630435330064589,8064720910]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w2,w4,w1,w248,w13,w42],[w250,w100,w4,w1,w13,w42,w91],[w250,w2,w1,w13,w70,w91],[w250,w154,w2,w1,w13,w42,w91],[w10,w57,w4,w1,w13,w374,w91],[w10,w138,w4,w1,w13,w42,w91],[w10,w57,w4,w1,w49,w13,w91],[w100,w4,w1,w49,w13,w42,w91],[w39,w2,w1,w49,w13,w42,w91],[w154,w2,w1,w49,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 447 [16407146767310347099,17502593323478228481,815255246899241206,14102424858470973470,3721015326766510309,7407467264575540795,13604467019839585180,14788762124242646515,12948901001511022703,831771340967227568,7714115697387473678,16149410232419421035,16149411241338856883,2076540984756397489,16624399972245561597,12944950365785929136,14797436789464970681,4367105994920182239,13866527437883186779,3006631888003118019,4268177614578623426,12225482724725128604,10199995901864262825,14899893456045585338,12836304148049933246,12949835298331417475,5425615976309499763,13227344444757079931,12949456126017385395,4308884354167618467,4292979300811668254,4255455501657885801,10188897022188027195,10644604690098818619,15259265091287960774,14838581961403606780,13131154071388830515,13068071985820335315,13536612922907016155,4349170925564052425,12952998103683252703,12868352297061828025,11208141526123484565,6579032739496168283,13524657381066882108,14535011236597642678,12839300562595197891,8056161538368289831,12954263175274152898,15403930193279818549,1605053868918204]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w375,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w129,w42,w91],[w2,w4,w1,w294,w13,w91],[w251,w57,w4,w1,w13,w42,w91],[w251,w2,w1,w13,w42,w70,w91],[w69,w251,w2,w4,w13,w42,w91],[w10,w100,w4,w1,w130,w13,w42],[w57,w4,w1,w130,w13,w42,w91],[w39,w2,w1,w130,w13,w42,w91],[w376,w2,w1,w130,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 476 [13536936864375372603,12425936796105677,4264358388488276780,6557326110927555419,850402978297482763,15191152475598008544,2161649736649130450,14037982501253734308,15834039179466947517,6823205344125994482,13317959029174850860,14250463109402506206,2184498379285184181,810175021356949003,16551820149784296203,16501722426871516658,14900174932620468402,4746671934862707145,13386907877951261130,15620953912006790332,1116064147863819990,10199665298694277113,15303103765197389197,795884851114850488,10185835643624213339,13598855325956271563,9803996648045326812,12819774290476780491,1970527208728792252,5964431858074342683,17329724614389354773,14455444901510997773,14251793620092632249,14969879304058030793,10941942636055947727,9045703522964434348,12253869950367541885,16053298985191730557,10127581781228965575,18428650337906246015,16706322577766719479,14540366714737514688,9046743729661911288,13535208501294519151,17503394501003697110,17117174255395243274,6365159371475171405,3827496479248999816,6150547492683074893,14689649674312058072,16073007925706861820,13393379670927849265,15109837036816406460,3013385037469439961,710647198927935442]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w2,w1,w130,w13,w42,w70,w91],[w2,w4,w130,w13,w26,w42,w91],[w69,w2,w4,w130,w13,w42,w91],[w2,w4,w1,w13,w252,w42,w91],[w2,w4,w1,w252,w42,w91],[w255,w2,w4,w1,w130,w13,w42],[w131,w2,w4,w1,w130,w13,w42],[w10,w4,w1,w13,w137,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 445 [13943017869202142903,10192486747535620296,17056347709507201995,1126169118559221888,1019168907483993306,14680427859379161933,13315472615198669755,15621734456595627980,1097404352837762228,12426266107264195277,1993999019294829707,15496310525328227580,3218964239031774380,1105727171574715180,16572276244743178957,3112747690591386305,17148004733463267413,14635444364491929837,16981996735909382939,10360624405820517390,16050460631716322383,15406451253492758983,16946478245174157559,13536901137493142830,15551724297263102955,13068414569556131783,13249235029849079486,2516140760303056862,16706682798668629259,17647318575585154256,15192008438694444448,9073604798472068596,11597571749688716669,17113093554944429389,9042642280464051708,11249567369601449451,3193831879964728732,9501676798679519112,1953327818465905836,14644947098580884381,3205856141934091356,11357405622138887131,1151862723507981141,1431226266509628378,5565759183920875473,6655261751297023389,15265530919775457759,3110804545963806903,13342805929716404913,14199633898475590322,13816977373266705484,12880228631790665650,18068690966435510226,11287322]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w22,w10,w1,w13,w42,w70,w91],[w10,w57,w273,w1,w13,w42,w91],[w10,w273,w1,w13,w42,w91],[w10,w254,w4,w1,w13,w42,w91],[w10,w153,w4,w1,w13,w42,w91],[w10,w39,w57,w1,w13,w42,w91],[w10,w57,w1,w13,w25,w42,w91],[w10,w57,w1,w13,w42,w70,w91],[w10,w57,w1,w13,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 457 [13373232903766113163,10704259798508221507,11026729464188426425,5833376429555431821,1099134814361579766,12950506408045559114,7608190665015599655,12950590550670254758,11113656514856073891,15053788187404772281,11795977061316283547,4272172286463276009,18185135868175137706,8879724604434461673,12987161121344142203,4283969584391506764,16406869689852795963,14269933364344219505,9490130998556605644,11140354605072491466,4322324977060521849,15874973451237444155,15689761803651119063,10447893297539982523,15125807244625388092,11867969212470903291,1097762277391844538,17566588399207096601,7608565659148255169,10115687062334208406,7609428151004473228,10825698938163652156,1019981506143033870,10642615230303476027,12037624328860966089,4257770524932675899,15909312760992840618,11719414943919520667,17788497115141280690,9182095905136743477,12266424390021669118,4295265966855268923,5007744808994841530,10529163105842842361,12651050376507432750,7830]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w10,w154,w57,w1,w13,w42,w91],[w10,w57,w4,w13,w26,w42,w91],[w69,w10,w57,w4,w13,w42,w91],[w10,w57,w4,w277,w1,w13,w91],[w145,w10,w57,w4,w1,w13,w91],[w10,w57,w4,w1,w13,w377,w91],[w155,w10,w57,w4,w1,w13,w91],[w255,w10,w57,w4,w1,w13,w42,w91],[w10,w57,w4,w1,w13,w256,w91],[w131,w10,w57,w4,w1,w13,w91],[w10,w100,w96,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 467 [11056586105675774333,11137656768216683343,12086850624284717342,7052422051629186170,10339597288334608065,1087367206451529682,7356056668904460537,10445555700195535867,3110765852374232959,17610586803435802470,17847517250544852849,12877024846727308800,13939047052203661986,18010034963929763350,1014856989520112406,13419497000480956780,12950016885790237619,10644604699828797363,17560580186309727761,13374161378365609632,1292790975711650739,10128875747163126818,12253797875921173229,4389921742694977340,14277156711553748682,11800497735398762696,4268182188742781353,4322324499212876710,11597818228305539305,3110840469417749538,14115333205935492454,7791122888002028028,11797401078838224815,16126137491762952637,17015294225825724497,10188896335536376973,2178559400645299771,14728037196552207355,1420436930448561081,11137940810222515126,4268192680230494633,17560589167413226530,4268073943529586150,16232694839817520074,13365292173947828176,7767457684635879094,13239661272028257294,11079918052467917015,13375613298690333065,4139488427967]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w10,w100,w4,w97,w13,w42,w91],[w10,w171,w100,w4,w13,w42,w91],[w10,w171,w4,w13,w42,w91],[w10,w100,w4,w1,w13,w174,w91],[w10,w132,w100,w4,w1,w13,w91],[w10,w132,w4,w1,w13,w42,w91],[w10,w39,w100,w1,w13,w42,w91],[w10,w100,w1,w13,w42,w70,w91],[w10,w154,w100,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 428 [12747948642611611804,10168736590319963324,10217380765347159452,15047528547250719597,9857104668533512407,9288600251152320668,16257040337167293559,14666195979038415296,1040964252133290984,2169268043337754491,8628025297445024232,1290314380443351870,11257939809730157390,17129943495420648618,11248236802790246848,7902284199947473308,15625640538378166751,18041947311197416854,980830597077958033,4268177539959921883,11280845106277227622,11285119674618845581,4295323593847082444,2192575779390319931,14471105179861487485,12950544603589882812,13813582117963282035,13601912922954071247,11669875636470025715,13023242155944174518,13265065473421390054,11154238601487368422,5425582753606178655,17991764091702607100,1039059637682870648,4282349247792433559,1039147370467134873,13318568496065992589,8205445106346023123,10686123520959494545,16846744423266768655,15481570917178132723,7902748683418764742,8030186157674294580,16845982592453818770,9715266792228243699,14327265901620774031,14148329874198502899,4340422271638996106,1807]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w10,w100,w4,w87,w1,w13,w42],[w131,w10,w100,w4,w1,w13,w42],[w10,w2,w1,w13,w42,w128,w91],[w10,w2,w142,w1,w13,w42,w91],[w69,w10,w39,w2,w13,w42,w91],[w10,w39,w2,w87,w13,w42,w91],[w10,w39,w2,w1,w13,w256,w42,w91],[w378,w10,w2,w1,w13,w42,w91],[w10,w2,w1,w257,w13,w42,w91],[w2,w1,w257,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 480 [16107907454239202396,13315998047105895808,7564112220574633919,4507180241621977496,17271562024693321962,6634341607097869232,3691609911357325582,12398846886297746235,16878432177356422029,18253355031863208146,13735798530925812507,14397968266247941077,18134206858940168391,13640078496586136059,5452363374789644733,13374521824909180297,10672952979134339777,9942552666864249736,15675121528174365691,10365483867527023579,15329079630779595836,16090051174126147995,1519273644537896576,5475326781268972741,5428162537733796171,1031695214180062389,13672166633952949611,10291034733621103612,6146187212627115083,18013654542589173704,2161668605170153736,5425623414085952087,10020113049464716733,9006073770953182054,12402520169144626300,8905791738211709289,13095557930337153513,14684986431986363813,18131421420484918253,1051829741323851993,15910320062160883743,14750639671353327851,18129798395326987164,10787722999812235193,13518041565195525950,6582936333775910841,13598545097001381919,14248771037326587317,12978911674570696125,16554306122416442181,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w10,w2,w13,w26,w42,w70,w91],[w69,w10,w2,w13,w42,w70,w91],[w10,w2,w148,w1,w13,w42,w91],[w255,w10,w2,w1,w13,w42,w70,w91],[w10,w2,w1,w13,w42,w209,w91],[w10,w154,w2,w13,w26,w42,w91],[w69,w10,w154,w2,w13,w42,w91],[w255,w10,w154,w2,w1,w13,w42],[w155,w10,w2,w4,w26,w42,w91],[w131,w10,w2,w4,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 479 [12992215657650813819,18235190033814689976,11186975619835759281,2253001708554993695,3110595658745399696,18167035042725343924,7832995611390469323,8897784351186175599,16214800634907937611,11203809142860643073,12760244846511017163,8595033313967780535,18361654970341378913,6566831390251031408,13815350388658259912,10995902366683700884,5425446382272773134,5425432350614553080,14183181976954782904,12805370487215134932,10931585581497767609,6564965118883339022,6614677881850911522,17431599946325019483,18157331281971300720,14174161418984406969,13676514855472646988,4921390688712182922,4907879897377741595,11199445787204667699,16500138086985642924,12413324945047550656,5167793591101027481,13459786273235371180,8899592781606636359,3765984671720766284,12982518193412903276,11329318216141339415,1965896744127159251,3523083408740608940,12397927903478264644,1027541093938138948,12880232461302299744,13959964499414947458,76609996083214527,17358839076092654588,12442397270072911482,2157986298318213062,3682843620979047815,71229962932539871]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w10,w2,w4,w1,w214,w42,w91],[w10,w2,w4,w1,w73,w42,w91],[w10,w379,w4,w1,w13,w42,w91],[w131,w255,w10,w2,w4,w1,w13,w42],[w258,w2,w4,w1,w13,w42,w91],[w10,w246,w4,w1,w13,w42,w91],[w2,w380,w1,w13,w42,w91],[w2,w381,w1,w13,w42,w91],[w22,w2,w4,w1,w13,w382,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 389 [8857714536711187575,10213521849223736160,10014510005537073019,8626429906073135274,1119047199677802363,13972272122939542191,13273095331211293567,17082713022867971703,8626569171464138984,18192415488388163451,14900789303312543969,16836665159838773950,12281245487511283616,13462017278210620476,7771960875972763133,13536937194014078847,3183974236502604604,795831309555264491,14775935241705708636,14117162210587472351,2868136403245275859,4268265572968351502,16836655434351364943,11799360353420879776,1761434379120526282,14527989633844739342,3102622933275803293,16302515546605609534,10511997650774123697,2202790588762922441,3110662961371040635,12748485230733437820,8897842358588941282,2369658400799842940,17072197180999902782,13402961165611932775,4514467400667326912,14599167690701785756,1947966963936947]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w2,w4,w1,w134,w13,w42,w91],[w2,w4,w1,w134,w13,w42],[w22,w2,w4,w1,w13,w383,w91],[w2,w4,w1,w13,w384,w42,w91],[w263,w39,w2,w1,w13,w42,w91],[w263,w154,w2,w1,w13,w42,w91],[w263,w2,w4,w1,w26,w42,w91],[w263,w2,w4,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 401 [3129918157514615595,13536901136184530222,16113110239207930804,5959763988038175345,805066872759069726,2173968869500455714,12818699379185725926,8205351697425065698,16520438065536900683,13578879727999799989,4390066385282031842,12748025136837075170,16892358558662790690,11802312473311865282,11992723979185531546,6646043369002462906,15852755742575254587,6610103084842212443,4420097220244344331,923484612251901133,14248178524308750512,6610082879153577459,5023125860670331708,4327443829946542939,13093023834250697563,5228485446162105285,6609964588672731844,6574230417914400363,14246111970460130220,14106330537766213061,4332000205855212490,13093162327215979645,8133630533579361605,7362086535517351943,10375248679242771452,4468074066842925496,6921151578799873564,217017391963355360,3126261387874185908,11189678926390321632,2038358886779326132,527898373960160]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w144,w2,w4,w1,w13,w385,w91],[w2,w4,w1,w137,w26,w42,w91],[w2,w4,w137,w26,w42,w91],[w2,w4,w1,w13,w137,w211,w91],[w145,w2,w4,w1,w13,w137,w91],[w2,w4,w87,w1,w13,w137,w42,w91],[w144,w2,w4,w1,w13,w137,w42,w91],[w2,w4,w1,w137,w377,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 387 [1216776658622294940,2382663597460024556,12815887869672953870,1286640934176928023,12875839902880382507,331859196347266050,16161643313201431556,17330378099902148720,11020554751081191453,16361015656137563164,15033112441935278080,4479788732141800668,12745220115537068736,11188032319493516034,9358202965993587172,4467902890993467399,613016278522671155,16148797820119200192,3115131101190531312,16551303815593213019,36555530797692067,796007575010898096,12734503046032173568,11723630364513381056,12996159157756354363,2164966840827162805,6574068112164757690,12826318101281504315,16069267741224935600,14774938951585104513,13317901321232036016,1005463163300344773,12733835634884599657,12451798165826353824,17704717502577385388,13447942780922947613,12632861109951071216,4421413331175196508,12817277572827872811,4468662317955264994,1011621195335609947,16190452806510824876,14721025]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w253,w2,w4,w1,w13,w42,w91],[w253,w2,w4,w1,w13,w42],[w131,w2,w4,w1,w13,w137,w91],[w2,w4,w1,w137,w26,w91],[w2,w4,w137,w26,w91],[w2,w4,w87,w1,w13,w137,w91],[w144,w2,w4,w1,w13,w137,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 381 [13023245586453741491,1012415769826151355,3317847104135310380,313895361446678059,14989180113589941680,16198618830901927123,1012018050071834801,15912296878010211883,16071951850174155987,3106067446027564688,4820453257704944096,4468380851263026144,12948608363476835851,926278784957260261,6573863524200664330,16988808557079611,468901286543143090,57703139212528271,12876000426730609675,2161589142085839618,10511190553621029897,3098509814894898753,2169671921409646622,12875806912575299580,16941463361989816338,12875859693012851917,2158352194550508290,3099009158732768345,194411768170328107,17591037178968550187,13457915858654043201,12414950576692247237,8881648356197932204,2161370208433712300,12979281814361009033,2033689631061430208,7569984586677988524,14761919712051657933,6601198620123462351,15912824693611314428,1139051791949495308,13884801045806153904,13965609414766623439,14612711521411921841,4610837316936528335,14772932458098515904,4173005]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w22,w2,w4,w1,w13,w269,w91],[w268,w2,w266,w1,w13,w42,w91],[w268,w2,w4,w1,w88,w42,w91],[w268,w2,w4,w1,w13,w269,w91],[w268,w2,w4,w1,w13,w267,w91],[w2,w4,w1,w13,w267,w91],[w268,w57,w4,w1,w13,w42,w91],[w268,w39,w2,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 413 [7056274891917290662,13887413372335333788,11258619308200614761,12955337331580904394,14333737697118972782,14391762541028330564,11244971266220810057,4806540044423782285,15196391216990930076,881936054234655558,1005600201707144204,11271880095444878473,12736393820994467484,15479778852136927442,17528911819782930100,14900662706483969464,1859918394453397033,7622009105823493020,11276324747112914172,11332983921327164781,16050474556214570349,14246746445345372115,6583027476998256345,11302617368953158812,11254048819744204326,7885131448253304173,7978078182841638813,2178350629764422414,17502591118345286112,16193731158119348509,12961475236202920881,135305750000161248,14061121210961235152,11285054190349044174,18186738346454297030,10118850467501093686,17857976300615984230,15449555403459140125,16088225380371865191,6146081758295376801,6578930182025137483,5495533023385326047,10107480818804100164,1012268731482786884,315588]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w268,w2,w1,w13,w42,w70,w91],[w268,w154,w2,w1,w13,w42],[w268,w2,w4,w87,w1,w13,w42],[w131,w268,w2,w4,w1,w13,w42],[w22,w39,w57,w1,w13,w42,w91],[w22,w57,w1,w13,w70,w91],[w22,w154,w57,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 404 [15038800605724243020,1061518762357165608,17730188845025811341,4955133055480161496,13971305470054328516,4485803347781502528,15051921992617614379,1125120968265161417,16797853831606640119,4903914441542596836,17599562308463202527,14611664275826285085,1032084986995634424,16230185616948935979,14970215647106356176,4416294323248218943,4417200224000085004,14970866600981115660,11352836556255834296,15196057329173023188,6968912552739805400,7415447692481290438,3106974557537520957,10445126328708076217,10740989766295239833,11100973554471648526,13450204468907990814,2158608458394998968,4326832995120661626,2931847522273129642,7968052953762955778,1080897229033748779,13661872548039302661,16071836200146878473,11664075205497457569,1084809959486184156,10572529010657005066,4765874484625420857,16810997619028260820,2205091027227357936,17526201304951241917,4367160104700930589,17059217064372796]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w22,w57,w4,w1,w26,w42,w91],[w22,w57,w4,w26,w42,w91],[w145,w22,w57,w4,w1,w13,w91],[w22,w57,w4,w87,w1,w13,w42,w91],[w22,w144,w57,w4,w1,w13,w42,w91],[w131,w22,w57,w4,w1,w13,w91],[w22,w2,w1,w271,w42,w91],[w22,w2,w1,w13,w42,w128,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 423 [18098668062066289708,4468083065784118267,12974478219857146335,16112080090686205769,16112472822494806449,266239076015672993,12816963107383074703,3170669506187853062,13126633104367430656,13126692054811814754,11212641496519904770,2157294631893551540,2158520862367670458,12514712747620032762,12253779618408826895,11530550995655960992,1110766232600949215,11736556593847468985,535713542341642762,11598668291928994271,15222097096707584304,54570729684840347,13388990024842710944,721070582058230066,7777891498820845327,12225198068305961650,3616918957592337049,4286704254761888818,13521821623090528,17566868733641818883,567241348310137629,5408335742647337085,13041223835275991993,10699505721398805454,11509405940102855710,4907675398647193081,2025771268061269643,13419630792906902540,14105771129246622129,13372524112091657152,12745797880317534885,13046809907902032802,14554402266596118161,11893800097180569840,4893812952951393163,720474031375]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w22,w2,w142,w1,w13,w42,w91],[w22,w39,w2,w1,w26,w42,w91],[w22,w39,w2,w26,w42,w91],[w22,w39,w2,w87,w13,w42,w91],[w22,w144,w39,w2,w13,w42,w91],[w22,w2,w1,w26,w42,w70,w91],[w22,w2,w26,w42,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 450 [4807525221742463259,16306067041559005995,18131408998267358784,11664057578979719948,868703008965577109,4939310438481174730,12876552249248844972,10715383907983509688,4675497837444502713,2102700282861272715,13308352741107143124,868258071896130296,12977979999592783133,3333987598718409538,1957733346994702479,3178965309038740523,17621446364961129499,14259656589209529373,13970092087047106368,13547656507973878232,5497851760230513676,1273406728782523467,13164240190703649823,13961370813173129414,12442335316228829376,1099159437438659660,908584503520314564,6057128247983668236,15331595294903416200,7740293595636154561,13969897827628502028,13961968914062688458,5479787059064402112,1012461420878557375,13373281745126067083,4806514167135879319,5304046150839377480,12982517905955610372,12391180418820017218,2012016071029944422,15122819322565902772,10708644751334046304,15122912488941732041,16429164733959932739,3116968893363782656,4958990151270154932,4611937506444722206,2180503267479564724,7862708830291824224,12885010473619299099,9015630748002418920,4305947]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w22,w2,w1,w13,w70,w211,w91],[w22,w2,w148,w1,w13,w42,w91],[w22,w2,w87,w1,w13,w42,w70,w91],[w22,w144,w2,w1,w13,w42,w70,w91],[w22,w2,w1,w13,w42,w209,w91],[w22,w154,w2,w1,w26,w42,w91],[w22,w154,w2,w26,w42,w91],[w22,w35,w4,w1,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 437 [16331657208196327168,15619789788379765600,16862518999659472341,1151247983125011953,17294080202555178853,17922791223876456329,1967134653574330016,13092734611296007609,16304642074342278322,13005406648539659456,16797143454182079391,14180877603746462913,16080661900843069676,12272577603681865153,883181476478852044,11887167787099834316,17811677281351461709,11510067927421005085,8864193784356921544,12155972818425716959,1084556009709489296,8894878075619164357,3102518125273570201,7713587932350393212,11226381582318146667,16090411201975679897,12739773258667082705,14462197561089989537,13374226673050634428,1028992539118807874,4747689292266707319,18069597352963083819,10034600180969432096,11664122450331573827,4236703900221977678,4806496610882821150,16463824207207941163,3116971305296871874,1953508580824197915,4738975050493534452,13971084266497498926,3197048662128312769,3327011323604839212,3182686000796867357,15288908389959077419,18353380928285252929,14038896224400358685,2048242686747652785,16050194717813316637,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w22,w108,w2,w1,w26,w42,w91],[w22,w2,w4,w26,w42,w211,w91],[w145,w22,w2,w4,w1,w26,w42,w91],[w145,w22,w2,w4,w26,w42,w91],[w22,w2,w4,w87,w26,w42,w91],[w22,w144,w2,w4,w26,w42,w91],[w22,w2,w4,w1,w77,w26,w91],[w146,w22,w2,w4,w1,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 448 [8134762567425534763,1982398486510389620,12963806021140814635,4908112441281458897,1953986732455223275,15837963825015622724,13763843450862617025,12736392839727854542,584887847529897998,7521774625118665398,13126752641952539094,7398278030351346530,13018529432121093003,14606865491598994378,1017235991711888186,8570774361637651595,12325836950119169195,13816879489746366134,39197291864176826,8603564193758230187,2159027843665692256,13594966751123105485,2032085207036504934,16941674471065643804,4115720027298887467,12406135981455041308,3419076057244642078,1984710347496033847,13781280669923656876,3589557653973704955,17578425717367967260,14065507509254761451,10511343191234998721,12813252086910276404,3209812116559213016,12812647605981069795,15032767191924998618,16087123747856831281,15379526771068170449,1217919207061069361,4279461644444283568,12683857485599502006,15191162375658255294,1974295757340203441,126908655385570283,16961068302031970406,13033944176308985067,9358457627467761224,13594992246049659893,7690659618566829002,166]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w146,w22,w2,w4,w1,w26,w91],[w131,w22,w2,w4,w1,w26,w42,w91],[w22,w35,w4,w26,w42,w91],[w22,w108,w2,w26,w42,w91],[w22,w2,w4,w77,w26,w91],[w146,w22,w2,w4,w26,w42,w91],[w146,w22,w2,w4,w26,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 438 [2157750547786359263,15758578751884701038,13119526015706275425,14683682143291969902,16981644146292170091,14608484022879371738,16950490079881458139,16941728284593757229,5240186515076360988,12799510173117521323,13595095268715929075,13741259537367646012,13741241899948917442,13126633241807073970,2108479292047274674,68064583926010324,13036772056612281350,4815144949471701838,7056777898632686893,4806496511024570091,16946561286505442075,4805818764002900196,4734481344591761035,12817013980084912564,1075160455655939657,917640223663066140,12709921210555752636,353228411612048130,136803328030934624,3286479750262680475,6944809449197247277,7977751867279417067,13455033711430001334,12322001694907021496,12709464225018493622,13145645058075135598,12354482147384297070,3272627992239191740,16941423231387814582,3147486134857853622,7439782476915062315,18066949507674922973,14605677927672303133,7055846200558136161,13180887241779492587,13180750499813246570,14608497117620888014,12811556472762318523,494]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w131,w22,w2,w4,w26,w42,w91],[w386,w2,w4,w1,w13,w42,w91],[w22,w147,w4,w1,w13,w42,w91],[w207,w2,w4,w1,w13,w42,w91],[w22,w138,w4,w1,w13,w42,w91],[w22,w2,w4,w1,w214,w42,w91],[w22,w2,w4,w1,w13,w42,w139,w91],[w145,w22,w2,w4,w87,w13,w42,w91],[w145,w22,w144,w2,w4,w13,w42,w91],[w93,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 431 [16336366429165988710,12806188652431370928,3683007623965917626,7678362899368513072,6945605084466536931,224242524064828083,14559780515409998051,11581748271499099597,9033196777868320994,12953454497684373738,3180323002355477358,4275583922362827458,13838041745916570171,4369406156049926818,4327581911294583754,13149682571217991197,13676809808013745322,819904312135169360,7620911343605685259,4345590779455587306,2506937890520348395,14900759962172178988,4279028836571137662,13445961623794254303,11763331526339776447,6981106347511368252,4389884182829363135,18097692459200717026,2157332154302004138,13456688523725171640,14563691924449570751,14279854689590483363,3679060585267342338,12878549467609875050,14463764283803955901,12906244277032127731,12460930160303770743,7777763895455456268,15896596983664385180,11244339951457098972,14221343224961286370,17203687736132355801,17201446991663912656,637496698857242561]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w22,w2,w4,w1,w73,w42,w91],[w22,w387,w4,w1,w13,w42,w91],[w22,w2,w4,w1,w143,w42,w91],[w22,w2,w4,w1,w13,w272,w91],[w388,w2,w4,w1,w13,w42,w91],[w22,w246,w4,w1,w13,w42,w91],[w57,w100,w273,w1,w13,w42,w91],[w144,w57,w2,w273,w1,w13,w42,w91],[w2,w389,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 454 [18162593645499168563,13814787372677298155,2161026194928967358,18171193319956276105,17348393444245761020,18161904784930447345,15122819949591968191,14034109460351337178,3219716302967807487,11253460575708246828,11276185105680061852,12557093545680025,1039764638309153787,2160879124813344141,1066204343184493965,1075229324714501611,872910635505975775,18157365742978145548,3257199903083978731,16999851375917272076,14115139045244661961,12334282588975468031,6133567109741137610,4407795540904578721,16909874151995333595,12225754166713952963,14972985184002710844,13491901209530845871,11581753377361349134,11580379449047518812,14189220249998105614,16981611828896034483,17051699950031479494,7621817505861453548,17272090321438288282,16275793886793317537,15468314356921585512,4299175280317834855,10643052413016709691,11991344051872570569,15053788190397250338,15820199594767797403,11079060282820125626,15787286508912453042,15894814547217593359,13483374735023976937,13898687186630040334,5425575198669417933,2171267948022221723,129521908763]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w390,w2,w1,w13,w42,w91],[w2,w391,w1,w13,w42,w91],[w2,w273,w1,w13,w26,w42,w91],[w2,w273,w13,w26,w42,w91],[w69,w2,w273,w13,w42,w91],[w100,w4,w1,w50,w13,w42,w91],[w2,w1,w50,w13,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 400 [13495931679369976985,6558046096688472590,10512015743924116270,12817840537896419358,16175804228646188999,12820020367675956768,5417367588627951260,14826098524595968859,13596843276420439085,8898122333122508729,4478761349416084092,12990550091009592091,13381515802180847543,6623389532432937185,10068671883428715419,5622656702124641163,914239180265737083,8992293323446202544,10023635679694277500,2180270115155730459,16265226902640374496,16265226901030219777,848049793913040897,12963525628254735116,16175524362218222769,12804218285431318450,12721364934657442232,11802210718421031688,1089302649369173148,16878535488146389819,12948908595539287536,16117446538601491139,13473639388693578481,12266431707410488495,18060472698843900475,18040113491049033808,14991933007394971421,141212748463800831,15344290689763568219,13308324412859088159,13451079667901382053,17316604841040702374,2780453712]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w69,w2,w4,w50,w13,w42,w91],[w2,w4,w87,w50,w13,w42,w91],[w392,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w393,w13,w42,w91],[w2,w4,w1,w13,w275,w42,w91],[w2,w4,w1,w275,w42,w91],[w394,w2,w4,w13,w26,w42,w91],[w39,w254,w2,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 427 [17361670180602646881,13081666915539439894,2157241821029960536,23292409844662335,14537926108359970901,14610506084111417295,17357273715870880026,16139798352058470173,16509086073757963761,13407775726277870960,13525378121985601471,5962964966228889035,11805559489740021941,16518254419905668366,1054100699409089792,13536885643110497019,14106376004414782428,16946013696465158325,4466538436748848363,18131679049534634922,15854648739906240442,16175724503602281927,13884721340611591024,506778115193383938,802381851938785326,8621551579142931912,1041658756001825258,8104081805636986699,8072547167433620286,2197772728342087726,10037304654829166752,516941005779049355,3964663970713567467,34744571296971651,12757302466232911799,13510550348255443072,6574145203632585563,6618950440421464923,10041790816719297340,12722454154901936987,6278130547129]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w2,w4,w1,w13,w395,w42,w91],[w2,w4,w1,w395,w42,w91],[w153,w2,w4,w1,w13,w26,w42,w91],[w153,w2,w4,w13,w26,w42,w91],[w69,w153,w2,w4,w1,w13,w42,w91],[w69,w153,w2,w4,w13,w42,w91],[w153,w2,w4,w87,w1,w13,w42],[w255,w153,w2,w4,w1,w13,w42],[w57,w100,w96,w1,w13,w42,w91],[w57,w100,w4,w1,w97,w13,w42,w91],[w57,w4,w1,w97,w13,w42,w91],[w171,w57,w100,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 490 [14581788768798757098,723401701384150181,12372456617344355036,66405067845837024,1059155843640743767,818631099246751979,15755799221591890955,3360748455451434668,16991303208811798588,12452486835674861035,13310962704139997198,13172278642869753201,17428806441753755097,3683297819340569305,12804220625501075894,15937161563812319944,1035940124664311125,2157415102756526848,18289365219082821775,15256643950542171933,6156905290497508791,10312671605102399159,16100104231267785807,5695067669711666161,15112031657323076316,3675711364077302202,2164781928897470688,14774991741033225489,14252999878888968421,2158308081635939541,15797956368825393103,15842323516151975387,4412946121986531133,15842472691989678859,11356783224696867628,13381989654775704893,3174143596000557521,5592209725952777308,7751273761967479552,16625769458606262891,13989246697751559584,18129819290991778201,12947788262013849,12311589298868337805,15049271665335221308,4290839926666354587,13826577729027162042,1089059304281865404,2274597951331143929,206954673945428476,16125998220001873397,17726976897042730160,1120429784141926032,17449494900251831801,2288391255983127440,1097660809863695868,11247772778658241497,10031098753311]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w57,w100,w4,w1,w13,w88,w42,w91],[w57,w4,w1,w13,w88,w42,w91],[w57,w100,w4,w1,w13,w174,w91],[w132,w57,w100,w4,w1,w13,w91],[w39,w57,w100,w1,w13,w42,w91],[w57,w100,w1,w13,w25,w42,w91],[w57,w100,w1,w13,w42,w70,w91],[w57,w100,w1,w13,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 451 [980765268880109795,16113930014249958806,14286655858659613442,12808483263146571375,3310920741706490546,13897757563063536848,12485294586898282062,1237915957523841759,16078182681706827622,4696675959186314002,15052995861634144982,14045088633158970874,11244823936271034825,12225489184303488571,8155445061152947214,12950940264380811917,4297489248177864639,4322113588538093801,1025428304829348667,7184280383464881100,14743759590056123195,14716421519254051675,3313756263745898124,11030124357774763649,16122058295960603918,1038974394076601106,11594159458016216002,2467001521644554511,13915961203502324108,3311216365780449475,2370778225642757089,7757895426976724540,13334482737441143310,14311101950792442825,11100975318572054723,2370778225642727899,12951184561783681978,4280263802650603750,11050598500263930410,13103444994845981542,11795976073845652131,3043059631982359482,2160104024651295595,5349049558684875551,7726887695845923801,7876846261429562794,207042634925080191,10788668944779114206,16073892577631073294,17924864324920754466,16081959309505551756,5663627940615504930]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w154,w57,w100,w1,w13,w42],[w57,w100,w4,w1,w13,w26,w42,w91],[w57,w100,w4,w13,w26,w42,w91],[w69,w57,w100,w4,w1,w13,w42,w91],[w69,w57,w100,w4,w13,w42,w91],[w57,w100,w4,w277,w1,w13,w91],[w145,w57,w100,w4,w1,w13,w91],[w57,w100,w4,w87,w1,w13,w42],[w57,w100,w4,w1,w13,w377,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 485 [17048775574790237081,10660840470440705019,6646289008511526121,11762452726397313994,7863335487479036476,7921882296357962047,16085912058050224607,4567263502982400018,12286433258416254449,4117098460909014588,16109649710253585324,13920054975365443602,17742481737129982397,13315520437184082477,3678984659286502909,1024053433020053046,3312874181400583958,10446397741711881904,4568386337326371551,15303269876655926776,16589561603934573642,12462079053969316337,17562423561645254317,4234408092803814189,17784631299019910641,17951086388953825041,8299560386670956433,3544603814473560847,6981532367004786958,3311941345626566129,3311911965696594289,7431748270389282322,12842902915494423854,12952268689275862211,13320305610201940927,10444097918989816755,14500345849021425293,18218120202020065788,16126579081217802797,16072518780790925618,18031071064260258354,11735042163352777517,12820289064694066610,13984485587759545517,14105813052337402808,13316509478593637875,17854459979228782013,16117297825509460581,10155033538709865201,1120546990242724748,14466427179389172985,13141390229309538584,14955482832051948989,12599040743545817288,17139554018105731821,2369787525449157851,17050878469362364906,3055284162049002044,12225482724779699042,15820196501759200937,10894139]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w155,w57,w100,w4,w1,w13,w91],[w131,w57,w100,w4,w1,w13],[w2,w156,w1,w13,w42,w91],[w57,w2,w1,w13,w271,w42,w91],[w57,w2,w142,w1,w13,w42,w91],[w39,w57,w2,w1,w13,w26,w42,w91],[w39,w57,w2,w13,w26,w42,w91],[w69,w39,w57,w2,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 471 [16793425538280648627,15052079142469350320,13601911073642065404,4255395542797595571,15626399909514350060,18213316339472457576,18218120202020118829,3311946311239963181,18103339304932330963,3311248096759966267,13428673457981483763,4297483699147492003,1054909541910197178,6698701993638289293,4336587010741703391,3314124718590278826,3436851810490982211,16109906471916838834,15878385713203288338,3148627135450493418,4818848379692133882,16299703469877681937,4818848430329880337,5421811749059042853,4340497571006618428,12806630114653159092,11249872880454447761,18108897115611460622,16087211478236500194,4818615983345157698,10677456656352423415,3006789227873715419,14175709438883322638,12867270960305455059,18131421446302774973,15821394367630358521,12817988006887476937,2382986930347110957,11181114050643575519,6178877892237505691,11175981124521358501,17993089036729900988,4675497557454689325,4691571165829045022,6465120190646750091,2183635336007273941,3311290631510794719,18393509685186598081,2002334681894859907,16231502244606820844,1491327954760022208,7218694131834097995,10035298778257376225,1014515184045955860,110395419892]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w39,w57,w2,w277,w1,w13,w91],[w39,w57,w2,w87,w13,w42,w91],[w144,w39,w57,w2,w1,w13,w42,w91],[w144,w39,w57,w2,w13,w42,w91],[w155,w39,w57,w2,w1,w13,w91],[w255,w39,w57,w2,w1,w13,w42,w91],[w39,w57,w2,w1,w13,w256,w91],[w144,w57,w2,w1,w13,w25,w42,w91],[w144,w57,w2,w1,w13,w42,w70,w91],[w57,w2,w1,w13,w26,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 436 [2572594297743209906,1293141942282115854,6582871041676761378,14108253390422883388,11178563272988412435,5409369720146058075,16234092046235673841,4680050851895496384,14612708290020553185,15820035447458569940,14902659634921673037,17317148836023029176,12849578005489587501,6582667466212489421,12974621263688051084,15785672012819903828,16108404472301703921,18281431507492455250,17129385883745836886,6763102464289025520,12814095331042071567,12735969729663385021,15800085380502507805,10058993774620947163,13530416511840917851,16087680364376666661,13308749614066575682,4378048343231215029,16090872045207891444,12993693225695072066,10113864698763801165,4912049853055077401,4268042849264356715,15789098790742311138,7735936105563577122,6600504385417796459,15786728276053834075,11180621527188134670,13668940298292498178,2358070961142186237,15083108962852872370,16141463808307684817,792827098040940721,17502119291902045680,5377824638334492449,3110660463673690441,16170719888635916980,12498946862077397424,3311287023621562285,2468635994753146773,331930422140473179]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w57,w2,w13,w26,w70,w91],[w69,w57,w2,w1,w13,w70,w91],[w69,w57,w2,w13,w70,w91],[w57,w2,w148,w1,w13,w91],[w57,w2,w87,w1,w13,w70,w91],[w144,w57,w2,w1,w13,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 416 [16180059109065753600,6774750862895295986,13055356856566931204,3311319191516262884,16088230514477097986,16472831395068120146,5643819220087418353,795730446635885723,72327171755010321,17392081190779205041,12745256343288418368,9157015689859500216,4692516696050696213,4675188385510977552,17294274468682771729,7124484896120112685,12470820421765603073,626247235826356721,4695869331107217472,16149416931827561515,15399408986667195207,17358486844651328955,6592244401423932161,2206686145511397646,10530224729572152495,17718772499047571998,2239585449501861421,11579064380435799825,17428669216154782625,16625388901066129684,3904041904896033008,1283838850348675353,10151387130398570287,1249236474295947281,1086970740516172032,17713010221333687796,4681843227109679507,13884800024271590687,15408742425340409560,16303300788433788677,18255044089795526896,17662920153173577759,17586312402019511121,10096297346986151707,17712972971465957260,4680877585420213568,22000303135]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w241,w57,w2,w1,w13,w91],[w255,w57,w2,w1,w13,w70,w91],[w57,w2,w1,w13,w209,w91],[w154,w57,w2,w1,w13,w26,w42,w91],[w154,w57,w2,w13,w26,w42,w91],[w69,w154,w57,w2,w13,w42,w91],[w154,w57,w2,w277,w1,w13,w91],[w155,w154,w57,w2,w1,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 467 [13369792909105007360,4820463468079086485,10028954391985631458,17431479259163570912,2203424461431171521,2165196638745976576,16069056753615618271,792809782880635584,12471761810547322123,2604687768636167183,628446009756616114,3116492656907021060,17625681861609174059,2182469033463426368,13534924030014238946,12746800846909847222,10857930854961165750,11509405941176572718,12978981883522316795,15408256177534792165,15280251308525441525,4558401162740669253,13383228819984516088,1593698835792337975,13169971028595483103,12978008241653742537,16433119661836580041,2182473973212939248,12906271670440062107,5391716625455624921,5099274411129823006,1028721652032994004,12991829038533369755,5100164336073685961,5520078021547289708,4692259204197626907,15220394616675230017,5125905261165350474,2466603178534935358,13340484679599514203,14105526593203559317,12954256647766382003,2466913225707148233,11212675113690028955,13372792114955298226,5502039497860629941,3080707396926091490,6571366212258500084,15259388099420021595,16090744901285850620,295732922466]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w255,w154,w57,w2,w1,w13,w42],[w89,w2,w4,w1,w13,w26,w42,w91],[w108,w57,w2,w1,w13,w26,w42,w91],[w69,w57,w2,w4,w26,w42,w91],[w145,w57,w2,w4,w1,w13,w26,w91],[w145,w57,w2,w4,w13,w26,w91],[w57,w2,w4,w87,w13,w26,w42,w91],[w144,w57,w2,w4,w13,w26,w42,w91],[w155,w57,w2,w4,w1,w26,w91],[w146,w57,w2,w4,w1,w13,w26,w91],[w57,w2,w4,w1,w13,w106,w42,w91],[w282,w57,w2,w4,w1,w13,w42,w91],[w131,w57,w2,w4,w1,w13,w26,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 447 [2158540585292262636,13164509660777759770,10660271466655889081,11217486848245477604,15789130525794583608,13842810798940467428,16109646693561467586,16085923119684886705,11974506056562636114,8885260890503118240,17599035572017134421,14535025916090900368,16172723141229293051,1360106630338186768,12684302247317740240,3678888265866610872,10445555262836765151,11457557769724420139,14917095213752913926,13217942820288640270,6965682056644497651,771323575753444907,76388431476689007,6919324039712385822,7719978524965805552,80801720568683264,5891676621692963980,8277382030562374223,5971732740613077232,12809357191408567287,14959623949829637405,8021407145914970127,3312488647337046485,2312563414013827895,3312080982563286258,16585462283215385510,5330027075655942640,16133070293747952054,995185249429864258,13669395599016699888,5771011898271089341,16109647056991922965,12767366060895610545,6862705228797990092,292503940699377590,13087659662435790220,6110453076948138432,4670478607061664216,11579824623329455531,9023941646951243617,17357205891660522207,229973955]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w89,w2,w4,w13,w26,w42,w91],[w21,w57,w4,w13,w26,w42,w91],[w108,w57,w2,w13,w26,w42,w91],[w155,w57,w2,w4,w26,w91],[w146,w57,w2,w4,w13,w26,w91],[w57,w2,w4,w13,w106,w26,w42,w91],[w282,w57,w2,w4,w13,w26,w42,w91],[w131,w57,w2,w4,w13,w26,w91],[w90,w57,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 483 [13310592910276515169,16937425533026811345,15012148276632497152,16070532759867487037,461388034551474353,17337694848289809119,10821570314220119341,2164105925054296544,15927669336788824285,1805821341998999823,10444606960705277851,17946649227464603153,10446397742147921709,7138049228992077668,1109575423598946575,12978016896043650921,5311040414816580673,5240136382599585566,12992275081362060443,5310270756894328009,14141358764489722127,13007517719084076614,198171344620800969,10233935409204560576,3142175740729455327,1109621698978821163,13381931045731918520,13014166827988982601,1129749507377127241,12342601522666146488,3313156053779131204,770397820522860759,13897357487567145648,1108658490784013569,14536433980122803705,3801258850047357195,17552548606697914603,17514264965190496029,882658445411785644,3313198840945046287,17993054312759940583,3311811712805547004,1145372226767232423,3103209799634573512,3310334037537174193,3521833465776111863,438644873321317123,3313195981662318688,1206010034585101891,8853640219573091024,12879959314477641954,13149838432272785343,7111947316971901159,1017623158776533373,100818741115183468]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w57,w2,w4,w1,w13,w355,w42,w91],[w145,w69,w57,w2,w4,w13,w91],[w69,w144,w57,w2,w4,w13,w42,w91],[w69,w2,w283,w4,w13,w42,w91],[w69,w90,w57,w4,w13,w42,w91],[w396,w69,w57,w2,w13,w42,w91],[w397,w69,w57,w2,w4,w13,w91],[w69,w57,w2,w4,w13,w355,w42,w91],[w131,w69,w57,w2,w4,w13,w91],[w219,w57,w2,w4,w1,w13,w91],[w57,w2,w4,w1,w13,w214,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 459 [11248315804219930491,12833218523576831227,16216946656196365056,1233722417304502594,6954085661310725648,9155655383544623105,1243750506707672027,63332286672762800,1597391048293810446,13959110117213274368,2162502232878199222,17298342726698332161,12876088231799555629,2045442787971790450,16241684597055779185,16696559254222593888,1639061732509574672,1612688949252382478,12775348945894329102,1604089887846478100,4747158034500752414,12774658567338246369,1099125992073774281,4048155591613038915,589391095718273713,74521611960660209,13907224565397194782,578566423518376182,1292887922631974671,12766318257015677185,1225789443512999442,63438729354870800,7786730800323472736,4322273714715539456,1011902670875810811,13668618580874955579,4251575016823697584,4680844972209135565,14042786661122530048,12592628514412998670,12659702049555483679,16351632582069955579,17306983598400655042,792777428732145900,2474778523431010480,23075134900211120]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w57,w2,w4,w1,w214,w91],[w57,w2,w4,w1,w13,w139,w91],[w145,w57,w2,w4,w87,w13,w91],[w145,w144,w57,w2,w4,w13,w91],[w145,w255,w57,w2,w4,w1,w13,w91],[w152,w57,w4,w1,w13,w42,w91],[w57,w2,w4,w1,w13,w73,w42,w91],[w57,w2,w4,w1,w73,w42,w91],[w155,w57,w2,w4,w87,w1,w13,w91],[w255,w57,w2,w4,w87,w1,w13,w42],[w144,w57,w2,w398,w1,w13,w42,w91],[w57,w2,w4,w1,w13,w143,w42,w91],[w144,w57,w2,w4,w1,w13,w377,w91],[w155,w144,w57,w2,w4,w1,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 458 [12252793795821619170,17432004990722575008,3665836054846565002,14043046271191752364,17369830089624198702,13367491912154187821,13745798224642162106,12592818483447406250,12664049299619815711,17009584254168521723,797699409136463554,1319293166500385035,17618889955003862846,2223386361772214317,15847423813770926988,17427542815635397516,15842271629823424557,6763240186715167628,6354013599091613147,13315112809419866847,3448383031350350589,15811000775295954357,4806782458604629774,17022353198313538271,14343445348639018002,9430533204167366350,8893621475737737677,1858239279220420878,1639623564501782172,8277453447840849678,1792013598135754256,810294661125471006,16136944880427704506,3368979691272646849,18123293049167831775,16696751531768936493,1251752143077041936,1814386319859834743,4407600046371230189,16136945989840728543,14121264367648248466,17372284909337567628,17501485091503822381,5904563455950440493,839111063641010657,16082016937769249555,15262039365626229330,18197575758080968899,12974743320308704760,2246954869472385226,12974829971148101553,11581582496626953405,16139665334188531935,1292811205608219474,2501961498287706847,13669568202521117420,13317348684406403258,17924571727671585826,14812136749]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w57,w2,w4,w399,w1,w13,w91],[w57,w2,w4,w1,w13,w279,w91],[w131,w255,w57,w2,w4,w1,w13],[w400,w57,w2,w4,w1,w13,w91],[w57,w2,w4,w280,w1,w13,w91],[w57,w2,w4,w1,w13,w181,w91],[w57,w2,w4,w1,w181,w91],[w2,w1,w401,w13,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 409 [828712957743151883,1423051699873602363,1563331973788802816,1156898485600803584,12948043675675399455,840678564120540592,4255439008402813710,15254747193025759759,53017605587545596,17370396706502025819,12685989377574358353,11199812911000891872,3678045318327585460,1278067260563827979,16616931327287361755,12732204722212075506,802223865960838064,818260105515630603,13093002814839369742,13091965608123891731,12330484981839892493,11650726129408596906,13898859361444092589,1932293747343813678,16333937704191200011,2175242128474705602,12252616798687652898,12455460957452280048,2174889992897048266,2266118772720861932,12735283485349110016,4182208670419680800,17432004993289986208,13987807514539567776,15068532817793920558,61831917354461980,16407706555627830843,12817559142124293665,12961987723478153395,2573445120019312867,2071882749470]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w2,w4,w1,w402,w26,w42,w91],[w2,w4,w402,w26,w42,w91],[w162,w2,w1,w13,w26,w70,w91],[w162,w2,w13,w26,w70,w91],[w162,w69,w2,w13,w70,w91],[w162,w2,w148,w1,w13,w91],[w162,w144,w2,w1,w13,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 438 [28717231033625387,16243377110530501393,76807927043815106,3657704798135521729,12982517757562196579,3126261262639850162,7211026250784123648,7016902631208195169,8148889055113030416,447605010727088832,4521324605780246,1336314621909971681,12876557366601655218,1822003197725731000,17370630113771727659,16074946933606668589,7059272427739420306,6566831875577949684,16148099427743915404,7688079469090064561,13308894542679447137,4485618490778150424,1441399469562401457,441142383870010372,10583252492255883492,3311510417442822908,1264137122420441577,13308894542679447728,1172070467161383192,76594458909551374,2441506448727883841,2429096149061264018,16860238935875266498,1250604513964527145,16073657329687138651,2495802634524300690,16231238293304621115,15678949941480699072,1562903470710724054,17374076046390378722,17357256787176286509,22908173]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w162,w241,w2,w1,w13,w91],[w162,w255,w2,w1,w13,w70,w91],[w162,w2,w1,w13,w209,w91],[w162,w144,w2,w4,w13,w26,w42,w91],[w162,w155,w2,w4,w1,w26,w91],[w162,w155,w2,w4,w26,w91],[w162,w2,w4,w13,w106,w26,w42,w91],[w162,w282,w2,w4,w13,w26,w42,w91],[w162,w219,w2,w4,w1,w13,w91],[w162,w2,w4,w1,w13,w143,w42,w91],[w162,w155,w144,w2,w4,w1,w13,w91],[w251,w2,w96,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 455 [10047013165556936930,13401480735519570978,14755394239149624341,8731903575947265468,16074984518878572020,4279460076157405392,13310588629425006034,13102860099673830070,6708329000723891894,4613289261750663364,15619655784464657195,10529948492931859525,12961988081524782818,16860238935430949670,3310683584763977489,1572137876925560057,15333731764594826077,14180908434133769541,18280128495300318257,1021150622207928621,99983256945012992,1347335029467973137,13960066044930471467,5345193319104277526,1252300726150618075,12710023882415188758,12348888895992366594,13126633104367247456,4704767560639720290,17857018522166276540,16954940428387356416,3312613113491494419,10092674481926373833,5479844342513385695,16108251316587938795,12808483134728174994,8879756008910164195,2287744709511807035,2178346988349566386,14751084150822868497,18357389216745406132,11736253101196143885,15783897489000565541,11736339971204705313,7651037134845320836,18215302247402445724,15902466246237256237,9956879250656902326,4005579]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w268,w2,w96,w1,w13,w42,w91],[w254,w2,w96,w1,w13,w42,w91],[w100,w2,w164,w1,w13,w42,w91],[w403,w100,w2,w1,w13,w42,w91],[w297,w100,w2,w1,w13,w42,w91],[w100,w2,w96,w1,w13,w26,w42,w91],[w100,w2,w96,w13,w26,w42,w91],[w69,w100,w2,w96,w13,w42,w91],[w100,w2,w96,w87,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 471 [14529421069561152588,14537868760222123961,14135466808058719740,3334585997236749385,4666807021843166317,17053509788229190668,14335441110395182971,6583042254163418060,4268473723347811437,8983060420889440059,13674255271797896377,944431334641469140,15048444875822144365,10432764153648101776,18052709955315755373,10205965022002858541,5095455416079105310,11045149484473113707,10935499332491977892,5671277795568586107,967445054930137524,8939248170317179149,14106536805935600713,18130045602702473763,4299314325308877326,15111748082753698875,10437774993996756688,16111558301737315598,4421792929919401634,8901978126821329834,17780450751169016079,7876130404581819408,4363366862868492985,1088616862407486269,1958487158511701825,13911556512613986831,3110654794834299846,17428722418964499524,4916573930850618959,14646465425445921503,12889103319310205172,14662556055652478453,14144764868002368379,7132698072745478980,12990122706777083500,4954210279529661106,12876552483381632798,15693809645395870460,12741757417238355120,14684991429967460045,11061079007201901753,14113349776120254392,3313724321721212087,3313150402436980603,3688614667]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w255,w100,w2,w96,w1,w13,w42],[w2,w164,w1,w13,w42,w91],[w403,w2,w1,w13,w42,w91],[w2,w96,w1,w13,w26,w42,w91],[w2,w96,w13,w26,w42,w91],[w69,w2,w96,w13,w42,w91],[w255,w2,w96,w1,w13,w42],[w100,w2,w4,w1,w13,w165,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 362 [3120037149421441460,12280027332000584377,944572009949109867,14821579271259308244,4887603954668592571,14527989626629815310,5408465942489489053,9503921096165681995,2170986506613640011,17878032411760139851,13392752880954551085,6782680200114189489,2731761988562262811,8969796222297696542,16264681548209638267,1980251758572281376,1989234189391186244,3313438622213688078,1953360591172910027,12805899442216677809,14390909247157232055,9346871071359154100,3313749593968810955,13165918079561417451,16264945431114527164,18099391727795444545,1016453536330505755,1998523030210026283,13889910199547579163,13890443483049346758,13020383606466725067,16695327267457642929,16264945431114527157,12876268185512009281,14178676080066605281,5479839281870216774,2191930150813961835,12889050475325927908,13671999251360113082,13386946008397757389,17378356995841456590,10142029142151666733,14112091126016898745,469]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w100,w2,w4,w1,w165,w42,w91],[w100,w2,w4,w1,w13,w166,w91],[w299,w100,w2,w4,w1,w13,w91],[w168,w2,w4,w97,w13,w42,w91],[w168,w2,w4,w1,w13,w88,w42,w91],[w132,w168,w2,w4,w1,w13,w91],[w154,w168,w100,w2,w1,w13,w42],[w168,w100,w2,w4,w13,w26,w42,w91],[w254,w2,w4,w1,w97,w13,w42,w91],[w304,w2,w4,w1,w97,w13,w42,w91],[w39,w100,w2,w1,w97,w13,w42,w91],[w100,w2,w1,w97,w13,w42,w70,w91],[w154,w100,w2,w1,w97,w13,w42],[w100,w2,w4,w97,w13,w26,w42,w91],[w69,w100,w2,w4,w97,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 495 [9926188119554307976,18000529027017982687,17931575466580049165,2277746693470178349,9857122413270587845,15125370530757339339,14559614016409013635,11271434522245758670,9577480355232000683,12223829088878652060,9834786211254823578,804520404725914587,13262603481475910459,8481893009929844147,12951439812071917448,14729247137252750979,14440379229229938718,16139926634647850633,14666466867095176130,985212944093251787,12433739112137867999,14297853490490160324,15979580495901457289,10226599404691275120,6601323285595388795,14246497246884347036,5489309340111995097,980830882162056348,16113208134575418780,13369335195210219458,14636290563180820598,9478092557811289272,14714254337038795487,15602935175490190504,11370513704706826121,7917599554802868637,14178647021047379727,3312251417179381553,14041960652458745820,13894041016494653695,4268600105017652153,18429524482734207199,15568121149948431856,17717406448774280913,14657973062166404621,15904146384334223245,11876503502621219024,2127528385639468091,16203784299640358926,12424038752773016977,17914624872770756524,3313172479372799021,10352769547849567517,15058168558763480515,3312918491807538957,3878407476933222205,1151936140589968076,14776076254189672911,1093022051693708489,3420707382468838353,3120200644110803702]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w100,w2,w4,w87,w1,w97,w13,w42],[w100,w2,w4,w87,w97,w13,w42],[w86,w100,w2,w4,w1,w13,w42,w91],[w255,w100,w2,w4,w1,w97,w13,w42],[w131,w100,w2,w4,w1,w97,w13,w42],[w2,w1,w97,w13,w42,w70,w91],[w69,w2,w4,w97,w13,w42,w91],[w2,w4,w87,w97,w13,w42],[w86,w2,w4,w1,w13,w42,w91],[w100,w2,w4,w1,w13,w129,w42,w91],[w100,w2,w4,w1,w13,w302,w91],[w100,w2,w4,w1,w294,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 490 [6668354270210316491,3312358728230229631,9285490993636894829,953933251960199181,14635868714534047037,995568253391412683,971788017525919116,9064406079344823629,4435251750447824253,8664289863935135037,15048147806511692588,3310392973253684720,12959884019001924701,9159554942497525042,4291113344798094262,13320719463843290972,3311274784569518998,14636078438506987344,13294886341185489693,2273134512582819004,15051871130656517616,14680427856776966335,13598260153544326075,18215791716288487318,1031580073741562344,206931615336156040,1984777597540503030,13054843009580708277,6004190193326031566,13967946683853692088,16077283450309174666,16203702471925496288,6688653650000142217,13598843360449968190,14684864055327141372,1120783741741298421,17430527644883824127,1152060540074720557,13676814915816079311,5963556171154177723,6641414316334853134,16203702064169954140,16957651346952216410,5890957746364165611,13069396499347401486,5969137435021144318,16081355405065773791,7755120064284455394,15797884485783249631,6133567109741137610,4255385610661907121,12516324272774226106,14105531982916338634,13669504464385355251,18215307543583564765,6168906039426841133,12732718149592463903,14101822399161853440,14716527792303092665,18001429523202292045,7366547024581652013]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w251,w171,w2,w4,w13,w42,w91],[w251,w2,w4,w1,w13,w174,w91],[w251,w132,w2,w4,w1,w13,w91],[w251,w154,w100,w2,w1,w13,w42],[w251,w100,w2,w4,w13,w26,w42,w91],[w69,w251,w100,w2,w4,w13,w42,w91],[w100,w2,w4,w1,w13,w303,w42,w91],[w268,w171,w2,w4,w1,w13,w42,w91],[w171,w254,w2,w4,w1,w13,w42,w91],[w154,w171,w100,w2,w1,w13,w42],[w171,w100,w2,w4,w13,w26,w42,w91],[w171,w100,w2,w4,w87,w13,w42],[w255,w171,w100,w2,w4,w1,w13,w42],[w2,w4,w1,w13,w303,w42,w91],[w171,w2,w4,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 511 [3312621313527249052,16774659304352291854,13298206697626589632,11285050381050003084,15694709117352582380,16108703420212502368,7898467182447283906,14658457357106613916,17934142534192950669,10204098464896097837,4387055559966837185,3327579640945138588,15482457121074299036,15480231838421207256,16347976684866557657,11069019314514809819,4166923528473006824,16348010149808086476,15608752317054950790,1047604850410173177,2206109050418535837,1111774441615574799,5496781758576602615,3312168161303802652,16347799874319482250,994783132608507384,14694513184263129208,16009729202204847608,951715334564116347,16347950922464620753,6641582090421662606,12750498796852985615,17569090663561317426,15527070505507695917,9707909199863530736,12819720126378510187,6665584209183689612,12307274477321029724,17354589138813315276,9716657830669131565,17352720165360235663,8875332953343274797,17370130642097869047,5825473750633520133,16094840381308911848,15053505543150473186,17503463208706429904,9857121801196093197,9579964819817162955,9857049968925032376,12709017139956878861,15886364898976070462,8897907505771560391,14894180119499747559,13742876200726087538,13098089155435503792,13310587381554295058,16711499739177268401,3652543610540225216,11263236519121892019,8867156346273233820,1263283828353929591]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w255,w171,w2,w4,w1,w13,w42],[w304,w2,w4,w1,w13,w88,w42,w91],[w39,w100,w2,w1,w13,w88,w42,w91],[w100,w2,w1,w13,w88,w42,w70,w91],[w154,w100,w2,w1,w13,w88,w42],[w100,w2,w4,w1,w88,w26,w42,w91],[w100,w2,w4,w88,w26,w42,w91],[w305,w100,w2,w4,w1,w13,w42,w91],[w100,w2,w4,w87,w1,w13,w88,w42],[w255,w100,w2,w4,w1,w88,w42],[w131,w100,w2,w4,w1,w13,w88,w42],[w39,w2,w1,w13,w88,w42,w91],[w2,w1,w13,w88,w42,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 493 [1983208644057806899,13672280593424036280,14666195973102762124,13384927060284452232,15437617341024693293,13030123498525961024,10858396271201095160,15297767737679934175,7713554857924098232,2038145871707647481,1027042179871816525,17600826781000280875,10858942558104697101,17357800474411793195,17554243056374238253,16010030651502814136,6644431508720074976,17500788053177677251,3312412383211872057,4380503558525146047,1152073627293896975,4233681690289619649,17500791885612060572,1023399943457660809,15330832853625802572,1108394301731291954,12758522988281589985,3310640243873098546,16077318691006517168,14623996355314514162,17500762812680726145,4421527267909485405,17500936409967824141,3518385329213067483,13759305465635619676,14145305111578935218,15262932290545857989,13889858624553014064,5566678751935410864,15050944991885177917,7727153260954441936,4903904642074538719,13744621829189485644,18176742381933869899,7749405284904471620,17653068497819661451,935715960214847277,5747803964938650591,907113282175916812,14318140327034048047,206994371348313776,16090308910273728078,8079304083407585539,4464246173314641951,16942055944099204160,2472544305203077316,10787738149513878283,893415098321300331,484]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w154,w2,w1,w13,w88,w42],[w2,w4,w1,w88,w26,w42,w91],[w2,w4,w88,w26,w42,w91],[w145,w2,w4,w1,w13,w88,w42,w91],[w2,w4,w87,w1,w13,w88,w42],[w155,w2,w4,w1,w88,w42,w91],[w306,w2,w4,w1,w13,w88,w42,w91],[w131,w2,w4,w1,w13,w88,w42],[w100,w2,w4,w1,w295,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 457 [5094769524780955876,5387682537696151220,6643755261240755171,4463966515006141491,15049554287396778848,17526547604018690752,17354655799727809464,13897874305832390114,16977495490548449974,16069175517496542175,14144754002944014016,16135064920864534015,3761423579265058960,16969202669874185183,16086794785527940659,13837200418978806531,16964703571170734786,3117250381751382499,12879928516639384363,13897874677966233454,5498530994947112502,13980263163976008939,16965127911329972948,3657820574558742318,17790321570723095340,16952902512865435709,3404210050719476515,16132736924928310705,15763174560951224835,4598116716735676608,3311091702156229646,18179558671329058609,1023671730381261836,887477424056175885,14857283846801718323,5824576344197160767,17430639182683016444,8054204770657112381,892472909177467430,7368221001604716075,3694751508743335219,2756149983731506996,13025726470553780971,17014843147720526654,3414550865857807327,17604059995037478254,7147216598428016610,14077185969996849350,1006102698495718853,868364657820053433,3738055808097579238,3389815677479605009,14210436812264829118,1431917348869110898,4418380850882656708,23595]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w100,w2,w4,w1,w13,w269,w91],[w100,w2,w4,w1,w13,w267,w91],[w268,w2,w4,w1,w13,w174,w91],[w268,w132,w2,w4,w1,w13,w91],[w268,w154,w100,w2,w1,w13,w42],[w100,w2,w4,w1,w296,w13,w42,w91],[w254,w2,w4,w1,w13,w174,w91],[w154,w254,w100,w2,w1,w13,w42],[w100,w2,w1,w13,w174,w70,w91],[w100,w2,w4,w13,w26,w42,w174,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 486 [2219933828419341019,1020811458446990588,12892289078449453627,13901093253220125357,11807802378051240899,12262735303935244746,16113031315302632652,792746625043529970,2178346987630044090,13385511415943216076,14741323615893249219,7481559139900955918,11307584959243052749,14056824185364791522,11271681249570036761,9036712074629726422,7894043601768208028,1112738726197778900,14307158792385442043,16281578928883936105,14128882318632000572,11254042761640059385,15448708852520229990,9036051805550073561,9431550454848498582,12239872968675890143,3117723760909212220,12895004968364454955,15765361645155454516,1025570818674863609,11357358346250198429,5103483089070192399,8239997174019186483,10862048680810714079,17022264485648929759,4464121450909983291,16114924257853651857,4369540827045935891,7904897494939986492,13093857103935466390,14106316042551932339,4380910226362053363,9363982849778109659,3311216310398796748,14572702581573786909,2270360548255650764,16096302047018722776,16332879347640227552,12166714341270071504,982826757939182187,1432075678353054267,18060662993759210925,16625719354080451952,7354643638168966064,12903083493327695969,15946204978041929202,12960709855047381007,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w69,w100,w2,w4,w13,w42,w174,w91],[w39,w100,w2,w1,w13,w174,w91],[w100,w2,w1,w13,w25,w174,w91],[w154,w100,w2,w1,w13,w174],[w100,w2,w4,w1,w13,w26,w174,w91],[w100,w2,w4,w13,w26,w174,w91],[w69,w100,w2,w4,w1,w13,w174,w91],[w69,w100,w2,w4,w13,w174,w91],[w100,w2,w4,w87,w1,w13,w174],[w255,w100,w2,w4,w1,w13,w174]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 486 [3904463844073890156,17637467291863211819,953675375739342722,4255122352828039693,16414111897397209660,1501353299512507825,17565404916869029803,4328796390608906977,4467311206787697166,12271480894721314050,1108251955176750299,12952582198409323739,1101145449619799146,14105506870411379659,4466180708265311395,12271706086524664850,1003243048246590683,11795994212030462700,17565096830433115195,14106312977430620173,15063869008217623987,4327239327971070169,11969991406857763853,11802312447655736266,2584822360734383118,12266874047670719475,17370121444363222076,11244816103151603245,17356778178505404429,16078481736957246972,4443030896403936547,13577245606857609179,18090696879788593004,8232011356463370000,17430626421722837263,16118647016543424256,12751398065421744163,18226313643187727119,12752803335267914301,4466180163930623965,17370280674725990226,13910799773399495229,17372298784864378025,17356700272275152738,2256934469619564029,16096705249172401945,1104012982197943587,1252828520320536811,1089413774912237814,1110998985799299307,12752803687541223675,13164290145717909551,16216859093809044925,15051259837224193440,12817477433356783827,17353411498674806205,15259261861424205713,14110029273573348297,4464155462555717847,16085630624460955618,12297991221956179491,4367714538222347190,12519368213286108317,15833771241692191547,15424051425892346637,17788052076749902048,971719021822807472,31757]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w2,w4,w1,w13,w26,w174,w91],[w2,w4,w13,w26,w174,w91],[w69,w2,w4,w13,w174,w91],[w255,w2,w4,w1,w13,w174],[w100,w2,w4,w1,w309,w13,w42,w91],[w100,w2,w4,w1,w13,w404,w42,w91],[w100,w2,w4,w1,w404,w42,w91],[w304,w132,w2,w4,w1,w13,w91],[w304,w100,w2,w4,w13,w26,w42,w91],[w304,w69,w100,w2,w4,w13,w42,w91],[w132,w100,w2,w1,w13,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 454 [17356779578158178582,16261123949621131712,14045652748286217153,1598239936401709862,12817720564060737046,4466087301149077754,4463386166728454403,15830431636318534947,7398119060889746907,7295656509019582687,12751573985789062059,1642320085935418390,14605484416920829036,12326822087682190358,4463325301098329771,5998226323450564931,16261282289511688975,17775975877434204519,7053038055120246448,13051262657827092139,1086452435271924410,13452513435263562715,16505119160455050861,13176242451414715894,12383610131730774714,13456116534208214542,13672289337493643709,13059121619261643626,4367642387741012592,13180951731872450923,12233503648834611662,15788560826500971420,1018885311372680253,7978884977643146954,15793747627308884646,12957915807680838826,13452601678786883005,18040113521856521651,12685134509284942653,12266746155352858851,12750566084014270012,14992308779328935622,6995997534489718029,12949738661462915119,7726994140595206342,15483621316579113742,15748343554930249208,13154185734717688992,15908512366328003779,15757187366753727700,57849]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w154,w132,w100,w2,w1,w13,w42],[w131,w132,w100,w2,w4,w1,w13],[w39,w132,w100,w2,w1,w13,w91],[w132,w100,w2,w1,w13,w25,w91],[w154,w132,w100,w2,w1,w13],[w132,w100,w2,w4,w1,w13,w26,w91],[w132,w100,w2,w4,w13,w26,w91],[w69,w132,w100,w2,w4,w1,w13,w91],[w69,w132,w100,w2,w4,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 468 [4277130553602057913,4340409266480036699,4351878078996477519,14509574133580095994,14466561222101027219,15496619397832559676,4369551336850354416,14416830609402951439,14108871770294505955,809430514846715075,17503818548483132219,14103650786183543521,3725523367961540037,12950728805793906099,10116953674241239251,940473923945708621,16126488997030219085,11330179225673324339,13029970253028932668,13411523281689042365,1097819046887165433,15797572992476617460,5589879698728369371,4345240213917748541,16090637673124749884,11170721616796899712,4367254744810208269,4268090174896731708,3737818627305620406,11341977889818334426,13893837732685102140,14101809307834958035,14101003271086588851,12897780729185026995,7276461559385894716,994185271605862204,994184790989945916,11316716200685997516,16113049393922153741,6410540727600732179,15260117225636326716,16123799240032879088,10104696714171383091,3310444776871538959,15690780520699989934,1161352258095472480,16119295613174559711,7481553268418412339,15447702823229897487,12758685584769129322,17295618137643747769,4494891026876408893,15052776245263786207,1100072314313051754,7796820644004303089,1104575935400588255,15909462361234266561,3432298951902483412,17582580067123211766,16137310047504929597,4890805799080818243,4465652813791485799,11198998607683348211,13381935221921867311,1004556349190727177,15050800216650342189,14892530]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w132,w100,w2,w4,w87,w1,w13],[w255,w132,w100,w2,w4,w1,w13],[w39,w132,w2,w1,w13,w42,w91],[w132,w2,w1,w13,w70,w91],[w132,w2,w4,w1,w13,w211,w91],[w145,w132,w2,w4,w1,w13,w91],[w132,w2,w311,w1,w13,w91],[w132,w2,w4,w1,w312,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 391 [16201637815708093709,15046759124349014966,12957088884366303443,14542356159553663187,1030495548684751811,4465675131602959677,7223193551670951332,4412185544432529510,1005391367576042653,7478164144238525758,436005648666252813,14679030896366337382,6609977739837306291,4367184711073545020,17704719152005725275,6587396726594493409,13382644980966810971,6587476921057392821,13093023795651755161,13672283827454982585,13093023774951064517,12733559475620852677,10019958913078329840,7713376494866336523,12746789896480033547,2187410221854549427,9080617863061290527,795745292952481371,2178435153910276279,6620848072932998235,12817486273326022716,17562382935832320941,6620843106933396541,11664573989570743051,5814746025025190619,13093002820795239179,16988555173405171,6560349630998764507,794288021382826763,4255438800901157390,12818284540564549211,59362305844048613,12732203971680865598,10091313519450668533,1034488964066249483,12686111887551335564,2161957412921192661,14531085]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w132,w405,w2,w4,w1,w13,w91],[w39,w132,w2,w1,w13,w91],[w132,w2,w1,w13,w25,w91],[w132,w2,w4,w1,w13,w26,w91],[w132,w2,w4,w13,w26,w91],[w69,w132,w2,w4,w1,w13,w91],[w69,w132,w2,w4,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 342 [1012002645068188683,12731870831807695756,6620843101087183331,2161820038527453963,12948893136991214349,14988214511927345381,2250697269689299152,4340128507544978878,16281569170844236859,2250845308537951199,6574230045365358014,6596801879018855372,5574115193733733275,14534187056015474207,11186056626521825779,4465916362743829471,5570350049068424021,4350600249209510811,4340129303327802310,4468633217954888508,13031656038137109403,11230603105555242429,13105504663115717436,4464848297838775040,12949603087888547957,12683354668718224361,9601098011073952181,729301720726355487,15767331951855883231,4398362766458293754,11906937146973215707,16167465685796938720,16081962522117335475,11591984606864212176,1007358057063058951,11196990693023157005,6620840976644332379,12699548258923060992,16114429126779502081,17339404618822583635,11671882014641919293,700643025530806752,11671882014642492383,16149452929544245216,527959088884147]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w2,w157,w1,w13,w42,w91],[w100,w2,w1,w13,w271,w42,w91],[w100,w2,w1,w13,w42,w128,w91],[w39,w100,w2,w1,w13,w26,w42,w91],[w39,w100,w2,w13,w26,w42,w91],[w69,w39,w100,w2,w13,w42,w91],[w46,w39,w100,w2,w1,w13,w42,w91],[w39,w100,w2,w87,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 456 [11614210498867362713,958642254092469737,15149022557680373227,18434635283682015632,4340490192280929597,14939529639691679997,5833221189182478279,14107464044009473988,12978401384674970519,4966134283597558862,16072834783022619419,11151169023532185395,3314572342671806660,7718123320847165873,13889211060452083380,4935031462070864272,13365624022728854090,1985050534813360084,12413010582247975515,14366217351631539754,8978483995674843792,13166979826027216377,6709419882758658246,12265058761171442060,13066266658697071613,17385651535410151364,16107500366299673917,13029977378678425187,12991694419908314294,7196554422382670913,9164254270022495809,7196624159835631092,2239379299066836312,4923524676660883900,1359887405297175582,5432431077015424588,15437772603573715192,5607228671997666271,5225447394730789995,6043658026333261192,13899249928964359357,12991902941462787137,17357156904068494408,14924442441688519485,1560813384307052102,14428178422393580565,16072653019571964755,16625186660858891859,10778686994705582788,5570385963694511320,4681752987609387233,7740541570319681773,9991377008488496632,634371720710874079]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w39,w100,w2,w87,w13,w42],[w155,w39,w100,w2,w1,w13,w42,w91],[w255,w39,w100,w2,w1,w13,w42],[w100,w2,w308,w1,w13,w42,w91],[w100,w2,w87,w1,w13,w25,w42],[w378,w100,w2,w1,w13,w42,w91],[w179,w2,w1,w13,w42,w91],[w100,w2,w1,w13,w26,w42,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 440 [15550740255799594364,15336943474465625040,8936898614916146868,15802423611932544077,15044366728783466091,15797796593761009140,2183547443933286733,15820173575303647432,1674763831455051227,13670761384118481887,3980611208199849181,15470198536514745785,2936280719031423220,4363062516387077979,10703816862054009236,12012991419036779721,7722313382123065786,15616379827178456171,16451046618033916740,5497783865408460737,5497922401637993355,3737721751239367563,18108124865182153146,1051521147993672841,14155903374983850859,7740346613201929412,13600814476802366649,13352343952789648188,2146893432718335164,9454945372469669708,5583486931962599817,982502474028669915,7749183060316430861,8959698109658208619,627804336471132089,11139279906893336106,15467006857610624062,13375613221254880613,11194641677217931199,13356511404838633051,1665753424454168223,8966268515781286809,17705256091305876297,14662731698372568893,6601006552028814939,17302683663687580686,142101643047959297,885434171620843405,17902899007428819341,13596864972586260285,84347601931427]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w100,w2,w13,w26,w42,w70,w91],[w69,w100,w2,w13,w42,w70,w91],[w100,w2,w1,w13,w70,w211,w91],[w46,w100,w2,w1,w13,w70,w91],[w100,w2,w148,w1,w13,w42,w91],[w100,w2,w87,w1,w13,w42,w70],[w241,w100,w2,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 470 [2323281878581818444,17497288793005984580,439859357148038973,2182473479291515968,2512837400915297292,4955158831600176704,7262929740416044212,593900068616958943,2179960338567808524,9712941394725403831,15077471608447386820,5057276416828137697,3102488811337344155,14287157740764836907,14662133921575496884,1020728358776801227,10092050709380815756,1368173150371069434,13103851667793507050,4268021189995609587,10114421059052395979,13166954239961250411,4254559191828770998,14101961895405641486,14660261132831732668,14703738992271427531,13601916282822417243,7407237817580245219,14754035100043279530,4463547410294355388,13898795600569634608,18144153662200853948,2202861512343227529,13900004887535610236,9842403626740318700,11854564405629471914,14671805557085030524,16126206835391509721,993972865639699459,1084255679723388089,2147033451886082254,6358516110596714443,11009909798366249951,10114464413688658328,868154025425029981,12804889719979355339,14757186552630459589,14141844618169076116,12978401590816570263,14703732778935563342,3313745065225021696,14141799932004264258,80492792310972618,11527901717628]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w255,w100,w2,w1,w13,w42,w70],[w154,w100,w2,w1,w13,w26,w42],[w154,w100,w2,w13,w26,w42],[w69,w154,w100,w2,w1,w13,w42],[w69,w154,w100,w2,w13,w42],[w154,w100,w2,w277,w1,w13,w42],[w46,w154,w100,w2,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 460 [13597714814772754827,10705274080455997116,10035384174819849913,940719361200184653,4937035257564279268,10028262014409468718,13903540103244067508,17779102383716518195,17569350344024208576,17554800393993571885,16072675326952693821,16378117282401743395,5298553094880052032,4464055916394576201,4044194933839553432,16126466942042365752,4957404005767556227,12746465963978468235,17502129669229783874,3310958326615852224,16734797749521609647,16131192374740065308,4484516364005790499,2512777971989693236,16081854557934788166,18289613502094111123,7740428516178278717,16089125698837941641,13311737441963685011,9575826172599777458,16347870032211167283,9431895782614578061,4144401514595873588,4465352296125443971,8736405915000764505,4701626273650720243,1029270612850423988,12744980366998287403,4465371265777208900,4485079313958842178,4317859342376381940,13347608521230531564,14448610528422444230,994236530055226307,4380942993421487261,4366402428149208009,14107564174149972216,2250898475205999267,13603470999753997448,2071951720859287782,14525174254897250717,17022705252865882787,4340127798749031483,14109138420266245948,8139991605294428410,11802470159617035836]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w155,w154,w100,w2,w1,w13,w42],[w173,w2,w4,w1,w13,w26,w42,w91],[w173,w2,w4,w1,w13,w42,w91],[w103,w2,w4,w1,w13,w26,w42,w91],[w103,w2,w4,w1,w13,w42,w91],[w35,w100,w4,w1,w13,w26,w42,w91],[w35,w100,w4,w1,w13,w42,w91],[w108,w100,w2,w1,w13,w26,w42,w91],[w69,w100,w2,w4,w26,w42,w91],[w100,w2,w4,w13,w26,w42,w211,w91],[w145,w100,w2,w4,w13,w26,w42,w91],[w100,w2,w4,w87,w1,w13,w26,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 456 [13897204186592230601,3403819781365942748,13745236376852561089,14106033468215574210,3679755301060419059,8138905894552205884,1097976968105704947,4340504866939192119,4183335615048877023,949264653076705715,5579263113994152961,14828605112294645532,3214582556842322873,3214460150157384718,15690735413610322955,15115442480260696513,13963931636389697238,8194502763406747601,1129295870689750060,11042252349288889842,10655421326967299868,13676799667940079051,1021206049446408411,2355577024450578189,2160422000672842253,134840866216742173,17726694920133426678,963803262687868733,4463171740383321101,16418222021053189577,7196506967789363120,17422038681220151002,16071726359296080189,14526858738529718691,4268282128041392585,11284988356244298908,15182392911477333995,5105063742716394998,17420425302361588845,15623851182265281085,13067111216772661208,7825353951432720055,14672327222212711391,5565404869616182239,9765873539060041596,7364379805568491294,10052517817270972899,16236107708100844683,12910576850055675376,1024673617700569778,9502371134784190507,1135307955180200393,1119775581301628673,4956338792267660797,4465534096964174813,3155402623117293482,8628284579478610911,12839183296886342623,1033730301860306909,5679782259226400252,3616332687939075087,2364161528]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w100,w2,w4,w87,w13,w26,w42],[w155,w100,w2,w4,w1,w26,w42,w91],[w100,w2,w4,w1,w13,w77,w26,w91],[w100,w2,w4,w1,w13,w77,w91],[w146,w100,w2,w4,w1,w13,w26,w91],[w146,w100,w2,w4,w1,w13,w91],[w100,w2,w4,w1,w13,w106,w26,w42],[w100,w2,w4,w1,w13,w106,w42],[w131,w100,w2,w4,w1,w13,w26,w42],[w173,w100,w2,w4,w13,w26,w42,w91],[w173,w2,w4,w13,w26,w42,w91],[w103,w100,w2,w4,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 453 [12746642428014026547,951297726435241458,4463315042786398437,16369367126065880324,11310561736697017072,3697353998420997935,16090581081489132559,15986949860947458675,18280590133021242243,11978235737806678845,4467203580517463747,13131918235961524681,12889076781935133663,1060020328347269565,7679727348127937503,14727860539052580111,4463572472948211196,14817112926949084955,14757929703218961211,4464911117446395324,4255122699895989952,4268229502075341627,4466660146204096141,17360471919846803062,4464109251740295072,16085515806802841578,13740857471402710707,18234983327854844106,4372260623228734013,134874058894181343,16873335035282700494,16302164981966346897,1062480167721299104,14604523689207317738,10095975509690065859,4463320029639531483,2374838576076794915,2518387734696846303,5828734583536082780,13113179953350655246,2106907490971599839,4466220272183004107,5551825899131566909,15338338517455287117,4091735062272490675,4466959547574136637,17932493547867535995,18312444481707104573,6501853293359914432,2119141395871876124,14974714072911688415,2611515092392164849,16107999402701746191,3209812133028149939,3183197273079933724,12329646175245939679,13839313289849028081,17429425405655118561,14029660291315145728,1085634876490023748,1220978748372152770,17887733343479787791,1029087]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w103,w2,w4,w13,w26,w42,w91],[w35,w100,w4,w13,w26,w42,w91],[w108,w100,w2,w13,w26,w42,w91],[w155,w100,w2,w4,w26,w42,w91],[w100,w2,w4,w13,w77,w26,w91],[w146,w100,w2,w4,w13,w26,w42,w91],[w146,w100,w2,w4,w13,w26,w91],[w100,w2,w4,w13,w106,w26,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 434 [1220960077394949459,14894181049160112923,76311171773417329,15182534503161728784,16267584453961183697,428371663181528562,2112438161259847196,7362025508595506973,2026886682378056477,4464564503868018411,3110637408390209515,4907833966869814812,2017878447523880732,12885378258690105182,1102271688427707201,16952051149094792770,16112503243724786500,11188135504485206307,17590009063440864223,2039202938678936365,15051246355540460747,16081897287688713741,10030470622163657411,10055166815644004367,1923319547141286684,17358592785480069126,3918626192724551257,2175733151567835971,3313458223395856838,13122374107411758092,7188835038170842734,7444237298709938182,2169660117868747806,13961411909655839247,14114019281157080673,5506844557008166676,1225237581652636100,8349519718240948976,10115590473459245310,4463365731990494492,8356925948977803660,17423234946511324127,3310442718230396685,13883210133757783131,5893717396986850993,13766925474001215941,1098346565313371676,16083266985210540482,5959175670933288626,16139561794457578254,16096979096292293411,14029588111480182083,1287938172789109185,868099896966759223,3682854812658912540,13898616225848738588,8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w131,w100,w2,w4,w13,w26,w42],[w2,w158,w4,w1,w13,w42,w91],[w278,w2,w4,w1,w13,w42,w91],[w90,w100,w4,w1,w13,w42,w91],[w406,w100,w2,w4,w1,w13,w42],[w69,w100,w2,w4,w13,w42,w211,w91],[w69,w100,w2,w4,w87,w13,w42],[w69,w100,w2,w158,w4,w13,w42,w91],[w69,w2,w158,w4,w13,w42,w91],[w69,w278,w100,w2,w4,w13,w42,w91],[w69,w278,w2,w4,w13,w42,w91],[w69,w90,w100,w4,w13,w42,w91],[w69,w100,w2,w4,w13,w42,w325,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 503 [1129606546836882096,14114242955686763852,17572814831644122684,882140051020177469,14114059191872155088,13903516278600961633,14832150052825425629,16072536235015786421,13532116062631417138,14034638462876441787,13812769520616654162,14666195975725155791,4463604179984827112,13532151986080770268,3208069002782689294,13384947252375344398,9861124965184159920,15125370266059312312,18098710833697545331,6655339157386148091,13220488747427810204,13295385547332413902,5277647311513367692,15623254187377029576,9910448037766822792,10138511654392443801,3524290171507038269,9856282507262893699,16093028594243566476,17603668429250625475,10215253628912131970,12935962953916120110,3121759988904836541,10139366236364545843,4940124569297717291,1119304982559667016,3414565020159168767,17363726485953458870,9825233645595062520,16096760039736029875,1953378182560973523,3652438001553058955,8714730161599984307,17927683754690563144,17899906326165701181,16266079056745785584,1081644474377669504,10140119474860133919,10140078093637202655,1046954769956678414,4092488808646565660,9779492636048197219,7513094697459837931,16106077936616680235,15266922875527858067,4465270512125079829,657388056391396237]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w131,w69,w100,w2,w4,w13,w42],[w2,w4,w1,w407,w13,w42,w91],[w408,w2,w4,w1,w13,w42,w91],[w316,w100,w4,w1,w13,w42,w91],[w219,w100,w2,w4,w1,w13,w42],[w317,w2,w4,w1,w13,w42,w91],[w180,w2,w4,w1,w13,w42,w91],[w147,w100,w4,w1,w13,w42,w91],[w409,w100,w2,w4,w1,w13,w42,w91],[w100,w2,w4,w1,w13,w42,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 466 [2282528051443729072,14492408861011025737,9435945644755907009,7149007463105378591,4265865642999229942,4322150502046092347,14829153712576449566,14703755584200228300,7362409280083141928,14965659134048668460,4288473642129405381,5970889974965062620,12745921467215391781,13899160415930200243,7389493172965787276,11041431067730601608,6655209996784761659,821475700341721915,14729247136080935836,4465385262357035980,1079468884712917129,12220689975904779019,14644539661324420714,4254559749949257676,16072849438988291131,13604466882260482354,14828905932254503139,8120192287371226035,11244971547072195372,16878432203295034123,15978423892553102275,15914777494913665699,8120192286819302587,11676438610104281900,12398040019440218290,1054268781827965898,12258794053820473148,11106129305343364827,6655387587226876585,11312010840118644426,16878432177270407722,4464126897573871088,15842410770891792282,11311823917755968140,148265579730254187,6170998960057752636,3437085705286335996,12659876735819639547,4366590186797857755,13098088207011692025,697309]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w2,w159,w4,w1,w13,w42,w91],[w319,w2,w4,w1,w13,w42,w91],[w138,w100,w4,w1,w13,w42,w91],[w100,w2,w4,w1,w13,w214,w42,w91],[w100,w2,w4,w1,w214,w42,w91],[w100,w2,w4,w1,w410,w13,w42],[w152,w100,w4,w87,w1,w13,w42],[w170,w100,w2,w87,w1,w13,w42],[w100,w2,w4,w87,w1,w13,w73,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 468 [3364116035240917852,12748181112936338168,15905512378513284269,805277828681258251,6700225538221462058,14106938952245032394,15820260971038522867,12518559038894628827,5818032561346788572,16330248828671410357,2209517332230879680,16085798346232679131,11945166954969992355,13813454574777377372,17051230510238293167,13158656360188512236,12951582729444270755,4464126910460083363,16999697447693027546,14560964611538860720,2034666860278841273,6646659647780391992,17072197180999904698,16330241278604966023,1366928997276911808,14604524788487418090,12277309304778407075,14609411099674070456,15398860161146596792,6131006290228858056,270128840016114609,809305513934237798,4322203552937950011,11296396486364298189,14249639621029173721,14297256927123715685,3524256407590056421,12431017155338623683,15125512237900893757,15267110577738648756,18003292104906426506,3344917175517374578,13166428029536041672,15195015235184986502,10996961369300584588,13891504359066889624,14789249733951936704,10105018202763154399,4399731907199214559,18365349286061544956,9496802457625550784,634959028760879859]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w100,w2,w4,w87,w1,w73,w42],[w100,w2,w4,w1,w13,w73,w42],[w100,w2,w4,w1,w73,w42],[w301,w100,w2,w4,w87,w1,w42],[w155,w100,w2,w4,w87,w1,w13,w42],[w379,w100,w4,w1,w13,w42,w91],[w182,w100,w4,w1,w13,w42,w91],[w100,w2,w4,w1,w187,w13,w42,w91],[w100,w2,w4,w1,w13,w279,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 474 [9817268811224107827,4412960874649483325,10293237663820665057,14902661714130162655,15942164237933645528,2177645145149985256,4465473177711839432,16123159013607312414,4462836278507730898,4463315592542335667,15052086571332947860,18428644891995402750,17743602817757608945,17564306294120215519,9502537574818748864,6655256072117010677,17646193199859076236,9287454247031037501,16108267064265990091,5705489246193579730,4435550800514899773,16108271756088958860,1117153013204224579,15700638956300135820,10155038812844978686,4464431195714812141,14667304861238025991,9692836889417671647,10124991567065037839,4466414004834191500,17167156509756132558,9419501951196824803,15604641616316512299,13295383563839802899,15125418807815358594,4578129525707688836,3417049035112895446,17437089121048977281,16115255915908485933,13162501782248366259,17051699982683120111,3110687901879172332,10116839842917893066,4254510061477062363,4266030330126482329,4464928483192822876,3110592318278428177,14703755584199536588,17742843263049350204,12950065423325735997,11266717894452890979,7754348683373317461,11598391717574677241,4096887937877970227,10163493012966734606,10176793531326860091,16085516446749948723,11295930413156122162,15242489075061266905,230951150508]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w100,w2,w4,w280,w1,w13,w42],[w100,w2,w4,w1,w13,w181,w42],[w100,w2,w4,w1,w181,w42],[w69,w39,w2,w271,w42,w91],[w69,w2,w1,w271,w42,w91],[w69,w2,w271,w42,w91],[w2,w277,w1,w13,w271,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 347 [1090220720658827995,18126912612903554986,14531694526305316234,17572850736294435475,4337997850347330689,7650255893720674586,13815371521483223530,4195729996803406767,17848855153681353114,14097175091380519825,1054909530092887093,14789005404115366205,4513678758673967718,1022856567547812367,6045152212813132010,10034271433913994891,1029935514193382158,2180271214050731192,3404143957412773403,13514048264236371595,4892237150704184907,16220633366923050059,12819706006270674049,5440599798963704036,9345280504845416462,13024045858849429531,5441669185798715582,14128183654529384888,13529290129819781185,3428560384415243137,11185600055627955344,12746517048389316834,12804213887502431416,16481403014972459812,5425445727080398528,13672279943653470760,2189958697]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w2,w87,w13,w271,w42,w91],[w144,w2,w13,w271,w42,w91],[w155,w2,w1,w271,w42,w91],[w411,w2,w1,w13,w91],[w2,w1,w13,w412,w42,w91],[w281,w2,w1,w13,w42,w91],[w2,w1,w13,w271,w256,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 416 [2021566804562586699,4679547063793224780,12736399406943952652,14177547950250639556,1492038055084737712,886098942188355915,1115780535673424913,873153797877647308,8996797928363031564,14448894495876519873,7731638793341554352,15820511994954124364,13961405980501590248,1142748291221545156,14177586442133815492,13972352705382694320,13889318806840258756,13384055736392271815,11217141879633331150,10028315372253029553,4330976085850044850,4818607184295967996,13554494415805619753,13968789532352351164,13960509806069096897,13423559643331567147,13933314682368180705,2016273544371102128,16263703077652331291,15817118764511639220,13482400179450068187,8957127199096027931,15784006303718981147,935428982337928316,13900305033985842252,1948946129146138032,3310625395396397070,13957918017352217764,10366650515702186176,13960509823959989500,14822691908409082299,11075393484809418695,7718214396054976987,15824325120929590171,10077801487100748507,12805923702038482075,3006629620712068573,11191802104896286]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_70 : List (List Nat) := [[w2,w1,w13,w413,w42,w91],[w396,w2,w87,w13,w42,w91],[w396,w144,w2,w13,w42,w91],[w2,w1,w13,w26,w42,w128,w91],[w2,w13,w26,w42,w128,w91],[w69,w2,w13,w42,w128,w91],[w2,w277,w1,w13,w128,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 384 [12819811004613375977,13243033379677080708,5439305235957270708,899624247039327307,2362069524653650402,12962681211947023454,13020122803200111800,16234364003729427220,12737504322301253569,8938570471039289060,14175014632896839982,14394830247305461991,16738787483499087031,5444203079215136960,15785639288576429070,4710339540615372412,18272216253634097661,16262802482884948665,10022956319057712304,13024358497142905009,4464685542217031188,10027459782427939407,5425708887205239586,13969960070811087839,1268695493852918194,4711855012029602484,13380671316345885708,1949683824021123514,17994900533598543787,1264292805485887293,15042243520827988875,18064390115003840719,1491056149895683901,12793401718721981198,4735747536336918708,7196518082301268404,1950369876427884610,16216982506480712369,13021232198235143666,9359224462319412405,2645219048599758298,5430016633147880011,15409099255967769134,123525]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_71 : List (List Nat) := [[w2,w87,w13,w42,w128,w91],[w144,w2,w1,w13,w42,w128,w91],[w144,w2,w13,w42,w128,w91],[w414,w2,w1,w13,w42,w91],[w255,w2,w1,w13,w42,w128,w91],[w2,w1,w13,w42,w133,w91],[w2,w1,w13,w331,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 427 [4331886762068218187,15409004315197956364,13687529773699503285,1491055503882259988,14256080650240089358,1711785745376134615,8973879452907961358,9287009234763389820,7716551184826611803,18235586301029075787,1635190483163852993,14175010646786486635,17239205227904310295,18392129186087632145,6739022615158492413,4679452087239382705,15066183222428747023,15407119808403588565,15548613743277595925,8961344980321888197,10023534730473550204,3148784896411016107,18204019921302449067,11950895476921115066,13915596984349862683,13101450574713066961,5407711106185439921,13242769527345823937,2476186728550216229,12348179870354447197,15620129230584928427,12805917060424708325,11627552068829570513,6709847206803516079,14079342454837206970,17572868990674786247,15470179363868368665,17714845189737900821,14258030170440134461,13484340569137726935,18129798570950441762,16941217209291760274,1953413365855152923,1953255241530690379,13478293709561049570,13898588808252862990,16263872760483209655,10672283842]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_72 : List (List Nat) := [[w2,w1,w331,w42,w91],[w2,w1,w13,w42,w415,w91],[w332,w2,w1,w13,w26,w42,w91],[w332,w2,w13,w26,w42,w91],[w332,w69,w2,w13,w42,w91],[w332,w46,w2,w1,w13,w91],[w332,w2,w87,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 345 [13741803977805735401,351081888745436350,16292653481268131777,10555344752687432113,11509405942087324254,12817837746165402398,14174155982715209140,13957185326457074871,13958838535067908039,16983680871334428199,13022634293785179312,5410153259566677681,1482973187237233848,12775387348562816587,5425576103166391482,5617589757866483227,9333648416084988464,1957741111801486155,3322332623041940251,5411949389022960539,1242502789055843355,12806748471321474020,12759829002673068929,1851191414235384250,3107003648191434984,5470496058015173419,5411987871255277886,12818403510951458958,13780435563559393249,11556482227884111330,12779827839648272731,12760885462298596785,13429075090774536676,13094467397071242724,12771728126668488932,8943607964961392612,351012551487552589,877775446073795765,89724]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_73 : List (List Nat) := [[w332,w144,w2,w13,w42,w91],[w2,w1,w13,w327,w42,w91],[w2,w1,w327,w42,w91],[w170,w2,w1,w13,w26,w42,w91],[w170,w2,w13,w26,w42,w91],[w69,w170,w2,w13,w42,w91],[w255,w170,w2,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 322 [14394832377609747580,5413412448638583991,16752347711123828348,16481025184650592453,6727552389061140672,16825021997067869820,13021007263517220795,12805058371640013236,13020383395978523070,13279844588301955510,1016542540932718827,16288444647102067212,16999763950547656337,9563328602026273611,16288424172137095602,12805058397459362481,13279790478804444350,5423623215739352132,5410143988517378862,9807452081353149260,2455130634753678107,13020664862427802497,16263833821251940786,13970646233018315970,5638808979363717552,17874254466121403979,13913594932764744640,5484188922600803275,16480558574661067953,16479432666184462772,13271627700721594801,2168449908344754657,7731568183058120219,7718636828279684110,12818385951405251342,14825208125255991777,123323]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_74 : List (List Nat) := [[w39,w2,w142,w87,w13,w42],[w416,w2,w142,w1,w13,w42,w91],[w2,w1,w13,w417,w42,w91],[w2,w1,w13,w418,w91],[w2,w142,w1,w13,w26,w42,w91],[w2,w142,w13,w26,w42,w91],[w69,w2,w142,w13,w42,w91],[w46,w2,w142,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 431 [5407780039912267339,12819431295266631982,8952710886152258020,16480860994444987422,13296525716410342935,1021681261355254198,13365609024580475805,14105528848095889565,1965900937042857623,18121496420199177028,9279696849945343195,13243036772976804280,1980471329933476333,8942878357559385051,1980664079469494814,14603951626633657115,9804556368013943456,16699877513825337826,13890505637121170977,10055214842468388346,13026675702765422668,1736255902899943608,9286906786671027384,13027230230173964476,18269041057231242436,15145555795254117599,7740428530955030495,4903323967007965384,14938392548856674495,14448027319178411083,13262059163867001056,13297647286474014920,13554634263681204449,17638378197596701919,5619308990214111565,14178672021278096673,13279783499482841312,5407713232875210932,9418302577722463409,9516612826093957812,9331934245462688964,13956966468408578433,18236413567059673531,17014248539528475033,12815877510458841890,15847300927947935974,16306161863395238653,308400]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_75 : List (List Nat) := [[w2,w142,w87,w1,w13,w42],[w155,w2,w142,w1,w13,w42,w91],[w39,w35,w2,w1,w13,w42,w91],[w69,w39,w2,w26,w42,w91],[w39,w2,w277,w13,w26,w42,w91],[w39,w2,w87,w13,w26,w42,w91],[w155,w39,w2,w1,w26,w42,w91],[w39,w2,w1,w13,w77,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 432 [12442333469651486664,18196931226113270028,7745201927860240764,1361417517467061006,13671742760328171083,15835987513785247693,15810849505721590975,15847300867949538091,14610290383181823195,16292635579264290299,10028262634222894512,6071101562765913019,6165513601377623876,10037199257381800793,16509469917613597275,18290601625965760065,16767152877448020301,5408413383834920112,5416473878727012654,16479035297263995691,1721861907118417285,13022357027940513310,12775397903153279412,3430418017233371364,1030087962347027024,5441673006644808587,2473136456915163573,5443474322811093336,5410313313060604811,14175858606193113118,7196731679984974528,13021239195451755398,5428267677570611384,6202827868286648597,12326649395720586517,12798011105974407105,3136910570195920052,2288983926326070059,1207775639539434207,4254808448531889404,10041773429859113787,4464669612352166843,5616370473332224335,6562126861006738864,2186697397535027733,1564352481395588187,7740380807802713521,363944781]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_76 : List (List Nat) := [[w39,w2,w1,w13,w77,w91],[w39,w2,w1,w13,w106,w42,w91],[w39,w2,w1,w13,w26,w256,w42,w91],[w39,w35,w2,w13,w26,w42,w91],[w155,w39,w2,w26,w42,w91],[w39,w2,w13,w77,w26,w42,w91],[w39,w2,w13,w77,w26,w91],[w146,w39,w2,w13,w26,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 500 [13931241121563000001,1504199370464763579,15421696308314169111,11226398943881461023,16094682871424154828,6593021763381938019,6565779954399034414,5736272007963980187,2126066216891432901,7749405810178675912,15009920213700005003,6109218221725680984,5506648182529485656,1032662306594850187,13900443291808713579,5497854480176260528,14465497455471447037,3137684190730606000,4675497872981707659,6774785224489170206,5239010942406855493,5497916845852793269,16087391596465742877,5557320229196155491,6563116440876863717,10348052703878032155,14607901802499847240,13454674906892527803,1274774555060808513,13959975502734891947,12983113654784249339,13131921177074478585,13529125631574098116,11221872627297602249,13382645002509115660,13590554950311195832,4633634176542957467,11169764560492018843,11222051748834444020,1491056014618499979,1503954454720395701,5497939730913517820,1504021685292831967,14275773912087042910,11235281416073510251,4633636458461134235,14976444444828087707,15121820477813555163,6462717269487880178,12815768841948744750,9173872981395093497,3269887889804991323,5847044075942534085,1923347863884145887,2002608408487513025,13960063462224018603,12374796438049939819,1504127628133620405,17702396820533791410,12402304510387921229,13595067634213524765,124348]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_77 : List (List Nat) := [[w39,w2,w13,w106,w26,w42,w91],[w39,w2,w13,w106,w42,w91],[w282,w39,w2,w13,w42,w91],[w39,w2,w13,w26,w256,w42,w91],[w39,w90,w2,w1,w13,w42,w91],[w69,w39,w90,w2,w13,w42,w91],[w406,w39,w2,w13,w42,w91],[w39,w2,w13,w355,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 476 [5443474314220145693,905010173885238411,9673163280475283246,16091912715112499908,10070324472708124259,1117115636884224184,1034052313432198284,16540689137250735327,904925415918687425,14432924652945064136,14450939085612959920,14177551855911731392,16772483447809949888,14177543578309677249,5497637633371984064,9567910930181540876,13899600750633094220,6108381725228844224,5479896443292375102,14450939068634631180,13889317615363195072,14178669465666967748,5513748176022062272,13381989741008831688,3624827859957499081,11172511546517199691,1278067094239948847,13310873266024061835,6465068674511910089,5497782493955970591,16073274206313562337,13020668191619464123,1492014137058845874,5447465165244615499,13284249302434385547,9301130481448486582,5410147742211065012,4748118142493177931,17634046974490907871,13022357028104888304,5425688856386384564,10039802624821474481,13006699499572986337,17349243168238716084,16478886423659695040,16234364003723135762,16483704086664596865,12738514579417153041,9821027436136713348,13025731205855791979,1783962340732718212,9568043404157028545,5497915225694868677,5483148263892195340,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_78 : List (List Nat) := [[w69,w39,w2,w13,w256,w42,w91],[w316,w39,w2,w1,w13,w42,w91],[w39,w2,w1,w13,w419,w42,w91],[w152,w39,w2,w1,w13,w42,w91],[w39,w2,w1,w13,w73,w42,w91],[w39,w2,w1,w73,w42,w91],[w144,w39,w2,w87,w13,w42],[w255,w39,w2,w87,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_78 : LevelN true stop_T 7 stop_d_7_78 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 451 [16234092069565175473,11174751265369429633,11205485060460651743,11208223119375598324,15256983103396430156,11107483873891823851,2474938881501439161,4272573868229225349,5425611252713610043,13092016052773823672,13279791096934644869,13311431833334166451,5425457370568046777,13401755640149621960,13382642067199183641,6583001191939787560,2388413826441763739,16995114637821963141,11152800215482152112,13312587484496311481,12814066312742810149,14175162612991050212,13459149438467499194,13046666078234299156,13021789869086655204,5425457340838492342,14974399237294376120,10332347847488458224,14177864598296469067,13166467886722889392,13025730958290372788,6628206294761950084,7740374608115016927,16108896419715526933,16481026512925275940,5617313353430679792,8349535041528593538,13899441122822528640,9287743006491862192,16725833712253013579,1039068059340062225,12818566036798199893,5409637614715449830,16479199957410974798,12737551696407305751,6128366980143876952,5650756525949152076,13329806670109919244,14181199402727159478,17376325684352]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_79 : List (List Nat) := [[w39,w2,w87,w13,w73,w42,w91],[w39,w2,w87,w73,w42,w91],[w39,w2,w13,w73,w42,w91],[w39,w2,w73,w42,w91],[w301,w39,w2,w87,w42,w91],[w155,w39,w2,w87,w13,w42,w91],[w255,w39,w2,w87,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_79 : LevelN true stop_T 7 stop_d_7_79 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 395 [5434453091108535883,14175865711216380779,17126252877900860096,13025730381425719373,9358844288373443348,1039073801819130926,16478953603706475853,4680564598188491001,12819581559546686636,12758217330315543732,12961726064691872948,12745403225797341380,12737500005204800702,13615471378562335928,13890447376445542596,5616205106103730416,1226436999778217378,886166889392292879,17348394682539723532,5513752072757752397,13889315454186741516,5409188263553451204,17634987056762762255,16090199550845506125,18313007745915884804,1248305516986556224,13905007283685638385,5553868463232311117,14174148644169403784,14173044359548691632,5513748180803581104,10037199255942925388,14184120127258184523,14173920408859346116,15763923268311244570,1246108739728964302,15977294725308592460,3311237661626126020,1955933381316886821,1207226044085230382,14393751544845687566,886224809221211344,15788970211181643020,13972049265942840513,14823533030777340103,14179668422261000136,14179809641508421824,14185702999464903888,13483444]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_80 : List (List Nat) := [[w39,w2,w13,w143,w42,w91],[w155,w144,w39,w2,w13,w42,w91],[w200,w2,w1,w13,w42,w91],[w420,w39,w2,w1,w13,w42,w91],[w2,w1,w13,w42,w335,w91],[w314,w2,w1,w13,w42,w91],[w378,w2,w277,w1,w13,w91],[w378,w144,w2,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_80 : LevelN true stop_T 7 stop_d_7_80 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 422 [9568054298278150632,17908195480046357580,886229207286873917,5971525186602786574,16538560095973853379,3696875596979160256,13280073301262387276,13818369153881099396,18193500002318503421,13669763108164279581,17352314065710921405,15785676186640462669,5971594288618478604,14605716414679797172,6605615285912457139,18064706851746012251,15258665767124292429,4463597312429634511,12802514499204234295,15121718991491310010,13672279421330083327,16130587349580692913,14525722588035266100,12746802908460570044,13095827481551942589,13671162364282387893,1564365033636214205,2577483114716396860,6772072839026335006,17380039673098566780,6583660199659913805,2726322402459999196,6736395885458906398,13025755798878468898,13026604424180511951,14462950348269599668,13295946513416065556,4464414893108488372,5421924161217657927,5497570767347061937,2323331276324167307,7052670532508516510,12961583538332935642,2094757152309510631,8897823598332417201,14463248410425148881,8863307328209335492,12788841617104630139,384056374572999]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_81 : List (List Nat) := [[w2,w421,w1,w13,w42,w91],[w2,w1,w13,w42,w422,w91],[w2,w423,w1,w13,w42,w91],[w2,w1,w13,w42,w315,w91],[w378,w2,w1,w13,w256,w91],[w424,w2,w1,w13,w42,w91],[w2,w1,w13,w425,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_81 : LevelN true stop_T 7 stop_d_7_81 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 291 [2173309982061755289,13022638485673849321,13021234931605316789,2428036457619842233,10555344784258243358,11509405942087324254,16292839808698096414,14391187427626891185,14393981468729132983,13958845204849476023,12837445739868989879,13813864692515647723,9359076558218437812,3148618571792426458,12961991446443111099,11609754172708258532,16121300200125414060,15548613339979316133,12780453857729612709,13308667265004869076,12835796284463429304,2172916477201199659,14395150380463859361,421024722054537383,13813876739898663550,13020552093704317108,16767434382454864820,7947514734658199057,13460029063636618108,16302620664177500648,135739706001450945]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_82 : List (List Nat) := [[w2,w426,w1,w13,w42,w91],[w35,w2,w1,w13,w26,w42,w70,w91],[w35,w2,w1,w13,w42,w70,w91],[w69,w2,w26,w42,w70,w91],[w2,w13,w26,w70,w211,w91],[w2,w148,w1,w13,w26,w42,w91],[w2,w148,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_82 : LevelN true stop_T 7 stop_d_7_82 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 457 [16311650518568663961,5434520161094418065,12746515931616922475,5412799968803337400,2648600098411531310,1195577588828568350,10181444546155813659,5203028669055164203,5247943681429696180,7545635540097207113,13494386137687526155,5578670818295749902,10172297518636109124,11597583164247240932,8897833517323449444,8863100059568175031,13022073994893526907,8896781575596916407,4815600680271591371,3106212136228055536,5209741589188672283,3809899053496618480,13598773795533992381,12807313413320540392,2236810612619850167,11198121006792637792,8349509543116726187,12716945993186593640,12360975301638556345,2277602925146321067,13453863673436550576,13843795911502248632,10064290730972331192,13598545110000775547,12876549227992062647,1142821363760766788,12805058315433742231,16768222689359083956,1966695616646263984,13279878439465208651,1962740341799603076,9633798998745266305,5447995748381129852,17419573573388540715,17373121220336452429,13021178207749298477,16266643089886132660,12793402229190759601,5472803700999828665,1951132722380086030,16841241077944654619,5618717861785571856,4758796654053396]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_83 : List (List Nat) := [[w2,w87,w13,w26,w42,w70,w91],[w144,w2,w13,w26,w42,w70,w91],[w155,w2,w1,w26,w42,w70,w91],[w241,w2,w1,w26,w42,w70,w91],[w241,w2,w1,w26,w42,w91],[w2,w1,w13,w77,w26,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_83 : LevelN true stop_T 7 stop_d_7_83 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 452 [18140231547101246587,8284285579629262125,13902831645946967007,1706948352279280507,1989319222475062187,5510096400317881163,12810402036905480385,17357211948219419532,2237844584983643213,141789382956685168,10052259479213034308,9253643151246912270,13262568243715382449,16072535565135231420,14636078438527400018,16090248815650241309,17906818653123032388,8920358735206019329,16485064407671381884,8872662178844163249,3103263147520420018,1011814651405230379,1207275525594913553,6727561670958597343,13194169501899393931,12734802864437846455,1475848600141621425,10059664161630695860,13236215075923538059,13238807982187329969,12806462870908614588,13310326892968131515,4734439667431885592,11176557597649763099,13482452902376840091,12804209536751311771,14265065768713040104,354463532759972932,4737920046219219679,12356658087844164811,14631204584297364224,14693841417870946332,2067375502493797244,7616631761044636134,626013769423716382,12690895926257561739,15768022447527316985,16145414253452132858,14533152283035613616,5616272346439195396,143232105300581220,138731419]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_84 : List (List Nat) := [[w2,w1,w13,w77,w70,w91],[w146,w2,w1,w13,w26,w70,w91],[w2,w1,w13,w149,w26,w42,w91],[w2,w1,w13,w149,w42,w91],[w151,w2,w1,w13,w26,w42,w91],[w2,w1,w13,w106,w26,w42,w70,w91],[w2,w1,w13,w106,w42,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_84 : LevelN true stop_T 7 stop_d_7_84 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 453 [12732716150121569851,4468102662825685221,10019958912767953675,17423606391991377499,15411330159893154561,7713271272457309708,1820825539553487627,10020988892880363278,39277929226090672,141319458757587211,2281412819110722225,1009053711430193568,1085837062063841041,7061276614265413394,1306374041225928619,8006631439457934732,17488247834162503498,9884831346336975984,12807451050302446459,13824277213659326900,13890302875530887673,8884330254581826032,13380673677580508027,13382650508522667196,17391595111129676216,13782386344889020673,14757306194200755388,18112170501358754683,14725587837382253403,6565011837016546078,12690895654282484667,13093578988980777701,13599940368680674745,14246501632441957553,14653405890920834493,5411949124882468443,5470495977755057691,13596843481067363099,1951347903036896327,8897720999992851227,14662536741374114481,140100532325546779,14397076868692200945,8902345200736345271,2237176396242755467,12688536527358703536,13782386554000241081,4681928975305727164,15497413856229837708,13308357586055122100,10141183633499141318,13024626505774053579,14179450075502589628,2652814555921566900,13500485038026476814,5497992778224483275,57362953133575371]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_85 : List (List Nat) := [[w282,w2,w1,w13,w42,w70,w91],[w2,w1,w13,w26,w42,w209,w91],[w339,w2,w1,w13,w26,w42,w91],[w35,w2,w13,w26,w42,w70,w91],[w21,w2,w13,w26,w42,w70,w91],[w155,w2,w26,w42,w70,w91],[w241,w2,w26,w42,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_85 : LevelN true stop_T 7 stop_d_7_85 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 464 [5551680826947508621,16986651665018179810,10106355417429161168,14684844332072946635,921985274048384140,9803433751157099723,17993119609658220108,16112638185062743325,13598533002403690898,13022647303439180220,14752860872610986428,12738908423613887684,13094700293074762161,13094697168424722213,13167599211460212677,5483331320576261302,12804209703267709260,1953178287957205428,13482575637241338859,12761852577978834715,10706254471425932465,1980206676709164052,14662397103396977422,2002837057010629403,1338780706989727515,15330758268776307490,13238243209369924674,770473212315198536,13203984234497055556,15122839356858911820,17488650717177762884,5052554124365977405,16097358163137784606,5212036281030559572,12766865250096174125,11187734092152047130,2180538549790329901,3117250364914871798,7218684293002707668,297508196806044973,14627795543664756270,13381327118817059040,16160675670177985201,11217089102285048497,12682392405379432975,12329618947733917194,12682666204748428315,4736856491064603057,13380673996019810334,1268609801401352929,12738909703546974379,14631263906881916092,122082834268139953]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_86 : List (List Nat) := [[w241,w2,w26,w42,w91],[w2,w13,w77,w26,w70,w91],[w146,w2,w13,w26,w70,w91],[w2,w13,w149,w26,w42,w91],[w151,w2,w13,w26,w42,w91],[w2,w13,w106,w26,w42,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_86 : LevelN true stop_T 7 stop_d_7_86 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 407 [1989214359147725236,12806461528864829675,5499703307193463225,16934673975364627958,1058557906396097451,3316371206868831403,10018451496790844934,13033632061148138240,12685147977211186873,6115640470296379401,3358328168944564665,12370010173360198879,13454698248232719583,13452548992554151962,5482229510308540696,5616091118600630443,13141892508598589029,16240560173316273145,16981855502318283520,5618727321107298992,13383203986515925973,5618718625388896505,16088154312011264501,17488773863208761041,17993177502395430221,1963786003708950829,11212814145233292955,4399446952597337311,1124522887095196571,12747914703778984374,454287322586397112,16523137199460265627,14535845881971871643,12804493163338197424,12806464797553189298,1964099061810313905,1980206264981984228,11172898284699888478,12736401549876090079,13911279610194087100,16087437635661799664,872867151834119506,903829379756790239,14662466718174081551,16195524029271788747,5479978876336656049,17294402126371418188,11176556639066757920,1120306660088155181,13890439085017844914,17636312472996856532,789603]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_87 : List (List Nat) := [[w282,w2,w13,w26,w42,w70,w91],[w2,w13,w26,w42,w209,w91],[w339,w2,w13,w26,w42,w91],[w90,w2,w1,w13,w42,w70,w91],[w2,w1,w13,w338,w70,w91],[w427,w2,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_87 : LevelN true stop_T 7 stop_d_7_87 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 375 [14177591873608041517,908319943566634244,868118974522265115,868307619739262765,868153266345413661,3299955362660887884,3246192687236090894,868102140148321356,5616472322329582363,16112553153787917445,876878882871660178,908349552871556292,11226096851287219099,14649114043077041099,13786889681835445019,14177553388148666601,16485633937615990980,13380446047890421936,16263256585448710585,1953196979691568819,4734442212188429132,16264663956090786110,2169539837040900789,13891839795414753179,13218362101320434884,13153681965926029640,16985244290158502064,8986571028083095760,12763010987005867956,17616758697859658423,8868796352205398861,2162259674399119220,6573863865270607371,12920247317069445934,16551324613681918432,801842732350158001,818259901284397579,6560349836576254734,6627992411733457710,15856712060828863246,12818573086091402204,14725383084845092033,6565768782043564830,1971199079096404798,252549904695736]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_88 : List (List Nat) := [[w69,w2,w13,w70,w211,w91],[w69,w2,w148,w13,w42,w91],[w69,w90,w2,w13,w42,w70,w91],[w69,w2,w13,w325,w70,w91],[w69,w2,w13,w338,w70,w91],[w69,w2,w13,w42,w209,w91],[w339,w69,w2,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_88 : LevelN true stop_T 7 stop_d_7_88 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 414 [8626002606608316343,13238185399783807867,1397487060976166412,10018169938545920798,12793455278418922241,2166767659101419448,13525634299187212620,16479316591150477540,1275716830244418229,13380445956886094235,16481121541828175038,13266216582228155268,13238128002925191553,8409548403938484039,8863612933514741943,5533687523715193723,12759087929517984588,8868797896669180599,16696949897696778100,5438017061866310320,6974804202026924923,7198918110480298246,1779036668920389499,9271639530949056688,8410326668401949872,2196572972762915211,807515457324808119,8896778289034260603,7473229329692755895,1010967993704296494,8881916212849795089,14634372984632708811,5511222094077840251,17373121210442954875,12877140621390051629,11176556663059795020,5484148267900717851,14179790928218901531,1950355833506990868,3102447202478017310,12804210370770836267,13251755831079331772,1864969513046643169,85022]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_89 : List (List Nat) := [[w147,w2,w1,w13,w70,w91],[w2,w148,w1,w13,w211,w91],[w2,w87,w13,w70,w211,w91],[w144,w2,w13,w70,w211,w91],[w255,w2,w1,w13,w70,w211,w91],[w428,w2,w1,w13,w70,w91],[w46,w2,w429,w1,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_89 : LevelN true stop_T 7 stop_d_7_89 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 403 [12158095063461568738,12280092129499450126,16116759790719314491,4262725192299821265,16077345852174214074,6706390249153651556,7268630979254813169,2182938823336074791,5616733171974713375,13092213318729458278,6611070888855254452,2182879891602234187,13970876147557081522,11520478599265629991,15620121647950586104,5618351446156866021,13238185262345336726,2196452028200761269,8609501194960097761,7716555882353294155,14752869663737694993,13284910117244591496,13102860076930086357,5833586420592207798,1217616458303264111,15066183250914567633,13102615848183206629,6727651159887558103,14641798271064392043,6727666239030474679,15330502022195257947,6734656011028661445,12682389269968018828,6703811136457328092,12818887994603124176,4261447244688307670,13094409685028242354,13165063728752997301,266750570711463603,2178435292157664091,135489633732198672,839281807196183306,1011905705388686126,16149410315360930577,12817260073951814577,32993521304037]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_90 : List (List Nat) := [[w46,w2,w148,w1,w13,w91],[w255,w46,w2,w1,w13,w70,w91],[w2,w1,w13,w293,w42,w91],[w2,w430,w1,w13,w42,w91],[w99,w2,w1,w13,w42,w91],[w255,w2,w148,w1,w13,w42,w91],[w152,w2,w1,w13,w42,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_90 : LevelN true stop_T 7 stop_d_7_90 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 428 [16550978065344310875,5430878358234050994,13021566445486525470,1174325828543363508,13598447223372974848,436292476596149628,16622927561445378909,6704941445870439168,1966943616652528384,13603614967007917260,2043238048377451967,13022643983296022732,13382934152458713524,11190208216609962932,12761827347501960027,11194711841202090417,11207378764263174433,18112170486573128683,6565909737248611163,13095561477434487070,14827228458910069941,11190120720409413053,2187375352536043083,13240835484994536881,13022435180358173157,6597406117277173707,5408360832372403073,6614708118392977612,17895926328907162335,16106205736651733053,6722569216652001076,14247220208766503771,16107063029458321680,14246495064899828324,14437233639162318615,8970127606567136128,12805340924639054939,9502360115726168753,16721420700935199620,16743641830941674994,14446570970779017648,16210907766933911991,802223522271038349,14653406473975724891,1646309821819612011,17848283982195811039,12747353279177673586,4682818989676090548,8507013259639]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_91 : List (List Nat) := [[w2,w1,w13,w73,w42,w70,w91],[w2,w1,w73,w42,w70,w91],[w431,w2,w1,w13,w70,w91],[w255,w2,w87,w1,w13,w42,w70],[w2,w432,w1,w13,w42,w91],[w155,w144,w2,w1,w13,w42,w70,w91],[w2,w433,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_91 : LevelN true stop_T 7 stop_d_7_91 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 422 [15676199815618629388,13425084782767955864,899449669633962487,10019536562913246223,8900887413099559787,8884489888582028155,873270815536270455,13503163648030010235,6613058799016157360,7767402844193012571,8920246305586400107,16132172474928838583,12817620769804713572,4466655072389034983,13240855273239447656,13228846655001556919,17849092964153520359,8897842617299718221,526349074844503537,4472329291338292859,12889497742396076312,13308383954175320243,12745386715942269152,2162259644133060790,16149410384082308699,556048824476493235,14666830138380802942,5533530634456910731,13596583607724174187,5907804312952586492,13598819970667634635,1985161486722185404,15620133585581879736,13025747986556947637,13096386033475825868,12820841852920381365,13603060881800610277,13381801685566208949,9504211245490619365,6594877033509664891,13380728548402953006,16552916339698465925,14179495601859428528,16094493644552281588,5425532831525631521,2183114483214011387,5531646358346997275,5457161043552656332,6567570193336978363,12818565812712910411,1971313180717397173,1755015562835745566]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_92 : List (List Nat) := [[w434,w2,w1,w13,w42,w91],[w2,w1,w13,w435,w42,w91],[w339,w255,w2,w1,w13,w42],[w284,w2,w1,w13,w42,w91],[w2,w1,w13,w42,w436,w91],[w2,w127,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_92 : LevelN true stop_T 7 stop_d_7_92 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 366 [5421872136538774363,6619407506550315867,14707382870085622748,8992663488192781260,1989407529596865660,2187565779548577371,5511310265466706715,14721356916630228571,18090427518514052635,8970119716736386139,13020383387391737028,13242778310118069681,12745674792467804604,13240831074958947771,13164504060087611873,15548035357145936309,1679271884378792373,14180907118758673947,14255236259300947136,16263593497320113348,16479763649214667955,16552053265957633968,2645214852414747824,13524561175835423307,3311760637256380900,14174149536254058854,16480277099667580080,2196730834219022274,14749707128160549979,11194571315241340092,9005807807129046220,14635324936214608764,6583520876175281051,6570325570033044348,8942774861719887131,12861291368235670396,8960771810857330629,13482400131999096188,2173312181085010841,16482810374377944041,16480277089827074592,2370214281985346432,13957185326463994686,2864819427704576903]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_93 : List (List Nat) := [[w2,w1,w13,w437,w42,w91],[w2,w1,w437,w42,w91],[w344,w2,w1,w13,w26,w42,w91],[w154,w35,w2,w1,w13,w26,w42,w91],[w154,w35,w2,w1,w13,w42,w91],[w69,w154,w2,w26,w42,w91],[w154,w2,w277,w13,w26,w42,w91],[w46,w154,w2,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_93 : LevelN true stop_T 7 stop_d_7_93 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 427 [16797908945092983785,13236570450436350387,2171215170652910049,2428019348841659515,13898591964090393115,1956451964408699680,2965032286659173166,2171218525022316830,1954036340127136891,12804493167639141244,13740959328036315572,14635321198406382004,12990995156994573435,14389248988525605297,12807313427407488950,2025243018301718967,14658128735014018924,16942810196257504380,12414580820805399284,18239328318635103260,13164539287438679968,4950287406682848075,10699828431227734831,12836863639584771636,2181945958068505045,1964832975178948477,8196190358661200715,8134423752155298683,8870752296036170619,1980311819120220971,12933066111216367739,16083499325922221112,7812638267351644547,1967082905926329827,13262673778770123643,13267401880569886743,4001482820236147127,7817030123935741851,7815142599621620603,7791909231769282668,5310220809653719480,13993556739979556548,1022769545040046518,16631733735752386241,13463545912221375168,9737309651921717175,650288027]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_94 : List (List Nat) := [[w155,w154,w2,w1,w26,w42,w91],[w154,w2,w1,w13,w77,w26,w42,w91],[w154,w2,w1,w13,w77,w26,w91],[w154,w2,w1,w13,w77,w42,w91],[w154,w2,w1,w13,w77,w91],[w146,w154,w2,w1,w13,w26,w91],[w438,w154,w2,w1,w13,w42,w91],[w344,w2,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_94 : LevelN true stop_T 7 stop_d_7_94 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 466 [8560148576196906155,3637539020350401403,13958005175372950302,5976774529924599572,14153750077904056652,13899137859082637130,13971053084170662374,17730509122491326715,12932992013108043552,1088974970160925641,16117464314258680870,13983584625671980804,6290950404250332849,2375298894413110380,12442555139057127196,13964758710825842719,3273161917832117756,2021724517387967260,6985578699509534494,14761904311586532636,7809516317179098033,13500590377742875500,17705556754314320747,14725535794229646413,6571434222698650572,14246791860024728355,13170431544482543035,14249641806848121269,13602778276996431061,14268775174918880451,18353663527109062886,2375003732030745696,7790764904645314063,6614693617813204172,14756112323288222924,14321941349598105549,6610277602752313777,6587811172973333868,17423540463458045339,7956754215362976628,13553238273341919004,7848573948218379884,5976776718837793388,16076931944745298961,13915234709368775540,2048200413767560214,14844391161297181804,13095255838718806987,13603568782989963494,13093669851670886085,4284979318778553797,6587760114116858171,11194641820787985438,3106123763429383117,1953238693035322907,4734442209790532523,1998523030210026430,13964468244859308814,13890443483049346758,113558731]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_95 : List (List Nat) := [[w154,w35,w2,w13,w26,w42,w91],[w155,w154,w2,w26,w42,w91],[w154,w2,w13,w77,w26,w42,w91],[w154,w2,w13,w77,w26,w91],[w146,w154,w2,w13,w26,w91],[w154,w90,w2,w1,w13,w42,w91],[w69,w154,w90,w2,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_95 : LevelN true stop_T 7 stop_d_7_95 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 461 [12876947203578516507,15294803897677165634,4862615583993381586,4738685975348562356,10655266322524675102,5557191533987106368,13903960827292139972,12341020333818203212,16410179826259553468,14682214357436940726,18065280341480096180,2033572372042947360,13577306566110692052,7790272009427214132,13383508867164126316,12805081418702633406,17995198501554012601,13972904192585219104,11222051746616396209,7816905021797287967,16841016861321358459,7826019618162061761,13577433805916904300,13599916209118887020,2070700494564385295,17992460623647927275,13590605069526634272,5701164723341110556,2270370263118041815,4463561748205652408,13900843277388487721,17420718141054501585,11173074627769178976,7794917510118939420,13599864188740332715,12352455322420165740,13577434494068854460,13577434126222126268,13577434422401886990,1061757332422945980,16076755750161787676,14684744040136688531,2021760729121419723,13526201303695170605,13020671450895793079,8906223536238066500,14251741223931101411,16106075976210532229,13237333707078255763,13238128002978853959,1967096334560583495,12982605777511062395,13913522796470172439,10655380682857526150,7751]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_96 : List (List Nat) := [[w316,w154,w2,w1,w13,w42,w91],[w154,w2,w1,w13,w419,w42,w91],[w255,w154,w2,w277,w1,w13,w42],[w255,w46,w154,w2,w1,w13,w42],[w108,w35,w2,w1,w13,w42,w91],[w69,w35,w2,w4,w26,w42,w91],[w145,w35,w2,w4,w13,w26,w42,w91],[w35,w2,w4,w87,w13,w26,w42,w91],[w155,w35,w2,w4,w1,w26,w42,w91],[w35,w2,w4,w1,w13,w77,w91],[w146,w35,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_96 : LevelN true stop_T 7 stop_d_7_96 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 477 [6610082740415708091,2475633841476833883,13237125751171827803,13094139481273185203,16105934076670887797,9365371223187638419,8897855551926123323,13167319952400083899,12810970407108065303,11202846970030423449,7797897240703907767,16743095180384230267,6572655527400683953,8142172536541922760,11222086106114918159,16747509883237591835,15833701123992620212,15819064783367943131,14056188746599610587,12807601509247286990,17602795995437000377,10528846079843883905,11207397598450391963,10028262634229184542,6143159156803840955,5616240073829835860,13309425588974998951,5592101413765371832,15122856934285081724,13208481624538824187,18263467879683718613,14029489862326580433,16999935540395568818,12815192157996868907,1176205556093925297,12746641784515533825,16120439107021296066,5944485777476081460,3312201755687323420,15122824148963999412,3708568526544428380,4463571643256763179,2246148080413191673,1751327044501261821,18185819737093671788,6581403160363196205,16526903439492213789,15623182136177460578,7553352474306927836,7323124639081981525,11253101266620518245,2307510012804551789,5618580146225935618,229926601129768]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_97 : List (List Nat) := [[w146,w35,w2,w4,w1,w13,w91],[w35,w2,w4,w1,w13,w106,w42,w91],[w342,w2,w4,w1,w13,w42,w91],[w145,w35,w2,w4,w1,w13,w42,w91],[w35,w2,w4,w87,w1,w13,w42,w91],[w2,w1,w13,w26,w42,w346,w91],[w2,w286,w1,w13,w26,w42,w91],[w69,w108,w2,w26,w42,w91],[w108,w2,w277,w13,w26,w42,w91],[w108,w2,w87,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_97 : LevelN true stop_T 7 stop_d_7_97 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 506 [9574433240233550290,17763568456307105604,13965911062622884125,15820020760722693838,16135248895677963739,13408587584692670627,16957025525124955838,15068473177817515231,12813861738323856587,5105697551005120962,14543632123257757525,4593051202125282765,13816957725245947827,14538149397637673504,15264057943776154073,15551441687117683155,5617235152742625319,8925380245306092312,11253120375958222699,15128739997442810847,8421500041202767147,1707347711880723865,10022956181776032177,16247716407507228849,10974693939319872177,15864125997897032210,2373873916118026433,17496701144526926513,5515655329860921165,5533530347751066571,14666969979568315531,8870819247396953265,18287918292169116619,13026579229098101627,5620448916341766076,18301822931472539576,13242778319105351627,8897829633617342908,13238065623739529143,8897842617298746231,1048066763363416859,13236562779406695195,2187470546700579255,16506789157930275180,10023741053998646658,5448101124380527483,3406899111116503895,8559570225534187440,1033497738705607563,9181884541679914107,14252523182811956939,1984710070184385926,16695221273483758475,14392031594599546033,4467024741488521664,8897963927645440826,6253167576486742923,5821126323598706037,1034901117789855596,17884540]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_98 : List (List Nat) := [[w155,w108,w2,w1,w26,w42,w91],[w108,w2,w1,w13,w77,w42,w91],[w108,w2,w1,w13,w77,w91],[w108,w2,w1,w13,w106,w42,w91],[w108,w2,w1,w13,w26,w256,w42,w91],[w2,w286,w1,w13,w42,w91],[w108,w2,w87,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_98 : LevelN true stop_T 7 stop_d_7_98 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 415 [11217195047052031681,13297080976520935276,1963159786708120242,16091295962515640753,10055250122746281332,2793053226227478124,7806210653914192859,12806983465538623925,1641989632847956155,14247223143478740191,14535652543385762230,14018395788466042566,12850675999806740662,11196223237057525543,11199497130466909013,16572467539827584108,11235193455140166067,5619285914346699628,15478821843702160228,9194946306467450367,3395040788088798907,16509382721135311280,6882871689851330225,1147181420076833566,16112503547842591158,5500316112345223316,10068795030610084037,9574440376774417484,2059501555613523133,8920317818726823129,14653786897442715019,13238525603525582005,12738586265965344700,13027142257174229545,13742025454649458646,18129567636002549960,14389538600119827353,13972349389783943117,1949701831528006064,13236609388824431819,8942774641277515719,8207724432215251836,8126666056593542011,13238171104636811083,2140551291847068791,8897830729054408113,8896780861722857228,13890482021343277285,4839]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_99 : List (List Nat) := [[w144,w108,w2,w13,w42,w91],[w90,w2,w4,w1,w26,w42,w91],[w69,w90,w2,w4,w26,w42,w91],[w90,w2,w4,w26,w42,w91],[w334,w2,w4,w26,w42,w91],[w2,w4,w338,w26,w42,w91],[w69,w2,w4,w77,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_99 : LevelN true stop_T 7 stop_d_7_99 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 425 [14649741955647171413,13242755297715021259,15548598307196553159,14395676802322778037,8943827030557909188,13221292516208204574,3674970472171352770,8264618448436033323,10727375818353398231,13221289863582256753,9734274593765133943,13198659018726382983,3110711133761653618,1980329806650611479,199656780533799803,13741247116405342225,16968287393284653342,16102535345160789617,3238368175536124820,15056522629685317894,17425186381121106615,16098221510269593421,16106552729988676706,10727425187567023779,16103604001743534004,10727424459190270516,10727403290548205494,7978269429593927959,3666118516998537569,2162262245926989872,3347265767731226113,1009087922505375867,2188769073066370999,8869626169005048064,807515457317160887,16153293418317682462,13840652577462420160,1009112054550673537,76807828605683500,76567975441800206,382958837884263307,486673327582404353,1175721961741025509,16]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_100 : List (List Nat) := [[w69,w2,w4,w77,w26,w91],[w146,w69,w2,w4,w26,w91],[w69,w2,w4,w26,w256,w42,w91],[w2,w1,w439,w13,w26,w42,w91],[w2,w439,w13,w26,w42,w91],[w219,w2,w4,w13,w26,w42,w91],[w146,w2,w4,w277,w13,w26,w91],[w2,w4,w277,w13,w106,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_100 : LevelN true stop_T 7 stop_d_7_100 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 447 [2211682267908107953,12776800112017940145,438756137587380686,17780318832361885798,7794908404363925837,16509072259543058113,10727413874245565969,7795187526004981272,16509382720361484513,3537034234406245651,1009088274525782275,10046423562110113331,229930468747227163,4931474784334664133,13020198207983104695,508344777338632625,1945704053418171911,12807039747646549104,12684108761149256123,802223522263891969,1957688265826355144,4746827268580453147,12803992133142847040,12803886610043232697,5620968287933424057,9223592492169711112,1984833469152977120,3170675436870021560,23928913553238828,9226952046956011622,2164121322474440456,36182268532397279,6318967114864484577,28711965981278469,16189035192496313702,486711117501718208,762479435546886446,13890749799928761845,3909031237260114804,6395138756532999391,8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_101 : List (List Nat) := [[w147,w2,w4,w13,w26,w42,w91],[w356,w2,w13,w26,w42,w91],[w409,w2,w4,w26,w42,w91],[w2,w4,w13,w26,w42,w318,w91],[w138,w2,w4,w1,w13,w26,w42,w91],[w138,w4,w1,w13,w26,w42,w91],[w2,w4,w1,w214,w26,w42,w91],[w145,w2,w4,w1,w13,w77,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_101 : LevelN true stop_T 7 stop_d_7_101 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 463 [10055318670117997397,2185036050800493254,7354891902398695184,11114304529418366561,13145502496513675494,12805235677631683530,16540407384790643377,13453907653800605872,5972917980514435553,13596844165431407899,14634924061429223649,7830381766340688561,3171309178145844076,1924069734546063377,7043648517048462438,12757204242750395932,13907405807586907850,12406144005141347003,13067962580195335979,13959102451999619770,12883314971064840635,9996498906555267786,1032260367013224671,382958917834076947,8723304735579368236,12950597406052966315,17759799048886209482,12232822057300834192,14374289666234561719,16680051518287834238,8678842710522492848,10727358331250349944,8626886822081995054,13409553646945303655,5408395119103496110,8876246236588914620,8164471385119751026,3687342856655632496,15816679356212572395,10727357789735753947,13092813899048281534,13050885902237237424,6141602827236134160,6175936701416540987,5795107016480522428,5859476733412313936,3182480674]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_102 : List (List Nat) := [[w138,w2,w4,w13,w26,w42,w91],[w138,w4,w13,w26,w42,w91],[w2,w4,w214,w26,w42,w91],[w2,w4,w13,w26,w42,w139,w91],[w145,w2,w4,w13,w77,w26,w91],[w145,w2,w4,w13,w77,w91],[w145,w2,w4,w13,w106,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_102 : LevelN true stop_T 7 stop_d_7_102 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 432 [10055318670117997431,5777251219817022150,9066657149345943557,17358749892098897846,1253848936654698235,7767215011505257974,13234784657406151350,5616246805612706759,16096171684074153482,13454410958673314212,12356606100328131447,8919299328816167607,13288018771183318542,11880331650781208426,8892277294762096771,13180750482637564775,7521504693651435630,8627409983320341175,12353562321433443451,1237552143155050363,16936546726229229739,2083759987318476272,13315763146173705096,14573079669145275642,10055619568832002091,13238361390763325467,13454890552666864775,17909323440994550474,9702124895330851405,3343766077636302931,11217092948674868907,2165862719460476127,7324224820024660053,6174963109542102534,12685454583727412571,5616134971802848778,2187530259071292794,16161815908828863403,6583043411459920049,16407141972060298043,845601799456636417,2157752746777575454,3980813479784537969,561691800370017027,37532537530191119]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_103 : List (List Nat) := [[w2,w440,w13,w26,w42,w91],[w2,w4,w55,w26,w42,w91],[w2,w4,w410,w13,w26,w42,w91],[w2,w4,w410,w13,w26,w42],[w2,w4,w87,w1,w13,w77,w91],[w152,w2,w4,w13,w26,w42,w91],[w170,w2,w87,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_103 : LevelN true stop_T 7 stop_d_7_103 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 349 [4746841402668423963,10039614414897815120,12803886610043678949,1012383991276364217,1288044981367212005,4491179674514234960,3174565795219772384,1252529004501546464,1984707217429018155,4472080271162809227,3182920045981101164,9358568351731823955,136516347487527391,2184353435285328158,1576328399545045472,6043919012513861856,16085605778918756382,17371986142416260771,1641022063597936717,16938127723236256891,16504314674318218767,18216442551363507472,16265533694530609068,14894181093874383552,5769396262097829562,12452718878481569075,16086484528674299710,1114549291139854916,16479182424526850765,14177583079056783536,14144575311425784596,13022433466648675514,5411949387423215812,1492020009175698252,7740422091308801665,4524]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_104 : List (List Nat) := [[w155,w2,w4,w87,w26,w42,w91],[w2,w4,w87,w13,w77,w26,w42,w91],[w2,w4,w87,w13,w77,w26,w91],[w146,w2,w4,w87,w13,w26,w91],[w387,w2,w4,w13,w26,w42,w91],[w2,w398,w13,w26,w42,w91],[w2,w4,w143,w26,w42,w91],[w2,w4,w13,w26,w272,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_104 : LevelN true stop_T 7 stop_d_7_104 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 412 [12329360541798948636,7790152271099531280,12961107386091449105,13551815827181898544,79570626216531649,2175733275934442256,17529381306591070641,3507084766140754720,12271731835722846455,17774702015882794261,13459484406877986000,2049223570009734089,17684603436926295836,13902244538402797645,1084904412522745354,1279521537348358429,5626629077819322821,17414400609491422736,14029802801108819152,1536128503124766993,16508700975098957932,2025740351624561936,9286906813995659493,3174631685766024075,15621724004728984373,14651771686859292897,12818801451988898280,4747271958485447089,6392083533388703003,872321374584802062,1998523029515476507,5497976495821404187,11880364204386438252,11736132126178090637,16539553779794457043,16395438880432371075,3675192417730835140,13933632794135806764,12329995870246718646,2069053553021321701,7818556919739471560,16527789624808277697,98697]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_105 : List (List Nat) := [[w2,w4,w441,w13,w26,w91],[w155,w144,w2,w4,w26,w42,w91],[w182,w2,w4,w1,w26,w42,w91],[w155,w2,w442,w1,w26,w42,w91],[w155,w2,w4,w1,w77,w26,w91],[w146,w155,w2,w4,w1,w26,w91],[w2,w1,w13,w26,w350,w42,w91],[w84,w2,w4,w1,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_105 : LevelN true stop_T 7 stop_d_7_105 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 410 [16149452950079407078,361384449636056665,12690669725127345438,14890271582215211146,13817575663863951809,1998503106123461298,198934515006802940,2440723403357467132,2038492304966099194,13915053165314891548,1037814044677053457,7111943792168971127,13381948479983760939,5461383981991414458,5616100945844417638,12302266986512784538,13237170619715472845,3102048756824744455,13959383599041365547,10055132477479653814,13891003270828879003,30641031779320262,18352696436832951814,4511305272758434125,16977178620916457468,12912103675813436571,16139297911609171166,3683382720733057204,1013498005685054443,16283997103735906594,7788626055729650352,4646382736105390336,12716758248412910740,1966696015269137927,13598532079142285326,1945680043518397623,12807029757467216640,12837161140551531451,10023758282382363824,9742255456980310987,13624760630877995564,18234824934024135893,881500883808]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_106 : List (List Nat) := [[w146,w2,w4,w1,w13,w77,w91],[w2,w4,w1,w13,w77,w106,w42,w91],[w131,w2,w4,w1,w13,w77,w26,w91],[w2,w1,w13,w77,w26,w350,w91],[w334,w2,w4,w1,w77,w26,w91],[w84,w2,w4,w1,w13,w77,w26,w91],[w2,w4,w1,w13,w77,w106,w91],[w84,w2,w4,w1,w13,w42,w91],[w131,w2,w4,w1,w13,w77,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_106 : LevelN true stop_T 7 stop_d_7_106 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 448 [6562225003554552593,12731776632938881371,17964278443125255760,7112555026388945664,6464090887713543441,13901521534948459797,5909374744328061230,144680686309409294,16234905738932150768,2375443054847544523,13118705715493426563,2020727597774822448,1061395247814467483,17516405211038274897,4279464595977822816,1945723599049195622,17991914727658095024,18076001555577520205,11172875151016132609,916957679623475179,5617888826385718171,143232089999760228,1009103210531839899,1612594338608766955,8863732717886050656,1279371967885742304,8421621136919891996,13606870972875758261,17420087045695622649,16108356607193958989,13318191734373274804,16091941276770582003,1097556682122113572,14323055150129069234,16095501250604781041,12705148114041722788,13965294115603149262,13033166704660758193,14827454984323577172,13993578820221590461,6687013306060639442,1025425826619722588,14797436442590072155,14771819753895561984,2178346990076362957,5862442402508250715,12745381688080601109,12826275588229608883,3678045617123958960,24792534224]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_107 : List (List Nat) := [[w2,w1,w13,w77,w350,w91],[w84,w2,w4,w1,w13,w77,w91],[w79,w2,w4,w1,w13,w26,w42,w91],[w79,w4,w1,w13,w26,w42,w91],[w2,w4,w1,w13,w26,w42,w287,w91],[w146,w2,w4,w1,w13,w26,w256,w91],[w146,w443,w4,w1,w13,w26,w91],[w146,w79,w2,w4,w1,w13,w26,w91],[w146,w79,w4,w1,w13,w26,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_107 : LevelN true stop_T 7 stop_d_7_107 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 416 [12732716150121569851,4468102654235751861,6565697517531106059,17783825173179588382,15411330159893154561,8938250371102084620,16408430794275229195,6586318697882838449,13605903120550860113,17703900483295621344,14797436442590085453,53155498249882368,12731883751069244624,6895220704444483761,5628930749831188816,17504573294805371548,14010598246332867661,7328728419591479574,13555301276242258378,1327487404887425388,1598239935439326705,17373392996326568214,13033165197929410960,2428811397789606384,13033290722542621217,1641757446210628374,3120417061150470192,13033238873554403506,78464365557910326,1283910400928036117,15758408875408340590,1923338108869124561,3369515088064855070,1283914446093947500,15978130233758781725,10037950360847249873,11912280134424467142,7934773759045078801,17058698231172793567,12761429889506201874,13033323985878588954,5616300232012664346,18064378979733826747,1272565608447200077,3369233578901758379,12802377040995468012,12349416743156387610,2363218828]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_108 : List (List Nat) := [[w151,w146,w2,w1,w13,w26,w91],[w146,w2,w4,w1,w214,w26,w91],[w146,w2,w4,w1,w13,w26,w287,w91],[w146,w2,w4,w1,w13,w106,w91],[w2,w4,w1,w13,w345,w42,w91],[w2,w4,w1,w13,w345,w42],[w131,w2,w4,w1,w13,w106,w26,w42],[w444,w2,w4,w1,w13,w42,w91],[w344,w2,w1,w13,w106,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_108 : LevelN true stop_T 7 stop_d_7_108 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 428 [16077317071047581921,16069389798546804804,13033151371679833156,1274994899340185079,4962687449439080731,16116993416838061238,3321969849874118625,17370417925191283115,17357308771491949409,1707281088384043853,7789249668918127406,7515943430954744849,7790033155449269946,1639634357967569388,12759191545768422190,13496723749184064190,14045808781213695247,5812998219831012374,13316212712158053851,2018206562868038748,11658284909736041868,17013733990308584588,16567425546839666370,13840055357576991170,6573942549354703633,23958615987321659,13532679012037188572,8421675495905430363,2184440112259383383,2165336282406637660,4277112661874596875,801142783785373275,13033186816050849054,4470717976736424127,6824455233878412544,2039354303209148174,16985833736161837363,13098092063592663488,6655283075329935822,14538124002033326533,15479376349622814937,16704345556841322710,5533671262629974464,15874146934044019470,2060921867246422924,12736663242228414937,14180916836982638513,1982067332183342260,11320961621218085755,10341323]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_109 : List (List Nat) := [[w131,w2,w4,w1,w13,w106,w42],[w343,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w445,w91],[w2,w1,w13,w26,w42,w446,w91],[w400,w2,w4,w13,w26,w42,w91],[w2,w4,w1,w26,w42,w447,w91],[w448,w2,w4,w1,w13,w26,w42,w91],[w246,w2,w4,w1,w13,w26,w42,w91],[w2,w4,w280,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_109 : LevelN true stop_T 7 stop_d_7_109 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 432 [4399546081115184957,5815566807696536381,14204227387508208395,15695947214956315608,14466507814022141145,5815224437178449208,13676809473819790789,12835469737412506431,13067697628144585152,15483022254917929422,9042478096108807896,2162261145937468251,810089265562852875,1093912618718706443,16190974190014176854,4934570849543704577,12150980369203323,1989213670659829883,12739411539359832907,2355576154024423431,1998291308670296684,10073263102261705659,3132002624632041499,1966695948428732174,3459546296698833691,4609666935124821,6845595109080201143,612684210309726217,5480488548893089793,13744350243126770843,506459253115849149,12731689250706883043,1984728628375784304,2277502784213533376,12807587326768036278,7036128737133811064,12365824158426755551,5904847774185352380,12876289272414960603,10023730433711997178,16680057274767620279,12354148829072488368,8426704905429865269,36459951919302673]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_110 : List (List Nat) := [[w2,w4,w1,w181,w26,w42,w91],[w2,w4,w1,w13,w321,w26,w42,w91],[w2,w4,w1,w13,w321,w42,w91],[w2,w449,w13,w26,w42,w91],[w366,w35,w2,w4,w26,w42,w91],[w341,w35,w2,w4,w13,w26,w42,w91],[w173,w35,w2,w4,w13,w26,w42,w91],[w342,w2,w4,w13,w26,w42,w91],[w108,w35,w2,w13,w26,w42,w91],[w155,w35,w2,w4,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_110 : LevelN true stop_T 7 stop_d_7_110 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 466 [13448028565131780374,1240657993066012590,3369233945316155819,8840974201572999916,2175573975633210225,12745964490081833586,886632892339506446,8172934575409509603,2742640433522984748,18130543198465694933,7787231321835568028,13536727340751240641,14605949922656568033,8268939650044969250,15914226970601920300,6635421491315522236,12807341287059229451,1964099095881693361,12876268242265553380,13957141993356439777,12807044240063586736,14323348814476459185,13171833520746712011,5616515069659756236,7980015761729776615,8871371011476604127,2044940080471547150,2029975451848088968,12809032081257261853,3164672932246916798,4993911510667761350,2157996846735962127,13839312192014704417,13308652790248231377,9354760041517928888,194554952260116152,15114577199086293009,15051524800760377809,1954031234767457777,13009539412735503243,4995288320215761122,13062892718994525067,4743632644119905993,5617470998369921822,5619877593315456183,12322119086216911964,13180736223280280294,10055180190178017528,13883207933179079467,7362236817219896113,16961051897890780700,1564]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_111 : List (List Nat) := [[w35,w2,w4,w13,w77,w26,w91],[w146,w35,w2,w4,w13,w26,w42,w91],[w146,w35,w2,w4,w13,w26,w91],[w131,w35,w2,w4,w13,w26,w42,w91],[w2,w450,w13,w26,w42,w91],[w2,w4,w13,w26,w383,w91],[w2,w4,w13,w26,w247,w91],[w2,w13,w26,w42,w346,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_111 : LevelN true stop_T 7 stop_d_7_111 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 377 [11177296686099569493,459383340787566235,7976972377703390294,2030372664711188054,3099233099551822054,102505180961162463,15444215164029636865,2095702959938545650,8957082238149664001,7790401507984269291,16981668858716581052,7048627998515270123,12813240248371687894,14039343876843855550,15068223138740002481,17366215978780410586,17298075746128091965,1984709865898711808,6044312166273758238,12806744073405785483,14042704242060406977,13582382456659620283,12350584069404019564,13119455940943735654,7688114519613923786,7830371803698631653,13452562932283721409,12357414185530534762,136522089688865457,11186382807557596702,5827916706861095982,15110373117055328382,1347046059653004610,12803981408898970292,13452721697263917850,13452730214286158513,1781940814064310714,16127602234108786865,2376407033100427698,11213489]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_112 : List (List Nat) := [[w2,w286,w13,w26,w42,w91],[w155,w108,w2,w26,w42,w91],[w108,w2,w13,w77,w26,w42,w91],[w108,w2,w13,w77,w26,w91],[w146,w108,w2,w13,w26,w91],[w108,w2,w13,w106,w42,w91],[w282,w108,w2,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_112 : LevelN true stop_T 7 stop_d_7_112 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 494 [4903323967083951116,5436653234144746285,14752861867290444988,12737526324964471008,13529036192589334716,13956915489666809018,13597706148873616320,15193961805485755569,14177578762681635023,13452737773579647940,13170696621663735481,13599386194268637881,12982500223425887417,13171535475686617320,16955686304014388161,2038941804772850100,11221963586565521604,11221963788419599595,11208082452782672908,14534694394174053259,11210952582401022395,6053669799649291708,10059787693664803805,13381721145158110107,7826108172549732345,7786250711327158501,13599916209114039740,13613181676815107613,6115813724706806763,15839109087609182649,11212572102835679967,15114132225575104285,16937646463057514945,16941587335833411253,5892147140009614277,7812807935748959262,13595079458018868412,7835256593133120364,13577434126222126268,13577326712932035772,16937682691979766972,13966157110292903339,14609320720538030545,5479978102410861515,10019606798485097484,921984535309798476,5479978374087363340,2201167424762154508,886096473644354828,14392585993872940044,14749505128965128388,868721808172698804,16522674922322660428,14631292543403080883,14649097754149407756,5497992497727221004,2129161296276114635,886096748518055308,5533601003196910668,206326796]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_113 : List (List Nat) := [[w108,w2,w13,w26,w256,w42,w91],[w182,w2,w4,w26,w42,w91],[w155,w2,w442,w26,w42,w91],[w155,w2,w4,w77,w26,w91],[w146,w155,w2,w4,w26,w91],[w2,w13,w26,w350,w42,w91],[w84,w2,w4,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_113 : LevelN true stop_T 7 stop_d_7_113 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 442 [11221874386017164134,917624483422608173,14684465984804953243,13382655997625546438,13599099289932712376,13889325317998008764,1010711515720238276,12880328377862866502,3110657166284079202,7111186793053205172,11196711920138581504,11169180241590072491,13883206084938282155,13127436586917678769,14627725174920577256,7233541980290760928,1989354386539027972,13380450339298941851,12730301802973082041,458815963315355854,5620129359420468334,7052705602259910730,16843096373227183712,17199299959823794626,12370010173359581873,12761707778988885215,16936546245735931930,1201072054062462470,12388006996956916481,7045577527801595489,12329666938911004188,296676750317240684,194131639997149668,1967518539734844446,12745410481354760427,12736386583270373809,626475934463085756,6980802623789832987,13461743864716340011,14033225242542387633,23928885325017874,8051723891400806,13898237024235691163,13842970148503314673,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_114 : List (List Nat) := [[w146,w2,w4,w13,w77,w26,w91],[w146,w2,w4,w13,w77,w91],[w131,w2,w4,w13,w77,w26,w91],[w2,w13,w77,w26,w350,w91],[w334,w2,w4,w77,w26,w91],[w84,w2,w4,w13,w77,w26,w91],[w451,w2,w4,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_114 : LevelN true stop_T 7 stop_d_7_114 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 370 [12819983169011495654,16936543530951506362,434141937281970656,1999717042044100710,13530339770438322864,16939446801963944905,7355816703848094720,12321877928428284769,1923334260682018288,7124802226829025707,848578252008710174,12819973416996446078,16936543531219941818,7349905746136052192,14536433988073840736,16168188469464739899,13718073180824810256,5623189296556126432,52967899178003355,5616527156202635419,16839762555693931413,18354666996626836978,1217679303978797645,14533465667556220422,2048036986075966486,2189293337326911744,700438245794455195,14220872408185614364,11177372313123708929,2021561318621616924,7883227257696704,12325819726765038620,14895351626981608331,6997805591373553234,1036321686799181334,6263212208032540245,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_115 : List (List Nat) := [[w452,w2,w13,w26,w42,w91],[w79,w2,w4,w13,w26,w42,w91],[w79,w4,w13,w26,w42,w91],[w2,w4,w13,w26,w42,w287,w91],[w146,w2,w4,w13,w26,w256,w91],[w146,w443,w4,w13,w26,w91],[w146,w79,w2,w4,w13,w26,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_115 : LevelN true stop_T 7 stop_d_7_115 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 479 [13064409441001741083,6781201796850978392,4689406448262585259,1953343077910426926,11177460131766868939,12325819726760385713,16960573113526291339,16070548102981177388,16579558264053904835,14186173770071173808,17816070874343214947,13531822533098499133,6997409330883780458,13162726490280091422,1057055847814556698,12785113575864386783,1094652631943738906,14605572377856974291,6115795570217741334,14321847772157946652,12370088189018639899,12370093087709054175,1094645924047375862,1593646306978377977,13651218734745631915,16911779795717340666,12807042964509080512,14683642208955447992,3218855019331367195,12329918088172306888,12345241910945819420,13141751225912728629,3506961304265219946,459473154051059715,12322336792651799310,12322107025865296304,18066947490658124224,1926046518852890995,7688114170026158774,2118731859895630956,4572269024640983510,7830377301257142631,2001499756884117185,10590982766205777422,8356054271251586845,18066962607916362593,15339167313302387789,12802445922264682000,66335588083239610,2148711569551252821,18067829185520780998,1121667632641850909,15938506329903988185,13123227341213666987,10]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_116 : List (List Nat) := [[w146,w79,w4,w13,w26,w91],[w151,w146,w2,w13,w26,w91],[w146,w2,w4,w214,w26,w91],[w146,w2,w4,w13,w26,w287,w91],[w2,w453,w13,w26,w42,w91],[w2,w4,w13,w26,w345,w42],[w131,w2,w4,w13,w106,w26,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_116 : LevelN true stop_T 7 stop_d_7_116 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 400 [12329362278267726763,5616246781560283051,13452723012720308525,7835256284149426970,15339167204355795633,1111630435694121205,7830381749352607987,1642320436955368113,12349427332965055596,12794993789541486350,12349279156505877178,16081979467692159403,12329372203099225428,18066947531708290271,12370010564903038029,5619008757451897521,16081980208235327893,15937444668241525985,1017200053275313119,3251863821830040491,18066947531707961871,12326821752458968141,9993850746957916849,3362806611230960513,14605488172665908203,13577252036435209238,13452500286339205809,17359883352381505210,10805237989083385165,13594979421255310507,7358716606129417131,12329672459371155115,1278103568132041899,12329746007682304688,12804209905414511696,136519890645397938,10020043756398568478,2169498185921235712,16176455837976233221,136830169269681761,377741355401864574,2163141678973497349,2045744804365465151,15052468119723523763,16076779813822395194,14066500748279139763,1108999114982473953,230179581237206066,37610331164]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_117 : List (List Nat) := [[w343,w2,w4,w13,w26,w42,w91],[w2,w454,w13,w26,w42,w91],[w2,w4,w13,w26,w455,w91],[w2,w4,w13,w445,w26,w91],[w2,w13,w26,w42,w446,w91],[w2,w4,w26,w42,w447,w91],[w448,w2,w4,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_117 : LevelN true stop_T 7 stop_d_7_117 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 345 [10055162539456432981,3831587929829682205,16942010953564754003,16093028238516573470,12686462792896794980,1957688266309357246,16437665523989949211,16264944554180075957,1968602661417761457,16266071331072827829,14321847364975623760,12818840940968613579,15114592493077863098,1242525975765019665,13577252036425724331,13741021984462648597,280941377148047594,6476209669964432926,22610220147448638,2184773929498894571,12803806171450327520,8863117338463023793,848049795254825184,886166841613589275,12745270510674283264,3487440319881001393,16207218437353327646,16359094812095299129,12877535998354063375,12805456793640344418,200130633327708337,7398062971011486478,2061241377311711328,13970196832944390592,7518034945]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_118 : List (List Nat) := [[w246,w2,w4,w13,w26,w42,w91],[w2,w4,w181,w26,w42,w91],[w2,w4,w13,w321,w26,w42,w91],[w396,w90,w2,w1,w13,w42,w91],[w90,w2,w348,w1,w13,w42,w91],[w288,w2,w4,w1,w13,w42,w91],[w456,w2,w4,w1,w13,w42,w91],[w69,w2,w439,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_118 : LevelN true stop_T 7 stop_d_7_118 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 437 [10055318670117997329,6544520492511052486,7018314880536219093,1038872543855038254,12494693718213180587,7810960122307390310,13180750482637564769,2175426713669726318,1642320363940924081,12962215910697909356,3657454151382667498,3506916435906278083,13461763664550290411,14114188517451845106,12807042964509077964,13901129679071918776,1256911985921667787,6985576611358682027,376810696963369899,12808741679646490675,5416506256006623690,13020239940838902571,16768231360250465156,13293637094155531328,1491896615559908164,13372343825787800395,13169130906265432503,5128324210245486540,13021231207793575803,10727371691890146119,15914744013978580914,4593587905565019067,18157244773057658363,9011294628934787595,2201337232280296685,1061578323999426588,14897823987198184903,13284594708650180537,5425579785326374519,1260646916136073083,122918466644718055,12804210821521935879,136235392011710898,135590790535613278,917918]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_119 : List (List Nat) := [[w69,w2,w4,w419,w42,w91],[w69,w147,w2,w4,w13,w42,w91],[w69,w356,w2,w13,w42,w91],[w69,w2,w4,w13,w42,w318,w91],[w69,w138,w2,w4,w13,w42,w91],[w69,w138,w4,w13,w42,w91],[w69,w2,w4,w214,w42,w91],[w69,w2,w440,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_119 : LevelN true stop_T 7 stop_d_7_119 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 365 [12385400269353703,1042499643713716268,8876165919083075040,2166278711322614240,10055149154655056357,4522703673849833004,4463373311054807795,13898449633423746573,8895093812363833782,13238185383781357495,3106123763432520567,1951151229773114907,6044215645472678174,13746075776486223925,1015218793937550018,1276420543405928843,3979696266063588460,5412889903107494167,13190510576049547083,3711055165313435832,9692275393702624120,8409037971725711286,1042504044394738871,8896613132075186870,7521540772667568871,1041659125675007512,8074514339050072876,13162630243262410352,7523264144027283562,12891280669124571879,9228159207417686791,12804218289022008177,13238185358699418040,16455593050672116145,2002724183431929345,647198]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_120 : List (List Nat) := [[w69,w152,w2,w4,w13,w42,w91],[w69,w2,w4,w73,w42,w91],[w69,w2,w398,w13,w42,w91],[w69,w2,w4,w13,w42,w457,w91],[w69,w2,w458,w13,w42,w91],[w69,w2,w4,w13,w382,w91],[w69,w2,w4,w13,w240,w91],[w69,w90,w2,w348,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_120 : LevelN true stop_T 7 stop_d_7_120 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 332 [8847122780486578867,3209812476371122359,8900015567296850923,8896782453533491431,5408388514248227703,16651904324291277687,2227890347896692272,8626495221516874209,8173525220105380622,13308613780670232443,8896781329811050065,2169375040928946971,9345445856950501652,1495595702704344603,6203287717532095758,13081647059324371637,3471240426392605112,1957688280651862069,1972138718082575131,16221433192104299291,1977557113045196353,16666546010800120222,16221509455160703664,16679976736610748033,3346703966004975541,2162096187720300363,16149457326786982887,13206603304537894521,2193979655184495799,14658110043195710347,5099274033903160200,2177795300504779]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_121 : List (List Nat) := [[w69,w2,w348,w13,w42,w91],[w69,w288,w2,w4,w13,w42,w91],[w69,w2,w13,w42,w459,w91],[w69,w2,w460,w13,w42,w91],[w69,w52,w2,w4,w13,w325,w91],[w69,w326,w2,w4,w13,w42,w91],[w69,w461,w2,w13,w42,w91],[w69,w2,w4,w13,w256,w325,w91],[w69,w2,w4,w13,w42,w462,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_121 : LevelN true stop_T 7 stop_d_7_121 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 414 [10023635679918651319,13221292759399996187,10023635679912360823,12789689877253070363,3561246461674697137,8302254092164707115,14461535302457014456,1165355679489110466,17084455733020266241,5459754630429587693,13020270786069271729,1246116886249949972,1454119195581202763,1232658370292421297,1993706712245907739,14042535972000412088,12804213890877955601,12819230287796306356,98519204062474673,13194149087657460196,16144867131813396961,16941987333728668688,15338994264090546400,17392902728912293370,15060155961581141309,10024474207668863674,14295208862797405036,17525146479814930690,4464771569861878146,13898467225609791117,13308613780669818390,8895092712952789873,12807313439013435319,5411944535837225649,12818403501553040923,7498740154976048609,16213093931481653345,16227332028636333760,15266946280265366192,1779169707519177397,14321758441147407243,8469775276755634]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_122 : List (List Nat) := [[w69,w463,w2,w4,w13,w42,w91],[w69,w463,w4,w13,w42,w91],[w69,w2,w13,w464,w42,w91],[w69,w456,w2,w4,w13,w42,w91],[w69,w52,w2,w4,w13,w355,w42,w91],[w69,w2,w4,w13,w42,w465,w91],[w69,w2,w13,w42,w446,w91],[w69,w246,w2,w4,w13,w42,w91],[w46,w2,w1,w439,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_122 : LevelN true stop_T 7 stop_d_7_122 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 362 [8535645869954499248,3209812476371122359,8626507887810718822,13221275927466599982,16666546010800502647,12370087348828797616,8876163545367584278,8205987906634364391,12806180911964469115,16175654114997418161,2162486147856576945,14635300968424407524,13218824854387564059,1016541979844768948,1225769367036803255,1291384165542409088,17361684115244940168,17329920323886827719,3120218225578472432,9303880610422522132,10022956547071718934,5964667080020822811,137273146531131436,1966695409349877883,12701804745587378971,16149418644755100081,1010143359983464463,1602743905447299867,3209812064054200497,16240265236021521510,823065913532159584,16191209406726290222,4259854926824213251,2716266764513174046,8450718032846878]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_123 : List (List Nat) := [[w466,w2,w1,w13,w42,w91],[w2,w1,w467,w13,w42,w91],[w468,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w469,w42,w91],[w255,w219,w2,w4,w1,w13,w42],[w147,w2,w4,w277,w1,w13,w91],[w470,w2,w4,w1,w13,w91],[w255,w147,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_123 : LevelN true stop_T 7 stop_d_7_123 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 340 [13495931679402490777,6558046096688472590,137674425690037038,152684653358002288,18104068088862212578,12819810976298302361,1979221473934750181,2187478445118616034,16984678228428701922,2864772880525318944,14828224642302499630,9381892801794194365,7349886733795635376,16179197088859950688,12949456073248475265,4259854521047691493,12731873922491767582,810093447912546485,12817256642189059902,9683514022769640416,7352975011467720651,13871870645632729528,9225771198613052546,795794887712581344,4275388549809682944,13992335411392002262,3369277133717122766,1157709752046396091,9251431704034468382,2516489846713473851,4163592906651853548,14111661864437652538,12951018769509]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_124 : List (List Nat) := [[w356,w2,w87,w13,w42,w91],[w144,w356,w2,w13,w42,w91],[w2,w4,w13,w73,w42,w211,w91],[w2,w4,w73,w42,w211,w91],[w409,w2,w4,w87,w13,w42,w91],[w2,w4,w13,w143,w42,w211,w91],[w409,w144,w2,w4,w13,w42,w91],[w471,w2,w4,w1,w13,w42,w91],[w255,w2,w4,w1,w13,w42,w318],[w255,w138,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_124 : LevelN true stop_T 7 stop_d_7_124 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 440 [12788951320962211451,13238118329638916839,16700710545902144631,8898502493206182769,8943604487809382158,13066830729138932782,13242755234063400534,8970180154089781191,8969899956925987963,8996804313402342523,17396383350969719582,8897644796885925072,5616405914491885420,7786936491813876102,18196984420223082871,8598812809371913212,5616401837226144529,10127573096404417773,8896774721230659464,12788363526233634668,17400637339389228983,16075255510803668301,16716386193158053844,13239940450696257040,1034943319964037399,2170085336674327324,12760193084965171675,10362518364543369709,13079958054251981003,9649901171434150028,3843946755268849848,8924862682762327349,6823205620316984700,15361738003474108462,13388565835648185813,13671729785380392895,4448908866926529467,13669509802466390818,17128831906071035322,12380663458603645616,2504612871000511963,15842445072326712108,1953396598605994923,15793099546368351195,12950597310945876780,13131753703569541571,3021]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_125 : List (List Nat) := [[w207,w138,w4,w1,w13,w42,w91],[w319,w138,w4,w1,w13,w42,w91],[w255,w138,w4,w1,w13,w42,w91],[w2,w4,w87,w13,w214,w42,w91],[w144,w2,w4,w13,w214,w42,w91],[w255,w2,w4,w1,w214,w42,w91],[w291,w2,w4,w1,w13,w42,w91],[w207,w2,w4,w1,w214,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_125 : LevelN true stop_T 7 stop_d_7_125 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 428 [4318086318476029094,4295323719157053894,3361899453790978527,16878545594077849244,12728544376034030532,4390074754239474362,16097985184018505954,4295323719152812260,15798251220640809951,5617048415066930346,14455616493810583578,15814539539778318030,14823839405615234011,17128831906039454600,17129119497044278210,3314317005976205232,8626491930877411656,16999812590602189646,9058717353905238503,1552856885627657751,15788970349515660507,15783123341876835304,17420426245882474504,9789553994866286422,6727670700472764344,6138084211895557083,9898818435966262364,16971666676543319276,6639939440309599928,7350039453836914096,15978130306095284959,13262549754198210005,13099491075905403085,11302869091636069837,14415666010233043963,15797991634503777741,5906712647813738722,15806893464697551067,5682324314237156398,1067012323812493995,16072978607536504502,18171639451510291329,11655573637522713259,16950474378414451260,16909640135336192939,480951984]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_126 : List (List Nat) := [[w334,w2,w4,w214,w42,w91],[w2,w4,w87,w214,w42,w91],[w144,w2,w4,w214,w42,w91],[w291,w2,w4,w1,w214,w42,w91],[w145,w2,w4,w13,w73,w42,w91],[w145,w2,w4,w73,w42,w91],[w472,w2,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_126 : LevelN true stop_T 7 stop_d_7_126 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 382 [1042503566361278944,8876157148268986854,2197776273993790432,7202636221536665856,12817675745386896412,8408474815520684237,3996863200128105262,13218115966840370155,2140302240128900637,12891685590062800513,16681488814804360078,2085481055447267249,15785565492207775516,6736115895673521982,13670596936497346007,12587858767572218141,17041870424157081082,15842395446895970540,15828910177292004784,15820504319581354203,13306936433431109083,15828987051331259837,8410329082931108779,3467348120708368203,18362934313989795854,8686348030207454749,8609606484880160695,9286800711069106657,351127599101726321,3995105217328914037,15196516295885514551,16269304170966568446,8896715028303481985,1746853394101286375,16554605207864981905,14041339691474337216,10512068460100825133,14662449880063270942,530024864154082]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_127 : List (List Nat) := [[w2,w473,w1,w13,w42,w91],[w255,w2,w4,w1,w55,w42,w91],[w474,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w475,w42,w91],[w2,w4,w1,w475,w42,w91],[w255,w2,w4,w1,w410,w13,w42],[w152,w170,w2,w1,w13,w42,w91],[w152,w2,w4,w1,w73,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_127 : LevelN true stop_T 7 stop_d_7_127 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 444 [16797905347017309081,14246501632442222001,3297440714876577207,14662484308469398363,2172924937372819995,14534912472757533723,13886222457533550262,71102248893067445,10528837314718785691,1154540380890317280,14829721417019087931,14249585786130646357,12732720432502845621,1590067792627950512,1015117977366881201,8049628393730947942,2143731083803453179,1009293867190369244,13835597919900057825,16950987151544507477,14249771898476867808,51158472339423413,1226926801165574416,14474970373094964432,1161390793047597318,15911233000415563806,4268111793498230460,13172388847016065462,3173678788907193621,15686571912027901360,914232621954873780,3174143567524027406,7731356461702077532,1306355795349957529,12814069611280906412,5425452942558413540,16109042830152086712,14415542009664670163,8295199193590296858,9478601538919117623,17082624717106952243,1102105700121525752,1705873660934847348,12430406077228382327,17]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_128 : List (List Nat) := [[w152,w301,w2,w4,w1,w42,w91],[w152,w2,w476,w1,w13,w42,w91],[w2,w4,w1,w13,w292,w42,w91],[w255,w152,w2,w4,w1,w13,w42],[w2,w87,w1,w327,w42,w91],[w170,w2,w1,w13,w73,w42,w91],[w170,w2,w1,w73,w42,w91],[w301,w170,w2,w1,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_128 : LevelN true stop_T 7 stop_d_7_128 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 390 [1980329805126347820,1225870988210124558,9776320535264244608,8409549268715010988,10942654665681069947,7791909171152821113,14610213183710534091,15543246936675370697,12451181575537366966,9202996557621619985,13744918850212913147,13677077801146760654,16999712065664905947,802216450901884851,15219104724836703293,13459149428804469715,13669201973705621729,14612075362613154301,18208592900800392698,12415176109869834048,1207459208742877515,5442737024869988382,12830274968001178430,2038806289654565668,1289357441023159883,13978196638603272460,13024661611197070359,1780260940914148532,5616211707497565003,5425585017715345742,12737506521273601804,5425794436916623025,6795360143975506206,13294945037529772460,13771808971311202534,13250961518117319652,17430258966798316728,16105402153374092877,16482065552326430163,16491920034495351570,12961832852360011289,5425463280648106420,3119670171876084507,5441162749722438475,135493141057888542]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_129 : List (List Nat) := [[w255,w170,w2,w87,w1,w13,w42],[w112,w2,w4,w87,w1,w13,w42,w91],[w255,w2,w4,w87,w1,w73,w42],[w2,w4,w87,w1,w13,w98,w91],[w112,w2,w4,w87,w1,w73,w42,w91],[w2,w4,w87,w1,w98,w73,w91],[w282,w2,w4,w87,w1,w73,w42],[w112,w2,w4,w1,w13,w73,w42,w91],[w112,w2,w4,w1,w13,w42,w91],[w111,w2,w1,w13,w73,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_129 : LevelN true stop_T 7 stop_d_7_129 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 438 [13266338731881139336,7740364532842463425,10358499244650077969,9346858963754846408,15817118772380360460,8554514639747853531,11289430648885850819,17586361166666322911,16374382161082507249,12769332451717800835,2199415639981607052,9998522824409266253,15253998494680677427,1563131344215471032,8869488820226036059,1147028197109903724,2288122295210737942,2169839033324539676,13539192313851268604,18071471767719982967,17586431535515373117,14780763398704405728,1928072662857990422,8868043198876967153,1279328789147922796,1273669943176118700,18068970690598801180,2251233349609508429,14644877041634348213,15125530998318083208,14459965731807742852,8319124602391952433,17502078438250117943,17203157799898161741,11303081362620020944,16341812474298502843,13815285432939411904,14538136117598794272,15551186587399868361,7885217918979558902,15131739740951178637,15553138264126840811,14175000338975873240,13900161782406166452,16999695284700911549,4485015594292535052,13190616142676735947,5511117434308899009,14666195851541247867,7791909258263489771,76421995467]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_130 : List (List Nat) := [[w155,w2,w4,w1,w73,w42,w91],[w2,w4,w1,w13,w98,w73,w42,w91],[w2,w4,w1,w13,w98,w73,w91],[w2,w4,w1,w13,w98,w91],[w186,w2,w4,w1,w13,w73,w91],[w112,w2,w4,w1,w73,w42,w91],[w93,w2,w4,w1,w73,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_130 : LevelN true stop_T 7 stop_d_7_130 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 399 [8893607561180999147,1233790524348854542,17576227949312549095,4463621581908488013,16243387801194599246,12912122236117369649,2656861972568219950,3293905899742526236,2094019293737333227,17368995351472844465,15059683923186270749,15115738272261421965,13172675631473500098,6623488261577723383,14042193813543082860,18433179118260382481,13961417302743277389,12812373436192772337,12682636780669509918,136146914360276414,16081891504785591070,2165029701989303844,17321108075682094011,13817550617007218784,16230422262062253024,1639519948449191856,12602443746009595151,1639839251564460779,13918026018087627806,16261349531587621142,2083791048702562752,8898917112209988571,1024838154084753166,661464953344619743,17434510802151595793,18365326057471463199,17437691046707142641,16105520928053591327,17645069246852628004,2294106813774122491,16992642904891580669,14043595748356903135,17243705179292692929,18352871971271201407,18174134119544305649,17645080310723818475,16077636487931256319,2967307825241305314,16139790751510953759,1179378721635614500,17199740532530929453,16941446952183123905,68664260078550798]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_131 : List (List Nat) := [[w111,w2,w1,w73,w42,w91],[w2,w4,w1,w98,w73,w42,w91],[w2,w4,w1,w98,w73,w91],[w186,w2,w4,w1,w73,w91],[w328,w2,w4,w1,w73,w42,w91],[w182,w2,w4,w87,w1,w13,w42,w91],[w2,w4,w87,w187,w13,w42,w91],[w2,w4,w87,w1,w13,w279,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_131 : LevelN true stop_T 7 stop_d_7_131 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 444 [8884318830564703099,16695098634587846414,16102540992706411280,423316288023952372,16420066431425372401,13238308545285109898,14662444642774842231,7787040818644629431,1255601715232164716,16135563132866924908,423075827278598917,3809796889880968692,7788895392043400048,13913324668628889825,16934503763926709110,2021588281871699984,16072843559209709793,1059438210091046405,16099258237355909360,17437089028944349189,16118486394780749917,423316288292387845,6985577582768906493,1811818201702405647,13170230781913561964,1298689722897796887,16139799420082767375,1147045439957049093,13961457700238851766,1088851797616630801,16046819246983934406,1707171807991890380,5617362490252201838,4465532429744729071,10239160260260273374,2030594227930587500,13753639982922318049,8579612062352760318,12759596122463215283,4461675518490971934,1283213491146331615,487199563970830110,63590331245924587,4412308531822702864,17225692180415504220,1641519891339080927,8887771749584794591,17645080340869669228,6653876096388346129,15335073170912691470,11352538898163620051,11327482484563328413,3408647937167543709,809870626807395635,14789185339886720307,14434438705]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_132 : List (List Nat) := [[w2,w4,w1,w13,w477,w42,w91],[w387,w2,w4,w1,w13,w42,w377,w91],[w478,w144,w2,w1,w13,w42,w91],[w479,w2,w1,w13,w42,w91],[w351,w2,w4,w1,w13,w42,w91],[w155,w2,w4,w1,w143,w42,w91],[w144,w379,w2,w4,w1,w13,w42,w91],[w144,w182,w2,w4,w1,w13,w42,w91],[w2,w480,w1,w13,w42,w91],[w2,w481,w1,w13,w42,w91],[w482,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_132 : LevelN true stop_T 7 stop_d_7_132 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 416 [10355459281263847627,14473649786166480056,12969116446709484477,6655335851887945791,10140083405506473000,12762389658271968018,16247715396947718422,14395925524809381328,9331706991023587767,14391190696805366651,16266370433666759063,872321043919519168,16263036045105896987,1954043799159905827,13675323076409785371,6168854916694600636,12835469723721450184,11307182471367122048,16774517234531339676,6773046503264878258,12746853715140143953,3265705604532216414,868118693516972767,2157451539956162556,4596151851376454994,11242573653938713323,15787182365705421355,11552117829046653877,16883431030309747467,2173309982061755289,16553461697338913257,4493235368184516128,5421807168140915896,2890040041800053278,6818372456526535454,6578402649594520210,3300506179336895502,13383767566065185500,8969899951066823863,8942878357547001266,13532689411928679036,12731886968498864363,14537815450660283087,14755514573971903941,29227612366758844]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_133 : List (List Nat) := [[w2,w4,w1,w483,w13,w42,w91],[w484,w2,w4,w1,w13,w42,w91],[w484,w4,w1,w13,w42,w91],[w485,w2,w4,w1,w13,w42,w91],[w255,w246,w2,w4,w1,w13,w42],[w255,w2,w4,w280,w1,w13,w42],[w2,w486,w1,w13,w42,w91],[w487,w2,w1,w13,w42,w91],[w488,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_133 : LevelN true stop_T 7 stop_d_7_133 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 428 [12411352799757773756,13599706199194590293,818541725198756795,14609041346292701877,2160842393549681346,16985253167939627986,3173907418067033200,9639330527597767850,4283968942314337207,5421071403543389110,8536492890459175755,12350967718691175198,8410224380098098859,13219103839517887246,8337261851707684727,9693500193153905591,13527929529545503035,12275815704533191694,6655206492768832348,12949603320527047691,4309043706855668163,7842681941454015502,13176144636829487926,3183069304901581933,16615782279296015452,15712793476408789681,14676575721434106762,1982070622638169992,13670831393145913784,13456119850057515725,16326215639278533018,6600970125488889489,16551533669823603214,12961938395416447875,9347152521381749220,6602200069005750754,3300506179074738990,2965032232644444892,13242748814567270686,2369029743944150199,14703896386380046366,7362535515708185820,4298058890955852588,14703755584199583035,26075]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_134 : List (List Nat) := [[w489,w2,w4,w1,w13,w42,w91],[w490,w2,w4,w1,w13,w42,w91],[w490,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w491,w42,w91],[w353,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w329,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_134 : LevelN true stop_T 7 stop_d_7_134 := levelStep_fast (nl := 1001) (nx := stop_x_6) (decHints stop_P 350 [15833491755009818550,815348082083150779,15806610888672367916,6754749495919007078,13190392422838849550,854800406842686915,2453103239370636283,4283965271901063691,3331365983703250702,8609557899147688923,13219106931562974779,7624267026768006775,1041658756984410427,8626490814886541131,13219104939025789879,15811494231576092275,18115174776295854395,15888066186876882870,13190488860430949563,50313841257508871,42203684615421996,6655435357697540315,1061578323995398363,14894181305174314439,13098090254947103433,12153698763600000947,17848019840740838219,12355544307774987341,4463540001883004139,8915962294000990239,12747293041690664123,8227138825318017911,13294874226558726444,415949694904086718,129]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7))) ++ (((stop_d_7_8 ++ stop_d_7_9) ++ (stop_d_7_10 ++ stop_d_7_11)) ++ ((stop_d_7_12 ++ stop_d_7_13) ++ (stop_d_7_14 ++ stop_d_7_15)))) ++ ((((stop_d_7_16 ++ stop_d_7_17) ++ (stop_d_7_18 ++ stop_d_7_19)) ++ ((stop_d_7_20 ++ stop_d_7_21) ++ (stop_d_7_22 ++ stop_d_7_23))) ++ (((stop_d_7_24 ++ stop_d_7_25) ++ (stop_d_7_26 ++ stop_d_7_27)) ++ ((stop_d_7_28 ++ stop_d_7_29) ++ (stop_d_7_30 ++ (stop_d_7_31 ++ stop_d_7_32)))))) ++ (((((stop_d_7_33 ++ stop_d_7_34) ++ (stop_d_7_35 ++ stop_d_7_36)) ++ ((stop_d_7_37 ++ stop_d_7_38) ++ (stop_d_7_39 ++ stop_d_7_40))) ++ (((stop_d_7_41 ++ stop_d_7_42) ++ (stop_d_7_43 ++ stop_d_7_44)) ++ ((stop_d_7_45 ++ stop_d_7_46) ++ (stop_d_7_47 ++ (stop_d_7_48 ++ stop_d_7_49))))) ++ ((((stop_d_7_50 ++ stop_d_7_51) ++ (stop_d_7_52 ++ stop_d_7_53)) ++ ((stop_d_7_54 ++ stop_d_7_55) ++ (stop_d_7_56 ++ stop_d_7_57))) ++ (((stop_d_7_58 ++ stop_d_7_59) ++ (stop_d_7_60 ++ stop_d_7_61)) ++ ((stop_d_7_62 ++ stop_d_7_63) ++ (stop_d_7_64 ++ (stop_d_7_65 ++ stop_d_7_66))))))) ++ ((((((stop_d_7_67 ++ stop_d_7_68) ++ (stop_d_7_69 ++ stop_d_7_70)) ++ ((stop_d_7_71 ++ stop_d_7_72) ++ (stop_d_7_73 ++ stop_d_7_74))) ++ (((stop_d_7_75 ++ stop_d_7_76) ++ (stop_d_7_77 ++ stop_d_7_78)) ++ ((stop_d_7_79 ++ stop_d_7_80) ++ (stop_d_7_81 ++ (stop_d_7_82 ++ stop_d_7_83))))) ++ ((((stop_d_7_84 ++ stop_d_7_85) ++ (stop_d_7_86 ++ stop_d_7_87)) ++ ((stop_d_7_88 ++ stop_d_7_89) ++ (stop_d_7_90 ++ stop_d_7_91))) ++ (((stop_d_7_92 ++ stop_d_7_93) ++ (stop_d_7_94 ++ stop_d_7_95)) ++ ((stop_d_7_96 ++ stop_d_7_97) ++ (stop_d_7_98 ++ (stop_d_7_99 ++ stop_d_7_100)))))) ++ (((((stop_d_7_101 ++ stop_d_7_102) ++ (stop_d_7_103 ++ stop_d_7_104)) ++ ((stop_d_7_105 ++ stop_d_7_106) ++ (stop_d_7_107 ++ stop_d_7_108))) ++ (((stop_d_7_109 ++ stop_d_7_110) ++ (stop_d_7_111 ++ stop_d_7_112)) ++ ((stop_d_7_113 ++ stop_d_7_114) ++ (stop_d_7_115 ++ (stop_d_7_116 ++ stop_d_7_117))))) ++ ((((stop_d_7_118 ++ stop_d_7_119) ++ (stop_d_7_120 ++ stop_d_7_121)) ++ ((stop_d_7_122 ++ stop_d_7_123) ++ (stop_d_7_124 ++ stop_d_7_125))) ++ (((stop_d_7_126 ++ stop_d_7_127) ++ (stop_d_7_128 ++ stop_d_7_129)) ++ ((stop_d_7_130 ++ stop_d_7_131) ++ (stop_d_7_132 ++ (stop_d_7_133 ++ stop_d_7_134))))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_8 stop_l_7_9) (LevelN_append stop_l_7_10 stop_l_7_11)) (LevelN_append (LevelN_append stop_l_7_12 stop_l_7_13) (LevelN_append stop_l_7_14 stop_l_7_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_16 stop_l_7_17) (LevelN_append stop_l_7_18 stop_l_7_19)) (LevelN_append (LevelN_append stop_l_7_20 stop_l_7_21) (LevelN_append stop_l_7_22 stop_l_7_23))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_24 stop_l_7_25) (LevelN_append stop_l_7_26 stop_l_7_27)) (LevelN_append (LevelN_append stop_l_7_28 stop_l_7_29) (LevelN_append stop_l_7_30 (LevelN_append stop_l_7_31 stop_l_7_32)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_33 stop_l_7_34) (LevelN_append stop_l_7_35 stop_l_7_36)) (LevelN_append (LevelN_append stop_l_7_37 stop_l_7_38) (LevelN_append stop_l_7_39 stop_l_7_40))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_41 stop_l_7_42) (LevelN_append stop_l_7_43 stop_l_7_44)) (LevelN_append (LevelN_append stop_l_7_45 stop_l_7_46) (LevelN_append stop_l_7_47 (LevelN_append stop_l_7_48 stop_l_7_49))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_50 stop_l_7_51) (LevelN_append stop_l_7_52 stop_l_7_53)) (LevelN_append (LevelN_append stop_l_7_54 stop_l_7_55) (LevelN_append stop_l_7_56 stop_l_7_57))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_58 stop_l_7_59) (LevelN_append stop_l_7_60 stop_l_7_61)) (LevelN_append (LevelN_append stop_l_7_62 stop_l_7_63) (LevelN_append stop_l_7_64 (LevelN_append stop_l_7_65 stop_l_7_66))))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_67 stop_l_7_68) (LevelN_append stop_l_7_69 stop_l_7_70)) (LevelN_append (LevelN_append stop_l_7_71 stop_l_7_72) (LevelN_append stop_l_7_73 stop_l_7_74))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_75 stop_l_7_76) (LevelN_append stop_l_7_77 stop_l_7_78)) (LevelN_append (LevelN_append stop_l_7_79 stop_l_7_80) (LevelN_append stop_l_7_81 (LevelN_append stop_l_7_82 stop_l_7_83))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_84 stop_l_7_85) (LevelN_append stop_l_7_86 stop_l_7_87)) (LevelN_append (LevelN_append stop_l_7_88 stop_l_7_89) (LevelN_append stop_l_7_90 stop_l_7_91))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_92 stop_l_7_93) (LevelN_append stop_l_7_94 stop_l_7_95)) (LevelN_append (LevelN_append stop_l_7_96 stop_l_7_97) (LevelN_append stop_l_7_98 (LevelN_append stop_l_7_99 stop_l_7_100)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_101 stop_l_7_102) (LevelN_append stop_l_7_103 stop_l_7_104)) (LevelN_append (LevelN_append stop_l_7_105 stop_l_7_106) (LevelN_append stop_l_7_107 stop_l_7_108))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_109 stop_l_7_110) (LevelN_append stop_l_7_111 stop_l_7_112)) (LevelN_append (LevelN_append stop_l_7_113 stop_l_7_114) (LevelN_append stop_l_7_115 (LevelN_append stop_l_7_116 stop_l_7_117))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_118 stop_l_7_119) (LevelN_append stop_l_7_120 stop_l_7_121)) (LevelN_append (LevelN_append stop_l_7_122 stop_l_7_123) (LevelN_append stop_l_7_124 stop_l_7_125))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_126 stop_l_7_127) (LevelN_append stop_l_7_128 stop_l_7_129)) (LevelN_append (LevelN_append stop_l_7_130 stop_l_7_131) (LevelN_append stop_l_7_132 (LevelN_append stop_l_7_133 stop_l_7_134))))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1149 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w10,w7,w4,w1,w13,w42,w91],[w7,w2,w362,w1,w13,w42,w91],[w2,w362,w1,w13,w42,w91],[w7,w2,w4,w1,w13,w363,w42,w91],[w2,w4,w1,w13,w363,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 399 [18112309305861213947,13239754523856725262,15577512811805765871,10934031379559340379,15671358574108055997,16725831240814787483,1053219704035417617,8218631374603383223,18129663506663764338,1053768548652546969,2204399261443025403,5206508873030507895,13528192862725946392,18139125536081747403,16983442663212256955,15110117423123774242,8967196941464618481,2170948015365415559,12812995051852382679,8268858169567703266,14030807283155890545,15527086930001899753,16680059499630394267,16077111458178889648,9804749116666787648,8875235258891217467,13817571159064390443,15182513039064821986,8048695509200351729,16101134113464037675,9130963295930317120,8916770710077516779,17849937663971093468,1006408812435732452,13742500852784397204,14897827490796844926,8269368402212212402,1891277709669593457,7978174603737036331,8295051898677960971,99482025028519368]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w366,w2,w4,w1,w13,w42,w91],[w492,w2,w4,w1,w13,w42,w91],[w367,w2,w4,w1,w13,w42,w91],[w168,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 344 [13239381653060153207,3600470546255300475,15488080820696477879,8264870058177970407,4479690140137499435,8410238669573264049,1041096188678064910,3818691237393131387,9417355655186426743,15855831831705163819,795935418229656331,50314438251371740,6632496297778351627,16406866002521208843,12818284543041616753,818259900210918117,8205756297789725486,13813913011626052382,12731884781922467760,13676799508689763259,13889014054571261872,6651265983514869938,6582874019465005916,2162766989465901883,3340296787565682187,12780946753155972609,2164892244642214368,16143999353800978615,5827507345039601841,14374284652615031921,15708115107946855885,2819947207741063655,8896728564966034295,16725839986927716071,4501268064392137585,1794601951488829307,4265539201054]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w368,w2,w4,w1,w13,w42,w91],[w39,w7,w2,w1,w13,w42,w91],[w7,w2,w1,w13,w25,w42,w91],[w7,w2,w1,w13,w42,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 399 [15914744202958063704,13248600250001374075,1045619045841788047,829245144408297055,8207942776545325543,17878465324794060157,14662445015380388005,13238468233158687623,9742966565237143671,1270288287175635320,13675667977099184655,1053219971971915215,16112117081121094651,2203835124597822017,13308388400878553931,7714185763994935524,5457963825775733579,5421301189076317941,14105702066491274571,10932835625967322131,14030885386107759390,8906916904012712850,13188706238537894795,12820001545231185847,12877455976365252247,8208174889379013623,13384020481921234811,2205834421576315842,13347653098187569553,13238301382285926039,12858383555993254071,11221758511177316275,7744919771188541883,13612546720112555703,8033139610108279199,12949955022736292720,4879570462099196823,14648029733801144746,11293242512404880345,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w154,w7,w2,w1,w13,w42,w91],[w7,w2,w4,w1,w13,w26,w42,w91],[w7,w2,w4,w13,w26,w42,w91],[w69,w7,w2,w4,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 411 [13518602577765964729,10715165205370345145,16824212163128387977,13202222832336483185,14391172810836223927,9072918295652031605,8896781329873661819,9819751283110410167,13066005488088293252,5960717203398269816,3110877379933947691,5959027788033884853,9202538061523397438,8628737831951666677,16680059071236920765,8462516000555489200,16085547805517903221,13195081094592289089,12814741485691542904,16967288631673927864,12326476299077071695,6882471697722645175,12907050636979940211,3125415803301786290,3135265237051291387,8266146969634700075,13232734554857881823,8897833092128372663,16656272639298637303,9418257598230295216,572342528989168312,3174599450471766005,13198972965677169659,13219385316637145970,5827515493495279220,8582588132505389947,8908097485036817291,16645558308851970743,4479800366258927408,13198690973374943921,13238022670411544439,8470824456629010]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w155,w7,w2,w4,w1,w13,w42,w91],[w255,w7,w2,w4,w1,w13,w42,w91],[w7,w2,w4,w1,w13,w256,w42,w91],[w10,w2,w243,w1,w13,w42,w91],[w2,w243,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 387 [12948054199052745483,13534372135253275568,13210530768070839955,12799498113579166627,3110840466269150915,2356159689732874540,1418883171368505522,1217011032656657195,12876832233203130732,16949358187135803635,9930366507944240632,9751836742708215229,7781237960220517304,3110698077110976952,17906553852116134700,9803821292381035557,5245366227962724139,9417282611880887368,2408083427151546411,12904558629234323726,4283969822776144051,4289051653046406667,12952268689275859230,15257027012688175379,8447370179459133851,11593304733735674549,15896538546185679163,16508804662373011689,1033506733478454560,16814746792711787375,3827482341060222918,2158044441592189673,17430371559479941445,5527197932539274522,15905512378771213820,12819810962473008059,644555421908712907,13512239224018054843,16308800317811923742,1980487752427984817,123404]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w10,w2,w4,w1,w13,w20,w42,w91],[w2,w4,w1,w13,w20,w42,w91],[w21,w2,w4,w1,w13,w42,w91],[w250,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 404 [1005100272990904021,3182728494264833334,16056100977275985621,18000623399700091582,1116821307977956592,17679666276859902847,1134237570555645936,6542257934669487071,17363060326880186126,17562529696275189983,3895036102099896560,5959930451559058932,3112817141790740011,12878021123489857295,3671329984623239023,4995442923335785515,14038492672717665663,15919060212899363661,3895036248032832436,1798111918638968132,13069092860520518955,3236730145762661058,2184744638367494069,13180677023475086891,2157717585193283248,7102153918231931670,6186911382143432220,3341052746109664187,6135347816019747039,6180447280250871563,6980371748594862255,8644147297779888827,3142434589850646059,4927710626547151845,16099599791628407695,6823487011944221536,3133919487291960174,12731880721905806205,12734978738874073267,815345861801324731,14186535367690160940,10817066521768015301,5829262885720318431,4295013139955834910,818259900210865438,16530729500609131919,16190973972154725633,504045057]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w10,w2,w4,w1,w13,w42,w374,w91],[w10,w2,w4,w1,w49,w13,w42,w91],[w2,w4,w1,w49,w13,w42,w91],[w251,w2,w4,w1,w13,w42,w91],[w10,w2,w4,w1,w130,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 471 [1035492310083038373,809332582581102061,4275389023594044853,13213313536747015589,16878459687274216319,6037809614229773266,13415001593837456977,4276883136713152722,1032931480149376085,16517808201531806267,6141727071630351569,4322114218556110139,4253401305604045819,13660466317574769979,14703755584200097083,7112686155576598031,4296702017106422587,12746791913360963542,12948059695095199059,4254559273205239728,13066549669519258079,845282394769923573,16193549924860431291,17502592205035974835,18089588335939029930,1216170958429151312,3174486884969657621,13524040695972380171,1004496994918138336,13498937730055146438,3179081525330949563,6128082706402582005,17678442590071235874,16509493563094775843,2118655285701761473,4490608389782445468,18211634179434597560,17927646247715899165,2157758528073778957,4435466189406791063,14651763462050233736,14415555599557546863,1035500179748662357,9031157388884643416,18229302436336203893,14587686398626463101,15689868028237141977,15906395093347400855,3122591443726325719,12266535635824414333,2831783548507451]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w2,w4,w1,w130,w13,w42,w91],[w22,w10,w4,w1,w13,w42,w91],[w10,w57,w4,w1,w13,w42,w91],[w10,w100,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 519 [6373429165109214392,9013125587346684037,2159437604950146396,2591771282584235447,9608272435376963464,13675022900314010079,13650937943208790972,14684985743830207371,3426320912580839567,6669748982302838415,584897266871275445,15187216943792096645,17569247891508033495,9010362739419086120,12452717836210349010,10321563355241434383,13388268471195763673,13631317974103081666,12877933371158598329,13818748979756841410,14539169767537468082,16860522468840424127,17362153578659040208,11280679431912004860,18211850155202550790,18211990205403798489,5835493595479129497,1093157119939362201,18226339254897803215,13818780820583210950,14398773096237925618,11684412915053919599,18147548242001097650,4248599773645170445,2850677093241046367,9036184307304971050,9358369917509795228,16649240309443714967,13819923804458755899,4299406278095777731,13663482425750593018,13675213226977533433,18267127414995710175,18147710381093414941,1089732432239388429,17561251413366480377,9012744718402595101,17562430089985757425,17561384185683663133,14540031786676287773,11229591291461169913,17274840312842506719,11167171897172179392,3425481686418037901,15740607902152771023,10128521957383200667,17859860624027024071,14776306653610155192,17931589417756895481,18145266504740890909,13667470345062046152,10357463434066123180,3429981060123580828,10199184949522262271,12433751580551552504,3425228071471996175,318330507151]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w10,w39,w2,w1,w13,w42,w91],[w10,w2,w1,w13,w25,w42,w91],[w10,w2,w1,w13,w42,w70,w91],[w10,w154,w2,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 390 [17693325623729953753,16092014640119211351,8205372383277503089,11227731137864076956,12636702126914838473,11205483200332600734,8799455213315264302,4342004381782360805,14428420499329842236,17001355511346068371,13517989218978021135,4325297925490719163,13167610306555683778,11513146214506809020,11277540818890128142,8934280685953854510,8880107936727772156,14031454594844637110,17431741097736626867,14284399774363396637,5403773693671865235,17343396505603772301,16792580652829125208,17994728219543845809,13167602209745914397,17791887698082985660,9358436173806659613,16113802482026241694,8870947909036577185,4286021644621619679,14662346682799198239,14044822104700603259,4295265311398349647,16797052193389919418,11055095421902756786,10352706949417122747,2577905604627068881,14479908270575252028,11095478183816682629,17503799164183767547,11152858244334152136,11425617909078564345,4259833189787007790,5222917411970467764,10352736708925865020,16244318463]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w10,w2,w4,w13,w26,w42,w91],[w69,w10,w2,w4,w1,w13,w42,w91],[w69,w10,w2,w4,w13,w42,w91],[w10,w2,w4,w277,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 413 [9159008324140719957,18353666864821509715,2188667145896977770,5768647888527371515,3110667318126138126,12907082521588589236,10511232185459740242,12406064518791914160,7198207942091615019,18249984329022291780,1005840886381117663,12726999608026379701,6901853478655492034,3121758366794958462,13640168502491853031,4255429664674462141,12805294452399094650,6823730469553091927,3132019908389705004,9304172882750560087,11664137585534301560,16513427760752326583,3130251010010084723,18192286842445573115,5829777256932118103,8193534200464243595,13767271345462923487,438275252652075870,9358387895281851893,2158981427841674096,9417923141628406553,8895383079665478443,13239264450418171771,12817098818693685111,1656246603367518899,17072109220637422870,2355581639819895733,13203212178662928933,6195611662607413475,12867311055866672443,4304759244789089203,8894859641183623613,13275297970772948283,266015522097034627]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w145,w10,w2,w4,w1,w13,w42,w91],[w10,w2,w4,w87,w1,w13,w42,w91],[w10,w2,w4,w1,w13,w42,w377,w91],[w155,w10,w2,w4,w1,w13,w42,w91],[w255,w10,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 492 [8501231421492540731,6033655358587518283,5704784723662849835,5828325078046635352,2669315572309028076,4284959016562504229,11786447625281420117,8626495225247128202,17362909167755819790,13165525530633001130,6006327826516408150,8900737690011324753,6293212580316951527,9816191292773891324,8455872908109892541,8624647803886107381,17489580383279018677,16534245736808332164,16302164926904698224,3199293149225479328,7072096882004795915,12766484673261206528,5268642771943465650,18135919814246265322,11140730006705842860,13075481766555015869,7395670010899903410,840921040167156330,18157452923670039355,12747785904190126907,12878671459521387475,2945006374213092274,7362306958502448142,3146946920495319852,7184282311132433467,13318186115482467131,14703755584200494275,3115131284510669996,18173535997349264443,14542056483740176051,15843603908225126335,4289807664773987483,2016604965739117482,3182685302040566540,18175698779492903915,13597134249856339548,2161674804785808060,2232675650521300841,12413235885545037300,18070741345155141519,43]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w10,w2,w4,w1,w13,w256,w42,w91],[w131,w10,w2,w4,w1,w13,w42,w91],[w2,w493,w1,w13,w42,w91],[w366,w22,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w14,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 412 [7740504745753097137,13317338390482598715,12835506000450248115,13601912884556056784,18134011852787432211,10511185184110148411,14270777761803252663,14743610608884358108,6292573671014534715,13406718440131180075,2576038793299311491,5474865248511285802,13210601256493243354,12295093866252467362,7755447307463637819,808976103807597419,11597021696480840482,4268026764195573565,1084989904719097002,4513666484887231994,1129575634724577084,15905512683428588538,2934544522108779451,4520447572819699998,17360165171141262331,16324174446700968795,3137634742803351473,5961008758932605820,13384954591084227484,13849117208790350008,13245994451704659881,11258483925991518898,11244972671113768491,3142419811118790699,16335759649467971118,3164671452663538752,3110654608770512427,13054914651575177909,6756777533580174015,3151213200919999964,16436183643340334142,13113165758516121169,6128082231462538335,14219488123044282847,3110032358807786949,124430]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w21,w22,w2,w4,w1,w13,w42,w91],[w2,w4,w494,w1,w13,w42,w91],[w263,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w385,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 292 [10703829202270366620,3142434106022534158,6947413882442613551,4675497460670215068,13127477608635436587,3142434589250380002,3126310378798232590,5063187460065696811,3126257623460918381,3110856130475994091,13204039515257973548,14032005592088693730,12747240264947184317,13238022670411621044,18157153787098919602,3101620237077576491,3124387819522040498,16658299843314723676,809252700420432565,845282255986953180,8133699998964309003,13898304922818972427,3124156865801732277,4268052604991003435,12876831338197429244,12732767394467263155,39392090125284784,2164857067721376223,14771874998982135212,6785776946444808416,3370349399965348834,12818067161862028046,2936873750640862178,8088595230]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w2,w4,w1,w13,w137,w42,w91],[w2,w4,w1,w13,w137,w91],[w268,w22,w2,w4,w1,w13,w42,w91],[w268,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 377 [801080762309770795,863296037379050284,2173843387731094286,13478108250679553627,13478108253330848523,17344963827218451979,17294999437571733773,5827853496335855771,13766303522802939659,16126772185962426554,13812750822779436737,792880648324952768,3108504239913919,13886222475440742605,12813267662275653813,13600604841852137696,12876548555290642402,5022702216544379568,16337848545155361540,5022702216545022128,5556864369379191556,17344121586939079467,16098413695656221981,3098673013336356561,3110592247662809311,5237936351766850315,14542063585732444393,2160210527586826703,1020982184470669949,3653186493742113460,3652950422770999990,3687104228317466155,5063187498760614582,7204690589348279347,15122891581178470883,14524354318922660792,4034198073096392141,2498686322751189663,14780234241570464412,3101925448317416115,16369455021784013867,4484599153271095139,16423489074625568588,4942997411019572323,18186629370023724003,58267511681922700]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w2,w4,w1,w13,w495,w42,w91],[w22,w57,w4,w1,w13,w42,w91],[w22,w39,w2,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 313 [5634771434278759979,13097360737858601772,1005497004284848994,15865016190627865817,13487079306142923563,3121243829777490660,13813485835550872247,12878575277480624050,16369230814659682992,14687012579220570114,3129666126839622558,2499498822686179174,13646670120376205344,13970443181361260809,216189254054456834,11227983614289100035,16275738143314984201,16112711354772163540,9087683978842867169,9051705220074960352,17717298914377457533,2203026764684967453,4991471302138903483,4333100316670093643,10684425538958732866,10513857425767660302,14920030538493452105,13401620258890931858,16797575088143177912,2158629526027604165,18175468179550848015,2161658280281235372,5238878835247450927,881582875273433311,60]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w22,w2,w1,w13,w42,w70,w91],[w22,w154,w2,w1,w13,w42,w91],[w22,w2,w4,w1,w26,w42,w91],[w22,w2,w4,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 450 [8882100181600046731,810694259686179049,13342929543036083860,2203463858399051586,13369948743400849887,11095566100495010200,16089313130485627387,11549679452600353777,16820696090157642207,13326678015208267249,16828549555300206776,4939218388511201456,17428818820266462859,7752584687301373593,17358134382421588889,2611115765016278088,3522341798848766914,13812796463947461468,4121876737940913055,11353820509331362015,10440358518807114510,16398484297274593507,17429985118217248246,14858434978240019616,12878241231973060140,13744619593363586750,12879942758636942002,3110698843582968319,4518185609507025590,16087736564172139294,3110634882321661584,17425186444931964412,2304483926861401885,17518768778469564259,16793352057690121009,2158430079553540319,10730122948958609406,16088137279358342283,16108044259973182449,6981365512559345296,3314633794859692502,2098168364813542912,16118016941324632799,12818120207363863554,13308386238959399790,12876723631048835762,13126633401852490430,4518467084755006130,17489927250400455454,17740227308044930865,3683717938720505373,16089308581835879091,1006753467643508738,2158407197472109801,18015207662264645311,14930398905576632365,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w22,w2,w4,w1,w13,w42,w211,w91],[w145,w22,w2,w4,w1,w13,w42,w91],[w22,w2,w4,w87,w1,w13,w42,w91],[w22,w144,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 446 [6335698951538011136,17345066588603890549,11683108203392318493,11796857546998426402,11592330565693449146,14626477432440368634,11957583808335330474,15261180268036991162,13898284433916682081,7118550602384846794,3144254311807756028,13451973770560582187,11004750203708940527,1237916651463686554,2390834368616344746,6335698951538011136,17345066588603890549,14572428191507844267,760578306389785359,16085818434440178378,17323665926068858865,11597026756013273389,13457010475966609062,14538387892570015414,14363512717599387130,15861109168995609658,6644445245570666975,13386720146177061724,14974392666162182863,4549754797081996351,12436894380530011698,12402664861614525129,14812584911477719267,3702290893264133680,16085384506384591916,13971064542583795970,9418532942369405647,18188687960961489963,8455344936953039739,18165482261054472989,3874717927844266463,1359978218886266012,3714216232390478007,3182975666558860332,18185813098418384832,4544115470420197843,18173051418319991581,1026753584164506636,2104038992825671436,14128601255297166835,3824946751]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w22,w2,w4,w1,w42,w377,w91],[w131,w22,w2,w4,w1,w13,w42,w91],[w57,w2,w273,w1,w13,w42,w91],[w2,w273,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 357 [7113640306008591916,3101338757266322987,18089547015574503179,16873628305598934960,12381231805282480,1130596688493296427,12955320842680213050,10063760359330352808,47854913025784074,63841782148235498,3110758787013872179,17274306318767366834,11139856790276930208,1097238529135388857,14317192818286838586,12799500718402309667,3948514163032722227,13448790121523822799,13699370225268665507,2207014110020647434,17578452934637838131,3369222546816645683,16192605464474553308,8939094581636369152,12896940419575320075,16325599877471870623,16310667763304495507,16149386764032860677,7853641917838527267,13483250283773473506,17431670389431065614,18136533490041718813,13901406776084652333,13475383594255764413,17848366614700748830,16342291447415709836,129398504449]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w2,w4,w1,w50,w13,w42,w91],[w394,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w496,w42,w91],[w254,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 434 [3340074113627274075,18206429382248364882,12980182957337850032,13501164807924628387,11940109188731723205,13428417071367434416,5827855599520078752,1031523374962237214,5963581135152024331,13813959717114011406,10533345562062049887,13838154328702735813,13203190303836339215,14827175649982002111,13674542258445597565,12839185978927874272,2821499716975226999,6595341840124738315,12066189534253497147,809305476645454775,5437453659400807354,13238149732605066096,8105201385197734773,795860648474409423,828803116169921255,11723637474572607674,144293172258581035,3143706057167085819,14186405508715754170,13478641311111232269,6605191862017892363,12682335592435811274,12682946614822816448,3171309272078090416,837770710471473931,854570377509798064,15855779811071605515,3173754472825228252,1004549775248371723,16551772847631698792,16190968682215760816,12961441035156841393,14047542744158941360,12960723882660115424,266474488288]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w153,w2,w4,w1,w13,w42,w91],[w57,w100,w4,w1,w13,w42,w91],[w39,w57,w2,w1,w13,w42,w91],[w57,w2,w1,w13,w25,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 452 [14581294794163370794,15878491325922520525,3313139423454583418,12881080031469821922,16194857079878234032,11797807438624961968,12731856123886837242,11940092249462846387,795548600128808378,6605192549371718235,3665747509883372490,3311219651025874162,12682334308952431427,13056743722990951168,14250132190398226608,11246297079844553653,12980182970315816206,17272329016023096051,15755214056900436912,14501517777952546507,14425838242206699214,18028717901235578617,3313025818436612909,1079688730000925379,13682830643532742589,11078179157450108409,11042752705703461599,18171912061070801881,17600875708919718957,4818635436704355373,4818724313558284967,3313025951637290425,4300213850830256804,3229013839592467503,13487070133465260731,3369223564715602658,3311239293021990386,13426837583102534388,10063222290963281332,12012708492301677202,2085986554411608380,17374498353778867753,4779127420091303213,12993693142819876338,3310957620786028317,5971535967315407989,13869694886701190697,13487079881769233922,7712045888728248834,10389413471998350272,10656355850583519458,3004532079350459897,5971733366374801454,16326078811456334890,129388915122]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w57,w2,w1,w13,w42,w70,w91],[w57,w2,w1,w13,w70,w91],[w154,w57,w2,w1,w13,w42,w91],[w57,w2,w4,w1,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 393 [827270399659127010,15143679962158992267,822763911350304043,16325599903241674394,18013043576949236373,3323852504389190701,5971515618814702091,2513059310047726379,16310646009021729566,13427746949769961652,11581496380246132912,11421655452521007979,13344079996619185966,16069381218314615711,3314177497099009106,3312839668703138037,10561612788537048854,7124423301767815058,12878932816093699988,1019698882607737766,17449547836263955451,6561233113095594643,3870767364709796475,17704373865300734922,17431530515398511298,4479214787119151133,17595161610102698217,2631841570282759725,3448591197091226335,5489847583320780332,1161414335011151789,10055130671114989707,3173295493828923872,12685281618289549356,12421735916371662080,1347333865751130336,12723196235908262758,18117900409999745026,16072787142572478710,5971572668604572482,14045772775777709552,12685605368197205806,5622866184864411129,15744303315679142623,3976099990697999066,2626406864206695487,8277576375237210290,124968710]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w57,w2,w4,w13,w26,w42,w91],[w69,w57,w2,w4,w1,w13,w42,w91],[w69,w57,w2,w4,w13,w42,w91],[w57,w2,w4,w277,w1,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 413 [153930644350240256,17501036719461075742,8277340159398297735,3142181714273713672,16070582925278753835,3141029801355511777,13126660503095870128,3311442366974648418,11177385974760210599,16178882653478040731,16090811983375838709,3313201120534269042,1202655676182225127,1079475274812688288,2455285245503790945,12835576356221812972,12721279268474182416,3311586123807983537,16153286154446196834,1014069339980952368,12682894740699898155,16256606406535220738,1032132460011662833,17299417463818054672,16156714179205539885,12754317600023961616,17373112029844745058,9430306758494087213,12686649508484534535,628447726013624328,14916769955650396204,16168251602039386394,13126695687467958964,1288299071081406562,3313770292739052699,13745234600391664280,13812787171054039264,828856603243139296,795830828930362382,10511153298270981115,16408657293886751666,17015175452826939073,13848220664909972059,10821572575700632078,9430359546086338786,8445482440408586]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w145,w57,w2,w4,w1,w13,w91],[w57,w2,w4,w87,w1,w13,w42,w91],[w144,w57,w2,w4,w1,w13,w42,w91],[w57,w2,w4,w1,w13,w377,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 398 [7939761463396018722,16120685378780466729,17041108080134073474,49727662403049995,12592876743703568570,12266402079855061563,13419464847683805663,16351482745663177379,3310435095233617665,17374638591495311400,12758859231045679149,13189754041273923270,2661882057127076256,4236413315723701749,15154347062695547373,12824877446948138483,2589886108248512975,17924959754264371679,14045635185462973485,16243434019652444462,17366186655783202288,797138317624682797,1909427221720863243,1016740234035126062,5905787976112444127,13284029728668996065,18126139019955323056,4543611486327315707,17839566324078923465,1292781659735746349,14662432818636851979,1032854245213814651,15119098507576243567,11957370496369411523,2138679834229930591,18283973744786152721,17960255455806575917,17960115817908723520,4048172907870564160,2270623294140821791,17983682042318926299,49552706257624913,12876356672619031563,12592887259653518080,2467412620410333739,11725758108305318651,2967360631934298667,1288594908724259886,2440986949212565979,7712]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w155,w57,w2,w4,w1,w13,w91],[w255,w57,w2,w4,w1,w13,w42,w91],[w57,w2,w4,w1,w13,w256,w91],[w131,w57,w2,w4,w1,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 414 [863296930450246411,796005788036238124,17573255487122617068,13343588317822888237,16194593387153637602,806338615119491779,14032866979657728179,6421556596823012798,3115131657799327787,14362787553560226875,17504407352912035886,8277338432032777773,3313766231393115659,3472469590729883801,18148370347126399211,3085789195666440118,61667702534381250,13118423529799420683,1135025213403831046,14992021493527872200,17358609280035663347,7398676278749980957,5056962114415157147,1012011254098991872,12745377543992939231,17009581851954458125,16191353306252976306,6632496430651738928,818541722275150603,17031466053901544459,4468617092423105371,3403590049877134091,3310968322929058748,802463309768092821,17504407352913215177,853764121243672770,12685245222196458783,3062693637283250400,17573773498061617934,11736373129661049133,837879296391069216,6674528930620256442,12592887259824130827,12266402101329898043,4309096225133289951,13992338670702181290,2266119265485594158,369033327049016031,3539189099147227]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w2,w497,w1,w13,w42,w91],[w2,w4,w1,w401,w13,w42,w91],[w2,w4,w498,w1,w13,w42,w91],[w2,w4,w1,w13,w402,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 306 [2731957347845716923,13746652642312055070,13748288719641620715,2572148469437411819,13957186083775871774,12890774786667602359,16293526452449966931,14901784320453764019,2174027762132761389,3369504073294471916,14043699342281401678,2520646152770096722,14219488076725681147,17036591712621123013,4322063918172932923,15919340820959978110,3369461267585313714,3187227124123757710,12896917500333372987,9490706975145833007,7053233449478289015,194695693976658462,12876833329070680891,4263566610510383887,12888214632215265835,16337702439455210283,16096607098449571526,16408086185555399586,6948543784729829968,14049875904803791067,12949471489014018994,7715]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w2,w4,w1,w13,w42,w499,w91],[w162,w2,w1,w13,w70,w91],[w162,w2,w4,w1,w13,w26,w42,w91],[w162,w2,w4,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 390 [809308890498777826,13996689958475881531,3300801835298479662,16351492393719939771,13046430171217880593,4259892539447130995,2189791424201243436,11016643778105255362,3297351113596133154,12856407893254808315,10591097410361354534,16074933524874785054,6706390334516119202,15319607603660205553,2174010324513120069,1781368383786289920,7002084861910784695,4260724942327423711,3542973065932722773,12746923498197953379,16261109582836857711,7795382324408970177,1159326027939180818,17368889394933587982,17393431494351985677,2387946524880394797,1009203024368287922,13309845202286287025,6944896069371571208,16336355840991767596,4806098804828187408,7112879443959360299,7112875617140015147,13565205676788432939,12327484770016519184,7349980557538477076,1587061892550927071,16076740161406175921,770398523273114048]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w162,w69,w2,w4,w13,w42,w91],[w162,w2,w4,w277,w1,w13,w91],[w162,w144,w2,w4,w1,w13,w42,w91],[w162,w155,w2,w4,w1,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 344 [1950493018229498225,1590545323981347606,7003432638701317121,16213487551243268785,194411433383080626,3126261214010354446,1631111266552583696,434034482920808705,4259878246970037766,4260974667044729826,12732731349991867874,2441989191404479423,2516489846690868286,793672255089730284,6990064768493763387,9489737938705977361,1637725959705727547,3987223572140247931,13388557128191521276,14898204631955525567,1202615217590115774,1017163788982993122,11736114674850259229,15793592429100863000,2458318552441953713,1018599537937361707,863331080405721644,12948887687030520827,12732718142969746352,3115131103622343347,13991341724216242864,17726699112133058094,12781323400898861613,28725523021750045]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w162,w255,w2,w4,w1,w13,w42,w91],[w162,w2,w4,w1,w13,w256,w91],[w100,w2,w96,w1,w13,w42,w91],[w2,w96,w1,w13,w42,w91],[w168,w100,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 404 [4279461099121356210,13165910789383940864,7111943326701902701,13814340807116499931,2216384213122067311,4254607364180787423,3099235962579987890,16095098080389914667,16626405013128075938,2188990239559175600,3522442601080990683,6639926674779487010,12698808453603181538,2442006188615775152,13898931220555096812,1025425460930027054,794323199010214065,13674026541013557307,14648852763657689020,6570182037935862907,2453683803017298356,1039089825469747772,11033240649370332155,12819886863286865049,3311809816262448102,18116742817797892491,18064746588948471403,4380679393690499885,4748691433058962748,13741290803526712380,14318840726437479142,3313437555246128797,2588356761872153595,2016221115120860091,14042077592844092127,16623316319875244467,14436790113487564274,9707148419669947129,4073157177583204408,16085602760035828659,16698423315910920386,8613306008604538752,11312213205524340636,11293952512366797212,9861129598659366072,17575521334204079118,15581643879980452909,8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w100,w2,w4,w1,w97,w13,w42,w91],[w2,w4,w1,w97,w13,w42,w91],[w251,w100,w2,w4,w1,w13,w42,w91],[w171,w100,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 402 [973020171686957288,8135846857968318620,1003227329566138127,12745698084680556302,2160260801401838780,13098821749548211369,9354213039539081471,15470096578912317912,14676295023816578736,940632038882530015,16112925284683011711,17354008595656471506,9020130417940720941,15406743616445129651,976487206777898432,15568604290695680735,6896519758547574609,16077283450310079836,15758340414017239728,14187778671282687473,13500584266009271389,18211634179434597560,17927646883371068717,17646748269309122573,15195101222226214189,14257602507985141340,13814036170971351890,18226348846371658847,9286418621750300431,7714252233542334605,3520063071869528476,3313132254071280351,9051124941633211133,13020715538271076927,11265082135580477900,14920316699266657784,10204202577868413385,14752870721592222431,11280845062990842569,10217380358399040648,16347958265694243693,15552010208138898932,18124108937343587287,11063492069162338318,12266460124661647467,18112453531163146299,9761683587852973960,3310374833064114332,940707900167228814,6907106328205637662,9282173977012072656,18078257313960463544,17359351460410211885,2449006125]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w171,w2,w4,w1,w13,w42,w91],[w100,w2,w4,w1,w13,w88,w42,w91],[w2,w4,w1,w13,w88,w42,w91],[w268,w100,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 409 [6655326271409976775,13525637596797846711,9143115877487991931,13189761769527520270,16680057566793260159,938428471181184501,5436381441042538719,16679994328796672231,16251775809222047670,13899021117510594177,3310379650773762260,11473413607127780780,2246716637584297522,3101867623025006093,13097413544442571789,3520181996317816271,5561714619021470478,10858414791875539171,3761432099865701876,8011326902280450783,10317174943879583795,13399017162276052019,18098575316886993571,4666488653012136955,17276572953393965836,6633300396523532976,16096985701492143555,4483211242250615602,13775935443701915468,13032375183104597811,13496670972745072315,5373039876439405638,3311058264383569460,16969495105938256879,6918619727707012789,17501878704355163635,4463888614830579773,3874041533125321264,16369515096595162107,17900519461918197424,18058373725213708349,3130069858025889853,6570176383531496115,11312088545225918916,6981469973629166303,16098620203908173212,12406022844926048515,15479629360605705116,4463985548109628212,9706143560608]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w254,w100,w2,w4,w1,w13,w42,w91],[w100,w2,w4,w1,w13,w42,w174,w91],[w100,w2,w4,w1,w13,w174,w91],[w2,w4,w1,w13,w174,w91],[w304,w100,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 461 [16806145023798880827,4301005761090597808,12266412558121154104,14317751616778484699,11307463315207601347,4464115891651076831,14708258351657728960,14104626299085273915,4380892187526456540,7481559169697291580,11592895378029261750,7552771977171299564,4291124142148631452,4299264441032850189,2210197450737113306,18135914128157072397,17431811538833750587,12208029889309892669,16085798002730182329,12145551292676046595,4195343471704852698,12515761593642703757,13816959754146872078,11690256172999024877,17996613709672016909,13893845341780651565,940563662995734009,12518558963893436639,14616747024127269901,1054082065022759161,2886227824276646413,4464133831056935484,11590482291361446433,4340524202027817485,17587646920897322765,1112738710041874749,15816991470941546715,15784428032653856219,13451611157023283981,12601317643927825069,13406440019855276715,3148265644352258733,11618707725621574430,2173756563693179871,12330329667169016593,16075614253154885595,3434570014846233875,4466000090496607932,161565622476704481,14617292662356194218,14041976036666516430,11796787931672615375,11593304633408986146,15826688037206401978,16085798346232678971,4457397312095646243,170]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w132,w100,w2,w4,w1,w13,w42,w91],[w132,w100,w2,w4,w1,w13,w91],[w132,w2,w4,w1,w13,w42,w91],[w132,w2,w4,w1,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 437 [18103339501248784955,13165060651504852219,12948758652218033078,13816959754146398131,13601927315429110717,12710847929516610997,17562280237479276723,10176793530840322621,945258749989282742,13602714533324602171,5709381537501527235,5926157477003183030,4255211410323946342,4255194916288084838,2364628218605931835,14716421135377567035,4255122153387833613,4255194916964416269,7880116329449786637,15398049903831420429,16112767919467657664,17996613704368575458,4268229433355571261,953527524330949645,12889547753026346908,980673366904879971,17644193864871590715,18214848134889894461,17355959097133680228,18024495776333237729,15479503022368731709,15423999131447868912,13096677877180358871,13673128308151205808,13884804018921517232,13886583417784548813,18094912636663300274,18089564818219207435,2178350629764422651,4255350921451508191,3340296787562543883,818263198745506783,821045695232422879,810096531589716747,807056862220640014,12686089899961191435,17352897893807885056,12734632592113641485,13493697033972986035,5998214944533494539,15037531253474844427,13150756159044980208,7497916916523316149,938502459486166843,6620843747904785723,9456989328790912543,12743639792391442267,17956941375461122549,17348778338677662525,939705167745230861,11013616]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w39,w100,w2,w1,w13,w42,w91],[w100,w2,w1,w13,w25,w42,w91],[w100,w2,w1,w13,w42,w70,w91],[w154,w100,w2,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 373 [11221232209557560249,7753504897029564859,3737757472750803214,13285174245889609375,10035348544179482100,5674339539015103199,2454811389078752651,17308423474673926716,11353326818329064253,7718780752689533129,17875980923080493374,12917413606035039293,16624268226364456438,17502877404446342210,14631750145594324029,14086076544031960187,11221766962116570674,4464123211662023099,16071134712604402209,16400634201299662899,16113802482026221203,17959855304248041266,17777462809130009661,3667814536371213373,7751793068633616873,17851337527894664889,9736211588169276717,17500776143663692747,16114077072616847580,811278999763430915,11221206358916412383,2204152939881036045,4818638917887697375,11509405926370323952,4466519556730285051,4465947187823496148,1530653249285372660,4259960105236607465,7725148849328310948,4497874361680912174,7772363981048223417,18116849965385673723,13343721037510545003,17497293570324882886,17650415333625777709,17513968960534470445,4464126145771393085,3719567703835664210,16082892085916152729,4465129774502507859,6043615455854064517,778428431418]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w100,w2,w4,w1,w13,w26,w42,w91],[w100,w2,w4,w13,w26,w42,w91],[w69,w100,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 390 [2030544791181167411,17860200768519016219,6151404672731242420,3310937249389732575,11253418170459747167,11264925252456305631,17362852100934929749,11690765882554925373,13599941457352015344,12407965765740474866,449790154558726955,18100529550897275871,17636853580578374367,16070037489826140096,10860830452897493315,5480815041908466655,4464055920717935667,6214391770627760950,9431512053092597238,4463966833963580915,12349960526093040534,4464147217224852447,17743605519186353382,17418712655852781795,10055342750489127981,4607990795849380547,1674759016907811870,3980604225147225372,16117065018188750598,12843692927204850451,4806101882212924912,17518777365132684075,16096743763168937789,3115984201151853634,8349467846009734115,16378482767492412517,3703048730463564611,8592294411154743086,16084209411617447708,15598353046997711475,8349564340080688624,10264793838978578573,4267217184163982187,6644444921828228010,9347134975741322076,3311637960821607307,8613540966372138941,17357261357512930092,9417919294600167997,3135401661538468536,14028962647261765427,4890773183452471172,6043606619823751986,9502422811145091127,10517280723075040896]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w69,w100,w2,w4,w13,w42,w91],[w100,w2,w4,w277,w1,w13,w42,w91],[w100,w2,w4,w1,w13,w42,w211,w91],[w145,w100,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 414 [16102682306376097656,3112817166034793603,2036784045970289455,9764894034274153292,2002744987628621366,13020152040696038111,4463175819898665144,4466466779330502401,4338056113617330482,4481841066075177771,16371414459671129590,17640111416692060851,4058833104665856781,3224229602855739310,10163229336097573902,12123113751226605371,794428441365252923,13971204742008857229,17560590150783972284,16072849439000868925,4293816922059028290,14757285306897249977,10754024422832344635,1034735254007855675,9287469608153774139,15797285574224536504,6160588707505360586,13312889678299200519,3087285691133148656,1025668693042733730,4463888363959237546,13671305571007659000,12318538985696410787,4327582837069232747,11797188286083227452,11807272246107180603,18280931728141401587,11719111449293625661,4465822787832110861,11859068165285456441,11762060185133738859,16876019597675172831,14900964052302603714,16070907798418492963,832055604893237251,17916368942787671007,13419506999363693074,17565100581498692541,10149851014253532733,16901125033141722075,44464]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w46,w100,w2,w4,w1,w13,w42,w91],[w100,w2,w4,w87,w1,w13,w42],[w100,w2,w4,w1,w13,w42,w377,w91],[w155,w100,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 435 [12948044148829272843,13815266000865182640,4255501110820716467,2178391702517803883,13670557780920700508,6335699136958488259,12948098024093409397,7553578623318601904,7152806701465022011,14101808732501167308,13144410682377356236,4280285487693530035,13669233471473474619,6043745212822290662,17684841845581909944,16085981418701573421,4413456428832782578,16108271755970469772,15577506302630739491,18124899290318110654,3711988501011758808,15655320600190271469,10655321465454254286,6070276445111741337,4464165339036347243,12195170608989760293,10201743636345623519,9983511239730361311,17903565497104808138,10518377435702171709,2580214314361108675,3657482532180380174,27034108511171267,12261950142044873258,4818757292633279019,13473555883407384234,7718786254190087743,3730004383407454633,3725386317753133667,4254674184426437214,4254559194290404107,4268021544057023388,7726785613272294367,16373825673512303467,14065766240248456642,16123428642743003358,3184924811932281880,12731873718872902444,3714690326946589490,3102474040347933499,3522866880148922316,17547781147748938691,3725391221102962493,254447062814]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w255,w100,w2,w4,w1,w13,w42],[w131,w100,w2,w4,w1,w13,w42],[w39,w2,w1,w13,w271,w42,w91],[w2,w1,w13,w271,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 386 [16369528787844148275,10859074164488880048,3523435468337050475,12889138766104246814,6862674853370918590,3314054349252799986,3174538502632293135,15930322234908735686,12877681116569365171,4481851833568457446,13205643922839921334,16624004342821369526,1054373826965937713,11797754526096423931,10861044491322342395,4466061519753505387,12962989455708512090,15194890953274148534,4466149020914546905,12748014044075494720,7726887693180878323,3691625812179794478,4268230448723999291,4353691371004732346,18402797907783335531,11795921648767448893,13334801409634415546,6826203092476465387,16983653343433571211,16792813307081702176,16797905345130174641,17416744334232172721,17416857766899448381,16324295053690047394,1061455901333963953,2427924773498041314,1975688372238266907,14493742425501866859,10074022352754019231,2514185068328499483,12916195710300536313,13376781520950128878,13312016795146502584,11808346946902048248,1061664504808521931,10077435267698081675,1953168886341570316,17418743187004043490,17344451833020348989,549591869]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w396,w2,w1,w13,w42,w91],[w2,w1,w13,w42,w128,w91],[w332,w2,w1,w13,w42,w91],[w170,w2,w1,w13,w42,w91],[w39,w2,w142,w1,w13,w42,w91],[w2,w142,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 333 [10020152910810954683,6826097745492687803,16324310097126929375,10082235667440148113,17891530538543788514,2362340077161564989,3240810066024042782,11471758945559461417,17396066111142697309,14042939686275218237,17392228026316341805,12961199386576005949,1061683196339804860,12748478758369751778,13535553199921676223,4520220111418941198,2965032237201025970,14114048401812351262,4463878787548705971,16106200231701334876,13958838539804944323,13528738220472016416,10105498033965153215,7714308974685307871,16625437276644142011,17634904131334173873,2171270147046362173,16983609372500242027,13901402478337768336,1061478333830720432,16038134916918785714,14188236367529947618,2932319174963802557,9563037252209245294,7731390962470505228,6803564797322249183,17982795783562314719,4818744819265358314,15856729931433873967,810068218975583244,13988694872987720572,17497574747032434631,17449210282138680637,13972055915066252605,103815755723296]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w39,w2,w1,w13,w26,w42,w91],[w39,w2,w13,w26,w42,w91],[w69,w39,w2,w1,w13,w42,w91],[w69,w39,w2,w13,w42,w91],[w39,w2,w277,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 475 [1958656006568457291,4463431368988904427,14114082301170109275,16570701453618334602,10087533150293953346,5971650946647539189,13081628983481549072,5974229225340925272,4463319826581607391,17921312817047201213,9839183477021913395,15267164519987726475,6905107906289816158,12790520075980813675,13740967022040918849,7727609344969719473,13564263441455374107,3744940812720151308,6133407880855019332,4702847952410193396,10060265300511945740,10029021571814507327,16419856789362446092,17680637338659470835,4464488177232473661,13023214728969969550,14828304898306325428,17634208901630769341,2370213801741758013,7731390894444950091,13020668152310446155,5443231263793394408,5442007173847288651,10037199182385988939,6393058152260143940,4578851001299055605,13020281132750779571,12793346346450204756,15874040019457444744,4464391367193037707,1493558578822463422,16106201363325956427,13309310400635125219,13022619979642191345,5439009081538115774,5443941413388862431,5971644757427699192,12793398615919771922,2225867885824752584,5466292090725671448,3369305785613660892,16324209396318617074,18320067935882402694,14534440587925698907,9359101447083131635,17634044112283687740,12849485842344513341,5441675141341033653,13059916974743436789,9359245227875587252,172304686043]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w46,w39,w2,w1,w13,w42,w91],[w39,w2,w87,w1,w13,w42,w91],[w39,w2,w87,w13,w42,w91],[w144,w39,w2,w1,w13,w42,w91],[w144,w39,w2,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 396 [16291091676647927490,16511648349046541136,4260987256016647857,14114138500788830946,11185866520643190309,4338160450156690492,1526198164869430491,16356189682949562853,3344782865466700977,1039166494850575324,12746507657761540939,1030037052683760614,6103707127291704505,14609893471778984975,16623986751385243850,16082140915576648884,1029974083013751795,5425548196183745714,13020123449912016373,7734060109406712148,17572815308624032735,4680563890521826997,886044105637653355,5407762389850104799,7716570375359512049,12974660471394393902,3310358970694168772,7733874589894119749,16104658923362929438,14763889519337797875,16098984044677512688,7763992388187895027,2191866425867755310,6392031101087748325,9606831260673183320,13295947542440924856,17387140646334410982,16538693836278049597,1536535669749124226,1033591886975513041,4464955553190973016,10262573326042819407,16419946068424623493,5709991174950729096,899665458457705579,8938602089946063839,15815584125902118875,877953386422214251,873253304635602591,1661082693262299]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w155,w39,w2,w1,w13,w42,w91],[w255,w39,w2,w1,w13,w42,w91],[w39,w2,w1,w13,w256,w42,w91],[w2,w308,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 343 [12818088130979244978,14741892624696064955,2643988694994475964,7771805916792523550,14042834016288861019,16126877497516887598,12987408519475763155,14286507763551100712,13604598200969448883,1288799751723213791,3383294019008984031,14823806796035187339,14680521756306578987,917356684197880004,5407838835244093119,4464487852709569503,351012552027360398,13310020107869302192,12747073892551180726,18280595431776895416,7717880974974638909,10038458160928113631,17777074732812700484,14414910298956461117,17572883004787493040,15819789156642322101,2503014493276847243,1962991235726631483,12830841056566948322,13779910841461816107,11482837658288894912,5971537105422947268,16072852225938628137,13021518127129631203,12963244163091181917,21943746797877429,2659008748602663106,14504963133492923275,9529046313612512159,10078083495512216777,5617089010968792028,13025730783111711520,2648850155052370820]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w2,w277,w1,w13,w25,w42,w91],[w46,w2,w1,w13,w25,w42,w91],[w2,w87,w1,w13,w25,w42,w91],[w144,w2,w1,w13,w25,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 337 [16174598585753571552,14284399741440306721,12817856065576111651,16149953008765709243,2644244155440236208,2315672813748056190,12836108720071106590,16312196802245844524,13527439040384609280,7718609021306940338,7189916294861729899,4351007458821529723,12889868253479699398,2162540274982043063,8905788786335134946,16695375396962015148,4890745832240607986,5436621981144639161,13527604606954867595,13164157118903777463,5438017061869467319,13248318482886680443,2175492296708372407,10262431492725747307,16626366907612646577,9779765339421355056,13310591338395974587,13596517004875455244,2177416463579002806,5971523845248219980,12962237598503124410,5421761966861220743,7740803184559094651,13668959995744381819,9109510187403558071]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w2,w1,w13,w42,w500,w91],[w378,w2,w1,w13,w42,w91],[w2,w1,w13,w501,w42,w91],[w502,w2,w1,w13,w42,w91],[w2,w1,w13,w25,w256,w42,w91],[w503,w1,w13,w42,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 316 [13483259589283066345,16860276319852428046,2173196516594727089,13242748855218659259,14199281941597596855,3148784752039594939,2214469529834257438,2811617525567257378,16081827516076797378,2443406938146936836,4506860614110279982,5616372541698362866,2955732596487807552,13310584289806109470,2192006351653746879,14666992868093637603,15882907104536402722,16080298780450533859,16626083353857239812,17576352783840033714,16983843556842782797,2171266215886698160,16623316456354265451,16374072048851033649,184753760075722273,2173464275377893858,16623316191293583584,2191949215723367476,13486222747376529634,7721393740749599970,13518594293159072334,13382369024956033531,8898122335699807777,1971220643104273099,6565733353404439420,8249523122]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w94,w1,w13,w42,w70,w91],[w2,w1,w13,w26,w42,w70,w91],[w2,w13,w26,w42,w70,w91],[w69,w2,w1,w13,w42,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 437 [12964099279863818217,6570225987915200945,8898122595333528507,3367333229054243531,3148785364340841307,13092223282536667934,2013143410469747643,12966390286467511419,142230646080687608,3310458343348847503,12876947106519793738,13309486327203312121,13764371844162894007,94006801586979560,1246925007170349947,3187968963394199451,5618163258814095131,1504144055029517105,306038035214034868,12988253031676021643,16096232299497569969,57624016008558356,17375328601309189343,12776142255184585037,5616476582346809179,18308503969715698641,17302666814811795789,2067375498786964045,5616477681674936267,10038275029386365730,3310220651272545503,12806464951705101525,15293647226692911538,13764372462579957956,17333100441223035064,13312272936272089677,14463069270169222833,2656843181606027504,5618716152541395640,5618727777157716898,65510160655453378,16306964406003043499,8897845285139225371,8867177562648328569,2819952085083762555,17704977328640145328,13527488488212734797,8893332420606516091,9124820040606529483,16277466939352451963,3133127837724932864,8902362231068635003,10050780857623658363,555969488860445440,16263682288792596603,13221296698463204528,10055354324247951287,1984815419013773488,1225234995895372779,554426203146531200]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w69,w2,w13,w42,w70,w91],[w2,w277,w1,w13,w42,w70,w91],[w2,w1,w13,w70,w211,w91],[w46,w2,w1,w13,w42,w70,w91],[w46,w2,w1,w13,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 356 [5617184262260765819,17328553177645723632,8929260492920943437,17333022958070516603,13381327689421550893,4463963999146455729,628446261402186980,14667075115006237579,2067375498786966667,5616477681793425355,4292128016484404115,6567857813066997790,792836603438571067,17441081669492837134,14630905511228083125,13195025404865160160,5630309247766133623,12691046657402020363,5617363837593299639,8909768180368532131,12913191750973911071,8875292280000667434,15226103781169837279,16095123632818795234,6786293715315732020,833369401031307883,1011903334513173051,16194239613498339979,12758892043035915953,16288163195277672931,802731579051550131,12832920805560399330,12817858079367048736,801119225355374112,16353500380949362063,5617599176453435568,12733565868042977028,7183306285225849110,377728104495691184,17703785383449054011,13237686532592243789,16072415075638228924,10119131716]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w2,w148,w1,w13,w42,w70,w91],[w2,w148,w1,w13,w42,w91],[w504,w2,w1,w13,w42,w70,w91],[w2,w87,w1,w13,w42,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 359 [10658817156418448873,13309738800112032699,15914628343335860661,13500590698102730178,2002794975949688411,13500487806882388859,2172338638635359070,1980488014576180155,13524972816087301067,18128602289931348917,11213859578821196236,2451697580551118329,13517714070972113631,5617593218605210382,14041340558276533027,9530988293698483645,17371755177304782939,2718401989272346957,12773580025302299871,16078480749832457092,6585474284980122576,13092223283299376002,17463596720292607416,13524922992696345269,7735894494353554357,4520239813074975579,8906848044462750649,16984687958812662651,12892593944027850675,16337700162652062133,13238083419725571505,8897839041964112791,16073566911742406855,17849787593506296162,10048910322156137251,13228283734196714363,2861950389383114983,13232787301391118962,13022082985666409908,8896500109277641659,1709036324590392543,13237406477577893087,16624957501845752695,13457573387707357108,16623224292838863590,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w144,w2,w1,w13,w42,w70,w91],[w155,w2,w1,w13,w42,w70,w91],[w241,w2,w1,w13,w42,w70,w91],[w241,w2,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 378 [13598791395517259723,2657066380204749030,9809159401033665408,13527608745697987339,8893417728287214519,17586288795744697195,2751131280741273373,8920446966847168273,16625706300374481867,14684966530383132593,6736209999453532539,17854656497288985777,877757155212229693,13239665108059951372,16190475736317736892,13452499149324356496,10027460880916525280,12733559295134709938,16288157213840761786,5616141697292116663,3323809358496526417,4962709302283710987,627637018639371053,6814476592229338656,1061471885647875675,10027461229071417826,7735894494351690683,2965824420094483291,13516124597463399198,1972943812346112347,3324141073306363103,8969863339108449115,13514101051219954555,13482400195360295758,16984687944404970418,13815349952454047152,16076543466943673777,3300507072196230724,12808031591369247708,13401746497164145077,3310747583626392728,16972818814531926426,16999806897751528671,13889324177363845003,903818946479175871,873711813784506847,8384]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w255,w2,w1,w13,w42,w70,w91],[w2,w1,w13,w256,w42,w70,w91],[w2,w1,w13,w42,w209,w70,w91],[w2,w1,w13,w42,w209,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 318 [13596583643828551436,8884478698670048455,2725281156540927595,5617590490514896064,5529218628206664692,801065463261653851,6720605254006884532,4734041569467474655,7729652465385052971,15027118647871834910,14637910383623622133,17779279774908564703,13308290328506905677,7713570545796352776,7717831018595380107,1011935534738658527,6592742855820947641,6705309256149022130,6566444940623837963,792836603455648226,16622907311329577867,10547029996395719466,16984687976084574690,11226096313615235986,13241116935906380667,12892598176090273717,13309739859513042613,13095260133602473925,13674825971938996971,13483332157807903462,2159981502127623787,16094626957456161051,18128600084335699298,1318988106900158844,6601014049817634015,17854455047817747234,2453436083218359629,13241520648240192268,15883030671509442037,13526194580740640363,6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w339,w2,w1,w13,w42,w91],[w154,w2,w1,w13,w26,w42,w91],[w154,w2,w13,w26,w42,w91],[w69,w154,w2,w1,w13,w42,w91],[w69,w154,w2,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 371 [5673404940408262331,16092854540620289247,10861470530719692372,1954117583299056222,3809900090398745823,2171212339085189561,4734381282604035691,12411341893637184299,14389477674428646367,16411384787112018164,7731760772782207409,13958550869492153115,10030855733678686452,5167721883099396019,16106365351370813923,7124576176538470740,8889601348819250246,13064370441767177715,4347345198431059052,17430009513618144126,18398576553663521570,16099285380005561933,13899012583391896164,3106123929192979509,17415951651881153332,13960049764491609677,10030870027329847540,14147580988709794531,3914717918705602369,3919502965359304510,5618069969615073054,6787427548511648902,13021995026739841819,13364849139485095606,13238110866846928375,6644428908265154343,1980223856853064499,12805906086819220251,1963064421845269361,8895606760408199547,2177410409390650491,8885099948215112044,7816977303017442803,16941139913171515319,5618157501010377595,14390909233695421366,16375846576156515894,3809793818949370291,14161056599535989961,17469867422534]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w154,w2,w277,w1,w13,w42,w91],[w46,w154,w2,w1,w13,w42,w91],[w155,w154,w2,w1,w13,w42,w91],[w255,w154,w2,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 321 [7744901819605859106,2471119564285094834,8897806559013785128,8897838923876530105,10821571821853460919,4363341291268833762,13095734202470871266,6664055705063012279,8886973686104153179,2861891842266528635,5618481936870549327,7740300979513451238,4352999226510288562,7787668296991610297,17704348475726290779,1250975248741925405,18168107908164906092,14535287274347612386,11906947932674575043,17782379325838842684,3325823028582663501,18282839748328020859,3327989561507414557,13484458048319304379,14756426344342444987,3913053838163555771,3700892113532320620,3617253746085604130,1233407826440819167,16374151720725524962,13059861805329997601,16385870003885175779,14318841948056788513,6787172987259700925,15870107734564343388,17647907856321592939,3799995073616033016,17748118559296642878,483]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w35,w2,w4,w1,w13,w26,w42,w91],[w35,w2,w4,w1,w13,w42,w91],[w108,w2,w1,w13,w26,w42,w91],[w108,w2,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 416 [10024198157419514709,5963545958833003915,12881070994959838252,76837526270603742,5895971339004302303,17428907596678245182,5967780108607110748,16942046971853996511,16092581308528946667,17613611115191681140,18353623514799370269,17665173779672012621,18032230661016074061,8421561583206877005,16093460296291448149,2111565634922698868,14829722276554128315,3110952439056916409,8773890712676334379,820389751184358187,15405061436830113692,3110653302930886129,12907068227339859356,16112801269787894770,16099579161487782243,4558408992975836929,15998157261133987658,5116616312062221814,4553690265785594989,5617580063485961210,9019411213290296759,11598595785624464253,3409705690949923867,13740973608537732442,14361406098525503976,5616471202242435867,16095149147826146165,16088040912142096961,1033946052351802865,14646378748778441977,13723840166350248116,16554122133452575464,8867113505745554928,9574578639814785205,17676853631241730225,5919227803913365581,16092905244467715854,13815842675682100612,13673750619049672635,17792510735363013563,16324174915503220813,12916178196156325521,17688828189624442408,14463248393115437133,1974471]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w69,w2,w4,w1,w26,w42,w91],[w69,w2,w4,w26,w42,w91],[w2,w4,w277,w1,w13,w26,w42,w91],[w2,w4,w277,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 371 [5437898138000945895,2177229731898731659,8279152651325372599,17693388956753596901,4464603847806276621,8896732788419824541,16341231204633208715,16509693818716444496,8673709643122430774,8641153933738935519,8198888845118049259,17850219563008413169,1679276691149257605,4465423559421353813,13102112577823912758,351135136769505208,4674608302188787903,18340029483630179133,3682907195610363981,7111315414568226293,10020574408869369200,6271456592853331995,6827468940195091867,555928502854927084,5777116530125572789,16532802216683132331,15199654263378732290,9273515405043107840,16170028672479223221,16169424621954007728,5616018459459477601,6168653721879752761,13199496010624458619,198170842758870969,16549321444891615022,8071740117703921152,167442997478355168,6365438810211587295,919552]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w2,w4,w13,w26,w42,w211,w91],[w145,w2,w4,w1,w13,w26,w42,w91],[w145,w2,w4,w13,w26,w42,w91],[w46,w2,w4,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 457 [17428761967674705505,6310914512828622094,7784098553128758062,18066947485435867563,10040975115445928269,12792841931643728101,16189038876427032266,13054825168498350768,693800268308209498,3193247733101472683,6396531306188919493,6527087298969185070,17810384069896524627,13310587420738042189,13857729075553088689,198940675740248946,13210596454327342341,17561041780021861882,13530349687956174381,8895263388360633463,16501441335297290471,9300020206652192114,9273515464705641304,2246077314007915957,5620374548360407923,13454252617101915914,1056986953494052337,198944193697129695,5618301251678692622,17756198439360116522,16070625947617853485,7522528562200514674,8887197940087175088,8911340169483235516,358804385649379255,17342096111903484672,6535097601384725069,1192425139642621707,10040228167587010568,10055163950516869973,3179074752598069957,383583057268069061,16107772733304287717,16502910895947913636,4468667309764255233,5790596539459488177,5912752285701502432,503506213]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w2,w4,w87,w1,w13,w26,w42,w91],[w2,w4,w87,w13,w26,w42,w91],[w144,w2,w4,w13,w26,w42,w91],[w155,w2,w4,w1,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 446 [14084259254754834299,3919222311180783098,16089984377987746699,15267017287630420675,8625931182860055355,3684775119363995515,5828590789023968300,3834003872728277875,6531590641745604917,8157484635844202773,14650064518734360443,2176003580773450426,8283618851043738335,16390356009676249727,8698451410654563185,8350725108492721947,598406693905980431,1113256482972337375,2518395044445960124,8840855301067555299,5616801759274140075,16883416535928005594,3823754953799738591,5849671471028001806,6392045267690269454,4087212259670880693,14033747757713543980,6641784835285396530,16069377057028223461,5533549326148908468,14924457612827288349,4492308870410924511,1504144330129798524,17501927013756236996,3834211718517713741,13969887744656946012,5617898276530380902,14433463962210709643,12691548897164700587,2175254202926030634,7232524314655230891,16961810599338704838,17355234627462291206,11491489396427032125,14789253560043027479,7821464448978314207,5858610952965031135,3709269235647094667,12326353154220547948,18167025725185460913,16073938284665287903,2175497134936173236,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w2,w4,w1,w13,w77,w26,w42,w91],[w2,w4,w1,w13,w77,w26,w91],[w2,w4,w1,w13,w77,w42,w91],[w2,w4,w1,w13,w77,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 446 [6152025600659116262,6464171476685054011,13033137739372159967,7806245952708872379,13264472035216084469,5791159490200227593,5964221661474999792,2184246803565824688,14261296867055390192,362258484051323985,436738447951057648,2187822389721911888,16955472813875744240,7620007964434259157,17321659901237675254,17655904955201971922,14309692982904051533,6075125361989498209,66318055747412959,12701551386704157595,17673517904227031889,2376125735121926221,9574630083207845087,4491114531343306335,15199742321364018399,16935173923980308704,6752267339329111567,4345398786117344258,6573948528909938917,12745382522084735758,12948096042598117567,6176038055488566192,13673126247062697397,13673137104177118128,10470289371853536176,16550922919053318923,12829436887840476658,3173642597478478528,858302900142935563,13886028187495081183,49590221419511986,14114475711737629451,1011986438909444277,4277113760941913615,13067548220821589051,16072004819975813891,6075174732933872227,13632285085060252917,7804170487074968309,1100274395457539931,15201057650015008182,16134512889847395598,13069716230430045348,15199755382906990592,559817493664808239]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w146,w2,w4,w1,w13,w26,w42,w91],[w146,w2,w4,w1,w13,w26,w91],[w146,w2,w4,w1,w13,w91],[w438,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 382 [17925697688248986385,16076462779899419725,14207779692544048404,15658447118291763906,17523881132153383959,207072215925435469,1245014375189138932,13937722004320506141,5616236285145574494,5789026684449526177,12762732491899528465,356254211283947098,6536446729782405905,13081846763589684720,16077025057205182301,17432394009969368260,1278957281550111005,16116999420619152053,6752267277362204884,15474682015216573743,8354992081065547457,12344417150766698411,15808725007728070133,16542035847287001537,12820459605513427906,2732649640908052174,5617890257226559781,5806512021435012390,1217410122082737982,12704562052899715765,16309182480157826910,5903098701277178806,13458512680477961125,16351482745663177389,13048358606343566609,863299194062749114,13477879349545470971,854799969293110203,13632130037492790539,17343562004291764704,12949456091843870029,16407141972061343973,16192042308259036753,13042958017240425906,16198603563757097952,123056]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w2,w4,w1,w13,w106,w26,w42,w91],[w2,w4,w1,w13,w106,w42,w91],[w282,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w26,w256,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 401 [14083070449235729693,8421497228199542257,17675570136680101208,10030482007467513120,6115637723615955740,9574473266816308423,2178812101014715572,13899001471508356149,11880309539426479154,2518008261820736341,2518411331614458668,13033227449981583843,5968641199991180798,14649186277305569763,9608641962634056159,2088294554409357795,10112602064540849375,5484889994851327884,18434322944622353423,15906992905414475325,15339185340095970251,5544298364162853815,3657869225768041487,10126560927554061100,2518127039290367541,2581156371043857859,16540962716287961884,6756979774104231856,16419240602259667893,816599736823534417,14636077892194981087,15452658592240704844,16091576857416292545,2657066379189827811,2187029558501373120,7364482716210115980,11190424753716573755,11402534693071703054,9574413880564345651,12721469714876566309,10727346843158629128,15338986897382837809,17308108722087678044,229734376553635149,6751156760507386635,3153890970562464523,135953390258368690]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w131,w2,w4,w1,w13,w26,w42,w91],[w35,w2,w4,w13,w26,w42,w91],[w21,w2,w4,w13,w26,w42,w91],[w108,w2,w13,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 424 [13310584400186094257,1925034519126022929,3543222734854377813,5845992011197441247,3739358980593493285,16082753520743310083,3311194725635126786,2169240869826064759,2792912532852650940,76576798105547233,2518410622375178545,1323018086943874867,14471436924945894178,3246621317324889141,15110788746409268363,3182973955195056593,3113393299602214635,16492088501598038828,15092652509815138998,12877073699979861041,17491614485143497538,12746641954546117425,8349447152676332210,5671205324291424948,16088360909401828331,134876207923882468,5617164418235182407,4551757472066431830,2299980062335052650,17707676507778052797,5892146877081570893,13056486582639354310,13308671254248666456,5619002382533703000,5984811066977281295,2237773630315699283,7289971354750857907,12809116036372198111,5962401879214436802,18249394742303344190,5704757484951950381,14032863163846110056,12977997957465792177,16941392926817300914,17416251950765907595,12737416555516441165,17600981635989106881,16088364083388842029,4666951037473278578,14069117586490212331,1084394783016470715,5617665349043419324,5616487360867583343,12632027359958058383,12324028]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w155,w2,w4,w26,w42,w91],[w2,w4,w13,w77,w26,w42,w91],[w2,w4,w13,w77,w26,w91],[w2,w4,w13,w26,w42,w505,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 359 [11208262439202621424,9574379714627040479,63826258607934140,16098323328870822371,17756412258057677540,17921568285681314349,13309532040564817017,11496290855611944441,16090781365850325815,16947920673288727467,2163449673101811248,6944797351244488747,16069319057790330368,6465392291435188212,16071571222966434229,3358278243229304868,3174477811738436831,1046206207910342880,17297750983724314382,3472521664958488672,73710161440562672,1010244828942960095,5721431008657596444,40582933063337572,8592294512218206310,12686281429159535046,5736183290340072953,14145695856945452372,949987275731696049,9574603324213550862,6773058899274623759,16069336072907513616,7020098160019228165,5769394680944290480,7045349638854346207,12326420696302008000,6390860257890208433,7788635469295514907,12347375807378036156,12369996996492742133,5718079373993463893,23983875245015296]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := [[w146,w2,w4,w13,w26,w42,w91],[w146,w2,w4,w13,w26,w91],[w438,w2,w4,w13,w26,w42,w91],[w2,w4,w13,w106,w26,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 392 [12333973029081803441,13452709887402696619,12848191096095447224,1271386248919648433,1217394679294374059,7039229548907703211,721384522381661894,12810258175594652895,2047013434199943962,14220873432864353286,10542357982495837126,12329361067199871665,18066946429792207212,5619008753044729860,16071863486945865967,13961192182483190021,12329736335316556888,15014428585558217152,16117239977959874475,1056940040698640657,423062364916618719,18064442494248050161,18067253406689075549,12695083019582548851,8349519731847651243,12388183952885662153,18142004607233797099,14608490894910521165,670456145593650683,16934936192802089899,13069698091984209180,13308670374048806232,15199699696338535768,4710186615108219365,16581692961186513894,2030731172646305281,5782147898541999365,896530720753836062,4463563231233969996,6132824132173896727,11736223527570956060,14403539917780098559,14462397268419004596,14203311189658812848,14179852665861442640,5634216504808590832,3657815916405338924,3616142224873692190,129111023457147982,3858474495543198547,5591496799566]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := [[w282,w2,w4,w13,w26,w42,w91],[w2,w4,w13,w26,w256,w42,w91],[w131,w2,w4,w13,w26,w42,w91],[w69,w90,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 360 [10040236467031290085,10055163952412695381,12330381766669759315,6021697462653687263,2175754019347154115,3310671786044969963,5617409572116569355,14039071496665320607,4491183852650585648,3899611392402339212,3486877240158716390,17644992618391358590,10018844368589327114,14058353430290630832,3657815954636604210,13933557052304404606,3485276764399329360,16117023050849521742,12326828867991575829,12336137331611590427,12327129268074143219,136217799691670955,17536157007968232979,1294553928348134989,14605593860351406251,16360083944655055894,2175853376853893909,1576031905888886256,16716001906374225461,5438500572106551984,18379034716222414327,10049650107778308173,14031167735652359035,5827480961596699330,9228160160534244475,1092983220434286643,5438238519098569407,8627740059334769007,5620130782380980151,2384228443666344]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := [[w90,w2,w4,w1,w13,w42,w91],[w396,w69,w2,w1,w13,w42,w91],[w334,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w338,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 414 [13527426100535083495,3182880401651121019,3184880546546920235,11256199707795073836,13886322926853010101,16104129572216716793,3110595889797493285,12877809125792885623,9430364688478843634,16662748813045994160,17359009277178722347,13362030902195760701,13362021991821572978,7268664077741684663,16106272516471845562,1663944765364730756,17489776855772530567,5425672131119027920,5425463759708310315,6794547229242941419,170561437583860920,12830275862377729675,9287750370643233572,5239011002270617163,5443597717171214516,1030070096370592587,9287750703073256625,12817676340662153611,13885636413463965920,12734966691674501309,12685245354048605632,6582996798442685408,16190968555818081083,338585474198188977,3340314174932323134,801091548535521403,12817256642189059902,6573948527713128624,13812787111719222030,16191479358503826352,13885688447881044912,13888468738236985533,5616188505814970557,72176540390918931,12829396389755454687,3317781502597710000,50314414199451831,2161974868160752651,795830963024973323,19794705]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_62 : List (List Nat) := [[w406,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w355,w42,w91],[w69,w2,w4,w277,w13,w42,w91],[w69,w2,w4,w13,w42,w211,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_62 : LevelN true stop_T 8 stop_d_8_62 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 365 [13200716777434099943,8915918588527627716,8246292278456476636,16379160524592712562,5436376876248669713,1041426413794931431,16361139254852708219,9833741438783262751,1049260472797765175,8206493041821933563,8350762491819030648,13675422692448893916,8897854796820347831,3657815921456761571,6655817985167202140,1308314076865478883,5417393722994243714,2811022611902319479,16645339574872507072,9080948657335728051,2728901756967839233,16658260309583104772,16164085301720647602,11387354970266452673,16533126648109141505,8148997446873189120,28712061298768065,12760152768226725905,1687859228305800690,12688666884996561664,13238530233712348023,7816973182323515153,579470305971585760,6351728113600227243,86803]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_63 : List (List Nat) := [[w145,w69,w2,w4,w13,w42,w91],[w69,w46,w2,w4,w13,w42,w91],[w69,w2,w4,w87,w13,w42,w91],[w69,w144,w2,w4,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_63 : LevelN true stop_T 8 stop_d_8_63 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 390 [16645497925832720871,10546857974443471537,8194171477406918111,8268762249470876491,8587362248884615863,8596015408634596977,13186793743550834507,459383069333794416,8099838282812632560,12891280669124097915,76702480926288647,6275609337812488216,12683569313144242190,2728929588361101394,360336729756983388,14974309073027776,2190403185244878609,8782138550917364192,8337253027470068526,3185666947153051875,6655209952545043315,17810397835156731331,16082883264132928093,1979530741668524419,4484674692759386295,17542413687877761911,1040736627080815197,9765922812012148528,3834616337251465159,3874041479080434455,13080752751981829621,9735479635753011128,9296885582708050827,14662439951749617025,16073690315044915067,4015096196300158576,254]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_64 : List (List Nat) := [[w69,w2,w4,w1,w13,w256,w42,w91],[w366,w69,w2,w4,w13,w42,w91],[w69,w90,w2,w4,w13,w42,w91],[w396,w69,w2,w13,w42,w91],[w334,w69,w2,w4,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_64 : LevelN true stop_T 8 stop_d_8_64 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 426 [12835582979084628913,566047325106148150,3508497684452215559,444450526116142172,3741996449472908816,16145557533680999307,1009705256930577968,16374531275642756869,3099007620148376257,16076574735750625038,16967183552256635189,2193875200770079647,3136536348663700976,16666546010263184055,3130761189608718000,3110723695137698110,8889674344263284663,12817669741981380907,9130814533356974306,16106273615983115959,10024582279267974020,8886549782424051579,16945967376230709019,17361484182612355870,3882051148118852575,16942026189410347894,12766394523138648875,13270815342259548914,8268248187910435570,8032092348797476731,3103749135132227513,1047955625984361142,16999711191753471051,13021936079806768095,12991508906444016414,10283038785221553844,7506929607093897291,13531260292205495313,16172427915920444296,16076443891931153072,6769157129876932661,8409037992004673618,16172646498959389879,16573631461676760690,1009261547411185153]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_65 : List (List Nat) := [[w69,w2,w4,w13,w42,w325,w91],[w397,w69,w2,w4,w13,w42,w91],[w69,w2,w4,w13,w338,w42,w91],[w406,w69,w2,w4,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_65 : LevelN true stop_T 8 stop_d_8_65 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 381 [8118601932292429591,8897073755334772592,16069090862285551542,12745515812008171829,1687859228313140722,12688719661554694912,8902334122319514487,14391106476009451803,3170836231357468678,3881822398823533233,1374474428490846236,8266131659010018817,10037256063891496439,8698679707751790475,8290688722943212215,12747240246030006387,8896723517660688394,1015424135291338983,8894617474809890432,4515352724533367,8174439530948003848,4467867169656473367,16147510674343794439,136812236642517684,10016082395380353870,16173356382070638768,1009580838644855153,76564505892479020,17810455255483035950,13194272268013212765,16311461102992929204,5417394339546863367,8176064361827447015,2175493135729484558,18316394201987559905,257]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_66 : List (List Nat) := [[w69,w2,w4,w13,w355,w42,w91],[w69,w2,w4,w13,w256,w42,w91],[w131,w69,w2,w4,w13,w42,w91],[w316,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_66 : LevelN true stop_T 8 stop_d_8_66 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 351 [9471571975756810119,8350644683017384419,9502456553005632379,1263310215850765189,9347142649866503647,13238079847114782492,3657172676855183484,8322801720149215390,3538722764994515683,8085190520171762911,6998084612888850912,16167970001421295886,6768939964072603747,3192548424373809220,1661914234292977891,5034763460564358958,16076462102905663765,16369509541148825908,3531069511186649857,16069374595073908273,9095164442081892738,805634168463564304,4304239731964402446,12948477698417318843,6981620385657631679,13813595260559864512,4277359339875053744,6591913312055409500,436351093202959163,16085462636950129419,17823977138783763331,12731900839530135101,14245924332197099445,8530035732410382268,830781138581261062,4254559193029151488]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_67 : List (List Nat) := [[w2,w277,w1,w439,w13,w42,w91],[w2,w1,w439,w13,w42,w91],[w2,w4,w1,w13,w419,w42,w91],[w46,w2,w4,w277,w1,w13,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_67 : LevelN true stop_T 8 stop_d_8_67 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 326 [2178493946202230283,4259878246919025378,12686090240654434846,16192206334885757152,16149386762393794496,9088297178992688675,2171262915371524699,13527682689454215691,18136533490146077179,10727338252137577431,7232203629173006195,13507524476014196679,5034759108448476190,13869963023023729592,13237121322736950816,2163449672289186741,6968772869781217531,4465138133858760251,15855961230524342287,796582636783603136,15442271057166841264,3171097441385607904,801078551444062912,796574940509472647,15199842303901958155,6633240060076491456,51792191455954368,13898683695498453168,207360071260053694,2572377950960815627,4259844381102267372,13746751736861879326,13848222708831011360,1019980567937991182,8447431903895051]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_68 : List (List Nat) := [[w2,w4,w506,w1,w13,w42,w91],[w219,w2,w4,w1,w13,w42,w91],[w2,w4,w277,w1,w13,w211,w91],[w255,w2,w4,w277,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_68 : LevelN true stop_T 8 stop_d_8_68 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 381 [18090408909481925467,12817277782460152587,13673124060177084896,13673137104177118128,795797949063216048,795865198189480795,13422379458505130167,12961503629155680736,2161921464219890656,13439831461917167115,15914742210951888819,9062856240081386363,1045609338791906738,6665621066096395743,13092211197837620673,268029545984537523,17560584443298252347,15797440286412184365,14662322313517970360,13284435256528275547,17872670754064414640,13670636058634045773,17295879804876076912,13494437601711491956,17018576878484066480,448954671101065995,4313106497178721778,3370349399634789346,49552026320927598,16532915493512540786,15781143068009433889,17043374966072009344,219281164872757996,6157277456158887603,795730732726816183,13164274600134075904,576610314614410241,202012061498206222,5034883707586872000,16202559514080215051,2176]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_69 : List (List Nat) := [[w147,w2,w4,w1,w13,w42,w91],[w356,w2,w1,w13,w42,w91],[w2,w4,w87,w13,w42,w211,w91],[w144,w2,w4,w13,w42,w211,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_69 : LevelN true stop_T 8 stop_d_8_69 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 330 [14031857149151134178,12948043430506646990,2507045038319086767,6678138819208995579,16550380000544204234,2575499196559500209,14025258431292504638,16330982379360116270,16075481081781825218,1518243882418198053,2174752495987203621,15905513198854060987,4520466942051225275,2202790588779522994,6279670977115583771,8889901015598245810,13958838539803516405,1256917427727834656,6137875295311286519,8146573510093360561,16075519393594334075,13077135517625187380,8896774749084915639,8238736376207579099,16505148038651277537,17128128224439905808,1568877013552232642,5814680680004314460,14221335578308578094,17362835688150603093,12818892784117087261,1286713317273571821,6751279696427572699,2143063634307546174,6151339735094726363,16509547364738211547,1438995904]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_70 : List (List Nat) := [[w409,w2,w4,w1,w13,w42,w91],[w255,w2,w4,w1,w13,w42,w211,w91],[w2,w4,w1,w13,w42,w318,w91],[w138,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_70 : LevelN true stop_T 8 stop_d_8_70 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 383 [13456679801708535723,13524920678156659754,12686168196927052843,12334284206277536768,13453885642563278303,16286881734336458282,6786575739900214769,18065433570830705388,6769260045070866765,15781706375512790325,4268282278359970011,17015403336243526927,854517851481249788,3618173770594454306,5034855059644687067,13671448220075406014,15807040191117245117,926364295190272875,16202553617809153755,14822135538362728384,8457184976983231154,2216583398395009884,16130519658991893077,18284538465598811523,6786575739962136893,14031859430241854188,17659145117869718317,13915601140473506125,2689023982767445333,16130534932675877662,2720866171253274197,3151308274056453134,12948046556473246395,206900200226683823,4466158156278541487,3370349117483371065,13435283734882121708,6785300664839480250,3043267497404481018,8206381497717220076,10546858552498820319,7905539355152162342,505959903]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_71 : List (List Nat) := [[w138,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w214,w42,w91],[w2,w4,w1,w214,w42,w91],[w2,w4,w1,w13,w42,w139,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_71 : LevelN true stop_T 8 stop_d_8_71 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 312 [16116895933840409314,12518499937138420053,2174895447508659906,2729023752641269239,12330337350195227322,12100167431241063387,11534050658121091068,13470317040446909355,11931125158506585903,1021981527655590619,3148821169727925468,16117098966411567803,16117106646336585108,3218715473645079333,14221795044548935856,17486103158259156955,13668666605583000068,3192527439832374778,16117077788700945323,16116109543273803605,16080672420187043761,3088245123526306946,8206381703875453676,1611715934018180319,17905663844105314987,13671435203140269661,9134393516712418813,3310886878016354186,13815417745324499672,3369446489292778941,3148784894786858078,8422553925564820700,12733679630828588536,13221925797620053453,1070498656046112557,6638848731756092204,207969661633282786]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_72 : List (List Nat) := [[w145,w46,w2,w4,w1,w13,w91],[w145,w2,w4,w87,w13,w42,w91],[w145,w144,w2,w4,w13,w42,w91],[w145,w255,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_72 : LevelN true stop_T 8 stop_d_8_72 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 368 [6646744477201200418,1516399207389376738,1516399205511251170,17018576209984967947,13669471630898881909,2174889176210795555,1041656320221709797,8486402272547174219,6772382356166719324,6662448656065750822,3314321943179014631,14821876235972504881,13219385313688939960,16072915743288274551,3346371230060901733,1784249750646388491,15842388999874403134,8961450531687873975,15374723694181467103,15812390143671887327,15815331652994189148,15785316292967815285,8924862457358028213,6265653732025393031,8895715033980526555,8889390808855971803,15785639904626064823,3736630558645399870,15842525898260460338,16106382986567253803,13958293202784344917,16527641900174280368,6677464799194700763,6862143933390806235,8615036638737525897,3292339950133729477,16097554562071465742,13320481724615733394,12721186543347553757,15828987051331256461,3867772918107568]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_73 : List (List Nat) := [[w428,w2,w4,w1,w13,w42,w91],[w46,w2,w440,w1,w13,w42,w91],[w2,w440,w1,w13,w42,w91],[w2,w4,w1,w13,w55,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_73 : LevelN true stop_T 8 stop_d_8_73 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 361 [13527471034023480843,18103305965592623931,1217012866238588197,13813595260559864512,4277359013409304752,16517861320578259771,12948043199644631985,4347404869069484211,4257503293073669121,1563787781522535647,815457542199860028,3185633263859003,809252906264977419,15865832096125729038,801656174094102754,16289834360167850162,2178367975606605234,3326857401459420866,3323852582175236699,13527439036580241893,16797905347019521019,17432235418954091441,13536901133783234141,5617398222137188283,6319080637577788266,12817820716877358459,267209068271350709,53955307530749470,1248928333265854640,13887706730164257024,796575286751714317,16070339270492100016,3170575008666748836,1517907551896883904,16081792078253842613,12732450391752489317,792828172677418496,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_74 : List (List Nat) := [[w507,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w410,w13,w42,w91],[w2,w4,w1,w410,w13,w42],[w255,w46,w2,w4,w1,w13,w42,w91],[w152,w2,w4,w87,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_74 : LevelN true stop_T 8 stop_d_8_74 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 472 [809253730908835339,845282255986953180,12880493993327909899,12733943387536624384,2184498379285180688,16158442551435637216,17502592205035974835,2185337312230343197,12949451882188774923,12948152073139739411,448969852454297375,13228161983791708939,6573913511112324019,13524833176399189329,1564650176528457157,13092257779535950000,13937633768607784469,1775789688407986773,1248923210843753297,7340786432229949525,6633996532934836508,18280111643476145601,12735447330749186589,1419678079645692176,266058808823987035,5862291688974386747,13168807978084970773,1517908079187898389,16235675743878509829,12731975973963104432,1059193683326316544,14900641207647669041,12743908591059270702,12712360111218143776,12625720856543425,6637745936259442143,14533651280874950670,16838961501561466895,14970107964584491728,8896780487899536143,14219499786270894967,6653413269688855605,3349204671880611272,9838463000306101420,6770230646381868215,13220233208952998886,17752621016883596919,14443450207781760119,1273541774967009658]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_75 : List (List Nat) := [[w152,w2,w4,w1,w13,w42,w91],[w170,w2,w87,w1,w13,w42,w91],[w2,w4,w87,w1,w13,w73,w42,w91],[w2,w4,w87,w1,w73,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_75 : LevelN true stop_T 8 stop_d_8_75 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 411 [13527431598093222375,14401627691410766715,3214545937683692229,12416756198369779628,11244236068088421420,17849775195456822405,12427424846475852658,1129449872007395228,13997061271467194829,5827502059855344377,14388010638894894705,16102414719326582714,8624763682107666768,16103646173172019067,1790313280510283045,8493697153221970129,13199851818634516691,16479206214184906980,16479021004566166208,1030037052683761328,13971495679648724153,10655353020256799424,16093435086937319097,5437918367726220917,13165348483296965134,16479003414576886964,16081909096327145136,12442451240999630965,12442486300293770295,16699616486088761325,16090085259183256752,8554423902107285235,8494764694324098923,3977647627968897907,14077142159328506415,16362443257720041781,6769381549750150016,3836997500597887415,7340725689805944689,2223312345560465023,5437964830805719070,5437663201996995599,8625210770054230759,14187318985869458190,3420351361654525554,2518483122500603442,9476103406074558259,302447813058435]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_76 : List (List Nat) := [[w2,w4,w1,w13,w73,w42,w91],[w2,w4,w1,w73,w42,w91],[w301,w2,w4,w87,w1,w42,w91],[w431,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_76 : LevelN true stop_T 8 stop_d_8_76 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 382 [14972147655385413559,3702290894434657151,17004443239236728287,1338378312471614175,1112921036404552177,4463898319989967996,3729248167643898767,13675104934192807367,17849937662301830071,17790198724492231757,16420790491536356130,3184990734573647296,16363096831474130711,16368436134861136757,6769108727006518773,858817985592238424,17849758614843408611,12817229110916381681,17907965723641503608,17451433098801766385,13904620798099052861,16086644546791260407,9646564681037347315,13551183140495260537,17808068225589540791,8238736383459602210,12132125779862906335,9646649232653518303,1374480734847443709,8626502025749175857,2194017210751986494,13310140477834473953,16089984298993285300,12627517979438577525,8174164041518264551,8422591608607158286,863296926471885539,845475011180104507,818542275487009723,818630434775675403,14186535367690160940,13093566176891879605,795762752624846259,85105628364540731,13422098029336005438,3317813749249061344,792827810576117943,89669099534]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_77 : List (List Nat) := [[w144,w2,w4,w87,w1,w13,w42],[w155,w2,w4,w87,w1,w13,w42,w91],[w255,w2,w4,w87,w1,w13,w42],[w387,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_77 : LevelN true stop_T 8 stop_d_8_77 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 360 [16555485897079620325,1032262770154130880,8135391772268422417,7718628784902104350,7732467209010367278,6637861077863070571,3967199780723913486,18072622877973508581,13164319109043447901,797342406286209206,8581037747461688945,674963439476289073,1482492605503312236,1363516197613573087,16365539244126445074,3182975285112017601,17515361726844772619,16362441538111003213,16427991332503494129,3657815921708361393,16361115871804075061,1038996835499684625,14448521633069803000,10127567715916025807,14114148594812892447,13615471698625488573,16625958174983927478,16404183466720159169,4484119273503752896,1031856463473594312,15891157494001077704,14482316109444790492,9275211873384783746,16743404610710635138,6853806289636461745,11249319094508190154,12963834859332429853,9621245829800365708,16080487267818821765,1586025233]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_78 : List (List Nat) := [[w144,w2,w398,w1,w13,w42,w91],[w2,w398,w1,w13,w42,w91],[w2,w4,w1,w13,w143,w42,w91],[w2,w4,w1,w13,w272,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_78 : LevelN true stop_T 8 stop_d_8_78 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 283 [7772102911900094693,2458492266797393166,13293366838865450277,17352300991632186759,13307691724913207597,15818814241621657735,2185343920940226015,877756997546225240,18139297938377858011,3344800296440937403,10799384223657389020,1963124941622864820,16311798017133596149,13280093215368799921,1359838839791176844,18090554775129946168,17488286482202858207,1046389293668623885,10215504137198367711,14679725486864316603,17534170375733950596,3184990734568864589,6378317390011970243,16386732016941785987,6633292868669148035,13426671686443218371,12518463123752148906,2174025733811089090,1492062916058202811,13267082308584858200,31624637]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_79 : List (List Nat) := [[w2,w4,w441,w1,w13,w42,w91],[w2,w4,w441,w1,w13,w91],[w144,w2,w4,w1,w13,w42,w377,w91],[w155,w144,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_79 : LevelN true stop_T 8 stop_d_8_79 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 379 [18090408909481925467,16157601804225035019,12731873718086721713,13524516048765759971,6176048831780666816,12733278000596944309,3340275692657291452,6632496426625212600,1011903309011880715,579658180909206316,13261705969717808645,12686089644229200768,828909386008824576,12949463852293404686,7183306644073460656,6596565849748290432,14663870287615602872,9586906158499301467,9275175530150987787,9248238972028903248,13745713798422723712,14065519260755627565,1514617673254834354,18172546974925071650,1283833301237797599,14634366389267454750,5861172261527400811,14043089039206505239,9275315924125824453,10799382446082468619,13168463448805197496,13971037406009621622,18225097008615339461,4594449244396437730,3440946664879592927,17735702209293450254,15851609857084022608,5616203410477939931,13033205954202898388,280087268981322550]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_80 : List (List Nat) := [[w379,w2,w4,w1,w13,w42,w91],[w2,w4,w508,w1,w13,w42,w91],[w509,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w42,w510,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_80 : LevelN true stop_T 8 stop_d_8_80 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 325 [14031857149151134178,18088431947625647566,13991610588095099104,16330153428625980194,11177365427031125699,3101359438391664683,14403334447539856058,16077200987791564334,16207450250772621205,152561533237727152,13487070167765246434,6786575797677116866,1009580708509246188,153898831755526155,8350304863275473934,5909252804595286558,13484582270198479630,5828463709184045755,2504250072778474796,6150885498931192364,2333392502998098449,16351547902002636318,16518681173310713543,12007138039305354785,436762165502812643,16302522551821788155,15919340863088176582,505825934408825778,6660320001492028981,5634780719469048515,12850]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_81 : List (List Nat) := [[w182,w2,w4,w1,w13,w42,w91],[w155,w2,w442,w1,w13,w42,w91],[w2,w442,w1,w13,w42,w91],[w2,w4,w1,w187,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_81 : LevelN true stop_T 8 stop_d_8_81 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 386 [13527471034023480843,13203389571013524283,12843134755695573843,12952267534148546595,14102393014826746047,12876832240204755893,3115130857861591986,4254506621734685446,14245926531169887199,14246640492459963340,809340870432852748,6970512685822401339,13116289664227456223,9042639116997735344,50577788292863455,809252906265348054,15865832096125729038,12817942789705371147,12325801857599114024,2931852917540565730,424001516038382091,10037943624775612386,7790700186783665648,12721312324774583259,13527601666557216957,10059224206353873855,13372840663311311506,13536728371782612459,12820545917095427036,16324216005494522872,12817960513626949553,8943621952442451912,3338211571153483186,4255814674699490783,12872377399286369030,13501164807924202179,6605492076018359749,13453864772914163883,13530719519356861104,13065136813308268768,2678566866181378224,13885251116510397733,13066566894366351186,12325544999713288192,280038315]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_82 : List (List Nat) := [[w2,w4,w399,w1,w13,w42,w91],[w420,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w279,w42,w91],[w131,w255,w2,w4,w1,w13,w42]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_82 : LevelN true stop_T 8 stop_d_8_82 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 387 [12949946477827537755,16815869096627796863,12710196342760667963,4287621713218842096,6610015162047247288,6590091972545591260,8480472117978530999,13212285166438275963,8081465951574352055,16657701384525450028,538944799359399360,13271669056201601207,1228216610818362032,863296926471886859,845475011180104507,13046378213751327675,13092820834709631200,801132637713707957,5616804237465565982,3666129867163034368,13092158042644810654,12410690166736077747,18068357844611228475,13516110674244925789,2176263223940658099,12962411802827402075,13674542267187772869,13455266607391226813,6536882080229407413,17513333309795121067,14063249829902092637,3874041479320108597,14331310753082163907,13144527029052125890,16099149508818656762,18067802591289848148,14033466763317025373,12906871359502495973,4481278503490040118,17790641231311039339,12350780227249387051,4497748811321632432,3520648343461981099,62]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_83 : List (List Nat) := [[w511,w2,w4,w1,w13,w42,w91],[w2,w1,w13,w256,w42,w446,w91],[w2,w1,w13,w42,w446,w91],[w2,w4,w1,w13,w42,w457,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_83 : LevelN true stop_T 8 stop_d_8_83 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 323 [13527471034023480843,13203389571013524283,1025461734568442707,18103339359511718918,13097511993437019147,12695149661870840611,12732718142966489315,12955947595858817968,796228620619985861,6573860430638992475,12690687294703353036,12682332185105249200,16406811026855953920,10426871871143878147,12961393174016565426,3323850827989635296,792880589101458011,10262303743812874416,16806988699986455516,13527682689454188837,1576186537041619963,16121512415037618106,16292653351654109861,15870240035328682929,4268105807836225131,794387263604349900,6896500171791350587,280696364568673038,15806239434084178907,15879065405757414237,15806433319754423221,242615924486265819,16562923179653247157,5963017885133570225,6179147256038794719,5931534350563000498,39175516]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_84 : List (List Nat) := [[w400,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w42,w447,w91],[w246,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w512,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_84 : LevelN true stop_T 8 stop_d_8_84 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 424 [17834170685547035511,14827175673577040477,13674542258445597565,13868705713694179552,8247710165255962802,6589808272737683292,17343471773566613307,12951702378636892461,13187867212275626941,13212289677227226551,5617967544262941552,8120191822777579469,12685250407854496558,12762551192774236941,13131198770735985589,16144103804616711731,13381797460528467888,805649223390180797,842415023061863856,16095367749060903099,3129463862672852,3510805844156538891,14063674849554739379,6644428906543918133,13487079883037336115,12080243715085291202,18096249046337382956,14100968069209531842,13469192004414626981,3313140496138500771,4297485382240582577,16351583086429006890,6769421916568870673,2674876336264062548,747028913514722846,12746870646430942946,15828480462591666879,13487663842177772586,16351477520106466754,6142387700571713223,16297490273506944273,6180365120982230464,14825210821537912261,7727]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_85 : List (List Nat) := [[w2,w4,w280,w1,w13,w42,w91],[w2,w4,w1,w13,w181,w42,w91],[w2,w4,w1,w181,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_85 : LevelN true stop_T 8 stop_d_8_85 := levelStep_fast (nl := 1149) (nx := stop_x_7) (decHints stop_P 256 [11123319312327033570,16080842417952948151,10212556735032209042,14901780851186654250,14403334447539862317,1043328642811645486,8121998232151712300,16649330597708547932,9359171560556412448,2890785007122364635,1097205105727499326,1359994709878682426,16082885304162384810,2369771015101101475,3300801810887619123,16383580541064954555,16362669664794201590,1377579954293356304,14403393292687582179,1023094866817801266,18023057036282282844,2351687330372958880,1287804549850599198,4524678279662060193,3679755539258872355,3723085051363139057,2306765]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ stop_d_8_6) ++ (stop_d_8_7 ++ (stop_d_8_8 ++ stop_d_8_9)))) ++ (((stop_d_8_10 ++ stop_d_8_11) ++ (stop_d_8_12 ++ (stop_d_8_13 ++ stop_d_8_14))) ++ ((stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17)) ++ (stop_d_8_18 ++ (stop_d_8_19 ++ stop_d_8_20))))) ++ ((((stop_d_8_21 ++ stop_d_8_22) ++ (stop_d_8_23 ++ (stop_d_8_24 ++ stop_d_8_25))) ++ ((stop_d_8_26 ++ (stop_d_8_27 ++ stop_d_8_28)) ++ (stop_d_8_29 ++ (stop_d_8_30 ++ stop_d_8_31)))) ++ (((stop_d_8_32 ++ stop_d_8_33) ++ (stop_d_8_34 ++ (stop_d_8_35 ++ stop_d_8_36))) ++ ((stop_d_8_37 ++ (stop_d_8_38 ++ stop_d_8_39)) ++ (stop_d_8_40 ++ (stop_d_8_41 ++ stop_d_8_42)))))) ++ (((((stop_d_8_43 ++ stop_d_8_44) ++ (stop_d_8_45 ++ (stop_d_8_46 ++ stop_d_8_47))) ++ ((stop_d_8_48 ++ stop_d_8_49) ++ (stop_d_8_50 ++ (stop_d_8_51 ++ stop_d_8_52)))) ++ (((stop_d_8_53 ++ stop_d_8_54) ++ (stop_d_8_55 ++ (stop_d_8_56 ++ stop_d_8_57))) ++ ((stop_d_8_58 ++ (stop_d_8_59 ++ stop_d_8_60)) ++ (stop_d_8_61 ++ (stop_d_8_62 ++ stop_d_8_63))))) ++ ((((stop_d_8_64 ++ stop_d_8_65) ++ (stop_d_8_66 ++ (stop_d_8_67 ++ stop_d_8_68))) ++ ((stop_d_8_69 ++ (stop_d_8_70 ++ stop_d_8_71)) ++ (stop_d_8_72 ++ (stop_d_8_73 ++ stop_d_8_74)))) ++ (((stop_d_8_75 ++ stop_d_8_76) ++ (stop_d_8_77 ++ (stop_d_8_78 ++ stop_d_8_79))) ++ ((stop_d_8_80 ++ (stop_d_8_81 ++ stop_d_8_82)) ++ (stop_d_8_83 ++ (stop_d_8_84 ++ stop_d_8_85)))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 stop_l_8_6) (LevelN_append stop_l_8_7 (LevelN_append stop_l_8_8 stop_l_8_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_10 stop_l_8_11) (LevelN_append stop_l_8_12 (LevelN_append stop_l_8_13 stop_l_8_14))) (LevelN_append (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17)) (LevelN_append stop_l_8_18 (LevelN_append stop_l_8_19 stop_l_8_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_21 stop_l_8_22) (LevelN_append stop_l_8_23 (LevelN_append stop_l_8_24 stop_l_8_25))) (LevelN_append (LevelN_append stop_l_8_26 (LevelN_append stop_l_8_27 stop_l_8_28)) (LevelN_append stop_l_8_29 (LevelN_append stop_l_8_30 stop_l_8_31)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_32 stop_l_8_33) (LevelN_append stop_l_8_34 (LevelN_append stop_l_8_35 stop_l_8_36))) (LevelN_append (LevelN_append stop_l_8_37 (LevelN_append stop_l_8_38 stop_l_8_39)) (LevelN_append stop_l_8_40 (LevelN_append stop_l_8_41 stop_l_8_42)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_43 stop_l_8_44) (LevelN_append stop_l_8_45 (LevelN_append stop_l_8_46 stop_l_8_47))) (LevelN_append (LevelN_append stop_l_8_48 stop_l_8_49) (LevelN_append stop_l_8_50 (LevelN_append stop_l_8_51 stop_l_8_52)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_53 stop_l_8_54) (LevelN_append stop_l_8_55 (LevelN_append stop_l_8_56 stop_l_8_57))) (LevelN_append (LevelN_append stop_l_8_58 (LevelN_append stop_l_8_59 stop_l_8_60)) (LevelN_append stop_l_8_61 (LevelN_append stop_l_8_62 stop_l_8_63))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_64 stop_l_8_65) (LevelN_append stop_l_8_66 (LevelN_append stop_l_8_67 stop_l_8_68))) (LevelN_append (LevelN_append stop_l_8_69 (LevelN_append stop_l_8_70 stop_l_8_71)) (LevelN_append stop_l_8_72 (LevelN_append stop_l_8_73 stop_l_8_74)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_75 stop_l_8_76) (LevelN_append stop_l_8_77 (LevelN_append stop_l_8_78 stop_l_8_79))) (LevelN_append (LevelN_append stop_l_8_80 (LevelN_append stop_l_8_81 stop_l_8_82)) (LevelN_append stop_l_8_83 (LevelN_append stop_l_8_84 stop_l_8_85)))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 358 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w7,w2,w4,w1,w13,w42,w91],[w10,w2,w4,w1,w13,w42,w91],[w22,w2,w4,w1,w13,w42,w91],[w57,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 358) (nx := stop_x_8) (decHints stop_P 436 [13641295295285383163,15880833561389549051,9034122939180448732,2819736014432763471,17896308524505872881,15848080568731005725,11231519643680378363,17986208560588774767,1007638181004164404,15708115083040905572,8678842726791454199,6883932330194478072,13689558580750005746,13519647455945030108,5832088733895155645,14433780572385926956,10672953129864163154,14221508854714876383,2742114859410778101,18093201537316622075,2232652862091919355,13634359514510712765,11078171603169512185,13661992786106470879,5712004660853891295,16091518814542487384,6858793663346989137,17892614369535785039,3455092898078937074,13392733302800718079,14826616039666285490,12621604854890372605,6984999879523899127,12876468080346314927,7052520596886730994,3385469912121302074,18157132659140104415,18101637840356965164,3200081913067921291,10050057002708814124,3677485932641030367,17492106156039763449,12621089423634470685,3183014822790541162,3231629544452944351,14902326484826011150,12868787427202948909,8001732004532846283,2160081786639605675,12613394112778603447,12498015679518813192,18153160763758087004,3385397345326694286,17014313481030135730,17007876921946497247,1022142155291368946,3413973887135260153,914000664266145481,17834781637636096479,9358236659687131165,16123726897822429370,16071989731019242625,17347727084636540545,441862488983837]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w162,w2,w4,w1,w13,w42,w91],[w100,w2,w4,w1,w13,w42,w91],[w39,w2,w1,w13,w42,w91],[w2,w1,w13,w25,w42,w91],[w2,w1,w13,w42,w70,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 358) (nx := stop_x_8) (decHints stop_P 383 [10511325813703422715,2157473659724413730,16078627238956819001,13898687871957476753,12884512012846128165,16081842746837182191,10511139721628755857,12620960951824883192,16081839213065084461,2158043486368787857,17779585366999819001,14826385098879757272,11664105460379674877,11664299895205535220,18059961223359704119,8205481683882059293,18348191692928720381,17415946472858515997,17272940325428649846,12969236602901477042,4493500595740472047,717962124469365755,16555767377533288043,10024436055705765555,17635871561975706079,13969986187880815389,13969939277869606336,13776049723443176898,12749068203183545271,4577904308600671227,12870157131086506931,18141026426486005243,10345682671465553835,13168401693227999126,18357199692627132310,2436974287560761275,7731869068300372978,2539868690305900395,2159113952351297010,12654392740045561741,10068918174828342416,13164197160780161019,13527355188804725910,2157835351862511611,1070990256267706317,1017235825432354348,935542243626814395,5899596005039845839,17474493871216148371,5628929538665685656,18112947735500684219,2158420037960380895,16275883837704232814,3162053788661924857,2161413219833143775,16073098553609403390,17599837674526913009,12988169248244179523,6853903527605671931,1070852985891238975,17938364127491125727,788657405820641053]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w154,w2,w1,w13,w42,w91],[w2,w4,w1,w13,w26,w42,w91],[w2,w4,w13,w26,w42,w91],[w69,w2,w4,w1,w13,w42,w91],[w69,w2,w4,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 358) (nx := stop_x_8) (decHints stop_P 425 [16099080020558572395,16081909022795938497,2159781620826422001,14493369697836808517,13771430547294985717,4535652449112617439,2187623716331975135,206935080825647907,11741762952971281858,5989608970781925259,17429708046626804191,4624619586039056157,9358474742621757365,12817018008188695029,11743751254704255800,16114717498796647157,15891864072767798721,13416184307662047791,11743336151821331963,12748053971120028207,3224328818591507192,3327175159554756382,12695072992942162655,16131944399024027087,1359895647908396802,1359856380025160385,1359821195216863938,7002522457034796531,3310850710489456421,3313262702552282513,1359925413558993857,3400766510451192638,13939167642371881146,2238902486977097202,2276884016653671923,12962137216302915059,2512906306255299320,11743338209116092594,2160090870101621295,17501771016574872783,3310395049760271500,2512835066621779778,3691255297780887031,5725376070320595679,16132507391521141502,8914836828410396450,3232612048704647903,1329148614597136158,9638649035161219807,10050683032944521951,17523280742461701439,2157755024429584154,12911594920551059832,13311865880751372472,16339290206962007928,4578909705513449651,16103521878097246141,206932748133387761,3665671929944138440,16102676401411514230,6785978156372080946,3673867329709224671,17360602008359138095,17494235910069019437,16074523479929516845,12989189686301684290,14789693443742356472,12186163552207106530,12962137285016154927,4599293121717588984,17230206197283682493,7218693187825524268]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w2,w4,w277,w1,w13,w42,w91],[w2,w4,w1,w13,w42,w211,w91],[w145,w2,w4,w1,w13,w42,w91],[w46,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 358) (nx := stop_x_8) (decHints stop_P 426 [13506026159500145388,13257202521710247859,17343471773567753715,13275287823951274664,3312471054616481475,17058278374232616084,17504397866149096831,16103480481175878941,3278599067537451745,198352872593552108,17344136607480562399,13886225808604487612,3312682157931159429,3333472004135057312,15199851569988176654,13781823035172269858,13426671690742544416,373221399343521706,15829503840824995762,16275778356763618346,3297403682405756459,5845160777487348411,3310803452562178783,5932048930655429348,13898719976691523409,3314013510401449762,16310953467360698965,17821552016794566579,12838551824405529901,2504801777921203195,3179024922396929522,13055357372401443372,12658131153731896034,13428592669720703658,3370912350930387629,3665786072993691422,3312164785397574327,2328130465846254549,2175048266463030046,13812750835658984232,1598200473452948979,14654692000966827963,3904040523954793933,18144733707474493195,13098087384579247063,14295233728458331584,12698837117594385198,16085569175608668259,13776162397092034593,16336243379004190412,13110590929861850608,3310968347107833330,6355387344163393536,5849141134016368395,17330447232891226961,548539356]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w2,w4,w87,w1,w13,w42,w91],[w144,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w42,w377,w91],[w155,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 358) (nx := stop_x_8) (decHints stop_P 393 [18203392354990123883,13228811500281396003,13470898942081384319,2158845172530028019,7772205651368762380,2160147682997033998,5556865597965233068,2242216361851841387,13127415410038939243,4237738196491592415,8222675111473275615,17536075723011448594,4121602281443422253,6637552545463197463,17502624015636397902,18123715602720503597,17779585382252253109,13972055498454423341,8587792933148020173,2919567169748692213,16111396737303212767,6875707301810260594,2160143666834892474,6897538118604157783,16095053580971664842,16086413580214646481,3311610162894516977,3831988803689379857,3340729697631022584,6799528537598930419,17429715862530474722,17501788725043816221,13970160607474931501,16302516209272922929,15865551020164328902,16302516226539400114,3600396948318137842,2504777915065380339,3495601598421421612,18103215893531444060,3300788344744311563,14677855905701331679,13087192085386563070,18066773604326452730,3310341313595725869,14376298887599473512,6862277416199535406,2515293311500207029,4265801779154620895,9015629125235302380,4548068622985215532,16135488228659891698,17492756120738151504,2355913432188592429,16342563450796175538,12745962177914874912,138800]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w255,w2,w4,w1,w13,w42,w91],[w2,w4,w1,w13,w256,w42,w91],[w131,w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 358) (nx := stop_x_8) (decHints stop_P 280 [7724794036886052339,934130847246507115,3705601454068980843,3684194531776073308,16626304023684459612,16342577163695760880,9216931082706361841,3344800529747146188,2157477881788813791,16094857083892951919,5971760109118996994,3976104310344068597,9105201320791121500,17358759411077120735,807898276420336437,10965688672396866015,2157822982348339979,12871057297653894137,7740522407770519222,7772205495724180191,13972057143422905308,3665821236755117029,16130711824530419195,7124426158635859074,17306262330928144564,3704261205326817325,16307072618593301298,7740553260800094129,12618512975568559324,17357446006758890603,16080434462491613485,2442572514655871890,1799769584109841244,2171176882926975546,7719986363005124444,4493499973721567851,16300289427205225715,6639205470808315329,13049166276255534]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ (stop_d_9_3 ++ (stop_d_9_4 ++ stop_d_9_5)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append stop_l_9_3 (LevelN_append stop_l_9_4 stop_l_9_5)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 25 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w2,w4,w1,w13,w42,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 25) (nx := stop_x_9) (decHints stop_P 59 [18424594475805039836,12033543849779198932,18112453939990192123,15905022619358801628,3202936706379325246,8010801971945995871,14006112369996978686,17492616329435674053,6631268286386154742,94044]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 6150456709060034544
def wit : Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [11, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 36) (p2 := 38) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129881__k13

theorem PEqualNP.Outside.V_meta_129881__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6150456709060034544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6150456709060034544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129881__k13.upper, PEqualNP.Outside.V_meta_129881__k13.lower⟩
