import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_133795__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 13889313184910721216
def w2 : Nat := 14757395258967641292
def w3 : Nat := 868082074056920076
def w4 : Nat := 17361641481138401520
def w5 : Nat := 16204198715729174752
def w6 : Nat := 15914838024376868060
def w7 : Nat := 17216961135462248174
def w8 : Nat := 2459565876494606882
def w9 : Nat := 11574427654092267680
def w10 : Nat := 5787213827046133840
def w11 : Nat := 12731870419501494448
def w12 : Nat := 16927600444109941482
def w13 : Nat := 4919131752989213764
def w14 : Nat := 3472328296227680304
def w15 : Nat := 18014673391583296000
def w16 : Nat := 18374966859414961920
def w17 : Nat := 18085043209519168250
def w18 : Nat := 723401728380766730
def w19 : Nat := 9838263505978427528
def w20 : Nat := 11719107999768421026
def w21 : Nat := 17651002172490708212
def w22 : Nat := 10127624197330734220
def w23 : Nat := 18229723555195321596
def w24 : Nat := 12587190073825341102
def w25 : Nat := 9982943851654580874
def w26 : Nat := 18226345803934399728
def w27 : Nat := 12259548201515919906
def w28 : Nat := 14699973487531969536
def w29 : Nat := 57421771435671756
def w30 : Nat := 18442521884633399280
def w31 : Nat := 3675780665158336266
def w32 : Nat := 9838113388281462784
def w33 : Nat := 12731729132257292336
def w34 : Nat := 14757170082422194176
def w35 : Nat := 4254493217410187018
def w36 : Nat := 3526372316402430192
def w37 : Nat := 11719116830221183658
def w38 : Nat := 9982802564410378762
def w39 : Nat := 17072196900484849824
def w40 : Nat := 18432387754677305088
def w41 : Nat := 2459715994191571626
def w42 : Nat := 3675217672255110912
def w43 : Nat := 3472540227093983472
def w44 : Nat := 14178673876263027908
def w45 : Nat := 18377781652132396810
def w46 : Nat := 18446462603027742720
def w47 : Nat := 4919281870686178508
def w48 : Nat := 17709549019199763712
def w49 : Nat := 4629912348881109184
def w50 : Nat := 18422817605466914560
def w51 : Nat := 18429010054955990784
def w52 : Nat := 18229710309516177648
def w53 : Nat := 18442520853841248000
def w54 : Nat := 8102240645108789488
def w55 : Nat := 18413247456256524032
def w56 : Nat := 13455342791504362234
def w57 : Nat := 13889312360277000192
def w58 : Nat := 4543075394400304896
def w59 : Nat := 17307598285597372656
def w60 : Nat := 13889101254044418048
def w61 : Nat := 868068828377776128
def w62 : Nat := 3529750016123744496
def w63 : Nat := 3688729501932519408
def w64 : Nat := 4919273040233415876
def w65 : Nat := 18413810449159749386
def w66 : Nat := 8431007884749370624
def w67 : Nat := 3472329120861401328
def w68 : Nat := 1084258103216312064
def w69 : Nat := 14757394382794312704
def w70 : Nat := 11574990646995493034
def w71 : Nat := 13889313236450328780
def w72 : Nat := 9838676381184688138
def w73 : Nat := 868294004923223244
def w74 : Nat := 6872211557990727680
def w75 : Nat := 47851476196393130
def w76 : Nat := 5497853135693827148
def w77 : Nat := 5497994422938029260
def w78 : Nat := 9259626012575059148
def w79 : Nat := 2315026818062655648
def w80 : Nat := 17723071912712929280
def w81 : Nat := 17654379923751630080
def w82 : Nat := 578937728797297868
def w83 : Nat := 5787390436101386480
def w84 : Nat := 12297641735351828480
def w85 : Nat := 14901859258551110154
def w86 : Nat := 6125175870115086080
def w87 : Nat := 18085032171453214960
def w88 : Nat := 10127482910086532108
def w89 : Nat := 12587011257156897804
def w90 : Nat := 9259542123273814144
def w91 : Nat := 17578393774649966592
def w92 : Nat := 14703351238792891404
def w93 : Nat := 54044020174749888
def w94 : Nat := 17361376567555522560
def w95 : Nat := 71776119077928960
def w96 : Nat := 57420895262343168
def w97 : Nat := 67555025218437360
def w98 : Nat := 15046614663075745872
def w99 : Nat := 723578337436019370
def w100 : Nat := 11574438692158220970
def w101 : Nat := 13889326430589865164
def w102 : Nat := 3038428546443422378
def w103 : Nat := 12153140206344118432
def w104 : Nat := 18378344559136276224
def w105 : Nat := 17348129651460993024
def w106 : Nat := 14754017507706719424
def w107 : Nat := 14770681912099602672
def w108 : Nat := 1148435428713435120
def w109 : Nat := 1081144286285725440
def w110 : Nat := 14178532589018825796
def w111 : Nat := 5497844305241064516
def w112 : Nat := 578721382704613384
def w113 : Nat := 1085086035472220160
def w114 : Nat := 11574251045037015040
def w115 : Nat := 225176545447116
def w116 : Nat := 723390690314813440
def w117 : Nat := 3038287259199220266
def w118 : Nat := 4557361348983324672
def w119 : Nat := 18378344610675883788
def w120 : Nat := 17294086455919964160
def w121 : Nat := 1080880403494997760
def w122 : Nat := 11577242446809702570
def w123 : Nat := 12249977906276641280
def w124 : Nat := 18374686483949813760
def w125 : Nat := 13455119822572105776
def w126 : Nat := 17216698429492559872
def w127 : Nat := 17216923606038006988
def w128 : Nat := 14974187289516638208
def w129 : Nat := 6148820867675914240
def w130 : Nat := 3689292520605548544
def w131 : Nat := 48038393178422010
def w132 : Nat := 17348077699536568512
def w133 : Nat := 18446744072850558156
def w134 : Nat := 48038397204953850
def w135 : Nat := 9607679440990770
def w136 : Nat := 47850750083727360
def w137 : Nat := 18432332555757604044
def w138 : Nat := 18446744069414584320
def w139 : Nat := 13563781601833008
def w140 : Nat := 17364467268165757674
def w141 : Nat := 72057589754145450
def w142 : Nat := 1152657617700129450
def w143 : Nat := 18216159773593488588
def w144 : Nat := 1152921500490836650
def w145 : Nat := 17293822573129236480
def w146 : Nat := 70644695842880250
def w147 : Nat := 11574251046384435200
def w148 : Nat := 12297641736783462400
def w149 : Nat := 791220636389931770
def w150 : Nat := 18398705680530800640
def w151 : Nat := 17316428875793694720
def w152 : Nat := 17678129739899863040
def w153 : Nat := 17294104043005725900
def w154 : Nat := 70644695837616810
def w155 : Nat := 13902876966512554224
def w156 : Nat := 48038393173158570
def w157 : Nat := 1085086039514480640
def w158 : Nat := 17364467264940321450
def w159 : Nat := 12297641736699248640
def w160 : Nat := 768614333725473530
def w161 : Nat := 187647121226490
def w162 : Nat := 17293910534059458560
def w163 : Nat := 18374779942438176000
def w164 : Nat := 17364191317323284480
def w165 : Nat := 12297829383820475130
def w166 : Nat := 732444249449708090
def w167 : Nat := 18374686483965604080
def w168 : Nat := 48038393979517626
def w169 : Nat := 18446462602219290624
def w170 : Nat := 4042322160
def w171 : Nat := 768614333721262778
def w172 : Nat := 48038393174211258
def w173 : Nat := 3674937296789962752
def w174 : Nat := 18432951803337179136
def w175 : Nat := 48126354108644090
def w176 : Nat := 17293822573144965120
def w177 : Nat := 18422724877122972330
def w178 : Nat := 18441677527564681216
def w179 : Nat := 18441940233534360780
def w180 : Nat := 18446462602168762368
def w181 : Nat := 47850750335713280
def w182 : Nat := 17364467268972116730
def w183 : Nat := 18446744073692774400
def w184 : Nat := 17361641480329937088
def w185 : Nat := 67818908009165040
def w186 : Nat := 1085086036280672256
def w187 : Nat := 72057589742960640
def w188 : Nat := 768702638253079290
def w189 : Nat := 48126697706027770
def w190 : Nat := 12320435685142756090
def w191 : Nat := 67818912035696880
def w192 : Nat := 1085086035487948800
def w193 : Nat := 723401728396557050
def w194 : Nat := 17361641481122611200
def w195 : Nat := 4278190080
def w196 : Nat := 14771806776916233420
def w197 : Nat := 4294901760
def w198 : Nat := 18014673387405376250
def w199 : Nat := 71777218556067840
def w200 : Nat := 18082228416634616570
def w201 : Nat := 6149102338071383244
def w202 : Nat := 6149102338356595916
def w203 : Nat := 17293822573134499920
def w204 : Nat := 17316428875798958160
def w205 : Nat := 18446744073703959210
def w206 : Nat := 18446462601596108800
def w207 : Nat := 18446687779573189836
def w208 : Nat := 18446744072277895850
def w209 : Nat := 14770959040569474300
def w210 : Nat := 14771806776918470382
def w211 : Nat := 45212605344706800
def w212 : Nat := 11574427655439708400
def w213 : Nat := 9268584645420708080
def w214 : Nat := 18377512271783528970
def w215 : Nat := 18401531468364515850
def w216 : Nat := 13898355705979662576
def w217 : Nat := 3679741136106160128
def w218 : Nat := 18062524867779689130
def w219 : Nat := 4278255360
def w220 : Nat := 14757395259826621644
def w221 : Nat := 768438412666092218
def w222 : Nat := 1152640029898506240
def w223 : Nat := 14757395259776105724
def w224 : Nat := 808464432
def w225 : Nat := 723578337436039930
def w226 : Nat := 18422724877128235770
def w227 : Nat := 18062524867784932090
def w228 : Nat := 18062436906854710010
def w229 : Nat := 18085043208171727530
def w230 : Nat := 18446744070270222336
def w231 : Nat := 18442505391943188480
def w232 : Nat := 1083689702691351210
def w233 : Nat := 18229723554386857164
def w234 : Nat := 17361641477096079360
def w235 : Nat := 3688501078388637696
def w236 : Nat := 3689348814738554880
def w237 : Nat := 18446744073456906480
def w238 : Nat := 14771806776717275376
def w239 : Nat := 4210752250
def w240 : Nat := 3689348813882916864
def w241 : Nat := 9847871185692064506
def w242 : Nat := 47851476201700090
def w243 : Nat := 18374966859414896640
def w244 : Nat := 18062436906838919690
def w245 : Nat := 14355224620892160
def w246 : Nat := 18446744072900890572
def w247 : Nat := 71776123104460800
def w248 : Nat := 18446462598985482240
def w249 : Nat := 72057589756382412
def w250 : Nat := 18374686483952971824
def w251 : Nat := 18422724873085913610
def w252 : Nat := 12297829382742522554
def w253 : Nat := 12297829379778152970
def w254 : Nat := 12297829379778214650
def w255 : Nat := 2459565876764095026
def w256 : Nat := 17216923606307491020
def w257 : Nat := 3674993371882992384
def w258 : Nat := 47851480228231930
def w259 : Nat := 17341948927237880570
def w260 : Nat := 14974412466062085324
def w261 : Nat := 18422818334185269930
def w262 : Nat := 18432388629994982604
def w263 : Nat := 13511005849006128
def w264 : Nat := 67555029245030640
def w265 : Nat := 14355224671223808
def w266 : Nat := 71776123356119040
def w267 : Nat := 70644695837637290
def w268 : Nat := 17294086455935693040
def w269 : Nat := 18422548955252001290
def w270 : Nat := 263882806456560
def w271 : Nat := 768438411849239050
def w272 : Nat := 18422537230001766400
def w273 : Nat := 23925377315307520
def w274 : Nat := 24019200859176960
def w275 : Nat := 18422724872844782250
def w276 : Nat := 24206843706657996
def w277 : Nat := 262705969679564
def w278 : Nat := 22606306706780400
def w279 : Nat := 18422724872833597440
def w280 : Nat := 4289374890
def w281 : Nat := 18398705676252610560
def w282 : Nat := 18446744069425769130
def w283 : Nat := 17341860966307658490
def w284 : Nat := 17293822573145026800
def w285 : Nat := 48126701732559610
def w286 : Nat := 11597033956761989360
def w287 : Nat := 18062436906849446570
def w288 : Nat := 12297917688348080890
def w289 : Nat := 723401728391293610
def w290 : Nat := 18422724875696908970
def w291 : Nat := 13563782407139376
def w292 : Nat := 18432332554901966028
def w293 : Nat := 18374686479671623680
def w294 : Nat := 3472328296224522240
def w295 : Nat := 3472328295422373936
def w296 : Nat := 12321848579054021290
def w297 : Nat := 18422724877112445450
def w298 : Nat := 768614333709683210
def w299 : Nat := 3458764514629005360
def w300 : Nat := 15790320
def w301 : Nat := 14987698088398749696
def w302 : Nat := 70644695837637370
def w303 : Nat := 1098596835162783744
def w304 : Nat := 12320347725554711290
def w305 : Nat := 12252792696309680650
def w306 : Nat := 12321755121991723690
def w307 : Nat := 12249977903435655850
def w308 : Nat := 71777214277877760
def w309 : Nat := 18085043205324864250
def w310 : Nat := 18014673391599680250
def w311 : Nat := 18446744072109465760
def w312 : Nat := 1347440720
def w313 : Nat := 1157442765409226768
def w314 : Nat := 18446744073441116160
def w315 : Nat := 17316604797659443280
def w316 : Nat := 6124988953138320640
def w317 : Nat := 18446744072277852160
def w318 : Nat := 18441940234392235758
def w319 : Nat := 18446744073706196172
def w320 : Nat := 2459565876780933666
def w321 : Nat := 187651163486970
def w322 : Nat := 187647121205930
def w323 : Nat := 17216961134889585868
def w324 : Nat := 5787213829741015280
def w325 : Nat := 18422537229990625280
def w326 : Nat := 18422724877111787520
def w327 : Nat := 6124895497513249450
def w328 : Nat := 17361641479790960800
def w329 : Nat := 6196953082978020010
def w330 : Nat := 18374686483955384320
def w331 : Nat := 67555025218498800
def w332 : Nat := 71777214289062570
def w333 : Nat := 2863311530
def w334 : Nat := 17294086456098880170
def w335 : Nat := 18374686483960998570
def w336 : Nat := 67818910693519600
def w337 : Nat := 17293822573308193450
def w338 : Nat := 18374966859426081450
def w339 : Nat := 18374702976624234240
def w340 : Nat := 18374790937554456320
def w341 : Nat := 11529215050095001600
def w342 : Nat := 2459528347356692480
def w343 : Nat := 18398716675647082240
def w344 : Nat := 18437136395073801420
def w345 : Nat := 17361376911152906320
def w346 : Nat := 18446462603011031040
def w347 : Nat := 858980352
def w348 : Nat := 768438411859724970
def w349 : Nat := 14987923264947342540
def w350 : Nat := 18216212550151634124
def w351 : Nat := 18062525211377072890
def w352 : Nat := 18085043208171748090
def w353 : Nat := 17361641477096141040
def w354 : Nat := 18446744073692839680
def w355 : Nat := 18374966855388430080
def w356 : Nat := 12297829383820454570
def w357 : Nat := 4042260480
def w358 : Nat := 67553998452817920
def w359 : Nat := 17361376567539793920
def w360 : Nat := 12321755120565660330
def w361 : Nat := 22606302669721680
def w362 : Nat := 12297829383899097770
def w363 : Nat := 17361641477111869680
def w364 : Nat := 18445899429685546188
def w365 : Nat := 18229670572478745804
def w366 : Nat := 12321843081495882410
def w367 : Nat := 18446744069414646000
def w368 : Nat := 18432388836153425148
def w369 : Nat := 18445331179787430570
def w370 : Nat := 18377512271794055850
def w371 : Nat := 217017207902896128
def w372 : Nat := 2825787844242090
def w373 : Nat := 18445896337356278988
def w374 : Nat := 12321848578890854640
def w375 : Nat := 18422818335611333290
def w376 : Nat := 12297829383820413450
def w377 : Nat := 17361641481138339840
def w378 : Nat := 18374966859414900480
def w379 : Nat := 17361464872083128320
def w380 : Nat := 12249790990642053120
def w381 : Nat := 17361377598347673840
def w382 : Nat := 18446744069414649600
def w383 : Nat := 18432388630045315020
def w384 : Nat := 18446743854666207180
def w385 : Nat := 14771750483588533452
def w386 : Nat := 3674937296793120816
def w387 : Nat := 12297829382478297850
def w388 : Nat := 768614333720210090
def w389 : Nat := 12252616777133591050
def w390 : Nat := 6148820870370754560
def w391 : Nat := 2459528347339849728
def w392 : Nat := 18374966855388368640
def w393 : Nat := 18374686479923281920
def w394 : Nat := 48038393162631690
def w395 : Nat := 6124895497334292480
def w396 : Nat := 18432107378406850560
def w397 : Nat := 71776119077990640
def w398 : Nat := 18422724875780795050
def w399 : Nat := 48038395857513130
def w400 : Nat := 18432332554952297676
def w401 : Nat := 12249790989299875840
def w402 : Nat := 3684544975424594466
def w403 : Nat := 4031795280
def w404 : Nat := 6124895497350082800
def w405 : Nat := 15982374357897628876
def w406 : Nat := 47851476196436650
def w407 : Nat := 18446463698227691520
def w408 : Nat := 18374873400937720490
def w409 : Nat := 18374686483966525440
def w410 : Nat := 71964131265784490
def w411 : Nat := 17294087486712115440
def w412 : Nat := 17361641481122672640
def w413 : Nat := 67817877217013760
def w414 : Nat := 72056494543077120
def w415 : Nat := 17293823603921387760
def w416 : Nat := 18085043209513925290
def w417 : Nat := 17293822573144965360
def w418 : Nat := 17361377598331944960
def w419 : Nat := 18446744072266711040
def w420 : Nat := 6172933887823096490
def w421 : Nat := 12297829382461849600
def w422 : Nat := 18446462598732840960
def w423 : Nat := 18446744073703915520
def w424 : Nat := 18446462603022172160
def w425 : Nat := 17339035178473943280
def w426 : Nat := 18422537230007336960
def w427 : Nat := 264917625139440
def w428 : Nat := 6148914691230924800
def w429 : Nat := 4042980090
def w430 : Nat := 45212609371238640
def w431 : Nat := 11596769043179110400
def w432 : Nat := 6124895494649937920
def w433 : Nat := 18446650248717314730
def w434 : Nat := 12320347380615129770
def w435 : Nat := 12320435685137492650
def w436 : Nat := 18378908608617185280
def w437 : Nat := 18446462603012014080
def w438 : Nat := 11574427654097531120
def w439 : Nat := 18085043209513904810
def w440 : Nat := 18229723555192163532
def w441 : Nat := 18446727516610560000
def w442 : Nat := 71963766193564330
def w443 : Nat := 18374874131082160810
def w444 : Nat := 18085043208171748010
def w445 : Nat := 12297829383820454650
def w446 : Nat := 17348130475289395392
def w447 : Nat := 18446743854666206412
def w448 : Nat := 281251638463692
def w449 : Nat := 18432107378356518912
def w450 : Nat := 17361376773713965104
def w451 : Nat := 14770906058658204876
def w452 : Nat := 18216212755504758012
def w453 : Nat := 17294087482685583600
def w454 : Nat := 18374966855136771840
def w455 : Nat := 71777218572779520
def w456 : Nat := 71777218320138240
def w457 : Nat := 12297829381041400490
def w458 : Nat := 1080880407521529600
def w459 : Nat := 18446744073692778240
def w460 : Nat := 67555029244969200
def w461 : Nat := 18419722480234004480
def w462 : Nat := 11600991167830753280
def w463 : Nat := 18419899089289257120
def w464 : Nat := 6196671613727866880
def w465 : Nat := 18446744072266754560
def w466 : Nat := 4294945450
def w467 : Nat := 18422818335611355050
def w468 : Nat := 18374779942438196480
def w469 : Nat := 17338858569413427200
def w470 : Nat := 17339123139398922400
def w471 : Nat := 18422553765625859850
def w472 : Nat := 264913582878960
def w473 : Nat := 22782911724974320
def w474 : Nat := 18374873400926579200
def w475 : Nat := 18422537960146206890
def w476 : Nat := 11596945995831746800
def w477 : Nat := 12321567108377804800
def w478 : Nat := 18446744070840669440
def w479 : Nat := 12297829383904668330
def w480 : Nat := 17361464872083148880
def w481 : Nat := 4042281040
def w482 : Nat := 18374874131071019690
def w483 : Nat := 18446744070846218240
def w484 : Nat := 1431633920
def w485 : Nat := 6124895497502064640
def w486 : Nat := 12297829379609722880
def w487 : Nat := 12297829383904624640
def w488 : Nat := 18446744073620093610
def w489 : Nat := 18446744072277916410
def w490 : Nat := 18446479158695037450
def w491 : Nat := 18374966857988876800
def w492 : Nat := 18374686482523750400
def w493 : Nat := 281470681787050
def w494 : Nat := 18374966859414940160
def w495 : Nat := 17361376567555543120
def w496 : Nat := 18374686483949835520
def w497 : Nat := 18374966856562791680
def w498 : Nat := 18374686483949857280
def w499 : Nat := 264916446149370
def w500 : Nat := 11184810
def w501 : Nat := 18374686481097687040
def w502 : Nat := 176609055273200
def w503 : Nat := 5787390434753966320
def w504 : Nat := 6149091298860134640
def w505 : Nat := 6148914689804861440
def w506 : Nat := 18062249259728240640
def w507 : Nat := 4205509290
def w508 : Nat := 18446744073709486080
def w509 : Nat := 275608051448490
def w510 : Nat := 18446744069593500330
def w511 : Nat := 18446744069682954240
def w512 : Nat := 18446744073441177600
def w513 : Nat := 18446462602759372800
def w514 : Nat := 12297829383815232170
def w515 : Nat := 18446462599001210880
def w516 : Nat := 12320347724212513530
def w517 : Nat := 12252792698994076170
def w518 : Nat := 18014585430653053440
def w519 : Nat := 4210731690
def w520 : Nat := 18446744069583055530
def w521 : Nat := 18446744069666307840
def w522 : Nat := 18084954903644121770
def w523 : Nat := 18446744073456844800
def w524 : Nat := 12297829379778194090
def w525 : Nat := 18374966855136706560
def w526 : Nat := 2863332090
def w527 : Nat := 12297917687000660730
def w528 : Nat := 18446744072277854730
def w529 : Nat := 12297652773417781770
def w530 : Nat := 18422730374681112490
def w531 : Nat := 72041097068544000
def w532 : Nat := 18374967885928919280
def w533 : Nat := 18446479160109960960
def w534 : Nat := 72041097068605680
def w535 : Nat := 723401731075648170
def w536 : Nat := 4026593280
def w537 : Nat := 61680
def w538 : Nat := 280375465148160
def w539 : Nat := 4042260720
def w540 : Nat := 71777214294589440
def w541 : Nat := 14757451553103989964
def w542 : Nat := 12297829379788638890
def w543 : Nat := 18446462603027804400
def w544 : Nat := 18374686483949875200
def w545 : Nat := 12297829382473054970
def w546 : Nat := 12297829382472993290
def w547 : Nat := 18446742978492890880
def w548 : Nat := 18446744069430374640
def w549 : Nat := 12321754755499010730
def w550 : Nat := 47851479048563370
def w551 : Nat := 6148914691230946560
def w552 : Nat := 72057589743025920
def w553 : Nat := 12249977906287782570
def w554 : Nat := 17339035178468679840
def w555 : Nat := 23925373025976320
def w556 : Nat := 24019196580986880
def w557 : Nat := 18446744070840647680
def w558 : Nat := 67553994426286080
def w559 : Nat := 67818907993374720
def w560 : Nat := 48038396025285290
def w561 : Nat := 12297829379620907690
def w562 : Nat := 12249790989311060650
def w563 : Nat := 187649984473770
def w564 : Nat := 17361641477096140800
def w565 : Nat := 18446744072277917610
def w566 : Nat := 6148914689804883200
def w567 : Nat := 768437724664957450
def w568 : Nat := 1030792212720
def w569 : Nat := 18446650250143378090
def w570 : Nat := 264913598607600
def w571 : Nat := 263882790727920
def w572 : Nat := 67818907993436400
def w573 : Nat := 12297652770722941450
def w574 : Nat := 2863267840
def w575 : Nat := 12297829379609766570
def w576 : Nat := 5787213829740974160
def w577 : Nat := 6124988955990447360
def w578 : Nat := 723401731075607050
def w579 : Nat := 18420003542893920160
def w580 : Nat := 6845575888801652480
def w581 : Nat := 5764695485306654720
def w582 : Nat := 5787125522518507520
def w583 : Nat := 18446650250148948650
def w584 : Nat := 281105609588650
def w585 : Nat := 18398611856975790080
def w586 : Nat := 1426085120
def w587 : Nat := 17361553176610775200
def w588 : Nat := 71776849222369450
def w589 : Nat := 18446650245854003200
def w590 : Nat := 18374967589559402410
def w591 : Nat := 18446744069414628010
def w592 : Nat := 11574515958619894000
def w593 : Nat := 12250071364765024000
def w594 : Nat := 18422818335600213760
def w595 : Nat := 6124988955990490880
def w596 : Nat := 6148820870539182080
def w597 : Nat := 18446744073709529770
def w598 : Nat := 18446462600164474880
def w599 : Nat := 18446462603027786410
def w600 : Nat := 18446556426588323840
def w601 : Nat := 18446463633819894000
def w602 : Nat := 18378908608601456640
def w603 : Nat := 18084954904991541930
def w604 : Nat := 17361376563513262080
def w605 : Nat := 18374967890207113200
def w606 : Nat := 281470681743360
def w607 : Nat := 2694881440
def w608 : Nat := 6148914326164296960
def w609 : Nat := 17361640450346250240
def w610 : Nat := 12297922840961417130
def w611 : Nat := 18446463693949501440
def w612 : Nat := 12249978636421081770
def w613 : Nat := 18446742978492825600
def w614 : Nat := 6148914691236495360
def w615 : Nat := 12297923206033615530
def w616 : Nat := 12297641735351872170
def w617 : Nat := 17361376567555584240
def w618 : Nat := 18374967954631622400
def w619 : Nat := 18374686483949879040

def s0_T : Nat := 7668058320836127338
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,8,32,64]
def s0_QM : List Nat := [1,4,16,128]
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
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w0,w1],[w3,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w4]]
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
def s1_d_1 : List (List Nat) := [[w2,w5],[w6,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w2,w7,w4],[w8,w2,w4],[w9,w2,w4],[w10,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 1880844493789993498
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,8,16]
def s2_QM : List Nat := [1,4,32,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w0,w11],[w12,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w7,w4],[w13,w0,w4],[w0,w1,w4],[w14,w0,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 7378697629483820646
def s3_R : List Nat := [0,1]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4]
def s3_QM : List Nat := [1,8]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 2 2 4 5 15 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_1 : List (List Nat) := [[w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 2 := lowSearch s3_B s3_l_1 (by decide +kernel)

def s4_T : Nat := 1941081057943100144
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (12297829382473034410,2,[2,3],false) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,2,[2,3],false)]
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(2,0,1)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [16,32,64,128,512,2048,4096]
def s4_QM : List Nat := [1,2,4,8,256,1024,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 5 5 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,1,3,5,4,6,7,8]]
def s4_d_3 : List (List Nat) := [[w0,w2,w4,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [3]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 1 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w9,w0,w2,w4,w16],[w0,w2,w4,w17,w16],[w18,w0,w2,w4,w16],[w10,w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 1) (nx := s4_x_3) (decHints s4_P 12 [35528527446786]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 4 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 4) (nx := s4_x_4) (decHints s4_P 19 [3315741722290291200,504507906]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 9404222468949967490
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,128]
def s5_QM : List Nat := [1,4,8,16,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,3,2,1]]
def s5_d_1 : List (List Nat) := [[w18,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w19,w0,w4],[w18,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 7957419012188434030
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64]
def s6_QM : List Nat := [1,16,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[1,0,2,3]]
def s6_d_1 : List (List Nat) := [[w20,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w9,w0,w2],[w18,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12801]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 9476281162516300674
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (18374966859414961920,4,[1,2,0],true) := mkSlice (w := 8) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (12297829382473034410,2,[1,2],true) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[1,2,0],true),(12297829382473034410,2,[1,2],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,2)]),(0,[(0,0,1)]),(0,[(2,0,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1]],[1,7,8,9,15],[0,2,3,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,128,256,512,32768]
def s7_QM : List Nat := [1,4,8,16,32,64,1024,2048,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 6 6 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,8,2,6,12,9,15,3,4,5,7,13,14,16,10],[11,19]]
def s7_d_3 : List (List Nat) := [[w0,w2,w21,w16],[w22,w0,w4,w16],[w0,w1,w23,w16],[w24,w2,w4,w16],[w25,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [3]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 5 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w19,w0,w2,w4,w16],[w0,w2,w7,w4,w16],[w18,w0,w2,w4,w16],[w13,w0,w2,w4,w16],[w0,w1,w2,w4,w16],[w0,w2,w4,w23,w16],[w3,w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 5) (nx := s7_x_3) (decHints s7_P 24 [85591800508684289,24510754]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 7 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 7) (nx := s7_x_4) (decHints s7_P 25 [72122614234378420,1360104708464397070,224]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 12442509728149187756
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128]
def s8_QM : List Nat := [1,2,16,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 9868100308783237362
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true),(1085102592571150095,4,[0,1,3],false),(14757395258967641292,3,[0,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,4,5,6,7,11,15],[0,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,16,32,64,128,2048,32768]
def s9_QM : List Nat := [1,4,8,256,512,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,4,5,3,2,6]]
def s9_d_3 : List (List Nat) := [[w0,w2,w26,w16],[w27,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w0,w28,w2,w4,w16],[w29,w0,w2,w4,w16],[w0,w2,w16,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 8 [289681426]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 3 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 13 [1015017815576288224]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 9235334905903874090
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,15],[0,2,4,6,7,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,32,32768]
def s10_QM : List Nat := [1,4,16,64,128,256,512,1024,2048,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [2272]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 3083886901221665484
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s11_B s6_B s6_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,64,128,512,2048,8192]
def s11_QM : List Nat := [1,2,16,32,256,1024,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1504]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 9845019008500271264
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [32,128,2048,32768]
def s12_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 4095 4 12 4096 68736258049 281474976710655 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_3 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 9870352142957185274
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s13_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 182961526633267850
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,8,128,512]
def s14_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 9476364210003955466
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,6,[4,3,2,1],true) := mkSlice (w := 1) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (18374966859414961920,5,[4,2,0,1],true) := mkSlice (w := 8) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (9838263505978427528,4,[4,3,2],true) := mkSlice (w := 3) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (47851476196393130,4,[2,1,4],true) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (12249977906276641280,4,[4,2,1],true) := mkSlice (w := 9) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (18374686483949813760,4,[1,2,0],true) := mkSlice (w := 24) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SliceProp true s15_R s15_T (281470681808895,4,[3,1,0,2],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SliceProp true s15_R s15_T (6148914691236517205,4,[3,1,2,4],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SliceProp true s15_R s15_T (6124988953138320640,3,[4,2,1],true) := mkSlice (w := 8) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SliceProp true s15_R s15_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s15_B s8_B s8_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,6,[4,3,2,1],true),(18446462603027742720,6,[0,1,2,3],false),(14757395258967641292,6,[0,2,3,4],false),(71777214294589695,5,[0,1,4,2],false),(18374966859414961920,5,[4,2,0,1],true),(9838263505978427528,4,[4,3,2],true),(47851476196393130,4,[2,1,4],true),(12249977906276641280,4,[4,2,1],true),(57421771435671756,4,[0,2,4],false),(71776119077928960,4,[0,1,2],false),(18374686483949813760,4,[1,2,0],true),(17361641481138401520,4,[1,0,3,4],false),(281470681808895,4,[3,1,0,2],false),(6148914691236517205,4,[3,1,2,4],false),(6124988953138320640,3,[4,2,1],true),(13889313184910721216,3,[0,3,4],false)]
set_option maxRecDepth 16384 in
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_15
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(5,[(3,1,2)]),(1,[(0,0,1)]),(10,[(0,1,2)]),(0,[(3,0,2)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(0,[(2,0,2)]),(2,[(2,1,3),(3,4,0)]),(5,[(3,0,1)]),(2,[(1,2,3)]),(2,[(0,0,1),(1,2,3)]),(6,[(0,1,2)]),(6,[(2,1,2)]),(0,[(1,0,2)]),(10,[(2,0,2)]),(1,[(2,0,2)]),(10,[(2,0,2),(3,3,1)]),(1,[(3,0,2)]),(10,[(2,1,2)]),(5,[(3,0,1),(3,3,2)]),(2,[(2,0,1),(1,2,3)]),(1,[(3,0,2),(3,4,1)]),(2,[(0,0,3),(1,4,2)]),(1,[(0,1,2)]),(2,[(2,1,3)]),(1,[(2,1,2)]),(2,[(0,1,3)]),(1,[(1,1,2)]),(1,[(3,1,2)]),(1,[(0,1,2),(1,1,2)]),(1,[(2,0,1),(3,1,3)]),(1,[(2,0,1)]),(1,[(3,1,2),(3,4,0)]),(2,[(0,1,3),(1,4,2)]),(1,[(3,1,2),(1,4,0)]),(1,[(3,0,1)]),(7,[(0,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,8,9,10,11,14,15,17,23,24,25,31],[0,2,4,5,6,7,12,13,16,18,19,20,21,22,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,256,512,1024,2048,16384,32768,131072,8388608,16777216,33554432,2147483648]
def s15_QM : List Nat := [1,4,16,32,64,128,4096,8192,65536,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 53 53 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[8,3,5,2,1,0,4,12,6,10,15,9,11,7,13,27],[24,40,25,21,14,23,39,42,54,52,31,55,56,65,53,57],[20,68,41,30,58,60,62,63,69,70,71,82,18,59,61,66],[67,72,73,114,74,75,76,77,79,81,83,86,87,88,90,100],[19,105,38,78,80,84,85,44,89,91,92,93,49,94,96,97],[98,102,28,108,110,112,118,121,153,156,166,64,99,101,103,22],[106,109,111,120,122,123,126,127,131,138,139,140,141,152,32,16],[43,48,95,104,113,115,116,117,119,124,125,128,129,130,132,134],[135,136,137,142,144,145,147,148,151,154,155,159,161,162,163,167],[168,35,34,46,33,107,133,47,143,146,149,150,157,158,160,164],[165,169,176,177,184,186,187,188,190,191,17,45,26,36,37,50],[51,29,170,171,172,173,174,175,178,179,180,181,182,183,185,189],[192]]
def s15_d_3 : List (List Nat) := [[w31,w32,w2,w4],[w18,w33,w34,w16],[w35,w32,w2,w4],[w36,w37,w34,w16],[w38,w33,w34,w16],[w31,w38,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 3 [13948547903]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 6 = s15_d_3.length := rfl
def s15_d_4_0 : List (List Nat) := [[w0,w2,w39,w4,w40],[w41,w42,w9,w2,w4],[w43,w0,w44,w34,w16],[w0,w44,w34,w4,w40],[w42,w0,w44,w34,w4],[w32,w34,w2,w4,w45],[w31,w0,w34,w2,w4],[w18,w33,w2,w16,w46],[w18,w47,w34,w4,w16],[w18,w42,w32,w2,w4],[w0,w34,w2,w4,w48],[w35,w0,w34,w2,w4],[w49,w0,w34,w4,w16],[w0,w33,w34,w4,w16],[w0,w1,w34,w4,w50],[w0,w1,w34,w4,w51],[w0,w1,w52,w40,w46],[w42,w0,w1,w52,w46],[w0,w1,w34,w4,w53],[w54,w0,w1,w34,w16],[w0,w1,w34,w4,w55],[w42,w32,w0,w1,w4],[w41,w42,w0,w1,w4],[w0,w1,w34,w52,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 6) (nx := s15_x_3) (decHints s15_P 14 [13316496757379337307,241230877667533]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_1 : List (List Nat) := [[w42,w0,w1,w34,w52],[w38,w1,w34,w4,w16],[w43,w56,w1,w34,w16],[w43,w38,w1,w34,w16],[w43,w0,w1,w34,w40],[w43,w42,w0,w1,w34],[w0,w57,w34,w4,w40],[w58,w0,w34,w4,w40],[w0,w1,w34,w59,w16],[w36,w0,w60,w34,w16],[w61,w36,w0,w34,w16],[w36,w0,w34,w4,w40],[w62,w0,w34,w4,w16],[w37,w28,w34,w4,w16],[w38,w28,w34,w4,w16],[w63,w0,w28,w34,w4],[w42,w38,w2,w4,w46],[w64,w38,w34,w4,w16],[w38,w34,w2,w4,w65],[w66,w38,w34,w2,w4],[w38,w34,w2,w4,w40],[w42,w38,w34,w2,w4],[w67,w0,w34,w4,w40],[w68,w0,w34,w69,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 6) (nx := s15_x_3) (decHints s15_P 18 [14031283238138021876,82526618568900]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_2 : List (List Nat) := [[w70,w34,w2,w4,w40],[w0,w71,w34,w4,w40],[w72,w34,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_2 : LevelN true s15_T 4 s15_d_4_2 := levelStep_fast (nl := 6) (nx := s15_x_3) (decHints s15_P 0 []) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4 : List (List Nat) := (s15_d_4_0 ++ (s15_d_4_1 ++ s15_d_4_2))
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append s15_l_4_0 (LevelN_append s15_l_4_1 s15_l_4_2))
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 51 = s15_d_4.length := by decide +kernel
def s15_d_5_0 : List (List Nat) := [[w54,w0,w2,w4,w16,w46],[w19,w2,w4,w45,w46],[w73,w19,w0,w4,w16,w46],[w9,w2,w4,w45,w46],[w18,w74,w2,w4,w16,w46],[w75,w76,w2,w4,w16,w46],[w76,w0,w1,w4,w16,w46],[w77,w0,w2,w4,w16,w46],[w78,w0,w2,w4,w16,w46],[w75,w9,w34,w2,w4,w16],[w9,w0,w1,w34,w4,w16],[w0,w2,w39,w4,w16,w46],[w9,w0,w2,w52,w16,w46],[w43,w9,w0,w2,w16,w46],[w0,w34,w2,w39,w4,w16],[w79,w0,w34,w2,w4,w16],[w41,w9,w34,w2,w4,w16],[w9,w0,w34,w2,w52,w16],[w43,w9,w0,w34,w2,w16],[w9,w0,w34,w2,w4,w40],[w42,w9,w0,w34,w2,w4],[w0,w44,w34,w4,w16,w46],[w0,w44,w34,w4,w16],[w0,w2,w4,w80,w45,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 51) (nx := s15_x_4) (decHints s15_P 68 [3110654681710037051,12813788268639467690,524464099341897377,8206362791071142690,4907591380258780988,9490423348543369763,59]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := [[w0,w34,w2,w4,w45],[w0,w2,w4,w81,w80,w46],[w82,w0,w2,w4,w16,w46],[w18,w47,w2,w4,w16,w46],[w18,w83,w2,w4,w16,w46],[w18,w84,w34,w2,w4,w16],[w0,w2,w85,w4,w16,w46],[w18,w43,w0,w2,w16,w46],[w0,w34,w2,w85,w4,w16],[w18,w32,w34,w2,w4,w16],[w18,w43,w0,w34,w2,w16],[w18,w0,w34,w2,w4,w40],[w18,w42,w0,w34,w2,w4],[w75,w0,w1,w34,w4,w16],[w75,w32,w34,w2,w4,w16],[w47,w0,w2,w4,w50,w46],[w47,w86,w0,w2,w4,w46],[w49,w0,w2,w4,w16,w46],[w0,w33,w2,w4,w16,w46],[w47,w0,w34,w4,w16],[w0,w2,w4,w87,w50,w46],[w86,w0,w2,w4,w87,w46],[w83,w0,w2,w4,w50,w46],[w83,w86,w0,w2,w4,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 51) (nx := s15_x_4) (decHints s15_P 85 [11142698127728066460,5142930719438042142,10681048689993221081,13844641586599283376,13568219790018858129,5118071920629430875,5560894738496406828,795861202941145600]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_2 : List (List Nat) := [[w88,w0,w2,w4,w16,w46],[w83,w0,w34,w2,w4,w16],[w0,w1,w2,w4,w50,w46],[w3,w0,w2,w4,w50,w46],[w0,w34,w2,w4,w50],[w84,w0,w1,w34,w4,w16],[w0,w89,w2,w4,w16,w46],[w90,w0,w1,w34,w4,w16],[w0,w1,w4,w91,w16,w46],[w0,w1,w92,w4,w16,w46],[w93,w0,w1,w34,w4,w16],[w73,w0,w1,w4,w16,w46],[w0,w1,w2,w4,w51,w46],[w0,w60,w1,w34,w4,w16],[w0,w1,w34,w52,w16,w46],[w0,w1,w52,w16,w46],[w43,w0,w1,w34,w16,w46],[w0,w1,w34,w4,w40,w46],[w42,w0,w1,w34,w4,w46],[w0,w1,w34,w94,w4,w16],[w95,w0,w1,w34,w4,w16],[w32,w0,w1,w34,w4,w16],[w41,w0,w1,w34,w4,w16],[w0,w1,w34,w52,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelN true s15_T 5 s15_d_5_2 := levelStep_fast (nl := 51) (nx := s15_x_4) (decHints s15_P 66 [10378838959687746431,369864522281193309,17067703633907575888,13673122742444663226,12731953340348285104,16910344832841034912,3451758257]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_3 : List (List Nat) := [[w43,w0,w1,w34,w4,w16],[w43,w0,w1,w34,w16],[w0,w1,w34,w4,w16,w40],[w0,w1,w34,w4,w40],[w96,w0,w1,w34,w4,w16],[w42,w0,w1,w34,w4],[w97,w0,w1,w34,w4,w16],[w0,w1,w2,w4,w53,w46],[w37,w2,w4,w16,w46],[w3,w0,w2,w4,w53,w46],[w36,w0,w34,w4,w16],[w0,w60,w28,w34,w4,w16],[w0,w28,w34,w4,w52,w16],[w61,w0,w28,w34,w4,w16],[w43,w0,w28,w34,w4,w16],[w0,w28,w34,w4,w40],[w0,w28,w34,w4,w30],[w41,w42,w0,w2,w4,w46],[w0,w2,w98,w4,w16,w46],[w0,w2,w4,w52,w40,w46],[w42,w0,w2,w4,w52,w46],[w38,w34,w2,w4,w16,w46],[w43,w0,w2,w4,w40,w46],[w43,w42,w0,w2,w4,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_3 : LevelN true s15_T 5 s15_d_5_3 := levelStep_fast (nl := 51) (nx := s15_x_4) (decHints s15_P 139 [3715748766304993522,833354703480738282,12731692483995499776,12510290777533517728,9205360996154084107,5418685978133877754,148355935956647755,11317264453181440160,16209036634263588640,10385564662732800244,17364068855326091520,13744999104503023616,698821273928183920,7340536]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_4 : List (List Nat) := [[w43,w56,w2,w4,w16,w46],[w43,w38,w2,w4,w16,w46],[w38,w2,w4,w16,w46],[w99,w0,w34,w2,w4,w16],[w73,w0,w34,w4,w16],[w0,w34,w2,w4,w53],[w100,w0,w34,w2,w4,w16],[w0,w101,w34,w4,w16],[w54,w0,w34,w2,w4,w16],[w0,w34,w2,w4,w55],[w42,w32,w0,w2,w4],[w0,w34,w2,w98,w4,w16],[w41,w0,w34,w2,w4,w40],[w41,w42,w0,w34,w2,w4],[w41,w42,w0,w2,w4],[w102,w0,w34,w2,w4,w16],[w0,w34,w2,w4,w51],[w103,w0,w34,w2,w4,w16],[w0,w34,w2,w4,w52,w40],[w42,w0,w34,w2,w4,w52],[w37,w0,w34,w2,w4,w16],[w37,w34,w2,w4,w16],[w0,w34,w2,w4,w104],[w43,w56,w34,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_4 : LevelN true s15_T 5 s15_d_5_4 := levelStep_fast (nl := 51) (nx := s15_x_4) (decHints s15_P 110 [16477451932557595195,2304717156738035713,3218699825125280145,11056609596575487699,13212283350807852875,13285466849133970869,6578434535104149397,7782388775125768974,8073772640526504223,12249959912069275258,949800119193]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_5 : List (List Nat) := [[w43,w38,w34,w2,w4,w16],[w38,w0,w34,w2,w4,w16],[w38,w34,w2,w4,w16],[w43,w0,w34,w2,w4,w40],[w43,w42,w0,w34,w2,w4],[w0,w34,w2,w105,w4,w16],[w0,w34,w69,w4,w40],[w0,w34,w2,w105,w4,w40],[w68,w0,w34,w2,w4,w40],[w0,w34,w2,w59,w4,w16],[w63,w0,w34,w2,w4,w16],[w0,w106,w34,w4,w16],[w0,w34,w2,w107,w4,w16],[w0,w92,w34,w4,w16],[w108,w0,w2,w4,w46],[w99,w109,w0,w2,w4,w46],[w0,w110,w2,w4,w16,w46],[w73,w0,w2,w4,w53,w46],[w73,w109,w0,w2,w4,w46],[w111,w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_5 : LevelN true s15_T 5 s15_d_5_5 := levelStep_fast (nl := 51) (nx := s15_x_4) (decHints s15_P 91 [12724216205257958386,18065696439077380602,13456209965906992961,815703207413760510,18243524335618428272,3452870942778196271,17487744582739697410,657020109810840626,651107697366205497,5615408690446]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := ((s15_d_5_0 ++ (s15_d_5_1 ++ s15_d_5_2)) ++ (s15_d_5_3 ++ (s15_d_5_4 ++ s15_d_5_5)))
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append (LevelN_append s15_l_5_0 (LevelN_append s15_l_5_1 s15_l_5_2)) (LevelN_append s15_l_5_3 (LevelN_append s15_l_5_4 s15_l_5_5)))
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 140 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := [[w90,w0,w2,w4,w16,w46],[w112,w0,w2,w4,w16,w46],[w32,w0,w2,w4,w16,w46],[w18,w19,w2,w4,w16,w46],[w75,w19,w2,w4,w16,w46],[w19,w0,w2,w94,w4,w16,w46],[w113,w19,w0,w2,w4,w16,w46],[w18,w9,w2,w4,w16,w46],[w76,w9,w0,w2,w4,w16,w46],[w76,w0,w2,w4,w16,w46],[w114,w0,w2,w4,w16,w46],[w74,w9,w0,w2,w4,w16,w46],[w74,w0,w2,w4,w16,w46],[w75,w9,w2,w4,w16,w46],[w9,w0,w1,w2,w4,w16,w46],[w3,w9,w0,w2,w4,w16,w46],[w9,w0,w34,w2,w4,w16,w46],[w9,w0,w34,w2,w4,w16],[w115,w9,w0,w2,w4,w16],[w9,w0,w2,w94,w4,w16,w46],[w113,w9,w0,w2,w4,w16,w46],[w0,w44,w2,w4,w16,w46],[w18,w0,w2,w4,w45,w46],[w0,w2,w4,w45,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelN true s15_T 6 s15_d_6_0 := levelStep_fast (nl := 140) (nx := s15_x_5) (decHints s15_P 465 [8378690237850956347,16292653124831355826,8377171471426263824,8159426429586665954,2466604463529488614,3619502336041345691,6031091426219348915,9287127090733130677,2185011642848305944,2814230950913905211,2457701717362037307,12804492140330804539,2560483452444693923,3626025681443503013,11592956239472055587,12408388628926093762,6662813350318133495,12949903128722643771,7013306648881247569,4283435432360769302,9307559544564185271,9417402425307136696,3830454263933424561,213677767491136821,3120198750216419131,2536220132253535016,13556576145751248910,2174332445804905099,2934293667478024779,689066287315979147,8583704699554900514,5937987498274145605,7003676116705288786,12510192839842613014,16762883913649167138,9807480149113379601,3110721710595980075,9419309592384551131,13414959644299879979,4495130972217844145,1991145]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := [[w18,w0,w2,w4,w81,w46],[w0,w2,w4,w81,w46],[w116,w0,w2,w4,w16,w46],[w18,w0,w2,w4,w80,w16,w46],[w0,w2,w4,w80,w16,w46],[w18,w84,w2,w4,w16,w46],[w18,w0,w34,w2,w4,w16,w46],[w18,w0,w34,w2,w4,w16],[w115,w18,w0,w2,w4,w16],[w18,w0,w2,w94,w4,w16,w46],[w75,w0,w1,w2,w4,w16,w46],[w75,w3,w0,w2,w4,w16,w46],[w75,w0,w34,w2,w4,w16],[w47,w84,w0,w2,w4,w16,w46],[w47,w0,w2,w4,w16,w46],[w84,w0,w2,w4,w87,w16,w46],[w0,w2,w4,w87,w16,w46],[w83,w84,w0,w2,w4,w16,w46],[w83,w0,w2,w4,w16,w46],[w84,w0,w2,w4,w50,w46],[w0,w2,w4,w50,w46],[w86,w84,w0,w2,w4,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelN true s15_T 6 s15_d_6_1 := levelStep_fast (nl := 140) (nx := s15_x_5) (decHints s15_P 475 [1974876302401976347,12747468997814848267,2198286026578467715,2164857116594934240,1953334297258734049,5365787241317556657,6285709727581605821,6123615512291931451,4259027655541332820,4263662772775268580,15052077854671717435,2202173159423325118,8378676202585193755,12863048059765970235,3030414745221952175,67565663192883885,1085642592934338786,13016724858705989874,3614978328349059663,3035989789915483683,13059044279331528494,9693489077785364098,10440226265529189301,1021770805431407794,2526247951989342908,5125131495667946272,1675087389752718421,10444096387389137254,17806989049639872706,4274465936690493297,11753051786416175941,6072284278907056570,17598731373507986715,3401099476681577808,5833205247402973042,10805858947405180219,17866051786333948791,12948614745116833601,13362939547892810418,16610040872712022914,9509085849802474161,11027920623673173775,7113504232309494246,5906191566749348328,13222771381708013815,0]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := [[w86,w0,w2,w4,w46],[w84,w0,w1,w2,w4,w16,w46],[w3,w84,w0,w2,w4,w16,w46],[w84,w0,w34,w2,w4,w16],[w90,w0,w1,w2,w4,w16,w46],[w117,w0,w2,w4,w16,w46],[w3,w0,w1,w4,w16,w46],[w93,w0,w1,w2,w4,w16,w46],[w0,w60,w1,w2,w4,w16,w46],[w0,w60,w2,w4,w16,w46],[w118,w0,w2,w4,w16,w46],[w0,w1,w34,w4,w16,w46],[w0,w1,w34,w4,w16],[w97,w0,w1,w2,w4,w16,w46],[w0,w1,w2,w94,w4,w16,w46],[w95,w0,w1,w2,w4,w16,w46],[w3,w20,w0,w2,w4,w16,w46],[w20,w0,w2,w4,w16,w46],[w3,w0,w2,w4,w16,w119,w46],[w61,w0,w2,w4,w16,w46],[w3,w0,w2,w4,w91,w16,w46],[w0,w2,w4,w91,w16,w46],[w97,w3,w0,w2,w4,w16,w46],[w3,w0,w2,w94,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelN true s15_T 6 s15_d_6_2 := levelStep_fast (nl := 140) (nx := s15_x_5) (decHints s15_P 369 [8205760696428793825,13055719060408508282,3829256518702441969,8823430348169684277,8237092059548681759,5978677455950581029,13267362275252314290,1036867181811683875,2572183356347715899,17380344177186124590,4569924318169948305,13221571503785343497,8843678172153014038,7004297693223957847,11726006941395248918,5455170660012765412,18176277080759222180,12730473843282231217,17479299883557723915,10169989014353658530,517808407850564426,17344205763928631504,3431783529618362306,9020453394750584333,238553316051075908,1955155270703997110,4931835308188783906,135735963272547879,13111018313521765142,1274771698481216027,3394337148682072497,14655545772630285126,1953212263426194503,5711046669967758945,4]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := [[w95,w3,w0,w2,w4,w16,w46],[w0,w2,w4,w26,w16,w46],[w36,w0,w2,w4,w16,w46],[w0,w28,w34,w4,w16],[w0,w28,w2,w4,w30,w46],[w41,w0,w34,w2,w4,w16,w46],[w41,w0,w2,w4,w16,w46],[w0,w34,w2,w4,w52,w16,w46],[w0,w2,w4,w52,w16,w46],[w43,w0,w34,w2,w4,w16,w46],[w43,w0,w2,w4,w16,w46],[w0,w34,w2,w4,w40,w46],[w0,w2,w4,w40,w46],[w42,w0,w34,w2,w4,w46],[w42,w0,w2,w4,w46],[w0,w34,w2,w94,w4,w16],[w113,w0,w34,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelN true s15_T 6 s15_d_6_3 := levelStep_fast (nl := 140) (nx := s15_x_5) (decHints s15_P 443 [3891207182561796278,12903147942849871926,3537071080550216768,1218236086077296154,797595631818420448,12847402710187646987,4468701128875450404,18315986810776204623,1009157258312876274,229977569919837832,2824956881708072715,4995661617888729895,5922627261304609595,3004149931702367013,5734479468699556622,14070432112523387898,13492533404567318962,1993435696091316657,4841846126341633806,3765911007838483483,8629174236859813751,15344802346410401595,7729482176994427700,8622829672332217651,17801334568967183147,8913169024640415636,10923886138045956281,8871575725524824073,6958255469096208304,7569992312461244702,13189648545939485664,954482491994208000,18309114953850358558,4550638983189358594,12805758728426439714,9436116506471767665,8783419433852537803,2193503122879555328,4902608294892957923,12144732512487]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_4 : List (List Nat) := [[w95,w0,w34,w2,w4,w16],[w32,w0,w34,w2,w4,w16],[w41,w0,w34,w2,w4,w16],[w0,w60,w34,w2,w4,w16],[w0,w34,w2,w4,w52,w16],[w61,w0,w34,w2,w4,w16],[w43,w0,w34,w2,w4,w16],[w0,w34,w2,w4,w16,w40],[w0,w34,w2,w4,w40],[w96,w0,w34,w2,w4,w16],[w42,w0,w34,w2,w4],[w0,w34,w2,w4,w16,w30],[w97,w0,w34,w2,w4,w16],[w0,w2,w120,w4,w30,w46],[w0,w106,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelN true s15_T 6 s15_d_6_4 := levelStep_fast (nl := 140) (nx := s15_x_5) (decHints s15_P 467 [16361015656746889769,1289168109542506672,17469711929005175049,8729939187521267505,2873562648138949120,8235721625517207783,10391768784367206626,17632373137975682825,5416193410651545365,9016148241926255218,8914594508553416811,12595642711682129530,7757353211340140319,11865546833916806650,689182303460144180,11594367666003960439,8072588530847219231,17783275644805320314,12306081032510169751,11026909976830692367,18048869006719385536,13167170660410617718,12867605511661155062,4543582470838750720,10389861740777774592,1584905950829838089,16942821859423946679,8031148974073944555,13236214546105568775,10347574262051694583,11137595439793775248,5692708261752508815,17703755103665360385,15057143041224826661,17331812164570230875,8110995200399237156,10439365861526638489,11033266033517410671,10440188881821887266,17334367099182687984,6993528946399764690,5959717021304975201,5275513075941124907,165996298088596]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_5 : List (List Nat) := [[w0,w92,w2,w4,w16,w46],[w97,w121,w0,w2,w4,w46],[w122,w2,w4,w16,w46],[w99,w0,w2,w94,w4,w16,w46],[w99,w0,w2,w4,w16,w46],[w73,w0,w2,w94,w4,w16,w46],[w73,w0,w2,w4,w16,w46],[w0,w2,w94,w4,w53,w46],[w0,w2,w4,w53,w46],[w109,w0,w2,w94,w4,w46],[w109,w0,w2,w4,w46],[w113,w0,w2,w94,w4,w16],[w113,w100,w0,w2,w4,w16,w46],[w100,w0,w2,w4,w16,w46],[w0,w101,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelN true s15_T 6 s15_d_6_5 := levelStep_fast (nl := 140) (nx := s15_x_5) (decHints s15_P 283 [1613051913078748459,6958616972190167347,7741430499509729542,27269174734663952,135422457335911912,13219505343348990270,6144193241844008697,4277359121162921492,1041487374216820572,5148658170237222255,8378881254697079859,14780669652071598860,17374732029311560311,12734375524407277526,3815079613061540720,16499252112333795615,7569156319993203467,543932282378783518,1665781491607998063,1954011924285358334,16264036766066168906,1612662798397158321,8338891561835853143,1953246901248455927,13205860851625571395,187444753834417]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := ((s15_d_6_0 ++ (s15_d_6_1 ++ s15_d_6_2)) ++ (s15_d_6_3 ++ (s15_d_6_4 ++ s15_d_6_5)))
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := (LevelN_append (LevelN_append s15_l_6_0 (LevelN_append s15_l_6_1 s15_l_6_2)) (LevelN_append s15_l_6_3 (LevelN_append s15_l_6_4 s15_l_6_5)))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 117 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := [[w19,w0,w2,w4,w16,w46],[w9,w0,w2,w4,w16,w46],[w18,w0,w2,w4,w16,w46],[w123,w0,w2,w4,w16,w46],[w75,w0,w2,w4,w16,w46],[w84,w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelN true s15_T 7 s15_d_7_0 := levelStep_fast (nl := 117) (nx := s15_x_6) (decHints s15_P 369 [1021667176200922421,2468608165615642145,16522632061629313509,11277772922350480946,14207593177027116911,16554173616107567962,13601910489400652160,6540886011016395592,9378396741753457982,9813282783867183794,13293935106021927723,3617194361265400706,13535196130707397082,5745979288052357218,12406943933988402203,9376971793129068517,3102974826357007026,13813015112877550472,3544580646136982401,1032081745757737649,4490544381463445729,2166794508189114400,3904874113870667275,1036080256080995974,3338525106058585188,2454216670757600849,7355100239134004833,14363199764500777873,1138423409528742688,12792262681794380287,1522082719422886386,4820420488642580783,4767948757786693461,9431807223725442591,484]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := [[w0,w1,w2,w4,w16,w46],[w3,w0,w2,w4,w16,w46],[w0,w28,w2,w4,w16,w46],[w29,w0,w2,w4,w16,w46],[w0,w34,w2,w4,w16,w46],[w0,w34,w2,w4,w16],[w115,w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelN true s15_T 7 s15_d_7_1 := levelStep_fast (nl := 117) (nx := s15_x_6) (decHints s15_P 369 [2176690248722137903,12844532291854312029,5978142584862733099,18035707766913757446,3427791148338504546,13522408668869439031,17664575354763787018,4544165241549438883,13005465475554351980,1956464271038431041,17521186330655126018,13343897548659417952,5828118546550470593,2383110647211839873,16424875442437259489,1446796845999452385,16407441039273878283,2166759946048434450,64793338520686822,3487022024409415910,3107781028219071262,1217688112803816114,5912230248112130960,18243450847626588239,1027434543700939266,5742643485254582775,7589962048122959347,4116065984344843504,4654755393231325998,4552646982156308015,17504399054009930736,18257327094519431840,18180949167461519252,12894618765958246645,4845380772415078883,2963415899035525982,10028515]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := [[w0,w2,w120,w4,w16,w46],[w0,w2,w4,w16,w30,w46],[w97,w0,w2,w4,w16,w46],[w121,w0,w2,w4,w16,w46],[w0,w2,w94,w4,w16,w46],[w113,w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelN true s15_T 7 s15_d_7_2 := levelStep_fast (nl := 117) (nx := s15_x_6) (decHints s15_P 369 [1242576885679788520,220697332892044824,1458627592625185054,1288226176387582740,7026380865667607326,3135267364038424086,17730925457899106472,10426067304095037156,795891255939505936,5063900209115893353,7161583649577915110,3140775047573937999,12758242008450695864,1207510753556005554,7354669609359741286,1591487053551493617,3522121638278681886,798285290842161457,135422457335912424,1288225077428567553,14365580510020636849,6660075107004667340,17806741142410477583,10660989396673874817,3404925349584777163,10619314608957771342,13038471050466619574,1954086283932383632,13069241562680274909,1028632311227920881,15344313758047965451,12983626055612037794,838146418597214608,13371382890549742489,1850679104]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_3 : List (List Nat) := [[w0,w2,w4,w124,w16,w46],[w95,w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelN true s15_T 7 s15_d_7_3 := levelStep_fast (nl := 117) (nx := s15_x_6) (decHints s15_P 102 [9520069855484450280,16226752241839505892,4891350721739243585,3127016628715143518,16576358662003896550,3135270786518892720,3389189497154536120,7354910372103872778,776023617]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7 : List (List Nat) := ((s15_d_7_0 ++ s15_d_7_1) ++ (s15_d_7_2 ++ s15_d_7_3))
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := (LevelN_append (LevelN_append s15_l_7_0 s15_l_7_1) (LevelN_append s15_l_7_2 s15_l_7_3))
def s15_x_7 := toC16 s15_d_7
theorem s15_n_7 : 21 = s15_d_7.length := rfl
def s15_d_8 : List (List Nat) := [[w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := levelStep_fast (nl := 21) (nx := s15_x_7) (decHints s15_P 42 [5499393276898522428,14068465420928833989,6723085637205871675,9026460483412876396]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 9 := lowSearch s15_B s15_l_8 (by decide +kernel)

def s16_T : Nat := 2170205185142300190
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,16]
def s16_QM : List Nat := [1,32,64,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 4 4 16 4369 65535 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,3,1,2,5]]
def s16_d_1 : List (List Nat) := [[w7,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 1 = s16_d_1.length := rfl
def s16_d_2 : List (List Nat) := [[w0,w7,w4],[w7,w4],[w8,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 1) (nx := s16_x_1) (decHints s16_P 1 [0]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 3 = s16_d_2.length := rfl
def s16_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 3) (nx := s16_x_2) (decHints s16_P 5 [274960]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 434041037028460038
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,4]
def s17_QM : List Nat := [1,8,16,32,64,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 63 2 6 64 65 4095 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3]]
def s17_d_1 : List (List Nat) := [[w17,w23],[w18,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 2 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w0,w4,w23],[w18,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 2) (nx := s17_x_1) (decHints s17_P 2 [16]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 4 [12306]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 502721979333871354
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,128,512,1024]
def s18_QM : List Nat := [1,4,256,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3]]
def s18_d_5 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 15 [16226770852801160160,7713]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 215050163612025596
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s16_B s16_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,16,32,64,128,512]
def s19_QM : List Nat := [1,2,256,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [2272]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 7318461065330714
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16]
def s20_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 8191 3 13 8192 67117057 549755813887 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [2016]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 211109453807616750
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32,64,128,512]
def s21_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 3327647950551526958
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32]
def s22_QM : List Nat := [1,16,64,128]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 15 4 4 16 4369 65535 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_2 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 3 := lowSearch s22_B s22_l_2 (by decide +kernel)

def s23_T : Nat := 7599755653480432
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,16,17),(1,20,22),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,6,[2,0,3,4],false) := mkSlice (w := 0) s23_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (12297829382473034410,4,[2,3,4],false) := mkSlice (w := 1) s23_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (71776119077928960,4,[0,1,2],false) := mkSlice (w := 16) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s23_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SliceProp true s23_R s23_T (6148914691236517205,4,[2,3,1,4],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_12 : SliceProp true s23_R s23_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,6,[2,0,3,4],false),(71777214294589695,6,[0,1,2,4],false),(14757395258967641292,5,[0,2,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(12297829382473034410,4,[2,3,4],false),(71776119077928960,4,[0,1,2],false),(3689292520605548544,4,[0,2,3],false),(57421771435671756,4,[0,2,4],false),(868082074056920076,4,[0,3,4],false),(217020518514230019,4,[0,3,4],false),(9838263505978427528,4,[2,3,4],false),(6148914691236517205,4,[2,3,1,4],false),(1229782938247303441,3,[2,3,4],false)]
set_option maxRecDepth 16384 in
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_12
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(8,[(0,0,2)]),(1,[(1,0,1),(0,0,3)]),(1,[(2,0,2)]),(8,[(3,0,2)]),(5,[(1,0,1)]),(1,[(0,0,3),(3,1,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,17,19,20],[0,1,2,3,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576]
def s23_QM : List Nat := [1,2,4,8,65536,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 19 19 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[3,5,2,6,0,8,4,7,10,1,11,13,12,19,18,9],[25,14,17,20,15,21,22,23,24,26,16]]
def s23_d_4 : List (List Nat) := [[w84,w125,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 1 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w84,w7,w4,w16,w46],[w0,w126,w4,w16,w46],[w0,w2,w4,w80,w16,w46],[w0,w2,w4,w87,w16,w46],[w84,w127,w4,w16,w46],[w84,w2,w4,w87,w16,w46],[w14,w84,w4,w16,w46],[w0,w128,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 1) (nx := s23_x_4) (decHints s23_P 94 [1974295614346365795,7167010845628263267,11599919034496668958,9978746090872113956,3508506102867722675,9490125893892539064,2842971170265936819,218994]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 8 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w0,w7,w4,w16,w46],[w18,w0,w2,w4,w16,w46],[w84,w0,w2,w4,w16,w46],[w84,w2,w4,w16,w46],[w129,w2,w4,w16,w46],[w14,w0,w4,w16,w46],[w130,w0,w4,w16,w46],[w113,w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 8) (nx := s23_x_5) (decHints s23_P 258 [7112986110440923364,8206274451145380382,16308754103953208638,12685121293461505200,16540217666734974314,1020135708424451248,7136113147650987075,16149372426368987827,14642065505503117440,3494861552414859491,6774505920964680494,3494861557470737251,2729249629273987118,16960036273945371234,4501492094304416229,2548516368542028597,16158372188536234514,1019302841428229651,77493962072392771,246638765479216]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 8 = s23_d_6.length := rfl
def s23_d_7 : List (List Nat) := [[w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 8) (nx := s23_x_6) (decHints s23_P 34 [12963990551017040708,10686394186556509114,2206394404029445604]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 9476364759759769482
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,7,8,9,10,11,14,15,17,23,24,25,31],[0,2,4,5,6,12,13,16,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,128,256,512,1024,2048,16384,32768,131072,8388608,16777216,33554432,2147483648]
def s24_QM : List Nat := [1,4,16,32,64,4096,8192,65536,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_6 : List (List Nat) := [[w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [110560]) s24_cfg (LevelN_nil true s24_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 9836005117684384394
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,6,[4,3,2,1],true) := mkSlice (w := 1) s25_B s18_B s18_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,6,[4,3,2,1],true)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,7,9,15,23,27,31],[0,2,4,5,6,8,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,128,512,32768,8388608,134217728,2147483648]
def s25_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [151520]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 9836856105324742786
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s26_B s7_B s7_L (by decide +kernel)
def s26_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,7,11,15,16,17,23,27,31],[0,2,3,4,5,6,8,9,10,12,13,14,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,128,2048,32768,65536,131072,8388608,134217728,2147483648]
def s26_QM : List Nat := [1,4,8,16,32,64,256,512,1024,4096,8192,16384,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [147424]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 12153244565459500938
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s27_B s9_B s9_L (by decide +kernel)
def s27_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,7,8,9,10,11,12,13,14,15,19,21,23,27,29,31],[0,2,4,5,6,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,128,256,512,1024,2048,4096,8192,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def s27_QM : List Nat := [1,4,16,32,64,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_6 : List (List Nat) := [[w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [126944]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 9262356915991249034
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide +kernel)
def s28_PM : List Nat := [2,8,128,32768]
def s28_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 4095 4 12 4096 68736258049 281474976710655 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_3 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 12144142198317295868
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3689348814741910323,4,[2,0,3,4],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (71777214294589695,4,[1,0,2,4],false) := mkSlice (w := 0) s29_B s13_B s13_L (by decide +kernel)
def s29_Z : List SliceD := [(3689348814741910323,4,[2,0,3,4],false),(71777214294589695,4,[1,0,2,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,4,5,6,7,11,13,15,19,23,27,29,31],[0,1,8,9,10,12,14,16,17,18,20,21,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,16,32,64,128,2048,8192,32768,524288,8388608,134217728,536870912,2147483648]
def s29_QM : List Nat := [1,2,256,512,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 2 2 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1]]
def s29_d_5 : List (List Nat) := [[w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 4 [4352]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 2233256542012841726
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s30_B s6_B s6_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096]
def s30_QM : List Nat := [1,256,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [1248]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 192244093423385852
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,0,4),(3,19,27),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,5,[1,2,4,3],false) := mkSlice (w := 1) s31_B s30_B s30_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,5,[1,2,4,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,17,19,21,23,25],[0,1,8,9,16,18,20,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608,33554432]
def s31_QM : List Nat := [1,2,256,512,65536,262144,1048576,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_5 : List (List Nat) := [[w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [2272]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 9406474303123915402
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s32_B s1_B s1_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[3,2,1],true)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,3,7,9,15],[0,2,4,5,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,8,128,512,32768]
def s32_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [2016]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 12144704658644576394
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s33_B s17_B s17_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,4,[2,3,1],true)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,7,11,13,15],[0,2,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,128,2048,8192,32768]
def s33_QM : List Nat := [1,4,16,32,64,256,512,1024,4096,16384]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [2016]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 9836574630347966594
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s34_B s16_B s16_L (by decide +kernel)
def s34_Z : List SliceD := [(12297829382473034410,4,[2,3,1],true)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,7,11,15],[0,2,3,4,5,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,128,2048,32768]
def s34_QM : List Nat := [1,4,8,16,32,64,256,512,1024,4096,8192,16384]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 4095 4 12 4096 68736258049 281474976710655 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [2272]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 9838298793429739680
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
def s35_Z : List SliceD := []
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := fun _ h => by cases h
def s35_C : List (Nat × List (Nat × Nat × Nat)) := []
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[5,7,11,13,15,19,23,27,31],[0,1,2,3,4,6,8,9,10,12,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide)) (by decide +kernel)
def s35_PM : List Nat := [32,128,2048,8192,32768,524288,8388608,134217728,2147483648]
def s35_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 0 0 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := []
def s35_d_4 : List (List Nat) := [[w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 12320910682756000508
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s36_B s8_B s8_L (by decide +kernel)
def s36_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s36_QM : List Nat := [1,2,256,1024,4096,16384]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_3 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 1 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 713076240451722
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (12297829382473034410,4,[4,2,3,1],true) := mkSlice (w := 1) s37_B s36_B s36_L (by decide +kernel)
def s37_Z : List SliceD := [(12297829382473034410,4,[4,2,3,1],true)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,3,7,11,15,17],[0,2,4,5,6,8,9,10,12,13,14,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [2,8,128,2048,32768,131072]
def s37_QM : List Nat := [1,4,16,32,64,256,512,1024,4096,8192,16384,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_4 : List (List Nat) := [[w0,w2,w4,w16,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 1 [0]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T : Nat := 12316407014408104684
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
def s38_Z : List SliceD := []
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := fun _ h => by cases h
def s38_C : List (Nat × List (Nat × Nat × Nat)) := []
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide)) (by decide +kernel)
def s38_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s38_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := []
def s38_d_3 : List (List Nat) := [[w0,w2,w4,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def stop_T : Nat := 17359687716890620466
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,17,25),(4,3,19),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[2,4,5,0,3],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (17361641481138401520,8,[3,0,5,1,4],true) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4294967295,7,[2,4,1,0,3],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (6148914691236517205,7,[2,4,1,3,5],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18374966859414961920,7,[2,4,1,5,0],false) := mkSlice (w := 8) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18446462603027742720,7,[2,1,5,0,3],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4278255360,6,[2,1,4,0],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3472328296227680304,6,[3,0,5,4],true) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (5787213827046133840,6,[5,3,1,4],true) := mkSlice (w := 4) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3674993371882992384,6,[2,4,5,0],false) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689292520605548544,6,[2,5,0,3],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71777214294589695,6,[4,0,2,1,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (12297829382473034410,6,[3,1,5,2,4],true) := mkSlice (w := 1) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361376567555522560,5,[3,0,5,1],true) := mkSlice (w := 20) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (2863311530,5,[3,1,2,4],true) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1431655765,5,[2,4,1,3],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (6148820867675914240,5,[2,1,3,5],false) := mkSlice (w := 16) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (6124988953138320640,5,[2,4,1,5],false) := mkSlice (w := 8) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (12249977906276641280,5,[1,5,4,2],true) := mkSlice (w := 9) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (11574427654092267680,5,[3,1,5,4],true) := mkSlice (w := 5) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (2459565876494606882,5,[3,5,2,4],true) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1229782938247303441,5,[2,3,4,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (2449995581255328256,4,[4,5,2],true) := mkSlice (w := 9) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1224997790627664128,4,[2,4,5],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (2314885530818453536,4,[3,5,4],true) := mkSlice (w := 5) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1157442765409226768,4,[5,3,4],true) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (1229764173535182848,4,[2,3,5],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (5764695485306654720,4,[1,5,4],true) := mkSlice (w := 12) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (11529390970613309440,4,[1,5,4],true) := mkSlice (w := 13) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (4042322160,4,[3,1,4],true) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (5787125522518507520,4,[3,5,1],true) := mkSlice (w := 20) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (1347440720,4,[3,1,4],true) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3472275313511104512,4,[3,0,5],true) := mkSlice (w := 20) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2694881440,4,[3,1,4],true) := mkSlice (w := 5) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (1426085120,4,[2,1,4],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (2852170240,4,[1,4,2],true) := mkSlice (w := 9) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (18446744069414584320,5,[4,2,0,1,3],false) := mkSlice (w := 32) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (1085102592571150095,5,[0,4,1,5,3],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (3689348813882916864,4,[4,2,0,3],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (18446462598732840960,4,[2,0,1,3],false) := mkSlice (w := 48) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (4294901760,4,[2,1,0,3],false) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (252645135,4,[0,4,1,3],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (67555025218437360,4,[5,1,0,4],true) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (14355442858917939,4,[0,4,2,5],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (217020518514230019,4,[0,4,5,3],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (23925738098196565,4,[2,4,1,5],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (723401728380766730,4,[3,1,5,4],true) := mkSlice (w := 1) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (144680345676153346,3,[3,5,4],true) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (22518341739479120,3,[5,1,4],true) := mkSlice (w := 4) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (168430090,3,[3,1,4],true) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (3689292519746568192,3,[2,0,3],false) := mkSlice (w := 48) stop_B s8_B s8_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[2,4,5,0,3],false),(17361641481138401520,8,[3,0,5,1,4],true),(4294967295,7,[2,4,1,0,3],false),(6148914691236517205,7,[2,4,1,3,5],false),(18374966859414961920,7,[2,4,1,5,0],false),(18446462603027742720,7,[2,1,5,0,3],false),(4278255360,6,[2,1,4,0],false),(3472328296227680304,6,[3,0,5,4],true),(5787213827046133840,6,[5,3,1,4],true),(3674993371882992384,6,[2,4,5,0],false),(3689292520605548544,6,[2,5,0,3],false),(71777214294589695,6,[4,0,2,1,5],false),(12297829382473034410,6,[3,1,5,2,4],true),(17361376567555522560,5,[3,0,5,1],true),(2863311530,5,[3,1,2,4],true),(1431655765,5,[2,4,1,3],false),(6148820867675914240,5,[2,1,3,5],false),(6124988953138320640,5,[2,4,1,5],false),(12249977906276641280,5,[1,5,4,2],true),(11574427654092267680,5,[3,1,5,4],true),(2459565876494606882,5,[3,5,2,4],true),(1229782938247303441,5,[2,3,4,5],false),(2449995581255328256,4,[4,5,2],true),(1224997790627664128,4,[2,4,5],false),(2314885530818453536,4,[3,5,4],true),(1157442765409226768,4,[5,3,4],true),(1229764173535182848,4,[2,3,5],false),(5764695485306654720,4,[1,5,4],true),(11529390970613309440,4,[1,5,4],true),(4042322160,4,[3,1,4],true),(5787125522518507520,4,[3,5,1],true),(1347440720,4,[3,1,4],true),(3472275313511104512,4,[3,0,5],true),(2694881440,4,[3,1,4],true),(1426085120,4,[2,1,4],false),(2852170240,4,[1,4,2],true),(18446744069414584320,5,[4,2,0,1,3],false),(1085102592571150095,5,[0,4,1,5,3],false),(3689348813882916864,4,[4,2,0,3],false),(18446462598732840960,4,[2,0,1,3],false),(4294901760,4,[2,1,0,3],false),(252645135,4,[0,4,1,3],false),(67555025218437360,4,[5,1,0,4],true),(14355442858917939,4,[0,4,2,5],false),(217020518514230019,4,[0,4,5,3],false),(23925738098196565,4,[2,4,1,5],false),(723401728380766730,4,[3,1,5,4],true),(144680345676153346,3,[3,5,4],true),(22518341739479120,3,[5,1,4],true),(168430090,3,[3,1,4],true),(3689292519746568192,3,[2,0,3],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(0,[(0,0,3)]),(3,[(0,1,3)]),(24,[(0,0,2)]),(33,[(0,0,2)]),(1,[(3,1,2)]),(0,[(0,1,4)]),(1,[(0,0,4)]),(1,[(0,0,4),(3,1,2)]),(0,[(0,0,3),(2,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3),(0,1,4),(2,0,2)]),(26,[(2,0,1)]),(0,[(2,0,3)]),(0,[(0,0,4),(1,5,3)]),(31,[(0,0,2)]),(0,[(0,0,1)]),(0,[(0,0,1),(2,0,3)]),(35,[(0,1,2)]),(0,[(2,0,2),(2,0,3)]),(0,[(0,1,4),(2,0,3)]),(8,[(0,1,3)]),(0,[(0,0,1),(0,5,4)]),(0,[(0,1,4),(0,5,0)]),(25,[(0,1,2)]),(22,[(2,0,2)]),(0,[(2,0,3),(2,1,2)]),(0,[(0,3,4)]),(0,[(3,3,4)]),(0,[(2,0,2),(0,3,4)]),(0,[(2,0,2),(0,3,4),(0,1,4)]),(0,[(2,1,2)]),(1,[(1,0,1)]),(5,[(1,3,4)]),(0,[(0,1,4),(1,5,3)]),(1,[(1,0,1),(0,5,4)]),(1,[(0,0,4),(1,0,1)]),(1,[(2,0,1)]),(0,[(1,2,3)]),(0,[(2,0,2),(3,3,4)]),(0,[(0,1,4),(3,3,4)]),(0,[(2,1,2),(3,3,4)]),(0,[(3,2,4),(3,3,4)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(0,1,3),(1,5,2)]),(0,[(1,2,3),(0,1,3)]),(0,[(0,1,3),(1,2,3),(0,1,4)]),(0,[(0,1,3),(0,1,4)]),(0,[(2,0,2),(0,1,3)]),(0,[(2,0,2),(0,1,3),(0,1,4)]),(1,[(3,0,4),(3,5,4)]),(0,[(2,1,2),(0,1,3)]),(0,[(3,2,3)]),(0,[(1,0,2)]),(1,[(1,1,2)]),(0,[(0,1,4),(1,2,3)]),(1,[(0,0,4),(1,1,2)]),(10,[(1,2,3)]),(1,[(3,2,4)]),(1,[(3,1,4)]),(0,[(2,0,2),(2,1,3)]),(0,[(0,2,3)]),(0,[(0,2,3),(3,5,0)]),(0,[(0,2,3),(3,5,4)]),(0,[(0,1,4),(3,2,3)]),(0,[(1,2,3),(3,2,3)]),(11,[(1,1,4)]),(0,[(1,2,3),(0,5,1)]),(0,[(1,2,3),(0,0,4)]),(28,[(1,0,1)]),(0,[(1,2,3),(0,0,1)]),(32,[(1,1,2)]),(10,[(2,0,3)]),(0,[(0,1,4),(3,5,0)]),(6,[(3,0,2)]),(39,[(0,0,3)]),(10,[(2,0,3),(1,1,2)]),(42,[(1,0,1)]),(39,[(2,0,3)]),(50,[(2,0,2)]),(28,[(3,1,2)]),(0,[(2,1,4),(1,2,3)]),(0,[(3,2,3),(0,0,4)]),(0,[(3,2,3),(0,0,1)]),(0,[(3,2,3),(2,1,4)]),(0,[(2,2,3)]),(0,[(2,2,3),(3,5,0)]),(11,[(2,2,4),(1,5,1)]),(0,[(2,0,2),(1,5,3)]),(26,[(2,0,2)]),(0,[(2,2,3),(3,5,1)]),(1,[(3,1,2),(3,5,4)]),(6,[(0,0,2)]),(0,[(0,1,4),(2,2,3)]),(11,[(2,2,4)]),(0,[(0,0,4)]),(27,[(1,1,2)]),(10,[(0,0,3),(1,4,2)]),(0,[(0,0,4),(3,5,3)]),(1,[(1,0,2)]),(9,[(0,0,1)]),(0,[(0,0,4),(3,5,1)]),(31,[(3,0,2)]),(1,[(3,0,4)]),(6,[(2,0,1)]),(6,[(3,0,2),(3,4,1)]),(27,[(3,0,1)]),(0,[(3,2,4)]),(1,[(2,0,2)]),(6,[(3,0,2),(1,4,1)]),(0,[(0,0,4),(1,5,2)]),(0,[(3,2,4),(0,5,0)]),(1,[(2,0,2),(3,5,4)]),(35,[(2,1,2)]),(0,[(2,0,2),(0,0,4)]),(0,[(0,0,4),(0,1,4)]),(0,[(0,0,4),(0,1,4),(2,0,2)]),(0,[(2,0,2),(0,1,4)]),(0,[(0,1,4),(1,5,2)]),(1,[(0,0,4),(1,5,2)]),(0,[(2,1,2),(0,0,4)]),(0,[(2,1,4)]),(0,[(3,2,4),(0,0,4)]),(29,[(2,0,2)]),(31,[(2,0,2)]),(13,[(0,0,2)]),(13,[(1,0,2)]),(0,[(0,0,1),(2,5,2)]),(1,[(3,0,2)]),(9,[(2,1,2),(0,4,0)]),(22,[(0,0,2)]),(0,[(0,0,1),(2,0,2)]),(0,[(2,0,2),(0,0,1),(2,2,4)]),(1,[(3,0,2),(0,0,4)]),(10,[(2,0,3),(1,4,2)]),(13,[(2,0,2)]),(13,[(3,0,2)]),(1,[(0,0,2)]),(0,[(0,2,4)]),(0,[(0,2,4),(0,0,1)]),(1,[(0,0,2),(1,5,3)]),(1,[(0,0,2),(3,5,4)]),(0,[(0,2,4),(3,5,1)]),(7,[(0,0,2),(3,4,3)]),(1,[(1,0,2),(0,5,4)]),(0,[(0,0,1),(3,2,4)]),(1,[(2,0,2),(3,0,2)]),(9,[(2,0,1)]),(10,[(2,1,3)]),(0,[(0,2,4),(2,0,1)]),(10,[(0,1,3)]),(0,[(0,0,2),(1,5,3)]),(0,[(0,0,2),(3,5,3)]),(0,[(0,0,2)]),(0,[(0,0,2),(3,5,1)]),(1,[(0,0,4),(3,2,4)]),(0,[(0,1,4),(0,0,2)]),(0,[(1,0,2),(0,1,4)]),(10,[(1,2,3),(1,0,1)]),(39,[(1,1,3)]),(10,[(2,2,3),(1,0,1)]),(39,[(2,1,3),(1,2,3)]),(0,[(0,1,4),(3,5,3)]),(39,[(2,1,3)]),(0,[(2,1,4),(1,0,2)]),(1,[(1,2,4),(0,5,0)]),(6,[(2,0,1),(3,0,3)]),(0,[(2,0,2),(3,5,3)]),(0,[(2,0,2),(3,5,4)]),(0,[(2,0,2),(3,5,1)]),(1,[(0,2,4)]),(6,[(1,0,2)]),(6,[(2,0,2)]),(9,[(1,1,2)]),(0,[(2,2,4),(0,1,4),(2,0,2)]),(1,[(0,0,4),(3,5,2)]),(32,[(3,0,2)]),(1,[(0,0,4),(1,5,1)]),(10,[(2,0,1),(1,2,3)]),(10,[(2,1,3),(3,4,0)]),(1,[(2,0,4)]),(0,[(2,1,4),(2,0,2)]),(0,[(1,2,4),(2,0,2)]),(0,[(2,2,4),(2,0,2)]),(1,[(1,2,4)]),(50,[(2,1,2)]),(6,[(3,0,3),(1,0,2)]),(29,[(2,0,1)]),(10,[(3,1,3),(1,2,3)]),(27,[(1,0,1)]),(1,[(0,0,4),(1,0,2)]),(0,[(3,2,4),(0,5,1)]),(0,[(0,1,4),(2,5,2)]),(9,[(2,1,2)]),(10,[(0,1,3),(1,4,2)]),(0,[(0,1,4),(0,2,4)]),(7,[(0,0,2),(0,0,3)]),(10,[(0,1,3),(3,4,0)]),(0,[(3,2,4),(0,1,4)]),(1,[(3,0,2),(3,5,4)]),(0,[(2,1,2),(3,5,0)]),(10,[(1,2,3),(1,1,3)]),(20,[(0,0,3),(1,4,1)]),(50,[(1,1,2)]),(50,[(0,0,2)]),(10,[(2,2,3),(0,0,3)]),(26,[(2,0,1),(0,0,2)]),(0,[(0,1,4),(2,5,3)]),(39,[(3,0,1)]),(32,[(2,0,1)]),(42,[(3,0,3)]),(42,[(0,0,3)]),(32,[(1,0,2)]),(32,[(2,0,2)]),(9,[(3,0,1)]),(9,[(2,1,2),(3,1,2)]),(1,[(3,2,4),(0,5,0)]),(10,[(2,1,3),(1,4,2)]),(7,[(0,0,3),(3,4,2)]),(0,[(0,1,4),(3,5,2)]),(1,[(2,0,4),(1,5,2)]),(0,[(0,2,4),(1,5,3)]),(0,[(0,2,4),(3,5,3)]),(6,[(0,0,1)]),(0,[(0,0,4),(0,5,2)]),(7,[(0,0,2)]),(13,[(0,0,2),(1,4,3)]),(0,[(0,2,4),(3,5,0)]),(7,[(0,2,3),(0,4,0)]),(2,[(0,1,2)]),(6,[(0,1,2)]),(0,[(0,2,4),(0,5,1)]),(0,[(0,2,4),(2,1,2)]),(2,[(2,1,2)]),(6,[(3,1,2)]),(27,[(3,1,2)]),(9,[(2,1,2),(3,4,0)]),(1,[(3,2,4),(1,0,2)]),(1,[(3,2,4),(3,0,2)]),(0,[(0,1,2),(1,5,3)]),(0,[(0,1,2)]),(0,[(0,1,2),(3,5,0)]),(0,[(2,1,2),(3,5,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,4,5,9,12,13,17,19,20,30,31,49,51,54,60,61],[0,3,6,7,8,14,15,16,18,25,27,28,29,33,37,52])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,16,32,512,4096,8192,131072,524288,1048576,1073741824,2147483648,562949953421312,2251799813685248,18014398509481984,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,8,64,128,256,16384,32768,65536,262144,33554432,134217728,268435456,536870912,8589934592,137438953472,4503599627370496]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 294 294 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[6,16,13,8,14,11,27,2,18,5,30,12,4,3,28,34],[15,39,35,31,19,9,17,22,10,1,36,32,26,20,29,42],[54,23,24,50,40,45,33,37,7,0,38,43,65,41,48,25],[57,21,53,145,140,138,143,74,210,62,117,131,170,44,109,84],[125,46,83,223,107,214,88,58,228,52,106,177,108,193,168,56],[201,129,55,169,120,68,128,213,126,297,103,60,244,124,199,105],[154,218,307,310,400,81,296,299,312,327,333,337,341,342,347,71],[278,139,300,311,313,315,328,236,532,64,295,298,306,308,309,314],[322,326,369,47,472,548,316,317,323,336,364,365,439,477,524,588],[151,198,59,115,205,294,301,303,305,319,320,345,358,359,361,148],[399,523,591,600,284,130,321,325,334,340,343,351,142,415,417,458],[471,480,481,495,506,530,537,557,568,208,251,66,302,304,318,324],[329,330,331,335,338,346,350,352,356,362,363,375,380,391,395,406],[407,416,423,433,438,452,478,479,492,502,507,508,527,529,536,252],[549,550,578,582,590,604,623,187,149,159,78,94,332,344,348,355],[357,360,366,373,382,122,385,386,392,394,397,408,409,410,412,413],[418,419,422,424,432,437,442,447,454,455,470]]
def stop_d_3 : List (List Nat) := [[w131,w132,w46,w133],[w134,w132,w46,w133],[w135,w136,w137,w138],[w139,w140,w46,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [737503]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 4 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w141,w126,w4,w124,w133],[w142,w14,w124,w46,w133],[w141,w4,w143,w46,w133],[w144,w14,w124,w46,w133],[w141,w14,w145,w46,w133],[w139,w141,w4,w46,w133],[w141,w132,w4,w46,w133],[w146,w147,w148,w2,w138],[w149,w148,w2,w124,w138],[w146,w148,w2,w145,w138],[w149,w2,w150,w46,w138],[w146,w2,w151,w46,w138],[w146,w2,w152,w46,w138],[w14,w0,w153,w124,w138],[w154,w4,w137,w46,w133],[w154,w155,w2,w46,w138],[w156,w157,w155,w2,w138],[w4,w158,w137,w46,w133],[w155,w2,w158,w46,w138],[w131,w159,w2,w145,w138],[w160,w159,w2,w124,w138],[w161,w131,w2,w145,w138],[w161,w160,w2,w124,w138],[w161,w131,w2,w162,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 9 [4268018327790275340]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w161,w160,w2,w163,w138],[w131,w2,w164,w124,w138],[w131,w4,w137,w46,w133],[w131,w2,w132,w46,w138],[w131,w155,w2,w46,w138],[w165,w132,w124,w46,w133],[w166,w2,w124,w46,w138],[w0,w132,w167,w46,w133],[w134,w14,w137,w46,w138],[w134,w4,w137,w46,w133],[w134,w2,w132,w46,w138],[w134,w2,w143,w46,w138],[w168,w4,w137,w46,w138],[w168,w2,w145,w46,w138],[w156,w4,w137,w169,w138],[w170,w156,w132,w46,w133],[w171,w2,w124,w46,w138],[w172,w2,w145,w46,w138],[w136,w131,w2,w124,w138],[w135,w136,w2,w124,w138],[w135,w134,w137,w46,w138],[w136,w134,w2,w137,w138],[w136,w134,w173,w2,w138],[w0,w4,w124,w174,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 13 [18041362089317489247,12895988191798866957,14]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w175,w2,w176,w46,w138],[w4,w124,w177,w178,w133],[w4,w124,w177,w179,w180],[w181,w2,w182,w124,w183],[w156,w4,w143,w180,w138],[w156,w4,w143,w180,w133],[w139,w156,w184,w46,w133],[w139,w156,w4,w180,w133],[w185,w2,w140,w46,w138],[w156,w185,w186,w2,w138],[w185,w2,w140,w46,w133],[w156,w4,w137,w180,w183],[w156,w187,w4,w137,w180],[w188,w2,w124,w46,w138],[w189,w2,w145,w46,w138],[w186,w190,w2,w124,w138],[w191,w0,w128,w124,w133],[w146,w192,w2,w138,w183],[w193,w192,w2,w124,w138],[w146,w192,w2,w194,w138],[w195,w0,w196,w128,w4],[w131,w2,w176,w46,w138],[w197,w2,w4,w198,w46],[w197,w199,w2,w200,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 4) (nx := stop_x_3) (decHints stop_P 11 [17348077978426405062,24757978849]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 72 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w201,w2,w4,w124,w177,w138],[w202,w0,w2,w4,w124,w138],[w2,w203,w124,w177,w46,w138],[w2,w204,w124,w46,w138,w205],[w141,w7,w4,w124,w46,w133],[w141,w2,w126,w4,w124,w138],[w141,w0,w4,w137,w46,w133],[w141,w0,w155,w2,w46,w138],[w7,w4,w124,w206,w133],[w0,w4,w124,w137,w206,w133],[w0,w155,w2,w124,w206,w138],[w142,w14,w16,w46,w207,w138],[w142,w14,w16,w46,w133],[w142,w14,w2,w124,w46,w138],[w142,w130,w4,w16,w46,w133],[w142,w2,w4,w124,w46,w133],[w14,w120,w124,w46,w208,w133],[w185,w141,w2,w94,w46,w138],[w141,w4,w16,w137,w46,w133],[w4,w143,w124,w46,w208,w133],[w141,w2,w4,w143,w46,w138],[w14,w145,w124,w46,w208,w133],[w144,w14,w2,w124,w46,w138],[w141,w14,w2,w145,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 52 [11960639978800846518,13597997904136134459,13671444888707510732,4597036116066745533,2936135378228278271,2269193756843428667,87831818002937]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w144,w2,w4,w124,w46,w133],[w141,w2,w145,w4,w46,w133],[w141,w2,w209,w4,w46,w138],[w139,w4,w124,w46,w208,w133],[w139,w141,w2,w4,w46,w138],[w185,w141,w2,w4,w46,w133],[w141,w210,w4,w137,w46,w138],[w141,w14,w4,w137,w46,w138],[w141,w14,w4,w124,w46,w133],[w141,w4,w124,w137,w46,w133],[w141,w4,w137,w46,w133],[w141,w2,w132,w4,w46,w138],[w141,w155,w2,w4,w46,w138],[w141,w155,w2,w46,w138],[w211,w18,w2,w124,w46,w138],[w147,w165,w2,w124,w46,w138],[w131,w212,w2,w124,w46,w138],[w213,w0,w2,w124,w46,w138],[w147,w148,w2,w17,w124,w138],[w148,w2,w145,w17,w124,w138],[w146,w148,w2,w4,w124,w138],[w146,w148,w2,w4,w138],[w148,w2,w4,w124,w214,w138],[w185,w18,w148,w2,w124,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 65 [3407834930400656927,13892685863999174796,13857432854658598864,14469138423177539776,8047067278804218872,7736946726441690874,13298108838005043599,14684868647497745907,26180411]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w148,w2,w182,w124,w138],[w148,w0,w155,w2,w124,w138],[w2,w145,w17,w150,w46,w138],[w2,w151,w17,w124,w46,w138],[w146,w2,w4,w150,w46,w138],[w131,w2,w4,w124,w46,w138],[w2,w4,w214,w150,w46,w138],[w2,w4,w124,w215,w46,w138],[w185,w18,w2,w150,w46,w138],[w2,w182,w124,w150,w46,w138],[w0,w4,w150,w137,w46,w133],[w0,w155,w2,w150,w46,w138],[w0,w216,w2,w124,w46,w138],[w217,w0,w4,w124,w46,w133],[w2,w152,w17,w124,w46,w138],[w2,w4,w218,w124,w180,w138],[w2,w4,w218,w124,w180,w133],[w197,w2,w4,w218,w46,w183],[w219,w130,w4,w218,w46,w133],[w220,w4,w218,w16,w46,w133],[w221,w2,w16,w46,w138],[w160,w2,w16,w46,w138],[w222,w0,w2,w223,w124,w138],[w224,w222,w0,w2,w124,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 47 [2025558927004613435,15768143051585433147,4300236412713525098,12379076428685846776,18003655014384727725,16672638835067793]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w222,w14,w0,w124,w138,w133],[w0,w2,w153,w4,w124,w138],[w0,w2,w153,w4,w124,w133],[w197,w222,w14,w0,w16,w133],[w170,w131,w2,w120,w46,w138],[w131,w2,w120,w46,w138],[w225,w159,w2,w16,w138],[w159,w165,w2,w94,w124,w138],[w131,w2,w94,w16,w46,w138],[w2,w94,w124,w226,w46,w138],[w131,w2,w94,w124,w46,w138],[w2,w94,w227,w124,w46,w138],[w2,w94,w228,w124,w46,w138],[w4,w229,w124,w137,w46,w133],[w154,w2,w4,w137,w46,w138],[w155,w2,w229,w124,w46,w138],[w154,w173,w2,w4,w46,w138],[w154,w2,w4,w124,w46,w133],[w2,w4,w229,w124,w180,w133],[w157,w2,w4,w124,w177,w183],[w156,w157,w2,w4,w137,w138],[w156,w157,w173,w2,w4,w138],[w156,w157,w2,w4,w124,w183],[w157,w0,w155,w2,w124,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 43 [11281762751335233327,13525351699253596383,7188802614049934043,13131154752982986154,2662558893528261875,2303485318990860]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w157,w0,w2,w4,w124,w230],[w2,w4,w177,w231,w46,w133],[w232,w2,w4,w124,w46,w133],[w2,w4,w158,w137,w46,w138],[w173,w2,w4,w158,w46,w138],[w2,w4,w158,w124,w46,w133],[w2,w4,w158,w124,w46,w183],[w156,w4,w233,w137,w46,w138],[w156,w234,w4,w137,w46,w133],[w156,w155,w2,w234,w46,w138],[w134,w2,w124,w46,w138],[w0,w4,w137,w231,w46,w133],[w0,w155,w2,w231,w46,w138],[w235,w0,w4,w124,w46,w133],[w236,w0,w4,w233,w124,w46],[w16,w177,w137,w46,w133,w237],[w156,w16,w137,w46,w133,w237],[w124,w177,w137,w46,w133,w237],[w156,w124,w137,w46,w133,w237],[w156,w137,w46,w133,w237],[w156,w2,w238,w46,w138],[w170,w131,w2,w145,w46,w138],[w170,w131,w185,w2,w46,w138],[w170,w160,w2,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 50 [9508999629536163903,18364216032506940524,12395813186607668354,5408486134127635403,4399441588956024139,14392041842986962381,6355306394549]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w131,w18,w2,w124,w46,w138],[w131,w0,w2,w145,w46,w138],[w160,w0,w2,w124,w46,w138],[w161,w147,w159,w2,w16,w138],[w147,w159,w165,w2,w124,w138],[w131,w159,w2,w4,w124,w138],[w239,w159,w2,w4,w124],[w159,w165,w2,w145,w124,w138],[w131,w2,w4,w163,w46,w138],[w161,w131,w2,w4,w124,w138],[w161,w165,w2,w145,w124,w138],[w161,w131,w2,w4,w163,w138],[w161,w165,w2,w162,w163,w138],[w131,w2,w151,w16,w46,w138],[w165,w2,w151,w124,w46,w138],[w239,w131,w2,w4,w124,w46],[w131,w165,w2,w145,w46,w138],[w131,w2,w182,w124,w46,w138],[w131,w2,w151,w124,w46,w138],[w131,w2,w4,w137,w46,w138],[w131,w173,w2,w4,w46,w138],[w131,w2,w4,w124,w46,w133],[w131,w240,w2,w4,w124,w46],[w131,w2,w145,w4,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 71 [7616664164194037165,13598762188516078522,9491401831380963180,5729627933726980671,15254741818218705852,13491557399626233962,12948898772215115211,4452746080101070332,266764300813066079]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w131,w2,w145,w46,w138],[w131,w185,w2,w4,w46,w138],[w131,w113,w2,w124,w46,w138],[w131,w113,w2,w124,w138],[w165,w4,w124,w137,w46,w133],[w165,w2,w132,w124,w46,w138],[w241,w2,w4,w124,w46,w138],[w165,w155,w2,w124,w46,w138],[w160,w165,w2,w124,w46,w138],[w160,w2,w124,w46,w138],[w242,w2,w4,w243,w46,w138],[w170,w2,w244,w124,w46,w138],[w245,w0,w4,w16,w46,w246],[w245,w0,w4,w16,w46,w133],[w247,w14,w0,w16,w207,w138],[w247,w130,w0,w4,w16,w133],[w139,w0,w2,w124,w248,w138],[w14,w0,w124,w137,w248,w138],[w0,w4,w124,w137,w248,w133],[w0,w155,w2,w124,w248,w138],[w185,w0,w2,w124,w248,w133],[w249,w0,w2,w4,w124,w248],[w0,w2,w209,w124,w248,w138],[w134,w185,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 47 [13307328636404043323,16408503163222154419,17723287240392824787,15480274274563382607,13497082435024409843,2124359463467726067,106]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w134,w2,w4,w16,w46,w183],[w0,w4,w167,w137,w46,w133],[w0,w2,w132,w167,w46,w138],[w0,w155,w2,w167,w46,w138],[w2,w4,w250,w177,w46,w138],[w2,w4,w124,w177,w169,w138],[w14,w2,w124,w251,w46,w138],[w2,w4,w124,w251,w46,w133],[w134,w14,w2,w124,w46,w138],[w134,w2,w4,w137,w46,w138],[w134,w173,w2,w4,w46,w138],[w134,w2,w4,w124,w46,w133],[w134,w2,w145,w46,w138],[w134,w185,w2,w124,w46,w138],[w134,w2,w4,w124,w46,w183],[w168,w2,w4,w124,w46,w138],[w156,w2,w4,w124,w169,w138],[w224,w156,w4,w137,w46,w138],[w224,w156,w2,w145,w46,w138],[w170,w139,w156,w2,w46,w138],[w170,w156,w14,w137,w46,w138],[w170,w156,w4,w137,w46,w133],[w170,w156,w2,w132,w46,w138],[w170,w156,w155,w2,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 50 [7758795045555948349,12969856087549267373,18040484679035793325,5421572387842207064,13792539661957658255,14829620157813947601,17508230909713108527,172]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w170,w156,w185,w2,w46,w133],[w170,w156,w2,w143,w46,w138],[w170,w156,w2,w209,w46,w138],[w252,w2,w145,w124,w46,w138],[w0,w2,w145,w250,w46,w138],[w187,w0,w2,w4,w124,w169],[w131,w253,w2,w124,w46,w138],[w247,w165,w2,w124,w138],[w159,w254,w2,w16,w138],[w131,w2,w124,w16,w248,w138],[w131,w2,w16,w248,w138],[w131,w2,w124,w248,w138],[w170,w131,w159,w2,w124,w138],[w170,w255,w159,w256,w16,w138],[w131,w134,w2,w16,w46,w138],[w131,w134,w2,w124,w46,w138],[w136,w134,w2,w124,w16,w138],[w161,w134,w2,w124,w16,w138],[w134,w2,w16,w137,w46,w138],[w134,w257,w2,w46,w138],[w135,w134,w2,w124,w46,w138],[w136,w134,w2,w124,w46,w138],[w136,w134,w2,w124,w138],[w161,w134,w2,w124,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 80 [9871168386119376141,15052659827035433787,1005927536381184202,14717697559569907530,2250853991921734373,5336200751549648378,17153635775773548390,12217988685732566685,14252314723638894350,5899535940604134389,15696347483712710387,9]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w134,w2,w124,w137,w46,w138],[w134,w2,w137,w46,w138],[w134,w173,w2,w46,w138],[w258,w2,w243,w46,w138],[w236,w4,w16,w177,w46,w133],[w2,w4,w16,w177,w180,w183],[w139,w156,w4,w16,w46,w133],[w156,w236,w4,w16,w46,w133],[w156,w2,w4,w16,w180,w183],[w2,w259,w124,w46,w138],[w197,w0,w260,w4,w16,w183],[w2,w4,w124,w261,w180,w133],[w0,w4,w124,w262,w174,w138],[w263,w0,w4,w124,w46,w133],[w0,w2,w4,w124,w174,w138],[w264,w14,w0,w124,w46,w133],[w264,w0,w2,w124,w174,w138],[w264,w0,w2,w124,w180,w133],[w265,w266,w0,w4,w124,w133],[w266,w14,w0,w4,w124,w133],[w267,w2,w4,w124,w46,w138],[w175,w2,w4,w124,w46,w138],[w2,w176,w227,w124,w46,w138],[w175,w2,w268,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 58 [12510213742762368429,7258066268054199725,15769876199489129419,14647478034498430409,13524844509315992590,1436999897553614011,4569019296583774431,141220786]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w175,w2,w268,w46,w138],[w2,w268,w124,w269,w46,w138],[w270,w271,w2,w124,w46,w138],[w2,w204,w177,w46,w138,w183],[w139,w4,w124,w177,w46,w133],[w236,w4,w124,w177,w46,w133],[w2,w4,w124,w177,w180,w183],[w197,w2,w4,w272,w177,w183],[w273,w2,w4,w177,w46,w183],[w274,w2,w4,w177,w46,w183],[w2,w4,w275,w177,w46,w133],[w195,w14,w4,w177,w46,w133],[w187,w2,w4,w124,w177,w180],[w276,w2,w4,w124,w177,w138],[w4,w124,w177,w179,w46,w133],[w2,w4,w124,w177,w178,w138],[w4,w124,w179,w46,w205],[w4,w124,w177,w178,w179,w138],[w277,w4,w124,w177,w179,w138],[w197,w4,w124,w177,w179,w46],[w278,w2,w124,w177,w46,w133],[w2,w4,w124,w279,w177,w180],[w280,w2,w4,w124,w177,w180],[w2,w182,w124,w281,w46,w183]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 35 [13243628440612539094,8969845910154435772,13242781305692712726,13780441949447437500,455858]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w181,w2,w182,w124,w138],[w2,w204,w124,w46,w282,w183],[w181,w156,w2,w4,w124,w183],[w156,w4,w143,w46,w138,w133],[w156,w4,w143,w46,w133],[w156,w14,w145,w46,w138,w133],[w156,w2,w145,w4,w180,w138],[w156,w2,w145,w4,w180,w133],[w139,w156,w4,w124,w46,w133],[w156,w185,w4,w137,w46,w133],[w156,w185,w2,w194,w46,w138],[w139,w156,w185,w4,w46,w133],[w139,w156,w4,w46,w138,w133],[w139,w156,w4,w46,w133],[w156,w185,w2,w184,w46,w138],[w156,w185,w2,w4,w180,w138],[w156,w185,w2,w184,w46,w133],[w156,w185,w2,w4,w180,w133],[w156,w4,w137,w46,w133,w183],[w156,w236,w4,w137,w46,w138],[w156,w236,w4,w124,w46,w133],[w156,w2,w4,w124,w180,w183],[w156,w196,w4,w137,w46,w138],[w2,w283,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 105 [11655819532516965290,16070801377209568046,14775198554938728432,3745058709807369597,12176324978005770719,15043923539478496063,1012409472177717470,14749516175823761260,15476282396997898448,16126611746668462286,13893745282728779089,13907642573030100064,14201571420677676528,14751753205562721272,1324584619464662]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w156,w2,w284,w137,w46,w138],[w156,w187,w4,w137,w46,w133],[w156,w187,w2,w4,w124,w180],[w285,w2,w124,w46,w138],[w286,w0,w2,w124,w180,w138],[w286,w0,w2,w124,w180,w133],[w197,w286,w0,w2,w46,w183],[w2,w4,w287,w124,w180,w138],[w2,w4,w287,w124,w180,w133],[w197,w2,w4,w287,w46,w183],[w288,w2,w145,w124,w46,w138],[w190,w2,w184,w124,w46,w138],[w190,w2,w4,w124,w180,w138],[w190,w2,w184,w124,w46,w133],[w190,w2,w4,w124,w180,w133],[w185,w289,w2,w46,w138,w183],[w195,w139,w0,w4,w46,w133],[w2,w4,w124,w290,w180,w133],[w291,w0,w4,w124,w46,w133],[w0,w128,w4,w124,w292,w138],[w0,w128,w4,w293,w124,w133],[w191,w0,w2,w128,w124,w138],[w191,w14,w0,w124,w46,w133],[w0,w4,w124,w292,w180,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 34 [2746617849946410109,15633330920723438172,14270882408852217659,1440220513010982384,1653032999465024987,14]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w0,w4,w124,w292,w174,w138],[w191,w0,w2,w124,w180,w133],[w191,w0,w2,w124,w174,w138],[w192,w2,w17,w124,w138,w183],[w294,w0,w4,w124,w46,w133],[w14,w0,w194,w124,w46,w133],[w192,w2,w194,w17,w124,w138],[w197,w0,w260,w4,w124,w183],[w295,w0,w4,w124,w46,w133],[w195,w14,w0,w196,w4,w46],[w195,w187,w0,w2,w128,w4],[w296,w4,w124,w137,w46,w133],[w296,w2,w4,w124,w180,w133],[w2,w176,w228,w124,w46,w138],[w131,w2,w284,w124,w46,w138],[w131,w2,w284,w46,w138],[w2,w284,w124,w297,w46,w138],[w298,w299,w2,w124,w46,w138],[w300,w298,w2,w124,w46,w138],[w0,w2,w301,w284,w124,w138],[w189,w2,w4,w124,w46,w138],[w302,w2,w4,w124,w46,w138],[w303,w0,w4,w16,w46,w133],[w0,w4,w16,w174,w46,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 39 [2160802815829012799,915197658782621584,13803316859304316795,17849941066589125331,10353154573654056184,334530669]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w264,w130,w304,w16,w46,w133],[w263,w305,w16,w46,w207,w138],[w264,w130,w305,w16,w46,w133],[w197,w199,w2,w4,w17,w46],[w197,w199,w18,w2,w4,w46],[w197,w199,w306,w2,w4,w46],[w197,w199,w307,w2,w4,w46],[w197,w308,w2,w4,w309,w46],[w195,w197,w2,w4,w310,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 72) (nx := stop_x_4) (decHints stop_P 9 [17649711792516616415,24775708508]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ ((stop_d_5_3 ++ stop_d_5_4) ++ (stop_d_5_5 ++ stop_d_5_6))) ++ (((stop_d_5_7 ++ stop_d_5_8) ++ (stop_d_5_9 ++ stop_d_5_10)) ++ ((stop_d_5_11 ++ stop_d_5_12) ++ (stop_d_5_13 ++ stop_d_5_14))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append (LevelN_append stop_l_5_3 stop_l_5_4) (LevelN_append stop_l_5_5 stop_l_5_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_7 stop_l_5_8) (LevelN_append stop_l_5_9 stop_l_5_10)) (LevelN_append (LevelN_append stop_l_5_11 stop_l_5_12) (LevelN_append stop_l_5_13 stop_l_5_14))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 345 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w185,w74,w0,w2,w124,w138],[w185,w0,w2,w124,w46,w138,w311],[w185,w9,w2,w124,w46,w138,w208],[w300,w9,w0,w2,w124,w46,w138],[w170,w9,w0,w2,w124,w46,w183],[w185,w9,w0,w2,w46,w138,w183],[w312,w0,w2,w145,w124,w46,w138],[w10,w2,w145,w124,w46,w138,w208],[w170,w10,w0,w2,w124,w46,w133],[w313,w0,w2,w145,w124,w46,w138],[w10,w0,w2,w145,w124,w46,w133],[w240,w10,w0,w2,w145,w124,w46],[w10,w0,w2,w124,w46,w138,w314],[w10,w0,w2,w145,w46,w138,w183],[w10,w0,w2,w194,w124,w46,w138],[w2,w315,w124,w177,w46,w138],[w197,w316,w0,w2,w4,w46,w183],[w2,w4,w124,w177,w46,w138,w317],[w84,w2,w4,w124,w138,w205],[w170,w84,w2,w124,w177,w46,w138],[w170,w84,w2,w124,w177,w138],[w84,w2,w4,w177,w46,w138,w183],[w197,w84,w2,w4,w124,w177,w138],[w197,w84,w0,w2,w4,w124,w183]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 143 [6646506546368996278,4288169805205879650,6180562417324952591,13159916829444673356,14802313631387812308,16126208757916789356,12974292006201641792,13383779682798560790,8870878606393742985,12775404568908929147,13598765002863655046,13995965309286229171,13020952941645247669,13020210764091479991,609163]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w84,w2,w4,w124,w318,w138],[w84,w2,w4,w124,w177,w138,w133],[w84,w2,w7,w4,w124,w138,w183],[w84,w0,w2,w4,w137,w138,w183],[w84,w0,w2,w4,w124,w133,w183],[w84,w0,w2,w4,w124,w138,w319],[w236,w84,w0,w2,w4,w124,w138],[w197,w320,w84,w2,w4,w16,w138],[w321,w0,w2,w124,w138],[w170,w322,w2,w124,w177,w138],[w322,w2,w4,w177,w138,w183],[w141,w129,w2,w4,w124,w46,w138],[w323,w4,w124,w177,w46,w138],[w324,w2,w124,w177,w46,w138],[w2,w4,w325,w177,w46,w138],[w2,w4,w326,w177,w46,w138],[w327,w2,w4,w124,w46,w138],[w185,w0,w2,w328,w124,w46,w138],[w329,w2,w4,w124,w46,w138],[w141,w2,w4,w124,w177,w46,w138],[w141,w2,w4,w177,w46,w138],[w2,w4,w124,w177,w206,w46,w138],[w2,w4,w124,w177,w206,w138],[w2,w204,w124,w46,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 295 [4261122921168661563,13315919179829243003,1798045722364118966,14174599801393955352,13020506747373532848,13021696851404278628,14109998362811321188,13097793464965317808,12949647556770251956,13022073542947615923,1708194365932091524,12808637886779540657,1259616627283445708,16578167471822320059,1995395633878644241,11212587272655408763,9606665163914305896,8909925159170833281,2454879040502583777,2572215213224343569,7037470473564212098,5440836007747629499,5441838856443489038,9489344690181946245,5417413313494191675,7185509472684193131,16738555708749165494,1036140297115829424,247713511895483]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w156,w2,w4,w124,w46,w138,w205],[w286,w2,w124,w46,w138,w208],[w0,w2,w210,w4,w124,w46,w138],[w0,w2,w203,w124,w46,w138],[w141,w2,w7,w4,w124,w46,w138],[w141,w0,w2,w4,w137,w46,w138],[w141,w173,w0,w2,w4,w46,w138],[w141,w0,w2,w4,w124,w46,w133],[w2,w7,w4,w124,w206,w138],[w0,w2,w4,w124,w137,w206,w138],[w173,w0,w2,w4,w124,w206,w138],[w0,w2,w4,w124,w206,w133],[w142,w14,w2,w16,w46,w138],[w142,w2,w4,w16,w46,w207,w138],[w142,w130,w2,w4,w16,w46,w138],[w142,w2,w4,w16,w46,w133],[w142,w2,w4,w124,w46,w138],[w14,w2,w120,w124,w46,w138,w208],[w2,w120,w4,w124,w46,w208,w133],[w185,w2,w94,w124,w46,w138,w208],[w141,w2,w94,w4,w124,w46,w138],[w185,w2,w328,w124,w46,w138,w208],[w185,w141,w2,w4,w16,w46,w138],[w141,w2,w4,w16,w137,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 221 [4288468846115720735,15684712971293477835,11978199581158732977,5740747486319557435,8356617178069086080,885989797378621637,12760737663947638000,2054143682668983484,4280139344495098075,17559970762157960011,17055571369286937384,13964274640446337472,14649026289012825265,3948492339459850315,14685066291446397363,14684957439794696075,14246489051042242443,1065968791129472461,7719956139587514959,15441493983626334438,13271962986537846383,8972011279703831283,2573438349024737567,4288539242273843263,13822258335130467208,2370353793384675]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w141,w2,w4,w124,w16,w46,w133],[w141,w257,w2,w4,w46,w138],[w141,w2,w4,w16,w46,w133],[w141,w2,w4,w124,w46,w138],[w2,w4,w143,w124,w46,w138,w208],[w14,w2,w145,w124,w46,w138,w208],[w2,w145,w4,w124,w46,w208,w133],[w240,w2,w145,w4,w124,w46,w208],[w144,w2,w4,w124,w46,w138],[w141,w2,w145,w4,w46,w138],[w2,w209,w4,w124,w46,w138,w208],[w139,w2,w4,w124,w46,w138,w208],[w185,w2,w4,w124,w46,w208,w133],[w185,w240,w2,w4,w124,w46,w208],[w185,w2,w4,w124,w46,w138,w205],[w185,w141,w2,w4,w124,w46,w138],[w185,w141,w2,w4,w46,w138],[w141,w2,w210,w4,w124,w46,w138],[w141,w2,w4,w124,w330,w46,w138],[w141,w14,w2,w4,w124,w46,w138],[w141,w2,w4,w124,w137,w46,w138],[w141,w2,w4,w137,w46,w138],[w141,w173,w2,w4,w46,w138],[w141,w2,w4,w124,w46,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 279 [5461682497371493108,10145481349284093148,15878385842072046539,5461682774389513180,7767455206822579915,13912939659910695883,9490124354574792904,17860348476122248376,18210656683511724963,5836206865481539491,1491734604529093579,13822062599051997649,15254294142595150307,16572207719038383777,4281633772884851997,5440382842951302459,13506237373184727919,15043356176585372156,12948449065462563761,6856772979611532580,13020983735388820735,11660859376261314228,4288537203004253942,14667243839561801019,13064939361139812459,10123464099578181590,13261988799358840829,10159431120622895558,13064758869568995102,2021004402213219204,8716311423368363372,5425584710823431115,14289794396668496908,13165913733207155448,16626371445620339892,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w141,w240,w2,w4,w124,w46],[w331,w2,w4,w243,w46,w138,w208],[w332,w2,w4,w243,w46,w138],[w333,w286,w2,w124,w46,w138],[w130,w2,w334,w4,w16,w46,w138],[w2,w334,w4,w124,w46,w138],[w333,w2,w4,w143,w16,w46,w138],[w333,w14,w2,w120,w124,w46,w138],[w2,w4,w335,w16,w137,w46,w138],[w2,w4,w124,w335,w46,w138],[w14,w2,w4,w124,w335,w46,w138],[w2,w4,w124,w335,w137,w46,w138],[w333,w336,w2,w124,w46,w138],[w2,w337,w4,w124,w46,w138],[w333,w2,w4,w143,w124,w46,w138],[w333,w14,w2,w145,w124,w46,w138],[w333,w139,w2,w4,w124,w46,w138],[w2,w4,w243,w338,w46,w138],[w212,w0,w2,w339,w46,w138],[w211,w0,w2,w4,w124,w46,w138],[w212,w0,w2,w145,w124,w46,w138],[w185,w212,w0,w2,w124,w46,w138],[w147,w165,w2,w16,w46,w138],[w212,w165,w2,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 207 [5425446441341185052,14635886853510351723,12835771573683814859,13816990609978996660,13021238803710464468,9816554727649096891,13526107621816669730,7018789885675288507,13293354083979498022,4407560657173138647,13142584148124924780,12963184373051566007,13172303948583589815,2466630354126834711,2178368358740779425,4259263649882859042,12828116968560856079,13381236498201426595,4268272226240021449,3331523477996616888,8201369723]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w147,w212,w0,w2,w124,w46,w138],[w212,w0,w2,w340,w46,w138],[w341,w212,w0,w2,w124,w46,w138],[w211,w212,w0,w2,w124,w46,w138],[w212,w2,w124,w177,w46,w138],[w156,w212,w2,w124,w46,w138],[w212,w0,w2,w124,w137,w46,w138],[w173,w212,w0,w2,w124,w46,w138],[w147,w148,w0,w2,w4,w124,w138],[w148,w0,w2,w4,w339,w138],[w148,w2,w4,w124,w177,w46,w138],[w342,w148,w0,w2,w4,w124,w138],[w148,w2,w4,w17,w124,w138],[w18,w148,w2,w4,w124,w138],[w148,w2,w4,w124,w177,w138],[w156,w148,w2,w4,w124,w138],[w148,w0,w2,w4,w124,w137,w138],[w173,w148,w0,w2,w4,w124,w138],[w148,w0,w2,w145,w4,w124,w138],[w185,w148,w0,w2,w4,w124,w138],[w0,w2,w4,w339,w343,w46,w138],[w2,w4,w17,w124,w150,w46,w138],[w18,w2,w4,w124,w150,w46,w138],[w2,w4,w124,w150,w177,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 194 [12948449140692433832,268671966221336579,8871593778678575551,13903661569972833930,15697969074657987131,11370366990385010825,1418980377395261826,9377535545660762939,12699888753440439054,3827489651154203571,1491226904767213800,12771992060173204258,12948887867245356211,16223078223741419799,11655821317690706816,17794761761889209102,9240044619920072732,10320850610716491553,5899499989096415018,6380389567428267821,2993]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w2,w4,w150,w177,w46,w138],[w156,w2,w4,w124,w150,w46,w138],[w2,w4,w124,w150,w46,w138,w205],[w0,w2,w4,w150,w137,w46,w138],[w173,w0,w2,w4,w150,w46,w138],[w0,w2,w4,w124,w344,w46,w138],[w217,w0,w2,w4,w124,w46,w138],[w0,w2,w4,w124,w150,w46,w133],[w0,w2,w145,w4,w150,w46,w138],[w185,w0,w2,w4,w150,w46,w138],[w0,w2,w151,w4,w124,w46,w138],[w0,w2,w4,w152,w124,w46,w138],[w170,w2,w218,w16,w46,w207,w138],[w170,w130,w2,w218,w16,w46,w138],[w170,w2,w218,w124,w46,w138],[w2,w345,w218,w16,w46,w138],[w2,w4,w218,w124,w46,w138,w133],[w2,w4,w218,w124,w46,w133],[w240,w2,w4,w218,w124,w46],[w2,w4,w218,w46,w138,w183],[w197,w2,w4,w218,w124,w46,w138],[w2,w4,w218,w346,w46,w138],[w219,w2,w4,w218,w46,w207,w138],[w219,w130,w2,w4,w218,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 184 [6159532564535823307,1044974882613080296,17873818618648300465,10547957154529875485,12378414935027531691,17294450745642321087,10200487159627232696,14463508904435083525,7473647336149116357,13383117165679851446,13530619486949588137,15905126124065642428,14647672725420424375,2021777018259819387,8920359031565962187,8970164177192340347,3709694833285926603,16553968270658117243,12746932745698474928,13077181551152414343,27636]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w219,w2,w4,w218,w46,w133],[w2,w220,w4,w218,w16,w46,w138],[w347,w2,w4,w218,w16,w46,w138],[w195,w197,w2,w4,w218,w46,w138],[w197,w2,w4,w218,w16,w207,w138],[w197,w130,w2,w4,w218,w16,w138],[w197,w2,w4,w218,w16,w46,w133],[w224,w348,w2,w16,w46,w138],[w170,w348,w2,w124,w46,w138],[w165,w2,w145,w16,w46,w138],[w0,w2,w145,w4,w346,w46,w138],[w222,w0,w2,w223,w16,w46,w138],[w224,w222,w0,w2,w16,w46,w138],[w170,w0,w2,w349,w16,w46,w138],[w170,w222,w0,w2,w124,w46,w138],[w170,w222,w0,w2,w124,w138],[w222,w0,w2,w4,w46,w138,w183],[w197,w222,w0,w2,w4,w124,w138],[w222,w14,w0,w2,w124,w138],[w222,w0,w2,w4,w124,w138,w133],[w222,w0,w2,w4,w124,w133],[w222,w240,w0,w2,w4,w124],[w219,w0,w2,w349,w4,w46,w138],[w219,w222,w14,w0,w2,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 191 [13509406095025425227,8017651969727122616,3959832804928568147,15338854945171180844,11334876330555922612,11321221151800762269,15124962037354630429,2178608609215362232,13907044964421479468,17563844098143370043,13158498421750083589,10199815325170940771,2760980170574685730,7380393580891759887,428053967442863675,14393236185746389862,17350046723243892576,17296389980392918096,16077301540703035281,13889330777097820992,57861657896702192,16196368179324145904,17297494994003955184,2573]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w219,w222,w0,w2,w4,w46,w133],[w197,w0,w2,w349,w4,w16,w138],[w197,w222,w14,w0,w2,w16,w138],[w197,w222,w0,w2,w4,w16,w133],[w170,w165,w2,w120,w124,w46,w138],[w165,w2,w120,w124,w46,w138],[w170,w253,w2,w120,w124,w46,w138],[w0,w2,w4,w350,w46,w138,w183],[w14,w0,w2,w120,w46,w138,w183],[w197,w0,w2,w120,w4,w46,w183],[w190,w2,w94,w16,w46,w138],[w2,w94,w351,w16,w46,w138],[w170,w109,w165,w2,w16,w46,w138],[w109,w165,w2,w16,w46,w138],[w288,w2,w94,w16,w46,w138],[w2,w94,w352,w16,w46,w138],[w0,w2,w94,w353,w16,w46,w354],[w0,w2,w94,w4,w355,w46,w354],[w356,w2,w4,w355,w16,w46,w138],[w356,w2,w4,w124,w46,w138],[w357,w308,w0,w2,w4,w124,w46],[w357,w2,w4,w124,w177,w46,w138],[w357,w185,w0,w2,w124,w46,w138],[w357,w187,w0,w2,w4,w124,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 170 [4361656316063617520,1025468804815879004,9471597425703235816,7786507374214036664,13512971210126844854,17572038655142951740,13559946964294671142,13242768435548224636,3358485384286334654,16865404253106498236,13417133285105185716,16977228825138281135,3236852191060552603,4367254942369217580,16843109352952019516,14180357548386917138,12862859478976101284,9621316664060787900,101867129035948]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w225,w165,w2,w16,w46,w138],[w159,w165,w2,w94,w16,w46,w138],[w159,w165,w2,w94,w16,w138],[w161,w165,w2,w94,w16,w138],[w165,w2,w94,w16,w46,w133],[w240,w165,w2,w94,w16,w46],[w165,w2,w94,w124,w16,w46,w138],[w165,w2,w94,w124,w46,w138],[w95,w165,w2,w94,w46,w138],[w170,w308,w0,w2,w94,w124,w46],[w0,w2,w94,w124,w167,w46,w138],[w170,w2,w94,w124,w177,w46,w138],[w170,w187,w0,w2,w94,w124,w46],[w185,w95,w0,w2,w94,w124,w138],[w195,w308,w0,w2,w94,w4,w46],[w2,w94,w4,w124,w261,w46,w138],[w0,w94,w4,w124,w262,w46,w138],[w358,w0,w2,w4,w124,w46,w138],[w264,w0,w2,w94,w124,w46,w138],[w266,w0,w2,w94,w4,w124,w138],[w0,w2,w359,w4,w124,w46,w138],[w360,w2,w94,w4,w124,w46,w138],[w0,w2,w176,w4,w124,w46,w138],[w0,w2,w268,w94,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 235 [11185168733930965434,12228321612255183811,11185712399597728223,11212735711152901795,2160055032250841523,14033992141052484423,1052614999118428103,3004949553144773179,14101816926821073563,14033752733214294979,8965396357945938631,4453430141959044156,8943038886800292924,11208488038905425020,17561412978269909471,10085936568254767858,13905082363428381354,1025592439063846459,13596995260373476274,7757092357797547180,13928608945498347106,14173570964798507515,5497852238415115188,5483216436891166242,5497623149194754318,2158939875764608792,102480791]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w185,w2,w94,w124,w177,w46,w138],[w361,w2,w94,w124,w177,w46,w138],[w2,w94,w4,w177,w46,w138,w183],[w195,w2,w94,w4,w177,w46,w138],[w190,w2,w94,w124,w46,w138],[w185,w0,w2,w94,w46,w138,w183],[w195,w185,w0,w2,w94,w46,w138],[w2,w94,w4,w124,w290,w46,w138],[w0,w94,w4,w124,w292,w46,w138],[w191,w0,w2,w94,w124,w46,w138],[w362,w2,w94,w4,w124,w46,w138],[w0,w2,w94,w363,w124,w46,w138],[w195,w187,w0,w2,w94,w4,w46],[w296,w2,w94,w4,w124,w46,w138],[w0,w2,w284,w94,w124,w46,w138],[w95,w2,w94,w351,w46,w138],[w0,w4,w16,w262,w364,w46,w138],[w304,w2,w94,w16,w46,w138],[w195,w266,w0,w2,w94,w4,w138],[w266,w0,w2,w4,w365,w16,w138],[w266,w0,w2,w94,w4,w16,w133],[w2,w94,w227,w16,w46,w138],[w360,w2,w4,w339,w46,w138],[w0,w2,w268,w339,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 157 [16878262843620862389,11719107630279014832,16112487445126859810,2498558818630482352,13236555276418003515,5484061273862579396,2158263132429765499,18018455405478890407,7073500554347914913,11214519884839526310,16977421805707440654,5497552970350034044,14034011191460715335,13381999556703012802,18354911431959495625,5697447300828665629,1955193777546488264,10263579]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w366,w2,w4,w339,w46,w138],[w0,w2,w284,w339,w46,w138],[w0,w2,w268,w16,w46,w367],[w0,w4,w16,w262,w368,w46,w138],[w2,w4,w229,w124,w137,w46,w138],[w173,w2,w4,w229,w124,w46,w138],[w2,w4,w229,w124,w46,w133],[w2,w4,w124,w369,w46,w138],[w154,w2,w4,w124,w46,w138],[w2,w4,w124,w370,w46,w138],[w157,w2,w4,w124,w177,w46,w138],[w157,w0,w2,w4,w124,w46,w183],[w371,w157,w0,w2,w4,w124,w138],[w157,w2,w4,w124,w177,w138],[w156,w157,w2,w4,w124,w138],[w157,w0,w2,w4,w124,w137,w138],[w157,w173,w0,w2,w4,w124,w138],[w157,w0,w2,w4,w124,w183],[w2,w4,w233,w124,w177,w46,w138],[w2,w234,w4,w124,w177,w46,w133],[w170,w2,w124,w177,w46,w138],[w2,w4,w124,w177,w231,w46,w138],[w2,w4,w177,w231,w46,w138],[w232,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 238 [12950602445397637922,14757342019358343171,2200919073923792930,12799150005304630940,14671598064214941171,18211637090939816829,13795053198409138347,13599392066381545964,2484683543468552748,2159967614440616168,5442665274754812919,1709785808910425163,13525852850101099441,8915867293809639587,13545323236679989835,5439127952792030843,9358422828182647066,14696569953906790051,9358295436347554480,17302550423743356678,13236086686624112571,14825791755726077116,4268020862239423649,12761032069723405226,8868004910914546171,12759301770161388363,12948895379209553079,8498728646583]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w2,w234,w4,w124,w177,w46,w183],[w2,w4,w158,w124,w46,w138],[w156,w2,w4,w233,w124,w46,w138],[w156,w2,w234,w4,w137,w46,w138],[w156,w173,w2,w234,w4,w46,w138],[w156,w2,w234,w4,w124,w46,w133],[w170,w156,w2,w124,w46,w138],[w156,w2,w4,w124,w231,w46,w138],[w156,w2,w234,w4,w124,w46,w183],[w2,w4,w124,w231,w369,w46,w138],[w372,w2,w4,w124,w231,w46,w138],[w0,w2,w4,w137,w231,w46,w138],[w173,w0,w2,w4,w231,w46,w138],[w0,w2,w4,w124,w373,w46,w138],[w235,w0,w2,w4,w124,w46,w138],[w0,w2,w4,w124,w231,w46,w133],[w0,w2,w4,w233,w124,w46,w183],[w0,w2,w234,w4,w124,w46,w319],[w236,w0,w2,w234,w4,w124,w46],[w2,w16,w177,w137,w46,w138,w237],[w2,w124,w16,w177,w46,w133,w237],[w156,w2,w16,w137,w46,w138,w237],[w156,w2,w124,w16,w46,w133,w237],[w2,w124,w177,w137,w46,w138,w237]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 135 [11523578407757281989,12270984650387760307,912625197364175201,895257680401448895,13771055380852821951,17422691306386025468,17633493350933805085,1056427976702093341,14297198006950848092,14736305450332030900,14446162996076076884,12689206370909652916,12364849485630217719,10511239675144016351,17458518348066060977,14236405799304775965,5329100621112391607,6480931329098597594,205]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w2,w124,w177,w46,w133,w237],[w240,w2,w124,w177,w46,w237],[w156,w2,w124,w137,w46,w138,w237],[w156,w2,w137,w46,w138,w237],[w156,w173,w2,w46,w138,w237],[w156,w2,w124,w46,w133,w237],[w156,w240,w2,w124,w46,w237],[w0,w374,w2,w124,w46,w138],[w2,w243,w375,w46,w138,w237],[w165,w2,w4,w355,w16,w46,w138],[w376,w2,w4,w16,w46,w138],[w165,w2,w377,w16,w46,w138],[w165,w2,w4,w378,w16,w46,w138],[w165,w2,w4,w378,w46,w138],[w170,w131,w2,w4,w16,w46,w138],[w170,w131,w2,w4,w124,w46,w138],[w170,w165,w2,w145,w124,w46,w138],[w170,w185,w165,w2,w124,w46,w138],[w159,w0,w2,w4,w124,w138],[w131,w0,w2,w4,w124,w46,w138],[w0,w165,w2,w145,w124,w46,w138],[w147,w159,w165,w2,w16,w46,w138],[w161,w159,w2,w4,w16,w138],[w159,w165,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 310 [2093601907669456287,8897843810327690107,13247287523972840572,14394037362187810775,14788640081970513095,18218134577284402190,15913014003120426253,15331331498064009692,15190393380934644940,15553142679168212188,1004563102769672428,14793000748313168701,5462247585181470669,14829541359400930171,4295197532505328459,15050884249626049915,8897770684856051633,15907783329562991515,12871866339797236643,16411746116512703439,12449022161660820512,14108838908329706435,14024959522949483692,4075674008836438956,8874094570483599403,13339083883549433403,8893303300346463183,4303503856219413596,17777876815665920875,10139884364383291708,10498600445682427963,9489787265825542623,17994754806381493674,12881069749394853687,9411154875840504297,3405997038632092200,9051844551615]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w159,w165,w2,w4,w124,w138],[w147,w159,w165,w2,w16,w138],[w165,w2,w379,w16,w46,w138],[w165,w2,w4,w163,w46,w138],[w161,w165,w2,w4,w124,w138],[w161,w165,w2,w379,w16,w138],[w161,w165,w2,w4,w163,w138],[w131,w2,w4,w124,w16,w46,w138],[w131,w2,w4,w16,w46,w138],[w380,w165,w2,w4,w124,w46,w138],[w2,w4,w124,w226,w46,w138],[w131,w165,w2,w4,w124,w46,w138],[w131,w2,w4,w124,w46,w138],[w165,w2,w4,w124,w137,w46,w138],[w173,w165,w2,w4,w124,w46,w138],[w165,w2,w4,w124,w46,w133],[w240,w165,w2,w4,w124,w46],[w165,w2,w145,w124,w46,w138],[w165,w2,w381,w16,w46,w138],[w165,w2,w4,w16,w46,w382],[w165,w2,w4,w243,w46,w138],[w170,w2,w4,w124,w297,w46,w138],[w170,w253,w2,w145,w124,w46,w138],[w170,w185,w253,w2,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 446 [14631777058077134730,16103480864763261160,4268104156523050145,5124526511358712699,12934122884220791852,12869926212301474233,13242767371050623209,4297493714338263987,14638986771668936744,2199923634145570078,9404094959444179850,4291070543886714783,12870060340372208443,3182964883729390377,4290307824413277308,9917453606067276318,4268192117453271682,16734159799967353723,9005152092918035376,12748767830610770824,4280422924033318787,3744878461139778350,15126667814884621229,8876096829597582266,2891566577815028543,10511356418305679163,2161061377403703182,9930194161015208938,9943029570262769422,17632119461130711519,8205467355986242988,17992407774917800888,13303487592730857376,9787372787839384828,16126223812419957215,18209954266181259953,13599691636875148061,15472071125109618364,13598257046627989175,17057304134853374156,10096730938097317568,12514883014377635212,16117729737322705375,10157202516337155745,4268123179945020363,4268044320278445343,12948647941903629094,11708017282209168179,12087608326885386162,16103511242617584446,13815632064946876609,9564105993154898647,11804684885854563420,12257705227233573903,13022823139534878390,166]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w2,w4,w16,w297,w46,w138],[w185,w253,w2,w16,w46,w138],[w2,w4,w124,w297,w46,w138],[w185,w253,w2,w124,w46,w138],[w0,w4,w16,w383,w46,w384,w138],[w245,w0,w4,w16,w383,w46,w138],[w0,w4,w16,w383,w46,w246],[w0,w2,w385,w4,w16,w46,w138],[w245,w0,w2,w4,w16,w46,w138],[w247,w14,w0,w2,w16,w46,w138],[w247,w0,w2,w4,w16,w207,w138],[w247,w130,w0,w2,w4,w16,w138],[w247,w0,w2,w4,w16,w46,w133],[w185,w0,w2,w16,w248,w46,w138],[w14,w0,w2,w124,w16,w248,w138],[w257,w0,w2,w4,w124,w248,w138],[w0,w2,w4,w124,w16,w248,w133],[w185,w0,w2,w124,w16,w248,w138],[w0,w2,w4,w124,w16,w248,w183],[w0,w2,w4,w16,w248,w183],[w185,w0,w2,w124,w248,w46,w138],[w14,w0,w2,w124,w248,w138],[w0,w2,w4,w124,w137,w248,w138],[w173,w0,w2,w4,w124,w248,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 181 [5433063804927437932,14720942389358997985,18157219189249601766,2030391856508904038,1995408933671560732,1055186700678769885,2767099904485944637,10517502041539927762,13310326867333661151,10028423390649241032,11461003491122551691,13970144449510370394,14971584560576314627,1080877452429540021,14969878187248828885,14566524588385550287,15842802305746714816,2115753301711219468,14465789393925598316,13970145109505788096,2157969440325357352,396943403932]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w0,w2,w4,w124,w248,w133],[w185,w0,w2,w124,w248,w138],[w0,w2,w4,w124,w248,w183],[w0,w2,w4,w16,w248,w382],[w300,w156,w2,w4,w16,w46,w138],[w170,w2,w4,w16,w177,w46,w183],[w134,w2,w4,w124,w16,w46,w138],[w170,w156,w185,w2,w16,w46,w138],[w170,w156,w2,w4,w16,w46,w183],[w0,w2,w4,w167,w137,w46,w138],[w173,w0,w2,w4,w167,w46,w138],[w386,w0,w2,w4,w124,w46,w138],[w0,w2,w4,w124,w167,w46,w133],[w0,w2,w145,w167,w46,w138],[w387,w2,w4,w124,w46,w138],[w300,w2,w4,w124,w177,w46,w138],[w300,w156,w2,w4,w124,w46,w138],[w224,w2,w4,w124,w177,w46,w138],[w2,w4,w124,w251,w46,w138],[w170,w14,w2,w124,w177,w46,w138],[w170,w2,w4,w124,w177,w46,w133],[w170,w185,w2,w124,w177,w46,w138],[w170,w2,w4,w124,w177,w46,w183],[w134,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 313 [912574157015616604,12738062938112384780,13529340406256890054,2157735381904179405,13026299859683889100,6676131051562903222,12013947109637617098,6659534724841376875,12866997516366909035,5516271082549674134,14178956003664695519,12309424227734094004,16072895990102714955,7371383507602726337,1005627366914834911,945192704961965118,5874599100680223915,7839566680732596921,2115572293149114847,13371433091899145533,1045749368247953078,3331374253422332795,4561104639968970875,16084902889123459347,14394579590163485393,15122890864773814224,12948601523642484165,14252419147304911827,6651005192004313578,13604068793441352828,15550003474637769660,6506710980717364647,11719989954712263852,11324906706363712690,11321479157453410218,15122993734242458204,11946443822858922667,11707222187878]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w224,w156,w2,w4,w124,w46,w138],[w170,w156,w14,w2,w124,w46,w138],[w170,w156,w2,w4,w137,w46,w138],[w170,w156,w173,w2,w4,w46,w138],[w170,w156,w2,w4,w124,w46,w133],[w170,w156,w2,w145,w46,w138],[w170,w156,w185,w2,w124,w46,w138],[w170,w156,w185,w2,w46,w138],[w170,w156,w2,w4,w124,w46,w183],[w0,w2,w223,w145,w124,w46,w138],[w224,w0,w2,w145,w124,w46,w138],[w170,w2,w287,w124,w46,w138],[w170,w388,w2,w124,w46,w138],[w170,w0,w2,w143,w124,w46,w138],[w170,w389,w2,w124,w46,w138],[w170,w0,w2,w209,w124,w46,w138],[w170,w139,w0,w2,w124,w46,w138],[w170,w185,w0,w2,w124,w46,w133],[w170,w185,w240,w0,w2,w124,w46],[w224,w187,w0,w2,w4,w124,w46],[w170,w0,w2,w196,w4,w124,w46],[w170,w187,w14,w0,w2,w124,w46],[w170,w331,w0,w2,w243,w46,w138],[w390,w165,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 232 [2118939912650691167,15528285766429953997,17782117328744217820,4476000656609316041,14324067833728000479,14542650190845573328,16086327864665227734,12298519118551832289,14584446323430686493,10188986779780409781,5497524970388053789,6677163748442940870,16114396693044552154,14178662364168583393,2115796681158958580,7779115967708443845,15772133033802064351,14683062680405633017,13449920794607338955,2093787793786648503,16620453498140302749,6677285179128854737,14708183210243007078,17775898837777965535,16275730086346281079,13699371518467566854,6655230520552644364,12728802079047371532,12914717534531108015,12264212440886265269]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w255,w253,w2,w16,w46,w138],[w253,w165,w2,w124,w46,w138],[w170,w159,w0,w2,w124,w138],[w170,w159,w0,w2,w256,w16,w138],[w170,w391,w159,w0,w2,w16,w138],[w170,w131,w0,w2,w124,w46,w138],[w257,w165,w2,w392,w46,w138],[w247,w165,w2,w16,w46,w138],[w165,w2,w124,w392,w46,w138],[w254,w165,w2,w16,w46,w138],[w165,w2,w355,w16,w46,w138],[w357,w159,w165,w2,w16,w138],[w165,w2,w124,w16,w248,w138],[w165,w2,w124,w248,w138],[w170,w159,w165,w2,w124,w138],[w170,w159,w165,w2,w256,w16,w138],[w170,w391,w159,w165,w2,w16,w138],[w170,w255,w159,w2,w16,w138],[w170,w131,w2,w124,w16,w46,w138],[w170,w131,w2,w16,w46,w138],[w165,w2,w393,w124,w46,w138],[w170,w380,w165,w2,w124,w46,w138],[w170,w2,w124,w226,w46,w138],[w170,w131,w165,w2,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 393 [15186670297394478124,8951824022162819012,13598542639665548412,8879774267896933804,5433213239840177036,174368678730971062,10036192269074745264,8909753523436284811,4286154964194917152,10127519119352474683,3219277749349612411,3187489141634665724,10114588863666809644,16005219929998257036,13451423583976581995,13316218089105834215,13237121365758162620,8925604456943761079,3730686533049764411,4369041187146023740,11669084050109111802,18157384482677353246,14969884582340148284,3183180849055445955,17565101447110598507,2159615720977874052,13164559117347347471,16555769641867276214,6803614586552393201,5430297735522360972,4268106689914043243,16103619353500154731,2158287117597782769,16341250528682357823,3205503195472524224,2181633124553489196,15326954337775907295,16084526576632852970,14391178652940055793,2160055860643035061,13237128305426774799,11666490944228672503,13099512151501901404,13315117392401386678,4281760091020314294,4296704274359806893,8889081666040707963,13238910801678327005,6690649981938283443,11597597932584123228,59]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w170,w131,w2,w124,w46,w138],[w170,w0,w2,w124,w297,w46,w138],[w253,w2,w124,w167,w16,w46,w138],[w170,w2,w124,w16,w297,w46,w138],[w170,w2,w16,w297,w46,w138],[w253,w2,w124,w167,w46,w138],[w170,w253,w2,w124,w297,w46,w138],[w170,w2,w124,w297,w46,w138],[w170,w394,w2,w124,w46,w138],[w170,w395,w253,w2,w124,w46,w138],[w170,w0,w16,w396,w383,w46,w138],[w170,w245,w0,w16,w383,w46,w138],[w170,w247,w0,w2,w124,w138],[w170,w397,w0,w2,w124,w138],[w170,w2,w124,w16,w251,w46,w138],[w170,w2,w16,w177,w137,w46,w138],[w170,w134,w2,w124,w16,w46,w138],[w134,w2,w124,w16,w46,w138],[w170,w156,w2,w16,w137,w46,w138],[w134,w2,w16,w46,w138],[w170,w156,w257,w2,w46,w138],[w170,w2,w124,w398,w46,w138],[w170,w399,w2,w124,w46,w138],[w170,w0,w124,w400,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 287 [13599372871501733724,6655371348535528156,8908395005792352783,11738557935821393678,16099237409086733070,6986285952436747744,7053971661996320271,2201252229166095452,7332395371531823979,6656571739565700554,15327071050670046044,6676920311569702365,13098272950580009574,10087020190179379926,14318840843083737856,15402317738864395960,2765810395838466241,17566511081333611682,17567091717523589984,12996364103146355872,4345725098353013943,9159757177543150509,13022961880202862413,7328681186181163732,10204469689500087978,14295486056005686490,17632952320505296099,12818856238226710301,14120444771011302132,11334825671721606989,13437399038020058013,1056427976564388787,7627363197497534044,15263215653226670278,15255763]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w170,w401,w2,w177,w46,w138],[w170,w8,w2,w124,w177,w46,w138],[w170,w156,w2,w124,w177,w46,w138],[w170,w156,w2,w177,w46,w138],[w170,w402,w0,w2,w124,w46,w138],[w170,w2,w124,w251,w46,w138],[w170,w2,w124,w177,w137,w46,w138],[w170,w402,w2,w124,w177,w46,w138],[w170,w2,w124,w272,w177,w46,w138],[w170,w2,w124,w272,w177,w138],[w134,w0,w2,w124,w46,w138],[w170,w134,w2,w124,w46,w138],[w156,w134,w2,w124,w46,w138],[w134,w2,w124,w46,w138],[w403,w156,w2,w124,w46,w138],[w170,w156,w2,w124,w137,w46,w138],[w170,w156,w2,w137,w46,w138],[w170,w156,w173,w2,w46,w138],[w404,w0,w2,w124,w46,w138],[w170,w0,w2,w405,w124,w46,w138],[w170,w2,w243,w375,w46,w138],[w170,w406,w2,w243,w46,w138],[w2,w204,w16,w177,w46,w138],[w2,w4,w16,w177,w46,w133,w183]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 338 [13423888240971508412,5421169964948900708,8909920796340413622,13423996268678112182,15403394671144908388,15264323973613999565,4412784762171403731,12950728814283705245,12948930521006328772,13236330765307074483,14581631568930190519,6675964521913918117,11334333966962019238,15405142365830801053,14602299534146074058,4565625968667566309,15752925030550062076,11867242760377883817,14543928431032802635,14263427083997583349,6692100533570763253,2161430814171815082,15756353482093600255,15712828527220946105,10590810089959240890,7394239228343116250,16113250515376075231,14829593870272684017,11357389543389765021,18004335112167411935,5497924884486750253,6664093305184030109,4268140840569479694,16865519341057833851,14173082786352052145,12748102913126227877,7812730206457289383,13524838869921642171,13979981574645160884,1392697153]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w2,w4,w16,w177,w46,w138,w319],[w236,w2,w4,w16,w177,w46,w138],[w197,w2,w4,w16,w177,w46,w183],[w2,w4,w124,w177,w346,w46,w138],[w2,w268,w124,w177,w46,w138],[w2,w4,w177,w46,w407,w138],[w2,w4,w124,w408,w46,w138],[w2,w4,w124,w409,w177,w46,w138],[w280,w308,w2,w4,w124,w46],[w197,w308,w2,w4,w124,w177,w46],[w2,w4,w177,w346,w46,w138],[w219,w2,w4,w177,w46,w133],[w185,w2,w4,w16,w46,w138,w282],[w308,w2,w4,w124,w46,w282],[w139,w156,w2,w4,w16,w46,w138],[w156,w185,w2,w4,w16,w46,w133],[w156,w185,w240,w2,w4,w16,w46],[w156,w2,w4,w16,w46,w133,w183],[w156,w2,w4,w16,w46,w138,w319],[w156,w236,w2,w4,w16,w46,w138],[w156,w2,w194,w4,w16,w46,w138],[w197,w156,w2,w4,w16,w46,w183],[w156,w2,w4,w124,w346,w46,w138],[w410,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 215 [5102776706410460429,7028913632814695135,13236619954044855942,1997481930682776455,2765744385608584833,13238466873331357202,16408504926705531835,11212779771280578689,13526715103490816870,5172327773606753627,14647039470524149972,2809502329526764765,13524616151534321894,2183044856734467780,15277018131770094264,14645756526297205936,1084787925045010204,10439076878584962251,2041455555048721229,12883590230679356127,15349076063514738610,6021558285151418800,13514091007587142443,13527601507648410043,1204]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w156,w2,w268,w124,w46,w138],[w156,w2,w4,w124,w409,w46,w138],[w197,w156,w308,w2,w4,w124,w46],[w185,w0,w2,w411,w124,w46,w138],[w185,w0,w2,w412,w124,w46,w138],[w185,w360,w2,w4,w124,w46,w138],[w185,w0,w2,w268,w124,w46,w138],[w185,w0,w2,w4,w46,w407,w138],[w185,w0,w2,w4,w346,w46,w138],[w219,w185,w0,w2,w4,w46,w133],[w0,w2,w194,w4,w243,w46,w138],[w2,w4,w375,w46,w138,w183],[w331,w0,w2,w4,w46,w138,w183],[w0,w2,w353,w4,w16,w46,w183],[w197,w113,w0,w2,w4,w16,w183],[w413,w414,w0,w2,w4,w124,w138],[w414,w0,w2,w415,w4,w124,w138],[w2,w4,w351,w124,w46,w138],[w2,w4,w124,w261,w46,w133],[w263,w0,w4,w124,w262,w46,w138],[w265,w0,w4,w124,w262,w46,w138],[w263,w0,w2,w4,w124,w46,w138],[w264,w14,w0,w2,w124,w46,w138],[w264,w0,w2,w4,w124,w46,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 160 [13526577679011018427,13023209155788719819,11653159290063772596,12807030497841231974,1973913759351481537,13941932727992327963,13238816778344533908,385213725668784052,139752523237575694,13380806631814734210,8867167109666432681,14631489077300149179,14749513836024356638,13237751522712743937,17757495747733748164,344084794654136401,17866025584153021548,12823559771039453229,3492674335]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w263,w264,w0,w2,w124,w46,w138],[w358,w264,w0,w2,w124,w46,w138],[w264,w0,w2,w124,w46,w133],[w265,w266,w0,w2,w4,w124,w138],[w358,w266,w0,w2,w4,w124,w138],[w266,w14,w0,w2,w4,w124,w138],[w266,w0,w2,w4,w124,w133],[w2,w4,w416,w124,w46,w138],[w0,w2,w417,w4,w124,w46,w138],[w2,w4,w227,w124,w46,w138],[w2,w268,w227,w124,w46,w138],[w271,w2,w268,w124,w46,w138],[w270,w0,w2,w268,w124,w46,w138],[w0,w2,w176,w268,w124,w46,w138],[w0,w2,w418,w4,w124,w46,w138],[w2,w4,w177,w46,w138,w419],[w420,w2,w4,w177,w46,w138],[w2,w204,w124,w177,w46,w138],[w2,w4,w124,w177,w46,w138,w282],[w156,w2,w4,w177,w46,w138,w183],[w2,w4,w177,w46,w138,w282],[w8,w2,w4,w177,w46,w138,w183],[w421,w2,w4,w177,w46,w138,w183],[w402,w0,w2,w4,w46,w138,w183]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 251 [13025762533999135611,16202578933571699895,17356621115066093040,13890443443961933304,3310377376458439456,18095317598889246721,14988209163187654065,9155402848706277584,13122109133857435274,10889130700081103340,1045700287710868198,13599946974508593794,16752034285684972475,13526708896421457392,16985065270982195131,13527140252068005568,12611417847118476475,1966973994753820259,13237400143040039846,1753478721380947892,4288465800940714766,1289749250169378939,12442522119371349414,9605014572556411377,9177232922635448651,2169631886901367995,12775475517238587626,16234084766615646484,16072772351368754625,108]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w197,w0,w2,w4,w177,w46,w183],[w195,w0,w2,w4,w177,w46,w133],[w139,w2,w4,w124,w177,w46,w138],[w185,w2,w4,w124,w177,w46,w133],[w185,w240,w2,w4,w124,w177,w46],[w185,w2,w4,w177,w46,w138,w183],[w2,w4,w177,w137,w46,w138,w183],[w2,w4,w124,w177,w46,w133,w183],[w240,w2,w4,w124,w177,w46,w183],[w2,w4,w124,w177,w46,w138,w319],[w236,w2,w4,w124,w177,w46,w138],[w2,w194,w4,w124,w177,w46,w138],[w2,w4,w124,w177,w422,w46,w183],[w197,w2,w4,w124,w177,w46,w183],[w14,w2,w4,w177,w46,w138,w183],[w402,w2,w4,w177,w46,w138,w183],[w2,w194,w4,w177,w46,w138,w183],[w2,w4,w272,w177,w46,w138,w183],[w2,w4,w272,w177,w138,w183],[w2,w4,w279,w177,w46,w183],[w280,w2,w4,w177,w46,w183],[w2,w4,w326,w177,w46,w138,w183],[w2,w4,w177,w422,w46,w183],[w197,w2,w4,w177,w46,w183]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 190 [1043546949779840331,15330475313977170044,872796163943562430,8884736801173634285,14467318250601151308,16126177701802062038,17559958107608931346,12767138380643036941,5428180905460333325,17356693311787390315,1929710843311344333,13514478807861085361,11212691468373961851,12402485769728117579,3349460392508226427,3312325039215246252,8897855346573016049,8897895345604098988,8901500644234079404,14391179855453993669,13679597095586608581,6320725982084316631,15068443001376931285,1981]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w2,w4,w275,w177,w46,w138],[w2,w4,w177,w46,w138,w183],[w195,w14,w2,w4,w177,w46,w138],[w195,w2,w4,w177,w46,w133],[w195,w240,w2,w4,w177,w46],[w2,w196,w4,w124,w177,w46,w138],[w2,w284,w124,w177,w46,w138],[w187,w2,w4,w124,w177,w46,w133],[w280,w187,w2,w4,w124,w46],[w197,w187,w2,w4,w124,w177,w46],[w2,w4,w124,w177,w46,w138,w423],[w2,w4,w124,w272,w46,w138,w205],[w197,w2,w4,w124,w272,w177,w138],[w2,w4,w124,w272,w318,w138],[w2,w4,w124,w272,w177,w138,w133],[w2,w4,w124,w272,w138,w205],[w2,w4,w124,w177,w179,w46,w138],[w4,w124,w177,w179,w46,w138],[w2,w4,w124,w279,w177,w46,w133],[w278,w2,w124,w177,w46,w138],[w273,w2,w4,w124,w177,w46,w138],[w2,w4,w124,w279,w46,w205],[w197,w2,w4,w124,w279,w177,w46],[w2,w4,w124,w177,w424,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 252 [13022638466110827643,16480171546585516468,13382366805313525680,10220832594765068217,941865822588786107,13236117646241201165,971505462638862551,8969778329393265629,14631767537203694460,12746813929733282993,13597687684106860467,5408395589249185751,5425497709035154299,1046722651730787797,15072968834647830859,12949682586488781003,9830367856674916487,12430817740538563451,9693911215058304184,9779649378556295096,14397077113141705295,12959028435763251127,12819420252835460279,2512950848032062644,3312323559338159607,982398211303559058,15265733496317616863,5425566112584020915,1547966459227618107,14684948622227673823,13279857522010463131,13311438840257257095,11]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w2,w4,w124,w177,w424,w138],[w280,w2,w4,w124,w177,w46,w133],[w280,w197,w2,w4,w124,w177,w46],[w2,w425,w124,w177,w46,w138],[w2,w4,w124,w426,w177,w46,w138],[w2,w4,w124,w426,w177,w138],[w427,w2,w124,w177,w46,w138],[w2,w353,w4,w124,w177,w46,w138],[w0,w2,w204,w124,w46,w138,w183],[w156,w428,w2,w4,w124,w46,w138],[w2,w182,w124,w281,w46,w138],[w429,w156,w2,w124,w46,w138],[w156,w2,w182,w124,w46,w138,w183],[w2,w204,w124,w46,w138,w282],[w156,w2,w204,w124,w46,w138,w183],[w156,w2,w4,w124,w46,w282,w183],[w2,w145,w4,w46,w138,w282],[w185,w2,w4,w124,w46,w138,w282],[w185,w2,w4,w46,w138,w282],[w187,w2,w4,w124,w46,w282],[w430,w156,w2,w124,w46,w138],[w156,w2,w4,w124,w281,w46,w183],[w181,w156,w2,w4,w124,w138],[w156,w2,w4,w143,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 332 [12948102407890463928,16770024608625716151,2512862910485084080,13236611161842745628,11221769091385331332,8871734453918525083,16557409038954403963,12747355958614143920,2170655819881547108,16269848193686830411,5408437950533545635,12760030898359087231,10590878758139518740,11982854150478980778,5430402608409692958,11664820790200573055,17635853007443912218,16120618241613712353,17450873188046208802,16092686702518946781,2148779907242516464,2765724407100238589,15327637055826156194,18045674243931644895,14178662299832352166,2137633818408890068,5443838894927912354,2129230978849270603,10590878896335186717,11357346516624064746,1167240768113114982,16297957565025465953,12748032602157854945,922408674058776052,15915704448941018380,16072502773749734608,14838531796843229490,107471327]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w156,w14,w2,w145,w46,w138],[w156,w2,w145,w4,w46,w138,w133],[w156,w2,w145,w4,w46,w133],[w156,w240,w2,w145,w4,w46],[w139,w156,w2,w4,w124,w46,w138],[w156,w185,w2,w4,w137,w46,w138],[w156,w185,w2,w4,w124,w46,w133],[w156,w185,w240,w2,w4,w124,w46],[w156,w185,w2,w4,w46,w138,w183],[w156,w2,w209,w4,w46,w138],[w139,w156,w185,w2,w4,w46,w138],[w139,w156,w2,w4,w46,w138],[w300,w156,w185,w2,w4,w46,w138],[w156,w185,w2,w4,w46,w138,w133],[w156,w185,w2,w4,w46,w133],[w156,w185,w240,w2,w4,w46],[w156,w2,w4,w137,w46,w138,w183],[w156,w2,w4,w124,w46,w133,w183],[w156,w240,w2,w4,w124,w46,w183],[w156,w2,w4,w124,w46,w138,w319],[w156,w236,w2,w4,w124,w46,w138],[w156,w2,w194,w4,w124,w46,w138],[w156,w2,w4,w124,w422,w46,w183],[w197,w156,w2,w4,w124,w46,w183]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 320 [16097724401011302602,18219270567144894448,6976976183939108199,3687868870692042694,11831764808670977293,868294760861601229,15051261070604570061,17081340903359901916,134917970625355533,13889619949041865168,15051260653753979344,917345694905135326,13891002051952259807,8299554493562803908,3312046535847757325,1084787925149998947,14181150089330584588,14807638095229772276,4442506160360443060,5543347362024213741,17637449462642461781,13889319644898823709,886245052274234564,12740917287344147693,15042250198560331739,3665909262026909438,17834198582131109370,1030353774110570005,17144478804575919884,14064168661330763037,15902457463284379126,10605397606022562030,15477940430442782701,16055843870877998800,16059610733039791614,13893286893416669390,15120497858732682960,14469747641225957854,14173183029669015030,6104540698385448118,15471190505761751775,7808185564255689648,6107227498774348511,13072677828351065953,79549780]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w156,w2,w196,w4,w124,w46,w138],[w156,w2,w284,w124,w46,w138],[w156,w187,w2,w4,w137,w46,w138],[w156,w187,w2,w4,w124,w46,w133],[w197,w156,w187,w2,w4,w124,w46],[w427,w156,w2,w124,w46,w138],[w431,w286,w0,w2,w124,w46,w138],[w286,w0,w2,w124,w46,w138,w133],[w286,w0,w2,w124,w46,w133],[w240,w286,w0,w2,w124,w46],[w286,w0,w2,w46,w138,w183],[w197,w286,w0,w2,w124,w46,w138],[w0,w2,w405,w4,w46,w138,w183],[w197,w432,w0,w2,w4,w46,w183],[w2,w4,w287,w124,w46,w138,w133],[w2,w4,w287,w124,w46,w133],[w240,w2,w4,w287,w124,w46],[w2,w4,w287,w46,w138,w183],[w197,w2,w4,w287,w124,w46,w138],[w0,w2,w4,w143,w46,w138,w183],[w14,w0,w2,w145,w46,w138,w183],[w0,w2,w145,w4,w422,w46,w183],[w197,w0,w2,w145,w4,w46,w183],[w2,w145,w4,w124,w46,w433,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 192 [15474873359283707788,8867107541259502768,14249901425255467851,3312616091479751269,8371618624154987588,6287834102589319949,10677465565873324767,11357421283414753514,13166753738251733579,15905205551233481916,12744268543068462263,3313730923169504444,14662449125715078580,14684967884099910523,1033721658281270171,15545498700571559416,13248669624283749559,8920301538248809660,14658107154313800907,8897929219132731339,14662731293516528587,11212691468899281934,1033725027363200635,8021183314797623032,1672905655]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w427,w0,w2,w145,w124,w46,w138],[w190,w2,w4,w124,w46,w138,w133],[w190,w2,w4,w124,w46,w133],[w240,w190,w2,w4,w124,w46],[w197,w190,w2,w4,w124,w46,w138],[w185,w434,w2,w4,w124,w46,w138],[w185,w435,w2,w4,w124,w46,w138],[w185,w0,w2,w284,w124,w46,w138],[w185,w0,w2,w4,w124,w436,w138],[w185,w387,w2,w4,w124,w46,w138],[w185,w0,w2,w194,w124,w46,w138],[w185,w0,w2,w4,w124,w437,w138],[w0,w2,w209,w4,w46,w138,w183],[w139,w0,w2,w4,w46,w138,w183],[w185,w0,w2,w194,w46,w138,w183],[w185,w0,w2,w4,w422,w46,w183],[w197,w185,w0,w2,w4,w46,w183],[w195,w139,w0,w2,w4,w46,w138],[w195,w185,w0,w2,w4,w46,w133],[w195,w185,w240,w0,w2,w4,w46],[w185,w296,w2,w4,w124,w46,w138],[w185,w2,w4,w124,w46,w433,w138],[w427,w185,w0,w2,w124,w46,w138],[w2,w4,w124,w290,w46,w133]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 170 [13046834092412261087,1526148354704978118,14658142339320700731,13483633311860132878,12745041584891755708,16126206629353748441,14662449126244742226,14684844255898987550,6659465663047381215,2098742402266281496,13512520325406608187,4300119772040655289,7890202869925764904,15330928239746718648,5971752696711012435,2236536118910673397,3314322027213229776,4280812312133836645,442395890800074016,17055369131865581002,7839373642392604145,104513588616960]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w291,w0,w2,w4,w124,w46,w138],[w0,w2,w128,w4,w293,w124,w138],[w14,w0,w4,w124,w292,w46,w138],[w14,w0,w4,w293,w124,w46,w133],[w191,w14,w0,w2,w124,w46,w138],[w0,w4,w124,w292,w46,w133],[w291,w0,w4,w124,w292,w46,w138],[w265,w0,w4,w124,w292,w46,w138],[w191,w0,w2,w4,w124,w46,w133],[w191,w0,w2,w124,w46,w133],[w0,w2,w4,w293,w124,w180,w133],[w291,w191,w0,w2,w124,w46,w138],[w358,w191,w0,w2,w124,w46,w138],[w438,w0,w2,w124,w46,w138,w183],[w438,w0,w2,w124,w46,w138],[w2,w4,w439,w124,w46,w138,w183],[w289,w2,w4,w124,w46,w138,w183],[w192,w0,w2,w4,w124,w138,w183],[w2,w194,w4,w439,w124,w46,w138],[w2,w4,w439,w124,w46,w138],[w289,w2,w194,w4,w124,w46,w138],[w0,w2,w4,w440,w124,w46,w138],[w294,w0,w2,w4,w124,w46,w138],[w14,w0,w2,w194,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 164 [14399354288955848984,3889512349603016177,17996467105665249804,8001906613580240173,18063669946912943608,3312895294198693930,12740924275007598517,936937475684752572,13051384638420098830,8019869583642576055,12824122720992842232,1012661183354436383,1008615959789367519,15840617780800053135,5438997027513097996,14174997109306220444,8867090255849424068,17403799783116943848,216699873416664365,8869477088503096031,4268043330545077307,17636351756541931752,10384730695885991965,16099431265969791711,25442]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w0,w2,w194,w4,w124,w46,w133],[w240,w0,w2,w194,w4,w124,w46],[w0,w2,w194,w4,w124,w441,w138],[w192,w0,w2,w194,w4,w124,w138],[w0,w2,w353,w4,w124,w46,w183],[w197,w113,w0,w2,w4,w124,w183],[w362,w2,w4,w124,w46,w133],[w240,w362,w2,w4,w124,w46],[w295,w0,w2,w4,w124,w46,w138],[w0,w2,w363,w4,w124,w46,w133],[w240,w0,w2,w363,w4,w124,w46],[w195,w0,w2,w196,w4,w46],[w195,w187,w14,w0,w2,w4,w46],[w296,w2,w4,w124,w137,w46,w138],[w296,w2,w4,w124,w46,w133],[w2,w4,w228,w124,w46,w138],[w299,w0,w2,w4,w124,w46,w138],[w14,w0,w2,w284,w124,w46,w138],[w0,w2,w284,w4,w124,w46,w133],[w2,w284,w228,w124,w46,w138],[w298,w2,w284,w124,w46,w138],[w299,w0,w2,w284,w124,w46,w138],[w0,w2,w284,w124,w137,w46,w138],[w300,w0,w2,w284,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 205 [2751130611310619851,504930291597664991,5056968692387148155,14628237317605228651,14631489077053688846,7740504459382057931,921966320352459723,16090245570790911179,16117171365029922402,972810465345328738,50097183512002622,11537651327524069133,3312033277126303628,17057773775913503878,3312345766050967744,16077300921948425110,9378780084449442402,9778128130888645549,13238474599756414734,6646765463174877575,14325025093223051339,14684932562024790709,14252594156662508363,16124626032844137397,13238248317948247394,12635990373641877428,5451145949305763275,13470674265167330078,16090246309188513628,96587890]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w0,w2,w176,w284,w124,w46,w138],[w442,w2,w4,w124,w46,w138],[w2,w4,w124,w443,w46,w138],[w288,w2,w4,w124,w46,w138],[w2,w4,w352,w124,w46,w138],[w2,w4,w444,w16,w46,w382],[w445,w2,w4,w16,w46,w382],[w303,w0,w4,w16,w262,w46,w138],[w0,w446,w4,w16,w46,w447,w138],[w0,w4,w16,w262,w174,w46,w138],[w263,w0,w4,w16,w46,w447,w138],[w448,w263,w0,w4,w16,w46,w138],[w4,w17,w16,w449,w262,w46,w138],[w18,w4,w16,w449,w262,w46,w138],[w0,w450,w16,w262,w46,w138],[w265,w4,w17,w16,w262,w46,w138],[w265,w18,w4,w16,w262,w46,w138],[w358,w304,w2,w16,w46,w138],[w264,w304,w2,w16,w46,w207,w138],[w264,w130,w304,w2,w16,w46,w138],[w264,w304,w2,w16,w46,w133],[w263,w305,w2,w16,w46,w138],[w264,w305,w2,w16,w46,w207,w138],[w264,w130,w305,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 189 [10066149672593869691,13524844174306819003,1252319993349321915,9777732062256017851,12862859439159345794,12890351321117225452,17874289538801383559,14609545353157424941,8872789587466560041,394943098151481578,16109926116286598539,8363711548530145794,1120142391329808267,4355295251864296946,11253701007725849645,1052731379197738140,14712149418981694477,4369042235137699388,13146815708023016508,1107406931733122885,14755968447068712434,17637435224693723363,1005643862352295725,16097210264314461341,2162]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w264,w305,w2,w16,w46,w133],[w195,w358,w0,w2,w4,w46,w138],[w266,w0,w2,w451,w4,w16,w138],[w358,w266,w0,w2,w4,w16,w133],[w266,w0,w2,w4,w452,w16,w138],[w266,w0,w2,w453,w4,w16,w133],[w197,w2,w4,w17,w454,w46,w354],[w197,w18,w2,w4,w454,w46,w354],[w197,w199,w0,w2,w4,w46],[w2,w176,w227,w16,w46,w138],[w357,w455,w0,w2,w4,w16,w46],[w197,w456,w0,w2,w4,w16,w46],[w195,w197,w308,w2,w4,w17,w46],[w195,w197,w308,w18,w2,w4,w46],[w457,w2,w4,w16,w46,w138],[w347,w2,w4,w352,w16,w46,w138],[w197,w130,w2,w4,w352,w16,w138],[w197,w2,w4,w352,w16,w46,w133],[w458,w2,w4,w352,w16,w46,w138],[w0,w2,w353,w4,w16,w46,w459],[w197,w460,w2,w17,w16,w46,w138],[w197,w0,w260,w4,w454,w16,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 345) (nx := stop_x_5) (decHints stop_P 87 [13483571156752666436,4815123017153955012,752909928128057179,13199470033224643760,8277500863686931167,14034842340896847034,15272240957772164290,18426970521703038054,16090190686169784064,16999764399842774642,11259776190166143460,13670148064205391887,248]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7))) ++ (((stop_d_6_8 ++ stop_d_6_9) ++ (stop_d_6_10 ++ stop_d_6_11)) ++ ((stop_d_6_12 ++ stop_d_6_13) ++ (stop_d_6_14 ++ (stop_d_6_15 ++ stop_d_6_16))))) ++ ((((stop_d_6_17 ++ stop_d_6_18) ++ (stop_d_6_19 ++ stop_d_6_20)) ++ ((stop_d_6_21 ++ stop_d_6_22) ++ (stop_d_6_23 ++ stop_d_6_24))) ++ (((stop_d_6_25 ++ stop_d_6_26) ++ (stop_d_6_27 ++ stop_d_6_28)) ++ ((stop_d_6_29 ++ stop_d_6_30) ++ (stop_d_6_31 ++ (stop_d_6_32 ++ stop_d_6_33))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_8 stop_l_6_9) (LevelN_append stop_l_6_10 stop_l_6_11)) (LevelN_append (LevelN_append stop_l_6_12 stop_l_6_13) (LevelN_append stop_l_6_14 (LevelN_append stop_l_6_15 stop_l_6_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_17 stop_l_6_18) (LevelN_append stop_l_6_19 stop_l_6_20)) (LevelN_append (LevelN_append stop_l_6_21 stop_l_6_22) (LevelN_append stop_l_6_23 stop_l_6_24))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_25 stop_l_6_26) (LevelN_append stop_l_6_27 stop_l_6_28)) (LevelN_append (LevelN_append stop_l_6_29 stop_l_6_30) (LevelN_append stop_l_6_31 (LevelN_append stop_l_6_32 stop_l_6_33))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 814 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w2,w4,w461,w46,w138],[w462,w0,w2,w4,w46,w138],[w74,w0,w2,w4,w124,w138],[w170,w0,w2,w16,w46,w311],[w0,w2,w4,w124,w46,w138,w311],[w9,w2,w4,w124,w46,w138,w208],[w170,w9,w0,w2,w124,w46,w138],[w185,w9,w0,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 332 [7933568900628815531,11172879476749677536,16144871667434447134,1291320217355099669,1434046705290877918,2000127768521513758,1274766714182963426,1419162808400470299,13961752747572280110,13961658855390824129,3053224197568446918,12419884497950192187,7184340646224409419,12915957837576319926,7726802963460316734,12759737188086408118,1298074772877024787,4259467487203957762,267599899702730559,5427881106437013563,1261512647751340433,1014348822493633339,16270396300129972283,12948336160009286577,13873250944756356020,16282145637617412229,14535944653492856266,12836308539372448181,13851848373947096227,815350866364196517,7650703238298121141,7306619486842176214,15136426484043561742,2975394]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w2,w4,w124,w463,w46,w138],[w9,w2,w4,w124,w177,w46,w138],[w185,w9,w0,w2,w124,w46,w138],[w9,w0,w2,w4,w124,w46,w138,w183],[w312,w0,w2,w94,w16,w46,w138],[w312,w0,w2,w4,w124,w46,w138],[w10,w2,w94,w16,w46,w138,w208],[w10,w2,w4,w124,w46,w138,w208],[w10,w0,w2,w145,w16,w46,w138],[w10,w0,w2,w120,w124,w46,w138],[w357,w10,w0,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 445 [4274512092065751355,7790220287275245861,11185549615797414684,1568297298800909115,10456158408346966961,13909002068130773774,6129851245894159121,1418881526377268145,1308781339839017275,4299913018236847030,12143047671314826161,16348616217514405181,11795976717673499808,16058344192768997983,14318452074680088174,18171764692856421141,11203955264097219076,1025054460032903515,14394281502772028315,17907361652256519095,9355449267923954624,12747553221855058053,4284033669597661827,3142167320460506730,12941971150839943859,8970093129258232638,2716275000585960251,2069627793246368698,133561435934067329,14627735742500604584,8867090028358754078,13124071540412809768,12948664951994278579,15880732313166984114,12448748036984803292,3534792550833597798,7170682240639711286,16999859256487033779,12085334539987248802,14029481106562879019,13592394364697234893,18061881926483878442,11176736]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w170,w10,w0,w2,w124,w46,w138],[w361,w0,w2,w4,w124,w46,w138],[w10,w2,w4,w124,w177,w46,w138],[w10,w0,w2,w145,w124,w46,w138],[w10,w0,w2,w4,w124,w46,w138,w183],[w357,w197,w10,w0,w2,w16,w46,w138],[w464,w0,w2,w4,w124,w138],[w0,w2,w4,w124,w46,w138,w465],[w197,w0,w2,w4,w16,w46,w465],[w123,w2,w4,w124,w46,w138,w208],[w170,w123,w0,w2,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 445 [13596833128686555259,13970830861196249804,7721046059245009824,12083271851581758050,9828678583993217254,1974893903593843532,16719748863819779736,2219044162556036016,12746231937771477932,5844749600714897543,9606884450232732328,17058098837530426648,7397200337108056769,16752119063273737787,7038029026839111600,11649711898150481066,13599382094754524257,13929367987311028476,15472034385769985642,5709846284265227907,10069101586310490914,2387999733752902058,1015700345089799505,2184787538693133285,8879756389663456971,1153226431515860566,14653780808865684240,12683847072062606000,13044985360302483491,11036948342813868722,3316256468243196715,13218075994625261852,799415425620621717,580427850789359800,470084873580628798,8910292397537643392,5335824076068248746,4262571541615879291,16097635589907417018,84799568]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w123,w2,w4,w177,w46,w138],[w466,w2,w4,w16,w467,w46],[w2,w4,w468,w467,w46,w138],[w322,w2,w4,w16,w272,w138],[w0,w2,w469,w4,w16,w46,w138],[w0,w2,w470,w4,w124,w46,w138],[w0,w2,w94,w4,w16,w272,w138],[w0,w2,w4,w339,w467,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 382 [4994824385864238053,4908380300635648229,12962518689612096556,4746995098361677792,1351608417896012574,11173882703820784321,2175767176168911115,14246786774988468709,5405162013996799686,13524562273360732851,13020165688499351835,13481186497181455797,12778134883981308347,16193743257173954795,11212604400877681472,14153736572026927980,11198682726053659334,16265784399490345396,12978893932817464128,7415657459386522450,14703826840668896492,14383260646024897947,3154325945487948747,7150370846352483685,1953160269417659315,64755284822798645,1953155302467789598,13119189883073370880,11212649215781613755,12356939948121241873,1016518364345703292,13740973608702425706,1124751585512770057,6997675048706883254,1420355790395101873,2745818145240063195,16076473073464140070,7620540380027965744,1643]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w2,w4,w16,w471,w46,w138],[w472,w0,w2,w4,w16,w272,w138],[w2,w4,w124,w177,w467,w46,w138],[w156,w2,w4,w124,w467,w46,w138],[w0,w2,w4,w124,w272,w46,w138],[w0,w2,w4,w124,w272,w138],[w2,w4,w16,w272,w177,w46,w138],[w473,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 392 [5958591727212802459,9001598025186522411,16977421668266704108,1349157467758115249,16942174225097803278,1228931918038026011,1950510652577328059,11169415300677132558,8942373808913652145,1278067831838841724,11173091513947884486,6319595241544595077,1733419370292531889,12400691032213914043,5827483193321424824,7805102221714329110,7156473570593785197,1519203351147559779,5417296821147620533,1927851440114191291,1928351330987694350,11719115795365538560,122072191338546705,1264035115336379230,12432495600891665096,13970340502420630673,7692828528087964522,12818027254573121026,16839155723626865344,12731923930582635586,1461571704620625024,845287912305331723,3125745229566764043,7609901311445494827,13744627285755566875,17431665853957517753,14396239745679840525,7398220022479231847,188]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w2,w4,w16,w272,w177,w138],[w0,w2,w315,w124,w46,w138],[w75,w2,w4,w474,w46,w138],[w466,w75,w2,w4,w16,w46],[w0,w2,w4,w124,w475,w46,w138],[w75,w2,w4,w124,w177,w46,w138],[w75,w2,w4,w177,w46,w138],[w472,w476,w0,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 345 [801126762380009115,11208255213119220782,13523328798966025006,13524507473868458936,1291038530839715392,12339307593367478689,3321024985126600862,1319015792919657990,1259622640214823186,1217525907573027524,1289660356074714142,5036510595423777822,4678312215097750545,12996052928413938747,16190745985690983189,10140340213400671664,9084297265662774062,10440911089634552747,6197774079030845781,1945588140343372330,17559847972036010078,9300185101616484816,3227769977726664929,7018952076328618885,16250209790714018619,1217412370031278977,1351889892899284030,2166759946088891422,6982157351665054692,3865873845629006747,3899725167787224003,3314385401166259]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w476,w0,w2,w4,w124,w46,w138],[w286,w0,w2,w16,w46,w138],[w0,w477,w2,w4,w124,w46,w138],[w0,w477,w2,w4,w124,w138],[w2,w4,w16,w46,w478,w208],[w170,w0,w2,w16,w46,w478],[w0,w2,w4,w124,w46,w138,w478],[w197,w0,w2,w4,w16,w46,w478]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 367 [13171535960919358386,11221759596279257787,13478063879325727502,12951151540390575030,13144430841145976523,5974503058867731284,2164892498696136069,16339592759690179045,6076907192504730689,1536116395569439758,13455549293373627925,12686167023975490091,7321461476538649524,5410148386463245841,1995581837645953297,5456977250907526843,5887712911058922417,6254574972785374491,16531707953123478302,11172960863366356577,1030115134854520862,801150255685967371,2180270034319224862,8962977381873622539,14464375298826484875,16149431850118695099,5748791906286968387,6177638947326701598,12817274286552125115,28829932468242113,208588362635176710,18161622363139570539,14165396779905629435,4953906540558172171,331374597715495819]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w316,w2,w4,w124,w46,w138,w208],[w333,w316,w2,w4,w124,w46,w138],[w316,w0,w2,w124,w46,w138,w237],[w170,w316,w0,w2,w124,w46,w138],[w316,w0,w2,w4,w46,w138,w183],[w197,w316,w0,w2,w4,w124,w46,w138],[w316,w0,w2,w4,w346,w46,w138],[w195,w197,w316,w0,w2,w4,w46,w138],[w0,w2,w4,w124,w46,w138,w317],[w197,w0,w2,w4,w16,w46,w317],[w84,w2,w4,w124,w46,w138,w208],[w84,w2,w4,w124,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 453 [12878108571393035448,13480595003510821556,122125415277939531,12683973150818107824,8869276587159931781,13167236368393748497,1996186634968705819,7184995255653097659,16577229314905547579,15052775650071289344,8884277683185462791,1010596718939163515,3617713741757106956,433670158527129530,4469370402240585835,5765932094795240779,17308177978320898830,12707957160963414914,12804217727706511761,13514094898948311738,12370187214060716062,12804261622612780595,1878493949366644485,652481747718379583,12811246573661032523,13486638535971049930,12745550953874633905,13096382714185094324,8265306759147667906,12779909134804763319,6565153236429017317,13927229771462939041,78813105478552337,11736874432938967371,13021790789880751633,1015871235284880148,5410576958177980780,13171654842993704976,14676328581277988828,13264805114680167243,1030027673661523132,15201951442492621750,236238008]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w170,w84,w0,w2,w124,w46,w138],[w170,w84,w0,w2,w124,w138],[w84,w2,w4,w16,w177,w46,w138],[w84,w2,w4,w124,w177,w46,w138],[w84,w0,w2,w4,w124,w46,w138,w183],[w197,w84,w0,w2,w4,w124,w138],[w84,w2,w4,w124,w177,w138],[w84,w0,w2,w4,w124,w138,w183],[w84,w0,w2,w4,w16,w382]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 430 [2790726238709659322,767775818698508830,12854023839009213003,11868789087606033316,5432667485302909515,13314532511942331165,13135675332052301254,7257070338775075684,7256625311598818891,7256625334104379211,12959323848099842891,1851431426678592996,2179989271818124117,1851887350123867147,12988692219682294596,1279319440188551856,5828128874303828427,2025629276477201089,1883238684453245387,12440052381483530849,1492581243908362668,13420580770503727951,13518605755234326196,15793589260223778841,16810736447192705566,13668443620933221809,14192172923794813485,7183588171837784395,1490989085816965825,14752328602279660363,6902800843960978618,9404561298521636030,1015074580040403750,8922466814050217035,1010130904925124780,12958192443854205259,15201539979227088052,13021401500834337969,13020991485420229885,14174149902905684948,2386585708325364922,1436000535655276830,3038287760389444066,1985322]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w84,w0,w2,w4,w243,w138],[w84,w479,w2,w4,w16,w46,w138],[w197,w84,w479,w2,w4,w16,w138],[w2,w4,w474,w46,w138,w208],[w466,w2,w4,w16,w46,w208],[w333,w2,w4,w474,w46,w138],[w0,w2,w474,w46,w138,w237],[w466,w0,w2,w16,w46,w237],[w170,w0,w2,w474,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 312 [1156881816941867241,13898423053179366928,11721160849158254106,818281065385468578,12988575619865090923,10426590368831320768,795804599205415179,5430087068572456027,12991075319669873499,4810146501040708420,1851516137558131396,9300076364786715057,5623621855061155392,824364220964290740,3175367721813128974,16193168659104407051,16192743087272979329,805653050281836099,14666021100230224910,4747246491634909665,4774868816907796766,2171271315277627874,4615662050593766468,2514271236260553246,2443138898461058174,14685050687933646078,3153130843274460103,14115444576813966350,2179955695757542327,10171461871476859]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w170,w466,w0,w2,w16,w46],[w2,w4,w474,w177,w46,w138],[w2,w480,w16,w46,w138,w208],[w481,w0,w2,w16,w46,w138],[w2,w4,w468,w46,w138,w208],[w170,w0,w2,w468,w46,w138],[w322,w2,w4,w124,w138,w208],[w321,w0,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 352 [13243893417666341700,3154969123503983560,12990552741124130994,2866461739074208294,16841126909310382274,4912320174734646865,2513203091903407148,3337366695803818395,16432306695757448536,1255779424665411121,1144844884832377628,13683541761058059440,10055215316510912738,16396236851106974541,874346263479635999,16552054789438643803,7835062054073555746,5646224597953810797,16550934312354058211,4085663037277977523,10044869184066374926,5588462147719602827,12818846262268048598,13917726135623754244,4258451669997701910,14636218391242638518,13599407118879345846,14751695287206327988,9404560881808194922,16234152323774827302,5587712925750248240,3714215296086271627,4307099016555836395,12736783192142794014,5414000712809230821,578734543713462]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w170,w322,w0,w2,w124,w138],[w322,w2,w4,w16,w177,w138],[w0,w2,w4,w124,w482,w138],[w322,w2,w4,w124,w177,w138],[w322,w0,w2,w4,w124,w138,w183],[w2,w4,w16,w46,w483,w208],[w484,w0,w2,w4,w124,w46,w138],[w129,w2,w4,w124,w46,w138,w208],[w170,w129,w0,w2,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 434 [12847445258978899122,13164237998032374628,2644939052987887814,12847406019083551244,5435333801075428196,4399044920466519627,13482564721849420556,1998386279525104561,16839491220748876731,3367318414681041841,4486676717022088091,9359062688198827531,9345406899732973585,17129576527886293784,2572162465860887485,8897788014759721787,13458476084791208011,16915776027508199667,14645085231027145488,2291148623841119148,13382073126289194161,16353647589249680003,13459793910684126742,13899437121743848628,9893083998342287604,5454979296428020921,14467836555171692830,15765076680360900282,12856408957764547763,9361214175628932276,9358674519314784542,4891223703402176798,825531686356650782,12837699358735566606,9331762655563291475,12948354476699541889,36452665219188659,9335963680581660897,12948888841417963785,12745637219352543783,873177960876063399,13404032910038378426,13437380275881016071,947]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w129,w2,w4,w124,w177,w46,w138],[w129,w0,w2,w4,w124,w46,w138,w183],[w195,w129,w0,w2,w4,w124,w46,w138],[w0,w323,w4,w124,w46,w138],[w197,w0,w323,w4,w16,w46],[w324,w0,w2,w124,w46,w138],[w0,w2,w4,w325,w46,w138],[w485,w0,w2,w4,w46,w138],[w0,w2,w4,w124,w326,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 296 [16507959917887887384,1736326845824598416,4268025042282015928,13299578830715359611,367178685536841815,16247715642810767365,16145412229321384355,14321946825580463810,7642047541871209489,12689701890223694186,2162829798552575557,1565640461392392423,16149376399501368836,1288047214762925585,12008498494437384609,16247003804472847894,135420714456727046,3321986498567209408,2165082104167010751,63529646072883818,7790677467702486398,1009298905811938332,2247203915655152097,7782239195172095278,2025682072028081180,16185943737877571232,1297109062070]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w0,w2,w4,w326,w46,w138],[w486,w2,w4,w124,w177,w46,w138],[w197,w0,w487,w2,w4,w16,w46],[w333,w2,w4,w124,w16,w46,w208],[w333,w2,w4,w124,w46,w208],[w333,w95,w2,w4,w46,w208],[w0,w2,w4,w339,w46,w138,w208],[w0,w2,w328,w4,w124,w46,w138],[w401,w2,w4,w124,w46,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 365 [4469508113785005025,2048043181205625964,5621021657098224097,2022399210932985883,1097489905009890959,1293371751313416477,2025637838895690069,12760862589880540059,13092271669459712795,12220359304858945397,2067398620231090625,14640076557415265323,447605458489559852,6560349767900160352,13898531214448398560,12811810532661186065,14666195516540105164,1010644955034643050,1432177755726514251,17055659669869960369,3319689616195853841,12770822820260331804,1419726157465637139,6997708838008527931,6031727429246741307,149060317082792221,4288468873079627835,5452517382276451946,6103421517003849019,4251697176520856506,12762102402290968719,93177088573520668,1036296435582432433,15482094604731]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w2,w4,w124,w177,w46,w138,w208],[w156,w2,w4,w124,w46,w138,w208],[w432,w2,w4,w124,w46,w138,w208],[w0,w2,w145,w4,w124,w46,w138,w208],[w185,w0,w2,w4,w124,w46,w138,w208],[w0,w2,w4,w124,w46,w138,w205],[w141,w0,w2,w4,w124,w46,w138],[w0,w2,w4,w124,w206,w46,w138],[w0,w2,w4,w124,w206,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 468 [11212779482761627851,4289744045044631611,285280959756732433,36111363739261176,9613927364483054472,17877072185140567816,1241605686144590192,21126085160801274,13963060870120538443,13504723305765708230,5626320508058484561,13297176123160628408,13238336278884382451,13596376649745565830,1049288033561719740,12306871769133842657,15120118808180381782,3407967398758220065,9868435980689248507,9491560019827432786,15201540461787338811,12747574568117037960,8867090462281481404,10500172788059505211,21204406141290779,13453574523145465931,1044957285153907892,12686923521855134491,2110813060666730740,5475678654455609419,17430256083855436558,2097916380127149875,2038806305066138427,1802759888562942369,2065763868189863440,3038256412335217835,1737071920381407514,10340568971128936728,17877121260859181851,9563698066645889510,14644522384092346385,5461679960735337341,13596756361685453771,2572878863477626036,12948100389172034379,77657070551282868]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w0,w2,w4,w16,w46,w382,w208],[w0,w2,w4,w243,w46,w138,w208],[w2,w145,w4,w16,w46,w138,w208],[w2,w4,w16,w46,w138,w488],[w142,w2,w4,w16,w46,w138],[w2,w120,w4,w124,w46,w138,w208],[w109,w2,w4,w16,w46,w138,w208],[w2,w94,w4,w124,w16,w46,w138,w208],[w2,w94,w4,w124,w46,w138,w208],[w95,w2,w94,w4,w46,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 451 [12759226204114653633,12766432888925916692,14821854011996506034,10715384293311556113,13919246641417261457,1259626572468526097,1009088891366465867,11532049370984591388,13020270837777695394,15188476793982128532,13419369188207809458,16191484887138268771,17448743429792445136,11197670763014077328,1027599452250171422,801150255686491659,2199648787659221771,12992334199626183140,13323264760443299248,8978886541316371890,5475458747796185567,1034521650285875147,7054248585288333446,12951428825648365935,1084811978304896988,4257749874081217337,9707618612419443553,2766332994625401782,4290589028807024130,12682467137515446331,12320717901085752227,13456539473819687799,2766252210796625875,10444692215917591458,4290693643873970688,10118335644435139387,484701987318337297,1419601051853685323,4268047620534674353,4252436063026319211,4291028487586953758,13404508099955968652,6995818320767367942,4281694245631454011,4411]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w2,w4,w339,w16,w46,w138,w208],[w2,w4,w339,w46,w138,w208],[w2,w4,w16,w46,w138,w489],[w2,w4,w16,w46,w490,w138],[w2,w328,w4,w124,w46,w138,w208],[w185,w2,w4,w124,w16,w46,w138,w208],[w185,w2,w4,w16,w46,w138,w208],[w2,w4,w124,w16,w46,w138,w205],[w2,w4,w16,w46,w138,w205]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 402 [10096009458454662188,7358383728197602411,6593199172247097634,4281580816747399947,3250538022790118251,2025512746717318172,2034251046105934699,12770830009803418987,4260655621331137459,12891184751129834043,1636690588096443315,13972451495222096187,2164839725804994834,2182479664679334376,1637316897226296075,16190972953060329601,4286437953120242500,7727714186724920188,12761683174417436251,16554869072453809593,1145520364098860209,13597419188535014064,12949177708737774516,64089687005115316,4321471789285441851,5421076365740559118,9252276003688561467,4261453150746783051,3183346689821097807,482926191543663405,13094211498937660214,17560332873436815539,4268117415830433156,4268164441912261421,14640299880226896685,11185704777458354379,4677106007036102715,9705512676749507451,16841346383766649614,12746361516440952449,12732208441655722464,4749164067656089264,812020887476636446]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w141,w2,w4,w124,w16,w46,w138],[w141,w2,w4,w16,w46,w138],[w2,w4,w124,w491,w46,w138,w208],[w2,w145,w4,w124,w46,w138,w208],[w185,w2,w4,w124,w46,w138,w208],[w2,w4,w492,w124,w46,w138,w208],[w2,w4,w124,w46,w138,w205],[w141,w2,w4,w124,w46,w138,w208],[w141,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 463 [1492019816814053410,15327078634748927947,15258001181625777151,9563028443131851967,7731356222946063800,13742099517853131960,12951426407567899365,17734608776126576828,8205377494854626251,12950303625773639088,8427556402837894072,9803997182390142136,9287469720283433931,2162021943463136059,1045258995493822648,14638702085047616480,17614105045441777661,7740283561651993995,2158561057655739568,1025692139252562791,16127917881395198754,16126169932748157407,13335156072522840177,12745254100245611443,5425859777186694838,18046450995704160076,3961214094333032221,3427065528782371643,15429158547714380018,2133564781890574833,10127552999662004765,2097897998159399787,93171414012214075,9706581801527364427,13316215821264271467,13167600332195018956,13298206967722325692,4268122973446324188,4268122975078398827,13165912531101005864,8893320067001153207,7740416085862148971,2106342447445150923,1490696636174696680,13021233327393518768,13020948523969197750,7748074705332254390,17574372541674600555,2644208141533443869,5425548147223849757,5410149939620643295,16126256444705873292,7749648352481428353,13165571882265316459,2157735082057014772,7718443984617062359,7723193335720647965,82924733680414]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w2,w4,w124,w206,w138,w208],[w493,w2,w4,w124,w138,w208],[w2,w381,w4,w16,w46,w138,w208],[w2,w4,w16,w46,w382,w208],[w2,w377,w4,w16,w46,w138,w208],[w2,w4,w243,w46,w138,w208],[w2,w353,w4,w16,w46,w138,w208],[w2,w4,w494,w46,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 411 [10145357391450553291,14657892748729469899,2111004629839596363,4272573797342321979,9707574122648390459,13271627651787672379,12948353680790145926,1218306865634538420,13316215821247492427,13598254847539067084,12813780926346343604,4288134603064194227,1014634520235926706,1357468960006785580,8313891457000801201,12851902111068946362,12842901315672695731,18166572847489858083,14969879132128788960,2163049192284475313,13473555880920312602,5425431267064132260,3103397044112005041,1264381183106665004,10063075726237237293,13448058769202262583,2022583227210476072,1283457516877889994,2052264901915705793,14562021789555948875,13393752000278765061,12817486383597729716,18170916208876655796,44064008868461612,8181649059614341117,3353892216994053059,10055318111230061346,4810146501040708522,1851516137558131396,9300076364786715057,5623621855061155392,180]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w2,w495,w16,w46,w138,w208],[w2,w4,w496,w46,w138,w208],[w0,w2,w4,w124,w335,w46,w138],[w333,w2,w4,w124,w177,w46,w138],[w333,w432,w2,w4,w124,w46,w138],[w333,w2,w4,w16,w46,w433],[w333,w197,w479,w2,w4,w16,w46],[w333,w197,w0,w2,w4,w454,w16,w46],[w333,w2,w4,w124,w497,w46,w138],[w333,w2,w4,w498,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 367 [14175013546285845116,13035025588047429911,2586677731301503928,13020945658737220443,13598826554996039653,13093566934617996468,1271062601886131638,1174073590169885499,2025465021708218497,12745603720932889025,13913788655580020999,14607339058535075354,11966805995350510257,10500063030213180174,14632688737033126329,12776960062675096497,12745686956001209879,1259616627287566777,8863117120748630459,8868640377726177403,7668124666661619729,842660289535933051,5022045867164597115,137835770303078446,12817559007886696734,1217166017839563232,6575260548750138180,8096135515917601553,7782501711464280416,7019910835408255931,3319680771235195665,16439304002472751547,14321946825580733458,1632169916097480385,26529076954129438]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w2,w334,w4,w16,w46,w138],[w333,w2,w145,w4,w16,w46,w138],[w333,w2,w120,w4,w124,w46,w138],[w499,w2,w4,w16,w46,w138],[w333,w2,w4,w339,w16,w46,w138],[w333,w2,w4,w339,w46,w138],[w2,w4,w124,w335,w16,w46,w138],[w2,w4,w335,w16,w46,w138],[w500,w2,w4,w124,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 362 [7812825867228164580,16951183074344564426,17779702134904603875,3261371271857224505,4259948822998508212,3255366763172454188,7646663549274613414,16313750973730656982,14323254438833865568,7665991965725409130,7182175093589434593,4894074359425277446,15123947644705170206,3328692417401770436,12982508139086700081,16267777846266749250,229702689815027810,1615497805520945079,16239448554615214654,12008336131249791425,7790684087891398678,13963324654162444767,7672914140997708490,8897788758302306582,1707351872871315380,2183056999912995771,16437031897373850476,12280114123134750387,6266671900007482897,12758946336586054417,14323371814358802759,13527515184314956726,6578434535383438870,13496086642281918945]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w333,w185,w2,w4,w16,w46,w138],[w333,w2,w4,w124,w335,w46,w138],[w2,w4,w124,w335,w46,w138],[w500,w2,w4,w124,w46,w138],[w333,w2,w4,w501,w124,w46,w138],[w333,w2,w145,w4,w124,w46,w138],[w333,w185,w2,w4,w124,w46,w138],[w333,w2,w4,w16,w46,w382],[w333,w2,w4,w243,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 391 [2748957972733547563,3255026371440348770,8072195869813769750,3251152728467438587,1880835315477960298,2048147368442952510,13479662269376109676,13869814717633509297,2024682431779380385,2022429233203846316,12267148617803655964,4440897890155178668,16623322446487272059,13237962663857407921,1302144892358080438,7790220663303008030,16220871208535354396,1633235057932093121,13165343027807823406,12778673332729812150,7646105136703147543,1590023732732604650,12806838450883599281,11646652912281196471,14487814635294166570,6421564262158245366,14602366223505058476,1496543192653180522,17359797485008235034,7397943885696953488,15018215090334785888,2279905970859977902,81385718573823590,16149376379575853342,16874444508079332881,6480927396238310914,2162257090427552993,3290115740138]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w333,w2,w353,w4,w16,w46,w138],[w147,w0,w2,w4,w16,w46,w138],[w212,w0,w2,w94,w16,w46,w138],[w472,w212,w0,w2,w16,w46,w138],[w212,w0,w2,w4,w124,w46,w138],[w212,w165,w2,w16,w46,w138],[w147,w212,w0,w2,w16,w46,w138],[w502,w212,w0,w2,w16,w46,w138],[w212,w0,w2,w124,w46,w138],[w147,w148,w0,w2,w4,w16,w46,w138],[w503,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 430 [13412356007620494379,44103334508872392,16893302263902349228,16193170441747736754,14766314154221054880,8225714335808337307,12230000772669664923,3971956840455707547,11203156494096255411,13034432393844071321,265967201775960889,13381243945534829488,2175436099289747065,11592330566187121708,11789151188924026683,4261454404586770075,13246136203293016312,1050387998639345674,1084869997053873723,12951420554881678220,13339085620644403164,16157573415568108091,12963645179203096115,796645528306400505,4747570159563781054,4159740842993317918,8970093157703093147,10063182983394769708,11203846032896670135,2159961699341941403,4183293865190112233,1009848321898431171,13234029383979103162,13446511683021023673,13599761723057734579,17560519265205663699,4468612867720735005,9714165232062740683,2160797499088602298,11370371580331805514,18215294357882191072,13380955044914699031,17040632443841519840,13743217299399482316,8981560531639761342,65595725429372]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w148,w0,w2,w94,w4,w16,w138],[w472,w148,w0,w2,w4,w16,w138],[w148,w0,w2,w4,w124,w46,w138],[w148,w0,w2,w4,w124,w138],[w147,w148,w0,w2,w4,w16,w138],[w503,w148,w0,w2,w4,w16,w138],[w504,w0,w2,w4,w16,w46,w138],[w505,w0,w2,w4,w339,w46,w138],[w0,w2,w4,w124,w150,w46,w138],[w505,w2,w4,w124,w177,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 444 [11204597151839001497,6560507755279215595,11212582058598643130,14535300485583870385,8699392830032908519,12758146982324833179,16145856643957790133,11284175185174805264,8940097235239803883,2025682572097067900,11033257999788550827,2067169833523147168,10479317442118140353,18210764550029676936,12689737045660285820,1919060663553043969,16076902751129018847,13248661826870218145,2166127928359394812,13382411364076861903,14246496066080454073,12683185183093409730,11212727421259790963,13382386612833988991,13308383987102235064,13382941931013850549,11284784203280134147,836310034417401499,13747176078415409422,1953253517735934393,13229621296431542645,11173849022796078617,2079373385281354161,17560573857750571804,1049643532024673548,1419163001410941243,2157231590433997249,6888812874231308091,5863500591117862273,13533205958154826936,2160797495447985658,873131872712782043,10384014328011562226,14667300525455814670,9609823678867913608,9707650720124762831,16108522745118623064,4290164340317822113,12891689703842085662,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w156,w505,w2,w4,w124,w46,w138],[w505,w0,w2,w145,w4,w124,w46,w138],[w185,w505,w0,w2,w4,w124,w46,w138],[w0,w2,w4,w506,w16,w46,w138],[w0,w2,w4,w506,w16,w138],[w0,w2,w4,w218,w124,w46,w138],[w170,w2,w120,w218,w16,w46,w138],[w507,w2,w120,w4,w16,w46,w138],[w2,w120,w4,w218,w16,w46,w138,w508],[w197,w2,w120,w4,w218,w16,w46,w138],[w170,w2,w218,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 392 [9286916059508831409,7685042852161735441,1534344241889299306,2169628748988631854,16071393356918972842,2732310527624937921,17636161470472489423,13339084375658168348,809429740781984975,6209145250311244588,14037372640275349003,13324915358730281678,815916978767413993,4486404007072646923,3317916172546743819,2174146371371196598,5310562128772350440,14667300276831701054,13057401197275146344,9995854170558269035,16587638901377518507,10996324114236331952,14683278204550742153,14679630645152992204,14395329819765881699,13550878747158920764,13577157598085789254,14681997251798328116,9812607820517640299,13550878721110285211,14296794431704642630,13138780844592880523,16145305400271853655,12890565182677089088,14464375323892607941,8898101046229743803,16446052889211821948,7473347513075109428,517243]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w2,w4,w506,w218,w16,w46,w138],[w2,w4,w506,w218,w16,w138],[w509,w2,w4,w218,w16,w46,w138],[w509,w2,w4,w218,w16,w138],[w507,w2,w4,w16,w46,w138],[w2,w4,w218,w124,w46,w138],[w95,w2,w4,w218,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 330 [11185169328671235628,13887487367919022259,12818382582672012634,12442465053493207776,801126293683716840,801248337975585838,12397070885522545454,5179335164799141899,1025054563868337163,1024657676566395322,12983363284201682266,797384198865926176,4821293239759846090,12397191715438341182,801248338124138507,3351291698004224030,12983326955757888667,1012023825596653120,3227823282591603500,13590606254555540732,8901003688216870043,9064458199197042616,8055722238546774219,2159402074064616628,7653114766969439884,11483164260532184742,12441383826782086506,6162428883781781432,13422972620829737439,4303255086281833355,10067718605548784568,12864671746439113912,9779540647989357499,10992203]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w2,w4,w218,w46,w138,w354],[w219,w2,w4,w218,w46,w138],[w2,w4,w218,w16,w46,w138,w508],[w197,w2,w4,w218,w16,w46,w138],[w2,w120,w4,w16,w46,w138,w510],[w170,w348,w2,w120,w16,w46,w138],[w197,w348,w2,w120,w4,w16,w46,w138],[w2,w4,w16,w46,w138,w510],[w170,w348,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 348 [13267114037132664523,13511894126184139707,9431720984911776691,6011839909759533535,7832979639450746451,14685145456101866699,14187724339520848351,8018371077342674027,4749646445132000324,11579892972646540452,9996684633598895290,16139808093199288900,795813061054349521,6393840140499623412,16086046372777642564,17862555454029317329,4945485084830157639,13310475754238563949,10020058053592550971,6582970388517545398,13167240938020649779,4013617885517233080,13503405446903154867,3694656181134669403,6587196990776727117,12747031218833895654,1081129218036098408,13527526835611809200,6627991723476872556,1636142241703256910,1649931227613150129,5561439983734836827,13143954342922882699,15442000888708376760,5412864533316555956,16552517928112254927,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w348,w2,w4,w124,w46,w138],[w95,w348,w2,w4,w46,w138],[w197,w348,w2,w4,w16,w46,w138],[w2,w4,w287,w16,w46,w138],[w0,w2,w4,w16,w46,w138,w314],[w170,w0,w2,w145,w16,w46,w138],[w95,w0,w2,w145,w4,w46,w138],[w0,w2,w145,w4,w46,w138,w354],[w197,w0,w2,w145,w4,w16,w46,w138],[w0,w2,w4,w16,w46,w138,w511]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 410 [7736643084424914145,5891208323059335393,13963060732716245278,8056845632291290705,1032990855949865301,1492346384012091067,16243477576971766542,2168138853167582385,6569367235673240038,11761833344334900059,2717272956120841141,6565153219390268850,13021227358606810017,2164857698483115445,796647594777559525,1033670582472534795,16191860260164869787,16433164816566520647,18116763102913695217,3169174093241723899,17076502983408942091,16990989560973192188,1033213189677640699,13602374351309944663,9204445111545190387,4837462813365483468,1142901286913193164,1079681344510676418,2370631926963099596,5859611398272012837,6534945943339819234,6246533524242571458,16597248193704300064,6220269697507419059,6238877615179323254,9202278298298050318,12732439635862677181,17076502983408902322,7403549361070728956,13164503414232560910,107435871]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w170,w222,w0,w2,w16,w46,w138],[w222,w0,w2,w4,w124,w46,w138],[w222,w0,w2,w4,w124,w138],[w219,w222,w0,w2,w4,w46,w138],[w222,w0,w2,w4,w16,w138,w508],[w197,w222,w0,w2,w4,w16,w46,w138],[w197,w222,w0,w2,w4,w16,w138],[w170,w0,w2,w16,w46,w512],[w0,w2,w4,w124,w46,w138,w512],[w197,w0,w2,w4,w16,w46,w512],[w0,w2,w4,w16,w513,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 443 [15122918478995392688,14757338364238437881,15883019270254510882,8050127634719706802,17430661175567126119,14605604690571884112,12804390267588946784,7302039378152394321,2453349255354656357,15122856811563191820,7118487115569689180,13066792525403065953,6224223597412817745,7491216957215827518,17348677064490795493,6874223930364780368,1104831409165624610,5886686634576201301,17717688039223748469,13093388046149053981,11664935974480167109,1084840709953228558,8463993296670315045,8463796610692790629,16275828025316461772,17821007674631323895,1127323837215482368,1125369911667785973,18197914758541632229,13312562101941435387,16149467016236894399,12690688482354421345,7498500411874500102,13162621726594523499,123479966269921482,678190996862802702,6455098681279365061,13310590665487349689,1139324874288119733,18129798263980210352,3126255377158681062,17035969695191885323,13165969421399583533,8135307929126112878,264222549]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w514,w2,w4,w16,w46,w138],[w0,w2,w4,w16,w515,w46,w138],[w170,w165,w2,w120,w16,w46,w138],[w165,w2,w120,w16,w46,w138],[w170,w253,w2,w120,w16,w46,w138],[w170,w0,w2,w120,w124,w46,w138],[w0,w2,w120,w4,w46,w138,w183],[w197,w0,w2,w120,w4,w124,w46,w138],[w0,w2,w120,w4,w346,w46,w138],[w195,w197,w0,w2,w120,w4,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 409 [12818665018525171211,16339592842689857504,4749522879383782465,11592017234247214398,3101620365436437699,17035970103863933707,14757428527310334860,5888088954239319035,4593591795566603038,5166670889445739699,4268436141545896776,7222422763636313148,14102953941860574132,13133548487214054599,13131280582206276531,9814379928079590339,12819719732568206539,13131200735654852076,16275875442173109171,12954524835945078411,7330652602314770483,8890636989393233083,12019038458109809635,13900036943594448454,11496530824017338211,12803742128139800061,14463548491721349889,10208146935401948613,893464057338118095,13168162303298216159,2158955619025087278,635817247679602637,5511092698023820046,17569090803937803084,16275746226519798737,6633327312006696974,15131739742795746380,6225470137265811691,147668369981043120,9685139141174921343,4515703857668830131,2191369617007385371,28969734778579712,9795367267400162075,488502684]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w0,w516,w2,w4,w124,w46,w138],[w516,w2,w4,w124,w46,w138],[w517,w2,w4,w124,w46,w138],[w97,w2,w4,w124,w177,w46,w138],[w156,w97,w2,w4,w124,w46,w138],[w0,w2,w4,w518,w46,w138],[w519,w0,w2,w4,w16,w46],[w519,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 337 [12937637468364806939,1061583887080831035,3626332444345179656,2164148651820823858,12682613395231551659,2899113282961650154,10068844508361204667,5480329547753370592,16263026460894848198,1013892730850074112,12684927883748971026,12961468447864786442,6365217453607092449,9316848677937119770,11226290227569511500,13498338493511131685,2387676463017723259,13525923467948178354,13066855354824635579,13496350959512304475,7812721393644845899,6103990842390099509,9082421589833550731,3189707567011864756,5921761020138639588,2606509149113147934,16192866230797984798,2442077989432204834,16190970754973249202,2180273058414861856,8480415144742882]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w2,w4,w16,w46,w138,w520],[w170,w99,w2,w16,w46,w138],[w2,w94,w4,w287,w16,w46,w138],[w185,w0,w2,w94,w16,w46,w138],[w434,w2,w94,w4,w16,w46,w138],[w0,w2,w411,w94,w16,w46,w138],[w0,w2,w4,w16,w46,w138,w521],[w0,w2,w4,w16,w46,w521],[w170,w109,w0,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 362 [2172647877339300579,4520456576670915419,5646312558886268595,13029726549658744802,2173187381032698088,12817821015993229283,2370501282369511909,1043880171267697694,3142158710566664634,14576385857512440757,2205615497433312075,4299744578388998586,12227538931004783675,12745854069016693772,7683671396089384638,2675789917431046866,3678239323383319566,16839221488039146427,1043880173398436707,14558371462241806778,13162836135457299211,16609524582733438825,12803980864650623776,7416279657323871950,15430119703097488076,12664045884915977762,5818864071785261854,6783842621672136204,6282049096910578427,16293642272172092967,14042820268735471187,16293552726663634512,3395134654983069271,17441329354137263931,13982793051511388685,2520652306730175533,28747882763299447]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w2,w94,w4,w522,w16,w46,w138],[w427,w0,w2,w94,w16,w46,w138],[w170,w0,w2,w16,w46,w523],[w356,w2,w94,w4,w16,w46,w138],[w0,w2,w94,w353,w16,w46,w138],[w0,w2,w94,w4,w355,w16,w46,w138],[w357,w0,w2,w94,w4,w16,w46,w354],[w357,w356,w2,w4,w16,w46,w138],[w356,w2,w4,w16,w46,w138],[w357,w524,w2,w4,w16,w46,w138],[w357,w0,w2,w353,w16,w46,w138],[w357,w0,w2,w4,w355,w16,w46,w138],[w357,w0,w2,w4,w124,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 408 [13406790147973610540,4263601736956720569,13742606339930798848,11212742312502869689,12953401710227659659,10019536363412463097,10082410747480952503,12158076610793958379,2309441370407968970,10046161269134599950,16197390402460559906,10028998224104110256,6785277479484582690,12912024298576813580,2205372847609293625,8978906812596890034,5312474840525552142,12378629261930220490,11215636390548808251,17018735620910397994,14897540535322602491,12744943527816997276,5533892098080950976,13254621374300757490,11684782880435736360,13533232010616816314,13594831856689084559,14682504626100288546,14684194168473636796,12961564974659319483,2205368738494984382,16721375877159633384,16762149290129877425,16122823790798069313,16900791948950613942,10086880789303042593,13815540348336255722,14752682047419892271,18229357132452183244,12897126406655114188,12434190022113998518,10356224130184885531,14250826400089709393,684473651096765099]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w357,w0,w2,w4,w124,w46,w138],[w357,w95,w0,w2,w4,w46,w138],[w357,w0,w2,w4,w16,w46,w354],[w357,w308,w0,w2,w4,w16,w46],[w170,w165,w2,w94,w16,w46,w138],[w0,w165,w2,w94,w16,w46,w138],[w165,w2,w94,w16,w46,w138],[w170,w253,w2,w94,w16,w46,w138],[w170,w0,w2,w94,w124,w16,w46,w138],[w170,w0,w2,w94,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 480 [14605484246310028977,7733157426768818368,7755949498906322370,7723146347529945770,13626523439215325885,912842732264427957,13672117195317685004,12280087660221683378,12837142272810950850,13813948530462543807,17298138299759113567,18229442078835444480,16108175798164397707,12157666586764956848,18095053507294563211,10055180133523536930,8992629060081351039,4344351052317576252,14572589342145592268,4342072308006072547,8944421327109796668,17428714210962729932,7729236682339926834,4157837527731616619,12942001386074878875,4157072711788203577,11075085037136886195,3183178432245897627,4298890573524991100,3004973854075165564,12950579813632908794,16116606267916492281,13195332413472485634,8992611469770607038,10123150529939864635,3311209787133225852,17428829075186633776,17568468271764344371,16085630491916451885,7756258172728493570,6574354116035951676,2176295335588251057,14721604033352257074,11802319691589631083,206950793333718076,12748507727245642644,18145719140946544094,912630032901042221,13259405483377191692,3313011234385402150,874275203753093776,12745756221395459342,155940295696699430]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w170,w95,w0,w2,w94,w46,w138],[w170,w0,w2,w94,w16,w46,w354],[w170,w308,w0,w2,w94,w16,w46],[w2,w94,w4,w124,w16,w177,w46,w138],[w2,w94,w4,w16,w177,w46,w138],[w185,w0,w2,w94,w124,w16,w46,w138],[w0,w2,w94,w4,w16,w46,w138,w183],[w195,w0,w2,w94,w4,w16,w46,w138],[w95,w0,w2,w94,w4,w124,w138],[w0,w2,w94,w4,w124,w525,w46,w138],[w0,w2,w94,w4,w124,w46,w138,w354],[w219,w0,w2,w94,w4,w124,w46,w138],[w308,w0,w2,w94,w4,w124,w46,w138],[w2,w94,w4,w124,w177,w46,w138],[w185,w0,w2,w94,w124,w46,w138],[w0,w2,w94,w4,w293,w124,w46,w138],[w0,w2,w94,w4,w124,w46,w138,w183]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 493 [11796619431741451197,13371760317737667596,7770594735063958054,2453518877152490210,2787976668111749644,8605125872844475936,7328400849509607606,2463021248189051678,8275564681569116390,7384511353047267511,13140161600382984418,3310680284106454629,13124149593903748720,3205485667688800505,10066588676965309308,11182634735555140283,16977333970121898419,11212575058639448987,1052641900510682044,2187167165484584124,6024427569778421542,14895288646725469376,14893663363666779100,3889936625685542844,1019250722256263953,1419022983101553046,10731438811137850214,2453285341501698649,17637424011188250223,12619327911782109229,13270693649187808769,12806688548010525179,5439149439891877153,1359958639518268492,5849598483131144979,3312818666987191224,2279137846062440304,6168675549176729825,12083408156605186732,11196280699220635551,11795230556183982754,9167907944561967839,11614214220185052123,10440004861197814954,1359983607320851657,868104881052982950,2769444331631825445,5497623839766155999,17441805920137712351,2245887820715835418,13857975429292294640,12767126716619385604,198619755]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w195,w0,w2,w94,w4,w124,w46,w138],[w187,w0,w2,w94,w4,w124,w46,w138],[w95,w0,w2,w411,w94,w46,w138],[w197,w95,w0,w2,w94,w4,w138],[w2,w94,w4,w16,w261,w46,w138],[w0,w94,w4,w16,w262,w46,w138],[w358,w0,w2,w4,w16,w46,w138],[w264,w0,w2,w94,w16,w46,w138],[w266,w0,w2,w94,w4,w16,w46,w138],[w266,w0,w2,w94,w4,w16,w138],[w0,w2,w359,w4,w16,w46,w138],[w197,w0,w2,w94,w4,w16,w46,w354],[w0,w2,w94,w4,w16,w346,w46,w138],[w219,w308,w0,w2,w94,w4,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 479 [1309969170008384223,412067042748850109,16078464179418357580,13424998762856256290,16131645308182131895,12833889385177807362,7375472213579143969,2360462787914137826,7607173033271954956,12758957034688095926,2997639103920606653,1635270530077283005,14317506311553805754,13384952946102552514,2716248966297878617,16977422124030860187,10059805289590025115,4159558812807529183,10035630435225847219,13385516901479800636,10019714683333050456,10055180670083839883,10519245458567498652,13529579359725096587,14709036495167598816,10055220416731663596,12952564593343558183,10073442457237636072,4327549128290709262,13603320353414897563,16972828444994533752,7231526850902907883,1138299241149020342,17837504089747904690,16972774763224957229,796562865188157419,8697361081458002827,14897547717458521067,6578567579005234681,4326848682691681163,12885037277703376523,399585115487728344,12686512106468063056,3126255377158680808,14284044056922121739,3251876861733249278,1037892206129010380,13238869830916538316,11169485319094075892,16964692279008400627,13634067674777348556,12995996986986815334,7332105823708404547,7722937627495607070,6730470]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w360,w2,w94,w4,w16,w46,w138],[w0,w2,w176,w4,w16,w46,w138],[w0,w2,w268,w94,w16,w46,w138],[w0,w2,w94,w4,w409,w16,w46,w138],[w197,w308,w0,w2,w94,w4,w16,w46],[w2,w94,w4,w16,w46,w433,w138],[w0,w2,w94,w4,w454,w16,w46,w138],[w526,w2,w4,w16,w46,w138],[w170,w527,w2,w16,w46,w138],[w2,w4,w16,w46,w138,w528],[w170,w529,w2,w16,w46,w138],[w170,w0,w2,w339,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 410 [13380390367865736027,14607366787368071406,1953271109921524151,14535851082283334070,12877534258028722617,12963060858399798192,1138404441092779107,2839046438798543026,13145232755322021490,12996152034156571064,13602669359538070963,10910165878233047290,12805681986795895143,7283129256999587425,7978104116941113526,8229758529522224363,14394278532031903156,12683175661771798466,6570948717060929971,11235244195330964083,16840008540447546347,13874226285682307376,13178917132850993332,13295408719168979168,4474810580534042140,14245980828977730020,14462100447509072055,3883244428633188027,8969899677767844366,12948454449048980514,13527525882197061191,6627991723476872556,1636142241703256910,4841618904653806513,13143954355385585891,15442000888707819704,13020440545039013044,7720773048366490150,7767701981488020331,6988004399805309454,904111424329800806,9205277437325222540,778773099]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w0,w2,w4,w16,w46,w138,w459],[w0,w2,w4,w339,w46,w138,w354],[w308,w0,w2,w4,w339,w46,w138],[w0,w2,w4,w339,w530,w46,w138],[w170,w0,w2,w339,w46,w138],[w0,w2,w4,w339,w46,w138,w459],[w531,w0,w2,w4,w339,w46,w138],[w170,w0,w2,w16,w46,w367],[w0,w2,w4,w16,w46,w367,w354],[w308,w0,w2,w4,w16,w46,w367]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 479 [18116763390740221004,14967146061532703739,5506544858905427663,6827385278017024271,13814677050867377515,7297631679589498806,13314528962901271478,2749002538292140909,1538376657708456731,7349224876800139110,7308356371616263606,14294253358021975193,1035745567347256937,1031699332708736156,2079287380216037857,1097577740136830990,12399453292524032342,7756243866293999897,13892697413081812075,13164702500814374588,11965959526017535526,13433017690673227279,13889700247363961030,12712291785413543600,1373022587330437862,6396150763040979653,12886360782825819243,3225364645448578246,10849706644171806389,11257840380533129557,3012008448531356433,10833056110190828558,13166777923704019401,3272881273929741046,13446794172819636331,10086808678304366520,10027461363795463163,12378965512240702091,12155823126720793100,935637099271203786,7740556417736379426,3436962430820510498,1295905894550269967,3255536264870100220,13902524154991315819,10914676830463811516,12911565838222988558,10059347817181082344,3426039249067850908,6469930711305013699,2002761211]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w0,w2,w4,w16,w532,w46,w138],[w472,w2,w4,w16,w261,w46,w138],[w472,w0,w4,w16,w262,w46,w138],[w472,w264,w0,w2,w16,w46,w138],[w472,w266,w0,w2,w4,w16,w138],[w0,w2,w4,w16,w46,w533,w138],[w219,w472,w308,w0,w2,w4,w46],[w534,w0,w2,w4,w16,w46,w138],[w472,w360,w2,w4,w16,w46,w138],[w472,w0,w2,w268,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 427 [10028121897539681340,14899350041210325803,10082306034573726201,13385178779037264796,16766918578008714065,8759755863380167536,267290847961971756,10019958982826105870,8969121756637518683,11280143345381010300,13572498645433662267,11265958726675771620,11246383245255360736,4340476875627006733,2277867235267321483,16649398306080876729,6596381797816777920,16198410868823673947,14107397788864437440,13309947514030963907,6565838811510284536,5906969770551469244,6467179808959499676,13312281796655418229,5906673993519843006,3116034544689417867,7776745027267144459,16964693549619317996,7464600630426251494,6293075356193764971,7740393292121310896,6582961813696771687,7548849275538214059,6980777002477710158,13145666216191077163,11068751788716441838,7183776290539749047,7393937788414506591,13093571663090113419,16264303350986033098,10050268261144029632,14394412303938140043,16445838974039734727,7691235636197153632,7836511501527289462,12696456091034610815,16999697078712432824,9135772]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w0,w2,w4,w229,w124,w46,w138],[w2,w4,w229,w124,w46,w138],[w535,w2,w4,w124,w46,w138],[w157,w0,w2,w4,w124,w46,w138],[w157,w0,w2,w4,w124,w138],[w157,w0,w2,w4,w16,w508],[w2,w234,w4,w124,w177,w46,w138],[w156,w2,w234,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 409 [9944092804530354379,9286568368323405962,2571779462845345952,10717024822681953832,12951422206220470680,2534960052759738332,774561603532283851,4288134590910115312,4268185087083516146,5993719680609792954,5451690136678096715,16222286784959753736,2048080129819880944,135420714456718444,16168733459375587776,11036828178905663518,2369061774769724162,2360062170133878770,3665681615138373826,12085323429585100809,13897840870079185089,16148502744457095470,11665062776360984608,8918022241894922170,15217083426636088288,3368937841453358860,16209350017887944927,16149384762093749680,2162821035074457201,135703932211955170,17851336824258776578,8887765201382478893,6159652448118194911,17849938315499305851,17848170980707095597,3006631810767708119,12950843687913448370,12258370798313245427,16332895685821025185,16099425609237117600,4818733051409778754,17673807513984970234,18035524640340431917,16594534164538508077,2857081584]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w0,w2,w4,w124,w231,w46,w138],[w0,w2,w234,w4,w124,w46,w183],[w2,w124,w16,w177,w46,w138,w237],[w2,w16,w177,w46,w138,w237],[w156,w2,w124,w16,w46,w138,w237],[w0,w2,w124,w177,w46,w138,w237],[w2,w124,w177,w46,w138,w237],[w156,w2,w124,w46,w138,w237],[w432,w0,w2,w124,w46,w138,w237]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 393 [4912850237073869900,3665779429625119455,17295147171650395925,3831994501763634477,1220569154878365611,123251183125443854,17637437407984550121,17777514659364581258,7712536910944560429,1095183482628399184,10749520306254253644,5971575448198204540,8897782881531439034,4268113802076730292,4484313349378227050,2196663986660030390,4268921968744758340,4511267912282762511,4281151115978870756,14178698675849354852,6561298580348651108,1038676075524868939,13419502356511635019,12959777408917351011,14043272828383648355,8871642355196998576,9677902347737979,14102938335818316603,4268072470601608692,18291283922252365117,13249399748550321453,15959365351329223603,4295091869309553885,12948933301585661083,12312181343067288503,7668802761265920827,12008468432351719658,3310254437320518246,5412942347682762006,7124496480272775695,13027241687161398948,11844372901390609060,6972618768137534267,12745815020063404078,15450271106428957619,13238816778344622007,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w0,w2,w16,w46,w382,w237],[w0,w2,w243,w46,w138,w237],[w536,w165,w2,w4,w16,w46,w138],[w357,w165,w2,w4,w16,w46,w138],[w537,w165,w2,w4,w16,w46,w138],[w170,w165,w2,w4,w124,w16,w46,w138],[w170,w165,w2,w4,w124,w46,w138],[w170,w95,w165,w2,w4,w46,w138],[w170,w165,w2,w4,w16,w46,w508]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 383 [16293638496627589610,16149384762029645313,16890237978134061071,2165138651701193248,11385629882739327458,13503515725177684450,4268351740903685164,7184995381823646459,4268229630930325051,14716580637578165196,7366599517652335675,3241461623063985403,14107353069976763643,13987683616936574115,14716914536942455843,4380942769346890812,4369558426744482638,17566902429910852319,18042228939390883373,4333522539821970989,14966531121286800322,14965930152291454147,17591312793925308339,13466289812890502701,1025500973389694903,13238257122649354666,13428791492575933894,6640476027719370422,12012733405618535202,7124567527225304754,7740345716869625294,4281633773962685243,12950288042416618363,13023485127273047683,13164835033304442547,4262109744492913123,13166192940314507458,11796681400222201523,4369564436817568714,14564144362557749774,12266736255454870703,4688936610427]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w159,w0,w2,w4,w16,w46,w138],[w159,w0,w2,w4,w16,w138],[w0,w165,w2,w4,w124,w46,w138],[w159,w165,w2,w4,w16,w46,w138],[w159,w165,w2,w4,w16,w138],[w161,w165,w2,w4,w16,w46,w138],[w161,w165,w2,w4,w16,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 338 [14034006724581395243,13050054417502353854,13380391033693696176,4819630184561615328,3350804427689959067,16839489833337401828,16191216781151706753,16725976538836679090,13315886799103991361,12153175747464509580,9847833196161522312,180707530919947146,10408627602820620165,17432501919901321624,9777565163627161389,17992851238884740008,795763335927280444,836277596953719875,1726037590977411598,2159960374150732588,16106071738831527935,801151349649438066,3312874588361487071,2164857314297682807,1726160737691110188,14141839523070122763,16339264499568086594,9740716146570148273,4830967769224225512,3312973123255405364,4819636320840059719,4913034737300970376,17343894528522903464,16081961873276880685,801161839972879218,12732324907877184126,16441591237442122441,132398720]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w165,w2,w4,w124,w16,w46,w138],[w165,w2,w4,w124,w46,w138],[w538,w165,w2,w4,w16,w46,w138],[w95,w165,w2,w4,w46,w138],[w165,w2,w4,w16,w46,w138,w508],[w197,w165,w2,w4,w16,w46,w138],[w536,w253,w2,w4,w16,w46,w138],[w357,w253,w2,w4,w16,w46,w138],[w170,w253,w2,w4,w124,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 446 [15505321820394367016,13597073498663973599,17057538330747253452,12914973201783247792,18162880650852556675,1047785164373377069,9777570568810772404,2903963834761656443,3312669302740225851,3312441703721525000,12152732673503321943,4308761230953656970,18209041616092384203,17779288618398599213,13904444795919226925,12398193999082914527,1097536508475540191,16733984694147465468,9974250207228377008,12948636989468969739,1119857188298952243,4947934463817042060,9808500411670734888,17302804100305630826,2919034607584864448,7185036005995310264,13423937135819766587,3761671312446334119,14036079909685312764,14140251826693588927,12264360873688227747,12153014148296034891,3189450831038793896,3730101155723541500,4775122132865102787,18229512445293104706,12988913242872460539,4270718974585779382,7189516790894718342,13602669417554711035,14965714909995623375,18117413937569213939,14572589206845782844,14105903099130553283,14108104436251611068,12956777223554054819,17463862917365937103,11870039409015178080,3864787814]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w170,w253,w2,w4,w124,w46,w138],[w170,w95,w253,w2,w4,w46,w138],[w253,w2,w4,w124,w16,w46,w138],[w253,w2,w4,w124,w46,w138],[w95,w253,w2,w4,w46,w138],[w197,w253,w2,w4,w16,w46,w138],[w0,w4,w16,w383,w46,w138],[w247,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 388 [5434837101193525867,7714132532512802490,9430434446724982218,7749756577709614763,7686944036174880652,13144435724895692458,14439591222445778374,16618593119839369414,10098801417413322404,16594474256741141606,9430445341018299042,15476270633157595838,16630592442689050310,13132358935617168224,12978161453715516347,13496086435968664756,3310674733562968907,13961658852612563209,2166731431307493830,12279658242377522284,7758130281019708127,6779244234931288854,2657439044097629883,2167329562854547745,2168002864488726124,7862190304686463787,4921233430927913788,2028223050648012209,6574195619928326428,1466848655881647546,6391672970661114971,10258048427027761950,16072547922445723019,5659697818516370322,17695452091319520043,6164279911884024109,13196233987453599003,16081944532558791624,11037751571451205522,15124546099617632991,599338093403]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w170,w0,w2,w353,w16,w46,w138],[w170,w0,w2,w4,w355,w16,w46,w138],[w170,w0,w2,w377,w16,w46,w138],[w170,w0,w2,w4,w378,w16,w46,w138],[w170,w0,w2,w4,w378,w46,w138],[w0,w2,w4,w124,w16,w248,w46,w138],[w0,w2,w4,w124,w16,w248,w138],[w0,w2,w4,w124,w248,w46,w138],[w0,w2,w4,w124,w248,w138],[w538,w0,w2,w4,w16,w248,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 490 [17004338664579415100,4085816283475381243,14973845039609329844,10050011321803455693,18125858114024238059,16078567531621378850,1008723862211970914,13605019077815885818,11803854563886025934,16972673412833567455,2531739430565785289,14041285254940209714,8280747579129512141,2516149557003021095,12805170127450573819,16990997040986440975,9201500743801826252,1921738378868502011,13097927583037705649,3036090458702422623,874275206169012782,16355767962554256398,3310897526367825922,6392492112504860857,13898772902748206363,1570169270238036517,921318132398320545,14885205842284561679,14005342917125065925,1955243298066446629,18424405154703547243,1975702945042995757,13165445973957942123,9331922190395893190,912836726798066218,3310724121344347307,2787977279240835114,7720593746205960990,12745868174022568796,16310958184238550566,1899425740668689568,7758131418262936171,14097075026889149532,12737766199954910704,894578013537616070,8803963076297383052,7720798279343613378,13958281086681596430,7736159876865193653,12856411092584389739,12013934347248348671,1975718401759120426,9211702043]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w95,w0,w2,w4,w248,w46,w138],[w0,w2,w4,w16,w248,w46,w354],[w0,w2,w4,w16,w248,w508],[w0,w2,w4,w124,w167,w16,w46,w138],[w300,w0,w2,w4,w124,w16,w46,w138],[w300,w0,w2,w4,w16,w46,w138],[w170,w2,w4,w124,w16,w177,w46,w138],[w170,w156,w2,w4,w124,w16,w46,w138],[w170,w185,w0,w2,w124,w16,w46,w138],[w170,w185,w0,w2,w16,w46,w138],[w170,w0,w2,w4,w124,w16,w46,w183],[w170,w0,w2,w4,w16,w46,w183],[w170,w308,w0,w2,w4,w124,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 437 [14001960739604746482,13439165291041978037,1012372087149177510,2789613705357886096,11800489213695700521,13220535202787936442,18090550046229878968,2207444562940202635,13308665514367558114,16293614288024154312,10055720531426814132,11032442084920772816,10023021615078498075,16096134181101351353,9292813621759101602,17017743974222002987,12808160155316059132,12808159960797650865,1138391444702085041,18157613180277973233,18157224033979845884,9622034478906305387,11196223233980128428,16083396272907320205,13050484899113028514,2095787614881328632,5451840282959252802,12394159456968898154,12682958212164350437,17874745336993377030,14757283739781823360,6686936202286214646,4957392452557147852,12839143246564963276,14897544757340065470,7685335653857128460,1107090702939335950,5499074224189526744,5484977433117172447,2166160844783673456,5882509714205135099,17637420797795888107,18229721642698492688,1111065757317397755,18090404173802553265,1005928048572723319,1009340445095165982,2787974605977816566,16077397364651794016,8557511337103840]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w0,w2,w4,w124,w167,w46,w138],[w300,w0,w2,w4,w124,w46,w138],[w170,w2,w4,w124,w177,w46,w138],[w170,w156,w2,w4,w124,w46,w138],[w170,w0,w2,w145,w124,w46,w138],[w170,w185,w0,w2,w124,w46,w138],[w170,w0,w2,w4,w124,w46,w183],[w170,w187,w0,w2,w4,w124,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 492 [14682544984844684380,589397366063356869,14467451736443852225,13099476748468891128,15403932173993717242,361906847990099448,6655278240798471621,7753243621572157035,122078505069189995,1637141125362552866,7714937443475573425,12804216086537640796,1221813670382794422,1038991669580903135,7740436023652093068,7746462623592311628,6320728099203800267,14221177620400987324,16117358873473418698,1034725934621128882,3311770554672823099,13099204219552063387,12852318258660584953,6646064202129352631,1106825009442864093,14640625916907598781,12279976338965466716,15474679127954400705,16077105524778937841,7358219614031599282,7399667473435501226,17348674984485759450,16108709368758737965,11944354680021885890,7668124157101910634,18330459355082403318,9430383651626886957,10162012756320726524,15254500686084757168,14042097725305054664,15748427892559678889,14041955620324388344,6903206758343823563,15842485418456747266,7711577327995441656,10583368426954881541,6632383178291069121,14565338482632482652,17351457730149726132,5476976169240747053,342527235684584482,14042025923528306170,3311869374333440981,7059409462373834748,7732687950872753695,2474907074411844971,17370185923500724053,7739070744656595757,13319634245963531958,7719850431869142710,15194879456150823392,16149447427147255809,7714105548241821536,14042469156915006210,10177341266517602773,415954890083458908,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w539,w0,w2,w4,w16,w46,w138],[w170,w0,w2,w381,w16,w46,w138],[w170,w0,w2,w4,w16,w46,w382],[w170,w0,w2,w4,w243,w46,w138],[w170,w540,w0,w2,w4,w46],[w170,w0,w541,w4,w16,w46],[w253,w165,w2,w16,w46,w138],[w357,w0,w165,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 370 [14898667029464349483,2472953062151340224,12662480185681710619,1022235626127100970,13295434497871982075,6158997499111279779,2757086026658531730,14703703973211825846,16320677813490478059,18085068684701151152,15784004929060509741,11109803015888053216,12262786026844597945,16293461467202634546,8071272949416378291,1273014760123338759,6896635011853454555,3326473869726902562,874274514755298762,6651294187778527244,7362824707262914592,279801536668821051,4883127981568026334,65173603788471387,16158392487481958942,4477105924604976673,3328937355920924704,1023499490615812939,8952655662994551268,12818524906421794758,10042539770350743028,12881080686613351363,13550921893406286335,1048138646643522699,4362733757016017852,13308817671371619467,1718]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w170,w159,w0,w2,w16,w46,w138],[w170,w159,w0,w2,w16,w138],[w170,w161,w0,w2,w16,w138],[w170,w0,w165,w2,w124,w46,w138],[w536,w165,w2,w16,w46,w138],[w165,w2,w392,w16,w46,w138],[w357,w165,w2,w16,w46,w138],[w165,w2,w16,w248,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 396 [3790657094722724747,8925163098159493604,2182192430429010688,13314829315861678987,8879826585992951479,8952081019917427835,13009557075519114123,3312910858216750665,13106736309886221485,2730443047597542984,10050974637764578955,4747510043720252555,8879734804672197668,3335116615043168178,8910008905728015228,7767525915435596395,8897770614935153500,8871382207546817420,8893319861105421131,16103619977629338670,12865990248134851538,12948887396492733223,16411892127821181156,12950013745596395440,13238247231321203639,12948895336063284163,13237143321580793799,13020948617953260470,12953394606698378179,4340127795796194243,4340128895291112251,3187487766149348156,4286085631058906684,14321390546126060411,3310959122926782671,3312313633325595869,4340129165878180845,15195140723733969678,17505406818337345471,4394403807845158445,7727229129101098236,14043286551073514207,14116167786895230447,16415549945593970611,4363139821481114679,18188908855436262444,16347903079621737579,4484510367093749426,5376277626107]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w170,w159,w165,w2,w16,w46,w138],[w170,w159,w165,w2,w16,w138],[w170,w161,w165,w2,w16,w138],[w170,w165,w2,w124,w16,w46,w138],[w170,w165,w2,w124,w46,w138],[w170,w95,w165,w2,w46,w138],[w170,w390,w0,w2,w16,w46,w138],[w170,w253,w0,w2,w124,w46,w138],[w170,w390,w253,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 441 [4338025529576483644,3312032229427954372,10123043803933588510,4847134593288731788,8939160060842773534,13034225924290935915,16085765262434088883,14035402526805967330,14101816840922055619,3312332015945860035,12948895353563963230,4286457384749981255,4883786437765659516,14035402009277350972,4943619524050270131,12950021317624054891,14043485457769542583,14648885081254904759,12483128506498939851,8893337659187620668,4264396414148072159,17934142386719718203,14395975853109714477,12950020158268094664,13166194018095954755,7745397471797569459,16347836212881288139,10092121729787094714,3312322634040708219,7745045865494142926,14044394858860569311,16696733568602649064,13237969054879626930,13598250621205604275,13237737041535217894,13020949631615428531,13237125729394078647,12819130990932046775,13022078834319013812,10030463247019950664,18076373831239907947,8480967741242334304,12284599556200084412,14319417578234968683,912191037515736757,2748526632116301306,14595226077976267339,13449079352933637285,16083414259692096420,15250089679151941074,12984905102100139940,11771058827142579637,10]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w170,w253,w2,w124,w16,w46,w138],[w170,w253,w2,w124,w46,w138],[w170,w95,w253,w2,w46,w138],[w170,w514,w2,w16,w46,w138],[w170,w542,w2,w16,w46,w138],[w170,w0,w16,w383,w46,w138],[w170,w247,w0,w2,w16,w46,w138],[w170,w0,w2,w124,w392,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 359 [17500773727523851131,13021793077293986752,17434242621632472756,5450686281194614573,5425584710322244966,5451119941889993356,13245895106503789418,7727946006867265206,12160258215965538846,16115553882535230092,11869980888792954610,7758131087046059194,5434555221930634059,8884305417239706187,7758046755365284683,7257105558692738534,7257171082713806411,11869850669352119115,4304452493095219940,10069076508804856715,8898052367572683188,13166187632687643772,3329342504556541875,10044869185937247053,5576811073971661451,13020440609508969803,4362733901413313126,16108546829082987403,1006775281791257488,17926799262201318329,17920878587763466029,4506814097874738477,18116816422244725827,8697146565291148976,7763515726203985547,13164559057228067551,18116728319296482807,14681750637959183196,13022081887890430917,16771622478346242244,16154331323072689840,3312034422603560625,123055]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w170,w356,w2,w16,w46,w138],[w170,w524,w2,w16,w46,w138],[w170,w0,w2,w355,w16,w46,w138],[w170,w0,w2,w124,w16,w543,w138],[w170,w0,w2,w124,w543,w138],[w170,w0,w2,w544,w16,w46,w138],[w170,w0,w2,w544,w46,w138],[w170,w545,w2,w16,w46,w138],[w170,w546,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 386 [4304452493095219940,5311023502491159355,18193552368174105086,13237124629851864188,10037729946213697459,12289069280750598926,5569630459557569419,7667014091801609434,1021747705751165771,17271580561202019323,14318023001880409139,630433239513550797,18157224431909042352,6638937434207513451,904111258975193629,486318076272255628,1039102151213384194,2659006997523908282,2136331069843622414,7757092624718412380,868106265460247564,16626149490762124395,16767054260985817891,10062229810173981218,14465782789276813498,7744140151986727104,12156280520905026338,10061290654751689532,2497449105543637178,14465782733440977834,7719740072449327648,13241478192736430256,13531262664965606344,4767029480110207535,874398147470392382,3334831626826265060,15616430517166223938,18318587372296890548,12736783192142793985,3340346433553609189,9650]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w170,w0,w2,w378,w16,w46,w138],[w170,w0,w2,w378,w46,w138],[w170,w0,w2,w124,w16,w248,w138],[w170,w0,w2,w124,w248,w138],[w170,w0,w2,w124,w167,w16,w46,w138],[w170,w2,w124,w16,w177,w46,w138],[w170,w2,w16,w177,w46,w138],[w170,w156,w2,w124,w16,w46,w138],[w170,w156,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 363 [4837498197770243835,15882855997579000387,2520904168109825276,7719850907687911968,18090110471875731195,18157158765013175547,1127605939977625826,14968553020879674790,12736393192384024512,17271422364852138191,7723160944610835234,7956729543453805675,7718761181583514972,486318051626561643,17709533280111865963,6642364750504869421,6637494806812323435,10101128985907514219,6803539043788155678,14251015092525134559,7719177181753489595,6988397018499380912,17500842314123939260,16081782264315626956,8902927599874706812,13005123879670336331,16695891480232047079,14104086336151995572,2214711286297248699,13971427717514283444,17849986740718652887,17307303110938147706,15327086481697926957,2110863921658263736,7258196919276234254,5448666486044226774,6578434536641301835,17526940192465374118,13031368608551473213,287729800544040552,5557510061390345805,11981251428589622490,98940086]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w170,w0,w2,w124,w167,w46,w138],[w170,w0,w2,w393,w124,w46,w138],[w170,w401,w0,w2,w124,w46,w138],[w170,w0,w2,w124,w177,w46,w138],[w170,w2,w124,w177,w46,w138],[w170,w156,w0,w2,w124,w46,w138],[w170,w156,w2,w124,w46,w138],[w170,w432,w0,w2,w124,w46,w138],[w170,w0,w2,w16,w46,w382]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 471 [13314527204078259819,13097002859767382502,8911429437343123126,13182844648397397852,13891565019218752967,12686195866234959544,7712047185214466854,13166491998739423068,6664100284912285126,14390130967222354911,13890987857102489035,7723264395500713416,174245048830614635,11662752230609958159,912500393612043722,17931656183697549242,6658182398471725117,8897823947158748027,17849419947528883804,18041488246272913469,17631847322975436861,8926976501458685843,13450567493617388590,338415522832430003,10186259848120219568,16103566856674983004,6691698401505426658,10218945795610959196,16203825419403396063,15411564010347673525,8925533558446882269,16697381350939296735,16158343432834506193,4502441832361165791,12687730478392532445,7375957331754511270,7061758264490971370,12239268250616071346,12001434416111959546,11334334008742537803,1431882164275406493,16115027215626878450,2129390775905670898,2098010961799666191,4465323289495589354,5452253493671210896,15425918688699208890,5448698717374642393,5444184489640712719,4465237424995367499,13572859147002276737,12644835873101995196,5452184023742673095,11531387366299643918,13237121318479518331,13812768456996256679,18157158768438018255,911902972273486626,2163903186272952800,16211565556028678668,9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w170,w0,w2,w243,w46,w138],[w156,w2,w4,w16,w177,w46,w138],[w185,w2,w4,w16,w177,w46,w138],[w2,w4,w16,w177,w46,w138,w183],[w2,w4,w124,w177,w547,w138],[w95,w2,w4,w124,w177,w46,w138],[w95,w2,w4,w124,w177,w138],[w2,w4,w124,w177,w46,w138,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 467 [18157120597664970682,2376769410639526668,12255384733076847520,741724271964525535,874275554352434206,13380496591439278048,13048358980590461209,12975064800895774288,17057531841201525780,5433051455537527632,1536056592704909541,12807035967923492177,3196231398124622523,16538690139292307276,7760330119737029137,12741915850123524881,2466658934288516339,6201240338219201083,6040371891157579067,16081364508051078011,6320720649768848915,13520614752758156411,13077144581481128183,6320054088456713559,13236331400931932942,13236281338793276599,9233469380601006864,3351211518163504052,2919045172294367249,8879756389694052376,9803869875214816598,10139881054659667985,9777569951731923147,4279896064040678779,1249665016880411173,13238537518775490485,10068003175693531060,10067950578732415803,16725896143254031288,4262800568442154161,9360093376045888438,9290000018253052702,8879706931534912696,6320163654641354811,17877187914735781972,22842249789]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w308,w2,w4,w124,w177,w46,w138],[w280,w2,w4,w124,w16,w46,w138],[w197,w2,w4,w124,w16,w177,w46,w138],[w95,w2,w4,w177,w46,w138],[w2,w4,w177,w46,w138,w354],[w219,w2,w4,w177,w46,w138],[w280,w2,w4,w16,w46,w138],[w197,w2,w4,w16,w177,w46,w138],[w0,w2,w204,w124,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 393 [13298302023067471032,9805220255879020019,4463375378486978667,4255453419907274066,1033494455806950158,17849493615878769592,12775383608452084285,12406445196389022530,11186268215388634028,8893267016656059308,9531789170401784968,8897847221520399227,9823964068853970872,17849933569828631989,13382652501505569341,10065797542589634699,2067688922901166971,6995130944101608625,13479705138674513467,14634360452120963259,13526594749300073502,13276125972424418443,4465324520742894475,6798666209450244994,14750340687282777684,5755846390471925323,13529864159873875444,823682320799694403,14666021100230224910,13295666121969302572,7744817286225705929,2246256386444593080,15977816671182918129,4661423907524033365,12268121021953818894,5425554360324897826,13919243555033086843,5426295153180622330,14680528375200007889,7356273454857019622,1564073663068311883,843505415142619918]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w156,w2,w182,w124,w16,w46,w138],[w156,w2,w204,w124,w16,w46,w138],[w2,w4,w124,w16,w46,w138,w282],[w156,w185,w2,w4,w16,w46,w138],[w156,w2,w4,w16,w46,w138,w183],[w156,w2,w4,w124,w547,w138],[w156,w95,w2,w4,w124,w46,w138],[w156,w95,w2,w4,w124,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 448 [16121498649511727468,7405238170859476560,7835062051091082349,16579557532171122190,6578434535383438512,13496086642281918689,1491784121674547553,7835062051091082349,13141903641603880462,16238655668437627156,7906996838580558768,7749600167724871052,5453810367546522955,13165635500491548266,813885881738117044,13480595002876447563,16090160025778720331,12760022316849871651,6200936131252134498,17638020982955730278,16515653530609893949,17637709930556517296,4464587125385046573,7662142552935751634,6225477053272219438,2182927387606693462,12875993336280468475,15330011098698265268,5427176060657810934,17635712270754073676,5408352192898999101,16090036824792229195,4473576069558678323,12745551287887925778,14749817775036610252,3342481633454771382,1234670270989817419,7834975527502995845,14216662582666442427,6225397917227375798,1492016711714890006,12806860412845875531,13500590681466059547,1061554200142134037,6254574972785374485,16531707953123478302,1032649596806784353]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w156,w2,w4,w124,w46,w138,w354],[w156,w308,w2,w4,w124,w46,w138],[w197,w156,w2,w4,w124,w16,w46,w138],[w2,w4,w16,w46,w138,w282],[w156,w95,w2,w4,w46,w138],[w197,w156,w2,w4,w16,w46,w138],[w185,w0,w2,w4,w16,w46,w138,w183],[w185,w0,w2,w4,w124,w547,w138],[w185,w95,w0,w2,w4,w124,w46,w138],[w185,w95,w0,w2,w4,w124,w138],[w185,w0,w2,w4,w124,w46,w138,w354],[w185,w308,w0,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 434 [13023209130598053563,13478829854806883099,7762998816451947707,12773121119441607605,12777624719175275803,1061531110489176859,14679132154150248267,3737824669771479990,14219891381613845430,6608270759597730902,13093515793771062603,3692376324983993691,13173560537855078747,12808543965587158203,3741328234235540917,6582938547155323883,1216733747960765371,13524557395347509934,12820535263544194763,7812842783672940236,5412871422775946443,15183241497832791574,13527505083626013126,7951987342818260405,13410213023327525916,6582938066173892021,18088343985246811569,5500412147885927280,9489477318737982156,2691658069388105230,13164105431542510117,7183916876590622214,9291572673577636364,12833037482594930469,6213605413651331473,12804312722635646709,17639117261059406609,6953826931512290149,6107552231238976014,6869783151115986277,6345432195467142646,13025002877706005432,7719647650478708067,12915743516036675611,7371498953276383018,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w190,w2,w4,w16,w46,w138],[w0,w2,w4,w16,w46,w138,w548],[w185,w95,w0,w2,w4,w46,w138],[w185,w0,w2,w4,w46,w138,w354],[w219,w185,w0,w2,w4,w46,w138],[w197,w185,w0,w2,w4,w16,w46,w138],[w0,w2,w194,w4,w124,w16,w46,w138],[w197,w0,w2,w4,w124,w16,w46,w183],[w0,w2,w194,w4,w16,w46,w138,w183],[w0,w2,w194,w4,w16,w46,w138],[w0,w2,w4,w243,w46,w138,w183],[w197,w0,w2,w4,w16,w46,w183]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 436 [17153062038447803915,4908409153420636340,12750217877387273260,15412477380410622441,13814426633388737234,12880209931502924479,14902339491745222592,13602756359777207007,13744904612906488303,16937675270899349174,1954818569439002288,12736402608131834801,7710639434846287194,7386173138841002091,1012221452859105762,17745373856756986594,8582483640243793253,13142050028721955366,2750888357242146403,5787917536464199522,15295022958201688662,1953204761072424130,3271385936766512503,14295220023317187598,7290419637449315028,9804314458448303540,16965150179049141441,15842749861118194101,3737708680812253195,13812838348983502595,17361304773219778655,14711865578724459581,14757188756826950443,13983655935007061519,13813333972389788878,16964145998196995935,15064536337468943189,13065298620506752203,2283883543573562548,18220433635737468027,17364473116472131061,12817336761834406973,4467500185740183823,2300221695366725684,18112153114091979248,9799779673025084251,9201100790028957360,487431]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w362,w2,w4,w16,w46,w138],[w0,w2,w363,w4,w16,w46,w138],[w195,w308,w0,w2,w4,w46],[w414,w0,w2,w4,w124,w138],[w0,w549,w2,w4,w124,w46,w138],[w0,w2,w411,w4,w124,w46,w138],[w0,w2,w4,w124,w261,w46,w138],[w2,w4,w124,w261,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 357 [12818665018525171211,16339592842689857504,4749522879383782465,804770226788033854,14757182361723145164,17076519131149028428,5967850034661485644,14766155064769506062,1066321683813231360,5787219533542193996,13237410676302471358,13237421485472397236,14181773330552960180,12925204471347942143,12761091470354986182,7223195331750392298,9359062675333582363,2184773991455917029,17477912025479136,6454103671893073579,12730301781085083067,7498495242245904825,13526577046139388895,12704279616080473011,6983153731576680881,3326246832897646677,4291007726996888320,9562474273434862520,13454692032245877691,2184252839436160188,124017804705497568,14636232444420600240,428088030202153864,2898944117856026096,13385740141853615032,5425551139107898291,33831564472]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w550,w2,w4,w124,w46,w138],[w0,w4,w124,w262,w46,w138],[w264,w0,w2,w4,w124,w46,w138],[w264,w0,w2,w124,w46,w138],[w266,w0,w2,w4,w124,w46,w138],[w266,w0,w2,w4,w124,w138],[w551,w0,w2,w4,w124,w46,w138],[w0,w2,w412,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 369 [4468662913047012321,8463925023349868,13754101981005275164,5421867435306567604,5425565739417029499,4890711339574747259,5520371479909102793,15195236265283018828,17356592194323597760,12760043875217788422,17430338670270739658,12682612522187574298,13025752302936896689,4464409463033849175,84989934062264260,6043914591006935494,15331581018548515040,4463600824110412992,12961443619495779572,8884277421049952180,11244677190211291979,16142376540530859932,12658301310944249885,12745216748472091169,13237404580431640977,2256859533207930804,368737484210876165,11244666623907416910,14023124287838311391,5417269257652182052,5497571862566882171,16090319188446668155,1010024433682633555,12329478151890403813,11220816033314121758,16985532161112062734,9303059143789817856,17356706393802227190,5668625362278660193,16819395781924598192,462238946271694432,111024]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w552,w0,w2,w4,w124,w46,w138],[w0,w2,w4,w124,w346,w46,w138],[w0,w360,w2,w4,w124,w46,w138],[w360,w2,w4,w124,w46,w138],[w553,w2,w4,w124,w46,w138],[w0,w2,w268,w4,w124,w46,w138],[w0,w2,w268,w124,w46,w138],[w0,w2,w4,w124,w46,w407,w138],[w0,w2,w4,w124,w409,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 384 [6043587278879266945,13066284750388584886,1953155301661215675,16073978155432419072,1636697928942614563,17324972836178854251,7360767075577749396,10378856619033107200,10068002707380837120,9289721029797329083,13512349381175194080,12330302286156852149,12820252810586097248,16121597538937320075,16180232488356644147,17797396741503969971,7393897049646084925,1233611768176161248,16162878256977941010,7125093089479879347,4464898321326125536,1006197625260695925,7974468371492354187,16820169824957215152,7796821021199175264,12817260386959299295,6043702821217370545,2584938336028064696,13514101507468688306,7553065022157359291,7621897427345888223,9566991273565044230,7746679247316598261,17655494480970035563,174281749325861693,2169333143572252336,14626758724154885808,13511222689048896479,3009200530102354107,10383923053420281958,3593]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w197,w308,w0,w2,w4,w124,w46],[w0,w2,w353,w4,w124,w16,w46,w138],[w0,w2,w4,w124,w46,w138,w419],[w401,w2,w4,w177,w46,w138],[w156,w2,w4,w124,w177,w46,w138],[w156,w2,w4,w177,w46,w138],[w0,w2,w554,w4,w124,w46,w138],[w0,w2,w4,w124,w177,w46,w138,w183],[w0,w2,w4,w177,w46,w138,w183],[w195,w0,w2,w4,w177,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 435 [9082011671722573980,14625731189221110513,13022215357329177775,13943391134701255108,16071466568936482731,17659082290609304387,12690603549903934781,14605668118861766916,3047545679415200433,10489130943751984426,1539760340627731941,14635796151603027797,13964732127909563164,11664719424698567857,12817715226577074854,12762270178651700100,1734436978051633395,14229985468737498126,7281788898163580081,1549306417400932954,12401440805959366075,13033781999296623329,1325148447919382041,9351947950762019598,14749783339516894411,7665937363413217729,2165979363781369770,6031764528461007662,11978282237532906418,4300000017003034218,11933147141230825085,11170813494475942203,9825793798900063035,1930572089601141852,12610501628742621208,6664021757885544372,18290445997212128635,1707222965603433395,8889074588671521245,554025219612449550,7367316901002807216,13063629268617943992,8911633743388441428,12415152777705388876,14391080946604342188,15413295572922]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w280,w0,w2,w4,w124,w46,w138],[w197,w0,w2,w4,w124,w177,w46,w138],[w185,w2,w4,w124,w177,w46,w138],[w2,w554,w4,w124,w177,w46,w138],[w361,w2,w4,w124,w177,w46,w138],[w2,w4,w124,w177,w46,w138,w183],[w2,w4,w177,w46,w138,w183],[w195,w2,w4,w177,w46,w138],[w187,w2,w4,w124,w177,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 482 [12324018446642380923,76696581430799227,12428717243834567056,5439130622154747003,8897823597372615787,4286137648675207096,8893351952838785851,12805998412856126331,7367309646798057748,14665477358194438288,2648823026135939925,17638260962160743352,17970452455875107629,2648726557848610365,3310397255302124255,12419630207828927931,13460331009355653036,12797888304494208979,1418980968117810521,4295092280546233915,6637808357092338843,12397912435670426554,9405955304481066168,8901285761685470488,4289744184588115659,9982926962516110840,14284843501962639288,14692498992854422703,17709569072519144415,16131202211840898621,12889085629567982770,12890845097916060597,7740469960373992279,8349534531110746284,6131669738431397362,13019703379193349295,18293011110996866999,15984593923982850890,12636110424265133565,15406204954029708739,6691675442513835965,15959498404731805595,8897871781205359423,13776431261926716383,15986780180944985559,15574538078735777277,16081889961455617981,1006341165688381043,14391165543897844812,15959629040346583258,12405233307624768479,13028303267531881339,13459790054499931335,13239982381734742727,4286155584249019900,8883418390815030543,13238449335206100469,16092859269469722359,8867108809043588483,6320040479278455931,13151600658862537486,7880183]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w2,w4,w124,w272,w177,w46,w138],[w2,w4,w124,w272,w177,w138],[w555,w2,w4,w124,w177,w46,w138],[w2,w4,w124,w279,w177,w46,w138],[w2,w4,w124,w177,w46,w138,w205],[w280,w2,w4,w124,w177,w46,w138],[w280,w2,w4,w124,w46,w138],[w556,w2,w4,w124,w177,w46,w138],[w2,w4,w124,w177,w422,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 498 [14676125054567260107,12437705280647378703,4268633157852151099,4463322584213348157,14448637751191514231,10970197685411350458,14662497995926240172,14676329228698241851,13310456837471783852,12428751657552886476,4268194854584752955,8911563200110934956,1045889561831226683,9745220904493715116,12442455173471382700,9848382653835279227,14424488338508265675,11173091509328906954,13524557600381626523,18210226047377979323,17851353596100864061,13382929736731163456,10655370748810998711,15544090223406724017,1547935554474891187,13363270241606978379,9811441368897597927,13293281663425989499,9808500826846084599,8871593772268100555,8897721441369950267,4465745501623386175,10655371069229861080,17895402699234179971,14665891988780443965,8897770616288685179,1929712953661815637,4466101572417914801,12428663577934265209,8911633266654264123,13900283781735754888,9779486011740895946,7748792768016182139,8873976358934113147,8893337226636655467,4412837602885598059,8871646704803032204,7758643593148590955,7723246112281935150,13165912555188615950,9858647558274468743,9843174229868273467,18056021078097102955,9924170772609808701,9779479627603582523,1294710886820969262,4286057585977718543,4308042652672921467,1314476121696984156,5425576940904111995,1043646807629001695,5439089098599348152,106814316619968123]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w197,w2,w4,w124,w177,w46,w138],[w0,w2,w204,w124,w46,w138],[w0,w2,w4,w124,w46,w138,w282],[w156,w0,w2,w4,w124,w46,w138,w183],[w156,w2,w182,w124,w46,w138],[w156,w2,w204,w124,w46,w138],[w156,w2,w4,w124,w46,w138,w282],[w2,w4,w124,w46,w138,w282]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 439 [12952246747869028299,13052521704937045491,1259736501737773191,6655232463122593551,15236767685763259869,4465182553083952637,10655353205698269096,3322035946615453368,7786179770435195871,16220958827210370076,12007091140944840385,1995489061747699222,2030583274552942411,16070600426052522433,5408282953494106723,5405750339831116257,12329918025645621584,5450097327457020444,1490832538067513963,17370121604684598017,108093764181682493,16073979378202141663,1270825555538001811,11808295415555431695,2048189805573031616,13963060867292228636,1879877269430847169,12781677395873016350,9085085096379108123,4196780778610094362,13963060754107515105,2025612808812611265,7125093349527919724,5412114420604054122,13915047615235662815,4463412743563747601,5408282953268846342,2048045037414298849,1055712283074370668,6502619224133066571,5425445658199061835,10127501050150765793,7718074721225182236,5412318622549482603,4465217736529928189,7756520008480565898,16623319155553248442,5408378174973015216,1492012087584798543,236237163]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w156,w2,w4,w124,w281,w46,w138],[w156,w2,w145,w4,w46,w138],[w156,w185,w2,w4,w124,w46,w138],[w156,w185,w2,w4,w46,w138],[w156,w2,w4,w124,w46,w138,w183],[w156,w187,w2,w4,w124,w46,w138],[w156,w2,w4,w124,w422,w46,w138],[w197,w156,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 474 [13020323298043748257,2048042837421526550,17631850243120045164,13048605200633735741,5417290197914033076,6510633179949972977,11991509821618284187,11808250938343546790,16927410295161884253,15046724129602269393,11665841848422448625,11978499663459674726,12253778511950684446,4464411703567578725,5480342790419606571,957977190870594762,17632682564457324378,5523218907946900285,6247582670252682746,7668058561215899165,18044347721948750502,8880523209513273917,6982071026951173087,5484614663514252987,15270130657411118047,17428610273081245182,11835361321672170301,11808190447848651430,5864776649726543042,7735563431176008671,1636691498712162062,12961182379230490987,17780708168193293823,12631555078352088125,14114176738894258425,2185570410386612067,17709243678300878155,17632913420157272893,1030000826050195828,7803413905185825973,7666451162768786399,1277708067531595083,4464628803344741343,15327074189007211420,16089969850692883633,7731292405577685699,13963060732621010145,16888756009090269638,17675408177169822896,13025499827427164989,13963061967593542836,6608808012576892609,12745592601128853835,11649138899866992918,16094807289471148282,236239555]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w286,w0,w2,w4,w124,w46,w138],[w286,w0,w2,w124,w46,w138],[w0,w2,w4,w124,w46,w138,w557],[w432,w0,w2,w4,w46,w138,w183],[w197,w432,w0,w2,w4,w124,w46,w138],[w0,w2,w4,w287,w124,w46,w138],[w2,w4,w287,w124,w46,w138],[w388,w2,w4,w124,w46,w138],[w0,w2,w4,w124,w46,w138,w314]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 466 [15256702554156598194,16819733932563913399,4288465244784747440,14673772557511445518,16544916290242726715,13237121326783903392,9567962647967806915,11193076187633765435,12950728806473003237,10138648077980121011,9983014221465409739,12443979624153591663,17023041184245476811,16092915489832926155,13410943411394859219,8893337699070858439,8893343155055212552,8897770615464487851,8893245536701479787,13166185893525475947,18407301821608082327,13046151821291498813,8897724241891296436,16553969801341148059,15266964210329893632,14667295809000092849,12131105571067364280,13306881851634911404,13143081684250455226,10996324114236331955,4308633917645881481,12443979907737550283,15267006190437298123,13269921642424286389,13419385076913493283,14042044215676351411,14594700491417867193,6365141771960744842,15267105640015543797,6779013725855998376,13963060732716179819,14321941349415329361,16116811189417038273,1221004494323935938,1217866105885772876,7749723546273101496,5506589032050305932,7712044998742946063,1038929640446185579,350569]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w0,w2,w145,w4,w46,w138,w183],[w0,w2,w145,w4,w124,w422,w46,w138],[w197,w0,w2,w145,w4,w124,w46,w138],[w0,w190,w2,w4,w124,w46,w138],[w190,w2,w4,w124,w46,w138],[w389,w2,w4,w124,w46,w138],[w558,w185,w0,w2,w4,w124,w46,w138],[w559,w185,w0,w2,w4,w124,w46,w138],[w0,w2,w4,w124,w46,w138,w548],[w300,w185,w0,w2,w4,w124,w46,w138],[w185,w0,w2,w4,w124,w46,w138,w183],[w185,w0,w2,w4,w46,w138,w183],[w195,w185,w0,w2,w4,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 501 [14177629961786881403,17785274715945595636,1222055763427587793,5767878918276830175,15128384983372942428,18218150921524924914,782850054581212820,15266958674012079467,7279512158037447934,13628010987651650527,4289902450322494431,12144669611170478984,13306881851518519357,2486647055659141820,556204009514056581,13144384001945640651,14667300086141661411,9991276196253713336,5523748834454586562,12951429400182359992,14676304076993246412,16420121209090978015,5493067863280827568,12950728805750536763,1045878291173786819,3332094707580554363,7931421745394892314,14321946825580405099,7790132706130642625,12279736054271581212,5497851827425428191,3737886414844584267,7738910058804169769,17442711715864437727,5477714824303177277,1038991476815383581,13026881921960602497,13025756795236956358,5901603118955939510,5506612943664776880,4463185340455198752,11402536310909303422,5497887221078641740,30125179330540511,7727608942004274866,1092373457835237791,18078538848777489496,5480323039643418173,1102470344882577484,7058863813827818689,18045825826212438518,2261353535923597613,16014220897310096886,5480413330554151903,1105650262705070309,18320067985214518465,2183309164296847445,4464405146694036652,2183332322444828431,1567]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_70 : List (List Nat) := [[w185,w187,w0,w2,w4,w124,w46,w138],[w185,w0,w2,w4,w124,w422,w46,w138],[w197,w185,w0,w2,w4,w124,w46,w138],[w0,w2,w4,w124,w290,w46,w138],[w2,w4,w124,w290,w46,w138],[w560,w2,w4,w124,w46,w138],[w14,w0,w2,w4,w293,w124,w46,w138],[w0,w2,w4,w124,w292,w46,w138],[w0,w4,w124,w292,w46,w138],[w0,w2,w4,w293,w124,w46,w133],[w191,w0,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 418 [17315225407832746784,5481151105560358717,10406529128075709469,14191932223317211680,11248828851987627509,10461367112575941056,17167150101874735648,136660191000967371,2164062408732789632,12862908411615557803,5425572975679112115,9064404418581535113,18210811679171457509,16505136229335981837,4310276836774020017,16158444735583460411,16248433625081885878,7799675870600306979,2017645695269104668,13240266669804114144,17572935824698182660,16117133187687634119,3836491610101590515,9319438895282879307,16090319187411159937,2277867091193125107,2364918391328738565,6536130761893278687,369181975816503467,5425847213362950157,13237407191488887628,16518648955949003956,1359890065470570705,16518645726486776270,16112925147245391361,13237452316731248115,6862906162038157815,717162017122795628,939757723954573325,4463278388731518734,5904336763509141743,17352598076350813151,5513752072905752653,5767623431340993297,16144925339678781214,13025752302936896689,17637434040354387287,3310679053477850941,16144925948353727729,57427]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_71 : List (List Nat) := [[w191,w0,w2,w124,w46,w138],[w421,w0,w2,w4,w124,w46,w138,w183],[w428,w0,w2,w4,w124,w46,w138,w183],[w428,w0,w2,w4,w124,w46,w138],[w0,w2,w194,w4,w124,w46,w138,w183],[w0,w2,w194,w4,w124,w46,w138],[w0,w2,w4,w124,w422,w46,w183],[w197,w0,w2,w4,w124,w46,w183],[w0,w362,w2,w4,w124,w46,w138],[w362,w2,w4,w124,w46,w138],[w561,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 430 [5480120208654629707,13980544464628810975,8884262880120784073,13022075535770352459,17999129393489643444,7772667546980880141,1222359423175751760,7748356619600331999,1020217841895041928,16827787991153767352,16105919025375853440,1025637414960271251,1107971223077226619,5615994694252576241,9299488814113378416,11551154221360874719,17460257916048183169,13165099042211829565,18159885525954984630,351245921520246544,1504105471279543999,17317754956154867344,15471752327154884368,2827688476865067995,5404455120232281055,13865330412510163275,16420050840280544952,5621900106774523917,17777599752529424491,1948252270008541517,3980608554469027871,17569632158572442591,7749723450367896516,17167155341525019532,5807790971115855723,2186563056015477941,13293371311218412232,5801238554943728519,12716898751513364485,14667300773208243388,12442388418794783672,9707428425283323576,13167595009740585931,8920295290045249740,12947887270372119775,12747073396894054067,1708754008713561427,6778732268863230542,14218364034150883691,14321941349415325265,12279736053998178753,33062206658155]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_72 : List (List Nat) := [[w0,w2,w363,w4,w124,w46,w138],[w195,w187,w0,w2,w4,w46],[w0,w296,w2,w4,w124,w46,w138],[w296,w2,w4,w124,w46,w138],[w562,w2,w4,w124,w46,w138],[w0,w2,w284,w4,w124,w46,w138],[w0,w2,w284,w124,w46,w138],[w197,w187,w0,w2,w4,w124,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 367 [16486209377411026049,13027425768056735057,17804100744637402618,1050675742139318605,2512820604419235916,385074633246893249,12540577587783263493,5425847215195913035,8884277682834733900,13164261493984480269,5506578992409213126,9491401690265092172,13022304234266474571,2466754111609102468,9914845810209896536,10138693731139498464,7747519722442438859,9562470542343622475,5619568593587712992,135050388142148529,17563986735502585868,14101811820582612797,16222286785496200121,7790220469069764336,2162256808303684636,17710437284691667562,13026579149924454733,5412584011292603588,18308504312255021131,5620233809541492237,6688959713034428418,16094894328411177193,5520459096248403427,13237407191522106460,12836630351435397044,14114082530851796151,555267355177170871,3624823504897105694,16108652448383819661,15123208555014506208,14277782306282141128,11241545445640095177,9082016562284788160,14625731189221110513,13022936637057662127,246688362199492]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_73 : List (List Nat) := [[w0,w2,w4,w124,w46,w433,w138],[w2,w4,w124,w46,w433,w138],[w563,w2,w4,w124,w46,w138],[w427,w0,w2,w4,w124,w46,w138],[w427,w0,w2,w124,w46,w138],[w0,w479,w2,w4,w124,w46,w138],[w0,w2,w353,w4,w124,w46,w138],[w0,w2,w564,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 401 [5409247020672188801,9993505246390038753,180772059919141803,10489328525582370078,13316215821366790544,10138096565291366604,13678521744589065400,16406959901336616435,9707591795214090880,9316622846486961995,1302171480727880881,14322538003424403214,7787223766265874113,16168733459376636385,12326819001416575774,10530941385222851596,11737129398858574606,13889700212454369884,2172129060188315392,11538340159451882091,14318826432849734523,4469460557629679280,18071043113988433850,16187258831493643325,54642192081797313,9993795703083139534,579759322120825803,13596535607702163856,16112895508971469596,12310939166658140708,1012372087159548834,702817865681994347,16080119422536161550,12735265720022712852,14605096806708358050,6301995690307272910,12830353928449988903,2493869328256671278]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_74 : List (List Nat) := [[w0,w2,w4,w16,w46,w382,w565],[w566,w0,w2,w4,w16,w46,w382],[w0,w2,w564,w4,w16,w46,w382],[w539,w0,w2,w4,w16,w46,w382],[w2,w4,w351,w16,w46,w138],[w95,w2,w4,w351,w46,w138],[w95,w567,w2,w4,w46,w138],[w95,w0,w2,w353,w4,w46,w138],[w0,w446,w4,w16,w262,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 401 [1015194348009136412,14821854011997008251,12755607339590134289,14821763164039910580,10449758897511969217,12817661366357752590,11286384716506317079,13448489738992035039,5766067334650114253,2520676723767437600,16118296353586606095,13668636858741599268,16082267309712868655,1012230894379739554,16118399688682693261,13527548707794956834,795745439084307144,13311386749957245931,12962519279069952441,13311360933126950368,11208255213284091019,4463604597851392187,9362060635618720628,17738477932797414174,5442520883500803674,12806854067403990970,16234172713496613355,2168138853167582384,7053037705964055755,13958923654178163486,1773434862455390457,913010728739416090,689093284114599083,13566445331769592208,10032960638742476212,6137577272511245614,9017578217630698379,3281870099019901741,12741265945495670411,16107982845503205608,146322193]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_75 : List (List Nat) := [[w263,w0,w4,w16,w262,w46,w138],[w0,w4,w16,w449,w262,w46,w138],[w0,w4,w16,w262,w46,w447,w138],[w448,w0,w4,w16,w262,w46,w138],[w265,w0,w4,w16,w262,w46,w138],[w304,w2,w4,w16,w46,w138],[w264,w304,w2,w16,w46,w138],[w264,w305,w2,w16,w46,w138],[w358,w264,w0,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 383 [12886405713636932699,17999131621830492248,10033047420486021709,15614773655625588540,1121942664415078578,10057096042539924978,13060178669861134094,5616609820007945208,2159495671968979763,17875314184867753345,15641528227846258973,980830398734999024,970258601372119583,2159495671018527900,5845097348502195617,18313007848524985435,2205791421970842445,13898353683039541701,2277732830140223721,5315856818448296389,1048103533655333902,13898280335543578012,12365892584283424089,5845097348509178894,15125833256325192860,5024258900783983040,14195437116236944820,12762626434423380425,2204219774589947383,10876527150274069471,2277710475428034927,7929597566970425826,859024296713587691,16339596141224782603,3312874611137496129,4749129927823891314,14106316038761372526,12740652689368763891,17885165352882779063,16475097573446967072,12558203687521273776,14295484919736901180,5324860277170848483,16078119733923421787,16094542582815718452,7257071736091688500,14719370742934647883,14246496066147736459,10055218575671304444,13201422196837759159,16770499808187691976,13311478606229872884,8]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_76 : List (List Nat) := [[w568,w264,w0,w2,w16,w46,w138],[w358,w266,w0,w2,w4,w16,w46,w138],[w0,w2,w453,w4,w16,w46,w138],[w195,w266,w0,w2,w4,w46,w138],[w358,w266,w0,w2,w4,w16,w138],[w266,w0,w2,w453,w4,w16,w138],[w2,w4,w416,w16,w46,w138],[w197,w0,w2,w353,w4,w16,w46,w354],[w0,w2,w353,w4,w16,w46,w354],[w197,w0,w2,w4,w454,w46,w354],[w2,w4,w16,w46,w569,w138],[w0,w2,w359,w4,w16,w346,w46,w138],[w570,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 415 [13094410413038865356,1012400679301479621,4357435737940645324,1089461138259430460,6579399209165375666,1007644359833455499,13885356674440268556,12953408827083108539,12830699177939747304,8488174910241815752,14733966980078627723,65495775695351435,11275741353692451248,5497802272592420748,3310263976952089419,5459973226654362498,15007365244204583694,10055259237383782610,868618346587941047,16767258613002439484,6561335210037412080,12953412850706762692,16112768016402991288,10048938524621189956,2205509278817105803,4908409622541901323,12731885812664296492,801150255801023374,10067044761458704638,8872826821941283003,16221385380089793355,1287935534760521743,18154324489803996671,13839411025989293563,2934288738044078580,4962753551647683762,7718884211676171764,12683901125267554319,16190971487144608233,11208258496829244481,16495290205990488862,16446595583931280257,9274105750136021169,12806354305040834491,16191481582899218030,14901498640704678752,13122251041181231468,16609204743920381630,7740779817963621873,28917988611352109]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_77 : List (List Nat) := [[w2,w4,w227,w16,w46,w138],[w2,w268,w227,w16,w46,w138],[w271,w2,w268,w16,w46,w138],[w0,w2,w176,w268,w16,w46,w138],[w571,w0,w2,w268,w16,w46,w138],[w0,w2,w176,w4,w409,w16,w46,w138],[w572,w0,w2,w4,w16,w46,w138],[w197,w455,w0,w2,w4,w16,w46],[w357,w197,w308,w0,w2,w4,w16,w46],[w308,w0,w2,w353,w4,w16,w46],[w195,w197,w308,w0,w2,w4,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 385 [13526594513914244251,16190691539169455243,13526703037303799472,16437746879526713483,9277046555590582451,14663237407105045471,13511331918369245996,13295852254137202875,16437689235452496827,5240936215173103695,6576915378748676990,13170439245683012699,6582933125386252779,4853532071141960628,2187414524700909499,7328547664203307844,18064472967558358107,12805542217239014176,7407408155798736481,4879008864950017931,12379305736897148430,7818087053814458060,8698896412811447414,13144250434024382055,13145233034496924488,1147339470381560754,14707379147719494850,7465013761270310809,12819158287282223902,5906968197520058824,6590752040384218335,2195945308932775003,11266698995834073311,4962718341756663071,13815293530069490505,13768031451595014399,4340497781018915816,6393363037224405899,13386801152127245468,4962702563138453736,13237399797067923382,13389131116192969911,11839386043543325135,14321393783814178015,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_78 : List (List Nat) := [[w288,w2,w4,w16,w46,w138],[w427,w288,w2,w16,w46,w138],[w427,w573,w2,w16,w46,w138],[w2,w4,w16,w375,w46,w138],[w331,w0,w2,w4,w16,w46,w138],[w0,w2,w4,w243,w375,w46,w138],[w2,w4,w243,w375,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_78 : LevelN true stop_T 7 stop_d_7_78 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 346 [13694297524627262987,11181482450344414187,1027599452250171422,16437746454056514536,5023453254179413891,4358143224326138940,13236202330392390446,7744817252586206388,12818309848073206603,16551913574940206022,13449632933025110857,13022904567545420614,16840185354192116548,4912320174734646865,12731870646407062572,4488313227782959294,12746670565378536165,16194032429408405472,6191336837368982432,14742851936141962025,11897993993725090587,6135323313591430442,2022610269126836962,13911871127588020641,14823511840648859162,11613141153836289457,34717840096450490,2063141740889544985,2066057644134519071,8870985093319760913,8875095193321558303,3313096044938271274,5643385997038148710,1930567480401327448,13240503463427160769,1511191]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_79 : List (List Nat) := [[w406,w2,w4,w243,w46,w138],[w331,w0,w2,w4,w243,w46,w138],[w574,w479,w2,w4,w16,w46,w138],[w347,w0,w479,w2,w4,w16,w46,w138],[w197,w320,w0,w2,w4,w16,w46,w138],[w197,w130,w0,w479,w2,w4,w16,w138],[w197,w0,w479,w2,w4,w16,w46,w133],[w484,w575,w2,w4,w16,w46,w138],[w197,w576,w0,w2,w16,w46,w138],[w197,w577,w0,w2,w4,w46,w138],[w197,w356,w2,w4,w16,w46,w138],[w197,w524,w2,w4,w16,w46,w138],[w197,w0,w2,w4,w355,w16,w46,w138],[w357,w0,w2,w4,w454,w16,w46,w138],[w195,w0,w2,w353,w4,w16,w46,w138],[w197,w2,w4,w352,w16,w46,w138],[w197,w578,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_79 : LevelN true stop_T 7 stop_d_7_79 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 464 [18112937931556594913,16216989216131891425,3360496049143931329,3319686278264067039,12736405906743675468,12745270570921567581,17485887824844165055,16308982359265430057,4463645938155463873,9635939881725572388,4806522898810094683,15788660380467979307,3214456449659591643,10877350640992360815,12812094507726517467,12991674621515225933,12818856104468530245,11761732129762066608,7862190304686463787,11939424534806641483,13961464396106080603,12779908745621738929,13093567985258026421,13094835658109863634,5404402086467820309,6562278683678158427,3241461623817286747,4934687881741179836,18157665029751841354,11835996067601103028,2025613965393603396,6578558093807008365,6566782284982497627,6602658704989995458,6563351819635593563,8253866341859847003,12865465779272547261,381534057751030728,3230292567841685611,8881292755479534524,18322015046403914632,14684189693007164493,4946150754269347403,7862190304686463787,6582938550005375802,6565153219993019825,13093284952644737953,5987093]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_80 : List (List Nat) := [[w197,w458,w0,w2,w4,w16,w46,w138],[w2,w353,w4,w352,w16,w46,w138],[w2,w4,w352,w16,w46,w138],[w578,w2,w353,w4,w16,w46,w138],[w458,w0,w2,w353,w4,w16,w46,w138],[w197,w362,w2,w4,w16,w46,w138],[w197,w561,w2,w4,w16,w46,w138],[w197,w0,w2,w363,w4,w16,w46,w138],[w197,w2,w4,w17,w454,w16,w46,w138],[w197,w18,w2,w4,w454,w16,w46,w138],[w197,w460,w0,w2,w4,w16,w46,w138],[w197,w113,w0,w2,w4,w454,w16,w138],[w460,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_80 : LevelN true stop_T 7 stop_d_7_80 := levelStep_fast (nl := 814) (nx := stop_x_6) (decHints stop_P 343 [11276926148588280608,14752702749330247468,4635575695105043132,2642417695032318859,16990024120986549442,11216984534296414880,14141833627370916638,16936643927787376194,16437746522775990760,16763046490763288753,12158208405513330241,14738910475539582829,10030543016784805066,18061883024484817755,2401789811213721885,14415825372815840479,14037649406770744137,5743291876762040763,13599832659995124770,18105732171410664260,2025613965393603396,6582956142096497261,1279522458988557745,1250694071431404572,1971269410705682763,12690569482670383339,16080019781658468105,8881735062276403796,12851906320562144479,11248842889524802741,2688078027594388940,13633889160686255516,14711853675996782066,14721400952129850891,2003129173315479020,5533882095304952846,14721190956161092812,15910313464914170383,5853331414210]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)))) ++ (((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14))) ++ ((stop_d_7_15 ++ stop_d_7_16) ++ (stop_d_7_17 ++ (stop_d_7_18 ++ stop_d_7_19))))) ++ ((((stop_d_7_20 ++ stop_d_7_21) ++ (stop_d_7_22 ++ (stop_d_7_23 ++ stop_d_7_24))) ++ ((stop_d_7_25 ++ stop_d_7_26) ++ (stop_d_7_27 ++ (stop_d_7_28 ++ stop_d_7_29)))) ++ (((stop_d_7_30 ++ stop_d_7_31) ++ (stop_d_7_32 ++ (stop_d_7_33 ++ stop_d_7_34))) ++ ((stop_d_7_35 ++ stop_d_7_36) ++ (stop_d_7_37 ++ (stop_d_7_38 ++ stop_d_7_39)))))) ++ (((((stop_d_7_40 ++ stop_d_7_41) ++ (stop_d_7_42 ++ (stop_d_7_43 ++ stop_d_7_44))) ++ ((stop_d_7_45 ++ stop_d_7_46) ++ (stop_d_7_47 ++ (stop_d_7_48 ++ stop_d_7_49)))) ++ (((stop_d_7_50 ++ stop_d_7_51) ++ (stop_d_7_52 ++ (stop_d_7_53 ++ stop_d_7_54))) ++ ((stop_d_7_55 ++ stop_d_7_56) ++ (stop_d_7_57 ++ (stop_d_7_58 ++ stop_d_7_59))))) ++ ((((stop_d_7_60 ++ stop_d_7_61) ++ (stop_d_7_62 ++ (stop_d_7_63 ++ stop_d_7_64))) ++ ((stop_d_7_65 ++ stop_d_7_66) ++ (stop_d_7_67 ++ (stop_d_7_68 ++ stop_d_7_69)))) ++ (((stop_d_7_70 ++ stop_d_7_71) ++ (stop_d_7_72 ++ (stop_d_7_73 ++ stop_d_7_74))) ++ ((stop_d_7_75 ++ (stop_d_7_76 ++ stop_d_7_77)) ++ (stop_d_7_78 ++ (stop_d_7_79 ++ stop_d_7_80)))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14))) (LevelN_append (LevelN_append stop_l_7_15 stop_l_7_16) (LevelN_append stop_l_7_17 (LevelN_append stop_l_7_18 stop_l_7_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_20 stop_l_7_21) (LevelN_append stop_l_7_22 (LevelN_append stop_l_7_23 stop_l_7_24))) (LevelN_append (LevelN_append stop_l_7_25 stop_l_7_26) (LevelN_append stop_l_7_27 (LevelN_append stop_l_7_28 stop_l_7_29)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_30 stop_l_7_31) (LevelN_append stop_l_7_32 (LevelN_append stop_l_7_33 stop_l_7_34))) (LevelN_append (LevelN_append stop_l_7_35 stop_l_7_36) (LevelN_append stop_l_7_37 (LevelN_append stop_l_7_38 stop_l_7_39)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_40 stop_l_7_41) (LevelN_append stop_l_7_42 (LevelN_append stop_l_7_43 stop_l_7_44))) (LevelN_append (LevelN_append stop_l_7_45 stop_l_7_46) (LevelN_append stop_l_7_47 (LevelN_append stop_l_7_48 stop_l_7_49)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_50 stop_l_7_51) (LevelN_append stop_l_7_52 (LevelN_append stop_l_7_53 stop_l_7_54))) (LevelN_append (LevelN_append stop_l_7_55 stop_l_7_56) (LevelN_append stop_l_7_57 (LevelN_append stop_l_7_58 stop_l_7_59))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_60 stop_l_7_61) (LevelN_append stop_l_7_62 (LevelN_append stop_l_7_63 stop_l_7_64))) (LevelN_append (LevelN_append stop_l_7_65 stop_l_7_66) (LevelN_append stop_l_7_67 (LevelN_append stop_l_7_68 stop_l_7_69)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_70 stop_l_7_71) (LevelN_append stop_l_7_72 (LevelN_append stop_l_7_73 stop_l_7_74))) (LevelN_append (LevelN_append stop_l_7_75 (LevelN_append stop_l_7_76 stop_l_7_77)) (LevelN_append stop_l_7_78 (LevelN_append stop_l_7_79 stop_l_7_80)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 780 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w2,w4,w579,w46,w138],[w580,w0,w2,w4,w16,w46,w138],[w580,w0,w2,w4,w46,w138],[w74,w0,w2,w4,w16,w46,w138],[w0,w2,w4,w16,w46,w138,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 331 [16361061822036655659,1011814588577079729,13429482566975692315,16946530736882451937,16937544246795919045,6438192882866405043,3810809507004904891,14043083643518254635,13913542688675401302,16012202914240447926,12746799990505886652,16336169662492118619,13049660536738134865,16419608962820076539,15548613631529113538,13552936275257312694,2216311075180850011,4518213297597684494,1274994859074867475,8483005855517696693,3522582083760508459,1306444920473353262,14691723141533432923,6561201683808104763,3110792252215737275,13741576158223446862,8268242498010700658,1645726720937411299,14246491301277812673,13706060871937668542,4845508071503306587,12987179632224878259,6581361824461702581,13094513176730776603,237737401]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w9,w2,w4,w16,w46,w138,w208],[w170,w9,w0,w2,w16,w46,w138],[w9,w0,w2,w4,w124,w16,w46,w138],[w9,w0,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 392 [3110750452792888875,16337284710436823731,6569470623312165296,16389150666829270571,13912407305580890050,12733283307693562695,3403572551639512496,13093190464209400092,12733281825926262960,3762536547780572592,17359333408438432627,10064009748149951605,14826760110643891947,16410198069510938173,2259456210225740736,15897211643428806206,13675004194946596294,12991594541756403141,1019039863262174053,12766388519387098283,12778142956092832179,1049643626245329329,12876110262074096401,12961653482174657456,7812861813693639699,14333671967241845691,5433050595490248186,12831340601949666082,1288798377320626971,1520547250564088235,1301992543266478321,356067713596101273,17429227568365633761,1016739422078689733,7790220323430974060,2048042838944522524,7070948431550360092,6866612504538098218,8893283021]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w95,w9,w0,w2,w4,w46,w138],[w197,w9,w0,w2,w4,w16,w46,w138],[w581,w0,w2,w4,w16,w46,w138],[w582,w0,w2,w4,w16,w46,w138],[w312,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 353 [1274829966692520369,13482565326754200382,12325814251214201374,4255917149092124689,2369190414438695137,14009621679047380498,14751196211946067654,1302186144361752262,13531546373441369522,14028907113023388085,13022980669960208845,6565363348022803387,14683336637763241179,6592075076417729979,2025515809700464475,12760304930056683969,16425563809493240596,2176714993103036101,8134984672432460005,16339593047063941091,3338095187380585537,12839959480152442200,810297054277451456,3822178443266314419,18318125450845948686,3180152796467104516,2497303847406677060,13195318979182388360,810297054277451456,13045550480121090227,648017728057872608,16339596139475165963,1509518977142015041,424497830846219747]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w10,w2,w4,w16,w46,w138,w208],[w10,w0,w2,w120,w16,w46,w138],[w10,w0,w2,w94,w16,w46,w138],[w170,w10,w0,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 358 [12902297480691855539,3508553746343800880,16949076415002588942,3658026251757239987,1027599452250171422,5035909433948053003,3816869623768484659,16190972953060327912,14415527356107121329,3653293627271197501,3736923905461525262,16396448643138368476,13676514860018290112,14689840233749188043,9436746475100691659,10068003142469400038,13437519437384682424,4450472183532995054,4129293655194964659,12960290848478543417,3625307757834089010,14329519213635230734,18285122198902672893,1006763163021947917,3030618681936902708,17765475822907240362,3707226878095042209,15864789729694413611,7384649794713258972,17201701888650579595,3764391105487818179,3967165557367517232,5252283705744110638,18287671661428589027,4961933308374832141,1658593600946043]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w10,w0,w2,w4,w124,w16,w46,w138],[w10,w0,w2,w4,w124,w46,w138],[w95,w10,w0,w2,w4,w46,w138],[w197,w10,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 420 [6128011146465816802,13282667068697654115,1051737126449414577,9273670373365646952,13526587940804111115,13600251565284570763,7978179157293840524,12286526236740466411,8897788758320460518,9779702418020772788,13132742300627861986,6216366779003706044,595594894196171432,16289943718334757030,7072367347351687696,12838844138891048977,3221160833830603692,13132742134236754370,11719128167884912572,4587525752137867938,3061108287906834473,12792505233802246954,9404285180677135291,9995772533242837534,10561653670295955659,1261431211539564648,13286049982887104738,2660697334348917948,3038284562903207466,795803676414357684,18176774232775265067,12591272512737559565,2614264523627621355,5332338601882213166,8594174616122166932,1007148376005026852,5238507131866505156,1163577434356388]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w464,w0,w2,w4,w16,w46,w138],[w0,w2,w4,w16,w46,w138,w465],[w123,w2,w4,w16,w46,w138,w208],[w170,w123,w0,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 295 [16423528390037954091,1232602103825514160,1015380357410003739,3138695249793873336,16270198927780864782,13708031162800977329,13047303184401650555,16336165193679330139,6785527033276279603,14640641515007948551,14245132783869170029,16154512313743541694,4517360016245661233,8133636033648585486,13284370842046099936,1021051451771595669,9287179081046090419,8134257577639284267,1354654263580568363,795829875061558449,4481609524500770907,2162202817540936944,12746046949762468699,10037694781144140600,218629815629008267,220044040068776734,8277739788928790755,4674575896915345891,5705514549223728351,40461]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w123,w0,w2,w4,w124,w46,w138],[w95,w123,w0,w2,w4,w46,w138],[w197,w123,w0,w2,w4,w16,w46,w138],[w2,w4,w16,w467,w46,w583,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 337 [13453749371269746203,10779680555224141402,5768652718006179045,11608785717681282911,16221495882346221793,14605677924093063427,1923506900295244465,1558778854648168896,63526298544637486,1953174318256029781,12805526063403637515,2675443149979917137,16912670341788145025,26646930669011217,12877403081764036779,16336165926410237874,12299825133651013808,12745205500171979315,6558545240338575821,8000002052366330203,6582926612686663691,721070450498624256,12914546926111752353,13912395369817029513,4039239326499004594,4157720427167431603,3522998202346441521,5816604602333138475,795798206724509195,13045533119239730959,16190972884876477408,12349251]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w322,w2,w4,w16,w467,w46,w138],[w0,w2,w470,w4,w16,w46,w138],[w0,w2,w94,w4,w16,w467,w46,w138],[w472,w0,w2,w4,w16,w467,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 329 [2670057602442603307,3151159829653196331,16361062098130373419,13912406158640081841,359785236423011398,1256781079581471563,13527481432396795579,5454065517828699919,4676057204585184011,4518205512776332003,135985515898332139,12370240349261310782,12682676075369247459,3106107064638443018,12968606278454287147,8277739928739756443,13082705395684953627,12910476192919520737,2670055012573556921,11172931169118958307,11230988149821262515,6489154234516143324,1989213463917861802,1022524511652262427,7652667119384835051,11212163818273225670,3678087584044325771,12777585917383355179,1953182460589445345,13547726803070726585,16362592543300623105,16361151783233141168,1239541160329559728,10023202558565792710,10206363]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w0,w2,w4,w124,w467,w46,w138],[w0,w2,w4,w16,w272,w46,w138],[w0,w2,w4,w16,w272,w138],[w584,w0,w2,w4,w16,w138],[w0,w2,w315,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 289 [5827400979443695275,13298895630073247110,12785985127863098194,12329552494429565179,5827845935088741915,2513489693290872118,2169347109770630682,16262568506974909408,12803749249756019089,6128819311972392449,1288505698117029361,17487830268647246635,1661558932534266736,12961371873252675515,13901132977609486826,3322264589181643454,2158313535732427931,3393938858644839221,11407366184971647423,5696520450404461339,504932781925270526,16072145573039179566,1088476194874832208,3439596662043042238,12330322648322932926,15689074022026436638,423813625036016051,12891886104484110363,135583737550934506,16263026149320207166,16335468628312538625,16911546229887740682,135985515299778561,8450716200803134]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w0,w2,w4,w16,w585,w46,w138],[w75,w2,w4,w16,w46,w583,w138],[w75,w0,w2,w4,w124,w46,w138],[w476,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 306 [1937307800605240107,16361061791971765803,13901132977757413809,12905924596225796798,4485216771855233505,1951714198517036000,12817370847774649230,12767189320929588450,16361062304288805554,1203272314800094081,4374170391884378379,12844008087362405118,4675497875278483632,13794379509768733713,1016594217978409392,4585194066670394283,16265082223461511601,4515704020690410258,12173351886171019793,12961392778655347985,6532089789274917866,12924768949985370849,13741381533361224510,4521873208831298494,3113090421970088757,8402515807288867627,12713630363595545531,7794705916832276025,6011253024138488876,4320425125753386979,5459976536628901307,310436]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w432,w0,w2,w4,w16,w46,w138],[w0,w477,w2,w4,w16,w46,w138],[w0,w2,w4,w16,w46,w138,w478],[w586,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 360 [1032104883434490709,11193111241058018796,16520740254875734495,5814680431926053744,3179068451103997451,16538714147513445393,6161739295883336112,12761806248696090196,1588381646159196338,795752922105580475,12734970605724545201,16987226963104743115,12766321121217461936,4676191417968343985,13380976570956823479,5098376893627586249,13046571151871732844,4951261064762300009,6610076237727240021,4903939594677238715,16144203190160634891,904942806050802499,3178141688687953710,14035119426696420251,14176010856034648070,7124865488829416526,5455243495089774064,505169381070598379,5264215709367431211,3197209449483769019,11195585744852664549,12704737395930452048,16149357674725225952,3170567312499665331,44478878917965024]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w316,w2,w4,w16,w46,w138,w208],[w333,w316,w2,w4,w16,w46,w138],[w316,w0,w2,w94,w4,w16,w46,w138],[w472,w316,w0,w2,w4,w16,w46,w138],[w316,w0,w2,w16,w46,w138,w237]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 366 [795778197989625355,12745381433282965987,14479084926767521972,8582486507488571872,13835588852583707547,11185166725686169090,15632050429797015043,12889331820801341152,16335468627855847904,845344169212948914,1459360767028738884,136078722040808459,16149404551799188510,11204072113480686578,7761150363945252316,16833218517711893435,11183201603324111280,3985930922296027915,12356939741883767566,11592747383710532476,14065056305926648661,1854281389147186859,3110636090792039705,1216448344854985899,8997129584122016597,3743506203652906139,11198682169891950899,8970107994005769782,1012120320747647283,16429990987695934916,12746157678672487456,136003004236294974,8935175179131282206,16157754477244199136,50339378]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w170,w316,w0,w2,w16,w46,w138],[w316,w0,w2,w4,w124,w46,w138],[w95,w316,w0,w2,w4,w46,w138],[w316,w0,w2,w4,w46,w138,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 317 [14055245449565614308,13586003311911811019,13032363852846316683,16450257732761292356,2162116906587718832,302923013404443511,10740513130365811806,13452500283991454432,1034344352502046554,5960842922336128594,13327656913524304729,12683634505870737535,3123329993721688458,124712909897117925,9055448781447878904,16069347809867511211,11893426810954578512,8025526781089239893,7779124900675384769,1950535484022259797,16263410965772376875,6190958419677748050,10777542424619461560,1782037777326586811,26646930618694587,1016544705428644011,4991215117099417259,16911496105703796923,12804211691854257729,16581720693786980786,10311868770802155009,453173694]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w219,w316,w0,w2,w4,w46,w138],[w316,w0,w2,w4,w16,w46,w138,w508],[w197,w316,w0,w2,w4,w16,w46,w138],[w86,w0,w2,w4,w16,w46,w138],[w0,w2,w4,w16,w46,w138,w317]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 396 [16153012196626052864,16263026363670069938,6612099726966479539,5383895988269239086,13595077212354005684,55465940964401067,16171237397995737311,4901220573666987449,10688263475126419689,4903861531337595225,126594518254037760,11574262149157663147,12689738252280664851,13494109756190625793,3101585049117242443,13595158971803557803,1953156740557028403,2655791986772021472,8409544378917342146,1010139231445892868,11529473778639962180,12682521394492246923,16423517728170333666,12746609899059494576,8135114285789813585,3522576581907398187,14323055130349528350,3338095029146466006,6578375530217428411,3112799603789867819,13213046027636665198,13527525882278587253,17658039867903405420,17658039913699193947,2176852580068224091,13479824491705066475,13093471842233332811,428094526316041649,63814833269695924]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w84,w2,w4,w16,w46,w138,w208],[w170,w84,w0,w2,w16,w46,w138],[w84,w0,w2,w4,w124,w16,w46,w138],[w84,w0,w2,w4,w124,w16,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 387 [12880544181446970923,3098725802295636194,12877808986458114830,13971110710003950261,6575749217426062258,16072040142771085535,16382897207381110880,12763027481476510900,12733281825926200244,833365716271580592,12937449957676899086,15616430517170937400,4087221862100527284,4449806253143874638,6572779576079953934,7741181300651028707,15327111058287866851,5425506822818385316,4951228018639008223,13454948219847203675,12766388510921506237,6130895196150477233,654518497712386481,12397049827984867659,10511695284884632031,1070618037831643438,5433198649794770486,13492384584755166105,5446184234315463609,12784507521842655721,12804045021518699451,12759174639183270075,13671716510995558833,13524709567610164939,1205763697021795099,5456985866433706929,14823261408555940785,13671727517419359670,4496507462995069885,1051110225637783227,13495896905938058827,187]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w84,w0,w2,w4,w124,w46,w138],[w84,w0,w2,w4,w124,w138],[w538,w84,w0,w2,w4,w16,w138],[w95,w84,w0,w2,w4,w46,w138],[w84,w0,w2,w4,w16,w138,w508]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 360 [2385415686756085993,10741562183114662174,4529214820728242577,10439686012956384801,10803485563625202014,11138143657686919643,13515873257032689198,10716679991604409529,2139610986613096206,12755314278325491158,1006217742716181185,1086563099636461862,12457221994493690222,15801971047380415665,14822015838202363318,15468822224719183290,5433398462558653283,16792683970729525407,16089970165742803305,16221439324247201905,16290625629665825200,3150810758272208401,12762844160367682235,12745674158255487761,16211194611080344045,12893166632111251131,5408850749266207002,4508417830111871201,12819811740469735649,10541631666698753005,2172340228749609758,6582983214618381915,12978852630846065012,5662250986390182725,6575997222209379083,12978981129521837490,4510761706875078069,2395]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w197,w84,w0,w2,w4,w16,w46,w138],[w197,w84,w0,w2,w4,w16,w138],[w2,w4,w16,w46,w583,w138,w208],[w333,w2,w4,w16,w46,w583,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 344 [8120188545826237275,839672775273789227,5450263878248901467,6565926299855731643,6582988616250014242,10533283699140964447,11596128702494520382,13373649738901338777,6582906495053810580,8205353699459233207,6980539132863529147,10064009750110408182,1005918672197143435,6596466529294572390,12974408131802411054,15806327811065830261,5022739839384597595,13312001524507106062,10037878970864481469,13021512092731353274,1351617116471253829,14142080050224214721,1412784721784147522,4846771159460065459,9804736074964218035,63243956509521931,4675501871058534411,2164955291683851038,13218259206556556788,3117303152369169376,16360217536156054622,13174187918723101377,215664687956888384,4661238378778018785,4692259204157932548,123909337478926]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w0,w2,w587,w4,w16,w46,w138],[w0,w2,w16,w46,w583,w138,w237],[w170,w0,w2,w16,w46,w583,w138],[w0,w2,w4,w474,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 344 [4518213451754943203,4157721758752715326,15842515662769281806,16807111783753822947,13396965488498255136,8267498577395788690,4893508174042010083,3633899391064556472,16346991470605361955,2175489842396016064,1017865681907201250,2441828566743007264,16389170918697346930,3522997162305339056,4268212315788901564,4910097616888577163,3781673775603508107,4286374901167896243,2606955315714620284,4261086373979145436,4630861689108542587,2842970117101526592,2355698007964119524,13060708348355480334,10759732078293237330,15783844868406766011,16825127064810810414,6824508054954044849,4268044785636889102,13342919644736819835,9287933809395259217,32063717]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w0,w2,w4,w474,w46,w138],[w588,w0,w2,w4,w46,w138],[w0,w2,w4,w16,w46,w589],[w466,w0,w2,w4,w16,w46,w138],[w466,w0,w2,w4,w16,w46],[w0,w2,w480,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 289 [17344781695193259739,2206218000685676573,6835069623908036788,2602682021653098985,1958664224033960415,2169502337698710917,137653418917437099,1011814588550654782,13092506940120891881,12963363664287174176,1044192388490068461,5037063513195844064,17067362804532557684,5670853454032809691,3141143374541309198,2356542431213097657,10705258299067206414,16489681494634873918,6835090488751599792,2158387797383348795,16446743610089260040,4661423932636116096,16809764448162823899,8001507519829765553,16816118982971977500,3113081046961759153,15789111093856690094,3596438985812076830,13525914870083608350,2004404]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w0,w2,w4,w590,w46,w138],[w0,w2,w4,w468,w16,w46,w138],[w0,w2,w4,w468,w46,w138],[w0,w2,w4,w16,w46,w138,w591],[w322,w2,w4,w16,w46,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 299 [16361061822036655659,12745374962459730353,1986564296764461537,13064427070895024494,16335885032240404450,15847057526544342576,16423236082330626430,12919453155759898288,13499348236923277538,12746799990587355365,7274125607626808981,2175487893510778411,16797920756123639515,13497766272852500017,12890062163080549813,6785617379982697140,2223404063115670967,13745247466338234857,16382721269203615165,3855608338811928241,13093190876921063915,5661505997103651669,16337023026830184087,3594633567388480192,12818001011594789343,13198655412979113460,16382735535067805106,4738088953502741185,12731875938595990363,2143549918776852021,13093190464226178225,12978911531087477680,16336157522054395317,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w170,w322,w0,w2,w16,w46,w138],[w322,w0,w2,w4,w124,w16,w138],[w322,w0,w2,w4,w124,w138],[w197,w322,w0,w2,w4,w16,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 297 [17549183602937868515,10037694781144127517,10025591712363793803,4449806623313290123,4842107694703902750,16378252876045464435,2653944912937891510,17777032315858010306,4925630968134050539,6729760735135589810,12806427207784825833,12806863092958576273,1205763695108079803,13527653277349505969,215851431504427953,3151308243694150246,12962680142868931170,17986175921570952379,9358267363957729760,12400131751611670172,2143514526149975999,12843468759095361039,2158546847861587748,812255115213516008,2934290791745500852,11050477323416025266,16790801707284294107,4747457145290680690,12995996842271749211,6567418903924759365,1605679082848782]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w592,w0,w2,w4,w16,w46,w138],[w593,w0,w2,w4,w16,w46,w138],[w0,w2,w4,w16,w46,w138,w483],[w484,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 372 [2215405125073190579,5850373742384493036,12942027090606889745,1851388650910378802,14395162038936418113,3205573653967976578,4307098290335135684,5913864283100357137,16538885046565967147,2186601754514054848,6365647536112383275,12760961710471976718,797430776903808336,14671490824556282036,3227897041750218837,4295099105729731764,4689406446018001723,798334175975588020,797387871081939124,4661423824640716980,11181471091703189687,14141832569199295643,9490296918848052801,5670846269075888568,6060513788566825793,3118534608931406260,1011950970995608436,11172281737043381228,815346905007568139,12880823473140357899,4963167694522790624,4810146501040708363,5310053687539679940,1658647945082942]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w129,w2,w4,w16,w46,w138,w208],[w333,w129,w2,w4,w16,w46,w138],[w129,w0,w2,w16,w46,w138,w237],[w170,w129,w0,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 318 [795778197989625355,12685233740607173091,8016601636930464640,2164983161727082677,1237397574386300793,9422340420759471148,806395246114616195,9804645480271121203,13334607771272786404,4806101862741414064,805629310394379819,4662882665336226827,4931636079653554948,14680533208504157195,1390454560346358241,16464119842811012158,4675645985279331776,2179377091831082567,3349673393249222196,4259896055434607650,2604239684158317098,3768321614744339171,13581937883521757412,4675734403564649275,5602729681896135710,3334705394860703758,3761689820161852471,13241782764630651971,12818524906421991363,6793596175349521911]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w129,w0,w2,w4,w124,w16,w46,w138],[w129,w0,w2,w4,w124,w46,w138],[w95,w129,w0,w2,w4,w46,w138],[w197,w129,w0,w2,w4,w16,w46,w138],[w0,w323,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 364 [797744802591124377,3106106102783880021,1953174318277268149,3295984570599019857,1203218848896037554,4265955503563139374,13517971251626779571,8901851878489029449,12893166632111278008,1274766432036334106,1814684637240201621,10511135525276216752,1809867688795246099,3044111322559918305,2962799706317711658,6421557551057049746,1734361812382640507,9908530173365510529,15828986171062193081,113030971661593390,10456831938646868193,16798104513718333073,12948889320606133681,6589530462857849127,1216169998057679659,13509570977249045291,1307203718572440507,8594016285641412612,15821677785914727387,10684712375304890638,8266208556126972686,8582754150213870382,16653803310447358175,11483741307968452402,117]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w324,w0,w2,w16,w46,w138],[w0,w2,w4,w594,w46,w138],[w595,w0,w2,w4,w46,w138],[w596,w0,w2,w4,w16,w46,w138],[w486,w0,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 232 [3593905697952312107,16689825092333172510,8133350414489558531,3125060398545374833,16263029586867172158,8206436047822908081,3125060405606423358,3107046000573210654,8582754150217017246,3134067610710339807,1026470091327193438,1946345592233833451,3738753942949665536,3319680820673228331,8350551123301267228,9651496019541626942,989298645032616416,17428944826308874782,16153555472732895517,3322035917338742928,13963061962312914127,8463794653544902,3316388850424668188,110090]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w197,w486,w0,w2,w4,w16,w46],[w333,w2,w4,w16,w46,w138,w208],[w333,w2,w4,w16,w46,w208],[w0,w2,w94,w4,w16,w46,w138,w208],[w472,w0,w2,w4,w16,w46,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 382 [12732814440549391863,8155581183152087493,8736544221745323022,4709538547264412430,2162257529575682528,3115929099770397153,16335415852337902606,1020910714145876784,1237396991076524724,13093221049677440796,16653803311736294208,8205676194104293168,13191297699605934094,13093161158701696895,3524011918711714482,6565141240881359902,17473806231714597643,6557434963278434409,12910583428912188171,836317900910074674,4157707498016665827,12890317043864232859,16700328373723634489,12683177890423619008,803247921049531187,3545218778290428683,12776601361482201267,10059817379916626862,3542972871953062329,13942039105149546763,3701100935561417490,13333763325299202231,3330890878619595152,3328457203458356123,14828591913842095003,12762836216864432919,10489332930435463603,51]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w0,w2,w16,w46,w138,w208,w237],[w170,w0,w2,w16,w46,w138,w208],[w0,w2,w328,w4,w16,w46,w138],[w0,w2,w4,w124,w16,w46,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 346 [2194429718773511219,8583434408170827379,6579126719838480252,8782052747817714147,8583352976637539358,16433141032786212723,12817381478278912816,16937561770224218600,4847477652876637251,14972148654812634740,1030695456289030087,16149470522479326428,16390669623134264949,8352838874383728307,6623769337263038435,14394317340553272219,6577439944020375682,6581363291198872444,6598026021178137371,12910468505114621369,9491456008625299006,14647313148960683067,3119635011615820984,828858820597954571,13528126121253883649,17298335288216224948,917805016318795815,3728059893862415536,2571562412453114683,13282722168758468904,1010413479150702768,1970326692859239937,74742091598836144]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w0,w2,w4,w124,w46,w138,w208],[w538,w0,w2,w4,w16,w46,w138,w208],[w95,w0,w2,w4,w46,w138,w208],[w0,w2,w4,w491,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 400 [17405443954988517569,17380790163341375682,17905451587870411293,7718995898821554553,1159991303639315633,12951423305330897168,2071391722209589212,13767236600631853505,18379132542022290108,1419095375278455692,14932529980334160699,13164549629782491782,17633152343883467526,14564065808533731869,13337744037388607307,12757302544392380820,3543238554092769456,2157249514320171955,10426028393982525674,9331882295471839499,1153285503432331744,2070170023522000912,12689769365363732486,1143932522750851089,7615224863584496,1766450679940418737,16177293903290009659,12759520947304132625,12325941753273954316,2899055784867642552,10486791485819724008,9274513302039671040,3100454576592739163,51141265261987584,6367744401428130878,14640299879904073196,13080119139486452480,16184595223783802126,3100456048307097684,816128131760]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w0,w2,w4,w16,w46,w138,w208,w508],[w197,w0,w2,w4,w16,w46,w138,w208],[w0,w2,w4,w16,w206,w46,w138],[w2,w120,w4,w16,w46,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 414 [4746870648176227419,1677437321940851547,3101643904671461607,13194451866354395995,8620202021848079181,8133521902078679930,8176054293189563360,1675593686715839579,12878372545760025387,4661423711832443712,18157436361573600011,13193138842627181356,13333763530115166901,313921239960105650,16664925782022665246,13257468087600396096,4781546870606125901,6590761997415876274,17344964460880893364,10019201900351285005,6560437386525498203,818295429114825515,12733283317712991671,13886204812293004096,14248466192930552242,6583115157647259070,6586248328992526636,13740735048934733236,11208071389270882485,6174916354626414004,2160779901643987803,12996081500415529434,5134866304313278688,3227738853468282459,17853178479788482363,14661202490895136525,12745317847203803359,7624377578736629900,13199495270396279611,13141706615255631283,3725386410755825141,2157482851207590368,4289743920045809723,768]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w2,w94,w4,w16,w46,w138,w208],[w472,w2,w4,w16,w46,w138,w208],[w170,w2,w4,w16,w46,w138,w208],[w2,w328,w4,w16,w46,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 426 [3255113618898431100,16103803744974106847,8977659739978058096,8977659735482877898,12090398873662578571,11545826166274091883,7780996996893290975,11178130655459113723,12746096463610325515,3943102356013673382,16948938476416316315,10022184526972320463,10032783685913897787,4087750704155567802,3205554788855103758,1154807951706486458,4157349719635834544,12788181913066762510,13308332323930290613,8970101168623449526,7745096320600013883,8978941241329417323,10046156614181040955,7776372672805157043,4281581340731314539,10022393232318241595,12882477342640419211,13105490801789481192,8320603445013299128,16959161254447624883,16211969341598264155,1044755398014257089,10031408302717092955,12924023673287768243,8205676231991931726,12747433759318533895,6600885463776867397,8978833725661600667,13005318735778252844,6560349769196484549,11194547552472731147,6590062640718614107,9483431886646850395,1022569673509255603,4291000117306265099,12731875932807840696,3868786374372711237,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w312,w2,w4,w16,w46,w138,w208],[w2,w4,w124,w16,w46,w138,w208],[w2,w4,w124,w46,w138,w208],[w538,w2,w4,w16,w46,w138,w208],[w95,w2,w4,w46,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 365 [795778197989625355,16192704557792234331,11235159700798486704,4811042744110193459,12928597821059107598,12818101107174972217,16437587914531564416,1138069074143731889,17495568727615392959,14695512630346321904,14631648796481473387,12817019937671203720,266239057974730237,4281580998236901166,7710790943752970299,14769655357569528544,13969967081903480587,12539906888342304177,13020997698059485663,1120314319132997764,17363856029023008975,7777987794599373708,18059307423772766448,17778416448968974224,483768146689223568,16152458491426812383,7776861951644579505,483768194553135583,7763112778179837803,7717131003712108639,2160093069455731915,7712165936920703180,13284237303730675184,10145268330178218768,1010688687972594144,4256941381614536907,7710790943752970299,72140160836615904,16126048635909508990,1004312392235791488,4257586892313256008,160865713838373739,984064174082846]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w2,w4,w491,w16,w46,w138,w208],[w586,w2,w4,w16,w46,w138,w208],[w2,w4,w16,w46,w138,w208,w508],[w197,w2,w4,w16,w46,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 323 [9635467190179961644,12883869226244266843,6560349767900901388,12817309425102861086,13261793712292477363,6593522398732334512,17429053888145065998,818315930170833949,805033875326655243,11172076846215539726,5408272619504599216,16149515798439723184,2164839450855727809,11181887148316537312,135309062201804464,1279551142566674608,6561322133224538620,2030032377846979396,2195709433565274364,13970063081964156923,16662763025290957598,6777849131952899841,13093166663442870759,812255142831271541,13821462386515913563,12937496750757953775,13257223419714149887,13818650802195743413,18120020878305511608,10046156403628159207,4775418587933010827,65028913887904347,4925630735289739038,4218903387]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w2,w4,w16,w206,w46,w138,w208],[w2,w4,w16,w46,w138,w208,w597],[w484,w2,w4,w16,w46,w138,w208],[w493,w2,w4,w16,w46,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 358 [6614530202374216492,7722647908177898254,6582931931366976300,11207272936267016971,10055189660473429595,6576862618152831899,13021507610754124555,5425575858893703941,12731875932807840952,13205311558072197301,16192323797907095781,16725976882776225200,796647594792129217,1851516198274673710,13380390403742517681,16467431190938127152,2098097674682294449,801148199722070027,12732814189886573419,12881386463473634112,12732532876062671072,795871252748230841,11172880193642236763,1027599452250171422,2180280644937723403,12818404003374902795,795847604660224480,12880547515952640180,10041720080367038949,6558841954530152927,13204801170375134043,13380969535725809893,4738088953448679369,12731875938595990363,11208071389187179445,2715866337150088628,9561454003375262539,813756644309972043,818348095882681179,6277967866638]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w0,w2,w4,w497,w16,w46,w138],[w0,w2,w4,w16,w598,w46,w138],[w333,w170,w0,w2,w16,w46,w138],[w333,w0,w2,w4,w124,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 349 [12694287742808571435,12717649689134443378,6829070425685635298,16171300826129440261,16370037848439197232,13084523605854469634,3110788896434030347,4806105367437304500,4891670255668213547,5101377396806979115,2036786004047959276,6791059781073121508,4891220654570099764,5134298070448483102,3523859911088857918,4675684251304412124,13029163599811526883,4002480208329627832,16664131426666627895,9206723563002849072,16647399756280581406,2457471626967547828,4805669864346440374,1274993799986479445,7020010937366712656,12766376392949574497,13763350110258311346,9151597820700766485,13836965445003034626,27408652536514246,16145651435882545414,21]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w333,w0,w2,w4,w124,w46,w138],[w333,w95,w0,w2,w4,w46,w138],[w333,w0,w2,w4,w16,w422,w46],[w333,w197,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 356 [16261106348977754336,16234665154034344224,16280778604056469840,11592723804527137216,16284155203385422049,1224998756490010864,2048043180745989995,2025495998765997164,7639844492700401772,16213076766611648746,12326598587453648897,6998911449520019137,1161893588503728353,1015210840431661536,4030740222333816342,8469317797327072,1432253396220436588,8349724586017033840,6576481610223928436,16670064174352433636,8583300008988319297,8804099528946935580,12787722656617537047,4661992161187902898,4766424368762550027,13093967705743405536,12877396670015029938,2164599345033364162,5022739839361708407,8384395480428921312,2025619008165475342,1009228218323597847,31962591239]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w333,w197,w0,w2,w4,w16,w46],[w333,w2,w4,w497,w16,w46,w138],[w333,w2,w4,w16,w46,w599,w138],[w333,w2,w4,w16,w598,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 255 [12747169679992767579,6576861134875991109,6576545978816086496,4475475978378515700,12747330022202651626,11843131505295170629,2036008649536692315,4474889875012452398,207925612404277504,1027351808729681451,7787125206388815035,12817295335543943648,16172631931782840546,3738757214322421874,12982517934276750891,1642612882986451634,18316671969179128862,341462082627297538,5638755987130417380,12911304747183976007,16375900458032252642,4702055183180084945,64179585472011796,8362668967061423124,65303268]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w333,w2,w120,w4,w16,w46,w138],[w333,w2,w94,w4,w16,w46,w138],[w333,w472,w2,w4,w16,w46,w138],[w333,w170,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 306 [3115595799605719779,233822056514204339,7380674124502474243,1005115634187922796,396562424955789400,8099185264254387038,13399018330424111840,3653301325890730976,18006494389877269291,1007237647009926466,17642373699576456040,5578637346373199885,4224482426101109643,3557341983396231694,7739640885857708862,12955151005178241446,13322750777264122674,16226811203150417430,1024427524652797953,2039319428077695345,3586221846558743629,1615500013132984622,16945707011682775838,16155514943028257771,12747639770532224561,12662070326272120031,1135720141136900513,3738021224829832478,481901047455015787,8775934179102]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w333,w2,w4,w124,w16,w46,w138],[w333,w2,w4,w124,w46,w138],[w333,w538,w2,w4,w16,w46,w138],[w333,w95,w2,w4,w46,w138],[w333,w2,w4,w16,w46,w138,w508]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 324 [12876180640712365761,17487827126406209351,16081792438144552477,7811141881485466321,15476725148435269727,14438309515432950470,15231842082562883862,11736585070282939891,16173235583519692314,1279334683788894322,9087691073074635050,7718635269268577777,2055314655335741087,12690036664227186783,12385426375272497606,16171195100822781722,4695865088480294578,1288049362988176049,1644061374601498654,2164084079020151566,2048142901507981575,3320806720009149548,7020010941341314566,6885444724323344914,7816012506843586056,6583706378062273553,12817317498715850164,4912120361417815109,3319680820276636507,2162223569567868700,220134434478203617,1000325852097363457,89776056158]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w333,w197,w2,w4,w16,w46,w138],[w212,w0,w2,w4,w16,w46,w138],[w212,w0,w2,w16,w46,w138],[w0,w2,w4,w16,w600,w138],[w148,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 356 [12996056102713174875,5022041635096386373,14967381068459820468,11794856741031624639,8151081984515243955,2288141001119877660,1881942690643835932,482025562199269771,4517970730724390718,14537266318432924571,16144981119006206398,11076743587216163248,9131025216921254299,8206435945157729847,2163912426930008878,65157572246404140,2242213047502238558,16653751709914752819,14348240487240895285,13038447716319349170,9131025668457307641,8120846861919269043,16081395555107987486,6805467807294060928,2161922306037456603,2202788115892826601,4499633817793321847,6565697587597177833,13901909322661375019,13743218595630808770,121844095226859193,12733277815997661211,2161922981685096629,795830205746469723,16175975052376216295,2030029971372819137,65258274118533343,13366430469728369182,16143996872631941561,40565]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w148,w0,w2,w4,w16,w138],[w505,w0,w2,w94,w4,w16,w46,w138],[w472,w505,w0,w2,w4,w16,w46,w138],[w505,w0,w2,w4,w124,w46,w138],[w0,w2,w4,w218,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 390 [18266845470213737307,17994622632664553485,6560437468512972573,799377601571019531,16175975052372505056,4824370593222631025,2493720649266855132,12749324650373822247,11185704977747271481,12914619349388552603,2237781809952430898,8947663088964546103,8301172068109576131,8735761389793278138,13218506497452907287,13942039105152004882,12934315721691922,8997184051208566579,2158239134818491547,11173027239458937631,1713552835853129713,1085350948820791779,2441139074662194958,1012921990919610461,10419392219956970207,1736156210794569472,2318782168365646072,93187231517257201,16126121202565185838,2022620947415871632,12971175128012480256,12948195387517185523,16360185673642405379,796632656592954199,3508553746343833827,3173889907486362398,16441591236006755253,13708591245359782704,3653319471066189364,8083387398392318955,824405819409873163,13095201276389536782,16715629963]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w2,w120,w4,w218,w16,w46,w138],[w2,w4,w218,w16,w46,w138],[w348,w2,w120,w4,w16,w46,w138],[w348,w2,w4,w16,w46,w138],[w0,w2,w145,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 400 [8950408058920853733,4596801228243779135,14691865959369800894,2175996061214982076,4676250326383550693,1032237678362276763,4108091440204494387,7387740021694804197,1033107047774290655,8949546071386124220,4552110652357544748,4813855300004344526,3701592807517568575,4838288712629351224,17671283672829201907,12673179864045135117,810844397635498161,9444856906368632991,3311642358883106693,4482272361988441185,18150609577721455605,16381119436004844471,14821184362173029106,6042415314089532150,6200988356425175523,11614211569761868558,16116325765839466067,3164671452786699026,12623080555942174622,17704143913989421917,18006476484027199450,18137436140709597485,3310527649032827181,815913749188074242,2762161580686847477,7375240703873442397,12853108200314222114,14222021844243180627,13971718614395542816,4674600133642469920,16527460233177649352,6156672625578177890,14254680492499668562,17679530347562413564,42533645247834]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w222,w0,w2,w4,w16,w46,w138],[w0,w2,w4,w16,w46,w138,w512],[w536,w0,w2,w4,w16,w46,w138],[w170,w0,w2,w120,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 388 [7982115083931837110,16943024398114787551,13141981910653431474,2512840782967951793,6224223596339203687,2442704780857332198,2453430891101156902,903268561498082316,7072166703207937295,6136192835179128354,6225472916419060447,3310797696552269158,16185482834389794754,11484379347270245985,1005118603432176488,17296302821444018202,7980632442612488717,445295501550657759,1058604304913343199,13321651193612271643,1382026606942029582,5767156643606486880,12818708186784944821,13899562064397750962,3311717550551014926,14390799293640364099,4279464311026764900,11592208741636555744,16068998486229261826,6116007895058219680,3665795075242933216,16108210879470994358,8133743206370952608,12689751798302377755,1075106646693022465,10389228622488746972,1359982831215641311,16157564932517463149,14829726442734865857,6489121647245266428,14703948347587223516,3311953101696738015,8205824800189345922,232839152]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w0,w2,w120,w4,w124,w46,w138],[w95,w0,w2,w120,w4,w46,w138],[w0,w2,w120,w4,w46,w138,w354],[w219,w0,w2,w120,w4,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 355 [6341876478035508139,7304296395992928991,3523281124372391378,2158262415536842037,11592083723750340155,912925787485289142,12333870277073477855,771981267558068236,13396817257090687199,17679260299677096286,3665736626167845421,12746853112343430480,15561579185471382062,24087198613692848,4475226599635234290,5828149063411937714,9318487149427825435,9651546011482275688,16177540882904548027,1949507439729568435,2729294166782965006,3311914092645179422,9708468370962561873,16263372632613424056,6554230711082937009,7040845239056098902,12817735684872986654,207652885001608718,1058605308993089563,2163150652281916935,17673632051416993307,5504744230693986605,17702310945973036982,12387984940773136909,12383225495983021869,12745426698855358687,362270539427762401,2217039941695246]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w0,w2,w120,w4,w16,w46,w138,w508],[w197,w0,w2,w120,w4,w16,w46,w138],[w0,w516,w2,w4,w16,w46,w138],[w516,w2,w4,w16,w46,w138],[w517,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 349 [4730388275307934811,15817524799867625698,13838449089836800780,17359443630662409261,2697664707370825997,1018060229068560677,5930680968417509888,3611326150674067483,14672973576164721544,6468980744013569981,5819545707316427973,17607669427316305947,2512921928049864501,39277898894572352,13406650648051571466,17303076190932562703,16125120938282848106,8070787940584750626,11758318122383314439,4229129699822937824,16263372579683937038,12348307988019875380,16951180540435672044,12804224886007601971,833372298650173118,1954059959150883001,16262745279480900382,3665678574836456243,12820254865347699133,2169382280692493115,12914832656289172411,1011814588577079738,3985931098895883803,16167390374848999904,640283771952947889,138118321498426923,4468102023770671792,8450716434882331]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w0,w2,w4,w16,w601,w138],[w0,w2,w4,w16,w602,w46,w138],[w0,w2,w4,w16,w602,w138],[w97,w0,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 247 [2202789873656602283,16149505712335795168,1986564486790767025,13267089595426793822,13524512178956016545,615782048631294850,12388464820781755198,12745374964072049678,12852513484412035809,1963013247093333294,13740730672249134363,2169338510532006113,10066084709025374320,2169402350967241548,16263037787698870459,5502605013719050929,423819752220157126,16128285207440777243,16266776312744623666,1968549927527234224,15407343987343864347,12820252863892611509,4301011171887554091,10066156202325263071,2670083380274181088,4469297485297569003,132124187]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w0,w2,w4,w603,w16,w46,w138],[w2,w4,w603,w16,w46,w138],[w99,w2,w4,w16,w46,w138],[w0,w2,w145,w94,w4,w16,w46,w138],[w558,w0,w2,w94,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 325 [3510524071180808419,16360203265828391694,2175433109209493682,16729759824250399755,16949632429138910753,17657219084657275795,800263093033307002,12910469017616954165,4818642559715815614,2536338159778820275,4747580742918254770,3512441712707111948,2464087137296986859,12835508574961213963,9529089820150664736,16945896743874995323,3328409392765705771,14245416052983557388,4084657319361040576,12906795040264008674,16314768639736544457,15898500948257809331,16195520550348315660,7072976741081395808,5936556348881603426,2507482638878269989,7618193772826012973,16079630151000579123,13309875664084675138,13131126410760961579,12853872436169190186,14721740293006041521,185890]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w109,w0,w2,w4,w16,w46,w138],[w0,w2,w604,w94,w4,w16,w46,w138],[w0,w2,w4,w16,w46,w138,w523],[w357,w0,w2,w94,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 308 [14261865039685964469,10802832265175633488,8496974960254693861,7453990947005849429,2370482586157037115,4298205486386650662,13970744734127276770,15289148861405090784,10059689039903206994,16304123959085513135,13673154738994686625,10055143839263498440,13647749063784476914,4476592056469353099,10069242323040432779,2173588159888222754,1018009414091340714,2513222868177957419,3369269262602242846,16139494781083642894,2491312129686249554,2677600808630215403,12858598606901498395,3312886547200550702,13673140458673052437,17756781092002383656,11809179468596720941,13988403260049498594,3225365043655609376,3310757917376613134,2239813]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w357,w0,w2,w4,w16,w46,w138],[w170,w0,w2,w94,w16,w46,w138],[w0,w2,w94,w4,w124,w16,w46,w138],[w0,w2,w94,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 426 [5971504091388166842,14029477355779570630,12745181632818826944,6895872526875803842,10041147962399857597,3527058250793017870,10064360703997747426,13815548014689422114,14028958082479890632,874274656720309200,1006748866954918795,12856522454255979563,16082275927837084454,13452178568745187922,5971645544646180792,5971644678581397694,1511152713189436927,14317189007197744627,8751333883224198652,14464656816334413746,13902252203259300652,12619985840741563341,4193734417605997736,3300514788948752563,7714086503466840287,15865555525268454876,17923700554969373708,918772956674157325,12837382159045242354,3312154515809316351,6209896341185945398,3312598420390112139,2899791641783208822,10821578583183145502,13451400421148570531,13676796279713873338,12892429055838229741,1953195901461639601,3310715901633999282,18042228448862871717,16078429639406224429,16120122462505112418,18258401675164826722,8277342534207792685,1900002745287568817,11609886878327057914,12326030761330874783,5912826009885449947,16285682086673756386,3976099999048347120,16110015980220071570,16093382321354284386,2102238508658]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w95,w0,w2,w94,w4,w16,w46,w138],[w95,w0,w2,w94,w4,w46,w138],[w0,w2,w94,w4,w525,w16,w46,w138],[w0,w2,w94,w4,w16,w46,w138,w354],[w219,w0,w2,w94,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 448 [2007721271239489971,2732536104085037490,11071024303015113253,2173055134000207510,12383680045185898006,11886452493954666203,658178771922301362,10861875322259901394,15666851836220760799,12745779727947621915,16111753969795747617,1305722548588551522,4256439762805753570,12749051444082643295,2443570976111586746,16302626214127738921,11057145357545123314,14462284957483779163,17922553602699365875,10055243409892026157,14040168490899398571,13676150997891354109,10060069509306826184,8277488349102634891,13310219724776634156,16108122336001756024,15053482537956326770,18334962821317048507,10046367910016251693,7258507066380498571,4157776505309040118,6194232872767826843,6907516650705081846,12805452667948983989,12993694146055988817,2342680414488178175,12818975315513973531,13180741309271055974,3313472738972580606,11184335179021999896,14257354143292048283,16990969514316275804,15680516714855648491,17705825728853292651,14893206751209564941,12352084491991032308,18351970629482496223,5480305430804384781,1958251465624218557,7120991438081778971,13620906135655967595,3860631086731]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w308,w0,w2,w94,w4,w16,w46,w138],[w0,w2,w94,w4,w16,w422,w46,w138],[w197,w0,w2,w94,w4,w16,w46,w138],[w0,w527,w2,w4,w16,w46,w138],[w527,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 390 [15867142136167111523,7432947537517765983,17753452198249029580,13148309662009288749,17754416123374945720,13069353088327236365,13072200074731021018,10028825290780070321,17920357951692755679,16108001896108619309,4891572785722733442,11788222570932969954,15870363623770139059,2450008332692085979,9129657960068475767,16944638064568275691,2454073357651095218,10055339059671632779,15842601058927424233,3368330992182615259,3008667000012008427,9430369146097521375,11664960624312359098,1070611985669206426,1019937300341501849,13662068738622976763,9812764707509448185,4445303362190305675,5662031406187088782,15847282029339128035,807247412717677614,3114609341407277237,13189683894489292473,16798104582957514976,3755496215600688561,12903355755769250793,16805475650827447102,12734916266881387329,4269090421154362173,18144546460492796803,2203521925606787117]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w529,w2,w4,w16,w46,w138],[w0,w2,w4,w605,w46,w138],[w0,w2,w4,w339,w16,w46,w138],[w0,w2,w4,w339,w46,w138],[w0,w2,w4,w16,w46,w138,w367]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 308 [16108861206204988971,16798104582854196610,16077342597063110065,10787453396541062786,10511885444803635998,2202789847024001054,16149505712318360320,1291884283989561779,3337929334071845346,17559850054193338255,17018781090073119517,17127727588931538651,2370559532774133331,6727575020196156885,13396961709851116255,8134918394910940062,16072873811381212649,6493664129123783314,17374487413246890719,12938499215974236,6184097518690328283,10583280303992066793,16092930331324377380,1881978110696396434,13308438068623819196,18089759221548560671,15783916216133557199,13901977377773316446,10033617742384184766,18100240404614019257,18152641272998236895,12964151592462842859,10583331561798500280,10500641688487942601,4115169125570382]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w170,w472,w0,w2,w16,w46,w138],[w472,w0,w2,w4,w525,w16,w46,w138],[w472,w0,w2,w4,w16,w46,w138,w354],[w219,w472,w0,w2,w4,w16,w46,w138],[w472,w308,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 464 [2792157858680586162,14464936052624427831,2791326582210088396,11759161095614935691,16084240218607973483,15882833319403835010,17777590230592172764,13195809367521228845,13312555257062995638,4306492642159287414,14469441851271820067,15883030458643892429,7749405691704208267,16482148958031547243,11280406537097820336,3312601792319823019,16265248646459079081,14107397788864436672,12937499856553614131,10055427451656910441,1006763186592715487,10055389579219536780,12819696904866468575,10583349770403231926,13093806397517842030,13166496418173962307,3311670809334212282,18125068751634654745,12806296819951302507,3907785750600443569,14329482507931202459,7977681705688787149,10441228389844413419,6247907413603019670,14319421255237450128,10860633622465920205,13165283154337359545,6617681996414629045,13814622899036625771,7740393345365331071,7380042088029326476,10422138277502594667,8604524124229246071,6893704102646397787,11244955441971247558,3312601791994605045,11736270005460503449,7411911648647276978,11028862088660782827,10044705277693441692,16108001931908343452,164147362]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w0,w2,w4,w229,w16,w46,w138],[w2,w4,w229,w16,w46,w138],[w535,w2,w4,w16,w46,w138],[w0,w2,w4,w16,w441,w138],[w157,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 312 [1041988525428355299,4499290516932670944,1012162073770554227,14371517208236592108,16207063346441293426,121626936947973681,8120193587472609456,16072985824924188343,13241483154966840482,13897875482544746677,8845315373236351690,17429189152514202382,13092492013130150722,11736107345232573872,12879929770622000645,7862724074952647358,16144977782482869265,2163595749724986929,2162886868292449767,2202788115892826601,2193790808579627895,810846031236199401,13900746852435503963,14894225453478903488,16645333916837753081,12996240545036795569,2717273526924106565,2453467438558501668,17480144254511734796,65185609745894549,10025873862919516702,622305414380258279,8764813506583230286,46]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w157,w0,w2,w4,w16,w138],[w0,w2,w234,w4,w124,w46,w138],[w0,w2,w234,w4,w16,w46,w508],[w0,w2,w124,w16,w46,w138,w237],[w0,w2,w124,w46,w138,w237]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 355 [10029782354783585371,8764813527514025867,6571020529182202638,13308998084682859279,6805466933297688824,3310392071075532400,7651035294995443786,12295635654902950400,741724271964562143,48149542069996078,17352299953494172172,13897827027199523853,11736114560524693007,16069002457765973516,6712000482475112354,16104311541278818530,5022739600149188002,3666593247687222247,16149381490515845922,16656405729171484193,6782948973945741096,8421771848226382571,3311336730134820366,12901456081106165738,13124164512861167683,18338618153420332547,16144294704129510631,1044553690684123122,16173235640088005646,6723006929550789746,4468149198614700768,18017968072468464098,17560343786949647149,12728367863257778989,9154947163906810022,58123942753345742,7740313373172092543,12817814851121456592,6107638]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w538,w0,w2,w16,w46,w138,w237],[w95,w0,w2,w46,w138,w237],[w0,w2,w16,w46,w138,w237,w508],[w197,w0,w2,w16,w46,w138,w237],[w170,w165,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 391 [16288444264359281202,17302954976804474304,12892413920855218989,16312633801580438062,13835588148767366657,135932631163473408,4279464585873317920,2453443812861915686,2453351323741913100,5022972636953698316,2442954470122718299,14042819591211459374,1021686966643640176,4468106558835835612,2842385398635376114,1021949751679182654,13673143264813997035,16671777992342486991,13816677430007412513,2475672604650456511,2162891497330865243,16716086366335648268,537019530766065856,18095717431277125863,8947260751525949666,1027603319269243948,16413434278860480316,14533924199716302320,4367163172886295491,4878610877315803971,1023509244852552763,3730102527219451115,7203441323074878524,8963275708893522812,12948908115640955844,4340413766043450423,3707011988023657323,13165072512665202164,4270472048277138931,1060190584435652]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w0,w165,w2,w4,w16,w46,w138],[w165,w2,w4,w16,w46,w138],[w170,w253,w2,w4,w16,w46,w138],[w253,w2,w4,w16,w46,w138],[w536,w170,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 412 [16360185673642347315,16360185673675928053,2175435308232749232,17008736856535993099,825261764961071283,795818483264893109,12734222594803151583,12915958088664660368,3179121199669526206,16081853102024311838,16720790060573536354,16112484375642005057,13261952402378666993,805068949772241792,12746043792205005535,14065518719320661838,3198667121446012866,7202430511916992063,8212066771821322043,17530014396169937631,3311767364944477297,9551059455004506220,3795459136706004091,3390714009604977468,13559762073456923862,14754600581460618166,3741240268440026131,14068879367956851691,15433639543507463743,13030654508123573668,16378200100102419397,6561241840478465520,7669281482186028259,6585867694791181023,13741857624758143548,3656556479703596722,1645726720937307950,17705574484065759681,16072553168516014946,13500433983492657618,25681490412788555,14826756747138155291,12839675173939302335,4286069995089584230,10086809703736538684,7547954634011751392,10082138759157561520,16211776183368156672,70656853751151810,263250027]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w0,w2,w4,w392,w16,w46,w138],[w357,w170,w0,w2,w4,w16,w46,w138],[w537,w170,w0,w2,w4,w16,w46,w138],[w0,w2,w4,w16,w248,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 407 [7189500424556864438,3316147638160766347,7545371324172352357,13622814843367120779,16165086329297513973,13622809274758401362,66154445155655424,10045476744861517575,3311717550551027206,8074585709233598557,13023367525791817808,17924253741931676472,13310339078952807725,10055181139226267176,10086808677507791420,2932559740708584206,1092319222041808523,13311735302132394163,14464656816354606280,18125618408766093500,10019991024815225010,926671847611839247,2368931393753460162,17920072150735770335,1242054182968738096,13312555337275706331,3036142105829451967,874275204289964590,10055216547188476684,12158183672624690402,12158183700832331954,2495197271328262955,10025268658918961386,17349289687168972978,13605620266348301581,13308350344942108360,10027460414604643832,3364884601314732839,10027460745306354315,13309697224181592590,15937672638961102321,17658611037721514719,16767432337423797805,3368332674812555506,3327589143767622379,2263947]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w170,w0,w2,w4,w124,w16,w46,w138],[w170,w0,w2,w4,w124,w46,w138],[w170,w538,w0,w2,w4,w16,w46,w138],[w170,w95,w0,w2,w4,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 482 [3312498878446251505,3599255346720141788,12962168467061670059,6392264694839508920,13957130350661797557,17708410318938305797,2861105369850035501,13577840453498557003,460985687189892595,2295764854593077344,3599254612264222147,16959970372499332288,6767676785340637132,17712696783050661355,2332122877781227053,784434961005413840,7926913719232881375,13487706671009293023,12046965640610759391,14605386702993146591,1011815418390327800,16347903774376183147,11050755220596020686,17090595243073235858,6712403729441399010,16094925259145370914,2458303219741208546,866585203508382237,17348744328312640140,7710376008026623025,2246722076234793759,16079489144672605650,6727294491131913314,12889337719135797341,2328130042988539382,3438694628136715954,14042090260501230303,1011815408378911367,3310826386396027675,3297212017064215293,17451095281778763442,3310188608631238445,6918208724107985023,17573659276721922240,157065236566801933,12889085624688968112,18171451117110747020,16203824650573917681,12745375015869740728,63858997850188534,13131198953813048834,7291086669324897123,13889108045510878843,14474814447352622888,2369049594509181472,373559841838686943,3943046352667150]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w170,w0,w2,w4,w16,w46,w354],[w170,w308,w0,w2,w4,w16,w46],[w170,w0,w2,w4,w16,w46,w138,w508],[w170,w0,w2,w4,w16,w46,w508]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 350 [11389032534880172902,12961375639249674235,17924248165236603656,16937668825730522669,136829851562539238,13970339826850209283,711814129933862591,16937477337655408190,13196356210810481408,17431382860831677304,16108036665826323981,1006399822496317010,137337243255957422,6582931921256215159,2162918652198476644,16189893047340086363,8867019085091376625,16606511211601387743,17599041628480397057,904057036474719277,12865392781310326747,10586729840955143976,8240253483176636089,13988396162570976122,14826655300085812256,8246669779245604352,12839396312435520039,2337375963365191359,11690907538899399391,16197390402458430970,12962075513853999280,16943363194068590376,3038241602488151730,2359887041760731950,17789781618775428142,1021950079065570829,16077852868972904960,948722]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := [[w170,w197,w0,w2,w4,w16,w46,w138],[w170,w606,w0,w2,w4,w16,w46],[w607,w170,w0,w2,w16,w46,w138],[w170,w0,w165,w2,w16,w46,w138],[w170,w165,w2,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 417 [13372009310457953163,14171752654436035374,15851417087201113523,1047947387507695735,18148657661840999282,16999835063825464203,8248094257208855547,6582929012668122546,1079891444023130743,10046276824693868539,8583305325006235406,14246077791409475186,2440966909559171251,17500719933186959166,8083537709578800762,2441019323905847870,2323331704231682142,4450509643516686816,3675781850749526972,3727870241357937852,16768259187342712667,13450203380722229168,11877316949790817848,11991761195577441357,3772709462001534134,16410886089871737739,13308919513739347904,10074321404170580919,10030722203936416542,5238606156230341444,15861188666182634292,289491849996136676,2183949912657228260,13036574244173176683,14319133132324325198,12947853187068348615,3311886512303879095,18098908052239219647,2323281021832856543,4464140026632200187,7202659270479789120,279029928945207220,8934066643338750790,18106950754370994043,13238616838096418043,12990553636583897014,20415]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := [[w312,w170,w0,w2,w16,w46,w138],[w170,w253,w0,w2,w16,w46,w138],[w170,w253,w2,w16,w46,w138],[w536,w170,w0,w2,w16,w46,w138],[w170,w0,w2,w392,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 400 [5239054460802449635,1029270444142025742,4085684320984949899,8902258001856638076,16365672006308019003,4846791580151137089,18193694206247844732,5166675180016611812,4319760405990949726,10037787931314541451,4450932520750123878,12899154736368727599,8336231015079677492,1025625423291825843,13899159644313543612,6561240740976660027,13009858793905116749,5434274664262878645,4556593569707963828,18425966864401116662,4394172155273362530,5422267306109779195,3869665469336859827,14321383246490500187,16158341241979123919,89496633170920415,6628167646398073691,1242418434255925472,14966046361273283772,12721276694745305021,17364480145262817519,279078022228472365,13819506286745073841,18125857700742479807,16193972002020634763,2232762919974324401,10033047501642576608,17431379998856578015,10028962980270161165,10036468782077620254,10024453019030014131,3548265566984702940,3317104223279897739,3317129578086650079,4463323102073893003,4463191385590231105,778321]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := [[w357,w170,w0,w2,w16,w46,w138],[w170,w0,w2,w16,w46,w543,w138],[w537,w170,w0,w2,w16,w46,w138],[w170,w0,w2,w16,w248,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 358 [1431950874385256187,18118330893994773446,1079698492600679388,12747641140773851056,16139647118815916271,18125857700511087858,10086809704807042043,1048208395545250811,13586160009242999803,13586106342804536459,10086932366438964875,18125735039655951979,10033079559994903547,12158045691430726526,4772305058767878795,904111419165395506,2932648797133737100,1431980985461541852,10020064017424185017,12827027160614769631,10086693073704388792,10082195669305045643,16091284717780562667,14042573231226105107,17272109469231202509,16136747108487143424,10583194122884685859,13308365298999200679,3440671773912185023,11586280390543478411,10064009297801235132,13988408869638949050,12837148692222818480,18097918236283156150,10034088108158924978,7763796099823516686,10036469180396707467,10078083503797107806,18188909196343020395,7712615266220149611,3344804797779878879,13312280647020789387,1049327806]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_62 : List (List Nat) := [[w170,w0,w2,w124,w16,w46,w138],[w170,w0,w2,w124,w46,w138],[w170,w538,w0,w2,w16,w46,w138],[w170,w95,w0,w2,w46,w138],[w170,w0,w2,w16,w46,w138,w508]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_62 : LevelN true stop_T 8 stop_d_8_62 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 360 [4464395131597847371,16139611940456262624,7712617632854749987,1431981315195794144,5405955704495716025,2584863546525043579,16096496133325602292,2806552722974160675,13970301607422413643,17932710031626730952,13166488049301372977,8277742423303391430,17294912648412312288,17311269636245524541,13268694580173966443,13408306168071339510,10114343052861372086,4465921423528031007,2585015874799001522,7743078031235890686,483767700632289131,7740434530821152652,30235667933343884,18116727221918919531,12738073635311036594,7721054784307906230,15862702789791588459,17323955513229216780,14600443635294257,5449883369053255454,16144316200729070370,13403802636632590002,10118335379028178103,16154966980702510699,13022075548669031601,13105629308641877511,13814986263112252229,2849524196159725064,13742945038091927479,6566911653563358021,2162927543535738484,13889637795509551628,16171036207764142893,6773752351623749235,1079353782759]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_63 : List (List Nat) := [[w170,w197,w0,w2,w16,w46,w138],[w0,w2,w4,w124,w16,w177,w46,w138],[w0,w2,w4,w16,w177,w46,w138],[w2,w4,w124,w16,w177,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_63 : LevelN true stop_T 8 stop_d_8_63 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 425 [16972936680083028987,18125858182270006363,13312562127160074379,18101569870997486456,8494030854136069084,6565690096810982174,16176843993403208795,481901101830107073,10137857827481351998,16091658715689892043,501339297580732979,12442526075300066021,9823807414053078968,6033052250990676661,6319595236338915461,10778336246247895310,9318423836037855259,13515779362787788885,16191215474569124761,13380441581058831040,17878739978684158128,803643978102793640,16191582001683697438,6610076021151173440,3182932145119947787,13311322064549063697,1012160976353205083,10428458653472365547,4680659667227323147,12731874356168801105,12732433369488470449,12818494358035329201,14213625291409765308,10139102560906063442,18209196559814147256,12746665753109073728,16095037334930841433,3310774107812220994,13237121328587946886,4773242634362301939,6365041078721242427,8002426008402910990,3737830414659554909,16533626784648732245,12435351100952100336,8920778171407321260,12915750952237675487,123]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_64 : List (List Nat) := [[w2,w4,w16,w177,w46,w138],[w156,w0,w2,w4,w124,w16,w46,w138],[w156,w2,w4,w124,w16,w46,w138],[w156,w2,w4,w16,w46,w138],[w185,w0,w2,w4,w124,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_64 : LevelN true stop_T 8 stop_d_8_64 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 460 [805115763736943404,17600334280530865163,9923774203432275776,18354896089380403637,16112553142437778989,9358291262903144354,17895124543202676915,3737808693115601725,4176823723203596110,17527433657674937355,12345844613761790987,4464776271781081452,12761823765773111572,13371628961014567345,7017008539403111169,1433590805398992171,16265613232370190581,6257405658538253232,13057682909398023093,5427134782958033851,13095161158704387509,1307237918997310491,1104001892926873442,1277638358411972180,16275749860081865147,2237827354882131124,14218362935379848540,13171937928080900374,3842764505350521332,1592678963387670757,17862084311213558630,4463319822823219773,6288114787464308068,17358443332648558366,17387188964521518141,13741255097167496253,5900575518192696290,13913550126048878523,13976278075156067761,13050340263472266211,17391594835473087995,1497531009164112957,13052938816347482956,5886684931952908638,13842687893129534361,6107527791166500340,6143999877983368507,954159617806803925,5819265710838445388,5486480700513382959,16072868123890282725,3265201948530202850,16079326168436956965,383895946534015827]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_65 : List (List Nat) := [[w185,w0,w2,w4,w16,w46,w138],[w0,w2,w4,w124,w16,w46,w138,w183],[w0,w2,w4,w16,w46,w138,w183],[w195,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_65 : LevelN true stop_T 8 stop_d_8_65 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 428 [4279895124919694006,17640248732911191563,2962909786841009186,7069360132348145330,8989661721162330859,3269100943216729901,6705344583896021863,13124164802566251986,13106002057148447587,7281297101232664771,2518126870443199574,2676653465973763340,15189618319342191327,17749351690843061445,6043647441719625021,6108221078305385834,7223199080971629947,17777977141442707541,14420341624397017548,13267511078630196575,382898185853829626,16071907667635620944,382248674356309075,1010264290659601925,124228437257312517,5805624923850141723,12758551833485212491,5425548866990313716,12877115011281668987,18098642042933457079,9367425789652073259,39684037467566816,13267600022516402207,16182328397068750543,1222359028667395569,4463080299759010063,3314577581525950437,18000333690129944414,16081799054740751933,31554914298626403,2184918578847099733,1032152106779618091,3908550442882229740,13237407191428948048,13055380842769336244,18175973618821346484,13818501621822258252,5899767248763539398,5506578995160674784,16160672464875348044,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_66 : List (List Nat) := [[w0,w2,w4,w124,w547,w138],[w95,w0,w2,w4,w124,w46,w138],[w95,w0,w2,w4,w124,w138],[w0,w2,w4,w124,w525,w46,w138],[w0,w2,w4,w124,w46,w138,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_66 : LevelN true stop_T 8 stop_d_8_66 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 349 [5998223336073666219,2169574974245060081,2674577297635980256,12961462180180480991,17645580391103741425,13452500237517809213,16072813948171890913,16911032109917910883,17740769132711895569,16446574384615899965,11433300283872754053,5827845937177729721,6364676049450707535,702005389195141010,16266455594814734569,2209893145932576211,9610927600504273083,402014418062532485,17748933156517358398,12343095180222870845,280766119391558475,74700678397943566,13022075535705662431,17356779834688014260,500144809955777206,14605188643997574111,1010760006965000889,14284837875346178533,14541668956757179888,362831613111093700,10419480180653169552,1016676887023574784,12821993930202198496,17884884047027441147,13525534828463379261,16262809682660014987,16189034104426544626,7327174843092873648,7402498958875186143,1952097071802639979,17417405507121033774,3980603391936767805,115993030171]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_67 : List (List Nat) := [[w219,w0,w2,w4,w124,w46,w138],[w308,w0,w2,w4,w124,w46,w138],[w197,w0,w2,w4,w124,w16,w46,w138],[w401,w0,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_67 : LevelN true stop_T 8 stop_d_8_67 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 381 [364240374657507408,546911437521290510,12817403526306072329,14390331994694922465,16374513498362004660,555267355177169381,6537521177547287358,14607067729496764639,16077376645430636552,14318287576461433427,16163542268521612484,17614667887973107568,1974615067426772797,15140569418756238094,13291212628533830069,16265047040889582001,12820252919738088944,6380208671886991243,13500458936176950776,714581267890026683,16092861062416566960,16347835777457480050,7196476424702767116,12328745866115362308,4463676716105849819,512032699975786695,13957130350661797559,3737782847099438345,4466519557028462075,72221092420261108,12613946737275449051,2308713693066813222,16100527654669389305,2204353693893987667,6128995259590697104,6534974969258295793,425010921238057486,16259086473709960693,17717475800072016208,5892610221844548125,13961658855832048069,7665937292909986246,16221492335129911210,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_68 : List (List Nat) := [[w0,w2,w4,w124,w177,w46,w138],[w2,w4,w124,w177,w46,w138],[w156,w0,w2,w4,w124,w46,w138],[w156,w2,w4,w124,w46,w138],[w432,w0,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_68 : LevelN true stop_T 8 stop_d_8_68 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 487 [4681563217572937969,11815423359418156529,18407301369980384533,17542047953729161277,13794801367366330141,11664187584834297631,13596933384031035157,12379089929179225267,1282189973125611768,1115708812537350940,4464115843728096084,1419093733042300952,17708631881642883899,4464490552305103421,14390271704557674280,11073253141379349194,16103651938285367736,1087201354254943619,3332933383575523812,13623200736307377935,1119212650102275577,2823179520784457517,18235023175787280143,16347832648897374765,2303377891523706367,8304063990586686972,13276042720853111775,16734810533215616501,16139765335304668127,17073871723725451411,17695732866533790687,6273366112995338557,2169240651417956622,17372798151270995410,16256043644893204800,13898390893980676352,6170179570585308689,1519129511679221521,14928902865326837518,14321946830883982871,7790683945017547857,6532089849701997596,12784914360718484193,2030583252451718427,16114463003503104449,4679385010786925715,15653932991213854961,17959784538018059231,14708688169280326172,13975164153678798673,11808258039456320543,17412369979833311136,3313165182418526531,4466130736154599227,4464725560433827716,16074934624387462458,6536201851171575459,6710897442601173471,3339599303919137253,16544604303659629455,16538556265945727232,8788794103542060306,2186458808635161841,2157789232160838091,6464163008158092064,17561702856308496910,9607232590903528237,4463484007281319765,442]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_69 : List (List Nat) := [[w0,w2,w145,w4,w124,w46,w138],[w185,w0,w2,w4,w124,w46,w138],[w0,w2,w4,w293,w124,w46,w138],[w0,w2,w4,w124,w46,w138,w183]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_69 : LevelN true stop_T 8 stop_d_8_69 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 443 [11808172488147602938,6819539801325428572,11737986989883249317,12298242807340613109,207075551665060047,14220878420869753684,13971736206581587232,4674617725828514336,15373390132011725001,405937464471924309,6184890349051854325,15407479856762200606,16092950217030053365,12961115309020696755,4464109427293428258,6574676342507257163,6534935137003285260,10719160210509849102,8880524338990991657,3312876773602882752,2952686396418051310,4464151737298964706,11901393073325714040,2159935478306775613,17349276299505302108,874530711114266381,13992440984684863685,17461109025514922736,2370534709185885997,17461545521442151773,18065028100770444605,18281201376437844797,13237401996894595901,555284934797080500,72554431572598542,8884277420920849375,17637434056926513995,4463151059642104893,13894138117252362332,4469475042762291657,10105497555295034626,11262548597674206464,18330740100861807692,9365454091915949629,14191371358951753759,12123113519661465077,6026906644334216159,13164196838598419423,2191850668219178486,7758046253478067696,4465567380228456143,2273334817485741996,10124643421130334040,17324083288134675307,14607064886512684161,4463365246659428856,17777241407756689323,15721485829774732048,14114007127146040939,17162645001153035772,16086300761543155983,17775985072293723843,64616215463278397]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_70 : List (List Nat) := [[w195,w0,w2,w4,w124,w46,w138],[w187,w0,w2,w4,w124,w46,w138],[w0,w2,w4,w124,w422,w46,w138],[w197,w0,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_70 : LevelN true stop_T 8 stop_d_8_70 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 372 [2184760249204732389,6048579880238267889,4412948076783053582,14119030080914412768,4464566766559477978,13459783629001323848,136990735482930870,1005802385790749709,7712632849824802111,2185355084885651679,13026299576705659871,383896814505739462,17501106259348414213,4463381720374140221,770362789459976317,4465551985772712478,17334513411523805341,13237407191438239549,12889547647522568116,5349701027184474967,4469739843457692853,2158878015676072751,3673188811247136736,4464691269762932480,6673310574940386779,17318557522754461788,17127379864452615485,17395503169741644305,17347089444468644413,13330898155107044669,16167600505669820052,8617667207040432,16950970771309650139,17360600241144991234,16099812052587052349,4463077165436830579,13914311259564597484,13668734035496418809,16336013761073835450,4465817569374108097,2223404447277625511,8736409898412809761,11006687142447037937,17127307105450790942,16130487511231966869,1005122057947521715,17775866677622939884,16792143167165824061,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_71 : List (List Nat) := [[w608,w0,w2,w4,w16,w46,w138],[w0,w2,w609,w4,w16,w46,w138],[w0,w610,w2,w4,w16,w46,w138],[w0,w2,w381,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_71 : LevelN true stop_T 8 stop_d_8_71 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 303 [859112944865840667,12876267474375142158,505162822747075297,1948688512742766382,2169361366337710398,16797893407261327849,12330457626492747265,3108241177734984222,16149505712444022962,13108499401196620467,16262745279480893921,12892094475163254449,16158515110702089998,12965217816668770739,13354592413336412640,13748839525076647568,16936889256414986989,6137011196724054795,13338285065794400441,6835180778096914610,4749428103509291497,12819853977991646786,12838370696340644333,16819063780408429346,14822395431280917265,15789226589994151358,10763236882475182398,3364912095808952811,5919233105748495911,4508788420090416789,32073061]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_72 : List (List Nat) := [[w0,w2,w4,w16,w46,w138,w382],[w0,w2,w4,w16,w46,w382],[w0,w2,w4,w16,w46,w611],[w0,w549,w2,w4,w16,w46,w138],[w0,w2,w411,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_72 : LevelN true stop_T 8 stop_d_8_72 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 339 [10716629817108799195,15861098350984093726,1204627898638135312,2202788115889486635,15847281985531523296,16081951714333944846,16070447516223409921,4465811612617345010,11435307055015965230,8568503875452047422,1291883183361987001,16827451489319756258,17128565830047751953,5766084008750198786,16079508595541930729,12819783333368637155,8208124798893928941,15814142228413995838,8352275642898579687,13483226560740596574,845281716431690507,13745807117853646878,12731885812899167152,13524506170944041137,8277739607004590768,12321882300779011755,698367702579917024,1947210587383470910,17729408100729532896,13478010028765707837,13483244440915075714,17009721875598542882,12321882300779028139,16943915907219042528,8277739702441652822,436332680601296411,1947210591678438206,480]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_73 : List (List Nat) := [[w95,w0,w549,w2,w4,w46,w138],[w95,w612,w0,w2,w4,w46,w138],[w95,w0,w2,w411,w4,w46,w138],[w197,w95,w0,w2,w4,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_73 : LevelN true stop_T 8 stop_d_8_73 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 259 [11186408287244467739,1946031910918499867,1998386073199094590,16984739627984282043,10489371421299620640,16189033692115372219,16262809534303965536,12805526063404686096,1014975353644257041,6773722909943271954,16912107789161143979,1981022952204447749,16263076714117183022,12745662050906553843,13514807660840202730,1020113387186806625,71682926997322632,3048761995204537088,16323065893410466089,8867899025680556128,12335037960575616952,11161010163168227179,17128280719481642640,1360120711584277009,986303380460591872,665971897672792334,1001]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_74 : List (List Nat) := [[w0,w2,w4,w16,w261,w46,w138],[w2,w4,w16,w261,w46,w138],[w550,w2,w4,w16,w46,w138],[w0,w4,w16,w262,w46,w138],[w264,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_74 : LevelN true stop_T 8 stop_d_8_74 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 315 [6561194192830946059,1041985226845916683,16648412933210725131,1012162073767045557,16657820093213510636,1012160975279431168,16153019898419649515,12963363073793393328,11416819364193678768,12733279099181308716,1287796401760290224,6565686298908948336,13435046840337427211,16081795612671553017,13092163901047310691,3164671452518252144,13913538859317323630,16365519088335583089,6805467516541877873,5742335111044396123,8384371772208034272,16419996415615426622,13588168816896899260,8205758898253086328,18366769850962077447,15784544333503397437,17572776624468112615,17044764679409961793,16144981114669174411,13579161614584319664,13252702240125848472,14142909991056947070,12744971833561517555,12963406693334385740,378174324595905528,8598482261227212574,15505322552138298687,6807391880665938102,497374469531516400]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_75 : List (List Nat) := [[w264,w0,w2,w16,w46,w138],[w0,w2,w4,w16,w613,w138],[w266,w0,w2,w4,w16,w46,w138],[w266,w0,w2,w4,w16,w138],[w551,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_75 : LevelN true stop_T 8 stop_d_8_75 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 296 [4557068552204317787,4463595594714756415,9130899492392897359,12996014153767696363,17830284458985776965,16653763194656974675,16797868187666476471,8583458331591130737,16806996105437964251,6560408424760958579,11244962676390108971,16972878620906479596,17572773015033015179,10263705413451100168,6560634100326446171,12989988475796242655,17922270564382426549,2448201311421849633,65058066254667676,10055402369949294366,17584183422672796,537301603770590175,16077325058934422247,8205751201769765363,868618976001022750,2251362071704821595,2447550129955715250,16262752266973216999,12745396689829808816,8192806091822641342,13333910416505550619,16190980207845772208,4468099368518466481,12321882300779011755,1963008590803480800,33010610107359]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_76 : List (List Nat) := [[w0,w2,w412,w4,w16,w46,w138],[w197,w0,w2,w4,w16,w46,w354],[w0,w2,w4,w16,w346,w46,w138],[w219,w308,w0,w2,w4,w46]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_76 : LevelN true stop_T 8 stop_d_8_76 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 291 [17572870615146897067,7533309106755648443,13483244607130472671,13901132977642965944,12682676075368934078,8194048743660260874,7392260800250309403,136865128312082096,2163383348290853694,12767701624852020043,71304291066581759,17573291203329515515,648677638330707773,2159393247451395257,5412772255209835266,13970184165833538379,13920395555860381951,3314983083292423871,69438019917971759,16144973518141919083,1006760257110212752,10317214049042938684,13831644531432537022,13311438781735678651,12889779230109371323,426362850521303738,16265650412991679152,7776415296788647409,13142210560858850527,10625081253411292774,8349422038840096539,8277739595870101939,16160672460582188000,5022053147966398065,5022740699451605215,3311896346028061787,1546]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_77 : List (List Nat) := [[w0,w360,w2,w4,w16,w46,w138],[w360,w2,w4,w16,w46,w138],[w553,w2,w4,w16,w46,w138],[w0,w2,w268,w4,w16,w46,w138],[w0,w2,w268,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_77 : LevelN true stop_T 8 stop_d_8_77 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 271 [12745386716029432039,16192042330502508725,12388465097095296432,16936889257661557806,804787652637952779,13107457384785709915,8842661646185902570,17416518302609316622,12820261492533970749,12817720347612590261,1954187572992651445,16262752978058783518,8769250505710382577,6805468681382861598,16676314759253671467,12819248584626740787,7439367905874948577,4806943798920158747,4807077322648581643,16097472237541219083,8384371761578525616,9127648617554553662,12963518580513250843,7314654411343642289,13222207776194193769,11736114987395933665,16264595981345912419,3480706759221018225,12996014252161818459,16911546230015911749,16097277799435017841,16076582623223703044,543076497523]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_78 : List (List Nat) := [[w0,w2,w4,w409,w16,w46,w138],[w197,w308,w0,w2,w4,w16,w46],[w0,w2,w4,w16,w46,w433,w138],[w2,w4,w16,w46,w433,w138],[w563,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_78 : LevelN true stop_T 8 stop_d_8_78 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 319 [16094650167807647403,4806942465155877616,5023119263865379595,13745244167769600999,8842663845209160378,14895189772015558414,3310675410315922937,4463546512141215352,16076599927483472807,8720340718874376819,1367340225824244827,10080513892785560590,866062266781375627,3420228723688104927,12996014654989831793,2440769656428190533,17607767523094290497,16077289023475501837,1365487459403154608,10060069099040272864,13092162994005995659,12745386716747378912,1012002645654679733,8466609755342441307,805037314572151223,3204129766660508652,6560507782114443495,16069942892127054603,2193728970083404755,16657423087889505035,16175975052369359032,12731875951722803905,16077288712469084021,13740682272346585474,16198671536234608048,17791288955943722613,3164671452518250327,13913538859317323630,16069379062306446961,33942277587]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_79 : List (List Nat) := [[w427,w0,w2,w4,w16,w46,w138],[w427,w0,w2,w16,w46,w138],[w614,w0,w2,w4,w16,w46,w138],[w0,w2,w377,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_79 : LevelN true stop_T 8 stop_d_8_79 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 323 [13028999418186312539,16771062732202165680,1009061319665655280,3364805716262105115,8641139608304454635,6566884166800356443,4766411357427666418,10027460887045448423,874274600721178507,8009053865030836087,16070505430177188647,1040945524445679315,17315766299515548763,13310021326709951339,6576865052915628214,2162263582679178756,15266923355814194060,15847282044500909583,858793258125093934,10739707470907396273,8120747388755745067,2164893158094189579,4746991820751429810,9404621795260029707,2180842972053249682,1018009414108295657,11646772501624828459,13448289575798696361,2205054896110943949,2428032995386015451,12892443959952534421,5661555706114805294,13658079094085907170,32082877]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_80 : List (List Nat) := [[w0,w2,w4,w243,w16,w46,w138],[w0,w2,w4,w243,w46,w138],[w540,w0,w2,w4,w46,w138],[w574,w197,w0,w2,w4,w16,w46,w138],[w197,w0,w479,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_80 : LevelN true stop_T 8 stop_d_8_80 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 331 [5815602159871401691,361786283142419679,3376360523574252846,986530055998856172,16505144733956954926,16163677796107771568,10498428658954463570,10893652252494894969,2386585776979742830,17379758139127061022,17302435532765479245,1000325919742622237,6750912175221071579,635252938625863154,1386537982314098162,10398921349055659664,1291039826240215838,16798051942946931170,16081793419861209089,6582867668067420658,412680093775371483,5742194370871706800,2048340870738351327,5457161307024944412,12779909134804169028,6583032693017810149,18106072789855324945,12996052277392395764,11221893236651573954,2180098991985507483,4488806658818421948,3156381313641855311,5159235624720431938,16109743077271882103,5425601994310765076,18274876283]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_81 : List (List Nat) := [[w0,w479,w2,w4,w16,w46,w138],[w484,w197,w0,w2,w4,w16,w46,w138],[w197,w575,w0,w2,w4,w16,w46,w138],[w357,w197,w0,w2,w4,w16,w46,w138],[w197,w0,w2,w353,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_81 : LevelN true stop_T 8 stop_d_8_81 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 407 [17357075471788641803,13745180352258483997,12734403754690003168,800245800784277694,12875993029281123099,10427815605962977456,2198295065516378891,2198007496930234668,1217062081889243547,18220231670465710209,6577419315180621236,16091274266602980443,13383504915192793876,18177676294245301193,14970497786364971972,5425548118241005503,3124102991083502459,13963088577401173035,4952758600116446929,6618984256843438868,13552703081416815195,5554309755197851061,10788785617108318583,2187362821807127161,1250694070101875729,16943181375802224971,17708071139612621659,11311876764396679501,1018069359016214779,18090110863203355594,13689683912697196786,1084849333953945595,18135919332943262243,10046241642768965372,16139612150907534331,14608758724012587524,14770657934370666944,13989551743847573615,5021762673488724217,4777749407219376028,18284538602177737252,11310789912717745143,10048978683753724923,13310889633856995561,1124946613000796616,10025729226088249800]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_82 : List (List Nat) := [[w0,w2,w353,w4,w16,w46,w138],[w195,w197,w0,w2,w4,w16,w46,w138],[w197,w0,w2,w4,w454,w16,w46,w138],[w0,w2,w4,w454,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_82 : LevelN true stop_T 8 stop_d_8_82 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 374 [5616195180350450634,13268975780721123170,13595182696788704194,15122958968809466042,1147305800207563424,2364248847503128562,2364248021072396482,17920051065835270338,9292557916847459575,2849469204138806299,10049554942973373323,3225365593530670315,3528766195902000626,16079771377127715467,4465335669748530291,13263064884877167534,9741821394570744,13813844412758448923,18148376186855771637,17364505841186955042,18229246910433793597,154494557658807547,12690564285832690462,12683461185413775839,879010135776673807,16090805871810043755,5439076537049222148,1318984890961599501,16163695156025642140,6620940151828711875,707591808830096820,2159979381645238235,17459878082300206930,10408094716327229890,11274481195490897934,12684881897784734688,14174173506231908276,16164874063153158068,4469739843457692849,17720632237764660237,11244676853027656221,5827748206351818652,2165867565328755470,343621318623265503,8070925637242586446,16163542246750488327,15]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_83 : List (List Nat) := [[w0,w615,w2,w4,w16,w46,w138],[w615,w2,w4,w16,w46,w138],[w616,w2,w4,w16,w46,w138],[w0,w541,w4,w16,w46,w138],[w0,w2,w617,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_83 : LevelN true stop_T 8 stop_d_8_83 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 240 [2369093174568005863,14823008141987285771,13740682233826700734,121626936894078640,2223474687758379920,2161982750920184288,2223474692964905449,16797864479184063323,8583458331591130737,16806996105437964251,3164671452518243955,8583458331580163950,8299696409335097307,2172338029826883223,16149586375042735620,16797864655957991057,16662922225633930865,1018009414108297109,319234070211113515,1070709762820270366,15814142228420287468,16974068851439174631,540071225519420137,26586093960161630]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_84 : List (List Nat) := [[w0,w2,w617,w16,w46,w138],[w0,w2,w4,w618,w46,w138],[w0,w2,w4,w619,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_84 : LevelN true stop_T 8 stop_d_8_84 := levelStep_fast (nl := 780) (nx := stop_x_7) (decHints stop_P 106 [2202788266336001755,13218602696399762407,13252817301647920765,16310664196825278846,2209928701118651201,1949630617006710299,8206043522708662558,10511473970729900894,8208124789491230494,10657520655073705399,99031854]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ stop_d_8_6) ++ (stop_d_8_7 ++ (stop_d_8_8 ++ stop_d_8_9)))) ++ (((stop_d_8_10 ++ stop_d_8_11) ++ (stop_d_8_12 ++ (stop_d_8_13 ++ stop_d_8_14))) ++ ((stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17)) ++ (stop_d_8_18 ++ (stop_d_8_19 ++ stop_d_8_20))))) ++ ((((stop_d_8_21 ++ stop_d_8_22) ++ (stop_d_8_23 ++ (stop_d_8_24 ++ stop_d_8_25))) ++ ((stop_d_8_26 ++ stop_d_8_27) ++ (stop_d_8_28 ++ (stop_d_8_29 ++ stop_d_8_30)))) ++ (((stop_d_8_31 ++ stop_d_8_32) ++ (stop_d_8_33 ++ (stop_d_8_34 ++ stop_d_8_35))) ++ ((stop_d_8_36 ++ (stop_d_8_37 ++ stop_d_8_38)) ++ (stop_d_8_39 ++ (stop_d_8_40 ++ stop_d_8_41)))))) ++ (((((stop_d_8_42 ++ stop_d_8_43) ++ (stop_d_8_44 ++ (stop_d_8_45 ++ stop_d_8_46))) ++ ((stop_d_8_47 ++ stop_d_8_48) ++ (stop_d_8_49 ++ (stop_d_8_50 ++ stop_d_8_51)))) ++ (((stop_d_8_52 ++ stop_d_8_53) ++ (stop_d_8_54 ++ (stop_d_8_55 ++ stop_d_8_56))) ++ ((stop_d_8_57 ++ (stop_d_8_58 ++ stop_d_8_59)) ++ (stop_d_8_60 ++ (stop_d_8_61 ++ stop_d_8_62))))) ++ ((((stop_d_8_63 ++ stop_d_8_64) ++ (stop_d_8_65 ++ (stop_d_8_66 ++ stop_d_8_67))) ++ ((stop_d_8_68 ++ (stop_d_8_69 ++ stop_d_8_70)) ++ (stop_d_8_71 ++ (stop_d_8_72 ++ stop_d_8_73)))) ++ (((stop_d_8_74 ++ stop_d_8_75) ++ (stop_d_8_76 ++ (stop_d_8_77 ++ stop_d_8_78))) ++ ((stop_d_8_79 ++ (stop_d_8_80 ++ stop_d_8_81)) ++ (stop_d_8_82 ++ (stop_d_8_83 ++ stop_d_8_84)))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 stop_l_8_6) (LevelN_append stop_l_8_7 (LevelN_append stop_l_8_8 stop_l_8_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_10 stop_l_8_11) (LevelN_append stop_l_8_12 (LevelN_append stop_l_8_13 stop_l_8_14))) (LevelN_append (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17)) (LevelN_append stop_l_8_18 (LevelN_append stop_l_8_19 stop_l_8_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_21 stop_l_8_22) (LevelN_append stop_l_8_23 (LevelN_append stop_l_8_24 stop_l_8_25))) (LevelN_append (LevelN_append stop_l_8_26 stop_l_8_27) (LevelN_append stop_l_8_28 (LevelN_append stop_l_8_29 stop_l_8_30)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_31 stop_l_8_32) (LevelN_append stop_l_8_33 (LevelN_append stop_l_8_34 stop_l_8_35))) (LevelN_append (LevelN_append stop_l_8_36 (LevelN_append stop_l_8_37 stop_l_8_38)) (LevelN_append stop_l_8_39 (LevelN_append stop_l_8_40 stop_l_8_41)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_42 stop_l_8_43) (LevelN_append stop_l_8_44 (LevelN_append stop_l_8_45 stop_l_8_46))) (LevelN_append (LevelN_append stop_l_8_47 stop_l_8_48) (LevelN_append stop_l_8_49 (LevelN_append stop_l_8_50 stop_l_8_51)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_52 stop_l_8_53) (LevelN_append stop_l_8_54 (LevelN_append stop_l_8_55 stop_l_8_56))) (LevelN_append (LevelN_append stop_l_8_57 (LevelN_append stop_l_8_58 stop_l_8_59)) (LevelN_append stop_l_8_60 (LevelN_append stop_l_8_61 stop_l_8_62))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_63 stop_l_8_64) (LevelN_append stop_l_8_65 (LevelN_append stop_l_8_66 stop_l_8_67))) (LevelN_append (LevelN_append stop_l_8_68 (LevelN_append stop_l_8_69 stop_l_8_70)) (LevelN_append stop_l_8_71 (LevelN_append stop_l_8_72 stop_l_8_73)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_74 stop_l_8_75) (LevelN_append stop_l_8_76 (LevelN_append stop_l_8_77 stop_l_8_78))) (LevelN_append (LevelN_append stop_l_8_79 (LevelN_append stop_l_8_80 stop_l_8_81)) (LevelN_append stop_l_8_82 (LevelN_append stop_l_8_83 stop_l_8_84)))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 380 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w9,w0,w2,w4,w16,w46,w138],[w10,w0,w2,w4,w16,w46,w138],[w123,w0,w2,w4,w16,w46,w138],[w0,w2,w4,w16,w467,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 380) (nx := stop_x_8) (decHints stop_P 350 [12912065511410048747,12818017164363481314,3148859736039597553,17489495927325636878,12965495964538120964,16082049765482887394,15861052049857561392,15867041250304580636,16966179024838647643,13095447073536932703,17200850679425774779,14830125832529169857,12905976636443377342,3967171239563169329,16995506590611615502,12910468501892688683,3236737017592359730,15901590974805843691,3521800675045355743,16948451394814168527,3452998631604891438,4934683248478950397,1005075406798496762,3164638744964639700,1021185660816665579,14191606774145016505,1958550389799718443,12330346580020264491,15280144752029261595,1008033218152804779,1953211849255201748,13789829532550890467,17366355268319779665,13455263351788712020,12908739242952286002,18082200661510959794,813166627629247259,1993744069576818731,3362812247425149998,8006048707497732864,17538422884542624188,13492532756294271970,1975098431367742945,63533140978235678,1967899]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w75,w0,w2,w4,w16,w46,w138],[w316,w0,w2,w4,w16,w46,w138],[w84,w0,w2,w4,w16,w46,w138],[w0,w2,w4,w16,w46,w583,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 380) (nx := stop_x_8) (decHints stop_P 368 [17009580856801238571,3110838541503634987,13334642942378974195,1020912726269161698,7938494717546902199,3099288796826118939,12682957554640347918,16149400159239474698,16263026424205078963,12392487782977555120,5745444404178843116,13516881037901226686,1040141650049304975,5827432220283941559,12804493174400479927,12732433378061759153,3723071987280769202,13812447333551156092,12613104468954774266,3167146487342898015,3743910277679608579,15356696043625493787,3102011507607320816,13898879555058002974,3112759967379153598,12876180420272265998,3109205521038248946,3326987005626332942,16335892022119817907,11086574598707945008,15840582645980322779,17574058663525539675,10862443644638196696,13023202577531746041,3139114446141494709,3112597722526067675,3110592985452859147,804896108673413817,3736593467526264767,13397099066558066395,512833016074319085,18142556712585830073,16110345495944308509,5242068680293717105,8205404490894624696,34207034842750614]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w322,w0,w2,w4,w16,w46,w138],[w129,w0,w2,w4,w16,w46,w138],[w486,w0,w2,w4,w16,w46,w138],[w0,w2,w4,w16,w46,w138,w208]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 380) (nx := stop_x_8) (decHints stop_P 392 [17009581062959668779,3110838541503634987,8205306862486625779,12876248418459181754,1021146264155663250,16335839176835719863,2175487907424054166,4115784205448322779,2159827254608015849,13023202527502137608,17432549182169620117,1508915665811999499,4542786350397210291,3118775663332104976,2157423790911851278,860944813353825384,6980346214524070875,11036962638768319294,13775149999010163499,14689490429993136317,15783974025868057051,17529023102216506356,2158243738294196253,17961617024953653704,9135536393906939933,17072053777177447927,10588939002205614567,16069379040497218023,8327682439238283921,16657540561825049358,17830244703491071538,3346705716116653837,17719164263888521075,13479005064357435677,17564868381923586290,4103538263735610178,13024176012021213952,13198344863552863216,14044292870155479922,12750478551372251954,17810805218686471980,13745191736033696688,2086025290223169781,6592022868885566323,14982129260581041103,534222085156314612,1040062249596574576,11664142125756118811,3140616984069902516,14]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w2,w4,w16,w46,w138,w208],[w333,w0,w2,w4,w16,w46,w138],[w333,w2,w4,w16,w46,w138],[w505,w0,w2,w4,w16,w46,w138],[w0,w2,w120,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 380) (nx := stop_x_8) (decHints stop_P 411 [12751712207398693647,17295407923919386382,17817075339226500930,16952386421010255682,18132019776304357855,16869904598795602461,17800986668205830151,2158264219700682633,11525261887738138443,16338812246629748341,3656556479552601792,16334941837906873899,17488243377124027280,17433683468038843312,12686124689311075883,13790548785931481314,17626854932245901538,15474375818178901849,17829172577876164886,12817013879052698609,2157242617358438265,2157746618239027147,17434207248099102699,17487524901366444843,2157982617694833693,3743048808673877804,2266136478959664927,12246132069951336959,17075359450369105395,8394438958717125087,16702758085136971520,9803764558904406256,9131026164578435303,1949635059847536119,2197688309149794535,12876045446894637535,8210826415272145584,8120747359608701619,3178986921922079534,16102488586175676639,17522694649851836544,16162607555379674397,17738339466061045361,10732838052512619805,3815937281405604319,12698800419587693363,14825916072638160371,10439166699093679982,1953396932281036466,2958299542348356779,16072716572630257136,15122896159359546000,16097848389083421034,12804277685377260753,13050246403295148014,3323076498015938545,1374248842948635]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w97,w0,w2,w4,w16,w46,w138],[w0,w2,w94,w4,w16,w46,w138],[w472,w0,w2,w4,w16,w46,w138],[w0,w2,w234,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 380) (nx := stop_x_8) (decHints stop_P 352 [2158879944742742811,13958873918675491694,12807884125918376382,16264998404589990382,1977567190674447857,17203121294530372016,12961504326741340595,773997627328016878,12731371701763181232,121700663185764798,11466925359527615518,17158136422887186221,3913408377315333370,9002923504094625647,10317410032980830707,10317442219984735680,13375058192464674240,10306766750712659405,12874979862857359024,16942293248864361969,16086609321138446094,13357372421282067697,2159460490385421294,18419608100729231759,17428911995040685834,3312840326590422943,206931518181007120,13397061064063577235,11032574452228103838,8723168326583648991,14113116234806472185,10633771943975972541,17708680639783170846,15842779327640583453,13672292735115969001,11436894412369269486,17757587975056842558,16072922397908527413,1943069584447732994,3347357811863382903,9135494729510424179,14754038515754987191,1043921279663214077,1040807495133476843,3094508411232525936,3310405122763176575,16704962516923572273,0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w0,w2,w16,w46,w138,w237],[w170,w0,w2,w4,w16,w46,w138],[w170,w0,w2,w16,w46,w138],[w0,w2,w4,w124,w16,w46,w138],[w0,w2,w4,w124,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 380) (nx := stop_x_8) (decHints stop_P 437 [499903803011686364,8299280446046565619,18286972797846298347,6980430304915523085,16971267604000148984,3310252576130391838,17806928843059687537,12695417463480967095,13920058081750494014,16225892707610727135,214130773451792171,157061627918474254,1309976508682142303,3312832241548272351,13608768579254663474,4053062555013135811,14955108269209926656,3380925682138542904,13848529284363042863,3422102600017183485,17361007191690706608,8137643899176807401,8227496436454870763,17800797343457619440,18168329803134378541,3314406195735689159,3665687301930016515,17307055154486521331,16096760002054905717,11758328199033386802,8498344186634768107,2818687735260253791,16120949291802915295,17824969080094816689,8601597073230880514,15217083437035500255,17522933785709194736,12340412870829294303,3310908593676868447,17600875708919820052,17686812182704772141,9867874138271905027,9358366874590458869,13617655878725417456,12340420105504231119,4752965202049507308,18067792667254447019,12979165153837296449,18353816451348176650,14552796539524187181,16095121668960902427,16095027059324983281,12747732533372450066,6576064302153138401,11331865429262402655,5971499806838862265,1956020122333082032,18282720226040828639,4548175035607818049,8443675712184200697,2808648437852928111,2160744719162382015,12817185294693556041,4755155595064778235,12979333727580856283,18281271155694090653,15757916653934092097,16095123541473566197,3312027407895352082,18203795395919699395,16137855410087384365,659264943298572386]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w0,w2,w4,w16,w46,w547,w138],[w538,w0,w2,w4,w16,w46,w138],[w95,w0,w2,w4,w16,w46,w138],[w95,w0,w2,w4,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 380) (nx := stop_x_8) (decHints stop_P 332 [2202789873656602283,7124443007257619227,12819810916114316803,12685146733280345793,3310622815884611082,12961618173402749766,1005676819797479857,1986121046896286666,3312726928900809143,1053202313599052118,7362815756195654124,11058885870218387353,16100906905332310751,11664915387077278050,9151852340113945013,13452423739381259762,2205270344451603133,5886686140332621232,17803537607595782889,2169495927476154925,1957688281129818889,13745464010482541279,13740730672503438001,2246763733373271729,2209984156779901364,8006139202633922747,4469991659608924603,12370031497872875179,7489962134281956249,475586186680675867,2169458460265749310,648995191027073465,7124443673511704846,1968901771262341565,1964122971224040159,14559570938236174768,16786128702776565675,16134741560075992985,16117066928128261297,18203794943873039520,11060781371066403341,9380421533218919161,171178338431711]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w0,w2,w4,w525,w16,w46,w138],[w0,w2,w4,w16,w46,w138,w354],[w219,w0,w2,w4,w16,w46,w138],[w308,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 380) (nx := stop_x_8) (decHints stop_P 385 [13596612765609735339,8102783932774944245,8585881754214167263,12963406693332529584,16104529061169772730,9135530349736983984,12383506970732862215,12963570905442529503,6281948940337671038,16108243301862936247,3312712468877850882,8679245134861297511,13187014814015025166,7569980031236796017,5899484732635275195,3106201576914258877,16913676178125688347,507411915642954161,1993717960704519195,11542151946888656767,16076567067967479926,17419554892329106034,1953279894693287213,16076579028127843303,3098951651082484850,17357132460187906272,12748285777494993165,40691026700955662,8884383030604140059,1946030560270139055,2163833710096136432,1049584642619734711,1007326996096725019,16793343011921570793,17294299425931198576,16176559768455864093,8575328796124508273,35310676099930907,2197601449161913063,1043348489817481003,16102597922284234732,10441344459670942082,12820253796390007015,12986989299385818949,2209928711623782881,12747345798399467035,3347922707686486497,1960523728978322143,2197038497237493534,7635679]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := [[w0,w2,w4,w16,w422,w46,w138],[w0,w2,w4,w16,w46,w138,w508],[w197,w0,w2,w4,w16,w46,w138],[w606,w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 380) (nx := stop_x_8) (decHints stop_P 389 [13677677558952735963,3310399842233945589,9430382276789532504,15789042943816742775,2162609491412769655,15814368595768475335,16144968303490096025,8683748766868246129,13375675362344272607,1598197836797406840,2196119644798386329,7351476994911865,11483324860785987711,3102578518647758616,16851062631990570489,16856020914894765490,16798430878750187200,16120620383404428786,17978144174103198498,282014899712407597,9430428230648004729,9116094412582624157,9430425673855900025,3310588687723393727,15792779387876794153,5273150898127384556,18353030409278058975,6879580442834458925,10583328479765338884,13416121025438486137,382704752641648893,18212443669146880240,2159141053032556573,8989712402747612971,3386948412870635483,3421099487172468154,351808136947671802,1122257843343274224,14409850707533836531,2751123584166413023,824966906056280329,17503125162185731575,16080980410550429997,9048540735043566738,16969210117288160286,12819488840273289079,8188352271777148401,296716071580264343,10511435457277061406,8208124785098192670,10873728645686550318,7]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := (((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ stop_d_9_3)) ++ ((stop_d_9_4 ++ stop_d_9_5) ++ (stop_d_9_6 ++ (stop_d_9_7 ++ stop_d_9_8))))
set_option maxRecDepth 16384 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 stop_l_9_3)) (LevelN_append (LevelN_append stop_l_9_4 stop_l_9_5) (LevelN_append stop_l_9_6 (LevelN_append stop_l_9_7 stop_l_9_8))))
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 38 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w0,w2,w4,w16,w46,w138]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 38) (nx := stop_x_9) (decHints stop_P 50 [3455371346754608876,13112018946600460795,17388351924071690639,3386987210236645234,10664168981172321976,14194026216359743467,5744059162102566891,16354346812767720693,133000362261311]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17359687716890620466
def wit : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [0, 11]⟩, ⟨.and, [12, 4]⟩, ⟨.or, [2, 13]⟩, ⟨.not, [10]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 19) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_133795__k13

theorem PEqualNP.Outside.V_meta_133795__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17359687716890620466 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17359687716890620466 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133795__k13.upper, PEqualNP.Outside.V_meta_133795__k13.lower⟩
