import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129119__k13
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
def w17 : Nat := 18374966859414961920
def w18 : Nat := 9982943851654580874
def w19 : Nat := 12297828652328593920
def w20 : Nat := 18384537154654240546
def w21 : Nat := 18446462603027742720
def w22 : Nat := 281251638476748
def w23 : Nat := 15924971278159633664
def w24 : Nat := 2521735193111232716
def w25 : Nat := 2450239449498451916
def w26 : Nat := 6872211557990727680
def w27 : Nat := 12252792656044403200
def w28 : Nat := 17063294343811235788
def w29 : Nat := 12288259087233755784
def w30 : Nat := 14757451334060670924
def w31 : Nat := 6872222553107008000
def w32 : Nat := 12249977906276641280
def w33 : Nat := 15996729581713214668
def w34 : Nat := 6872295447291972684
def w35 : Nat := 71776995251257548
def w36 : Nat := 6872316011595390720
def w37 : Nat := 14771750482783227084
def w38 : Nat := 6872316338012905292
def w39 : Nat := 12297829236444146312
def w40 : Nat := 11574532434114445292
def w41 : Nat := 6872232448711660288
def w42 : Nat := 12249978052305529378
def w43 : Nat := 12259548055487031808
def w44 : Nat := 12297641735351828480
def w45 : Nat := 723390690314813440
def w46 : Nat := 18422817605466914560
def w47 : Nat := 11574438692158220970
def w48 : Nat := 18420003585843593130
def w49 : Nat := 18446742978492890880
def w50 : Nat := 187647121205930
def w51 : Nat := 17361652519204354810
def w52 : Nat := 1085086035472220160
def w53 : Nat := 14771525306237779968
def w54 : Nat := 17361376567555522560
def w55 : Nat := 18432388630850633676
def w56 : Nat := 11574427516653314176
def w57 : Nat := 72056494543077120
def w58 : Nat := 723577607291578880
def w59 : Nat := 17361656943020670720
def w60 : Nat := 18229726647571775436
def w61 : Nat := 280375465148160
def w62 : Nat := 17063275652113559244
def w63 : Nat := 12297642465496268970
def w64 : Nat := 12249978636421081770
def w65 : Nat := 11574437962013780480
def w66 : Nat := 17361640450346250240
def w67 : Nat := 14771806557876256716
def w68 : Nat := 14699750063333179596
def w69 : Nat := 11574427697041940650
def w70 : Nat := 18384537008625352448
def w71 : Nat := 14766965408178031820
def w72 : Nat := 14699974363705298124
def w73 : Nat := 18446687779573189836
def w74 : Nat := 15925008661554986752
def w75 : Nat := 71776265106817058
def w76 : Nat := 18374967005443850018
def w77 : Nat := 15986934255957377024
def w78 : Nat := 18437172829282500352
def w79 : Nat := 48038393173158570
def w80 : Nat := 16131837570565786828
def w81 : Nat := 18401706982208700160
def w82 : Nat := 11529495424217972480
def w83 : Nat := 3674993371882992384
def w84 : Nat := 17207390840222969548
def w85 : Nat := 18446649520004508160
def w86 : Nat := 6196671613727866880
def w87 : Nat := 3689292520605548544
def w88 : Nat := 71776119077928960
def w89 : Nat := 18446743854666219468
def w90 : Nat := 18446518678120772352
def w91 : Nat := 18389322083230547712
def w92 : Nat := 18432332555757604044
def w93 : Nat := 3689348595698578176
def w94 : Nat := 11574532107696930720
def w95 : Nat := 47850746051952640
def w96 : Nat := 14757432642362994380
def w97 : Nat := 6125175870115086080
def w98 : Nat := 6196747256691901644
def w99 : Nat := 12297791853048793224
def w100 : Nat := 47851476196393130
def w101 : Nat := 47851330167505032
def w102 : Nat := 18374779942438196480
def w103 : Nat := 66991920646062284
def w104 : Nat := 1083695153262759680
def w105 : Nat := 15982430432990658508
def w106 : Nat := 6144317044709195724
def w107 : Nat := 13522676909374845696
def w108 : Nat := 1085102528146640640
def w109 : Nat := 18374967589559402410
def w110 : Nat := 18432201129758315844
def w111 : Nat := 14355223815585792
def w112 : Nat := 3675143635608845226
def w113 : Nat := 9838301035402668714
def w114 : Nat := 18432107379212156928
def w115 : Nat := 9757796331596458
def w116 : Nat := 12297641881380716578
def w117 : Nat := 12288259233262643882
def w118 : Nat := 9847833801217706154
def w119 : Nat := 12297679118747181568
def w120 : Nat := 2450145844981181098
def w121 : Nat := 18422818189582466952
def w122 : Nat := 18374686483949813760
def w123 : Nat := 18374910784321932288
def w124 : Nat := 17361588498421825728
def w125 : Nat := 18413248186400964522
def w126 : Nat := 1085366410937368320
def w127 : Nat := 11529401965729589760
def w128 : Nat := 45036726428631210
def w129 : Nat := 6845564893685372160
def w130 : Nat := 12288221703838402696
def w131 : Nat := 723401685431093760
def w132 : Nat := 11574426966897500160
def w133 : Nat := 17216960989433360076
def w134 : Nat := 2459565730465718784
def w135 : Nat := 6148914326164296960
def w136 : Nat := 17361657973812822000
def w137 : Nat := 17361377598347673840
def w138 : Nat := 14757170958595522764
def w139 : Nat := 9847833655188818056
def w140 : Nat := 2449995581255328256
def w141 : Nat := 9570295239278626
def w142 : Nat := 2459528347070365696
def w143 : Nat := 18446500132451983906
def w144 : Nat := 37529424241186
def w145 : Nat := 12249790989299875840
def w146 : Nat := 186916976765440
def w147 : Nat := 14766965554206919918
def w148 : Nat := 18446463333172183210
def w149 : Nat := 730144440490
def w150 : Nat := 18398611856975790080
def w151 : Nat := 17216923606038006988
def w152 : Nat := 14757432788391882478
def w153 : Nat := 3674937296789962752
def w154 : Nat := 56075093029632
def w155 : Nat := 14700029562624999168
def w156 : Nat := 18229723555195321596
def w157 : Nat := 868082074056920076
def w158 : Nat := 18378344610675883788
def w159 : Nat := 57421771435671756
def w160 : Nat := 18442521884633399280
def w161 : Nat := 11719107999768421026
def w162 : Nat := 18419899089289257120
def w163 : Nat := 18446727516610621680
def w164 : Nat := 18442505391958978800
def w165 : Nat := 1080880403494997760
def w166 : Nat := 16927600444109941482
def w167 : Nat := 4919131752989213764
def w168 : Nat := 13889313184910721216
def w169 : Nat := 6148820867675914240
def w170 : Nat := 18084767257870336000
def w171 : Nat := 18370463191067066096
def w172 : Nat := 17213020425657839328
def w173 : Nat := 275951648832250
def w174 : Nat := 17215835218375274218
def w175 : Nat := 66992066674950382
def w176 : Nat := 18422818335611355050
def w177 : Nat := 17149969068787297792
def w178 : Nat := 17578658688232845552
def w179 : Nat := 3688504376926679856
def w180 : Nat := 14754017507706719424
def w181 : Nat := 18446650250148948650
def w182 : Nat := 67555025218437360
def w183 : Nat := 1519143629599604736
def w184 : Nat := 18446462602775101440
def w185 : Nat := 6148914691236495360
def w186 : Nat := 18429010879589711808
def w187 : Nat := 9838263507410061448
def w188 : Nat := 18446744069414584320
def w189 : Nat := 18446744073456906480
def w190 : Nat := 18445055227891548160
def w191 : Nat := 18446744072277895850
def w192 : Nat := 18446744073709529770
def w193 : Nat := 281470681787050
def w194 : Nat := 23925373278289920
def w195 : Nat := 19365474966228172
def w196 : Nat := 18446744070272450560
def w197 : Nat := 3684563667122271010
def w198 : Nat := 18446744073709486080
def w199 : Nat := 18422818335611289600
def w200 : Nat := 9857403804399208584
def w201 : Nat := 18422537230001766400
def w202 : Nat := 18446744070846218240
def w203 : Nat := 18446744073703915520
def w204 : Nat := 18422818700683509760
def w205 : Nat := 18422818699257490090
def w206 : Nat := 1085367506069793450
def w207 : Nat := 18085048728383651840
def w208 : Nat := 14467963923993233544
def w209 : Nat := 12297923203170304000
def w210 : Nat := 18446744073456844800
def w211 : Nat := 14757320200051787912
def w212 : Nat := 71776119076945920
def w213 : Nat := 18446650250064734890
def w214 : Nat := 12321754755498683050
def w215 : Nat := 9857404096456984712
def w216 : Nat := 23925738098196480
def w217 : Nat := 18412967080791375872
def w218 : Nat := 18446744073703959210
def w219 : Nat := 33776992912583338
def w220 : Nat := 1431633920
def w221 : Nat := 18412967080791397632
def w222 : Nat := 18446744073701687296
def w223 : Nat := 18422724877122972330
def w224 : Nat := 8608349214746279936
def w225 : Nat := 6124895494649937920
def w226 : Nat := 14757170082422194176
def w227 : Nat := 18446744071705233544
def w228 : Nat := 18446462598732840960
def w229 : Nat := 4294901760
def w230 : Nat := 23925373025976320
def w231 : Nat := 15987084373654341768
def w232 : Nat := 6148820866244280320
def w233 : Nat := 9862188879004403848
def w234 : Nat := 15987084372222707848
def w235 : Nat := 15963159000628365448
def w236 : Nat := 18413117198488340616
def w237 : Nat := 18446612718720419976
def w238 : Nat := 18432388630850568192
def w239 : Nat := 9838113389713096704
def w240 : Nat := 18446462601596108800
def w241 : Nat := 8608480567731093504
def w242 : Nat := 18446612720606808200
def w243 : Nat := 14974187289516638208
def w244 : Nat := 17348130476094714048
def w245 : Nat := 12297829383904668330
def w246 : Nat := 9838263507123734664
def w247 : Nat := 18413248040376532872
def w248 : Nat := 18422724877111831210
def w249 : Nat := 18429010931129319372
def w250 : Nat := 18446744069987246626
def w251 : Nat := 3399973773903864354
def w252 : Nat := 13527405908887011328
def w253 : Nat := 14757395257822316680
def w254 : Nat := 18374686483963235532
def w255 : Nat := 6124895494654411844
def w256 : Nat := 18374686483954287684
def w257 : Nat := 12297923204601937920
def w258 : Nat := 18085048728383713520
def w259 : Nat := 18446744072850558156
def w260 : Nat := 14829659269150640264
def w261 : Nat := 18422818335359037600
def w262 : Nat := 18445336677098516720
def w263 : Nat := 23925377315351210
def w264 : Nat := 4294945450
def w265 : Nat := 24206843702149120
def w266 : Nat := 24206843702192810
def w267 : Nat := 23925377315307520
def w268 : Nat := 14738029784286647552
def w269 : Nat := 3689573991001008810
def w270 : Nat := 17578675245314931450
def w271 : Nat := 3689292521750855680
def w272 : Nat := 14738029784286625792
def w273 : Nat := 14757170082708520960
def w274 : Nat := 4557417642850198050
def w275 : Nat := 18427378598742204962
def w276 : Nat := 3708714289417333418
def w277 : Nat := 18441902703537457288
def w278 : Nat := 3684507446000353280
def w279 : Nat := 6148914689804861440
def w280 : Nat := 18446556426582753280
def w281 : Nat := 17216886076613765802
def w282 : Nat := 18446744070273564672
def w283 : Nat := 18422818332179837730
def w284 : Nat := 14757320200119158920
def w285 : Nat := 18446650249862621866
def w286 : Nat := 18422537230006275276
def w287 : Nat := 18427378598742196224
def w288 : Nat := 4991470822020695108
def w289 : Nat := 18446744072648445132
def w290 : Nat := 4919131753275540548
def w291 : Nat := 14738254669346950280
def w292 : Nat := 18422537229749452800
def w293 : Nat := 3689330050012946978
def w294 : Nat := 14762236627709132800
def w295 : Nat := 18445320141474427120
def w296 : Nat := 24206847997050880
def w297 : Nat := 11068102738362092748
def w298 : Nat := 15987159431071172744
def w299 : Nat := 12321754755499010730
def w300 : Nat := 18446744072283466410
def w301 : Nat := 18446744069420154880
def w302 : Nat := 2464350951099802146
def w303 : Nat := 18422818696394178560
def w304 : Nat := 24206843707763370
def w305 : Nat := 23925375889287850
def w306 : Nat := 18374967953205537450
def w307 : Nat := 18446744069431296000
def w308 : Nat := 6148820869107591850
def w309 : Nat := 18446744073625316010
def w310 : Nat := 18084954904991541930
def w311 : Nat := 6125176965331724970
def w312 : Nat := 18374966858000018090
def w313 : Nat := 71776121930099370
def w314 : Nat := 18446744072850505728
def w315 : Nat := 6148914690950186052
def w316 : Nat := 12614488731346250410
def w317 : Nat := 17197745778478219178
def w318 : Nat := 18389323178446072490
def w319 : Nat := 3435973836
def w320 : Nat := 13527593556008217258
def w321 : Nat := 18422724875982121642
def w322 : Nat := 18446462599591821312
def w323 : Nat := 18446462600164474880
def w324 : Nat := 18374686483963183104
def w325 : Nat := 18422724877127428778
def w326 : Nat := 6148820867675931716
def w327 : Nat := 18446462601427681280
def w328 : Nat := 18446744072109468330
def w329 : Nat := 12297641735705526272
def w330 : Nat := 18446462601966649344
def w331 : Nat := 19140590479671364
def w332 : Nat := 18422818335359037680
def w333 : Nat := 5787213827046113280
def w334 : Nat := 187647289633450
def w335 : Nat := 18389323174739386914
def w336 : Nat := 18442521948806246640
def w337 : Nat := 8589340267884257826
def w338 : Nat := 17721934970361016560
def w339 : Nat := 3689348814456693282
def w340 : Nat := 3689405109737252454
def w341 : Nat := 12321755120571230890
def w342 : Nat := 18413117198492797064
def w343 : Nat := 18412967080795832320
def w344 : Nat := 18427322304605847552
def w345 : Nat := 17216961134316941038
def w346 : Nat := 18413248040372076424
def w347 : Nat := 14974412466062085324
def w348 : Nat := 13889326430589865164
def w349 : Nat := 1085102592571146240
def w350 : Nat := 18413248040372011008
def w351 : Nat := 33495522236366848
def w352 : Nat := 8574853692509913088
def w353 : Nat := 9838394858963249834
def w354 : Nat := 4919056694140731392
def w355 : Nat := 1229764173535182848
def w356 : Nat := 1085102592318504960
def w357 : Nat := 361695345157406720
def w358 : Nat := 11068027679513610376
def w359 : Nat := 10199958851135834248
def w360 : Nat := 5787125522602721280
def w361 : Nat := 10344644715727063176
def w362 : Nat := 17361376567808163840
def w363 : Nat := 9871759028214794376
def w364 : Nat := 8608480566299468322
def w365 : Nat := 18446650248717314730
def w366 : Nat := 10344636989198796936
def w367 : Nat := 16927604859336322798
def w368 : Nat := 8608480567613223024
def w369 : Nat := 9838263507982715016
def w370 : Nat := 12297641736783462400
def w371 : Nat := 18374966859428331468
def w372 : Nat := 18446744073187421934
def w373 : Nat := 12297829379609766570
def w374 : Nat := 62205969867538432
def w375 : Nat := 940407897409257472
def w376 : Nat := 12297923206033615530
def w377 : Nat := 17361658038237327600
def w378 : Nat := 1085102592537460736
def w379 : Nat := 17506336176266604784
def w380 : Nat := 18446462599305494528
def w381 : Nat := 17361658038237328114
def w382 : Nat := 18446500128729735714
def w383 : Nat := 2521771846362145314
def w384 : Nat := 15987178197214887936
def w385 : Nat := 2459565880216855074
def w386 : Nat := 3399988123389600290
def w387 : Nat := 15046770299805683920
def w388 : Nat := 3689348814455579170
def w389 : Nat := 18446744070559908932
def w390 : Nat := 18446462601882435584
def w391 : Nat := 1145324612
def w392 : Nat := 18446744072277852160
def w393 : Nat := 6124988953138320640
def w394 : Nat := 15987159432502824140
def w395 : Nat := 3722300620
def w396 : Nat := 9838338564826909900
def w397 : Nat := 18446744071705251020
def w398 : Nat := 6872228114921226240
def w399 : Nat := 12297923206033571840
def w400 : Nat := 18374686481097687040
def w401 : Nat := 18446744070492537924
def w402 : Nat := 14757320198973851784
def w403 : Nat := 3689330049743462946
def w404 : Nat := 6124988953138298880
def w405 : Nat := 18422818700683575210
def w406 : Nat := 14468034567615334600
def w407 : Nat := 3978686326155715106
def w408 : Nat := 18431262713763659720
def w409 : Nat := 18446683364346808520
def w410 : Nat := 18430981479305052160
def w411 : Nat := 17723071912712929280
def w412 : Nat := 68961369310167040
def w413 : Nat := 3689330050029789730
def w414 : Nat := 18422818331321958400
def w415 : Nat := 4289396650
def w416 : Nat := 12659530246579202730
def w417 : Nat := 17361553176863419050
def w418 : Nat := 18446650245854046890
def w419 : Nat := 281105609588650
def w420 : Nat := 14738254668489084040
def w421 : Nat := 18422762114489437320
def w422 : Nat := 18446687778141538440
def w423 : Nat := 18422593451123684130
def w424 : Nat := 18446518895732466210
def w425 : Nat := 14757451551958674090
def w426 : Nat := 14738029784001413120
def w427 : Nat := 18441902704967994572
def w428 : Nat := 18446462966668328960
def w429 : Nat := 2863311530
def w430 : Nat := 6148895926524396612
def w431 : Nat := 18446687775278288076
def w432 : Nat := 18422818332179824640
def w433 : Nat := 17216961134316923562
def w434 : Nat := 3689292524041469952
def w435 : Nat := 18441902704963485696
def w436 : Nat := 18422537226570301440
def w437 : Nat := 13527612320434006698
def w438 : Nat := 17578661999602102512
def w439 : Nat := 14738029784859279360
def w440 : Nat := 14757170083281174528
def w441 : Nat := 3689348813882916864
def w442 : Nat := 3689348818177818624
def w443 : Nat := 12659524727630441130
def w444 : Nat := 4551506595592942370
def w445 : Nat := 14757395259826621644
def w446 : Nat := 14757395255531719884
def w447 : Nat := 24206843707453680
def w448 : Nat := 14974415777431342284
def w449 : Nat := 13889313185112837324
def w450 : Nat := 18084954905075755690
def w451 : Nat := 18441958925232032972
def w452 : Nat := 19140593910074572
def w453 : Nat := 18446744072846049280
def w454 : Nat := 1084817806174587916
def w455 : Nat := 4293840076
def w456 : Nat := 18441902704110128332
def w457 : Nat := 19365478397693132
def w458 : Nat := 18422537225712435200
def w459 : Nat := 4289331200
def w460 : Nat := 75059993789508
def w461 : Nat := 4919056694140748868
def w462 : Nat := 4919281870686178508
def w463 : Nat := 18446650249896304800
def w464 : Nat := 187648552839850
def w465 : Nat := 13527687379282471594
def w466 : Nat := 17578666414828482800
def w467 : Nat := 18374873400939948680
def w468 : Nat := 6148914691152302160
def w469 : Nat := 18374967954379960560
def w470 : Nat := 14974339614776264840
def w471 : Nat := 4557407708658213410
def w472 : Nat := 17216979897311035392
def w473 : Nat := 13527687379568754688
def w474 : Nat := 15987159431071190220
def w475 : Nat := 62206846040867020
def w476 : Nat := 15987159428780575948
def w477 : Nat := 17216979900174303232
def w478 : Nat := 18413248332429852620
def w479 : Nat := 18446687777568902348
def w480 : Nat := 6149046042789727436
def w481 : Nat := 18374967950353367040
def w482 : Nat := 14757451550813323264
def w483 : Nat := 225177977081036
def w484 : Nat := 225176545447116
def w485 : Nat := 17216979899601649664
def w486 : Nat := 18374967735588290508
def w487 : Nat := 8608405508882637346
def w488 : Nat := 18389322302272765730
def w489 : Nat := 6149102338357701290
def w490 : Nat := 18374967954631622570
def w491 : Nat := 71777214277877760
def w492 : Nat := 4919056696431380616
def w493 : Nat := 6148820870539225770
def w494 : Nat := 14757395256676992068
def w495 : Nat := 18446744069414636748
def w496 : Nat := 6124895494654394368
def w497 : Nat := 6124988953142777156
def w498 : Nat := 10127619782104352904
def w499 : Nat := 5497844305241064516
def w500 : Nat := 18398799504096996010
def w501 : Nat := 18446744072266754730
def w502 : Nat := 4919131755279828036
def w503 : Nat := 18084767257701908480
def w504 : Nat := 5787125525213347840
def w505 : Nat := 6148820870539182080
def w506 : Nat := 23925373037117440
def w507 : Nat := 18084954904823070720
def w508 : Nat := 12321754752646840320
def w509 : Nat := 14699749187445085440
def w510 : Nat := 18374686480527261696
def w511 : Nat := 281470850214570
def w512 : Nat := 6148895926238069828
def w513 : Nat := 18374686483960954880
def w514 : Nat := 71776119066787840
def w515 : Nat := 15987028079231631360
def w516 : Nat := 8608443037161553920
def w517 : Nat := 6148914690950168576
def w518 : Nat := 12297829383618341546
def w519 : Nat := 18446744073423202986
def w520 : Nat := 1431651396
def w521 : Nat := 23925665083752516
def w522 : Nat := 18446725307565797102
def w523 : Nat := 6148914690091188224
def w524 : Nat := 3689292524041522380
def w525 : Nat := 71776122500533452
def w526 : Nat := 18446462602168762368
def w527 : Nat := 18446462603027795148
def w528 : Nat := 48038393164245674
def w529 : Nat := 57646071794420940
def w530 : Nat := 18374966855992357632
def w531 : Nat := 18446650249003641514
def w532 : Nat := 18374873399785728512
def w533 : Nat := 3746769709148602368
def w534 : Nat := 1229782939392606208
def w535 : Nat := 9982941644041390216
def w536 : Nat := 6143003643709773124
def w537 : Nat := 6148914690882815044
def w538 : Nat := 12659524724935600810
def w539 : Nat := 18422818335600213930
def w540 : Nat := 9838263506551081096
def w541 : Nat := 57421771439014092
def w542 : Nat := 6124989318126653520
def w543 : Nat := 18422818700599687930
def w544 : Nat := 225176747560140
def w545 : Nat := 71776849222041770
def w546 : Nat := 18429010879590498252
def w547 : Nat := 18446674533894048972
def w548 : Nat := 18428729679491629056
def w549 : Nat := 6148891511298016324
def w550 : Nat := 18086450584403049210
def w551 : Nat := 6124989316784455680
def w552 : Nat := 18422537228575703040
def w553 : Nat := 23925374452039680
def w554 : Nat := 18446725308711104238
def w555 : Nat := 4919131752989196288
def w556 : Nat := 15986934255671050240
def w557 : Nat := 18446462601023455232
def w558 : Nat := 8608472841084956784
def w559 : Nat := 6148909172203540560
def w560 : Nat := 9838394858963241096
def w561 : Nat := 1085097073538173450
def w562 : Nat := 17216698429492559872
def w563 : Nat := 18446462599019167744
def w564 : Nat := 4008636142
def w565 : Nat := 16204214169021509358
def w566 : Nat := 281470681743360
def w567 : Nat := 15986934252235128832
def w568 : Nat := 18446744073136832512
def w569 : Nat := 3722248192
def w570 : Nat := 2459809817179455488
def w571 : Nat := 281470681752098
def w572 : Nat := 15987178193492639744
def w573 : Nat := 2459809817752117794
def w574 : Nat := 18446462599878148096
def w575 : Nat := 17723336826295808240
def w576 : Nat := 5714861512335508548
def w577 : Nat := 4629775476863288388
def w578 : Nat := 18446744069414628010
def w579 : Nat := 3978648796731473920
def w580 : Nat := 792363097690933770
def w581 : Nat := 1085099281151364108
def w582 : Nat := 4294954188
def w583 : Nat := 17361654726817545468
def w584 : Nat := 18446518892869189632
def w585 : Nat := 18446687779573137408
def w586 : Nat := 14757395255531667456
def w587 : Nat := 14738254669346963370
def w588 : Nat := 18422801799987261600
def w589 : Nat := 17339139675023015850
def w590 : Nat := 18445320141726740720
def w591 : Nat := 1083678660588339200
def w592 : Nat := 17361658016762494970
def w593 : Nat := 18446744069414649770
def w594 : Nat := 18422818331322023850
def w595 : Nat := 14757451553103989964
def w596 : Nat := 14757170082422246604
def w597 : Nat := 18422537230001831850
def w598 : Nat := 6149102336926067370
def w599 : Nat := 6149102338273505520
def w600 : Nat := 12659353637523947520
def w601 : Nat := 71776849222369450
def w602 : Nat := 18446744072850540680
def w603 : Nat := 3689423872731381760
def w604 : Nat := 3689330053465746090
def w605 : Nat := 18446650249289959560
def w606 : Nat := 12297829383618359022
def w607 : Nat := 18446650246712992290
def w608 : Nat := 18389322302270537472
def w609 : Nat := 14757320200978148010
def w610 : Nat := 71777214293606640
def w611 : Nat := 1085102592318507530
def w612 : Nat := 18446556426335703120
def w613 : Nat := 1085279201373760170
def w614 : Nat := 18446744070559891456
def w615 : Nat := 940421143088401420
def w616 : Nat := 18446744069700911104
def w617 : Nat := 68962400102318320
def w618 : Nat := 14829734327999122636
def w619 : Nat := 14468038982841715916
def w620 : Nat := 71777214283448320
def w621 : Nat := 17216979899601702092
def w622 : Nat := 4919056696431398092
def w623 : Nat := 18422818700672433920
def w624 : Nat := 6076574518398440532
def w625 : Nat := 15987159430212157440
def w626 : Nat := 1229764174680489984
def w627 : Nat := 6148820867389587456
def w628 : Nat := 12297923205460970700
def w629 : Nat := 6148820869966580940
def w630 : Nat := 6148820866530607104
def w631 : Nat := 8608405508309975040
def w632 : Nat := 4919056694427058176
def w633 : Nat := 6148820867591700480
def w634 : Nat := 12297923205865206000
def w635 : Nat := 71777214294589440
def w636 : Nat := 17216961134889585868
def w637 : Nat := 4919131755279862988
def w638 : Nat := 18085043209350738160
def w639 : Nat := 12297829379609722880
def w640 : Nat := 12297904441321516782
def w641 : Nat := 281473545054890
def w642 : Nat := 18446687779286863052
def w643 : Nat := 225177690754252
def w644 : Nat := 18374966859426103210
def w645 : Nat := 8608349213600972800
def w646 : Nat := 9838263507123752140
def w647 : Nat := 12297791854480444620
def w648 : Nat := 6149064807501843660
def w649 : Nat := 6148914694099763200
def w650 : Nat := 3435921408
def w651 : Nat := 17578675245281243376
def w652 : Nat := 3689573990428363980
def w653 : Nat := 3689573991236825328
def w654 : Nat := 14974203846565036032
def w655 : Nat := 6148895925092745216
def w656 : Nat := 12297829383904685806
def w657 : Nat := 6124989245196096836
def w658 : Nat := 6148914689804878916
def w659 : Nat := 1085102592318508044
def w660 : Nat := 18446518896911462448
def w661 : Nat := 1085314523184811212
def w662 : Nat := 225179981368524
def w663 : Nat := 13527593557153524394
def w664 : Nat := 71776119064559616
def w665 : Nat := 18427603483229880234
def w666 : Nat := 18446669014861064874
def w667 : Nat := 9838263506551089834
def w668 : Nat := 17216886076900092586
def w669 : Nat := 57420895265685504
def w670 : Nat := 23925716623360080
def w671 : Nat := 23925738097868880
def w672 : Nat := 12297641735436042240
def w673 : Nat := 3689292520807661568
def w674 : Nat := 12659337080425021440
def w675 : Nat := 4557361348781211648
def w676 : Nat := 18082228459751406330
def w677 : Nat := 6196765435845672960
def w678 : Nat := 47850748904123050
def w679 : Nat := 18432388849038314700
def w680 : Nat := 57420898684947660
def w681 : Nat := 1229782938247299072
def w682 : Nat := 2459565876780933666
def w683 : Nat := 17216979900174364398
def w684 : Nat := 9838338564826892424
def w685 : Nat := 2459584641206723106
def w686 : Nat := 14178673876263027908
def w687 : Nat := 18377781652132396810
def w688 : Nat := 18446473641093696010
def w689 : Nat := 14757245141270676548
def w690 : Nat := 18446556422293422080
def w691 : Nat := 18422818335600213760
def w692 : Nat := 18446650250148904960
def w693 : Nat := 70932776479359228
def w694 : Nat := 18229445395933298688
def w695 : Nat := 3689573990428311552
def w696 : Nat := 14757382013288497344
def w697 : Nat := 71777149870080240
def w698 : Nat := 14757395258765525184
def w699 : Nat := 14757395258967588864
def w700 : Nat := 12297641735351872170
def w701 : Nat := 18374967954631622400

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

def s1_T : Nat := 1781200831592798392
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16,32,128,2048,4096]
def s1_QM : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [45024]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 9114861777597660798
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1],[0],[1,0],[0,1],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,64]
def s2_QM : List Nat := [1,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 6 2 4 1365 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,4,14,1,5,3,2,17,12,13,8,11]]
def s2_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w18,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 3 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w11,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 3) (nx := s2_x_2) (decHints s2_P 4 [8448]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 3 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 3) (nx := s2_x_3) (decHints s2_P 12 [205163978892336]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 3097397906265352956
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,4,5,6,7,9,11,13],[0,1,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,16,32,64,128,512,2048,8192]
def s3_QM : List Nat := [1,2,256,1024,4096,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [36832]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 273034893591184330
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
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
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,64,128,256,512]
def s4_QM : List Nat := [1,4,16,32,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [45024]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 571402921639282670
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
def s5_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6,7,8,9,10],[0,4,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64,128,256,512,1024]
def s5_QM : List Nat := [1,16,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [36832]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 12163282290579646668
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,8,64,128,2048,8192,32768]
def s6_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3327647950551526958
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,32]
def s7_QM : List Nat := [1,16,64,128]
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

def s8_T : Nat := 3381691970726276846
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s8_QM : List Nat := [1,16,256,4096,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 16918593107414149834
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s9_QM : List Nat := [1,4,16,32,256,1024,4096]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 12442509728149187756
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32,128]
def s10_QM : List Nat := [1,2,16,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 171043104053242572
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,17,21),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s11_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (17361641481138401520,6,[1,0,3,4],false) := mkSlice (w := 4) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (723401728380766730,5,[1,3,4],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (3472328296227680304,5,[0,3,4],false) := mkSlice (w := 4) s11_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (71777214294589695,4,[1,4,0,2],false) := mkSlice (w := 0) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (18446462603027742720,4,[3,2,0,1],true) := mkSlice (w := 16) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SliceProp true s11_R s11_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_10 : SliceProp true s11_R s11_T (16557098929935,3,[0,1,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_11 : SliceProp true s11_R s11_T (67555025218437360,3,[1,4,0],false) := mkSlice (w := 4) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_12 : SliceProp true s11_R s11_T (3689292520605548544,3,[2,3,0],true) := mkSlice (w := 16) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_13 : SliceProp true s11_R s11_T (13889313184910721216,3,[4,3,0],true) := mkSlice (w := 6) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_14 : SliceProp true s11_R s11_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_15 : SliceProp true s11_R s11_T (47851476196393130,3,[1,4,2],false) := mkSlice (w := 1) s11_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_16 : SliceProp true s11_R s11_T (2459565876494606882,3,[3,4,2],false) := mkSlice (w := 1) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,6,[0,3,4,2],false),(1085102592571150095,6,[0,1,4,3],false),(17361641481138401520,6,[1,0,3,4],false),(12297829382473034410,6,[1,3,2,4],false),(723401728380766730,5,[1,3,4],false),(3472328296227680304,5,[0,3,4],false),(14757395258967641292,4,[4,3,2,0],true),(71777214294589695,4,[1,4,0,2],false),(18446462603027742720,4,[3,2,0,1],true),(264913582878960,3,[0,1,3],false),(16557098929935,3,[0,1,3],false),(67555025218437360,3,[1,4,0],false),(3689292520605548544,3,[2,3,0],true),(13889313184910721216,3,[4,3,0],true),(217020518514230019,3,[0,4,3],false),(47851476196393130,3,[1,4,2],false),(2459565876494606882,3,[3,4,2],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_16
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(0,[(0,0,1)]),(4,[(3,0,1)]),(4,[(2,0,1)]),(5,[(1,0,1)]),(3,[(1,0,1)]),(4,[(1,0,1)]),(4,[(0,0,1),(1,0,1)]),(4,[(0,0,1)]),(0,[(0,0,2)]),(3,[(1,0,3)]),(4,[(1,0,2)]),(0,[(0,0,3),(3,4,2)]),(1,[(3,2,3)]),(1,[(1,2,3)]),(0,[(0,0,3),(0,0,1)]),(3,[(3,1,3)]),(3,[(1,1,3)]),(1,[(3,1,3),(1,4,2)]),(3,[(3,0,3)]),(3,[(3,0,3),(1,4,1)]),(3,[(1,1,3),(2,4,2)]),(2,[(1,2,3),(2,4,1)]),(1,[(1,2,3),(0,4,0)]),(2,[(1,2,3),(0,4,1)]),(1,[(3,2,3),(1,4,1)]),(3,[(3,1,3),(1,4,0)]),(2,[(1,2,3)]),(4,[(1,1,2)]),(4,[(2,1,2),(1,3,0)]),(4,[(2,1,2)]),(5,[(0,0,1)]),(0,[(2,0,1)]),(2,[(2,1,2)]),(5,[(0,0,2)]),(0,[(0,0,2),(1,4,1)]),(0,[(0,0,2),(3,4,1)]),(4,[(3,1,2)]),(4,[(0,1,2)]),(4,[(3,1,2),(1,3,0)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(5,[(2,1,2)]),(5,[(2,0,1)]),(5,[(1,1,2)]),(4,[(3,0,1),(1,3,2)]),(4,[(3,0,1),(3,3,2)]),(0,[(3,1,2),(0,2,3)]),(5,[(3,1,2)]),(4,[(3,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,6,7,9,11,13,15,16,17,18,19,20,22,25],[0,1,4,5,8,10,12,14,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,64,128,512,2048,8192,32768,65536,131072,262144,524288,1048576,4194304,33554432]
def s11_QM : List Nat := [1,2,16,32,256,1024,4096,16384,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 66 66 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[9,8,6,3,0,4,7,5,1,2,15,12,11,10,33,32],[13,39,30,27,22,57,16,40,26,44,42,21,25,18,46,37],[43,29,17,35,94,50,97,53,63,66,95,98,127,48,68,69],[70,75,76,78,79,80,81,82,89,41,91,92,93,101,104,113],[130,135,171,204,207,56,217,225,67,72,28,74,31,87,88,90],[96,100,102,49,105,108,109,117,118,121,122,124,129,185,210,226],[227,73,77,84,85,34,86,99,103,106,107,110,116,119,120,140],[141,150,151,154,155,159,160,173,176,54,192,197,203,205,212,71],[83,36,45,55,112,114,115,123,133,136,137,138,139,142,143,144],[148,149,156,158,161,162,163,165,168,170,174,177,178,179,180,181],[182,186,188,189,191,195,198,199,200,201,206,208,211,229,230,64],[236,239,240,245,111,125,126,128,132,134,146,147,152,153,157,164],[169,175,183,184,187,194,196,202,209,213,214,215,216,218,219,221],[222,224,231,232,233,234,235,237,238,241,242,243,244,246,277,285],[14,38,131,145,51,166,167,172,190,193,58,60,220,223,228,247],[252,253,254,255,256,257,258,259,260,261,262,264,265,266,267,269],[270,271,275,276,283,286,287,288,289,290,292]]
def s11_d_4_0 : List (List Nat) := [[w19,w4,w2,w20,w21],[w22,w3,w23,w2,w21],[w24,w3,w2,w17,w21],[w19,w4,w23,w2,w21],[w25,w3,w2,w17,w21],[w26,w27,w4,w17,w21],[w26,w3,w28,w17,w21],[w26,w29,w4,w17,w21],[w22,w26,w3,w4,w17],[w26,w19,w4,w17,w21],[w26,w3,w30,w17,w21],[w31,w32,w4,w17,w21],[w14,w32,w33,w17,w21],[w34,w32,w4,w17,w21],[w35,w14,w32,w4,w21],[w36,w32,w4,w17,w21],[w14,w32,w37,w17,w21],[w38,w3,w4,w17,w21],[w14,w39,w4,w17,w21],[w40,w3,w4,w17,w21],[w41,w3,w4,w17,w21],[w14,w42,w4,w17,w21],[w14,w43,w4,w17,w21],[w36,w19,w4,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_0 : LevelN true s11_T 4 s11_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_d_4_1 : List (List Nat) := [[w32,w44,w33,w2,w17],[w45,w32,w4,w46,w21],[w35,w32,w44,w4,w2],[w32,w44,w37,w2,w17],[w47,w32,w4,w48,w21],[w47,w44,w4,w17,w49],[w50,w3,w37,w51,w17],[w50,w52,w3,w37,w17],[w3,w53,w54,w17,w55],[w22,w3,w53,w2,w17],[w56,w39,w4,w17,w21],[w57,w3,w4,w54,w17],[w58,w19,w4,w17,w21],[w3,w59,w60,w17,w21],[w61,w3,w37,w54,w17],[w47,w3,w62,w17,w21],[w47,w19,w4,w17,w21],[w47,w63,w4,w17,w21],[w47,w3,w30,w17,w21],[w47,w64,w4,w17,w21],[w47,w3,w37,w17,w21],[w65,w19,w4,w17,w21],[w57,w19,w4,w2,w17],[w57,w3,w4,w66,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_1 : LevelN true s11_T 4 s11_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 4 [902460]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_d_4_2 : List (List Nat) := [[w57,w3,w67,w2,w17],[w57,w3,w68,w2,w17],[w57,w3,w67,w2,w21],[w69,w19,w4,w17,w21],[w19,w37,w2,w17,w21],[w19,w4,w2,w70,w21],[w19,w71,w2,w17,w21],[w57,w3,w37,w2,w17],[w57,w3,w72,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4_2 : LevelN true s11_T 4 s11_d_4_2 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_d_4 : List (List Nat) := (s11_d_4_0 ++ (s11_d_4_1 ++ s11_d_4_2))
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := (LevelN_append s11_l_4_0 (LevelN_append s11_l_4_1 s11_l_4_2))
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 57 = s11_d_4.length := by decide +kernel
def s11_d_5_0 : List (List Nat) := [[w3,w4,w2,w20,w21,w49],[w61,w3,w4,w2,w20,w21],[w3,w23,w2,w55,w21],[w3,w23,w2,w17,w21,w73],[w3,w4,w23,w2,w21,w49],[w3,w4,w2,w17,w70,w21],[w3,w4,w2,w70,w21],[w3,w4,w74,w2,w21],[w75,w3,w4,w2,w17,w21],[w3,w4,w2,w17,w76,w21],[w3,w77,w2,w17,w55,w21],[w3,w4,w2,w17,w78,w21],[w22,w13,w3,w2,w17,w21],[w35,w13,w3,w2,w17,w21],[w79,w13,w4,w2,w17,w21],[w13,w19,w4,w2,w17,w21],[w26,w3,w4,w80,w17,w21],[w26,w3,w4,w17,w81,w21],[w26,w82,w3,w4,w17,w21],[w26,w32,w4,w17,w21],[w26,w3,w4,w17,w55,w21],[w83,w26,w3,w4,w17,w21],[w26,w3,w4,w17,w21,w73],[w26,w3,w4,w17,w21,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_0 : LevelN true s11_T 5 s11_d_5_0 := levelStep_fast (nl := 57) (nx := s11_x_4) (decHints s11_P 52 [8146433444566147820,194302550270341659,6719377654063049486,1104595004707623155,17302554215904047358,91057242]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_1 : List (List Nat) := [[w61,w26,w3,w4,w17,w21],[w14,w32,w4,w84,w17,w21],[w14,w32,w4,w17,w21,w85],[w86,w14,w32,w4,w17,w21],[w14,w32,w4,w17,w55,w21],[w14,w32,w4,w17,w21,w73],[w87,w14,w32,w4,w17,w21],[w14,w32,w4,w17,w21,w49],[w88,w14,w32,w4,w17,w21],[w14,w29,w4,w17,w55,w21],[w14,w29,w4,w17,w21],[w87,w14,w3,w17,w55,w21],[w14,w3,w4,w17,w21,w89],[w22,w14,w3,w4,w17,w21],[w14,w3,w4,w17,w21,w90],[w83,w14,w3,w17,w21,w73],[w34,w3,w4,w17,w21,w73],[w34,w3,w4,w17,w21],[w35,w14,w3,w4,w17,w21],[w14,w3,w4,w17,w91,w21],[w14,w3,w4,w17,w92,w21],[w36,w3,w4,w17,w21,w49],[w36,w3,w4,w17,w21],[w14,w19,w4,w17,w21,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_1 : LevelN true s11_T 5 s11_d_5_1 := levelStep_fast (nl := 57) (nx := s11_x_4) (decHints s11_P 71 [1295021491327303035,4272716869254370747,3904390647778451405,18053012499650115747,9843042201063010049,3108032461659802507,12631714610416078765,15470116284180024470,61]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_2 : List (List Nat) := [[w14,w19,w4,w17,w21],[w93,w14,w3,w4,w17,w21],[w94,w3,w4,w17,w21],[w14,w3,w4,w30,w17,w21],[w14,w3,w30,w17,w21],[w14,w64,w4,w17,w21],[w14,w3,w4,w37,w17,w21],[w14,w3,w37,w17,w21],[w79,w11,w4,w17,w21],[w11,w19,w4,w17,w21,w49],[w11,w19,w4,w17,w21],[w11,w3,w30,w17,w21],[w11,w3,w37,w17,w21],[w95,w32,w4,w2,w17,w21],[w32,w44,w4,w2,w17,w85],[w32,w19,w4,w2,w17,w21],[w19,w4,w2,w17,w21],[w3,w96,w2,w17,w21],[w32,w3,w33,w2,w17,w21],[w86,w32,w44,w4,w2,w17],[w3,w33,w2,w17,w21],[w44,w19,w4,w2,w17,w21],[w45,w32,w44,w4,w17,w21],[w32,w44,w4,w2,w46,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_2 : LevelN true s11_T 5 s11_d_5_2 := levelStep_fast (nl := 57) (nx := s11_x_4) (decHints s11_P 83 [11039287020320692587,12805949097313704840,3169352291571468689,14645350502808717563,8426721006869769096,1282236518765560496,194815052091560378,16130967375140884400,15]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_3 : List (List Nat) := [[w32,w4,w2,w17,w46,w21],[w97,w32,w44,w4,w2,w21],[w32,w44,w4,w2,w17,w73],[w87,w32,w44,w4,w2,w17],[w52,w32,w44,w4,w17,w21],[w32,w44,w4,w2,w17,w49],[w88,w32,w44,w4,w2,w17],[w98,w3,w4,w2,w17,w21],[w32,w99,w4,w2,w17,w21],[w35,w32,w3,w4,w2,w21],[w47,w32,w4,w17,w21],[w32,w3,w37,w2,w17,w21],[w100,w29,w4,w2,w17,w21],[w100,w64,w4,w2,w17,w21],[w100,w3,w71,w2,w17,w21],[w3,w71,w2,w17,w21],[w100,w19,w4,w2,w17,w21],[w101,w3,w4,w2,w17,w21],[w100,w35,w3,w4,w2,w21],[w100,w3,w37,w2,w17,w21],[w44,w4,w2,w102,w17,w21],[w103,w3,w4,w2,w17,w21],[w47,w44,w4,w17,w21],[w45,w3,w4,w17,w46,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_3 : LevelN true s11_T 5 s11_d_5_3 := levelStep_fast (nl := 57) (nx := s11_x_4) (decHints s11_P 57 [1097553487777219915,5888959608339124769,4904697964579108277,6167997668296548395,4327889613321076827,52221]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_4 : List (List Nat) := [[w45,w44,w3,w4,w17,w49],[w19,w4,w2,w17,w46,w21],[w104,w3,w4,w17,w46,w21],[w52,w3,w4,w17,w46,w21],[w44,w3,w105,w2,w17,w21],[w3,w105,w2,w17,w21],[w106,w3,w4,w2,w17,w21],[w29,w44,w4,w2,w17,w21],[w87,w44,w3,w2,w17,w55],[w44,w3,w4,w2,w17,w89],[w3,w107,w4,w2,w17,w21],[w44,w3,w4,w2,w17,w90],[w83,w44,w3,w2,w17,w73],[w35,w44,w3,w4,w2,w17],[w44,w3,w4,w2,w17,w91],[w52,w44,w3,w4,w17,w49],[w44,w19,w4,w2,w17,w49],[w93,w44,w3,w4,w2,w17],[w108,w44,w3,w4,w17,w49],[w44,w3,w30,w2,w17,w21],[w44,w3,w4,w37,w2,w17],[w44,w3,w37,w2,w17],[w3,w4,w51,w17,w109,w21],[w50,w88,w3,w4,w51,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_4 : LevelN true s11_T 5 s11_d_5_4 := levelStep_fast (nl := 57) (nx := s11_x_4) (decHints s11_P 49 [1642067344374447356,2429497531900737359,1081043103107457929,2012348422102934768,5908635914161098672]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_5 : List (List Nat) := [[w3,w4,w2,w109,w55,w21],[w83,w3,w4,w2,w109,w21],[w52,w3,w4,w17,w109,w21],[w3,w4,w2,w102,w55,w21],[w3,w4,w2,w17,w110,w21],[w50,w87,w3,w2,w17,w55],[w50,w111,w3,w4,w2,w17],[w112,w3,w4,w2,w17,w21],[w50,w3,w4,w53,w2,w17],[w50,w83,w3,w2,w17,w73],[w50,w35,w3,w4,w2,w17],[w50,w88,w52,w3,w4,w17],[w50,w3,w37,w2,w17,w21],[w50,w88,w3,w37,w2,w17],[w50,w3,w4,w37,w2,w17],[w50,w3,w37,w2,w17],[w50,w88,w3,w72,w2,w17],[w3,w53,w2,w17,w55,w21],[w83,w3,w54,w17,w55,w21],[w22,w83,w3,w2,w17,w21],[w113,w3,w2,w17,w55,w21],[w3,w30,w2,w17,w21],[w87,w3,w54,w17,w55,w21],[w19,w4,w2,w17,w55,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_5 : LevelN true s11_T 5 s11_d_5_5 := levelStep_fast (nl := 57) (nx := s11_x_4) (decHints s11_P 29 [193861556506458932,17273643584117786703,13457586975560109376,3601]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_6 : List (List Nat) := [[w3,w4,w2,w17,w114,w49],[w22,w88,w3,w4,w2,w17],[w115,w3,w4,w2,w17,w21],[w39,w3,w4,w2,w17,w21],[w39,w4,w2,w17,w21],[w116,w3,w4,w2,w17,w21],[w117,w3,w4,w2,w17,w21],[w3,w37,w2,w17,w21],[w118,w3,w2,w17,w21,w73],[w83,w3,w4,w54,w17,w90],[w119,w3,w4,w2,w17,w21],[w3,w4,w54,w17,w90],[w83,w3,w4,w53,w54,w17],[w120,w3,w4,w2,w17,w21],[w3,w4,w53,w54,w17],[w83,w3,w54,w17,w21,w73],[w35,w83,w3,w2,w17,w21],[w83,w19,w4,w2,w17,w21],[w3,w4,w2,w17,w121,w21],[w35,w87,w3,w2,w17,w21],[w3,w4,w54,w122,w17,w73],[w3,w4,w54,w123,w17,w21],[w35,w3,w4,w54,w17,w21],[w3,w4,w124,w123,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_6 : LevelN true s11_T 5 s11_d_5_6 := levelStep_fast (nl := 57) (nx := s11_x_4) (decHints s11_P 51 [9301540851199179138,3429506576782897849,941728110809910778,15856362909339681457,15884394451212632217,56432]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_7 : List (List Nat) := [[w35,w3,w4,w124,w17,w21],[w42,w3,w4,w2,w17,w21],[w35,w3,w37,w2,w17,w21],[w3,w4,w2,w17,w125,w21],[w43,w3,w4,w2,w17,w21],[w3,w4,w54,w17,w92,w21],[w3,w4,w54,w122,w17,w49],[w19,w4,w54,w17,w21],[w126,w3,w4,w17,w21],[w3,w30,w54,w17,w21],[w3,w4,w59,w17,w21],[w61,w88,w3,w4,w54,w17],[w3,w4,w37,w54,w17,w21],[w3,w37,w54,w17,w21],[w127,w47,w3,w4,w17,w21],[w47,w3,w4,w17,w48,w21],[w128,w47,w3,w4,w17,w21],[w129,w47,w3,w4,w17,w21],[w47,w3,w4,w122,w17,w21],[w47,w3,w4,w17,w21,w49],[w61,w47,w3,w4,w17,w21],[w88,w47,w3,w4,w17,w21],[w79,w52,w3,w4,w17,w21],[w52,w19,w3,w4,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_7 : LevelN true s11_T 5 s11_d_5_7 := levelStep_fast (nl := 57) (nx := s11_x_4) (decHints s11_P 83 [8211946748888883698,15066949447204932459,17565095293583455486,3530191052902763474,13868699746068073920,11275077785087839757,6036232785836448601,11673100842983895036,14644738448107970391,3631]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_8 : List (List Nat) := [[w52,w19,w4,w17,w21],[w52,w63,w3,w4,w17,w21],[w52,w3,w30,w17,w21],[w52,w64,w3,w4,w17,w21],[w52,w3,w37,w17,w21],[w130,w3,w4,w2,w17,w21],[w19,w4,w2,w122,w17,w21],[w57,w3,w4,w2,w17,w21],[w19,w4,w2,w122,w17,w49],[w3,w4,w66,w122,w17,w49],[w57,w3,w4,w2,w17,w49],[w57,w3,w4,w2,w17],[w57,w3,w4,w2,w21],[w108,w19,w3,w4,w17,w21],[w131,w19,w3,w4,w17,w21],[w132,w19,w4,w17,w21,w49],[w131,w19,w4,w17,w21,w49],[w19,w4,w66,w17,w21],[w108,w19,w4,w17,w21],[w88,w19,w4,w2,w17,w21],[w19,w4,w133,w2,w17,w21],[w134,w19,w4,w2,w17,w21],[w132,w19,w4,w17,w21],[w131,w19,w4,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_8 : LevelN true s11_T 5 s11_d_5_8 := levelStep_fast (nl := 57) (nx := s11_x_4) (decHints s11_P 74 [2013952054291693515,1008875633529436703,17586438835700449980,13453653204529117844,18210464591900251121,13165374891215681729,15127897622994532028,13598254939998219019,1061924507995263718]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_d_5_9 : List (List Nat) := [[w95,w19,w4,w2,w17,w21],[w108,w135,w4,w17,w21],[w69,w3,w4,w17,w21,w49],[w3,w37,w2,w17,w21,w49],[w3,w30,w136,w17,w21],[w3,w30,w137,w17,w21],[w88,w3,w30,w2,w17,w21],[w3,w138,w137,w17,w21],[w61,w3,w37,w2,w17,w21],[w88,w57,w3,w4,w2,w17],[w61,w88,w3,w37,w2,w17],[w61,w88,w3,w72,w2,w17],[w64,w3,w37,w2,w17,w21],[w64,w3,w72,w2,w17,w21],[w139,w3,w4,w2,w17,w21],[w139,w3,w37,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5_9 : LevelN true s11_T 5 s11_d_5_9 := levelStep_fast (nl := 57) (nx := s11_x_4) (decHints s11_P 49 [814119418838692671,18145553531191133377,801941699497271339,17487665534512248239,18154570986064584496,2273323]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_d_5 : List (List Nat) := (((s11_d_5_0 ++ s11_d_5_1) ++ (s11_d_5_2 ++ (s11_d_5_3 ++ s11_d_5_4))) ++ ((s11_d_5_5 ++ s11_d_5_6) ++ (s11_d_5_7 ++ (s11_d_5_8 ++ s11_d_5_9))))
set_option maxRecDepth 16384 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := (LevelN_append (LevelN_append (LevelN_append s11_l_5_0 s11_l_5_1) (LevelN_append s11_l_5_2 (LevelN_append s11_l_5_3 s11_l_5_4))) (LevelN_append (LevelN_append s11_l_5_5 s11_l_5_6) (LevelN_append s11_l_5_7 (LevelN_append s11_l_5_8 s11_l_5_9))))
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 232 = s11_d_5.length := by decide +kernel
def s11_d_6_0 : List (List Nat) := [[w140,w3,w4,w2,w17,w21],[w3,w4,w2,w17,w20,w21],[w141,w3,w4,w2,w17,w21],[w3,w4,w23,w2,w17,w21],[w142,w3,w4,w2,w17,w21],[w3,w4,w2,w17,w21,w143],[w144,w3,w4,w2,w17,w21],[w3,w4,w77,w2,w17,w21],[w13,w3,w2,w17,w55,w21],[w13,w3,w2,w17,w21,w73],[w13,w3,w4,w2,w122,w17,w21],[w13,w3,w4,w2,w17,w21,w49],[w61,w13,w3,w4,w2,w17,w21],[w88,w13,w3,w4,w2,w17,w21],[w26,w3,w4,w17,w21],[w14,w32,w4,w17,w21],[w14,w3,w4,w17,w55,w21],[w83,w14,w3,w4,w17,w21],[w14,w3,w4,w17,w21,w73],[w87,w14,w3,w4,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_0 : LevelN true s11_T 6 s11_d_6_0 := levelStep_fast (nl := 232) (nx := s11_x_5) (decHints s11_P 496 [13403295655432561314,3755644864658417185,1215858203891606068,1228655780203400691,2390200331282840608,1991509426975387840,15160196218152694950,7017215725632129972,2453096603368623600,17735985622442740120,13478713054588502626,9300851606788718862,1017848019021302145,2797447993482551836,194573155723751718,196888654956940208,9676196086913056,2531922654712198980,15151368852650527869,2536090512120050760,2849409890585902515,4804555938776522023,8449381665671896556,13485695886841506738,1084470931035079200,17502411504912518927,2301615592911136146,297199096541945602,18238332730848139605,17415436367918341915,18163564515203750672,8578543359936819487,17994616764305618843,2288656271466874802,17845408963294858294,14423854190405842720,3527075967223965858,12804330967137743546,10049977077110110833,18316011628867060511,8348321231456286706,12042522836197079327,14065507081784883743,137257238223614648,13218644950986281456,1906]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_1 : List (List Nat) := [[w14,w3,w4,w122,w17,w21],[w14,w3,w4,w17,w21,w49],[w61,w14,w3,w4,w17,w21],[w88,w14,w3,w4,w17,w21],[w11,w3,w4,w122,w17,w21],[w11,w3,w4,w17,w21,w49],[w61,w11,w3,w4,w17,w21],[w88,w11,w3,w4,w17,w21],[w100,w32,w4,w2,w17,w21],[w32,w3,w4,w84,w2,w17,w21],[w3,w4,w84,w2,w17,w21],[w145,w3,w4,w2,w17,w21],[w32,w3,w4,w2,w17,w21,w85],[w3,w4,w2,w17,w21,w85],[w146,w3,w4,w2,w17,w21],[w86,w32,w3,w4,w2,w17,w21],[w86,w3,w4,w2,w17,w21],[w32,w44,w4,w2,w17,w21],[w32,w3,w4,w2,w17,w55,w21],[w32,w3,w4,w2,w17,w21,w73],[w87,w32,w3,w4,w2,w17,w21],[w52,w32,w3,w4,w17,w21],[w32,w3,w4,w2,w17,w21,w49],[w88,w32,w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_1 : LevelN true s11_T 6 s11_d_6_1 := levelStep_fast (nl := 232) (nx := s11_x_5) (decHints s11_P 513 [12944237033722918912,12878653549986148785,15928804427453836194,14505980014991476664,12914980468481450939,3144280776266348339,12144696638935968270,13221070008009521715,17783144942306828978,12878091144333564737,2590892158440123266,13218824385922855607,3119601589429647282,6438224433016154955,8482317825723085024,14391165610857863936,16408279586378129077,13201091999545935088,1953170263807581045,8805412040837321145,12684231883664349979,122072437123822513,13255695093503923545,12745234284649936640,11660722495941619716,5170832749357020467,2864959725300812866,6600906101041105304,3098730022270280870,1368108028819038432,1086406415779306323,9908342570612764981,2759033528023148825,7531723466450806703,17518182735185420558,12912054263481793751,4078436348753551428,17753194885100757761,14407914407964577554,18397026696468188945,6142703128541076741,5317539791765893727,4575450512294355554,2252470563569099189,17661803940560851957,384806372784166229,5433120569815289873,2106307294340014012,1230411065484787]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_2 : List (List Nat) := [[w3,w4,w147,w2,w17,w21],[w141,w100,w3,w4,w2,w17,w21],[w95,w100,w3,w4,w2,w17,w21],[w95,w3,w4,w2,w17,w21],[w3,w4,w2,w17,w21,w148],[w149,w100,w3,w4,w2,w17,w21],[w149,w3,w4,w2,w17,w21],[w3,w4,w2,w17,w150,w21],[w100,w3,w4,w2,w17,w55,w21],[w100,w3,w4,w2,w17,w21,w73],[w100,w87,w3,w4,w2,w17,w21],[w100,w52,w3,w4,w17,w21],[w100,w3,w4,w2,w17,w21,w49],[w100,w88,w3,w4,w2,w17,w21],[w50,w44,w4,w2,w17,w21],[w44,w3,w4,w151,w2,w17,w21],[w3,w4,w151,w2,w17,w21],[w45,w44,w3,w4,w17,w21],[w44,w3,w4,w2,w17,w46,w21],[w3,w4,w2,w17,w46,w21],[w97,w44,w3,w4,w2,w17,w21],[w97,w3,w4,w2,w17,w21],[w44,w3,w4,w2,w17,w55,w21],[w83,w44,w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_2 : LevelN true s11_T 6 s11_d_6_2 := levelStep_fast (nl := 232) (nx := s11_x_5) (decHints s11_P 431 [3254429235930090026,6569662378876897688,15100415557251064820,2950425426060759986,193658840734516226,2609336878427556637,3936587633871294756,11622480155740475702,1218531846536623025,193957921444639112,10995578229950658218,4770510533360498176,9364569298225477183,2270369605970195962,1226482523416370072,17515354443453505104,4553318525407548291,4061988565413607671,10034582994092765267,4774310506338996315,9809405257663536091,12917505310933424425,5768648500200166840,5716505029079664055,18352350934636432990,12683603367721042069,13110228861924031283,2637695062786520335,13351195464540094500,17515540605804004862,17321323292938738858,5056327585642012693,7356126863909885572,14268583255537203763,17447078762919125427,12619210393713479637,1107730220045299756]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_3 : List (List Nat) := [[w44,w3,w4,w2,w17,w21,w73],[w44,w3,w4,w2,w17,w73],[w87,w44,w3,w4,w2,w17],[w52,w44,w3,w4,w17,w21],[w44,w3,w4,w2,w17,w21,w49],[w44,w3,w4,w2,w17,w49],[w61,w44,w3,w4,w2,w17,w21],[w88,w44,w3,w4,w2,w17],[w3,w4,w152,w2,w17,w21],[w50,w3,w4,w51,w17,w21],[w50,w3,w4,w2,w17,w109,w21],[w3,w4,w2,w17,w109,w21],[w50,w3,w4,w2,w102,w17,w21],[w3,w4,w2,w102,w17,w21],[w50,w3,w4,w2,w17,w55,w21],[w50,w83,w3,w4,w2,w17,w21],[w50,w3,w4,w2,w17,w73],[w50,w87,w3,w4,w2,w17],[w50,w52,w3,w4,w17,w21],[w50,w3,w4,w2,w122,w17,w21],[w50,w3,w4,w2,w17,w49],[w50,w88,w3,w4,w2,w17,w21],[w50,w88,w3,w4,w2,w17],[w29,w3,w4,w2,w17,w55,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_3 : LevelN true s11_T 6 s11_d_6_3 := levelStep_fast (nl := 232) (nx := s11_x_5) (decHints s11_P 449 [408854498765146916,2070454803451887633,17419926922220998363,3776539934241521909,12685865114867532852,17925803172593664064,5788679721815973093,14263023557991029567,776045087161668016,16948750853550571631,11991502421034553455,12912223906746839994,12683104031367171891,1976019551766639379,8715994700492181040,3125504739723423968,10106711647210653168,12855693916207374939,1204520533220340768,5845199189322073431,14738296064604942606,17757464855183562257,1688793341046826136,5468480146728236574,18042444172305412886,17981050901401586309,7356073699392756707,12619675972593628994,14349008216974792445,4738251878043130098,1070461723976209425,1205397943504016177,12732872418192494366,8037954414292570928,8004885242199298233,17368994963951786775,1590117103555489796,1239355984981472865,844128820612763915,14709583261387259072,17581612964449825638,14047345458392669327,34]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_4 : List (List Nat) := [[w29,w3,w4,w2,w17,w21],[w83,w3,w2,w17,w55,w21],[w87,w3,w2,w17,w55,w21],[w3,w4,w54,w17,w55,w21],[w3,w4,w2,w122,w17,w55,w21],[w3,w4,w2,w17,w55,w21,w49],[w61,w3,w4,w2,w17,w55,w21],[w88,w3,w4,w2,w17,w55,w21],[w3,w4,w2,w17,w114,w55,w21],[w3,w4,w2,w17,w114,w21],[w3,w4,w2,w17,w21,w89],[w22,w3,w4,w2,w17,w55,w21],[w22,w3,w4,w2,w17,w21],[w111,w3,w4,w2,w17,w21],[w118,w3,w4,w2,w17,w21],[w153,w3,w4,w2,w17,w21],[w83,w3,w4,w2,w17,w21,w90],[w3,w4,w2,w17,w21,w90],[w154,w3,w4,w2,w17,w21],[w83,w3,w4,w53,w2,w17,w21],[w3,w4,w53,w2,w17,w21],[w83,w3,w2,w17,w21,w73],[w83,w3,w4,w54,w17,w21],[w83,w3,w4,w2,w17,w21,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_4 : LevelN true s11_T 6 s11_d_6_4 := levelStep_fast (nl := 232) (nx := s11_x_5) (decHints s11_P 478 [1167632461639853090,17357090802933441025,11741462544572059491,5152390245901329527,2742172651394060068,8063122428786183966,2205480748080105465,9293038132563499445,1225515228837971959,17841893986356212288,3030811997336912178,12835578077681820228,10956734681337245698,802207185202708632,10317341125557055986,1018130934038409791,2455213392984025105,11471531239311186804,1218531842321228096,18243955694462322312,1306365983090257914,12750290462680645406,17577552301113117080,4842646786367824384,15177036627179602192,10962503881120936642,2368935323599266441,13776783029449269762,4774417119946327024,10995564952759149298,2495892365782574737,11612013228276746511,6481314153436746011,165101567239962416,9367534165955726095,29818764539283609,16285265036256604774,1127869542221983985,6137355314399441532,17327461864429850412,3200353279314358585,12747369439399212814,492917379834]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_5 : List (List Nat) := [[w88,w83,w3,w4,w2,w17,w21],[w99,w3,w4,w2,w17,w21,w73],[w99,w3,w4,w2,w17,w21],[w87,w3,w2,w17,w21,w73],[w3,w4,w54,w17,w21,w73],[w3,w4,w124,w17,w21,w73],[w3,w4,w2,w122,w17,w21,w73],[w88,w3,w4,w2,w17,w21,w73],[w3,w4,w2,w123,w17,w21,w73],[w3,w4,w2,w123,w17,w21],[w35,w3,w4,w2,w17,w21,w73],[w35,w3,w4,w2,w17,w21],[w113,w3,w4,w2,w17,w21],[w3,w4,w2,w17,w91,w21],[w3,w155,w4,w2,w17,w21],[w87,w3,w4,w54,w17,w21],[w3,w4,w54,w122,w17,w21],[w3,w4,w54,w17,w21,w49],[w61,w3,w4,w54,w17,w21],[w88,w3,w4,w54,w17,w21],[w47,w3,w4,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_5 : LevelN true s11_T 6 s11_d_6_5 := levelStep_fast (nl := 232) (nx := s11_x_5) (decHints s11_P 491 [2387824552725201419,10991232949829683378,4915278718419114412,10021032504036536867,8264919002735751852,16768946675899330832,16699619516096023313,1259302793427490577,10022960775578941599,2193941374858372389,4031363208431442425,2468020566090231851,4194570486257138079,13231462009077507238,2878473226487620129,13399116259678223007,9914756710989453300,5186492682916347938,13006317617977618575,9940147701099408058,7537200734054454399,10127507334086311071,17347779946365284096,13636671745715228516,2355586605361807904,7645884714550640642,9659823746089808484,12745383097225265704,12720866233773523041,49561646002539264,4539822069188593655,17327176735466452238,9151333263523545143,11465797328157999383,8174326942595633502,16246735239524743947,788325045579669760,7787006446020949777,9155274543073029180,342039309077270552,13892494348401608560,16796314529336921612,16113613354599128688,16537470194303236848,2187411512251864433,630358772557805031]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_6 : List (List Nat) := [[w52,w3,w4,w122,w17,w21],[w52,w3,w4,w17,w21,w49],[w61,w52,w3,w4,w17,w21],[w88,w52,w3,w4,w17,w21],[w79,w3,w4,w2,w17,w21],[w3,w4,w2,w122,w17,w92,w21],[w3,w4,w2,w17,w92,w21],[w61,w3,w4,w2,w122,w21],[w61,w3,w4,w2,w17,w21],[w88,w3,w4,w2,w122,w17],[w88,w3,w4,w2,w17,w21],[w3,w4,w2,w122,w17,w21,w49],[w3,w4,w2,w122,w17,w49],[w3,w4,w2,w122,w21,w49],[w19,w3,w4,w2,w17,w21,w49],[w19,w3,w4,w2,w17,w21],[w19,w4,w2,w17,w21,w49],[w19,w4,w2,w17,w21],[w135,w4,w2,w17,w21,w49],[w93,w3,w4,w2,w17,w21],[w3,w4,w66,w17,w21,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_6 : LevelN true s11_T 6 s11_d_6_6 := levelStep_fast (nl := 232) (nx := s11_x_5) (decHints s11_P 498 [6466978714260954096,6629599574095852983,1184194850956228287,13193103043278609087,2278569752405086640,8579880591933882197,1949515169580912897,17703789495423961233,16180290931414991099,9521249945094456562,769447252358031513,12231745733001158410,2158825381729092202,9908483102444036976,16583450381277423609,5346724252129891907,9659823745613238054,16145657625275600488,12911932994867299424,1772593339482185796,17393288809130669665,440490931510573580,16580913498288710074,16213715555515899376,4277429425671307523,4255357869655068470,10992921799671861227,7003945915133202911,11886885838137831603,4256732535860181819,13829212026598307903,12760652752771685882,14922309100586971923,17357203886000877847,1287854799671320890,16126206646144118967,11609711800189630737,12735248132113567547,12758896958007472310,1290834058598463152,12948885841387438027,815416769250571184,17395985981568518929,807024910228396700,17591416526744426530,797712319058500532,6327309750994959115,1228094062523535697,63379209221804411]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_7 : List (List Nat) := [[w108,w3,w4,w17,w21,w49],[w61,w3,w4,w2,w17,w49],[w88,w3,w4,w2,w17,w21,w49],[w88,w3,w4,w2,w21,w49],[w63,w3,w4,w2,w17,w21],[w61,w3,w30,w2,w17,w21],[w3,w4,w30,w2,w17,w21],[w3,w30,w2,w17,w21],[w61,w3,w138,w2,w17,w21],[w61,w3,w4,w136,w17,w21],[w61,w3,w4,w137,w17,w21],[w3,w4,w2,w122,w17,w21],[w3,w4,w2,w17,w21,w49],[w61,w88,w3,w4,w2,w17,w21],[w61,w88,w3,w4,w2,w17],[w61,w88,w3,w4,w2,w21],[w88,w64,w3,w4,w2,w17,w21],[w64,w3,w4,w2,w17,w21],[w88,w3,w4,w37,w2,w17,w21],[w88,w3,w37,w2,w17,w21],[w3,w4,w37,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_7 : LevelN true s11_T 6 s11_d_6_7 := levelStep_fast (nl := 232) (nx := s11_x_5) (decHints s11_P 467 [3960941921719934812,11308903777566813425,11965518912582366999,5400205047653209318,16168204323182540299,2622904848033779728,1397020274047093314,7686728928725477937,7398554053527693930,16578062081873137435,13975552598999173904,12829389889657840219,4693916597001658656,12807428018266050059,13407575590893692913,7066723000357362464,13770619024538213147,1084077140637344109,1217903679949928041,13148939027147198906,1217803369937546480,13144412337775645114,7573767934370561264,6929651031955185934,1035838400495764387,17382508849368818016,9331759978690843472,2086962135889942921,9795538986520460495,7666480279849408027,1277440449631473470,1225742572096412912,5433348718753345539,5420250944329801771,13020538927856170545,12830403271326954674,336369339715268682,16196897004218265390,9375931139940744433,2510463700925936419,3076524429626442283,3094610680798808472,91]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_d_6_8 : List (List Nat) := [[w3,w37,w2,w17,w21],[w88,w3,w72,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6_8 : LevelN true s11_T 6 s11_d_6_8 := levelStep_fast (nl := 232) (nx := s11_x_5) (decHints s11_P 70 [63598774901613023,1131406241310096255,156234485048784783,194405888486746802,12614511148218122283,12714257617787088116,193655540016001274,369821964408244464]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_d_6 : List (List Nat) := (((s11_d_6_0 ++ s11_d_6_1) ++ (s11_d_6_2 ++ s11_d_6_3)) ++ ((s11_d_6_4 ++ s11_d_6_5) ++ (s11_d_6_6 ++ (s11_d_6_7 ++ s11_d_6_8))))
set_option maxRecDepth 16384 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := (LevelN_append (LevelN_append (LevelN_append s11_l_6_0 s11_l_6_1) (LevelN_append s11_l_6_2 s11_l_6_3)) (LevelN_append (LevelN_append s11_l_6_4 s11_l_6_5) (LevelN_append s11_l_6_6 (LevelN_append s11_l_6_7 s11_l_6_8))))
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 181 = s11_d_6.length := by decide +kernel
def s11_d_7_0 : List (List Nat) := [[w13,w3,w4,w2,w17,w21],[w14,w3,w4,w17,w21],[w11,w3,w4,w17,w21],[w32,w3,w4,w2,w17,w21],[w100,w3,w4,w2,w17,w21],[w44,w3,w4,w2,w17,w21],[w50,w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_0 : LevelN true s11_T 7 s11_d_7_0 := levelStep_fast (nl := 181) (nx := s11_x_6) (decHints s11_P 312 [17016949432288293348,13101619732554780603,1028562048880100603,3332698076675771971,10192481411333678189,4310758128444082333,3420536097879152478,10441838942643794681,1152149604085413294,7286820100655747312,1024667155495681260,17442267594289634246,1025069071639765873,7476836719495363887,17507433364431904636,11830175308839297526,10778667837088591935,18036815419472405381,16401140331856347060,2590372626022669910,12618996130933587757,13257048366781512783,10508469718317385168,4679260888522033241,17718237338300773647,5700668661684318978,16565629334052568845,17312946782966183158,17376559393482666835,6438339180015913952,4546576538847352965,3471994929462376433,13141234701428712750,10335294123142430480,531305946563029233]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_1 : List (List Nat) := [[w3,w4,w2,w17,w55,w21],[w83,w3,w4,w2,w17,w21],[w3,w4,w2,w17,w21,w73],[w87,w3,w4,w2,w17,w21],[w3,w4,w54,w17,w21],[w52,w3,w4,w17,w21],[w3,w4,w2,w122,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_1 : LevelN true s11_T 7 s11_d_7_1 := levelStep_fast (nl := 181) (nx := s11_x_6) (decHints s11_P 377 [3526854852808405476,2533379488558685964,4667241097606663229,3335548038062466164,6879662368887831359,5258902156200910457,6412386085680905311,18028537044259515999,5222338801172739274,15272384732399399438,2194747743989592175,17646412169804212902,8011464912346997923,15124309064369446515,4601431912446359366,15808744194059009458,4889749151275349903,4909754705019004020,11022611174195622447,8003308826670954872,18248354101868878584,3616590414566305779,10923348139541434123,13190808490018599559,3395284413815503088,795981480956524750,2518608078172325695,12731709614290006244,4505259362159289600,357867907364394487,16644582698243822568,6293514972589257449,5877020833227956015,18405970849910027751,4751309904099662496,12277772525033473579,17609831018563959302,6875940432518156039,603659334647718138,16192393816914356233,17532233520204092656,229509441714622440,847]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7_2 : List (List Nat) := [[w3,w4,w2,w17,w21,w49],[w61,w3,w4,w2,w17,w21],[w88,w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7_2 : LevelN true s11_T 7 s11_d_7_2 := levelStep_fast (nl := 181) (nx := s11_x_6) (decHints s11_P 254 [4260959060828830475,4319501498342702428,12750737551025107039,12771948035189633695,827267446505512755,795748499293518687,6664018963973627668,9292545734022487163,11499317233665702011,18162755196973715350,17389241002488049474,13808990447590969111,17760494332968744035,11092850098044865491,17523339619706050201,832498207526285753,12279628372047503212,7404394634967860214,12805434758307820687,17736566975497202785,468332565305028914,4677541813642638351,8138153998752087967,17872826526232391595,13519582813261999938,1220490697643775162,6048417608850153259,12875794291569016651,772489405233087994,17793969410214637611,15707604778994316528,1663]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_d_7 : List (List Nat) := (s11_d_7_0 ++ (s11_d_7_1 ++ s11_d_7_2))
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := (LevelN_append s11_l_7_0 (LevelN_append s11_l_7_1 s11_l_7_2))
def s11_x_7 := toC16 s11_d_7
theorem s11_n_7 : 17 = s11_d_7.length := rfl
def s11_d_8 : List (List Nat) := [[w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_8 : LevelN true s11_T 8 s11_d_8 := levelStep_fast (nl := 17) (nx := s11_x_7) (decHints s11_P 44 [5585547231463009332,9553328944582702547,10988016542233682676,15769873999040018584,3291]) s11_cfg s11_l_7 s11_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 9 := lowSearch s11_B s11_l_8 (by decide +kernel)

def s12_T : Nat := 2304189318492200954
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096]
def s12_QM : List Nat := [1,4,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [53216]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 434041037028460038
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2,4]
def s13_QM : List Nat := [1,8,16,32,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 63 2 6 64 65 4095 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_1 : List (List Nat) := [[w15,w156],[w11,w157]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w3,w2,w156],[w11,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 2 [16]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 4 [12306]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 4485090715960753726
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32]
def s14_QM : List Nat := [1,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 7 5 3 8 4681 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,0,3,2]]
def s14_d_1 : List (List Nat) := [[w4,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 1 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w4,w1,w2],[w11,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 1) (nx := s14_x_1) (decHints s14_P 1 [0]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [801]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 7378697629483820646
def s15_R : List Nat := [0,1]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,4]
def s15_QM : List Nat := [1,8]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 3 2 2 4 5 15 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_1 : List (List Nat) := [[w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 2 := lowSearch s15_B s15_l_1 (by decide +kernel)

def s16_T : Nat := 844437815230467000
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (3689348814741910323,2,[2,3],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,3,[0,3,1],false),(71777214294589695,3,[0,2,1],false),(3689348814741910323,2,[2,3],false)]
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(1,0,1)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[],[2]],[3,4,5,7,8,9,11],[0,1,2,6,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,16,32,128,256,512,2048]
def s16_QM : List Nat := [1,2,4,64,1024,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,2,3,4,1,7,5,6,10,9,8]]
def s16_d_3 : List (List Nat) := [[w3,w4,w2,w158]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [3]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w3,w4,w2,w156,w17],[w159,w3,w4,w2,w17],[w3,w4,w2,w17,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 1) (nx := s16_x_3) (decHints s16_P 7 [20009990]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 3 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 3) (nx := s16_x_4) (decHints s16_P 17 [1322124829681271520,538]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 30962719891783790
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s17_B s13_B s13_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64]
def s17_QM : List Nat := [1,16,128,256,512,1024,2048,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [2016]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 7957419012188434030
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64]
def s18_QM : List Nat := [1,16,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 7 5 3 8 4681 32767 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,0,2,3]]
def s18_d_1 : List (List Nat) := [[w161,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_1 : LevelN true s18_T 1 s18_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 0) rfl rfl (by decide +kernel)
def s18_x_1 := toC16 s18_d_1
theorem s18_n_1 : 1 = s18_d_1.length := rfl
def s18_d_2 : List (List Nat) := [[w14,w3,w4],[w11,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 1) (nx := s18_x_1) (decHints s18_P 1 [0]) s18_cfg s18_l_1 s18_n_1 rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 2 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 2) (nx := s18_x_2) (decHints s18_P 4 [12801]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 12172289627275438316
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s19_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 265624004829622176
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,24,26),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s20_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (6148914691236517205,5,[3,4,1,2],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (1085102592571150095,4,[3,4,1],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (4919131752989213764,4,[3,4,2],false) := mkSlice (w := 2) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (361700864190383365,4,[3,4,1],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (723401728380766730,4,[3,4,1],false) := mkSlice (w := 1) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (18446462603027742720,4,[3,2,1,0],true) := mkSlice (w := 16) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (71777214294589695,3,[0,4,2],false) := mkSlice (w := 0) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_12 : SliceProp true s20_R s20_T (281470681808895,3,[0,3,2],false) := mkSlice (w := 0) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_13 : SliceProp true s20_R s20_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_14 : SliceProp true s20_R s20_T (57421771435671756,3,[0,4,2],false) := mkSlice (w := 2) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_15 : SliceProp true s20_R s20_T (56294136361779,3,[0,3,2],false) := mkSlice (w := 0) s20_B s10_B s10_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,6,[2,1,3,4],false),(3689348814741910323,6,[0,3,4,2],false),(14757395258967641292,6,[0,2,3,4],false),(2459565876494606882,5,[2,3,4],false),(6148914691236517205,5,[3,4,1,2],false),(1085102592571150095,4,[3,4,1],false),(4919131752989213764,4,[3,4,2],false),(361700864190383365,4,[3,4,1],false),(723401728380766730,4,[3,4,1],false),(18374966859414961920,4,[4,2,1,0],true),(18446462603027742720,4,[3,2,1,0],true),(71777214294589695,3,[0,4,2],false),(281470681808895,3,[0,3,2],false),(14355442858917939,3,[0,4,2],false),(57421771435671756,3,[0,4,2],false),(56294136361779,3,[0,3,2],false)]
set_option maxRecDepth 16384 in
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_15
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(0,[(0,2,3)]),(1,[(1,1,3)]),(2,[(1,1,2)]),(0,[(0,2,3),(1,2,3)]),(0,[(1,2,3)]),(2,[(1,2,3)]),(1,[(1,1,2)]),(0,[(2,2,3),(1,4,0)]),(0,[(2,2,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[],[3]],[5,7,8,9,10,11,13,15,16,17,18,19,21,23,24,25],[0,1,2,3,4,6,12,14,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [32,128,256,512,1024,2048,8192,32768,65536,131072,262144,524288,2097152,8388608,16777216,33554432]
def s20_QM : List Nat := [1,2,4,8,16,64,4096,16384,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 25 25 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,9,7,1,4,3,2,10,5,13,11,25,26,6,27,14],[28,15,36,8,37,12,30,31,32,33,29,19,23,17,18,38],[16,20,21,22,24]]
def s20_d_3 : List (List Nat) := [[w108,w14,w4,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 1 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w4,w2,w17,w162,w21],[w14,w4,w2,w122,w49],[w108,w14,w4,w17,w21],[w108,w3,w4,w2,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 1) (nx := s20_x_3) (decHints s20_P 2 [3595]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 4 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w14,w4,w2,w122,w17,w21],[w14,w4,w2,w17,w21,w49],[w61,w14,w4,w2,w17,w21],[w3,w4,w2,w122,w17,w163],[w61,w52,w3,w4,w2,w17],[w3,w4,w2,w17,w164,w21],[w3,w4,w2,w122,w49],[w108,w3,w4,w2,w17,w21],[w3,w4,w2,w136,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 4) (nx := s20_x_4) (decHints s20_P 43 [1962305777006498827,10430818549378393387,3747440951881798841,3711955219382]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 9 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w14,w4,w2,w17,w21],[w3,w4,w2,w17,w160,w21],[w165,w3,w4,w2,w17,w21],[w3,w4,w2,w122,w17,w21],[w3,w4,w2,w17,w21,w49],[w61,w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 9) (nx := s20_x_5) (decHints s20_P 202 [6365097281088017493,1948755179207994206,10017136024423529275,14034929710756074016,8172654201644584483,7666035054998489921,2173134942774370614,6632479066738178474,3907498621059467524,11210228214674400934,12789298312976446905,3995001590657337025,14659739197487068721,3967221794800234977,5448294595947916067,124347810216617]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 6 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 6) (nx := s20_x_6) (decHints s20_P 26 [3917628321180988128,13741286359419266606,129744821]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 3299325158078648
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s21_B s16_B s16_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4,5,7,11,12,13,15,16,17,19],[0,1,2,6,8,9,10,14,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,32,128,2048,4096,8192,32768,65536,131072,524288]
def s21_QM : List Nat := [1,2,4,64,256,512,1024,16384,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 : List (List Nat) := [[w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [118752]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 9001675928894202
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,16,17,18,19,20],[0,2,8,10,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def s22_QM : List Nat := [1,4,256,1024,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_6 : List (List Nat) := [[w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [135136]) s22_cfg (LevelN_nil true s22_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 110339874523447688
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,128,256]
def s23_QM : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 8191 3 13 8192 67117057 549755813887 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [53216]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 1067393862585034
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,6,7,9,11,14,15,16,17],[0,2,4,5,8,10,12,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,64,128,512,2048,16384,32768,65536,131072]
def s24_QM : List Nat := [1,4,16,32,256,1024,4096,8192,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_6 : List (List Nat) := [[w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [135136]) s24_cfg (LevelN_nil true s24_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 110544383686261640
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
def s25_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,7,8,9,11,12,13,15,19,23,24],[0,1,2,4,5,6,10,14,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,128,256,512,2048,4096,8192,32768,524288,8388608,16777216]
def s25_QM : List Nat := [1,2,4,16,32,64,1024,16384,65536,131072,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [135136]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 1943895850660535034
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s26_B s18_B s18_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s26_QM : List Nat := [1,4,256,1024,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1504]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 1880844493789993498
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [2,8,16]
def s27_QM : List Nat := [1,4,32,64,128]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 31 3 5 32 1057 32767 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3]]
def s27_d_1 : List (List Nat) := [[w3,w6],[w166,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_1 : LevelN true s27_T 1 s27_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 0) rfl rfl (by decide +kernel)
def s27_x_1 := toC16 s27_d_1
theorem s27_n_1 : 2 = s27_d_1.length := rfl
def s27_d_2 : List (List Nat) := [[w3,w1,w2],[w167,w3,w2],[w3,w168,w2],[w16,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 2) (nx := s27_x_1) (decHints s27_P 2 [16]) s27_cfg s27_l_1 s27_n_1 rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 4 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 4) (nx := s27_x_2) (decHints s27_P 4 [12816]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 552262331160725418
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,32,128,256,512,1024]
def s28_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [1504]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 16918030148870662856
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide)) (by decide +kernel)
def s29_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s29_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := []
def s29_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 243100552079059626
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,24,26),(2,17,21),(3,18,26),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (3689348814741910323,5,[0,3,4,2],false) := mkSlice (w := 0) s30_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (14355442858917939,4,[0,4,2],false) := mkSlice (w := 0) s30_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (57421771435671756,4,[0,4,2],false) := mkSlice (w := 2) s30_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(3689348814741910323,5,[0,3,4,2],false),(14757395258967641292,5,[0,2,3,4],false),(3472328296227680304,4,[0,3,4],false),(13889313184910721216,4,[0,3,4],false),(14355442858917939,4,[0,4,2],false),(57421771435671756,4,[0,4,2],false),(18446462603027742720,4,[2,3,1,0],true)]
set_option maxRecDepth 16384 in
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,7,9,11,13,15,16,17,18,19,20,22,24,25],[0,2,4,6,8,10,12,14,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,128,512,2048,8192,32768,65536,131072,262144,524288,1048576,4194304,16777216,33554432]
def s30_QM : List Nat := [1,4,16,64,256,1024,4096,16384,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 7 7 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,2,4,6,3,5,1,7,8,9,10]]
def s30_d_5 : List (List Nat) := [[w44,w3,w4,w2,w17,w21],[w169,w3,w4,w2,w17,w21],[w3,w4,w54,w17,w21],[w88,w3,w4,w2,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 19 [2670112530340331796,13138]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 4 = s30_d_5.length := rfl
def s30_d_6 : List (List Nat) := [[w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 4) (nx := s30_x_5) (decHints s30_P 27 [6919837391672709600,2441393969735689696,2606]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 12316407014408104684
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [4,8,32,64,128,512,2048,8192,32768]
def s31_QM : List Nat := [1,2,16,256,1024,4096,16384]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 17215852836331126512
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s32_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s32_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (71777214294589695,4,[2,0,4,1],false) := mkSlice (w := 0) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s32_B s10_B s10_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(1085102592571150095,4,[0,3,1,4],false),(71777214294589695,4,[2,0,4,1],false),(14355442858917939,3,[0,2,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,5,6,7,9,10,11,12,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,8,16,18,20,24,28])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s32_QM : List Nat := [1,2,4,8,256,65536,262144,1048576,16777216,268435456]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 5 5 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[1,0,3,2,5,6,7,8,9,10,11,12,13,4,14,17],[15,16,18,19,20,21,23,22,24,25]]
def s32_d_3 : List (List Nat) := [[w1,w15,w160,w21],[w1,w2,w170,w17],[w3,w1,w171,w21],[w3,w172,w2,w21],[w173,w3,w4,w160],[w174,w2,w160,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 6 = s32_d_3.length := rfl
def s32_d_4 : List (List Nat) := [[w175,w3,w4,w2,w21],[w1,w2,w15,w17,w21],[w1,w2,w17,w176,w21],[w169,w1,w2,w17,w21],[w3,w177,w1,w2,w21],[w175,w3,w1,w2,w21],[w3,w1,w2,w160,w21],[w165,w3,w1,w2,w21],[w167,w3,w2,w160,w21],[w3,w4,w15,w160,w21],[w3,w4,w2,w170,w17],[w173,w3,w4,w2,w17],[w3,w4,w156,w160,w21],[w3,w4,w178,w17,w21],[w3,w4,w2,w91,w21],[w179,w3,w2,w17,w21],[w3,w180,w2,w160,w21],[w179,w3,w2,w160,w21],[w3,w4,w160,w21,w163],[w135,w4,w2,w17,w21],[w93,w3,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 6) (nx := s32_x_3) (decHints s32_P 10 [654316095060]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 21 = s32_d_4.length := rfl
def s32_d_5 : List (List Nat) := [[w3,w4,w1,w2,w17,w21],[w3,w1,w2,w17,w21],[w167,w3,w2,w17,w21],[w3,w4,w2,w15,w17,w21],[w3,w4,w2,w17,w176,w21],[w3,w4,w2,w17,w21,w181],[w169,w3,w4,w2,w17,w21],[w3,w4,w2,w156,w17,w21],[w3,w4,w2,w17,w21,w73],[w87,w3,w4,w2,w17,w21],[w3,w4,w2,w17,w160,w21],[w3,w4,w2,w160,w21],[w165,w3,w4,w2,w21],[w3,w4,w2,w17,w21,w163],[w52,w3,w4,w2,w17,w21],[w3,w4,w2,w17,w21,w49],[w88,w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 21) (nx := s32_x_4) (decHints s32_P 58 [840351314198139936,7401019153346920464,1991324420479104183,2574690969630061371,1058586824440590883]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 17 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 17) (nx := s32_x_5) (decHints s32_P 44 [10457781859086505281,121632559045062817,12932988694951211835,179477288]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 29661044153082
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s33_B s17_B s17_L (by decide +kernel)
def s33_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,8,16,32,64,128,512,2048,4096]
def s33_QM : List Nat := [1,4,256,1024,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_5 : List (List Nat) := [[w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [3552]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 12297339283754773740
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,17,25),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s34_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s34_B s31_B s31_L (by decide +kernel)
def s34_Z : List SliceD := [(1085102592571150095,4,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(18374966859414961920,4,[0,1,2,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[2,3,5,6,7,10,11,13,14,15,19,21,23,25,27,29,31],[0,1,4,8,9,12,16,17,18,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [4,8,32,64,128,1024,2048,8192,16384,32768,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s34_QM : List Nat := [1,2,16,256,512,4096,65536,131072,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 3 3 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,1,2,3,4]]
def s34_d_4 : List (List Nat) := [[w11,w3,w4,w17,w21],[w3,w4,w156,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 2 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 2) (nx := s34_x_4) (decHints s34_P 12 [36284185977136]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 628261734531467448
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s35_B s10_B s10_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,16,32,128,2048]
def s35_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384,32768]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[2,0,1,3]]
def s35_d_3 : List (List Nat) := [[w0,w4,w2,w17],[w182,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 2 = s35_d_3.length := rfl
def s35_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 2) (nx := s35_x_3) (decHints s35_P 4 [12816]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 7318461065330714
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s36_B s13_B s13_L (by decide +kernel)
def s36_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [2,8,16]
def s36_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 8191 3 13 8192 67117057 549755813887 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [2016]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 283168147373949934
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s37_B s27_B s27_L (by decide +kernel)
def s37_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [2,4,8,32,64,128,256,512]
def s37_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [1504]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T : Nat := 48414434739880108
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
def s38_Z : List SliceD := []
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := fun _ h => by cases h
def s38_C : List (Nat × List (Nat × Nat × Nat)) := []
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide)) (by decide +kernel)
def s38_PM : List Nat := [4,8,32,128]
def s38_QM : List Nat := [1,2,16,64,256,512,1024,2048,4096,8192,16384,32768]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 0 0 4095 4 12 4096 68736258049 281474976710655 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := []
def s38_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T : Nat := 264027556895392682
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s39_B s7_B s7_L (by decide +kernel)
def s39_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [2,8,32,128,256,512]
def s39_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 1 [0]) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 4 := lowSearch s39_B s39_l_3 (by decide +kernel)

def s40_T : Nat := 12948046500200494
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
def s40_Z : List SliceD := []
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := fun _ h => by cases h
def s40_C : List (Nat × List (Nat × Nat × Nat)) := []
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide)) (by decide +kernel)
def s40_PM : List Nat := [2,4,8,32]
def s40_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 0 0 4095 4 12 4096 68736258049 281474976710655 s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := []
def s40_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_3 : LevelN true s40_T 3 s40_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 0 []) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 4 := lowSearch s40_B s40_l_3 (by decide +kernel)

def stop_T : Nat := 6154915988473992
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,18,22),(3,20,28),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,9,[1,5,2,0,4],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,8,[1,3,0,4,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (18374966859414961920,7,[1,0,5,2,4],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (14757395258967641292,7,[0,3,5,2,4],false) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,7,[5,1,0,3,4],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (4294967295,7,[1,0,3,4,2],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148914691236517205,7,[5,1,3,2,4],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446462603027742720,7,[2,5,0,3,1],true) := mkSlice (w := 16) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (4042322160,6,[0,1,3,4],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (16711935,6,[1,0,4,2],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1080880403494997760,6,[1,0,4,5],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (67555025218437360,6,[5,1,0,4],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4222189076152335,6,[1,4,5,0],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (57421771435671756,6,[0,5,2,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (868082074056920076,6,[0,3,4,5],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (15728880,5,[0,1,4],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3377751260921868,5,[0,4,5],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3689348814741910323,6,[5,2,4,3,0],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (18446744069414584320,6,[4,0,3,2,1],true) := mkSlice (w := 32) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (4278255360,5,[1,0,4,2],false) := mkSlice (w := 8) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (217020518514230019,5,[4,5,3,0],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (3674993371882992384,5,[5,2,4,0],false) := mkSlice (w := 8) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (14699973487531969536,5,[0,5,2,4],false) := mkSlice (w := 10) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (4919131752989213764,5,[5,3,2,4],false) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1229782938247303441,5,[5,2,4,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (6124988953138320640,4,[5,2,4],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (72340172838076673,4,[4,5,3],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (289360691352306692,4,[4,5,3],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (1224997790627664128,4,[5,2,4],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (4899991162510656512,4,[5,2,4],false) := mkSlice (w := 10) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (216176080698999552,4,[4,5,0],false) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (864704322795998208,4,[0,4,5],false) := mkSlice (w := 10) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (6148820867675914240,4,[2,3,5,1],true) := mkSlice (w := 16) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (4294901760,4,[2,0,3,1],true) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (71776119077928960,4,[0,2,1,5],true) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (17361641477096079360,4,[4,0,3,1],true) := mkSlice (w := 36) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (71777214277877760,4,[4,0,2,1],true) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (1085102592318504960,4,[4,0,3,1],true) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (1085086035472220160,4,[5,0,3,1],true) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,5,0,4],false) := mkSlice (w := 12) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (5787213827046133840,4,[5,1,3,4],false) := mkSlice (w := 4) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (3472328296227680304,4,[5,4,3,0],false) := mkSlice (w := 4) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (23925738098196565,4,[5,4,1,2],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (16711680,3,[2,0,1],true) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (67555025202708480,3,[4,0,1],true) := mkSlice (w := 36) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (251662080,3,[1,4,0],false) := mkSlice (w := 8) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (983055,3,[1,4,0],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (263882790727680,3,[1,5,0],false) := mkSlice (w := 12) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (16492674420480,3,[1,5,0],false) := mkSlice (w := 8) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (1030792151280,3,[1,5,0],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (3422604288,3,[0,4,2],false) := mkSlice (w := 10) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (13369548,3,[0,4,2],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (22518341739479120,3,[5,4,1],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (19140590478557252,3,[5,4,2],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (1157442765409226768,3,[5,4,3],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,9,[1,5,2,0,4],false),(1085102592571150095,8,[1,3,0,4,5],false),(18374966859414961920,7,[1,0,5,2,4],false),(14757395258967641292,7,[0,3,5,2,4],false),(17361641481138401520,7,[5,1,0,3,4],false),(4294967295,7,[1,0,3,4,2],false),(6148914691236517205,7,[5,1,3,2,4],false),(18446462603027742720,7,[2,5,0,3,1],true),(4042322160,6,[0,1,3,4],false),(16711935,6,[1,0,4,2],false),(1080880403494997760,6,[1,0,4,5],false),(67555025218437360,6,[5,1,0,4],false),(4222189076152335,6,[1,4,5,0],false),(57421771435671756,6,[0,5,2,4],false),(868082074056920076,6,[0,3,4,5],false),(15728880,5,[0,1,4],false),(3377751260921868,5,[0,4,5],false),(3689348814741910323,6,[5,2,4,3,0],false),(18446744069414584320,6,[4,0,3,2,1],true),(4278255360,5,[1,0,4,2],false),(217020518514230019,5,[4,5,3,0],false),(3674993371882992384,5,[5,2,4,0],false),(14699973487531969536,5,[0,5,2,4],false),(4919131752989213764,5,[5,3,2,4],false),(1229782938247303441,5,[5,2,4,3],false),(6124988953138320640,4,[5,2,4],false),(72340172838076673,4,[4,5,3],false),(289360691352306692,4,[4,5,3],false),(1224997790627664128,4,[5,2,4],false),(4899991162510656512,4,[5,2,4],false),(216176080698999552,4,[4,5,0],false),(864704322795998208,4,[0,4,5],false),(6148820867675914240,4,[2,3,5,1],true),(4294901760,4,[2,0,3,1],true),(71776119077928960,4,[0,2,1,5],true),(17361641477096079360,4,[4,0,3,1],true),(71777214277877760,4,[4,0,2,1],true),(1085102592318504960,4,[4,0,3,1],true),(1085086035472220160,4,[5,0,3,1],true),(17294086455919964160,4,[1,5,0,4],false),(5787213827046133840,4,[5,1,3,4],false),(3472328296227680304,4,[5,4,3,0],false),(23925738098196565,4,[5,4,1,2],false),(16711680,3,[2,0,1],true),(67555025202708480,3,[4,0,1],true),(251662080,3,[1,4,0],false),(983055,3,[1,4,0],false),(263882790727680,3,[1,5,0],false),(16492674420480,3,[1,5,0],false),(1030792151280,3,[1,5,0],false),(3422604288,3,[0,4,2],false),(13369548,3,[0,4,2],false),(22518341739479120,3,[5,4,1],false),(19140590478557252,3,[5,4,2],false),(1157442765409226768,3,[5,4,3],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(0,[(2,0,3)]),(47,[(1,1,2)]),(10,[(1,1,3)]),(8,[(0,0,1),(1,4,2)]),(1,[(1,2,4)]),(7,[(1,1,2)]),(0,[(1,1,3)]),(9,[(0,0,2),(3,4,1)]),(0,[(0,3,4),(0,5,0)]),(6,[(0,2,4)]),(6,[(0,2,4),(3,0,4)]),(18,[(0,1,4),(1,5,2)]),(0,[(3,1,3),(1,5,1)]),(6,[(3,3,4)]),(0,[(3,2,4)]),(2,[(3,3,4),(1,2,4)]),(6,[(3,0,4),(3,3,4)]),(13,[(3,1,3),(3,2,3)]),(0,[(0,3,4),(3,5,0)]),(10,[(1,2,3)]),(42,[(1,0,1)]),(0,[(0,0,3)]),(0,[(1,1,4)]),(1,[(1,3,4)]),(6,[(3,0,4)]),(3,[(3,2,4),(1,0,1)]),(0,[(3,1,4)]),(1,[(2,3,4)]),(0,[(0,0,3),(3,5,4)]),(30,[(1,1,2)]),(16,[(3,0,1),(1,0,2)]),(18,[(0,1,4),(3,5,0)]),(16,[(3,0,1)]),(30,[(2,0,2)]),(37,[(2,0,1)]),(18,[(2,0,1)]),(47,[(0,0,2),(1,3,1)]),(18,[(2,0,3),(2,0,1)]),(18,[(2,0,2),(2,0,1)]),(0,[(0,0,3),(1,5,1)]),(18,[(2,0,3),(0,0,4)]),(18,[(0,0,4),(0,0,2)]),(18,[(0,0,4)]),(29,[(3,1,2)]),(13,[(1,0,1)]),(18,[(2,0,4)]),(16,[(1,0,2)]),(8,[(3,2,3),(0,0,1)]),(8,[(0,0,1)]),(18,[(2,0,2)]),(6,[(0,0,4)]),(9,[(0,0,1)]),(7,[(1,0,2)]),(0,[(3,3,4)]),(0,[(1,3,4),(2,5,3)]),(0,[(0,3,4),(3,5,4)]),(1,[(3,2,3),(2,5,1)]),(7,[(1,2,3)]),(18,[(2,0,2),(2,5,1)]),(50,[(1,0,1)]),(48,[(0,0,2)]),(0,[(3,3,4),(0,0,4)]),(18,[(2,0,1),(0,0,4)]),(16,[(1,0,1)]),(47,[(0,0,2)]),(1,[(3,2,3)]),(0,[(0,0,3),(3,3,4)]),(0,[(3,1,4),(3,3,4)]),(5,[(3,1,3)]),(8,[(3,0,3)]),(0,[(3,3,4),(0,2,4)]),(1,[(1,2,3),(2,5,2)]),(10,[(3,1,2)]),(0,[(3,3,4),(1,5,1)]),(18,[(3,1,4)]),(37,[(0,1,3)]),(13,[(3,0,3),(1,4,1)]),(18,[(0,1,4)]),(13,[(3,1,3),(1,4,0)]),(14,[(2,2,3),(1,4,0)]),(16,[(2,1,2),(1,3,0)]),(0,[(3,3,4),(2,5,1)]),(16,[(2,1,2),(2,3,0)]),(19,[(2,2,3)]),(0,[(3,3,4),(2,0,3)]),(1,[(3,2,3),(0,0,2)]),(0,[(3,3,4),(0,0,4),(0,0,3)]),(1,[(0,0,2)]),(0,[(3,2,4),(0,0,3)]),(0,[(3,2,4),(3,3,4)]),(0,[(3,2,4),(3,3,4),(2,0,3)]),(0,[(3,3,4),(1,1,4)]),(0,[(3,3,4),(1,1,4),(2,0,3)]),(0,[(0,0,3),(1,1,4)]),(1,[(0,0,2),(1,3,4)]),(1,[(0,0,2),(1,3,4),(3,2,3)]),(0,[(3,1,4),(3,3,4),(0,0,3)]),(0,[(3,1,4),(3,3,4),(2,0,3)]),(0,[(1,1,3),(2,0,3)]),(8,[(2,0,1),(3,4,3)]),(8,[(2,0,1)]),(0,[(1,1,3),(2,5,4)]),(8,[(2,0,3)]),(15,[(2,0,2)]),(1,[(0,0,2),(1,2,4)]),(0,[(0,0,3),(1,1,3)]),(0,[(0,0,4),(1,1,3)]),(0,[(0,0,4),(1,1,3),(0,0,3)]),(0,[(0,2,4),(1,1,3)]),(0,[(3,2,4),(1,1,3),(2,0,3)]),(15,[(0,0,1)]),(8,[(3,2,3),(2,0,1)]),(0,[(1,1,3),(0,5,4)]),(5,[(0,1,3)]),(8,[(0,0,3)]),(0,[(0,0,4)]),(0,[(3,2,4),(0,0,4)]),(0,[(0,0,3),(0,0,4)]),(0,[(3,1,4),(0,0,4)]),(0,[(3,1,4),(0,0,4),(0,0,3)]),(0,[(0,2,4)]),(1,[(0,3,4)]),(16,[(2,1,2)]),(8,[(0,0,1),(1,0,1)]),(0,[(3,2,4),(2,0,3)]),(11,[(0,1,2),(1,4,3)]),(0,[(3,2,4),(1,1,4),(2,0,3)]),(3,[(3,3,4),(1,2,4)]),(18,[(2,0,3),(0,1,4)]),(0,[(3,1,4),(3,2,4),(2,0,3)]),(7,[(1,0,1)]),(11,[(2,1,2),(3,4,1)]),(29,[(1,0,2)]),(1,[(0,0,2),(0,3,4)]),(3,[(1,2,3),(0,5,4)]),(14,[(0,2,3)]),(16,[(0,1,2)]),(1,[(0,0,2),(0,3,4),(1,3,4)]),(7,[(3,0,1)]),(0,[(0,1,4),(2,0,3)]),(5,[(2,0,1)]),(0,[(1,1,4),(2,0,3)]),(3,[(1,2,4)]),(0,[(1,1,4),(2,5,3)]),(7,[(3,2,4)]),(16,[(1,1,2),(2,3,0)]),(8,[(0,0,1),(1,4,3)]),(0,[(3,1,4),(2,0,3)]),(0,[(3,1,4),(0,0,3)]),(1,[(2,3,4),(0,0,2)]),(7,[(1,2,4),(1,2,3)]),(13,[(1,0,3),(2,4,1)]),(14,[(1,2,3)]),(7,[(1,2,4)]),(8,[(1,0,1)]),(8,[(1,0,1),(1,1,2)]),(18,[(1,1,4)]),(28,[(3,1,2)]),(8,[(3,2,3),(1,0,1)]),(13,[(3,2,3),(1,1,3)]),(15,[(1,0,1)]),(18,[(2,0,3),(3,1,4)]),(18,[(2,0,3),(1,1,4)]),(0,[(1,0,3),(1,1,4)]),(18,[(0,0,2),(3,1,4)]),(8,[(2,0,1),(1,4,2)]),(13,[(1,1,3)]),(50,[(2,1,2)]),(5,[(0,0,3)]),(9,[(0,0,2)]),(8,[(2,0,1),(1,1,2)]),(15,[(2,0,1),(1,3,2)]),(0,[(3,1,4),(1,5,3)]),(1,[(3,3,4),(1,5,2)]),(1,[(3,3,4)]),(18,[(2,0,1),(0,5,4)]),(0,[(3,3,4),(0,5,0)]),(18,[(3,1,4),(3,5,0)]),(15,[(3,0,1),(3,3,2)]),(0,[(2,0,3),(3,5,4)]),(23,[(3,0,3)]),(16,[(3,0,1),(2,0,2)]),(36,[(2,0,1)]),(27,[(0,0,1)]),(29,[(0,0,2)]),(8,[(3,0,1)]),(0,[(2,0,3),(1,5,1)]),(9,[(2,0,1)]),(0,[(1,1,3),(3,5,0)]),(0,[(2,0,3),(0,3,4)]),(23,[(3,0,3),(3,2,3)]),(29,[(3,0,2)]),(11,[(2,1,2)]),(16,[(3,0,1),(1,3,2)]),(36,[(3,1,3)]),(47,[(2,0,2)]),(0,[(2,0,1),(2,0,3),(3,3,4)]),(16,[(2,0,2),(3,3,1)]),(15,[(3,0,1)]),(0,[(3,1,3),(2,0,3)]),(29,[(3,0,2),(3,1,2)]),(0,[(2,0,1)]),(0,[(2,0,1),(2,0,3)]),(0,[(1,3,4)]),(0,[(2,3,4),(1,5,4)]),(2,[(1,1,4)]),(10,[(1,1,2)]),(15,[(1,0,2),(0,3,1)]),(8,[(1,0,2),(1,0,3)]),(0,[(1,2,3),(1,3,4)]),(8,[(1,0,2),(0,4,3)]),(0,[(0,3,4)]),(8,[(1,0,3)]),(1,[(1,2,3)]),(7,[(1,0,2),(0,5,4)]),(8,[(1,0,3),(2,4,1)]),(7,[(1,0,2),(2,5,4)]),(4,[(1,2,4)]),(8,[(3,2,3),(1,0,3)]),(4,[(2,2,4)]),(8,[(3,2,3),(3,0,3)]),(8,[(3,1,3)]),(8,[(1,1,2),(1,1,3)]),(4,[(1,1,4)]),(8,[(1,1,3)]),(11,[(1,1,3)]),(8,[(1,1,2),(0,4,3)]),(26,[(2,0,2)]),(27,[(2,0,2)]),(4,[(3,3,4),(1,5,2)]),(8,[(3,2,3),(1,4,0)]),(7,[(3,0,2)]),(11,[(1,2,3)]),(0,[(1,3,4),(0,5,0)]),(7,[(1,2,3),(1,1,2)]),(10,[(1,1,2),(1,1,3)]),(0,[(1,3,4),(1,1,3)]),(37,[(1,1,2)]),(0,[(0,3,4),(1,1,3)]),(18,[(1,1,2),(0,5,0)]),(18,[(1,1,2),(1,0,1)]),(18,[(1,1,2)]),(7,[(1,2,3),(1,0,1)]),(7,[(3,0,1),(1,2,3)]),(0,[(0,3,4),(1,3,4),(1,1,3)]),(36,[(0,0,1)]),(0,[(1,1,3),(3,3,4)]),(1,[(3,2,3),(1,2,4)]),(10,[(3,1,2),(1,1,3)]),(0,[(3,3,4),(0,3,4),(1,1,3)]),(18,[(2,0,1),(1,1,2)]),(0,[(3,1,3),(3,3,4)]),(0,[(3,1,4),(1,1,3),(0,3,4)]),(0,[(3,1,4),(0,3,4)]),(0,[(3,1,3)]),(18,[(0,0,4),(1,1,2)]),(35,[(1,1,2),(0,4,0)]),(37,[(1,1,2),(0,4,0)]),(26,[(0,0,2)]),(0,[(1,1,3),(2,3,4)]),(10,[(2,1,3)]),(1,[(3,2,4)]),(1,[(2,3,4),(3,2,4)]),(8,[(1,0,2),(2,4,1)]),(16,[(1,1,2)]),(0,[(2,0,1),(0,3,4),(2,0,3)]),(0,[(0,2,4),(0,3,4),(1,1,3)]),(1,[(2,3,4),(1,5,2)]),(0,[(3,2,4),(0,3,4),(2,0,3)]),(53,[(2,1,2)]),(0,[(3,2,4),(1,3,4)]),(8,[(3,2,3),(2,4,0)]),(52,[(1,0,1)]),(16,[(0,0,2),(1,1,2)]),(1,[(1,3,4),(2,5,2)]),(1,[(2,0,4)]),(0,[(0,3,4),(1,1,4)]),(0,[(0,3,4),(1,1,4),(2,0,3)]),(0,[(3,1,4),(0,3,4),(2,0,3)]),(0,[(0,3,4),(1,5,1)]),(0,[(0,3,4),(2,1,3)]),(0,[(3,1,4),(0,3,4),(2,1,3)]),(0,[(2,3,4)]),(22,[(1,1,2),(0,4,3)]),(18,[(0,0,1),(1,5,2)]),(8,[(0,0,3),(1,4,2)]),(18,[(2,0,3),(0,0,1)]),(8,[(3,2,3),(0,0,3)]),(18,[(0,0,1)]),(7,[(3,2,3)]),(18,[(1,0,1)]),(7,[(1,1,4)]),(7,[(3,1,4),(1,5,2)]),(7,[(3,1,4),(1,5,3)]),(7,[(3,1,4)]),(0,[(1,3,4),(2,5,1)]),(0,[(0,2,4),(1,3,4)]),(1,[(0,3,4),(1,2,3)]),(0,[(1,1,4),(2,3,4)]),(1,[(2,3,4),(1,2,3)]),(0,[(3,1,4),(1,3,4)]),(0,[(2,3,4),(1,5,1)]),(0,[(0,0,4),(1,5,3)]),(5,[(0,0,3),(1,5,1)]),(0,[(2,0,1),(3,3,4)]),(0,[(3,3,4),(3,5,0)]),(35,[(2,0,1)]),(9,[(3,1,2)]),(10,[(3,1,2),(2,1,3)]),(1,[(3,2,3),(1,5,4)]),(9,[(0,2,3),(3,1,2)]),(15,[(3,0,2)]),(19,[(3,1,2)]),(0,[(0,2,4),(1,1,3),(3,3,4)]),(0,[(0,0,4),(1,1,3),(3,3,4)]),(0,[(2,0,4),(1,1,3),(3,3,4)]),(8,[(2,0,3),(3,0,3)]),(47,[(3,1,2)]),(0,[(3,3,4),(0,2,4),(3,1,3)]),(0,[(2,0,4),(3,3,4)]),(1,[(3,2,3),(1,3,4)]),(18,[(1,0,4),(2,5,1)]),(18,[(1,0,4)]),(18,[(2,0,4),(1,5,1)]),(0,[(2,0,1),(1,1,3)]),(0,[(3,1,4),(1,1,3)]),(0,[(1,1,3),(0,5,0)]),(18,[(3,2,4)]),(1,[(0,3,4),(1,2,4)]),(0,[(3,1,3),(3,5,0)]),(0,[(3,1,3),(3,5,4)]),(0,[(3,1,3),(0,2,4)]),(8,[(0,1,3)]),(8,[(0,1,3),(1,4,0)]),(9,[(0,0,2),(1,4,1)]),(0,[(0,0,4),(1,5,1)]),(0,[(2,0,1),(3,5,4)]),(0,[(2,0,1),(0,5,4)]),(0,[(2,0,1),(0,0,4)]),(8,[(3,2,3),(0,1,3)]),(0,[(2,0,4),(1,5,1)]),(0,[(2,0,4)]),(8,[(3,2,3),(3,1,3)]),(0,[(2,0,1),(1,5,3)]),(0,[(2,0,1),(1,5,4)]),(1,[(0,3,4),(1,5,2)]),(0,[(3,1,4),(0,2,4)]),(0,[(3,2,4),(2,3,4)]),(15,[(1,0,2),(2,3,1)]),(15,[(1,1,2)]),(15,[(2,1,2)]),(7,[(3,2,3),(1,0,1)]),(14,[(0,2,3),(1,2,3)]),(1,[(0,3,4),(1,3,4)]),(10,[(3,1,3)]),(0,[(3,1,4),(3,5,0)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,7,11,15,16,18,19,20,24,26,27,32,40,44,50,52],[0,1,2,4,6,8,10,14,17,22,23,28,51,54,56,58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,128,2048,32768,65536,262144,524288,1048576,16777216,67108864,134217728,4294967296,1099511627776,17592186044416,1125899906842624,4503599627370496]
def stop_QM : List Nat := [1,2,4,16,64,256,1024,16384,131072,4194304,8388608,268435456,2251799813685248,18014398509481984,72057594037927936,288230376151711744]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 411 411 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[26,9,28,32,15,7,47,10,8,14,24,6,23,19,11,5],[3,13,21,16,4,20,17,18,2,33,30,1,27,50,29,0],[22,35,43,34,40,38,98,31,45,25,44,60,112,41,37,39],[42,57,52,79,36,177,56,88,49,68,199,103,90,48,72,123],[289,129,87,195,124,294,115,212,105,296,267,54,240,71,84,185],[64,275,127,265,235,107,208,261,346,51,303,190,89,301,108,120],[262,284,53,74,85,187,238,134,233,246,75,282,104,197,65,133],[58,93,118,155,216,12,223,99,193,293,100,302,119,268,273,209],[207,349,344,59,132,106,345,242,113,276,61,182,239,285,111,82],[138,362,109,146,97,286,69,137,403,258,411,245,253,128,167,272],[227,248,80,366,168,198,165,205,287,250,81,283,430,70,502,348],[630,152,169,176,412,425,426,428,443,460,461,507,523,529,387,648],[63,125,414,416,419,420,423,429,431,432,433,95,102,474,476,479],[480,483,147,486,487,490,492,493,499,521,588,315,196,413,421,424],[427,446,449,464,468,232,473,475,255,489,269,494,505,517,519,525],[534,539,326,558,570,579,590,619,633,646,191,400,202,415,417,422],[434,435,441,445,154,448,465,466,467,469,477]]
def stop_d_3 : List (List Nat) := [[w183,w0,w17,w184],[w185,w0,w186,w184]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w88,w52,w187,w4,w188],[w183,w0,w17,w21,w189],[w185,w0,w186,w21,w189],[w185,w0,w168,w17,w184],[w4,w176,w190,w181,w191],[w3,w4,w176,w190,w192],[w193,w194,w3,w4,w2],[w195,w2,w21,w196,w191],[w197,w3,w4,w190,w198],[w185,w3,w4,w176,w190],[w3,w4,w199,w190,w198],[w200,w2,w201,w188,w202],[w169,w200,w2,w188,w203],[w169,w200,w2,w204,w188],[w4,w2,w201,w205,w202],[w206,w169,w4,w207,w17],[w169,w208,w207,w17,w188],[w169,w209,w208,w17,w210],[w185,w211,w2,w17,w184],[w212,w185,w4,w2,w213],[w183,w3,w4,w17,w184],[w185,w3,w4,w186,w184],[w185,w214,w4,w2,w184],[w185,w215,w2,w201,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 11 [1094260357550571359,42783509046702029]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w216,w185,w3,w4,w190]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 1 [124]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 25 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w52,w4,w217,w21,w188,w191],[w2,w217,w92,w21,w188,w191],[w195,w2,w217,w21,w188,w191],[w4,w2,w217,w21,w188,w218],[w219,w4,w2,w217,w21,w188],[w4,w2,w217,w188,w191,w192],[w220,w4,w2,w217,w188,w191],[w4,w2,w221,w21,w188,w191],[w195,w3,w2,w21,w188,w222],[w195,w3,w2,w217,w188,w198],[w4,w2,w217,w223,w188,w198],[w3,w2,w217,w92,w188,w198],[w88,w52,w224,w4,w188,w191],[w225,w169,w226,w2,w188,w227],[w169,w2,w17,w114,w188,w227],[w52,w169,w226,w17,w188,w227],[w169,w226,w2,w122,w188,w227],[w169,w4,w54,w17,w228,w227],[w88,w52,w169,w4,w188,w227],[w88,w169,w4,w2,w228,w227],[w229,w230,w4,w231,w2,w188],[w232,w4,w231,w54,w17,w188],[w229,w169,w233,w4,w2,w188],[w230,w187,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 11 [15074462622164070623,1015677055737]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w169,w4,w234,w54,w17,w188],[w88,w169,w4,w234,w2,w188],[w0,w2,w17,w114,w188,w202],[w169,w187,w4,w54,w17,w188],[w88,w169,w187,w4,w2,w188],[w220,w4,w235,w2,w21,w188],[w52,w187,w4,w17,w21,w188],[w88,w187,w4,w2,w21,w188],[w220,w88,w52,w0,w4,w188],[w220,w4,w2,w236,w21,w188],[w169,w4,w54,w17,w237,w188],[w88,w169,w4,w2,w237,w188],[w169,w0,w2,w17,w238,w188],[w193,w239,w4,w2,w17,w188],[w88,w52,w0,w4,w240,w188],[w4,w2,w236,w240,w21,w188],[w241,w3,w4,w2,w17,w184],[w185,w0,w168,w17,w21,w189],[w185,w0,w4,w2,w17,w184],[w3,w168,w17,w21,w242,w188],[w183,w0,w2,w17,w21,w188],[w185,w0,w2,w186,w21,w188],[w185,w0,w243,w2,w17,w188],[w185,w0,w244,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 18 [12750666971401650399,17349549181608787039,12652853873702252439,9178610]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w185,w0,w2,w17,w114,w188],[w229,w52,w4,w1,w176,w191],[w88,w52,w245,w4,w1,w188],[w229,w52,w246,w1,w17,w188],[w245,w1,w2,w247,w21,w188],[w229,w4,w1,w2,w248,w188],[w52,w3,w249,w21,w250],[w229,w251,w3,w226,w17,w188],[w229,w88,w251,w3,w4,w188],[w88,w52,w13,w245,w4,w188],[w52,w252,w253,w17,w188,w191],[w3,w252,w2,w254,w21,w188],[w255,w169,w4,w2,w21,w188],[w169,w4,w2,w256,w21,w188],[w167,w4,w2,w201,w188,w202],[w220,w167,w4,w2,w201,w188],[w52,w167,w169,w4,w201,w188],[w167,w185,w4,w2,w201,w188],[w167,w169,w4,w2,w204,w188],[w167,w257,w4,w2,w17,w21],[w167,w232,w4,w54,w17,w202],[w167,w4,w54,w17,w228,w202],[w88,w52,w167,w4,w188,w202],[w220,w88,w167,w209,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 16 [71208902258850683,14757331706379733899]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w220,w88,w52,w167,w4,w188],[w88,w167,w169,w4,w258,w188],[w167,w169,w4,w207,w17,w188],[w229,w52,w167,w169,w17,w259],[w88,w52,w167,w4,w240,w188],[w167,w185,w4,w2,w17,w184],[w260,w2,w176,w21,w181,w188],[w260,w2,w176,w21,w188],[w4,w2,w261,w21,w181,w191],[w4,w2,w176,w184,w181,w191],[w4,w176,w262,w21,w181,w191],[w263,w4,w2,w176,w21,w191],[w3,w4,w2,w261,w181,w198],[w264,w265,w3,w4,w2,w201],[w3,w4,w176,w190,w181,w188],[w3,w4,w176,w262,w181,w198],[w3,w4,w176,w262,w21,w192],[w4,w2,w201,w223,w188,w202],[w169,w4,w54,w201,w188,w191],[w52,w169,w4,w201,w188,w191],[w266,w169,w4,w2,w201,w188],[w169,w4,w2,w223,w188,w203],[w229,w3,w4,w54,w201,w191],[w229,w52,w3,w4,w201,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 39 [139678057095954571,1104212912114889184,14921199756080607995,17496416511448780354,18003297784199758216,275442]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w229,w230,w52,w3,w4,w191],[w194,w3,w4,w2,w21,w191],[w193,w3,w4,w2,w261,w21],[w229,w266,w3,w4,w2,w176],[w229,w266,w3,w4,w2,w201],[w3,w4,w176,w190,w21,w191],[w193,w3,w4,w176,w262,w21],[w193,w267,w3,w4,w2,w176],[w197,w4,w262,w21,w191],[w268,w4,w2,w21,w188,w191],[w269,w4,w270,w176,w21,w188],[w269,w268,w4,w2,w21,w188],[w52,w269,w4,w176,w21,w188],[w269,w4,w2,w201,w21,w188],[w52,w87,w4,w201,w188,w191],[w271,w4,w2,w201,w188,w191],[w272,w4,w2,w21,w188,w191],[w52,w273,w4,w176,w188,w191],[w273,w4,w2,w201,w188,w191],[w193,w273,w4,w2,w176,w188],[w274,w4,w176,w21,w188,w191],[w4,w2,w275,w21,w188,w191],[w230,w52,w4,w240,w188,w191],[w276,w4,w2,w201,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 17 [10316901424750148851,17492015986154089240,926015281]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w4,w2,w201,w277,w21,w188],[w195,w278,w2,w21,w188,w191],[w193,w4,w176,w262,w21,w191],[w229,w279,w3,w4,w54,w201],[w229,w3,w4,w2,w201,w280],[w197,w3,w4,w190,w21,w188],[w197,w3,w4,w262,w21,w198],[w52,w281,w176,w21,w188,w259],[w281,w2,w201,w21,w188,w259],[w52,w3,w4,w201,w188,w282],[w52,w87,w3,w283,w21,w188],[w229,w52,w3,w4,w201,w259],[w284,w2,w176,w21,w285,w188],[w52,w3,w4,w286,w21,w188],[w255,w4,w2,w201,w21,w188],[w229,w3,w4,w2,w287,w21],[w3,w245,w4,w54,w201,w188],[w52,w288,w4,w201,w21,w188],[w52,w3,w4,w201,w21,w289],[w52,w3,w245,w4,w201,w188],[w229,w52,w290,w4,w176,w188],[w229,w52,w3,w291,w4,w188],[w3,w4,w2,w292,w198],[w185,w3,w4,w2,w261,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 24 [17982816578138448351,1070839728424579869,15880516674428010287,4076059151]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w185,w3,w4,w2,w176,w184],[w211,w2,w176,w21,w213,w188],[w293,w2,w176,w21,w213,w188],[w3,w4,w201,w262,w198],[w195,w3,w2,w21,w188,w196],[w3,w4,w294,w2,w201,w188],[w3,w4,w201,w295,w198],[w296,w3,w4,w2,w201,w198],[w296,w3,w4,w2,w201],[w229,w290,w4,w2,w201,w188],[w3,w4,w176,w190,w198],[w185,w3,w4,w176,w262,w21],[w3,w4,w199,w262,w21,w198],[w297,w2,w17,w21,w188,w191],[w169,w226,w298,w2,w17,w188],[w299,w4,w2,w201,w188,w202],[w169,w200,w2,w201,w188],[w169,w4,w2,w201,w188,w300],[w169,w299,w4,w2,w188,w203],[w169,w200,w2,w21,w188,w301],[w169,w299,w4,w2,w301,w198],[w230,w200,w2,w21,w188,w202],[w230,w169,w200,w2,w188,w198],[w169,w299,w4,w2,w204,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 71 [17509765628101328687,17763026729805137452,14280055696305236509,7065978632064384461,12175639771347182095,4961905751209119708,17640427869436444463,12752944002961297312,18090872828232411663,1319196167556896]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w169,w299,w4,w54,w188,w191],[w169,w200,w299,w54,w188],[w302,w169,w299,w54,w188],[w169,w4,w2,w201,w301,w191],[w169,w4,w2,w201,w301,w300],[w3,w4,w2,w201,w303,w202],[w169,w4,w2,w201,w205,w188],[w169,w4,w2,w201,w303,w191],[w169,w4,w2,w201,w303,w205],[w169,w3,w4,w2,w303,w204],[w230,w4,w2,w201,w202,w191],[w169,w4,w2,w205,w21,w301],[w169,w3,w4,w2,w204,w301],[w230,w4,w2,w205,w21,w202],[w169,w4,w2,w204,w188,w191],[w304,w169,w4,w2,w188,w191],[w305,w169,w4,w54,w188],[w88,w169,w4,w2,w306,w202],[w226,w4,w2,w223,w188,w202],[w4,w54,w223,w188,w202],[w169,w299,w4,w2,w307,w202],[w88,w169,w200,w2,w188,w202],[w88,w169,w4,w2,w205,w202],[w88,w4,w2,w205,w21,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 57 [8974548758986329293,17852515761324391629,4017350539829346055,4215204870518083371,2281066680427380605,4562977088464857087,15428756481804875712,1643379964]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w220,w3,w4,w54,w223,w188],[w220,w4,w54,w223,w188],[w88,w169,w4,w258,w191],[w169,w308,w4,w54,w17,w191],[w88,w169,w308,w4,w2,w191],[w169,w4,w54,w207,w17,w191],[w169,w4,w207,w17,w191],[w169,w209,w4,w54,w17,w309],[w206,w169,w209,w4,w54,w17],[w169,w4,w310,w207,w17,w188],[w169,w209,w208,w54,w17,w188],[w169,w209,w4,w310,w17,w210],[w169,w3,w4,w207,w17,w210],[w52,w269,w169,w4,w17,w188],[w311,w169,w4,w2,w188,w191],[w193,w169,w4,w2,w312,w17],[w313,w169,w4,w54,w188],[w169,w4,w2,w223,w188,w314],[w229,w52,w169,w315,w4,w17],[w88,w52,w169,w200,w188],[w88,w169,w316,w4,w188],[w169,w200,w2,w188,w307],[w269,w4,w317,w2,w21,w188],[w229,w52,w269,w3,w4,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 74 [5172315001522961211,15220068320794245252,6555973383192706011,17955795663644615135,9213626610533539015,18072339894093880828,8936267300974935345,13604666994320932947,14897916092530011187,46]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w3,w4,w2,w318,w21,w188],[w269,w4,w2,w223,w21,w188],[w229,w226,w4,w2,w223,w191],[w319,w52,w320,w17,w21,w191],[w4,w2,w321,w322,w21,w191],[w4,w2,w223,w322,w21,w191],[w229,w52,w3,w299,w4,w191],[w52,w3,w299,w4,w240,w188],[w4,w54,w223,w323,w188],[w279,w4,w2,w324,w325,w21],[w229,w4,w281,w2,w223,w188],[w255,w326,w4,w2,w21,w188],[w326,w4,w2,w324,w188],[w52,w3,w4,w325,w21,w188],[w2,w325,w92,w21,w188],[w3,w245,w4,w54,w223,w188],[w88,w52,w3,w4,w327,w328],[w52,w329,w3,w4,w17,w289],[w88,w52,w3,w4,w330,w289],[w52,w200,w3,w188,w307],[w229,w331,w52,w290,w4,w188],[w200,w3,w2,w21,w300,w189],[w185,w3,w4,w2,w332,w21],[w216,w185,w3,w4,w2,w184]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 42 [4268061955231738683,4340382382054949734,8958499478656638918,18157260856989631791,3434930388977381487,15923679]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w333,w185,w3,w4,w17,w184],[w12,w185,w3,w4,w17,w184],[w185,w4,w2,w17,w184,w213],[w334,w185,w4,w2,w17,w184],[w185,w3,w168,w4,w17,w184],[w212,w185,w3,w4,w2,w184],[w3,w211,w2,w17,w184,w198],[w212,w3,w4,w2,w213,w198],[w3,w214,w4,w2,w184,w198],[w302,w2,w205,w21,w188],[w3,w2,w335,w21,w188],[w302,w3,w336,w21,w188],[w337,w3,w2,w21,w188],[w302,w3,w338,w21,w188],[w339,w2,w205,w21,w188],[w340,w3,w2,w17,w21,w188],[w185,w341,w4,w2,w201,w188],[w216,w185,w215,w2,w21,w188],[w185,w3,w4,w2,w201,w301],[w216,w185,w3,w4,w262,w21],[w229,w3,w4,w2,w342,w188],[w3,w245,w4,w2,w343,w188],[w229,w290,w4,w2,w344,w188],[w229,w4,w345,w2,w223,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 25) (nx := stop_x_4) (decHints stop_P 68 [10365315120124170092,17388143027217033463,14193364986829418440,17072157545898492910,10127694840957013132,14798701435827207884,14034000127657035975,15346236473393854647,17507679570834373756,4454095]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4))) ++ ((stop_d_5_5 ++ (stop_d_5_6 ++ stop_d_5_7)) ++ (stop_d_5_8 ++ (stop_d_5_9 ++ stop_d_5_10))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4))) (LevelN_append (LevelN_append stop_l_5_5 (LevelN_append stop_l_5_6 stop_l_5_7)) (LevelN_append stop_l_5_8 (LevelN_append stop_l_5_9 stop_l_5_10))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 264 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w226,w2,w346,w21,w188,w191],[w87,w2,w346,w21,w188,w191],[w52,w4,w346,w21,w188,w191],[w4,w2,w217,w21,w188,w191],[w4,w2,w346,w240,w21,w188,w191],[w193,w4,w2,w346,w21,w188,w191],[w52,w3,w347,w346,w21,w188],[w52,w3,w348,w346,w21,w188],[w52,w3,w4,w217,w21,w188],[w52,w3,w4,w346,w188,w198],[w229,w52,w3,w4,w346,w188],[w195,w3,w2,w217,w21,w188],[w3,w4,w2,w217,w21,w188,w222],[w3,w4,w2,w217,w188,w198],[w229,w3,w4,w2,w217,w188],[w349,w3,w4,w346,w21,w188],[w3,w4,w2,w350,w21,w188],[w351,w224,w4,w2,w21,w188,w191],[w352,w224,w4,w2,w21,w188,w191],[w353,w4,w2,w17,w21,w188,w191],[w224,w4,w54,w17,w21,w188,w191],[w224,w4,w54,w17,w188,w191],[w52,w224,w4,w17,w21,w188,w191],[w224,w4,w2,w122,w21,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 276 [851367362969676554,12806578362600448432,6048811151553974721,17725002504132887871,3096645858179235693,14949963819594506093,1955322892169425586,10064184100403565562,14275972960799628334,13816965285162669052,12705774608860838072,18426103678361079411,17524547815889495635,6050084158569866229,15867658423639065919,8590109585967100892,2446653199049942579,13060211311034557759,2499231873909634503,7678458801262409467,17427570915413561245,12174583511363818298,3743351294777307830,12916066862914977206,3708517811993075938,15124016967641414459,3110636370043126996,5908086861438606685,18285381048897057267,14065620777303220114,13328069810924105217,2699051]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w88,w224,w4,w2,w21,w188,w191],[w88,w224,w4,w2,w188,w191],[w224,w4,w2,w17,w240,w188,w191],[w193,w224,w4,w2,w17,w188,w191],[w88,w52,w224,w3,w4,w188],[w354,w169,w2,w17,w21,w188,w227],[w355,w169,w2,w17,w21,w188,w227],[w225,w169,w4,w2,w21,w188,w227],[w230,w169,w4,w2,w21,w188,w227],[w169,w2,w17,w55,w21,w188,w227],[w159,w169,w2,w17,w21,w188,w227],[w169,w226,w2,w17,w21,w188,w227],[w169,w226,w2,w17,w188,w227],[w87,w169,w2,w17,w21,w188,w227],[w169,w4,w54,w17,w21,w188,w227],[w169,w4,w54,w17,w188,w227],[w52,w169,w4,w17,w21,w188,w227],[w356,w169,w4,w2,w17,w21,w227],[w169,w4,w2,w122,w21,w188,w227],[w88,w169,w4,w2,w21,w188,w227],[w88,w169,w4,w2,w188,w227],[w169,w4,w2,w17,w228,w21,w227],[w52,w3,w226,w17,w21,w188,w227],[w3,w226,w2,w122,w21,w188,w227]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 144 [13672140414020427563,8338198361630253090,5743602146702049206,2578912336493367235,8920825147960784047,17008591655550435631,18109219454611615980,16927938300733666573,10588029389116678146,2178855115633229773,9155265192424562716,18217071884323768571,9207887424584757082,18175452974732895217,3232689402146841596,13510543780376546802,106512419981823]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w3,w226,w2,w17,w228,w21,w227],[w52,w87,w3,w17,w21,w188,w227],[w87,w3,w2,w17,w228,w21,w227],[w3,w4,w54,w17,w228,w21,w227],[w88,w52,w3,w4,w21,w188,w227],[w88,w52,w3,w4,w188,w227],[w88,w3,w4,w2,w228,w21,w227],[w357,w4,w231,w2,w17,w21,w188],[w230,w4,w231,w2,w21,w188],[w232,w4,w231,w2,w17,w21,w188],[w169,w226,w231,w2,w17,w188],[w169,w4,w231,w54,w17,w188],[w88,w169,w4,w231,w2,w188],[w229,w169,w4,w231,w2,w17,w188],[w169,w358,w2,w17,w21,w188],[w169,w359,w4,w2,w17,w21,w188],[w169,w233,w4,w2,w21,w188],[w220,w230,w0,w4,w2,w21,w188],[w229,w230,w169,w0,w4,w2,w188],[w169,w4,w234,w2,w17,w21,w188],[w232,w169,w0,w4,w54,w17,w188],[w88,w232,w169,w0,w4,w2,w188],[w0,w2,w17,w55,w21,w188,w202],[w159,w0,w2,w17,w21,w188,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 219 [10357254945115951327,13113451855763722172,14965725237176136687,4592487187035176911,13041088544251791539,14758542963656622015,2576687968226062030,15262088852944403470,16134419275368566332,13880570905428603504,2017708350487343278,377897532817027808,4526171364607925333,1021981498615607054,2814183325581951523,7201505651603100243,12805356369651535627,3466676606770810673,1138578440715485731,14898519803054313483,14788928106055601710,18414994532190449891,7851095623577833432,16079836339157024399,410354761381835392]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w356,w0,w4,w2,w17,w21,w202],[w169,w187,w4,w2,w17,w21,w188],[w220,w225,w0,w4,w2,w21,w188],[w220,w169,w0,w4,w54,w17,w188],[w220,w88,w169,w0,w4,w2,w188],[w187,w4,w2,w17,w21,w188],[w220,w0,w4,w54,w17,w21,w188],[w220,w52,w0,w4,w17,w21,w188],[w220,w0,w4,w2,w122,w21,w188],[w220,w88,w0,w4,w2,w21,w188],[w52,w169,w0,w226,w17,w188],[w169,w0,w4,w54,w17,w228,w188],[w229,w169,w0,w4,w54,w17,w188],[w52,w169,w0,w347,w17,w21,w188],[w52,w169,w0,w348,w17,w21,w188],[w88,w52,w169,w0,w4,w188],[w229,w52,w169,w0,w4,w17,w188],[w169,w0,w4,w2,w17,w189,w198],[w169,w0,w4,w2,w17,w184,w188],[w360,w0,w4,w2,w17,w21,w188],[w169,w361,w4,w2,w17,w21,w188],[w169,w0,w4,w362,w2,w17,w188],[w356,w169,w0,w4,w2,w17,w198],[w169,w363,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 134 [2160337170039307023,17920349875295346539,2160706834900213680,5727730105953874811,18171931166603416817,16087981018769248197,9199479633608768689,4590180683386653389,14775042641933431803,17496743796301165312,18144170635766578177,14099705955127364859,4431322902139124955,1007769336141352909,17370115022113063017,12455197403030620848,3372846668729514752,34918551526390830]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w88,w169,w0,w4,w2,w228,w188],[w229,w88,w169,w0,w4,w2,w188],[w169,w4,w2,w17,w21,w237,w188],[w169,w0,w2,w17,w55,w188,w198],[w159,w169,w0,w2,w17,w188,w198],[w239,w4,w2,w17,w21,w188,w191],[w364,w226,w2,w17,w21,w188,w191],[w364,w4,w54,w17,w21,w188,w191],[w193,w364,w4,w2,w17,w21,w188],[w52,w0,w226,w17,w21,w188,w191],[w52,w87,w0,w17,w21,w188,w191],[w0,w4,w54,w17,w240,w21,w188],[w88,w52,w0,w4,w21,w188,w191],[w88,w52,w0,w4,w188,w191],[w52,w0,w4,w17,w240,w21,w188],[w88,w0,w4,w2,w240,w21,w188],[w167,w4,w2,w17,w240,w21,w188],[w0,w4,w2,w122,w240,w21,w188],[w229,w52,w0,w3,w226,w17,w188],[w3,w226,w2,w17,w21,w237,w188],[w0,w226,w2,w17,w21,w365,w188],[w87,w3,w2,w17,w21,w237,w188],[w87,w0,w2,w17,w21,w365,w188],[w3,w4,w54,w17,w21,w237,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 72 [17744038406023965426,17007440332058054576,2277960213609820639,1094933101622832382,13327030278300617691,18288499609229312799,3601688173810491185,17518796056817532285,8861693405840501261,17751799858942834607,6102987771657]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w0,w4,w54,w17,w21,w365,w188],[w88,w52,w366,w3,w4,w188],[w52,w0,w367,w17,w21,w188],[w52,w0,w3,w249,w21,w188],[w52,w363,w3,w4,w21,w188],[w229,w88,w52,w0,w3,w4,w188],[w229,w368,w3,w4,w2,w17,w21],[w241,w3,w4,w2,w17,w21,w189],[w185,w0,w4,w2,w17,w21,w189],[w0,w3,w4,w2,w17,w184,w198],[w369,w3,w4,w2,w17,w21,w189],[w3,w4,w2,w17,w21,w242,w188],[w0,w4,w2,w17,w21,w213,w188],[w356,w241,w3,w4,w2,w17,w21],[w356,w185,w0,w4,w2,w17,w21],[w88,w3,w4,w2,w21,w237,w188],[w88,w0,w4,w2,w21,w365,w188],[w241,w3,w2,w17,w55,w21,w188],[w159,w241,w3,w2,w17,w21,w188],[w185,w0,w168,w2,w17,w21,w188],[w16,w185,w0,w2,w17,w21,w188],[w185,w0,w2,w17,w55,w21,w188],[w159,w185,w0,w2,w17,w21,w188],[w229,w4,w1,w2,w176,w181,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 155 [14190763241675667164,13458966597229325370,12952274135412881592,1007322753166757811,3102411398063037483,17273515753509728427,266753275673120241,12888017403790461741,13818921257803626680,10019224601762003722,9202840836013683707,12818154914643119867,4593617467758293487,13969912834246036863,4433162573015022019,2157240972386022620,2157593226054262620,8888941123977657196,5483684687213718257,13970038629465186267,18068968901980320468,236960797]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w264,w4,w1,w2,w176,w21,w188],[w52,w4,w1,w176,w21,w188,w191],[w4,w1,w2,w201,w21,w188,w191],[w229,w4,w1,w2,w176,w21,w191],[w52,w3,w4,w1,w201,w21,w188],[w52,w3,w4,w1,w176,w188,w198],[w229,w52,w3,w4,w1,w176,w188],[w3,w4,w1,w2,w201,w188,w198],[w229,w3,w4,w1,w2,w201,w188],[w245,w4,w1,w2,w176,w21,w188],[w370,w4,w1,w2,w17,w181,w188],[w264,w279,w4,w1,w2,w17,w21],[w229,w52,w3,w4,w1,w17,w191],[w52,w3,w1,w371,w21,w188],[w52,w3,w4,w17,w21,w372],[w229,w88,w52,w3,w4,w1,w188],[w52,w245,w4,w1,w17,w21,w188],[w229,w52,w245,w4,w1,w17,w188],[w229,w52,w373,w4,w1,w17,w188],[w88,w245,w4,w1,w2,w21,w188],[w229,w246,w1,w2,w17,w21,w188],[w246,w245,w1,w2,w17,w21,w188],[w229,w373,w4,w1,w2,w122,w188],[w52,w3,w4,w20,w188,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 95 [16713984795348957819,14757323907278711586,13699917033803677311,14055707989148149687,8072907634596940678,3246517885316926215,9205633408712754144,18172304565766966223,17784365146214939316,7826427091596635330,4899566612307671931,4452001458174280159,14616589124]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w229,w52,w3,w4,w20,w188],[w349,w3,w4,w20,w21,w188],[w374,w375,w3,w4,w21,w188],[w88,w375,w3,w4,w77,w188],[w374,w52,w3,w4,w77,w188],[w88,w52,w3,w4,w77,w188],[w52,w3,w348,w77,w17,w188],[w349,w3,w4,w77,w17,w188],[w245,w4,w77,w2,w17,w188],[w376,w4,w77,w2,w17,w188],[w3,w4,w77,w377,w17,w188],[w375,w3,w348,w77,w17,w188],[w374,w375,w3,w4,w77,w188],[w374,w375,w3,w4,w188],[w378,w3,w4,w77,w17,w188],[w3,w4,w77,w379,w17,w188],[w52,w3,w226,w17,w21,w188,w250],[w3,w226,w2,w17,w228,w21,w250],[w88,w52,w3,w4,w21,w188,w250],[w88,w52,w3,w4,w188,w250],[w3,w4,w377,w17,w21,w250],[w52,w3,w226,w17,w21,w250],[w3,w226,w2,w17,w380,w21,w250],[w52,w3,w348,w17,w21,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 360 [17446700814493233639,14703746680381181744,16767432608002674315,10032628588487074657,10024504696138074939,13118576473755366430,18104383540610953448,10051123106115872947,13309182034262586295,6195650925801454451,12819778156865566091,13153616691300464824,7812772735472371896,3703703827033726108,3328937218338580138,4149613176342494508,11310993538398841870,12684591444645163164,13601834512002279608,7055084405304025320,13972613474340615011,16488497042550501868,13972624293267499186,1024115023606815177,13904512983316706092,3936391865652546035,2219302426283172860,12410564860361604295,4594669686759337019,5238845850225277884,14323350287650328203,137760071962804175,1048100162905344782,10055298818480783603,14955056543386332313,13902867892465612987,113691663]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w88,w52,w3,w4,w21,w250],[w88,w52,w3,w4,w250],[w52,w3,w4,w17,w380,w21,w250],[w3,w4,w381,w17,w21,w250],[w251,w3,w226,w17,w21,w188],[w229,w52,w13,w3,w226,w17,w188],[w3,w226,w2,w17,w21,w382,w188],[w13,w245,w226,w2,w17,w21,w188],[w88,w52,w251,w3,w4,w188],[w88,w251,w3,w4,w21,w188],[w88,w251,w3,w4,w188],[w251,w3,w4,w17,w188,w198],[w229,w251,w3,w4,w17,w21,w188],[w229,w251,w3,w4,w17,w188],[w52,w13,w3,w249,w21,w188],[w52,w383,w3,w4,w21,w188],[w229,w88,w52,w13,w3,w4,w188],[w52,w383,w3,w4,w188],[w52,w3,w4,w384,w17,w188],[w52,w13,w245,w4,w17,w21,w188],[w52,w385,w3,w4,w17,w188],[w229,w52,w13,w245,w4,w17,w188],[w88,w13,w245,w4,w2,w21,w188],[w386,w3,w4,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 343 [1048143483518110915,1005121561263911651,10024674252130599917,4595874073981914060,14044671081433738891,17081574943571049531,10610427699753247596,13308146453461077561,13605159035252291992,6895281190205377790,14739006933386871801,9015796576051990155,4322113396203617708,14754724536490101643,12818213109238982844,17539847031390736184,13972613474340615132,14398545341285413356,13529864628095076314,1004407231623672296,3611829987679724397,14742882815263428413,3526848608876639180,2200918312086092574,13220522008666824927,10055338399804842472,4290676780288609024,1096822098771217211,14895853113620752572,18180415315334854847,13972615195469670580,18144101833817066999,10024674252139826171,18000639820056740638,428739574977278876,17780461430025670879,12889547984357213820,2447638364847159166,1006218835218169067,11164774678711463035,531603087625228]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w187,w245,w4,w2,w17,w21,w188],[w3,w4,w387,w17,w21,w188],[w388,w354,w2,w17,w21,w188,w191],[w52,w354,w4,w17,w21,w188,w191],[w354,w4,w2,w122,w21,w188,w191],[w52,w354,w3,w17,w21,w188,w259],[w252,w253,w2,w17,w21,w188,w191],[w52,w252,w4,w17,w21,w188,w191],[w52,w252,w4,w17,w188,w191],[w252,w4,w2,w122,w21,w188,w191],[w319,w52,w3,w252,w17,w21,w188],[w319,w3,w252,w2,w122,w21,w188],[w52,w3,w252,w4,w122,w188],[w349,w3,w252,w4,w17,w188],[w225,w169,w4,w2,w21,w188,w389],[w232,w169,w4,w2,w17,w21,w389],[w52,w169,w4,w17,w21,w188,w389],[w169,w4,w2,w122,w21,w188,w389],[w169,w4,w2,w17,w228,w21,w389],[w52,w3,w4,w17,w390,w188],[w391,w225,w169,w4,w2,w21,w188],[w391,w52,w169,w4,w17,w21,w188],[w391,w169,w4,w2,w122,w21,w188],[w167,w4,w2,w176,w21,w188,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 92 [14826099614198586419,3434837835047444353,2084317605883923405,15123082520091999677,14374308237672171382,17438494865390202831,18099845947010829837,14847793773202358293,13920369141809548786,9202964872331002048,6166257161381813276,12804458287938362576,47862]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w220,w167,w4,w2,w176,w21,w188],[w52,w167,w169,w4,w176,w21,w188],[w167,w169,w4,w2,w201,w21,w188],[w167,w169,w4,w2,w201,w188],[w167,w169,w4,w2,w176,w188,w198],[w229,w167,w169,w4,w2,w176,w188],[w52,w167,w4,w176,w21,w188,w191],[w167,w4,w2,w201,w21,w188,w191],[w167,w4,w2,w176,w240,w21,w188],[w52,w167,w3,w4,w201,w21,w188],[w52,w167,w3,w4,w176,w188,w198],[w229,w52,w167,w3,w4,w176,w188],[w167,w3,w4,w2,w201,w188,w198],[w229,w167,w3,w4,w2,w201,w188],[w167,w4,w2,w176,w21,w365,w188],[w167,w185,w4,w2,w176,w21,w188],[w167,w376,w4,w2,w176,w21,w188],[w52,w167,w4,w17,w21,w188,w392],[w167,w4,w2,w122,w21,w188,w392],[w167,w4,w2,w17,w228,w21,w392],[w229,w52,w167,w44,w4,w17,w188],[w167,w393,w4,w2,w21,w188,w202],[w167,w279,w4,w2,w17,w21,w202],[w220,w167,w393,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 70 [10024039714003970923,14749233100282514607,13470895559698812451,2246296690126733983,12871053797834736329,5747122868733588209,13167169692575068271,15050793833409362422,482007841313332395]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w167,w169,w4,w2,w17,w240,w188],[w167,w169,w370,w4,w2,w17,w188],[w220,w167,w394,w2,w17,w21,w188],[w395,w167,w169,w2,w17,w21,w188],[w229,w167,w169,w394,w2,w17,w188],[w220,w167,w396,w2,w17,w21,w188],[w167,w169,w2,w17,w21,w188,w397],[w229,w167,w169,w396,w2,w17,w188],[w230,w167,w4,w2,w21,w188,w202],[w220,w230,w167,w4,w2,w21,w188],[w230,w52,w167,w169,w4,w21,w188],[w230,w167,w169,w4,w2,w188,w198],[w229,w230,w167,w169,w4,w2,w188],[w167,w232,w4,w2,w17,w21,w202],[w167,w232,w169,w4,w54,w17,w188],[w88,w167,w232,w169,w4,w2,w188],[w167,w225,w4,w2,w21,w188,w202],[w167,w169,w4,w54,w17,w188,w202],[w88,w167,w169,w4,w2,w188,w202],[w229,w167,w169,w4,w2,w17,w202],[w167,w4,w54,w17,w21,w188,w202],[w52,w167,w4,w17,w21,w188,w202],[w356,w167,w4,w2,w17,w21,w202],[w167,w4,w2,w122,w21,w188,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 72 [3442433534487081231,12619986428537615822,14626934206323082187,17527956684536596239,11523899950189456496,2577359716815405508,14096000710770671967,14109094786965631825,8043162787761079123,7420031259653462518,774367]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w88,w167,w4,w2,w21,w188,w202],[w167,w4,w2,w17,w228,w21,w202],[w220,w167,w225,w4,w2,w21,w188],[w220,w167,w209,w4,w2,w17,w21],[w220,w167,w169,w4,w54,w17,w188],[w220,w88,w167,w169,w4,w2,w188],[w220,w167,w4,w54,w17,w21,w188],[w220,w52,w167,w4,w17,w21,w188],[w220,w167,w4,w2,w122,w21,w188],[w220,w88,w167,w4,w2,w21,w188],[w167,w169,w4,w258,w17,w21,w188],[w167,w169,w209,w4,w54,w17,w188],[w88,w167,w169,w209,w4,w2,w188],[w229,w167,w169,w209,w4,w2,w17],[w52,w167,w169,w17,w21,w188,w259],[w167,w169,w2,w17,w228,w21,w259],[w229,w167,w169,w2,w17,w21,w259],[w319,w52,w167,w169,w17,w21,w188],[w167,w169,w4,w54,w17,w228,w188],[w229,w167,w169,w4,w54,w17,w188],[w88,w52,w167,w169,w4,w188],[w229,w52,w167,w169,w4,w17,w188],[w167,w169,w4,w2,w17,w189,w198],[w167,w169,w4,w2,w17,w184,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 107 [16124565300789240287,937241424735108817,15149022607254614319,14265484001026204656,245998943583562233,14773462500582416863,14042750457797540143,18143067143843995427,14835693484664106889,805894030938533916,12442596928331191029,15835563047181335757,14312191254795619132,11498811697881271515,6985279633022978760,133935]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w167,w398,w4,w2,w17,w21,w188],[w167,w360,w4,w2,w17,w21,w188],[w167,w169,w4,w362,w2,w17,w188],[w356,w167,w169,w4,w2,w17,w198],[w88,w167,w169,w4,w2,w228,w188],[w229,w88,w167,w169,w4,w2,w188],[w167,w169,w399,w4,w2,w17,w188],[w229,w52,w167,w3,w4,w17,w191],[w167,w393,w4,w2,w240,w21,w188],[w52,w167,w253,w17,w21,w188,w191],[w167,w253,w2,w122,w21,w188,w191],[w167,w253,w2,w17,w240,w21,w188],[w52,w388,w167,w17,w21,w188,w191],[w167,w4,w54,w17,w240,w21,w188],[w88,w52,w167,w4,w21,w188,w191],[w88,w52,w167,w4,w188,w191],[w52,w167,w4,w17,w240,w21,w188],[w88,w167,w4,w2,w240,w21,w188],[w167,w4,w2,w122,w240,w21,w188],[w52,w167,w4,w17,w323,w21,w188],[w167,w4,w2,w400,w323,w21,w188],[w167,w4,w2,w122,w323,w21,w188],[w229,w52,w167,w3,w17,w21,w259],[w229,w52,w167,w3,w17,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 85 [6855535173357792091,16354328718630599713,17074007250867854364,11093698704983573279,1005516301752190623,2252678538135134123,2286778076925014515,17987111639698846195,14919848111655075993,13744334262669084402,15199964379408733182,17514225116868836655,48434950]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w52,w167,w3,w371,w21,w188],[w167,w4,w54,w17,w21,w365,w188],[w52,w3,w4,w17,w21,w401],[w229,w88,w52,w167,w3,w4,w188],[w167,w185,w4,w2,w17,w21,w189],[w167,w3,w4,w2,w17,w184,w198],[w167,w4,w2,w17,w21,w213,w188],[w356,w167,w185,w4,w2,w17,w21],[w88,w167,w4,w2,w21,w365,w188],[w167,w402,w2,w17,w21,w365,w188],[w403,w167,w2,w17,w21,w365,w188],[w167,w393,w185,w4,w2,w21,w188],[w167,w404,w185,w4,w2,w21,w188],[w216,w167,w185,w4,w2,w21,w188],[w167,w376,w4,w2,w405,w21,w188],[w10,w2,w176,w21,w181,w188],[w3,w406,w2,w201,w21,w188],[w10,w3,w2,w201,w21,w188],[w407,w3,w2,w17,w21,w188],[w3,w260,w2,w17,w21,w188],[w3,w2,w408,w21,w409,w188],[w3,w406,w2,w410,w21,w188],[w299,w4,w2,w170,w21,w188],[w200,w299,w2,w15,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 294 [5048160760430832429,13873690031711403780,13459782508867140278,14969911009203372527,2159979438551099899,13094464264775155086,4176726627550949783,13447725349831007324,4351532797074997681,12804793342185388860,2572610711267057137,8050104862948622834,6658606664288790267,4351536841820093214,2259782735244042044,17576102230178074472,16149344966408855581,13691470611075985648,16265488084703576785,15842305614494281968,3395217637776744508,18053709050405343989,1057074514687549360,7688689355312311158,2158270646109055915,13527542087269694337,6664007827396563423,18098016227619972747,8892273590841785211,7420647645897678715,17311671018120248315,15336500720423800583,17205110475128713060,13239103832534731968,14208702887537130170,288148116035580142,1327]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w302,w299,w2,w15,w21,w188],[w284,w2,w411,w17,w188],[w412,w4,w2,w411,w181,w188],[w299,w4,w2,w411,w21,w188],[w299,w4,w2,w411,w188],[w284,w2,w176,w21,w188,w191],[w413,w2,w176,w21,w188,w191],[w4,w54,w176,w181,w188,w191],[w4,w2,w176,w21,w181,w191,w189],[w356,w4,w2,w176,w21,w181,w191],[w4,w2,w201,w176,w181,w188,w191],[w4,w2,w201,w181,w188,w191],[w4,w2,w414,w176,w21,w181,w191],[w415,w4,w2,w176,w21,w181,w191],[w4,w2,w176,w240,w181,w188,w191],[w3,w4,w2,w261,w21,w181,w188],[w3,w4,w2,w176,w184,w181,w188],[w416,w4,w2,w176,w21,w181,w188],[w3,w4,w362,w2,w176,w181,w188],[w3,w4,w417,w2,w176,w21,w188],[w264,w356,w3,w4,w2,w176,w21],[w3,w4,w2,w176,w181,w188,w203],[w264,w3,w4,w2,w201,w176,w188],[w3,w4,w2,w201,w181,w188,w203]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 255 [17040315040420007660,17329795110595972332,15195249191312157397,17559800901474082306,14259049474917540784,14079134463417344819,7155431862444150479,3900789024368062963,17728417934947041846,1102573725503271793,2163151734386681042,4475365247060681999,1025783814401888028,2018089499240459115,16091630913872384736,5834632391227732513,17487930627218867726,297764946314247709,1107143522981593116,2670442104988061946,17658509659797868786,18203334370522101328,17564620239748735517,10132302109418988061,15255875554301960671,13136454747185009589,13843518822284311024,2440716904495820801,7744856680553331460,11600625311727844631,145935]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w265,w3,w4,w2,w201,w181,w188],[w264,w3,w4,w2,w201,w188],[w3,w4,w176,w262,w21,w181,w188],[w267,w3,w4,w2,w176,w181,w188],[w263,w3,w4,w2,w176,w21,w188],[w3,w4,w2,w414,w176,w181,w198],[w3,w4,w2,w414,w176,w21,w192],[w415,w3,w4,w2,w176,w181,w198],[w229,w3,w4,w2,w176,w418,w188],[w3,w4,w2,w201,w176,w188,w202],[w3,w4,w2,w201,w188,w202],[w3,w4,w2,w414,w176,w21,w202],[w220,w3,w4,w2,w201,w188],[w169,w4,w54,w176,w21,w188,w191],[w169,w4,w54,w176,w188,w191],[w52,w169,w4,w176,w21,w188,w191],[w169,w4,w2,w201,w176,w188,w191],[w169,w4,w2,w201,w21,w188,w191],[w169,w4,w2,w201,w188,w191],[w419,w169,w4,w2,w176,w188,w191],[w169,w4,w2,w414,w176,w21,w191],[w415,w169,w4,w2,w176,w21,w191],[w169,w4,w2,w176,w240,w188,w191],[w193,w169,w4,w2,w176,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 162 [3742757231014912479,1095486531103159103,2160055687076356346,2159218584469675791,133404784630422559,18283967662557694740,15705671768794422539,18388092760874545908,17524897993221987314,7111942364016021408,15795239742652950259,18018732964493341659,4895964689110129715,17434525002993996532,17597482258203213599,3124756662312809271,12876692381732041395,4183651584278400818,9159741314135063842,12822306490028257314,3593601819674091282,48]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w169,w3,w4,w54,w201,w188],[w52,w169,w3,w4,w201,w188],[w169,w3,w4,w2,w176,w188,w203],[w169,w3,w4,w2,w201,w188,w203],[w265,w169,w3,w4,w2,w201,w188],[w169,w3,w4,w2,w414,w176,w198],[w415,w169,w3,w4,w2,w176,w198],[w169,w3,w4,w2,w199,w188],[w3,w4,w54,w201,w21,w188,w191],[w3,w4,w54,w176,w228,w21,w191],[w229,w3,w4,w54,w176,w21,w191],[w52,w3,w4,w201,w21,w188,w191],[w230,w52,w3,w4,w21,w188,w191],[w229,w52,w3,w4,w176,w21,w191],[w229,w52,w3,w4,w176,w191],[w3,w4,w2,w261,w21,w191],[w3,w4,w2,w176,w184,w21,w191],[w3,w4,w362,w2,w176,w21,w191],[w266,w3,w4,w2,w176,w21,w188],[w229,w3,w4,w2,w201,w176,w191],[w266,w3,w4,w2,w201,w21,w188],[w3,w4,w2,w201,w228,w21,w191],[w229,w3,w4,w2,w201,w21,w191],[w229,w3,w4,w2,w201,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 176 [3705569017511239907,8603623451085992182,14624141781190315574,10312677665700806454,6998648655370531295,17536298902991277553,6853903653881975581,2014238579506748403,14283995109102932212,2446878479725050827,18176475057666847199,1151828874051973604,2158431214235316979,14726028916888476862,16095085769069343948,17347287283555126513,15794543085770626233,12910675668898012939,1090433088979328813,2157715926297031669,2158138135783994287,17428826047187730227,15]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w229,w419,w3,w4,w2,w176,w191],[w229,w230,w3,w4,w2,w21,w191],[w3,w4,w176,w262,w21,w191],[w267,w3,w4,w2,w176,w21,w191],[w193,w3,w4,w2,w414,w176,w21],[w415,w193,w3,w4,w2,w176,w21],[w52,w420,w4,w176,w21,w188,w191],[w420,w4,w2,w201,w21,w188,w191],[w415,w420,w4,w2,w21,w191],[w52,w197,w4,w176,w21,w188,w191],[w197,w4,w2,w201,w21,w188,w191],[w197,w4,w2,w414,w21,w191],[w269,w4,w2,w176,w21,w188,w191],[w269,w4,w2,w176,w21,w188],[w388,w226,w2,w176,w21,w188,w191],[w52,w226,w4,w176,w21,w188,w191],[w226,w4,w2,w201,w21,w188,w191],[w4,w2,w421,w21,w188,w191],[w4,w2,w176,w21,w422,w188,w191],[w4,w2,w176,w21,w422,w188],[w4,w2,w423,w21,w188,w191],[w4,w2,w176,w21,w424,w188,w191],[w4,w425,w2,w176,w21,w188,w191],[w87,w253,w2,w176,w21,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 163 [3214497625645659124,14744675358789283740,15297827184286178265,17560577284911469237,206986647022264281,15785682800959418898,13998346712095923069,2247850191082372131,13987665470274655955,206931924762145459,17367044236025967283,2738996860562653229,16871620217867019,14542863026608407263,17871092153726221311,12876285861735177040,5832638373751600818,4346239454949612571,5834988409825553259,12802082459554435312,164671904]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w52,w87,w4,w176,w21,w188,w191],[w87,w4,w2,w201,w21,w188,w191],[w271,w4,w2,w176,w21,w188,w191],[w52,w253,w4,w176,w21,w188,w191],[w253,w4,w2,w201,w21,w188,w191],[w253,w4,w2,w176,w240,w21,w188],[w273,w4,w2,w176,w21,w188,w191],[w52,w388,w4,w176,w21,w188,w191],[w388,w4,w2,w201,w21,w188,w191],[w193,w388,w4,w2,w176,w21,w188],[w4,w54,w201,w21,w188,w191],[w4,w54,w176,w240,w21,w188,w191],[w52,w4,w201,w176,w21,w188,w191],[w52,w4,w201,w21,w188,w191],[w230,w52,w4,w21,w188,w191],[w415,w52,w4,w176,w21,w191],[w52,w4,w176,w240,w21,w188,w191],[w4,w2,w201,w21,w191,w189],[w356,w4,w2,w201,w21,w191],[w193,w356,w4,w2,w176,w21,w191],[w266,w4,w2,w176,w21,w188,w191],[w415,w4,w2,w201,w21,w191],[w426,w4,w2,w201,w21,w188,w191],[w4,w2,w201,w427,w21,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 144 [1434944837239043324,1125950437395017200,16114637645502542266,17306768231344372738,9366364483183406916,5473297521920106349,9364916579091418618,9447977041771896429,15960032722481444111,2264587039243464045,7868759546449068536,18288492296172656671,1092392699450040113,7889582509557433141,15839414799525121860,2800620775910397655,13344692422827642411,15184465676761633458,7873455617211543829,17564295898453453693,1359948509575569379,41203]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w195,w4,w2,w201,w21,w188,w191],[w278,w4,w2,w201,w21,w188,w191],[w266,w4,w2,w201,w21,w188,w191],[w4,w2,w201,w240,w21,w188,w191],[w4,w2,w176,w21,w428,w188,w191],[w220,w419,w4,w2,w176,w188,w191],[w230,w4,w2,w240,w21,w188,w191],[w4,w176,w262,w21,w191],[w4,w2,w414,w176,w240,w21,w191],[w193,w4,w2,w414,w176,w21,w191],[w429,w4,w54,w201,w21,w188],[w429,w52,w4,w201,w21,w188],[w429,w230,w52,w4,w21,w188],[w370,w3,w4,w2,w201,w188],[w279,w3,w4,w54,w201,w21,w188],[w229,w279,w3,w4,w54,w176,w21],[w3,w4,w2,w201,w21,w280,w188],[w229,w279,w3,w4,w2,w201,w21],[w229,w279,w3,w4,w2,w201],[w52,w3,w420,w4,w176,w188,w198],[w229,w52,w3,w420,w4,w176,w188],[w3,w420,w4,w2,w21,w188,w203],[w3,w420,w4,w2,w201,w188,w198],[w229,w3,w420,w4,w2,w201,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 127 [3143778901662283567,11599600468962317023,206934870788280113,2246172456268013123,16221450316805033920,15353580357324463681,3593680285637827867,3593652423432029241,5202184458426588665,4025025336602201652,14086535117317308915,3744003341034572747,15182391987685670326,16130534164299249206,12876778652057122578,3192984752380392434,2966845506396]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w52,w197,w3,w4,w176,w188,w198],[w229,w52,w197,w3,w4,w176,w188],[w197,w3,w4,w2,w201,w188,w198],[w229,w197,w3,w4,w2,w201,w188],[w197,w3,w4,w262,w21,w188],[w267,w197,w3,w4,w2,w21,w188],[w197,w3,w4,w2,w414,w21,w198],[w281,w2,w176,w21,w188,w259],[w52,w4,w281,w176,w21,w188],[w4,w281,w2,w201,w21,w188],[w52,w3,w4,w176,w21,w188,w314],[w3,w4,w2,w201,w21,w188,w314],[w52,w3,w226,w176,w21,w188,w259],[w3,w226,w2,w201,w21,w188,w259],[w229,w430,w4,w2,w176,w188],[w229,w3,w4,w2,w421,w188],[w229,w3,w4,w2,w176,w431,w188],[w52,w3,w4,w176,w21,w188,w282],[w3,w4,w2,w201,w21,w188,w282],[w3,w4,w2,w432,w21,w188],[w87,w3,w2,w283,w21,w188],[w319,w52,w87,w3,w176,w21,w188],[w319,w87,w3,w2,w201,w21,w188],[w52,w87,w3,w4,w201,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 179 [18157356040436317179,14969058550116497334,17489130729777381308,14770624782024781869,3312247820867546107,9033617759564147601,2159778246834289452,124432688722116067,1360081787524986559,7813740272478272266,3030776777891885691,18090896786032408315,13408024418066691324,12471243057329236991,18170947507908784940,16114148831911482079,4344931489729199122,14725746437643844765,415961172308446333,16071837210763799339,14733293982896360722,14754124395017194438,1825296031]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w4,w433,w2,w201,w21,w188],[w434,w3,w4,w2,w201,w188],[w3,w4,w2,w201,w435,w21,w188],[w52,w3,w4,w201,w21,w188,w259],[w229,w52,w3,w4,w176,w21,w259],[w229,w52,w3,w4,w176,w259],[w3,w4,w2,w201,w228,w21,w259],[w229,w3,w4,w2,w201,w21,w259],[w4,w2,w176,w21,w285,w188],[w52,w3,w4,w283,w21,w188],[w3,w4,w2,w436,w21,w188],[w319,w52,w3,w4,w201,w21,w188],[w3,w4,w2,w201,w286,w21,w188],[w3,w4,w2,w286,w21,w188],[w319,w3,w2,w201,w427,w21,w188],[w437,w4,w2,w201,w21,w188],[w3,w4,w438,w201,w21,w188],[w3,w439,w4,w2,w21,w188],[w3,w440,w4,w2,w201,w188],[w3,w4,w2,w287,w21,w188],[w229,w441,w3,w4,w2,w201,w21],[w229,w442,w3,w4,w2,w176,w21],[w3,w4,w54,w201,w21,w188,w203],[w265,w3,w4,w54,w201,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 183 [13267599190082595627,2383163680833544674,922338604164525611,18176475061190267615,504337464311214564,2013441077672901444,16090319390909777436,266753480195729185,6921208951341777148,2504648236317023995,3205291279443801554,2387716107667647990,3314564421525449742,4746614976584342274,18213087629774233520,3115431086720273537,14106616269842598955,3103327848455332531,13912150028483742763,15842399036790453187,2512764697836990251,3680599743073361714,103]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w229,w3,w4,w54,w201,w188],[w3,w4,w54,w176,w21,w365,w188],[w4,w54,w176,w21,w365,w188],[w3,w245,w4,w54,w176,w21,w188],[w230,w52,w3,w443,w4,w21,w188],[w52,w288,w4,w176,w21,w188],[w52,w3,w4,w347,w201,w21,w188],[w52,w444,w3,w4,w21,w188],[w52,w3,w4,w176,w21,w289],[w52,w3,w348,w4,w201,w21,w188],[w52,w3,w4,w176,w21,w188,w203],[w52,w3,w4,w201,w427,w21,w188],[w195,w52,w3,w4,w201,w21,w188],[w52,w3,w4,w201,w21,w188,w203],[w229,w52,w3,w4,w201,w188],[w229,w230,w52,w3,w4,w188],[w415,w52,w3,w4,w176,w21,w198],[w415,w52,w3,w4,w176,w198],[w52,w3,w245,w4,w176,w21,w188],[w229,w52,w3,w245,w4,w176,w188],[w229,w52,w3,w4,w445,w176,w188],[w229,w52,w3,w446,w4,w176,w188],[w3,w4,w2,w292,w21,w188],[w447,w3,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 227 [4928683428639089375,6627101687722930623,7209942238188597734,17321376764542008284,2030713552144118317,13311743029659056955,8004863307026465272,12817381758402223921,1022844296811475891,306494492619431776,17855783854156209988,8429668125319844397,8991380358488257531,7097667955444695519,8632499324806172275,1045392505266529843,12913915691345515231,17334106921854255039,18286862258219716181,16500340341673522205,7074579350733213632,18190652362832739580,16124290726286074591,16561079247390950869,3412986818668649920,6723114952599920071,4313565063509034589,15879953722879236923,220]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w3,w4,w2,w201,w189,w198],[w194,w3,w4,w2,w21,w188],[w3,w4,w2,w261,w21,w198],[w185,w3,w4,w2,w176,w21,w189],[w3,w4,w2,w176,w184,w198],[w3,w4,w2,w176,w21,w213,w188],[w4,w2,w176,w21,w213,w188],[w416,w4,w2,w201,w21,w188],[w3,w448,w2,w201,w21,w188],[w3,w449,w2,w201,w21,w188],[w3,w4,w2,w450,w176,w21,w188],[w3,w4,w362,w2,w201,w188],[w356,w3,w4,w2,w201,w198],[w356,w185,w3,w4,w2,w176,w21],[w3,w2,w201,w451,w21,w188],[w452,w3,w2,w201,w21,w188],[w3,w4,w201,w262,w21,w188],[w267,w3,w4,w2,w201,w188],[w3,w4,w2,w201,w414,w21,w198],[w3,w4,w2,w201,w414,w198],[w415,w3,w4,w2,w201,w21,w198],[w415,w3,w4,w2,w201,w198],[w185,w3,w4,w2,w201,w176,w188],[w3,w245,w4,w2,w201,w176,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 325 [3419390976912884470,18286417888781471336,14304262215984124461,16078115535343183064,15136453200511827185,9436279601877709556,3432356435213672927,13028012570229827144,7909363537087231074,7265669797072413407,18024214348501695300,16212340476605674029,15874570504553308895,15893816603046067003,5509793179161726940,14781622952071191771,8020027383354940525,3127697168639771853,3115431086988682795,3102453554006641707,12962123867401124622,16336756067834623671,16336295462392673888,2440688356266748771,17378031313611922938,14711900145441666077,16289848668371757949,16336772166398829232,12748776725042024723,3102525726448797138,13670225687967086783,3174522466060872557,17883621178375352157,3398857697451488897,17489213667364631295,13126728441844673419,4746656558408425698,15842364626930098871,3406114396019219243,17509766494608400632,219]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w3,w4,w2,w201,w21,w188,w453],[w3,w426,w4,w2,w21,w188,w203],[w3,w426,w4,w2,w201,w188,w198],[w454,w3,w4,w201,w21,w188],[w455,w3,w4,w2,w201,w21,w188],[w3,w4,w2,w201,w427,w188,w198],[w229,w3,w4,w2,w201,w427,w188],[w195,w278,w3,w2,w21,w188],[w195,w3,w4,w2,w21,w188,w203],[w195,w3,w4,w2,w201,w188,w198],[w229,w195,w3,w4,w2,w201,w188],[w3,w4,w2,w201,w21,w188,w196],[w278,w3,w4,w2,w201,w188,w198],[w3,w2,w201,w456,w21,w188],[w457,w3,w2,w201,w21,w188],[w3,w4,w201,w295,w21,w188],[w3,w4,w2,w458,w201,w198],[w229,w3,w4,w2,w201,w203],[w459,w3,w4,w2,w201,w198],[w229,w265,w3,w4,w2,w201],[w3,w4,w2,w201,w21,w365,w188],[w4,w2,w201,w21,w365,w188],[w185,w3,w4,w2,w201,w188],[w3,w245,w4,w2,w201,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 201 [17492765822592364095,14106316058340340765,17467245636301390323,9438491346069322656,17527864205946046495,2196450928269186077,8048567149717824223,16114146347667172139,6931848496578805538,16336469184114080785,1020925275739842481,16560039169271507883,6713586069654266544,17487730427000728540,17509765626806866733,12768513271039535915,3126261344161874610,13126633037715616479,368725689490025266,15789105061418462316,1111382998972865949,3112882287904762722,2760971970000663007,3594635911380512998,1094888865190294195,18388043475628187450,7074577920766949106]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w229,w3,w245,w4,w2,w201,w188],[w3,w245,w4,w2,w201,w188],[w229,w3,w4,w445,w2,w201,w188],[w229,w3,w446,w4,w2,w201,w188],[w419,w3,w245,w4,w2,w176,w188],[w230,w3,w245,w4,w2,w21,w188],[w3,w4,w176,w190,w21,w188],[w3,w4,w176,w262,w21,w198],[w185,w3,w4,w2,w414,w176,w21],[w3,w4,w2,w414,w199,w21,w198],[w415,w185,w3,w4,w2,w176,w21],[w402,w4,w2,w176,w21,w365,w188],[w460,w4,w2,w176,w21,w365,w188],[w229,w290,w4,w2,w176,w21,w188],[w229,w3,w291,w4,w2,w21,w188],[w461,w376,w4,w2,w176,w21,w188],[w52,w462,w4,w17,w21,w188,w191],[w462,w4,w2,w122,w21,w188,w191],[w229,w52,w462,w3,w4,w17,w188],[w462,w4,w2,w17,w21,w365,w188],[w229,w462,w3,w4,w2,w122,w188],[w52,w4,w46,w21,w188,w191],[w4,w2,w46,w240,w21,w188,w191],[w229,w52,w3,w4,w46,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 129 [2539925694938587382,2374578837761769266,18288488838395278326,18284865176546451229,14329570291785629997,4986293230497936317,3665888273078546708,5534015936848065206,8299556537731343028,9436243204046596983,3414623510097836859,15792830696243015167,8571224404808118173,2512774684630000351,17900713526313468360,387122611653378054,17680887995116500848,5905696562977]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w88,w52,w3,w4,w188,w392],[w88,w52,w44,w4,w188,w191],[w88,w52,w44,w443,w4,w188],[w88,w3,w4,w2,w181,w191,w189],[w3,w4,w2,w17,w184,w181,w191],[w3,w4,w2,w17,w21,w463,w191],[w88,w356,w3,w4,w2,w181,w191],[w464,w3,w4,w2,w17,w240,w188],[w437,w284,w2,w17,w21,w188],[w3,w284,w438,w17,w21,w188],[w465,w284,w2,w17,w21,w188],[w3,w284,w466,w17,w21,w188],[w3,w4,w2,w324,w181,w188],[w3,w4,w2,w467,w21,w188],[w264,w437,w4,w2,w17,w21],[w88,w468,w3,w4,w2,w181,w188],[w3,w4,w2,w469,w181,w188],[w212,w3,w4,w2,w184,w181,w188],[w88,w3,w416,w4,w2,w181,w188],[w3,w470,w2,w17,w21,w188],[w471,w3,w2,w17,w21,w188],[w88,w4,w2,w205,w181,w188],[w88,w3,w4,w336,w181,w188],[w169,w281,w2,w17,w21,w188,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 288 [13821481786062322876,6076266068719155907,14067204236303649732,14610883118346652621,14685885116331274746,12950321482531394363,12429268645055218483,18378948999378009516,341467350749096121,3164652968007637787,12809058679371000619,14029485456122692017,8969898460271525553,66158624684895003,3164638623698178795,134869377281104939,2250775464559534628,2520927951762114556,13989240100742029981,15698912507544419363,8976226865954864825,14306964486955657998,14101813770029351416,4594221084200915176,1016472228018797409,16950682492549716971,12699779029492530411,12865709632071077566,12992522507633438398,18356304985722146638,12893437289049132225,8359]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w297,w3,w2,w17,w21,w188],[w354,w394,w2,w17,w21,w188,w191],[w395,w354,w3,w2,w17,w21,w188],[w354,w4,w2,w17,w21,w202,w191],[w3,w4,w472,w2,w17,w21,w188],[w354,w209,w4,w2,w17,w21,w191],[w354,w225,w4,w2,w21,w188,w191],[w169,w3,w473,w4,w2,w17,w188],[w354,w225,w3,w4,w2,w188,w198],[w3,w4,w474,w2,w17,w21,w188],[w169,w226,w394,w2,w17,w188,w191],[w475,w169,w4,w2,w21,w188,w191],[w169,w4,w298,w2,w17,w21,w188],[w395,w169,w3,w226,w2,w17,w188],[w169,w3,w4,w476,w2,w17,w188],[w320,w4,w2,w17,w21,w188,w202],[w319,w169,w320,w2,w17,w21,w188],[w355,w3,w2,w17,w21,w188,w397],[w355,w396,w2,w17,w21,w188,w191],[w355,w169,w253,w2,w17,w21,w188],[w169,w3,w4,w477,w2,w17,w188],[w396,w4,w2,w17,w21,w365,w188],[w169,w4,w2,w478,w21,w188,w191],[w225,w396,w4,w2,w21,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 50 [123904923566595035,17706517125418594307,14029323700343607553,17757441800736550385,737608672339019426,2236647661707602738,965]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w229,w225,w396,w3,w4,w2,w188],[w87,w396,w2,w17,w21,w188,w191],[w52,w396,w4,w17,w21,w188,w191],[w396,w4,w2,w122,w21,w188,w191],[w229,w52,w396,w3,w4,w17,w188],[w3,w4,w2,w17,w21,w479,w188],[w229,w396,w3,w4,w2,w122,w188],[w88,w169,w3,w443,w4,w2,w188],[w88,w169,w443,w4,w2,w188],[w169,w299,w4,w2,w201,w188],[w169,w299,w4,w2,w21,w188,w301],[w169,w299,w4,w2,w21,w301],[w169,w299,w4,w2,w303,w21],[w230,w299,w4,w2,w21,w188,w202],[w230,w169,w200,w2,w21,w188],[w230,w169,w4,w2,w21,w188,w300],[w230,w169,w299,w4,w2,w188,w198],[w220,w3,w299,w4,w2,w21,w188],[w169,w299,w4,w2,w21,w188,w191],[w169,w3,w299,w4,w54,w188],[w229,w169,w3,w299,w4,w2,w188],[w169,w200,w299,w2,w21,w188],[w302,w169,w299,w2,w21,w188],[w169,w299,w4,w54,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 273 [9710996386214657068,10127558598932541740,2538687908224939692,13458561936147655730,14311299266988847677,16078468796225085230,3129213251163663410,8012712367734578987,2471716963250592611,8211858597822081835,6655436084856676198,9001829388068343117,17854094645011923170,301169195970624625,17005854739180731727,14858184328360098575,301176914257433070,16118649066011675407,15345958774161600834,3312343868366778923,17441925827339149092,17537986664754722475,4233161785126736643,3130554928648437628,5978450198396055842,10127503661093274927,13900576041376468460,14798782152157032135,16772885915105751534,2249044670426605504,3313755850077052775,14306902672534375492,15459868563682914808,17854464443597745372,7831812513649]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w229,w169,w299,w4,w2,w188],[w169,w3,w4,w2,w201,w188,w301],[w169,w3,w4,w2,w201,w301],[w169,w3,w4,w2,w201,w303,w188],[w169,w3,w4,w2,w201,w303],[w230,w3,w4,w2,w201,w188,w202],[w230,w169,w4,w2,w201,w188,w191],[w230,w169,w3,w4,w2,w188,w203],[w169,w3,w4,w2,w303,w21,w301],[w230,w169,w4,w2,w21,w301,w191],[w230,w169,w3,w4,w2,w301,w198],[w230,w169,w4,w2,w21,w301,w300],[w230,w3,w4,w2,w303,w21,w202],[w230,w169,w4,w2,w205,w21,w188],[w230,w169,w4,w2,w303,w21,w191],[w230,w169,w3,w4,w2,w303,w198],[w230,w169,w4,w2,w303,w205,w21],[w230,w4,w2,w21,w202,w191],[w230,w169,w3,w4,w54,w188,w191],[w230,w169,w4,w54,w21,w188,w191],[w230,w169,w4,w54,w188,w191],[w230,w52,w169,w4,w21,w188,w191],[w230,w169,w4,w2,w188,w191,w198],[w229,w230,w169,w4,w2,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 192 [8970101071858656226,7218693144482287403,13098094660252020210,17488282037336755575,3635581318246610592,3310871601230307165,15791418136640864932,4818612055529676763,17796521549010975787,13637708380431323035,14064172376470597106,16081180188267332319,17855575234727066930,17488528444368053873,1149594378979745265,3158426038538874354,5971518306412982770,17490784220970312368,4020099143448855853,1112282988430736683,5971689740440420114,1098107413753221808,16358531787469841914,1129262980921621456,10590547736819523381,17230716980201516831,16072849880899908401,47467742802258]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w230,w169,w4,w2,w240,w188,w191],[w193,w230,w169,w4,w2,w188,w191],[w305,w169,w4,w2,w21,w188],[w429,w230,w169,w4,w54,w188],[w429,w229,w230,w169,w4,w2,w188],[w230,w169,w279,w3,w4,w54,w188],[w230,w169,w3,w4,w2,w204,w188],[w169,w3,w4,w2,w204,w188],[w169,w3,w4,w54,w17,w365,w188],[w88,w169,w3,w4,w2,w365,w188],[w169,w4,w54,w17,w365,w188],[w88,w169,w4,w2,w365,w188],[w3,w257,w4,w2,w17,w21],[w232,w3,w4,w54,w17,w202],[w169,w480,w3,w4,w2,w17,w188],[w230,w4,w2,w17,w21,w202,w191],[w169,w226,w4,w2,w17,w202,w191],[w169,w4,w54,w17,w202,w191],[w88,w169,w4,w2,w17,w202,w191],[w88,w169,w4,w2,w202,w191],[w225,w3,w226,w4,w2,w188,w202],[w225,w3,w4,w54,w188,w202],[w88,w169,w299,w4,w2,w188,w202],[w88,w169,w3,w4,w2,w307,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 190 [3116243711709499179,3613346175931706411,1023252658883863164,1023252661129835388,4386752267319001037,1009918704973734367,4818639530769460092,16127124457066343922,3850471467688058673,28766889509936598,2537026636675547622,7393673860582601502,17525473161039274467,1877776230557562441,15209484850659316751,16839230515788763,3745926520605242045,3698913187095328319,8012799823586391036,18177767244646541046,7203598722305175027,154880675317521701]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w88,w169,w3,w4,w2,w481,w202],[w52,w3,w226,w4,w17,w188,w202],[w3,w226,w4,w2,w122,w188,w202],[w3,w4,w482,w2,w17,w21,w188],[w3,w4,w54,w122,w188,w202],[w3,w4,w54,w17,w228,w202],[w88,w52,w3,w4,w188,w202],[w88,w3,w4,w2,w481,w21,w202],[w169,w3,w245,w4,w54,w17,w188],[w88,w169,w3,w245,w4,w2,w188],[w169,w245,w4,w54,w17,w188],[w88,w169,w245,w4,w2,w188],[w220,w88,w3,w209,w4,w2],[w483,w169,w3,w4,w2,w17,w188],[w220,w484,w225,w3,w4,w2,w188],[w220,w225,w3,w4,w54,w188],[w220,w3,w4,w54,w122,w188],[w220,w88,w52,w3,w4,w188],[w169,w4,w258,w17,w21,w191],[w169,w308,w4,w2,w17,w21,w191],[w169,w209,w226,w4,w2,w17,w191],[w169,w209,w4,w54,w17,w191],[w88,w169,w209,w4,w2,w191],[w169,w209,w4,w2,w17,w240,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 263 [5971561669856940767,18429633952226695989,7417692217040659757,17527943762720652356,9710840952211586393,5143673464082649032,3594399421102766919,4596134219942806851,7477424672688234459,7477882399248168316,16962746171894988851,18229553628611710187,14142257116132745779,18315891413425798711,12950038948885106464,14723076101081383731,16964996490093523439,14266382394251230187,18214014844620955494,8338198361833195054,4591622953782653879,1240885741796448243,3467698858808259347,4313695136825533373,2251609460284716209,3310254436273128240,16020112076736357142,3536278842973748187,16122057858685061059,3341771766381906]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w88,w169,w3,w4,w258,w188],[w169,w3,w4,w485,w2,w17,w188],[w169,w209,w4,w54,w310,w17,w188],[w169,w3,w4,w54,w207,w17,w188],[w169,w3,w4,w207,w17,w188],[w169,w3,w209,w4,w54,w17,w210],[w88,w169,w3,w4,w54,w188,w191],[w169,w3,w4,w54,w17,w228,w191],[w88,w52,w169,w3,w4,w188,w191],[w229,w52,w169,w3,w4,w17,w191],[w88,w169,w3,w4,w2,w191,w189],[w169,w3,w4,w2,w17,w184,w191],[w88,w356,w169,w3,w4,w2,w191],[w88,w169,w3,w4,w2,w228,w191],[w229,w88,w169,w3,w4,w2,w191],[w393,w169,w4,w2,w240,w188,w191],[w193,w393,w169,w4,w2,w188,w191],[w169,w4,w2,w405,w21,w188,w191],[w169,w376,w4,w54,w17,w188,w191],[w88,w169,w376,w4,w2,w188,w191],[w169,w376,w4,w2,w17,w240,w188],[w269,w169,w4,w2,w17,w21,w188],[w52,w169,w226,w4,w17,w188,w191],[w269,w169,w4,w2,w17,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 139 [18173066503663090705,4418839796190682611,6963110683100584990,7124525483099873245,17339407523097720962,9453215010040776237,7052459024216501816,7364254202388749881,17312392074374898399,7124415069917505069,5782375270126048775,645229171798524976,15902412744473433125,1381200275371335867,10592218990691614495,7124451941141009155,35220390621688]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w388,w169,w226,w2,w17,w188,w191],[w169,w4,w2,w486,w188,w191],[w169,w4,w2,w17,w424,w188,w191],[w169,w4,w425,w2,w17,w21,w188],[w87,w169,w253,w2,w17,w21,w188],[w169,w253,w4,w2,w17,w240,w188],[w193,w169,w253,w4,w2,w17,w188],[w225,w169,w253,w4,w2,w21,w188],[w52,w169,w253,w4,w17,w21,w188],[w169,w253,w4,w2,w122,w21,w188],[w487,w4,w2,w17,w21,w188,w191],[w169,w4,w2,w488,w21,w188,w191],[w169,w273,w4,w2,w17,w188,w191],[w88,w169,w4,w54,w188,w191],[w169,w4,w54,w17,w240,w188,w191],[w88,w52,w169,w4,w188,w191],[w52,w169,w4,w17,w240,w188,w191],[w88,w169,w4,w2,w191,w189],[w88,w356,w169,w4,w2,w191],[w193,w356,w169,w4,w2,w17,w191],[w88,w169,w4,w2,w240,w188,w191],[w88,w169,w4,w2,w188,w300],[w88,w169,w4,w2,w306,w188,w191],[w88,w169,w4,w2,w306,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 148 [11664886047904715578,17357447604912004110,1020955023121600658,14468147994098319900,2229841315927110728,12442395240967232563,15367781951086916383,13638284872332295388,7204597354014288964,3367904706094567101,13898879258697416767,13970822986798714824,3395540365097814995,5971548792571873474,155316844109113284]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w169,w4,w2,w122,w240,w188,w191],[w225,w169,w4,w2,w240,w188,w191],[w169,w489,w4,w2,w17,w188,w191],[w169,w4,w2,w490,w188,w191],[w193,w225,w169,w4,w2,w188,w191],[w193,w169,w2,w17,w55,w188,w191],[w193,w159,w169,w2,w17,w188,w191],[w193,w491,w169,w4,w2,w17,w191],[w492,w169,w2,w17,w21,w188],[w169,w493,w4,w54,w17,w188],[w88,w169,w493,w4,w2,w188],[w225,w169,w494,w4,w2,w21,w188],[w52,w169,w494,w4,w17,w21,w188],[w169,w494,w4,w2,w122,w21,w188],[w429,w88,w169,w4,w54,w188],[w429,w88,w52,w169,w4,w188],[w313,w169,w4,w2,w21,w188],[w88,w169,w279,w3,w4,w54,w188],[w229,w88,w169,w279,w3,w4,w2],[w52,w169,w3,w4,w17,w188,w314],[w169,w3,w4,w2,w122,w188,w314],[w52,w169,w3,w226,w17,w188,w259],[w225,w169,w3,w4,w2,w188,w314],[w225,w169,w3,w4,w2,w188,w495]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 152 [13672121793095934431,14497019159522762530,11974500967678467777,12805900307607435965,1023407960387283761,6139511314681082748,5977189450732593180,14782312827134553779,3331748433215999312,13122912280254627789,4089337747868443103,14682821159571022764,17072067752283063371,4377270410474930978,3476696530788580366,2106667435883782879,35]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w52,w169,w315,w4,w17,w21,w188],[w169,w315,w4,w2,w17,w228,w21],[w229,w169,w315,w4,w2,w17,w21],[w229,w52,w169,w3,w4,w17,w259],[w496,w3,w4,w2,w21,w188],[w497,w169,w4,w2,w21,w188],[w169,w3,w4,w2,w324,w188],[w88,w52,w169,w3,w443,w4,w188],[w52,w169,w498,w4,w17,w21,w188],[w88,w52,w169,w443,w4,w188],[w52,w499,w169,w4,w17,w21,w188],[w88,w52,w169,w47,w4,w188],[w52,w288,w169,w4,w17,w21,w188],[w52,w169,w3,w4,w17,w21,w289],[w88,w52,w169,w299,w4,w188],[w88,w52,w169,w64,w4,w188],[w88,w52,w169,w3,w4,w188,w307],[w88,w169,w468,w3,w4,w2,w188],[w169,w3,w4,w2,w469,w188],[w88,w169,w3,w416,w4,w2,w188],[w88,w169,w416,w4,w2,w188],[w88,w169,w200,w2,w21,w188],[w88,w169,w4,w2,w205,w21,w188],[w169,w299,w4,w2,w188,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 263 [6895844279700931920,15777338954135500113,16301950781997681139,3093088780385385568,16203670404674265090,11357475570492122733,4265537964817196578,5596968078873541427,14271401114074909773,14613289341720160970,4267375385853125114,2250906138111618107,13311739496733410102,8319992121918180042,10109821935845925091,16586191010631341996,3806540278840168076,15258742973898027948,5603881515775917116,4268159605739864891,7430767819468164454,16313791826220583982,17206221998577295201,17063520979030699008,10145920071907462462,1349047753557041887,15336271854455565813,3310968381946277364,2936926933975493639,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w88,w169,w200,w2,w188],[w88,w169,w4,w2,w500,w188],[w88,w169,w4,w2,w188,w501],[w88,w169,w4,w2,w205,w188],[w88,w169,w3,w4,w336,w188],[w229,w169,w246,w4,w2,w17,w188],[w229,w502,w169,w4,w2,w17,w188],[w229,w290,w169,w4,w2,w17,w188],[w88,w3,w4,w503,w21,w188],[w88,w504,w505,w3,w4,w188],[w506,w505,w3,w4,w54,w188],[w88,w505,w3,w4,w54,w188],[w506,w504,w505,w3,w4,w188],[w88,w3,w4,w507,w21,w188],[w3,w508,w4,w54,w21,w188],[w269,w465,w4,w2,w17,w21,w188],[w269,w3,w4,w270,w17,w21,w188],[w269,w3,w509,w4,w2,w21,w188],[w52,w269,w3,w4,w17,w21,w188],[w269,w3,w4,w2,w122,w21,w188],[w269,w3,w4,w2,w17,w228,w21],[w229,w269,w3,w4,w2,w17,w21],[w229,w52,w3,w226,w4,w17,w191],[w229,w3,w226,w4,w2,w122,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 244 [17007613090201644780,12752033464715234638,2485087376840256636,7202138038269583957,14686768479379374562,4783370524789117479,15839764756504114516,16999793972271455787,2281743870940007782,12914005212273775353,4255411144820769715,14066047831383530510,4675666341749526087,4889834161595757358,6087797162168831428,1027733050713455429,14113188625838564572,4450818964108620621,5603519948190180382,1027863342794136695,3166044290840298716,13225299492906937777,16123159769522106515,7731615330849198706,17780900581104627186,220490761627445037]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w319,w320,w2,w17,w21,w191],[w320,w253,w2,w17,w21,w188,w191],[w52,w320,w4,w17,w21,w188,w191],[w320,w4,w2,w17,w228,w21,w191],[w229,w320,w4,w2,w17,w21,w191],[w52,w3,w4,w425,w17,w21,w188],[w3,w4,w425,w2,w17,w228,w21],[w229,w3,w4,w425,w2,w17,w21],[w319,w52,w87,w3,w17,w21,w191],[w52,w87,w3,w253,w17,w21,w188],[w229,w52,w87,w3,w4,w17,w191],[w434,w3,w4,w2,w17,w240,w191],[w193,w434,w3,w4,w2,w17,w191],[w52,w3,w4,w371,w21,w191],[w3,w4,w2,w324,w21,w191],[w52,w3,w4,w17,w322,w21,w191],[w3,w4,w2,w510,w322,w21,w191],[w3,w4,w2,w122,w322,w21,w191],[w193,w271,w3,w4,w2,w17,w188],[w52,w3,w4,w488,w21,w188,w191],[w193,w3,w4,w2,w488,w21,w188],[w52,w3,w273,w4,w17,w188,w191],[w3,w273,w4,w2,w17,w228,w191],[w193,w3,w273,w4,w2,w17,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 94 [13093566906784397851,17295369602174464689,3435056292228608707,12735150576441162702,4807646438594924687,18188925983531261966,15258797806613363821,8277546806459678662,5168640027632018103,13167882427579526652,7115862699291979249,235069291]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w274,w3,w4,w17,w21,w188,w191],[w3,w299,w4,w54,w21,w188,w191],[w229,w393,w3,w4,w54,w21,w191],[w52,w3,w299,w4,w21,w188,w191],[w229,w88,w52,w3,w4,w191],[w88,w52,w3,w4,w240,w188,w191],[w88,w52,w3,w4,w240,w188],[w88,w52,w3,w4,w188,w300],[w88,w52,w3,w4,w306,w188,w191],[w88,w52,w3,w4,w306,w188],[w3,w299,w4,w2,w21,w191,w189],[w88,w3,w4,w2,w184,w21,w191],[w212,w3,w4,w2,w184,w21,w191],[w511,w3,w4,w2,w17,w184,w21],[w88,w3,w4,w362,w2,w21,w191],[w356,w3,w299,w4,w2,w21,w191],[w3,w299,w4,w2,w228,w21,w191],[w229,w3,w299,w4,w2,w21,w191],[w3,w299,w4,w2,w240,w21,w188],[w512,w4,w2,w17,w240,w21,w188],[w52,w3,w4,w513,w21,w188],[w3,w4,w54,w122,w323,w188],[w88,w3,w4,w54,w323,w188],[w3,w4,w54,w400,w323,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 250 [4612719549808050911,4874915689510714477,6139285885281022750,2182214748833838588,16092280716837195772,8338198361630272114,18125857400221726639,16773332219002340747,14103237461569163202,14969903351663151050,14395959381239316408,8429854837760313048,7893804156126596284,4299877701985775244,14359943459746315404,8974543261108304968,3132468415844610847,7874214834851684959,10439301115351445823,17447704384697487038,4268136631778026459,1005424457080947171,3842480271637296847,18172999996854744675,3892222123257868515,14919848760954270549,4280176920913470262,67699271227]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w514,w3,w4,w54,w323,w188],[w88,w52,w3,w4,w323,w188],[w313,w3,w4,w54,w21,w188],[w313,w52,w3,w4,w21,w188],[w430,w370,w4,w2,w17,w188],[w229,w3,w4,w515,w2,w17,w21],[w229,w279,w4,w281,w2,w17,w21],[w229,w516,w3,w4,w2,w17,w21],[w279,w3,w4,w2,w324,w21],[w52,w3,w281,w17,w21,w188,w259],[w229,w52,w3,w4,w281,w17,w188],[w245,w4,w281,w2,w17,w21,w188],[w229,w3,w4,w281,w2,w122,w188],[w52,w517,w3,w4,w17,w21,w188],[w517,w3,w4,w2,w122,w21,w188],[w517,w3,w4,w2,w17,w228,w21],[w88,w52,w3,w4,w188,w314],[w52,w518,w4,w17,w21,w188],[w518,w4,w2,w122,w21,w188],[w465,w4,w2,w17,w21,w188,w519],[w388,w465,w226,w2,w17,w21,w188],[w88,w52,w3,w226,w188,w259],[w88,w52,w3,w226,w347,w188],[w52,w3,w245,w226,w4,w17,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 214 [5565945580072875571,8338198545369904998,13815002633372781507,13315111704365876056,18212326202863750195,16773529764794462979,16358199485516723120,17679622266129955778,16072799459864210406,3310905154381083777,10456787902416536263,2159119822823041835,6733690390270362952,5186951556171362757,4299877701994150983,6079788836404052908,14609589276342468532,11322785203031764927,11717694959174613883,13900571016419064778,18125857397095250890,4268281111760321675,10070322216596900859,9358352465089264523,152838650]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w3,w245,w226,w4,w2,w122,w188],[w520,w521,w4,w2,w21,w188],[w229,w521,w430,w4,w2,w188],[w229,w3,w4,w2,w17,w522,w188],[w319,w52,w3,w320,w17,w21,w188],[w229,w52,w3,w320,w4,w17,w188],[w320,w4,w2,w17,w21,w365,w188],[w52,w523,w3,w4,w17,w21,w188],[w88,w52,w3,w4,w188,w282],[w3,w4,w2,w17,w21,w365,w282],[w524,w3,w2,w371,w21,w188],[w319,w52,w87,w3,w371,w21,w188],[w319,w87,w3,w2,w324,w21,w188],[w319,w88,w52,w87,w3,w188],[w525,w87,w3,w2,w21,w188],[w52,w87,w498,w3,w17,w21,w188],[w88,w52,w87,w3,w348,w188],[w52,w87,w3,w446,w17,w188],[w229,w52,w315,w3,w4,w17,w21],[w229,w52,w315,w3,w4,w17],[w229,w88,w52,w3,w4,w259],[w88,w52,w3,w4,w526,w188],[w52,w3,w4,w17,w21,w285,w188],[w3,w284,w2,w17,w21,w285,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 207 [4331085215389971263,3684596444444214543,7790308541421354108,14757289634171403099,12410702571789567815,6092116561588632828,2143070735106280276,8969916514044717598,1079505375847021435,12747636638238899116,13532125322031968751,13815558009094910642,16767943443585413352,18104392161015936976,18134704459375018463,5830683438288202747,16950898072952369263,13866355598192828012,6899442880624214255,16468692809573949365,13566208769749102833,4283968379673622476,6899432463276424247,64741162070]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w326,w4,w2,w371,w21,w188],[w3,w4,w2,w324,w527,w188],[w3,w4,w2,w324,w322,w188],[w52,w497,w3,w4,w21,w188],[w52,w3,w4,w324,w21,w188],[w3,w4,w2,w324,w325,w21,w188],[w3,w4,w2,w325,w21,w188],[w4,w2,w324,w325,w21,w188],[w528,w4,w2,w324,w21,w188],[w529,w3,w2,w324,w21,w188],[w326,w4,w2,w530,w21,w188],[w3,w4,w2,w510,w21,w531,w188],[w413,w3,w2,w17,w21,w531,w188],[w52,w3,w4,w17,w21,w531,w188],[w3,w4,w2,w122,w21,w531,w188],[w3,w4,w2,w532,w21,w531,w188],[w88,w52,w3,w4,w322,w188],[w525,w52,w3,w4,w21,w188],[w437,w4,w2,w344,w21,w188],[w229,w533,w3,w4,w2,w21],[w229,w534,w3,w4,w2,w17,w21],[w200,w3,w299,w54,w21,w188],[w302,w3,w299,w54,w21,w188],[w220,w3,w4,w54,w17,w365,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 289 [17438016856151454431,3013685239939784519,13972340738296327198,3014532987166379954,6655436083770924334,13574112889037288656,17275952066881059936,9006232912865413104,2159989480310164684,13992035591419459136,3313557690385027631,16113101689457466120,18188314589660828034,15695678148829630946,14271383584821284393,15125257742968279599,2206055162789441065,39407502427847564,14317548736153248396,7720513001391656789,18117910604528975282,18162845502577817403,6393059764910445760,4322113392769469691,10127486135610178555,2291239481467736444,1349040381163125960,17430315035999272625,4579189123269327760,3354244574555797696,18104131985517378428,17924466758568955131,10055566600075760685,3885424282444795004,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w3,w245,w4,w54,w122,w188],[w3,w299,w443,w4,w2,w21,w188],[w52,w200,w3,w299,w2,w21,w188],[w52,w302,w3,w299,w2,w21,w188],[w3,w443,w4,w17,w21,w289],[w52,w3,w299,w443,w4,w21,w188],[w88,w52,w3,w4,w21,w328],[w88,w52,w3,w4,w328],[w52,w3,w4,w17,w327,w21,w328],[w88,w52,w535,w4,w21,w188],[w88,w52,w535,w4,w188],[w88,w52,w288,w4,w21,w188],[w88,w52,w288,w4,w188],[w52,w3,w4,w249,w21,w289],[w52,w536,w3,w4,w21,w188],[w52,w537,w3,w4,w17,w21,w289],[w88,w52,w3,w4,w21,w289],[w88,w52,w3,w4,w289],[w52,w3,w4,w17,w330,w21,w289],[w88,w52,w200,w3,w21,w188],[w88,w52,w302,w3,w21,w188],[w52,w200,w3,w299,w21,w188],[w52,w302,w3,w299,w21,w188],[w229,w52,w3,w299,w4,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 376 [2895236112070994940,6160057312689720956,16048523084694518908,17007052260438913972,18361100685203457327,13531289163364273109,12370169921328942280,13246449072824041700,4306254075793564531,3595068510242208707,5462813309109779644,13971498908880096196,14754698574345261003,10070316545633085628,14708346478279106350,14059899518263790366,12429280199995766746,13586950766396120715,17397175063256280252,13972623183882022157,14612986638543401452,16117445242833648331,16767723585014516400,13041092648294356721,17831106604007705290,14684618854818127638,8001706926557602811,1135175949032888049,12448230519865626556,12418726489606590380,13903819243430128892,1152073510322944228,17274324609480465996,18144924596068923584,10127676974689090480,14395975898125798588,14756247300040943800,14396821398557812920,18157106679085844424,13559930267660684476,6849619326396010124,14468037883397191869,12819720419779529675,8631369446247155896,17754104248679252791,10092141099180522533,130920332]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w88,w3,w316,w4,w21,w188],[w88,w52,w3,w4,w21,w501],[w229,w88,w52,w3,w4,w307],[w88,w52,w3,w245,w4,w188],[w52,w3,w299,w4,w188,w307],[w88,w52,w200,w3,w188],[w88,w52,w302,w3,w188],[w88,w52,w3,w316,w4,w188],[w88,w3,w316,w4,w188],[w88,w52,w3,w4,w188,w501],[w88,w52,w3,w4,w501],[w52,w3,w72,w4,w188,w307],[w229,w52,w246,w3,w4,w17,w188],[w229,w3,w538,w4,w17,w188],[w229,w52,w502,w3,w4,w17,w188],[w229,w52,w3,w4,w539,w188],[w229,w52,w540,w4,w17,w188],[w229,w52,w290,w3,w4,w17,w188],[w229,w52,w290,w4,w17,w188],[w229,w541,w52,w3,w4,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 481 [16086359529159363635,3727989570423934818,3330081573671500988,4932422595984438047,6293076515719464007,6194914474800352324,14467791227636092812,18356613548252315599,13310599524658032631,14183194518590084431,10104040978315171320,10108557756282698636,13814635656316733636,18152878630584171199,5978471078117162062,14685050662915917103,14969067671318423735,17852809624529194940,14683924912394821589,15552293778680502219,12442384504533578964,15763965134556581197,4283969621981452996,5749624458948901804,12433397590364244163,5587926502651743628,4306370662790579084,12429280201567617980,8988266199980551292,8703079271477570846,4286579106708782220,5136210513346968492,10086809702676364412,3952123680918404147,10123120528981855341,14060234450290067411,14065291100970536903,5567712465346395199,8919607471679441997,18105749832210316103,7802042665168309131,2017732393593216504,13988018179611093788,17900801488887857895,3708463728990844819,17004482699756628988,18354333279065001113,3528508523633671201,14349277118168177899,12902562366594547383,9001451002561088718,18353030410939106015,13813034570685868848,17004725212594224831,64088763388]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w229,w52,w3,w4,w345,w17,w188],[w542,w3,w4,w2,w21,w188],[w468,w3,w299,w4,w2,w21,w188],[w200,w3,w299,w2,w21,w188,w189],[w302,w3,w299,w2,w21,w188,w189],[w3,w299,w4,w2,w21,w300,w189],[w3,w299,w4,w2,w184,w21,w188],[w3,w4,w2,w543,w21,w188],[w88,w3,w4,w2,w21,w213,w188],[w216,w185,w3,w4,w2,w21,w189],[w185,w3,w4,w2,w17,w184],[w3,w4,w2,w17,w184,w213,w198],[w334,w3,w4,w2,w17,w184,w198],[w544,w3,w4,w2,w17,w184,w198],[w212,w3,w4,w2,w184,w198],[w3,w211,w2,w17,w184,w21,w188],[w212,w3,w4,w2,w21,w213,w188],[w3,w211,w2,w17,w21,w213,w188],[w293,w3,w2,w17,w21,w213,w188],[w545,w3,w4,w2,w21,w213,w188],[w3,w214,w4,w2,w184,w21,w188],[w3,w299,w416,w4,w2,w21,w188],[w3,w2,w546,w21,w547,w188],[w3,w449,w2,w548,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 256 [2201219583829463263,14467303476210519116,14899191433242660280,12853039745794495992,3419573205273954546,15335635455577284470,15442119458764744900,8892583679111779796,17816767466615033707,3313730935083472941,9430404551846894520,10446347685125290122,3312520336997384927,17946835916521922520,1099432942112370566,9430498452076201721,16105953713920224765,13032359079448429202,4435816832233752204,14092571757843956956,18285338927249116621,5603846062857182995,8886432036010536222,13674729321666895787,17785439365572654535,18138165240600969773,14390352958681895469,8337504030022182517,8952772001406088751,4285939741477284778,13455264588622185399,15788971015162804167,1781368529211865979,1711282864796134523,16334810624988117782,4272267423664]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w549,w449,w2,w17,w21,w188],[w216,w356,w185,w3,w4,w2,w21],[w200,w3,w2,w21,w188,w307],[w299,w4,w2,w205,w21,w188],[w302,w3,w2,w481,w21,w188],[w3,w299,w4,w336,w21,w188],[w200,w3,w2,w21,w188,w300],[w302,w3,w2,w550,w21,w188],[w302,w551,w3,w2,w21,w188],[w3,w299,w4,w338,w21,w188],[w3,w299,w4,w2,w21,w365,w188],[w4,w37,w2,w205,w21,w188],[w3,w4,w37,w336,w21,w188],[w3,w4,w2,w205,w21,w188,w300],[w229,w88,w3,w4,w2,w205,w21],[w4,w2,w205,w21,w188,w300],[w88,w4,w2,w552,w205,w21,w188],[w553,w88,w4,w2,w205,w21,w188],[w220,w88,w3,w4,w2,w365,w188],[w3,w402,w2,w17,w21,w554,w188],[w460,w403,w3,w2,w17,w21,w188],[w3,w273,w4,w2,w17,w365,w188],[w555,w404,w3,w4,w2,w21,w188],[w216,w185,w341,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 265 [16933793047229932156,14965997810999065618,10092263330564063726,13456685037584649979,17504417286997534922,1350431991199320365,14183192209345655473,3108249865238796488,16556801093922610316,14708453232086666947,14756256302255759244,15526380475466036924,3313744207573206228,10154645793031380073,17045259189438878431,16774425060534324876,14966287066272558785,14467750816037785294,17045067875056744654,14452860264280003295,17926791548028500168,5570155780168776917,1787305160270950028,12952981590211348673,10127517126020805575,9205283763602008941,2934289894534336439,14467049379735485483,10118581867951735747,12838371160901774732,2159690087371182770,7059605331087797093,7334836432439997931,3314006978414698289,201]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w216,w185,w3,w4,w2,w201,w188],[w216,w185,w3,w4,w2,w21,w301],[w216,w185,w3,w4,w2,w414,w21],[w229,w246,w3,w4,w2,w122,w188],[w3,w245,w4,w2,w247,w21,w188],[w3,w245,w4,w556,w2,w17,w188],[w229,w502,w3,w4,w2,w122,w188],[w229,w3,w4,w2,w248,w188],[w229,w331,w290,w4,w2,w21,w188],[w229,w3,w4,w345,w2,w122,w188],[w461,w376,w4,w2,w405,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 264) (nx := stop_x_5) (decHints stop_P 40 [15699319435862708959,16802366364212342265,18166945023832285085,15055174910083054428,2292265413036421673,2241154336714497437,11872490097702649]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11)))) ++ (((stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14)) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17))) ++ ((stop_d_6_18 ++ (stop_d_6_19 ++ stop_d_6_20)) ++ (stop_d_6_21 ++ (stop_d_6_22 ++ stop_d_6_23))))) ++ ((((stop_d_6_24 ++ (stop_d_6_25 ++ stop_d_6_26)) ++ (stop_d_6_27 ++ (stop_d_6_28 ++ stop_d_6_29))) ++ ((stop_d_6_30 ++ (stop_d_6_31 ++ stop_d_6_32)) ++ (stop_d_6_33 ++ (stop_d_6_34 ++ stop_d_6_35)))) ++ (((stop_d_6_36 ++ (stop_d_6_37 ++ stop_d_6_38)) ++ (stop_d_6_39 ++ (stop_d_6_40 ++ stop_d_6_41))) ++ ((stop_d_6_42 ++ (stop_d_6_43 ++ stop_d_6_44)) ++ (stop_d_6_45 ++ (stop_d_6_46 ++ stop_d_6_47))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append stop_l_6_9 (LevelN_append stop_l_6_10 stop_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14)) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17))) (LevelN_append (LevelN_append stop_l_6_18 (LevelN_append stop_l_6_19 stop_l_6_20)) (LevelN_append stop_l_6_21 (LevelN_append stop_l_6_22 stop_l_6_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_24 (LevelN_append stop_l_6_25 stop_l_6_26)) (LevelN_append stop_l_6_27 (LevelN_append stop_l_6_28 stop_l_6_29))) (LevelN_append (LevelN_append stop_l_6_30 (LevelN_append stop_l_6_31 stop_l_6_32)) (LevelN_append stop_l_6_33 (LevelN_append stop_l_6_34 stop_l_6_35)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_36 (LevelN_append stop_l_6_37 stop_l_6_38)) (LevelN_append stop_l_6_39 (LevelN_append stop_l_6_40 stop_l_6_41))) (LevelN_append (LevelN_append stop_l_6_42 (LevelN_append stop_l_6_43 stop_l_6_44)) (LevelN_append stop_l_6_45 (LevelN_append stop_l_6_46 stop_l_6_47))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1135 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w4,w2,w346,w21,w188,w191],[w3,w226,w2,w346,w21,w188],[w87,w3,w2,w346,w21,w188],[w52,w3,w4,w346,w21,w188],[w3,w4,w2,w217,w21,w188],[w3,w4,w2,w346,w21,w188,w198],[w229,w3,w4,w2,w346,w21,w188],[w351,w224,w3,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 418 [18031898182394428874,13411204671951477749,7856202789342092193,7854527024980996783,17496447355651798736,1012053115326637069,13455269915321351099,11653804791896192952,13508752286161019322,13671729707819174843,13311154722949883579,12361090943887784122,7740339991707626379,7740404520783342363,2192051314259356635,13366470505254297227,8889013348598329569,3906445363927350108,13309209522586573248,5572066359235976698,9140821523521254719,15000081679025978158,10064291082690581502,6807630060438731446,6655329811263295286,2244357547456849787,13051205572695999957,2194015113895170546,8889064391309220987,16657543282554600284,13326908782281201910,3145753666509286237,3509160814688014643,4301830667348204764,6049238868723198907,17531795864106215667,6553632646230125495,12910460977121274843,13167312233644634594,13672280544112376758,15460032395489259746,3198315213657006776,3126535111365324646,12876551158049011243,13237521003891018807,18157231562675070407,14407616323841931191,109066126342066]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w224,w4,w2,w17,w21,w188,w191],[w224,w3,w4,w54,w17,w21,w188],[w224,w3,w4,w54,w17,w188],[w52,w224,w3,w4,w17,w21,w188],[w88,w224,w3,w4,w2,w21,w188],[w88,w224,w3,w4,w2,w188],[w224,w3,w4,w2,w17,w188,w198],[w229,w224,w3,w4,w2,w17,w188],[w169,w4,w2,w17,w21,w188,w227],[w3,w226,w2,w17,w21,w188,w227]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 401 [3110799812988995754,15095833177463917323,17938093491540896731,12817082851791977917,2159001991774073380,13354739358690828123,4265130646492067162,15243201169829377851,12808475882199690115,18118249563153970154,4515708570405582382,17273292469393140635,1049160626296021857,2232640458972900110,6417254973836037275,8319190520938474389,14503398216479671,4593587694837579663,13028271322486518239,6155074577841796301,8895651289616448363,16695526554751873403,12926289369135050673,3307811221200488375,12952281824158175826,4477114262236410815,2232481922903486943,16378267015128318437,13526104842894118385,8897762301205722731,13020105193767004083,4014882904000409776,12913141062126018131,16077402989448387940,13452779218701973681,1365121798646781943,17775611864674070831,17847485955728669469,2157522447361911837,16099275693795434316,1220809252838451137,11578949321379344687,7706197785332919227,13525916830673121759,18064478728951150522,16697871732465966109,845468750524980722]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w87,w3,w2,w17,w21,w188,w227],[w3,w4,w54,w17,w21,w188,w227],[w52,w3,w4,w17,w21,w188,w227],[w356,w3,w4,w2,w17,w21,w227],[w88,w3,w4,w2,w21,w188,w227],[w3,w4,w2,w17,w228,w21,w227],[w3,w4,w2,w17,w557,w21,w188],[w169,w4,w231,w2,w17,w21,w188],[w354,w169,w0,w2,w17,w21,w188],[w355,w169,w0,w2,w17,w21,w188],[w357,w169,w0,w4,w2,w17,w21,w188],[w230,w169,w0,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 498 [13527541676828728091,1980311817508625947,17421530508348280603,17431098572574432487,1056951438378221559,12417848608427952,2065932993707084169,12370100285525724843,17272818459613113100,6214382674287227824,14608183946131453245,12749363756975896262,9871956482723925951,12387143911187741833,13970161628818880526,1113435001149164287,840954144601794240,14685037424675699467,16911240537106578299,10716680479783844608,12329918631242345291,908333410715159371,13599945573111954587,15815370431461533630,16077340185779231611,1635205935567599297,1707161656208604283,18157259153748201211,6221181907493417911,1111382852908317563,18234805561624543949,18036702366107667485,5474120682193009572,9800112897788767307,12955672765575166843,1101986950771729756,11172405635855355501,13028268062961736460,13020100813035189869,4381774498051538108,3835289019661218354,16406278341087261525,7862707710334197938,15122861199990017840,746086472965283639,12860925981214489324,17415906477875507639,1094904893602958109,17006080028676170171,6643303963035310875,2169522203687345212,13989077764829984719,14918766582737875907,14772001377774410764,5905115002145022514,15230114406463382306,15560538206152634924,4382971054593817634,1036046]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w232,w169,w0,w4,w2,w17,w21,w188],[w0,w4,w2,w17,w21,w188,w202],[w220,w169,w0,w4,w2,w17,w21,w188],[w220,w0,w4,w2,w17,w21,w188],[w169,w0,w226,w2,w17,w21,w188],[w169,w0,w226,w2,w17,w188],[w87,w169,w0,w2,w17,w21,w188],[w169,w0,w4,w54,w17,w21,w188],[w169,w0,w4,w54,w17,w188],[w52,w169,w0,w4,w2,w17,w21,w188],[w52,w169,w0,w4,w17,w21,w188],[w169,w0,w4,w2,w17,w21,w188,w189],[w169,w0,w4,w2,w17,w21,w189],[w356,w169,w0,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 416 [12750705363696869261,1005397147372876959,16275760692311678760,11499080607864655410,4039152175647267894,17549695465043769267,2160337699088584221,11094793264370523998,11266699558743759183,10174705752359009180,18351955936368186895,13401553464416358313,12860925961901030051,1054094835661779383,13883026424725199387,17522555295343778734,11795195365398075405,16148601061916978895,1097487556481703713,11653657381717023547,18094893874569521691,6774798041657698843,13839029103421141474,12906221535410368958,16265611185288098759,126593489641478992,10377332525125870131,12623607021207292188,13898243622623862286,4120512390697340417,17513369561023592207,2030567980450184733,4383989491427374304,3178977150969525407,3418506101426079968,3504276301214150905,706167987516798364,1009353731841323948,17510271602230792419,17676716717823095721,14551986982985350173,15704948131261910576,17298600784995897244,8141621645499484173,17536768396258909682,14537636913118547988,2164474147255373321,16084591906977054108,11497441305927137265,14815732287737369846,1372607]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w356,w169,w0,w4,w2,w17,w21],[w88,w169,w0,w4,w2,w21,w188],[w88,w169,w0,w4,w2,w188],[w169,w0,w4,w2,w17,w228,w21,w188],[w169,w0,w4,w2,w17,w188,w198],[w229,w169,w0,w4,w2,w17,w21,w188],[w229,w169,w0,w4,w2,w17,w188],[w364,w4,w2,w17,w21,w188,w191],[w0,w226,w2,w17,w21,w188,w191],[w87,w0,w2,w17,w21,w188,w191],[w0,w4,w54,w17,w21,w188,w191],[w52,w0,w4,w17,w21,w188,w191],[w0,w4,w2,w17,w21,w191,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 428 [17999129162039692956,16955506963063083028,17447924791881749984,12836159356091412253,16337356454060536774,2576664550923642193,14786387637949971518,4391536511316598259,15122944813024856290,3525425090378083879,8943575886517450143,8141618686309156322,16072185014934899661,16396771648427063489,17525651495746220738,16098413689120535314,11794911893198337680,3674990192566067002,3512439067265278754,18311067704769974101,809787975130807711,3684508175486937870,14631962852950856159,4598026845424669682,17929163876547950803,9821025965731421872,13021225949015583531,206899690695684272,10734399119280480961,207047875569262380,16930705186305913011,11651299233928064498,2495239513572564746,3322443742458903310,6582885085822959296,13898593881162455836,2579506085130662338,122084340983642034,10272667812714372142,10502396255207087880,16365894188780285193,9227505514152181680,18363930782051795192,16057253172341459469,8049894337423145214,2285288269606301179,17518862010345796083,18347384437991013169,3129204595335815337,1004313439640796416,13961327190388506873,15690713295823159305,5736498083000955383,2953516273]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w356,w0,w4,w2,w17,w21,w191],[w88,w0,w4,w2,w21,w188,w191],[w0,w4,w2,w17,w240,w21,w188,w191],[w0,w4,w2,w17,w240,w21,w188],[w193,w0,w4,w2,w17,w21,w188,w191],[w52,w0,w3,w226,w17,w21,w188],[w0,w3,w226,w2,w17,w228,w21,w188],[w229,w0,w3,w226,w2,w17,w21,w188],[w52,w87,w0,w3,w17,w21,w188],[w87,w0,w3,w2,w17,w228,w21,w188],[w229,w87,w0,w3,w2,w17,w21,w188],[w0,w3,w4,w54,w17,w228,w21,w188],[w229,w0,w3,w4,w54,w17,w21,w188],[w558,w3,w4,w2,w17,w21,w188],[w559,w0,w4,w2,w17,w21,w188],[w366,w3,w4,w2,w17,w21,w188],[w52,w366,w3,w4,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 466 [9358517450949020491,13835832923217865480,2268970457440043009,3108241646051901363,2861955233751155378,1246122667771044930,3600265835303412418,17429809618241175310,3173679781038235693,1087897553375441375,2211545661410820333,16112925850765056859,8897728515460953602,13319764922309804767,1948677623317328048,17910764024885149946,12370426047926070045,13452504610339214032,2160233469117689786,3666206078035602332,4150840770287238303,13691751443318644475,12750182039127072251,17969175987327056875,11421374851361062832,2058638612401757356,13153638583000206233,1047962248770050232,7765066173152752412,3581082948955280095,1149532170073390059,17751126090274328011,12901669651548269597,15444090720238165690,11194731660298018691,11172510776654781339,13672855577812995227,13597687448132957389,12808238371213849788,1094919739386049002,4013552084234993714,11212555701346569083,126102717476918528,68624058990723854,13525921267776337328,13383231003837576629,12731892534506471625,773129008760271040,2065933609538138283,12370313592667155371,1129311672845708188,13455261089684699824,13374223916087295935,4299701362156485321,9711669601763081079,3277965961163701148,14128600915069570732,250]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w52,w0,w3,w347,w17,w21,w188],[w52,w0,w3,w348,w17,w21,w188],[w88,w52,w0,w3,w4,w21,w188],[w88,w52,w0,w3,w4,w188],[w52,w0,w3,w4,w17,w188,w198],[w229,w52,w0,w3,w4,w17,w21,w188],[w229,w52,w0,w3,w4,w17,w188],[w368,w3,w4,w2,w17,w21,w188],[w0,w3,w4,w2,w17,w21,w189,w198],[w229,w0,w3,w4,w2,w17,w21,w189],[w0,w3,w4,w2,w17,w184,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 465 [11004749836189473691,10055197631867067422,2030439301934138908,2017877554682924683,1133987976847743161,43817306477494512,11241259104246272156,16139682440785144729,18064126587353871009,16072801371600671021,12347743980648198641,18121829230429731243,3314578643483627294,12821664558984705905,13951940211782170808,6896510693334892475,13817570630769262517,2178549523213235023,13308400451963777503,4040537219931060415,8137925342687656955,18103149969430773499,13564771381399524063,10069076777879174525,10023314925385808891,1079609366528588558,13564771369202993332,18125857913312903903,1009075968327469195,12173932605578539491,6859920357341021235,17357718433490210352,18425347556196970422,7682871269586023201,13824346748409501028,16964102362511685364,18157241622501256044,6049811089569413171,5237931618423922703,2271012814685430303,3526916127729968834,67802620251660831,17514418666884690463,13093565674026720048,13891838694584071611,14181199432878703817,13452499248175760733,12369981746631588532,12365947431992339228,3314017036734095275,14685019484971063441,13764392301247468255,16108169676161879542,773701124762606610,9674278885706547535,14536160884540642015,15856014500516052429,860519524847019039,14509397105291162079,13275200206521]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w361,w3,w4,w2,w17,w21,w188],[w0,w416,w4,w2,w17,w21,w188],[w0,w3,w4,w362,w2,w17,w21,w188],[w356,w0,w3,w4,w2,w17,w21,w198],[w229,w356,w0,w3,w4,w2,w17,w21],[w363,w3,w4,w2,w21,w188],[w88,w0,w3,w4,w2,w228,w21,w188],[w229,w88,w0,w3,w4,w2,w21,w188],[w3,w4,w2,w17,w21,w237,w188],[w0,w4,w2,w17,w21,w365,w188],[w241,w3,w4,w2,w17,w21,w188],[w185,w0,w4,w2,w17,w21,w188],[w349,w0,w3,w4,w17,w21,w188],[w369,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 456 [1034452130433047387,15802019054996994987,868257108093324507,18086714145357146891,2065932872700522720,4443817044145384363,14992218157847653276,63807527103536131,12745287392333351776,3096981597177783,44081662058561564,15041654109110476669,4030920350994469555,13247841423823794655,157059449544436498,10062441869203145151,5421512550330919883,13668679617797337387,13900277554171721655,17428752641892411316,18095035852303048234,8950836019734961966,7284486785136244675,1869151226430430159,17489671562343148411,3313789366207210803,17671935809182299009,17428878868246965456,17298045744773903805,12687449254193156004,13839316661212788155,11885015913494268336,13600225245322683103,12732995624970009776,3157296602051310768,17632914990684770062,17306764163031240448,13839334253398438543,2512908468046854601,67571096181258163,6583061281280559883,13025750481179970747,813826669576706877,16084974625864010571,18019710470577845282,4162270766846640685,4599174884738184059,2512835066749302099,13771507532487077367,4157906239035158006,15220808904747313603,13273606990605826036,17429912482789690556,6583113795266663168,13500485168230296523,5538261286457678604,4560832829512682315,1043864852991178964,1359839609243836139,61117]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w560,w3,w4,w2,w17,w21,w188],[w0,w376,w4,w2,w17,w21,w188],[w0,w3,w4,w377,w17,w21,w188],[w4,w1,w2,w176,w21,w181,w188],[w4,w1,w2,w176,w21,w188,w191],[w52,w3,w4,w1,w176,w21,w188],[w3,w4,w1,w2,w201,w21,w188],[w3,w4,w1,w2,w176,w21,w188,w198],[w229,w3,w4,w1,w2,w176,w21,w188],[w279,w4,w1,w2,w17,w21,w181,w188],[w561,w3,w4,w1,w17,w21,w188],[w229,w3,w4,w1,w2,w17,w181,w188],[w264,w3,w4,w1,w2,w17,w21,w188],[w3,w4,w1,w2,w17,w21,w188,w202],[w220,w3,w4,w1,w2,w17,w21,w188],[w169,w4,w1,w2,w17,w21,w188,w191],[w52,w169,w3,w4,w1,w17,w21,w188],[w169,w3,w4,w1,w2,w17,w188,w198],[w229,w169,w3,w4,w1,w2,w17,w188],[w52,w3,w4,w1,w17,w21,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 500 [16551779055853417307,12919715293479877424,5407509284601475309,3698567118351698699,17298045737446269740,16357337794331955108,1929937030148718834,1102033164709192371,8877611044973005617,11885015913363190651,17357718419861813839,3579406894727488256,3946476351960321579,2176016222828811083,11039217129136861199,1993435519308067043,1991067912894053134,8910285764665482154,8001892812739779451,7742803429490106380,18024214704224776811,13448224235405369286,12991226293012570593,1275004797353405201,12083633990534830875,16344176506699964161,14338457960505063088,12698896659822611211,14335213456776169656,10055140182367284720,10036465880704447408,16069738459218239296,3416840665285992754,2512765354962003639,2820879706600922157,2720936971259462236,3312318082506017835,3511804709716549411,17919878852472388140,3665784355322781441,13808649961038651572,1382026153911154424,11835269802696585951,2061272067400998942,126132117208862875,128383740839730235,812049943911756792,2253196549031124906,18040113661338141694,14694135035269722669,13597979963769811947,6610082878753060533,11727952486014499675,14738972451544244302,17493454044886797811,3218397117294441441,11592244996687667045,9996162173837127156,120774588]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w3,w4,w1,w2,w17,w228,w21,w191],[w229,w3,w4,w1,w2,w17,w21,w191],[w3,w4,w1,w2,w17,w240,w21,w188],[w370,w3,w4,w1,w2,w17,w21,w188],[w229,w279,w3,w4,w1,w2,w17,w21],[w3,w1,w2,w371,w21,w188],[w319,w52,w3,w1,w17,w21,w188],[w52,w3,w4,w562,w17,w21,w188],[w3,w4,w2,w17,w563,w21,w188],[w564,w52,w3,w4,w17,w21,w188],[w52,w3,w4,w565,w17,w21,w188],[w88,w52,w3,w4,w1,w21,w188],[w88,w52,w3,w4,w1,w188],[w52,w3,w4,w1,w17,w188,w198],[w229,w52,w3,w4,w1,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 441 [13023489054482812175,5461512818040572844,13428504352993522399,13056744172511970293,3529356509894168430,16768796655944158155,13216796781934261697,7771924172102136038,16767198740718467691,6664021497323138550,1005376798770228091,9452484630149082173,10018727519696030603,17359327733268134144,12738911273546944448,12730357080130162889,4251654834020241416,6983033561512754039,11869882362906147855,13449354554726034123,13892303694602112172,12857129166169656420,13599943667282656444,13301813242580633289,10832568549142226691,1048100162989764670,12819778279967882255,12725923510242351288,11004996186914097849,5819692749316096944,9799994614780821701,13566243731889983115,10032766027445090252,13812795914983287867,17765505313201581000,12974460776027098048,11239611779559768312,13605300599538629407,14969059950021276392,12948667729506521020,16559981849740554472,16990040373679868081,16768180744961190065,4970505782040445168,6561164523772787487,17525424656208490591,9170541628267486981,6174989708662417394,18215688284950098015,17336889010110013232,17996156479524394544,177]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w229,w52,w3,w4,w1,w17,w188],[w229,w88,w3,w4,w1,w2,w21,w188],[w3,w4,w1,w2,w17,w21,w365,w188],[w185,w3,w4,w1,w2,w17,w21,w188],[w349,w3,w4,w1,w17,w21,w188],[w229,w245,w4,w1,w2,w17,w21,w188],[w3,w245,w4,w1,w2,w17,w21,w188],[w245,w4,w1,w2,w17,w21,w188],[w229,w373,w4,w1,w2,w17,w21,w188],[w3,w376,w4,w1,w2,w17,w21,w188],[w376,w4,w1,w2,w17,w21,w188],[w3,w4,w1,w377,w17,w21,w188],[w88,w3,w4,w5,w21,w188],[w52,w3,w4,w20,w21,w188],[w3,w4,w2,w20,w21,w188,w198],[w229,w3,w4,w2,w20,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 417 [16964166090855997337,17871966811079830380,2247562429255186480,3665702466380312818,17446739309957689585,7368750204115423009,16107177878512406404,6547705159377628722,9294601890231817206,6583061281112832812,18246253305352928187,3256898135659330971,141106043826478862,6213645104985535823,842730718218729573,13133618836464978891,4840798764979662332,18137602892117029951,13599661685600879661,3405839353505430459,7405821939120227324,3437141501770713886,12988349636870652668,16126092639482215612,17494249464576998706,8915820334974483425,3191850694860321643,3185137794397245259,1929945005665988831,3191693507491343147,17493194478454786860,15216874563935546593,3214615980683739362,1347334593440361502,2276934015657928022,7714204529033536206,16407148569201359646,13107361556031880737,349521682402359475,17644207097624031721,15001543389511543125,10266156967393750286,3679786964200120118,13237688658132251403,8265833945862697781,17522173739361203059,13670310991796886797,2173886988404571574,8888798873576329395,3128836101586080983,3182793042991166251,12877669239949570294,759432060054882]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w375,w3,w4,w77,w17,w21,w188],[w374,w3,w4,w77,w2,w21,w188],[w52,w3,w4,w77,w17,w21,w188],[w52,w3,w4,w77,w17,w188],[w88,w3,w4,w77,w2,w21,w188],[w88,w3,w4,w77,w2,w188],[w3,w4,w77,w2,w17,w228,w188],[w3,w4,w77,w2,w17,w188,w198],[w229,w3,w4,w77,w2,w17,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 429 [10030364106118961513,4290556711186018352,11041511467851680571,7368697354372279352,3344851172499137379,8614082526705070715,13165912132840633227,7440754948409833010,908333612283630435,3497947834046386377,4290556711297979696,13289058831242311483,11241938394296562664,868800290620346524,11285169377512066201,17116927847835802063,11003958468914712203,8607555334058183470,13987770560032814731,14318295291746762165,13050909981848823476,12948758738242530134,17527599727207213939,16555896731283653677,13165366098729952944,2473078619113898472,1048105521198000309,7544571396163078971,854948092886692707,6604074536451226895,6614480732507260346,14527649001487318198,4543628201632904809,7362315613998626130,1373941498820404666,14499683586406036659,7736176142713020217,4818725572775887708,5434256349472011883,14319648686551535195,15953257142332863941,7137977745617489293,7256201361066723432,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w566,w3,w4,w77,w2,w17,w188],[w375,w3,w4,w77,w17,w188],[w374,w3,w4,w77,w2,w188],[w3,w4,w567,w77,w2,w17,w188],[w3,w4,w77,w2,w17,w188,w568],[w569,w3,w4,w77,w2,w17,w188],[w570,w3,w4,w77,w2,w17,w188],[w3,w226,w2,w17,w21,w188,w250],[w52,w3,w4,w17,w21,w188,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 405 [12943539612975837963,4818741895803580645,13164881924952003389,4373808216214877750,13543143257705309899,14960004658731987177,10082868570677591705,3357633538513883150,373227844485983883,6637895968164165259,13972616746820289116,16293613600879587813,10084735986899216049,13972615083456484063,1143182081358082754,7116468501419369165,3942274506140982422,3620672425915784803,6604074494060595998,4168595392730903994,11282523765589879822,14318569064192355827,12983306898973809717,14512469049176951654,10174594027591801289,16585787168143084973,7405824806078066928,821392581372321181,16551749736298684211,3626206512054250032,3942535398067452307,11989361638964931638,13527583726437559054,16110477970131086233,3311243805025276754,7824359718022148933,11055382076048960665,13262767115074460141,9908738544782326154,13137808619929135289,16628279347059601896,43154623521642034]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w88,w3,w4,w2,w21,w188,w250],[w3,w4,w2,w17,w228,w21,w250],[w566,w3,w4,w2,w17,w21,w250],[w3,w4,w2,w17,w380,w21,w188],[w3,w226,w2,w17,w21,w250],[w52,w3,w4,w17,w21,w250],[w88,w3,w4,w2,w21,w250],[w3,w4,w2,w17,w380,w21,w250],[w571,w3,w4,w2,w17,w21,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 405 [14821880465320166850,12962040491544006069,12767259807693503255,3311644218976070422,17522445618371267429,15056314992282657555,5416717443839958828,6603889127492238667,14514137106978460383,14318569086156473078,14653784975425200629,6573578748479714763,3707920406076367630,14657927269964802969,4412739474203390923,1065961372663360556,13020105193920277548,14750894847035859660,5506977009421103298,14649026287417117915,12257444604020985435,1039107442638170651,16834941510068447771,2191879320043251379,2514893058452878057,13851206828762799723,2201034459668088521,10055391377306861801,17079549950046407661,13108154622946095593,16770370233191757032,6655248117032889841,16767436556074018242,10025829372218369713,7719986392280326686,14208288732776139614,15056310994704539275,14640089480694734636,6603889127492238636,14514137106978788063,6659536034392376054,14644787564450372715,3523419786269733662,13372100244249786794,4376573833701645366,2176015716301530059,1016579960011]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w88,w3,w4,w572,w2,w21],[w52,w13,w3,w226,w17,w21,w188],[w13,w3,w226,w2,w17,w228,w21,w188],[w229,w13,w3,w226,w2,w17,w21,w188],[w52,w251,w3,w4,w17,w21,w188],[w251,w3,w4,w17,w21,w188],[w52,w13,w3,w348,w17,w21,w188],[w88,w52,w13,w3,w4,w21,w188],[w88,w52,w13,w3,w4,w188],[w52,w13,w3,w4,w17,w188,w198],[w229,w52,w13,w3,w4,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 431 [2166766543133879083,2180271215385383396,10035675140305327074,12343978806956704996,3312838314374510857,39140456135843637,17564305790542121867,5971585851272922669,10805572731739160244,10420392795080516319,14540656177301064478,4295195563505982218,9277636295843920759,13379222081079110764,594383024535814376,10432903594642545836,12819967603197611054,17078497514358757560,11480484250677845712,6209888166704221022,3311943286838468235,11212196823632633718,11081176811848833280,10677460971556506027,626247298710369993,12684837744617381771,8664789326703423720,4086888544623102924,16108157861867801804,13905066931543848034,6164114242111475339,6137835321371259787,4087214886268654303,17503446725337146251,10048349577535515149,13225797481211595724,13603330274884565176,12950308328915841512,13309652986016181752,12933631387448359091,17858638254132228840,12978965088622569997,16770370231849580728,14104210512097621057,4063986238342949051,17528114333000154936,14322436664109227815,7124469272142185270,15050755021742214717,10602032916483214902,8515727341831941355,17321652886766445672,3981104]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w229,w52,w13,w3,w4,w17,w188],[w383,w3,w4,w2,w21,w188],[w229,w88,w13,w3,w4,w2,w21,w188],[w3,w4,w2,w17,w21,w382,w188],[w3,w4,w384,w2,w17,w21,w188],[w349,w13,w3,w4,w17,w21,w188],[w385,w3,w4,w2,w17,w21,w188],[w229,w13,w245,w4,w2,w17,w21,w188],[w13,w245,w4,w2,w17,w21,w188],[w573,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 425 [7851513518307896473,12834985357157515807,7124450485624586175,16735148556800892808,13790619381837734384,17358775254364856170,16293795787993745441,15815475706170585329,7718759774126107515,2191879025409813324,6803570036396138123,10071788170084568715,17777655424821197854,2374771336112379693,1093297448959426405,5407498291995919053,7124428719878491407,17492761282593731265,9509826468470341378,13669776945222393644,3185648903725958588,17531159737574667052,13068128780499094307,13889994319749653493,13025750481179982256,3798141642450131773,6614447228858882891,5716472428133732147,3657173435986207221,11185167355992070579,3724511037791783363,5995333111217577805,3525390014733038350,2177446246947545992,13500485166888110859,5538261286457678604,6006478000958991179,15627129830228999861,18352958750010625720,16096674221489318704,12912082618039127738,3313724176648158398,16275788248927977223,10199927944546351320,15799436084176653670,4594511353549483192,16123718168000458980,8277409390542388834,6572072039325839537,14055342120830808923,13025750490836943040,1034478494453814581,16341380736928855219,12435694618091056]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w13,w376,w4,w2,w17,w21,w188],[w13,w3,w4,w377,w17,w21,w188],[w354,w4,w2,w17,w21,w188,w191],[w354,w3,w2,w17,w21,w188,w259],[w52,w354,w3,w4,w17,w21,w188],[w252,w4,w2,w17,w21,w188,w191],[w319,w3,w252,w2,w17,w21,w188],[w52,w3,w252,w4,w17,w21,w188],[w52,w3,w252,w4,w17,w188],[w3,w252,w4,w2,w17,w188,w198],[w229,w3,w252,w4,w2,w17,w188],[w169,w4,w2,w17,w21,w188,w389]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 485 [1007331933768827107,1032222697509826894,5425486441054445363,3522598032333550523,13899001451927584542,1473485958751564594,17523758157593109171,3707920406071202861,14540367494962694987,9847731974806123202,5425617415651928875,12024856894646209450,8277335017824660986,3141572705495223847,8870889823093373883,3313154959366741787,13524564454421539719,12322106625504627131,14419431628696140715,13812636749218417334,8057484776183377402,13022751144723090187,16263555648568865204,3310393948345707248,14352393402143924135,13524786533674983996,12954529268120665009,17429414023965815019,13527453371989695402,13456037564002290507,908333611783499258,126133897683905451,13453759181491461916,14419519450027112307,8277365549585705825,13578272594845365869,2025495864088031190,12329761400811137804,3399605234165349165,2020620942807407629,824966993143775260,2025682069638290460,12325820480578417095,14605677931430353948,3399271038043798993,9823774255331910394,13526121513740880657,589408407201502827,13525636318921109501,3414523308689111988,12320352772189219546,7257098561337514271,12954518028801547294,3580659843980177847,16069337975997799963,4333105153650574210,1364888736172793630,30395938328847]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w52,w3,w4,w17,w21,w188,w389],[w3,w4,w2,w17,w228,w21,w389],[w3,w4,w2,w17,w574,w21,w188],[w3,w4,w2,w17,w390,w21,w188],[w391,w169,w4,w2,w17,w21,w188],[w391,w52,w3,w4,w17,w21,w188],[w167,w4,w2,w411,w17,w21,w188],[w167,w4,w2,w411,w17,w188],[w167,w169,w4,w2,w176,w21,w188],[w167,w4,w2,w176,w21,w188,w191],[w52,w167,w3,w4,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 441 [2061360468444539932,9430271662371925147,16915451796766441923,14685059432434936704,2192146872174622415,7830540740987264086,18099882183145238380,12695589454169714560,2284159294594399163,13596754049618270337,1966695466494820604,6609942965224414027,13122533892693973947,14644700711614726604,8920447013069999051,13527607876206174394,12738907410068257717,7262824876528954041,13238009479708859212,12447022192858020795,17294299457931616485,766088814161262637,17429660830945021726,772854105301397266,12950858187514031019,12388266414553348787,17357148987386675228,7812653521205721928,12258265586432805643,16186748181277186843,13190762027624039120,17465229899413027623,2238848868859449200,16265416474494751473,17473406708984191910,3391757113372041840,12733569965620928045,7717940171132246944,12733561170962680334,13448236133077495280,17438157856835674593,17883215976936233005,12761869426034250463,11592741648063926962,11651118699563913499,16069325841366102458,7714141225936093586,795932266660552555,137553435829148731,13835552560699110320,1047940891376632257,13961160575179828720,16093945319654612737,1682]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w167,w3,w4,w2,w201,w21,w188],[w167,w3,w4,w2,w176,w228,w21,w188],[w167,w3,w4,w2,w176,w21,w188,w198],[w229,w167,w3,w4,w2,w176,w21,w188],[w566,w167,w3,w4,w2,w176,w21,w188],[w167,w4,w2,w17,w21,w188,w392],[w52,w167,w44,w4,w17,w21,w188],[w167,w44,w4,w2,w17,w228,w21,w188],[w229,w167,w44,w4,w2,w17,w21,w188],[w167,w4,w2,w17,w21,w181,w188,w191],[w561,w167,w3,w4,w17,w21,w188],[w229,w167,w3,w4,w2,w17,w181,w188],[w264,w167,w3,w4,w2,w17,w21,w188],[w167,w3,w4,w2,w17,w21,w188,w202],[w220,w167,w3,w4,w2,w17,w21,w188],[w167,w169,w4,w2,w17,w21,w188,w191],[w167,w169,w279,w4,w2,w17,w21,w188],[w52,w167,w169,w3,w4,w17,w21,w188],[w167,w169,w3,w4,w2,w17,w188,w198],[w229,w167,w169,w3,w4,w2,w17,w188],[w167,w169,w394,w2,w17,w21,w188],[w167,w169,w396,w2,w17,w21,w188],[w167,w169,w4,w2,w575,w17,w21,w188],[w357,w167,w169,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 454 [8896777258245250171,3115500541929356092,3438413083937831740,15577371541526460082,14390058716499968735,16103600446827902899,3393376220315776914,12895976928142614299,9430286360293122803,17921391781504479423,1980312194869550849,2261329843051002651,17767509297829437209,13516111151363098925,13199904869809895088,16070450658576281776,8867074825170848914,6985522143779020667,1032696698454674187,10439077921818214848,13618042776154877425,18099863271600291102,13488177248877873944,1110129746153245601,2005260717604704758,17442986757986562490,2061347872978301635,2164261721922666651,13961174581670583355,18234524872887770241,2214923300719296799,13339571187679830013,1998305144985184254,2257917178807040971,13416001254639713465,11736284069256453307,13096415702777028848,13095260133652936379,13271537266612461787,11651298418179089119,9292631927684017215,13410343089842549258,18276084075936677841,14237385509510095583,16125188991720598417,11471148928011862416,2308951852563226423,4679538414516378395,13150239529998122925,13410342805158606261,1953256414614665617,478190037014031859,14105875586516786204,12731871523424624435,3580845155935060449,12223578224351290079,12262724671161512416,8138230411652292636,126278610268782770,14090939462352]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w230,w167,w169,w4,w2,w21,w188],[w167,w232,w169,w4,w2,w17,w21,w188],[w167,w169,w4,w2,w17,w21,w188,w202],[w167,w4,w2,w17,w21,w188,w202],[w220,w167,w169,w4,w2,w17,w21,w188],[w220,w167,w4,w2,w17,w21,w188],[w167,w169,w209,w4,w2,w17,w21,w188],[w167,w169,w2,w17,w21,w188,w259],[w319,w167,w169,w2,w17,w21,w188],[w167,w169,w4,w54,w17,w21,w188],[w167,w169,w4,w54,w17,w188],[w52,w167,w169,w4,w2,w17,w21,w188],[w52,w167,w169,w4,w17,w21,w188],[w167,w169,w4,w2,w17,w21,w188,w189],[w167,w169,w4,w2,w17,w21,w189],[w356,w167,w169,w4,w2,w17,w21,w188],[w356,w167,w169,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 451 [16129692578041884898,16310953473195781762,15136136811006534592,3216379074623712476,16100646693280621506,11655213443248422306,3312990579083894763,12889050542683381578,11736164222490712882,12889198461866159611,17776516038039121396,1953334058812640121,12889120934692189711,3286270887942893047,9286346762815201069,16096137436627689715,6986788412021865650,1220708195507485211,18280919622019818207,12889279241191934509,18352421051634036223,13236874071617788768,15624692866252497143,6987650798198952440,6985860235511330319,1960406001856151151,14042120003581337850,7795151201492857349,1971269919529485023,13237143318818462750,3870194850294985137,2481749209297116956,1998522889680141372,1954179198879906331,17356591618217171739,6986788481011492795,2174096085718150640,126194270570352217,18144434936241756444,14114312215933935360,8140589478915731457,14042168445411864334,361696435662356445,17955691193192946910,16076493843101191792,18304532002741548210,1977354218569805574,12451611649294469898,2032127172543524268,11039606058043687141,1134241764041362931,3310148762114665968,14829536695866810268,14487286153314754557,2030328901482261761,2102603168143646464,10417329502306565743,18090407274790109408,2161761908625768699,1954001448952983583,18276087580627643898,8042072068895134431,17785523950033306062,2234278129561509094,16181593753649159936,18157121756937060800,30323831776]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w88,w167,w169,w4,w2,w21,w188],[w88,w167,w169,w4,w2,w188],[w167,w169,w4,w2,w17,w228,w21,w188],[w167,w169,w4,w2,w17,w188,w198],[w229,w167,w169,w4,w2,w17,w21,w188],[w229,w167,w169,w4,w2,w17,w188],[w52,w167,w3,w4,w17,w21,w188,w191],[w167,w3,w4,w2,w17,w228,w21,w191],[w229,w167,w3,w4,w2,w17,w21,w191],[w167,w3,w4,w2,w17,w240,w21,w188],[w167,w253,w2,w17,w21,w188,w191],[w388,w167,w2,w17,w21,w188,w191],[w167,w4,w54,w17,w21,w188,w191],[w52,w167,w4,w17,w21,w188,w191],[w167,w4,w2,w17,w21,w191,w189],[w356,w167,w4,w2,w17,w21,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 455 [7741954326455810850,2576715554717348069,3310758003005418300,8138633576775344059,18171461395475795661,16356384650384888543,4336442832606875759,3312132675924455650,14041955554699697963,1138690460684664359,1084057089805606103,16117307718683536886,16547059008334069186,13065418809718026944,8790234630766472241,16116973068022096607,18433250662686781906,18022276956753306233,3311851141413014368,17761929946571399100,858809960681540909,6545876492952316427,1086204374063852558,3183053374515778289,16098113774904058591,16643266687779340194,16057773142875164271,11146414166726225406,17635168916312612796,795953076035521488,3313198884095336205,17973807957822622637,1084168140370403280,15851160006800584184,1953167007996190235,16347272739306679792,16264204615647999920,795759562490753474,1016501995776883227,17420433338239048539,126628671567051971,2017762826055090624,333511571195036096,18157121930407239454,38280717862494943,14231213666424663341,2056863959732842945,1005605498740377628,17986482869513043786,17518776002235333933,12907089976325250605,16086345467550760895,13847209342533501634,2025242164459050161,17293856776789171200,16069389021531398145,17446980123544909152,5404513115763011329,153124518105926427,13372508632485955614,8727689494119604,16645233523830427120,3695]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w88,w167,w4,w2,w21,w188,w191],[w167,w4,w2,w17,w240,w21,w188,w191],[w167,w4,w2,w17,w240,w21,w188],[w193,w167,w4,w2,w17,w21,w188,w191],[w167,w4,w2,w17,w323,w21,w188],[w429,w52,w167,w4,w17,w21,w188],[w167,w370,w3,w4,w2,w17,w21,w188],[w229,w167,w279,w3,w4,w2,w17,w21],[w52,w167,w3,w17,w21,w188,w259],[w167,w3,w2,w17,w228,w21,w259],[w229,w167,w3,w2,w17,w21,w259],[w167,w3,w2,w371,w21,w188],[w319,w52,w167,w3,w17,w21,w188],[w167,w3,w4,w54,w17,w228,w21,w188],[w229,w167,w3,w4,w54,w17,w21,w188],[w167,w559,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 435 [4909622315285883691,4328358824472875970,1022866625184015298,17429809266053735135,17416741529906531885,15059209638263316374,1106578957726063387,3310395174280847606,16347920944464817982,795836369096027637,4548655389543036431,16262692550432463100,4470401090782868913,8897844224566158047,6985277300108307954,16211561218144653342,16179263085057289712,13843089008942252481,13348550487801163521,13022474357807231419,13569083944692834544,12507057692397845681,3285707001726877983,16269379958320372013,16076740760448387200,1047947350411311554,3312748347327626428,14035938478260830110,12893857422825730802,12896074579696364588,212463935092867807,17392897294927589663,18356302849282281312,12695472470616313696,15424707721885187003,3312713148809738970,16347801309391556540,16355625609670307321,13526432899877893647,13536619657414015163,12360992206733655102,16888767889010297630,13455269948825450673,10064326408968993464,8897823596617640875,9995955934047829071,16348061884251551915,16802097548060441275,13454740479101550513,4543220387379392650,10662622995070513161,928550262082810312,14609624619374461663,9499870361392165313,6606089120582124255,5808406570263600027,2237732342779091973,17302560437317007280,8138007627089838176,1236913736974]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w52,w576,w3,w4,w17,w21,w188],[w52,w577,w3,w4,w17,w21,w188],[w88,w52,w167,w3,w4,w21,w188],[w88,w52,w167,w3,w4,w188],[w52,w167,w3,w4,w17,w188,w198],[w229,w52,w167,w3,w4,w17,w21,w188],[w229,w52,w167,w3,w4,w17,w188],[w167,w3,w4,w2,w17,w21,w189,w198],[w229,w167,w3,w4,w2,w17,w21,w189],[w167,w3,w4,w2,w17,w184,w21,w188],[w167,w416,w4,w2,w17,w21,w188],[w167,w3,w4,w362,w2,w17,w21,w188],[w356,w167,w3,w4,w2,w17,w21,w198],[w229,w356,w167,w3,w4,w2,w17,w21],[w88,w167,w3,w4,w2,w228,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 496 [12370012327034792875,10505098153259908156,13219114638110276025,14414910436125294787,12397878688796673729,12464833110587747612,12370274035045477564,12950868946406190251,16549334704246689402,16347904656233515696,1013222001273911997,17274342182822345644,13617754424235653825,18103252498890095611,6048248437658410940,5745402063248252853,3314600860405959675,13815002670091657212,16060645499262188488,1079596967035649983,12948956930272325559,17432255204929027023,16139647122952453901,10022470634666653680,4679165038615788302,13599898614566222843,13531275847025222367,3446092404686897087,17596414699027370493,2088973990491225895,6859086900029931749,10660272865810132464,12745005586167355711,18157206438248682485,13964184532016954365,9711543529135606449,18006199507879957215,13171234364859583245,10664156413481304526,17895912936908503359,17374837872276928529,7215314293803388689,17906627740204202054,7578980994254049057,17960264251803742431,17920068705634557843,3528921800349663024,2241890790138366013,13916120846853549553,2074911426141165305,9674287924605135819,11230958216656582943,3310947042925943739,214965186876869407,13380461535054705369,12878528775104083381,12809838551299202050,347585320804921349,3242622525548572683,16365894188748952272,5421611236061199280,11073609510736289547,17423508568508443949,10071448647736782125,5421743447772699851,6852143003452500909,13166223891463593745,24057335]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w229,w88,w167,w3,w4,w2,w21,w188],[w167,w3,w4,w2,w17,w21,w365,w188],[w167,w4,w2,w17,w21,w365,w188],[w167,w185,w3,w4,w2,w17,w21,w188],[w167,w185,w4,w2,w17,w21,w188],[w349,w167,w3,w4,w17,w21,w188],[w167,w3,w245,w4,w2,w17,w21,w188],[w167,w3,w376,w4,w2,w17,w21,w188],[w167,w376,w4,w2,w17,w21,w188],[w167,w3,w4,w377,w17,w21,w188],[w4,w2,w15,w176,w21,w181,w188],[w3,w406,w2,w176,w21,w188],[w10,w3,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 398 [9172757060519738491,18316013437996758614,3412527143454633517,5735666165348365499,12878183939884563388,17633198608569644642,14194554183637012402,17500807124713602127,15068989575035584757,17500923246668804818,1117163252291712947,11742392027217703096,16116463265292991323,11741787706522711794,15229866881305947989,13326959968850408146,16140334946482958519,4439175930470858722,3467540374009757083,1032119071335044019,15243766337339520557,16149766486613765426,3278354378718773200,6609951644347192847,6989231175016078267,3700757519592610747,7744884846215533279,3869917781951273803,6904347167868619459,6572072434507497429,8897880508496795059,14194554183589346383,1297001336772033615,14039988885050611727,3110609421336232754,15225382177633293009,140388668812438834,17999128627303665695,18437694624191425988,3310175529074167680,6920637469956303535,10092010826099024352,4259948290738970848,16071952218046595551,10055266365490358017,16407709250704068155,2180278441628198833,4271351642436893499,6791964507471051579,5637326318316764779,4485833421915888411,17500808374219648571,1581376972]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w3,w4,w2,w15,w201,w21,w188],[w3,w406,w2,w17,w21,w181,w188],[w10,w3,w2,w17,w21,w181,w188],[w88,w3,w4,w2,w15,w181,w188],[w284,w2,w15,w17,w21,w188],[w88,w4,w2,w15,w181,w188],[w4,w2,w15,w17,w21,w578],[w169,w3,w406,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 429 [7184995188752251899,8874199587802742075,3311936260884344310,15448990931828025295,17830516319652819813,1991077718074762881,11817973104770086566,16081790974340737310,1124661551973855712,12818083398401591743,13236777750196124403,13289115962167062961,13092445363048989153,13759306033957811633,13471074884664361393,3315303473793950433,11236755645863599887,8355219387059748608,1953256277710429243,15628201845261926159,2544294279584181799,17448002945330062639,2248690094678162337,4296983460573848060,13343791772639383531,12333875840733122794,4128862315949406,18424754035468251259,2247211534401909409,12403586148941822666,3035400920111211106,5702615116875246623,2578907973136688067,12397886141337575228,3816427545774705183,12442497966158913452,14564470974174962166,1948400170226721274,1991066719060885946,2306090063149900218,10232791909865539040,7793138440421440764,11212724655282579138,12950021230726691689,13447764603864646065,16892662079774399329,10444377912894692865,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w10,w169,w3,w2,w17,w21,w188],[w88,w169,w3,w4,w2,w15,w188],[w579,w3,w4,w2,w17,w21,w188],[w3,w406,w2,w408,w21,w188],[w3,w406,w2,w17,w21,w409,w188],[w579,w3,w406,w2,w17,w21,w188],[w88,w3,w406,w2,w21,w188],[w88,w10,w3,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 365 [3322508832887479131,6645970999883567542,14323728418625838140,1986353181236272006,1097818527509130754,12943893323440667497,2682803309002502371,2577122087394485806,11940839172852883298,13383490509638055354,15802089171121189065,14649008626075425659,12560273999314766795,13527437498367327147,12370098131934362396,10047789939421210550,11594711749833766670,16408634600226808862,5048178936990722992,7943130582855924574,2196349509422003124,12657834771261928932,8915903582520741375,16912911484172890847,18084689856649886449,18084972544806333339,12950016889387163259,9732806538782552295,13382933830216215660,13525349714634192537,17359823691116735627,1061556193182005988,13123115187693140918,13178924387097357162,12818456456566876087,16446620151144036279,18103096404144677811,6637860678519787067,5637252444344564828,13323533238667751908,2180801883579097571,2081150438203]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w88,w3,w4,w2,w170,w21,w188],[w3,w299,w4,w2,w15,w21,w188],[w299,w4,w2,w15,w21,w188],[w4,w2,w411,w17,w181,w188],[w412,w3,w4,w2,w411,w21,w188],[w88,w3,w4,w2,w411,w21,w188],[w88,w3,w4,w2,w411,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 392 [15797235927771710454,283796300154854220,12439495965346845619,8893337383059343020,16408367418364487019,8206252399896968002,2749449630351042343,9057441227132052063,13097074313745643483,7130939228602746311,4567479836396946423,3476200715307655856,17473323879843896946,16668651415645880349,4334203626735415073,17503001854932165570,1170362020158994274,5977637004927882829,1991077375754237517,12257507778785681850,6853258291992984159,6935104579306134442,13852633607019040527,16345516768327954682,3906325168042032624,15937634758480781277,17447909163551380210,1025497157435809853,1019826938241032770,13098636231998193139,2178462075504698823,4463671843172857331,5538104671267922528,3851205648808889403,12988630527713105703,6031785679547512503,1459533771466542651,4277899593630228964,2442142096538946638,1020733066549541694,4259914736964681285,130055124767]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w412,w3,w4,w2,w411,w188],[w11,w284,w2,w17,w21,w188],[w88,w11,w4,w2,w181,w188],[w580,w3,w4,w2,w21,w188],[w11,w299,w4,w2,w21,w188],[w4,w2,w176,w21,w181,w188,w191],[w3,w284,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 287 [4964011198442762722,17429544339857531940,16293525640452395069,2182244378997366337,12805909269236559531,18041325665455815335,576086513450434621,1510362095929961261,2269292081042363635,12402389778117816874,7694026356954446879,9058950480487462191,13025450153765646018,16293585717857403619,5652549825395629635,2818726593797678907,16316609576799522343,16671800147377794754,7161259294663859745,13410453319018548899,122083899992920305,5832250511855580431,16118451185898488941,4464491992674888707,1346946760936067040,1432127355382730539,17358296878882256368,1103652462620209693,5832690356047551765,4502204394792983825,11652987601142090267,1981651980449063354,2162241155679288234,14024396951461243]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w413,w3,w2,w176,w21,w188],[w3,w4,w54,w176,w181,w188],[w561,w3,w4,w176,w21,w188],[w3,w4,w2,w176,w21,w181,w188,w189],[w3,w4,w2,w176,w21,w181,w189],[w356,w3,w4,w2,w176,w21,w181,w188],[w356,w3,w4,w2,w176,w21,w181],[w3,w4,w2,w201,w176,w181,w188],[w3,w4,w2,w201,w181,w188],[w3,w4,w2,w414,w176,w21,w181,w188],[w415,w3,w4,w2,w176,w21,w181,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 376 [1949613467623554667,15485821802231619390,3658582892986099889,17294332773632181021,16207749180190400573,2216318375136711123,8278662498982417181,4828704203413134907,16437014664610693182,16098086207559507297,11257715435857382147,7575581385669177725,15861132396439213023,1010510585827375931,705007453234382342,8337968034475128590,4268021135051627633,4464089435961810844,865781162129305937,2159220770406336688,13938990466207782562,1855936715445771273,1010501823720775836,1613334557439340683,6704488420793648919,14042973698409849058,3920332716933238787,3664625377977692386,4463580003209949915,6712002254646469265,3315739293722169843,2576688061091018015,2576654080944493116,3683132357633465660,16320413894954655101,15786206712093865424,13213345887773596977,4464694207754288624,3594222092708606161,2585025598117371724,12769350640594992624,2259816358297646274,16209057453220156540,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w229,w3,w4,w2,w176,w181,w188],[w264,w3,w4,w2,w176,w21,w188],[w3,w4,w2,w176,w21,w188,w202],[w220,w3,w4,w2,w176,w21,w188],[w169,w4,w2,w176,w21,w188,w191],[w169,w3,w4,w54,w176,w21,w188],[w169,w3,w4,w54,w176,w188],[w52,w169,w3,w4,w176,w21,w188],[w169,w3,w4,w2,w201,w176,w188],[w169,w3,w4,w2,w201,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 459 [16095122900726276278,7555389666909811491,2129483671829727174,1613446744888912940,10163229753316544797,4285094466348431005,3533930503933204283,11357511996937481715,17931607550001487245,1432110535739514769,15121983497797975543,15052047254231649841,3509160848510935289,8338245606132378491,17524952966541598523,4445575182346576445,13318892393312498651,13026445573790021303,13271537262965083581,4464165220279295389,3387903882905151090,795750317863938834,15695908066552683825,4465358471254643001,2584993333302390930,16302464556670795259,3670490733241823791,3737727235062357981,12682993118069257009,3979839804111521976,445298237478944631,233633180828048688,7160501526073308000,8139697460497679203,8141347274844495715,7430666697841041152,3521874779226990367,8590399939636071171,7190047327975112763,3891174003803238448,14821542525071012831,4448908661213937076,16288214779718542303,6701389413994348016,15408278733582654754,8626018122793639205,1021681263965976419,3414810634341802795,4464508905706431283,3692374879299707842,244146712436749875]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w169,w3,w4,w2,w201,w188],[w419,w169,w3,w4,w2,w176,w188],[w169,w3,w4,w2,w414,w176,w21,w188],[w415,w169,w3,w4,w2,w176,w21,w188],[w169,w3,w4,w2,w176,w188,w198],[w229,w169,w3,w4,w2,w176,w188],[w3,w4,w54,w176,w21,w188,w191],[w52,w3,w4,w176,w21,w188,w191],[w3,w4,w2,w176,w21,w191,w189],[w356,w3,w4,w2,w176,w21,w191],[w3,w4,w2,w201,w176,w21,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 447 [3906349050476229075,5926160290598990685,16072824935800782326,6980400348311989890,15149534235671732014,4333520830037185010,17714458144479650754,6729290394290419232,765808796716446687,15794743352548851763,7362861881987841458,3392938813630276428,8210178788957221043,3103741865168428387,16077305153356422411,4464711133806064177,1014173257244402579,3593738310552252643,13623680029625137,16084000461040074227,6967365539251567155,10188045974476857526,10165522754756167212,7552872885766886111,11546654464425614854,16159076257859100416,19293167859797568,11813195651735291655,3950569451545392055,4878589459641401398,4907003841635082221,4631004703995793389,3737859085169714413,5132823433707732478,3906331983109963252,16069150045272026628,12973537965903776515,194862644890452032,15551232653099511924,4910117613483422646,4846963442641723638,1202869778250774283,3104135321437801230,77093554882887153,10018450961318282207,7052966308307253056,797341788689539551,1347207395438224369,6713552294601907549,7049896895432219406]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w3,w4,w2,w201,w21,w188,w191],[w419,w3,w4,w2,w176,w21,w188,w191],[w230,w3,w4,w2,w21,w188,w191],[w3,w4,w2,w414,w176,w21,w191],[w415,w3,w4,w2,w176,w21,w191],[w3,w4,w2,w176,w228,w21,w191],[w229,w3,w4,w2,w176,w21,w191],[w3,w4,w2,w176,w240,w21,w188,w191],[w3,w4,w2,w176,w240,w21,w188],[w193,w3,w4,w2,w176,w21,w188,w191],[w420,w4,w2,w176,w21,w188,w191],[w197,w4,w2,w176,w21,w188,w191],[w226,w4,w2,w176,w21,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 511 [2967297246526043423,4545573953287495533,17662926415992266526,4464509042622193488,2256851155544170434,17710323928949383861,8536528968057074493,16095271267079467702,10681968835742791491,7050964893960108559,12758893609650878991,17747581251387256896,13131163764359683920,12879646989962128162,2670403417132638909,2441709846323704367,16083444355066190971,14140725263533437622,1228108595999749686,17505559861416472843,14250000144159339069,16459887056474992965,3124690980640467728,17599488055215591899,4808167720535919403,13888465392490631444,89493726141099556,5027638629074419186,13670063922345400020,4912349694580887325,15056957469382216465,5490977648428228833,1788258374017790222,4947779844612075747,17343565381567077725,17372869823272619403,4890703394416062326,4464830706783370736,4890825898632404884,17368994796369338620,3508815319074279741,15245493777190682127,16632058821474323309,8554506917480707824,15807031460128601915,1204397276245201382,5833868776592916657,12879748743543534559,1426018901479670946,1020920993639639851,12688115626909354523,12921917145241435634,3110609842414727862,1304673568422904859,1953185791751564075,4463561747649928747,17357635285670370373,13167469140042802493,3143587369537680054,11360922271904543275,600068870014414351,7142130366603702954,17296729536269115306,122079560683664701]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w4,w2,w176,w21,w73,w188,w191],[w484,w4,w2,w176,w21,w188,w191],[w87,w4,w2,w176,w21,w188,w191],[w253,w4,w2,w176,w21,w188,w191],[w388,w4,w2,w176,w21,w188,w191],[w4,w54,w176,w21,w188,w191],[w52,w4,w176,w21,w188,w191],[w4,w2,w176,w21,w191,w189],[w356,w4,w2,w176,w21,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 414 [12704920363829890843,1088776278436955857,1957875332861379525,13432948220014304043,4463543994023068353,16211218895029395413,12280482815260888603,1275010536469827115,16116652510938200538,364515657277743203,4819333972031066352,1952903333654764292,13389677856703778717,2169393736920219121,2025254504940811535,4343226999192642527,16869106705784072974,4465971015718667328,11676174786969514326,1993354909518806522,16318298408884780528,1027913346391096818,4331070935805644827,7196500764027560159,1953186344180845337,16265262090473955132,16076756270135232976,16132165129753316195,126131773488872547,2018105489623203868,15278142610739039680,15437759971825904902,15982649268286287324,1100069414276918598,17658585817708371445,5104799451513307677,4989415364691746654,3908549497759355871,7196748890538635748,5834079563402329594,4788416149865095021,14083845986954003380,2181665185026080719,2018105334559847088,15196391182207697344,3118529401547988550,7872539829549738877,12890675397147743204,1347386928785306688,2018105343843647550,6286447535088992704,4467517829714877995,103]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w4,w2,w201,w176,w21,w188,w191],[w4,w2,w201,w21,w188,w191],[w419,w4,w2,w176,w21,w188,w191],[w230,w4,w2,w21,w188,w191],[w4,w2,w414,w176,w21,w191],[w415,w4,w2,w176,w21,w191],[w4,w2,w176,w240,w21,w188,w191],[w193,w4,w2,w176,w21,w188,w191],[w429,w4,w54,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 410 [17488236376328217018,7866428922362090813,3121261413308555117,4463381961946345742,4464723872879160183,3110677816634190727,2502329726868307519,17974956199190732653,16124925141013473085,3118247914733894483,11598849175476828687,17787001284369185295,2264609112939523457,5133531963021803000,7890859418762292077,17490309286774093855,1103648804212510435,11598193901213757674,11651298281651506958,13046766521557471472,1086126934152963058,13246510843954065685,593900172504420594,14023694547794702891,13987665029957303331,16099766605472087075,15979020752757371251,5699373437537410502,1289193544272041213,13996103883629144894,2899738996903132195,1346881834388963809,17547113893407666750,16442126878853959648,1237094815562076849,3113462830003929611,3115404359373144606,16090733019790584644,9745212026246906483,1084825121339682347,16076621118839577054,18330740375387437155,3593624286780012349,9502340393316114202,799909955593298163,18003663500170293515,12470415644159745360,364525784608152347,4562411273042857837,1085561787096359934,17658550633500718837,18343406916794715984,17619171706005350669,5834934317403398112,64314847010295709,16437580089234845022,3699775197822586369,2158144361819320284,1090]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w429,w52,w4,w176,w21,w188],[w429,w4,w2,w176,w21,w189],[w429,w356,w4,w2,w176,w21],[w429,w4,w2,w201,w176,w21,w188],[w429,w4,w2,w201,w21,w188],[w429,w419,w4,w2,w176,w21,w188],[w429,w230,w4,w2,w21,w188],[w370,w3,w4,w2,w176,w21,w188],[w279,w3,w4,w54,w176,w21,w188],[w279,w3,w4,w2,w201,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 381 [17096511912790589924,2018105334562031844,14066575482038403520,208324502012575227,3099008719675850977,1014123741027950635,16145430932872833917,16232627950906842689,3125007622276324933,3102455341484411678,4629738567824548282,13247286280534567773,3110600526313433906,6712565204706058931,16509970086516317473,4333520830014350320,15407573246681031618,3856171528915113943,13267460652642727891,11597660930663576290,1018572250498673422,13761696404453931,1347334037505700531,16297159133145824563,2585828283197891257,789027891590343518,822136411606451167,3131043766583651195,1228094062618991579,7111516166434133645,5102649926374425567,5350125979572831371,4901112681484011075,5603846382788281408,14032723110130254815,9502361510462599861,3110612071213290171,17662855140681989622,9502351889663732561,3110682351789507065,237760577045471]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w229,w279,w3,w4,w2,w176,w21],[w3,w4,w2,w156,w201,w21,w188],[w157,w3,w4,w2,w201,w21,w188],[w52,w3,w420,w4,w176,w21,w188],[w3,w420,w4,w2,w201,w21,w188],[w415,w3,w420,w4,w2,w21,w188],[w3,w420,w4,w2,w176,w21,w188,w198],[w229,w3,w420,w4,w2,w176,w21,w188],[w52,w197,w3,w4,w176,w21,w188],[w197,w3,w4,w2,w201,w21,w188],[w197,w3,w4,w2,w414,w21,w188],[w197,w3,w4,w2,w176,w21,w188,w198],[w229,w197,w3,w4,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 464 [16225109656442964755,4463314832392124624,9502533907165340840,4349452648844538557,13219129367742659387,8626465848575135351,14609601006166588086,13814161518158532533,13218763266781738866,8920641080094653303,13197713132862843852,14733380437702484915,2237856251344878459,8635384830282709864,4465190388676377351,14180723347481391125,15526120959907886092,14251570118955384311,4463672746885629877,6659551844886229541,8889115534284258155,8587092750306663547,15053101964663151723,10655337537658011063,12784359706506903025,15524665370386459414,3109653908754903733,13221932656229569503,13237706243478066631,14251559415139499378,4465274948033099698,6736079219947429145,18411805313133325531,18125734215016982845,10049505163933181821,13814994990653814967,16102815943243856719,9046600384796279891,6649914441156491223,13097004122836262011,14391171003670970599,13097230535647881141,13218721580829816503,8610053961529406919,4464637192318999515,8875323245383586153,6633287110513929003,17488158137258830715,8875235281489061181,17489495486749178667,4463831905911404861,3657689892145322889,7744832549459557227,4464637193699431391,15810866686834990489,4464355718273877597,105]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w4,w281,w2,w176,w21,w188],[w3,w4,w2,w176,w21,w188,w314],[w3,w226,w2,w176,w21,w188,w259],[w52,w3,w226,w4,w176,w21,w188],[w3,w226,w4,w2,w201,w21,w188],[w430,w4,w2,w176,w21,w188],[w581,w3,w4,w176,w21,w188],[w3,w4,w2,w421,w21,w188],[w229,w3,w4,w2,w176,w73,w188],[w582,w3,w4,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 378 [16126962588737744507,8884611536373922451,12542430520655105038,16193042048538802958,14336750349530822579,15711838481594107638,12767277923888259321,4283968884832071703,7905996242667082719,17848248797829469878,1953272972772616509,13310589573000475103,17921713738385633970,13236259485354031421,8338198567914485431,52140975460158214,11906936910086463725,10655315201709535712,10655388090731529229,17848463933286888975,12861008752864839997,8626560102749578934,14390634399047056379,8933782097013633717,12728262693320374198,12819133627098689463,13024945261434548712,10016285307254666721,6799341819446107502,16407486720793236268,12819128980943551354,6673889612947108067,16767436565157665821,13165366098729690801,7956468679116190689,2200885203522448157,2187864842392361820,13236970175310451500,3205573594008141303,3182947890012692268,17492762036202122342,795759519730510397,7740298793049627931,1571120433451449201,12806497577414523771,15616427252146155985,210369]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w3,w4,w583,w176,w21,w188],[w3,w4,w2,w423,w21,w188],[w3,w4,w2,w176,w21,w188,w495],[w3,w4,w2,w176,w21,w495],[w3,w4,w2,w176,w21,w584],[w3,w4,w2,w176,w21,w188,w282],[w319,w87,w3,w2,w176,w21,w188],[w52,w87,w3,w4,w176,w21,w188],[w87,w3,w4,w2,w201,w21,w188],[w87,w3,w4,w2,w176,w188,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 374 [4749694774398389115,8902344927424166718,3331289637707287419,8871382348205188023,8897739169526572062,17671550899526007628,3316311451696083178,13668679671086309405,15126038238976922087,16697671353237168377,16149065466930246096,13669524044946815857,13164420915619028407,8889727133847299047,12683174497484800766,12906526901898696627,4891224346621526503,3333192720261720862,12813498371227590208,1125085630089269730,13164497463000805822,10036902857974835990,16556819784267970443,6691043768839041729,8893319638679250651,16077423559023754091,7740310532745017251,7740299606347164555,13304723512730790939,8338198637154531512,1047940897832482443,5238992445794667639,13962113079208479516,7838695331946686652,4349458941089588191,13098540074449355356,6654699511952686525,16085798401120943147,6664032003790455907,17730333745840767867,3216403690382142013,2241996641767539763,7473638656266265294,460143222899986902]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w229,w87,w3,w4,w2,w176,w188],[w4,w433,w2,w176,w21,w188],[w3,w4,w2,w176,w585,w188],[w434,w3,w4,w2,w176,w21,w188],[w434,w3,w4,w2,w176,w188],[w3,w586,w4,w2,w201,w21,w188],[w52,w3,w4,w176,w21,w188,w259],[w3,w4,w2,w201,w21,w188,w259],[w3,w4,w2,w176,w228,w21,w259],[w229,w3,w4,w2,w176,w21,w259],[w3,w4,w2,w176,w526,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 408 [3199726616745547697,15088772221424265503,2180278454470847597,13915634532779499051,797331824547991060,3102439257059372609,2196452674184651743,12818438686065431012,16429945208401539554,1288787961850183953,8893320065394019166,16225303816905667511,292191812139953829,16338113728022134336,3106993256310382098,5107396720823755038,1445970223661198110,17488245078260591438,8624924010726107985,6713699629125807099,11808265267615836971,9367400237744960188,4270455095975747115,12810692206616758452,16468331830383082696,10051133614007664112,13117646462026380359,14105577248097843384,14754854257353859315,13237698489786496453,14765682484064729010,17811502518387460044,1962996795388484978,6655310962729286159,17492510586377320371,1217374812894638514,3177130188214624043,3405983424353106739,17849931169967207159,15067108624056262518,17600265118321341514,13217840017519356733,12732718343504574134,12784342620149231793,13153672504850213654,7736178887523420344,121011101479275]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w3,w4,w2,w283,w21,w188],[w3,w4,w2,w176,w322,w21,w188],[w319,w52,w3,w4,w176,w21,w188],[w319,w3,w4,w2,w201,w21,w188],[w437,w4,w2,w176,w21,w188],[w3,w4,w438,w176,w21,w188],[w3,w587,w4,w2,w21,w188],[w3,w440,w4,w2,w176,w21,w188],[w441,w3,w4,w2,w201,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 390 [8897739165231905659,18060193075572734796,1020912934813674208,12747353772093562491,194978455014795186,2196449564979899150,16212412386667887403,12262362852340775467,4283969012106991281,8924827408251158624,7740298971957656539,306772794790339265,6931122556178009712,12746317518435640459,4464273070881632271,3110623615155239787,17848855469644824503,13093054134292810557,16289936729370426167,13381285189043527920,3133233392967874487,1126166756225966075,5489347815480092346,11415236033081581083,16231274205305258977,12817559187378533040,12745501659697458706,16239535083931701729,3106940462686200753,1246527404344325087,16221432724603711820,13597457076245882547,10034549240398483938,1232591133798699492,4285046533227879195,15837820627230897076,1636693294280596267,13669514908971976881,12339286571612181170,14030784505224244011,3110710994930449916,16095068110922315567,17738318961733450931,3115431086669945661,16338153587088259870,198074679710937841]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w229,w441,w3,w4,w2,w176,w21],[w3,w4,w54,w201,w21,w188],[w3,w4,w54,w176,w228,w21,w188],[w229,w3,w4,w54,w176,w21,w188],[w559,w3,w4,w2,w176,w21,w188],[w3,w4,w2,w588,w21,w188],[w3,w443,w4,w2,w176,w21,w188],[w52,w3,w4,w2,w201,w21,w188],[w52,w3,w443,w4,w176,w21,w188],[w52,w3,w4,w347,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 430 [3110655264765821919,16231385308968644833,13813629803272659249,17425340101575888818,3737762416247399331,4464147217350123315,18144153107075161944,18144153856585300940,2035053560857880524,4340896221178379766,16088199131659357635,5490977981956621763,4286801565651602206,5065923399378066500,28925810241033268,4929038556534442891,16128302817806149171,7051093161512137761,7188834751781055917,13165912543106184006,13025751185958875319,1204555347193082813,266908860939239748,18144102378321944123,3802080099389649383,14770624781811442718,4282485523181456635,12950070883019240679,7744859164076871171,13024605713835522923,91223228658535869,4269944266839797819,6663962392546516861,3102555447084940124,9023871645205096479,7479577890070036982,2123279415221741415,9023810333805962166,4295310278728613947,8336316339451239483,14114137326196323255,12950298334326928455,2056891507180876232,12949049267775070091,10049725688269290691,5533168980254460087,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w52,w3,w348,w4,w176,w21,w188],[w52,w3,w4,w589,w176,w21,w188],[w52,w3,w4,w201,w176,w21,w188],[w52,w3,w4,w201,w21,w188],[w230,w52,w3,w4,w21,w188],[w415,w52,w3,w4,w176,w21,w188],[w52,w3,w4,w176,w188,w198],[w229,w52,w3,w4,w176,w21,w188],[w229,w52,w3,w4,w176,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 410 [12746234452426077104,4878440597021045695,4467482931430142900,5459452640465827756,18143945118125633566,16662043167301532996,9046333829659419570,8378744117511746487,15941339362460399134,12721270228472784855,4676773588271331288,8633654711031808991,14114109054781609853,9364723561329319785,5273138960199287286,17524019844128946131,3491380303232189245,16135339693913310175,18060524547470684099,8655754922838712193,2105012769626387982,8449279835236023798,3807727373380951358,8931993655763062011,13564768190507343693,1674775234704817203,13605303785021259251,15234780049333604287,16445813485320003425,4650963890480038832,15496394729909007207,15333762584821358407,15266995839068697719,17510890298333658692,18339747428445739309,3589901312494567207,2097908678196609491,13219104856458034995,6956806883228507907,17426149095297533559,2097939533864498721,16581477531513404918,5124605805658455537,18168083601212570695,14338490611064624095,3310742769491891311,4463881321071124243,10655348459759133716,5377487664196]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w468,w3,w4,w2,w176,w21,w188],[w3,w4,w2,w201,w21,w188,w189],[w3,w4,w2,w261,w21,w188],[w3,w4,w2,w176,w21,w189,w198],[w3,w4,w2,w176,w184,w21,w188],[w3,w416,w4,w2,w176,w21,w188],[w416,w4,w2,w176,w21,w188],[w3,w448,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 430 [1228211024683547451,15842321927269792523,12974430771668573260,12683327339019494320,1258304043257155811,15552182817012569725,6664145251906430503,3130759198895660155,6731144076510193271,15267064158277729734,13604476961201262187,4272855271299331967,4929684657745447995,18119021332313293791,18144153853669101004,6805985157389763788,6723202708176889659,15266996296982191949,473473832157388365,2158494152405224975,1244729938214061714,16097619080105394935,17745551689903926227,5752186642557795808,4270458337724690708,18284865034229857244,1432105150021574205,8879933044107239267,14401450922123950955,4269944325895451005,13104834810363010318,9061589053533437389,77774864974746638,6935893002415913758,13237969054767055073,14181199385684325296,4797172199547705,3103745201818123067,1495509790045093985,16242729180852931598,2173864484168274096,13173842213137547712,17488006471906038243,3319911455757381181,1288505449325993579,1635335935352519486,16229584503705382459,423653011026211504]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w3,w449,w2,w176,w21,w188],[w3,w4,w362,w2,w176,w21,w188],[w356,w3,w4,w2,w201,w21,w188],[w356,w3,w4,w2,w176,w21,w198],[w3,w4,w2,w201,w176,w21,w188,w203],[w3,w4,w2,w176,w21,w188,w203],[w459,w3,w4,w2,w176,w21,w188],[w3,w4,w2,w201,w414,w21,w188],[w415,w3,w4,w2,w201,w21,w188],[w3,w4,w2,w201,w176,w188,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 439 [1233600236681371259,3349321510605762074,2178338021712169745,3120499704406817553,1588466913702699294,12745543453351427569,8602347403006686903,1014081488556592699,17738287031621398038,3110599076663225917,13051188396043788157,8875235036991177394,13101734563698500575,7943775983018783410,6286447526270538103,2194017622227168043,1347341427866821302,16073664766151431214,10249612906042780193,8660268601444075052,3134010518193551163,1348594407181508366,12959968146006332081,17875876724388604781,16073541731612316477,14030603684513230995,8338180985537397494,2152988777063243579,15788976165166459867,13236278061981618865,16336199872757085878,16334808541696275920,16603693391820273104,3103309313355403952,15183075988923689821,13097230527296090341,13466852688618470898,8927224262665876930,6709566699013111086,15217147873052011307,18283977749085467313,2369666239861349949,14030879658089821471,3103845121169191605,2143063485413272413,3110728667763893713,13670624885189933947,16081226436449099037,3149174960676843763,4463844318953544974,9436243620654689049,3591672566305991467,17167143310547036971,13668938001493724715,6785430444850]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w229,w3,w4,w2,w201,w176,w188],[w3,w426,w4,w2,w201,w21,w188],[w3,w4,w2,w201,w427,w21,w188],[w195,w3,w4,w2,w201,w21,w188],[w278,w3,w4,w2,w201,w21,w188],[w3,w4,w2,w201,w590,w21,w188],[w591,w3,w4,w2,w201,w21,w188],[w3,w4,w2,w458,w201,w21,w188],[w3,w4,w2,w201,w21,w188,w203],[w459,w3,w4,w2,w201,w21,w188],[w265,w3,w4,w2,w201,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 484 [12877498797581857759,13677734118035403453,4464804519953579506,3126701642220251945,12818002289321797163,2861227752035416871,13814646150888939294,16081048446732893047,13238249567699842035,15344854076826303162,2789616871653981685,1005925345981177692,14250456244945697871,6655300889361110972,8486853713884459999,17023040097955568844,15815336612850310779,10321672792887483435,8626559853268693983,13237712860348906491,13238251044099044029,12877829772880343794,17760982236117723071,13818134353712741234,14933363723874465719,6655235872114209759,17572811749662772423,4464126913890399694,17572867055436905671,16081331154365508810,9016472957710200819,8889115884056838646,3347977024102786908,2375134075093216364,6663961673913081643,6737933372017703772,9364626105416768811,8506866315863811933,17489116409269503687,1035002367121207896,13236084661393563179,13199871477128646130,3130766040350504562,4464803759744539741,17489181782348540878,18004900787031584845,3030818053536325949,16091148160149171775,17782117640257911795,13147826320398294077,1108134778885231282,11597854534641782634,15158374363741018909,6730483804747277781,11339470254118199991,1041159333872602717,3124756031904050284,17488240848022774006,14030154448030810083,4746560303959356085,15842303578379304382,8304069350706457387,14114242595394431787,6981342289729061362,100982571]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w3,w4,w2,w201,w228,w21,w188],[w3,w4,w2,w201,w188,w198],[w229,w3,w4,w2,w201,w21,w188],[w229,w3,w4,w2,w201,w188],[w3,w4,w592,w176,w21,w188],[w3,w4,w2,w176,w21,w188,w593],[w229,w419,w3,w4,w2,w176,w188],[w229,w230,w3,w4,w2,w21,w188],[w3,w2,w176,w451,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 399 [9245312477936167697,9529042991727112882,12804823543390674475,15807031246584510066,12984404815683922731,3311037615220404914,9436028526981411619,11597527377587147219,17524019839898696207,9437327662229983309,18227157923211375583,2101950646955278141,9365287660378070323,17489781642728316715,12813254625879621181,351176291815280114,17446174327393346229,7456655160314863693,1239349903991987574,18018783627977159126,4464788092796264352,16590203255971372843,15216368101594316273,351193144847184337,15009923836145819500,13669196399393132022,3743391649505534418,16096444949489816287,16114146310419846193,16081123861061499459,17572872089300434307,13407111580015869433,1093014755136446050,18113563406119226874,16389644809414626508,13605288605512318529,2121727278464257231,16210175981925582311,12877813408225496619,8338180575952615095,3115843045013239355,5616748167889100209,7117395138522756848,8940000531212296420,12879644997200371499,14251555671573999026,3112746792812115893,3110653763592617003,17738568613444318749,12910462500862307298,16263033376777061042,16468328921493159441,13394795093016911377,1654895645954530]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w452,w3,w2,w176,w21,w188],[w3,w4,w176,w262,w21,w188],[w267,w3,w4,w2,w176,w21,w188],[w3,w4,w2,w414,w176,w21,w198],[w415,w3,w4,w2,w176,w21,w198],[w3,w4,w2,w176,w21,w365,w188],[w4,w2,w176,w21,w365,w188],[w185,w3,w4,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 380 [1362254099019734651,1290859713198430129,1445970216902386081,9084291215697849102,13971204953672043771,15293644989042605561,10655286310025575921,13915225358513333175,8927224276981321244,12760069088979915038,16222333038324945379,13165912530267533488,12877607400172648295,16243834125046100669,4465003736738938288,17738703931463229924,4464803440725606770,4464159461865106382,1503940857931489026,6641732587145572627,9436238665163412572,6980908253249204708,3165535748747111265,2139981395422142251,15807883963672040113,4463669621661838299,6641732278177107859,16086081563429651548,17489691835071919315,16209214481935367741,17492769367256718299,15056957838769559853,14114117935030812182,13187910886837434180,1204162516180907202,14275895277751307022,1503969596996473074,16455095251923505863,3134591045394841877,5833901033978642718,12912113773046780150,5491923397199181495,12758896540084591436,8014879974151827632,16135621144762970938,3715555399177205987,56424293143775]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w349,w3,w4,w176,w21,w188],[w3,w4,w2,w199,w176,w21,w188],[w3,w4,w2,w199,w21,w188],[w229,w3,w245,w4,w2,w176,w21,w188],[w3,w245,w4,w2,w176,w21,w188],[w229,w3,w4,w445,w2,w176,w21,w188],[w229,w3,w446,w4,w2,w176,w21,w188],[w3,w4,w2,w594,w176,w21,w188],[w3,w376,w4,w2,w176,w21,w188],[w376,w4,w2,w176,w21,w188],[w3,w595,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 406 [17518504956560649787,4486116354096755457,7053872002050641277,3334864826765488925,6727581098069150731,3124771894293375787,3110682477555309867,2139969771961593693,3654070432253722033,4022685282103143979,2104109414113203069,4472040288112860979,15505750020081237519,8283018934172480245,9042486069869096747,15182153120916975453,12960055144871032791,3110683188356035250,1791886609791234515,16097747766982467347,16210258016491590706,8337209075903986573,797331409589754700,7337453873905318099,13857006527320112630,15543811280635626719,16087437822537059832,17857862220466272532,6997770039687106637,13888543659051056655,16334808541629300916,8283758771825981360,15255765014294017835,13668754023200481973,1021012936433064733,16481254833780757174,7740415753645657617,1219826016004061051,1202655762167057484,14056597738648441923,3320491161114959666,2180035860942152524,3333192779183234603,12813498371328304157,4748681736292798946,11415285927022485790,3106940466217501153,25251687197]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w3,w596,w2,w176,w21,w188],[w3,w4,w377,w176,w21,w188],[w3,w4,w2,w597,w21,w188],[w462,w4,w2,w17,w21,w188,w191],[w52,w462,w3,w4,w17,w21,w188],[w462,w3,w4,w2,w17,w228,w21,w188],[w229,w462,w3,w4,w2,w17,w21,w188],[w4,w2,w46,w21,w188,w191],[w52,w3,w4,w46,w21,w188],[w229,w3,w4,w2,w46,w21,w188],[w3,w4,w54,w17,w21,w188,w392]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 386 [4472613251106217595,16437595376768430564,12813498371328304130,16406647745397264866,3106985930706325009,4283736548712855070,16221450312112543502,5480337469435227191,3106995427085470737,2102690511393594654,15784601964301390308,1991350490753972193,1991067923956570955,12776131719528651690,11172035456119660288,6455254392314239417,6173215986133216171,16189185781684509867,16267541378201898482,15081992004269234864,1504004137086032715,14635497791471857854,10517677316717132731,1991078055832786143,13411204138033356331,7856202789342092193,63814360793883871,16131379173317333101,815419065518584100,16645798728197324814,2163239981498102996,2657102902363140839,126131584078048512,7049089885070802972,14389201526343214303,13669189361662932421,13318988052873405117,16077396266994286818,3117368310193938980,2055195581222138638,864809917244682464,4283968043887722696,22503898471]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w52,w3,w4,w17,w21,w188,w392],[w356,w3,w4,w2,w17,w21,w392],[w88,w3,w4,w2,w21,w188,w392],[w3,w4,w2,w17,w228,w21,w392],[w598,w4,w2,w17,w21,w188,w191],[w44,w4,w54,w17,w21,w188,w191],[w52,w44,w4,w17,w21,w188,w191],[w44,w4,w2,w17,w21,w191,w189],[w356,w44,w4,w2,w17,w21,w191],[w88,w44,w4,w2,w21,w188,w191],[w44,w4,w2,w17,w240,w21,w188,w191],[w44,w443,w4,w2,w17,w21,w188],[w88,w52,w44,w3,w4,w2,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 467 [17108219975240018944,5768777832375030495,11146411009668794456,7796379601624615339,14222902838232038396,2062842899387411542,14628772144092068512,13378789062525367520,8055163788829573276,11317023306532942193,2400792306991094562,16127320819074774962,16589980883880136176,15485959358594045520,12278584221191155901,7359594714563882187,11870570202287819723,13884793246991956106,15640437175906056135,16999919872552001515,612490308436799970,12720422579850997212,15046757115267776974,15765624588303948763,14998358322282843646,15843310238781333206,17355677592077844939,961376742461489741,3098492498903126495,13896153452842593133,13878968821898919945,12437854327479835657,702592651576937388,13618900851157491746,16986871478983184048,2170966103100107755,15145238383563952708,15286588283826335952,1101994659806534619,11171654560412360369,12734702735607071952,43925497046485696,12442437289555640492,15437045652516199782,14356177876535688807,13310599469476898778,8519468213345875775,1096129288769174599,2375193672152325618,1645175311]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w52,w44,w443,w4,w17,w21,w188],[w88,w52,w44,w3,w4,w188],[w229,w52,w44,w3,w4,w17,w188],[w599,w3,w4,w2,w17,w21,w188],[w3,w600,w4,w2,w17,w21,w188],[w44,w416,w4,w2,w17,w21,w188],[w44,w299,w4,w2,w21,w188],[w44,w4,w2,w17,w21,w365,w188],[w44,w245,w4,w2,w17,w21,w188],[w3,w284,w2,w17,w21,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 427 [12394078437844299931,14183200588634561692,11289404253238118857,5619021930022313062,4304380658281000018,4307146295110515830,12951345129719580348,5930668771860244323,7286251061277801526,10069199054319197686,3624830095404550323,13599810721092979651,13836161704075852739,16961154243063744134,2189831786453146652,17754545763774428757,9659777445836235341,17446906952731795960,8642530169370845047,13500485166884952843,15802089425646361356,11284784661791497116,991601480716828747,17296566992016251934,12734403717615116813,11172510776654781961,11212921679406435483,867788112347020699,7350046377839288348,700784794165667389,385801814148124203,11284905486551396363,6858461267684877824,6953525853509398055,13983509473736734543,7533982176316766151,7256634625821642283,6976275989936368294,7405824632595811083,12734680822996930172,1075074701464159568,940874106749493418,12261942701694499355,12324856847800187579,5827895079387144400,28423437]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w413,w3,w2,w17,w21,w188,w191],[w3,w4,w54,w17,w181,w188,w191],[w3,w4,w2,w17,w21,w181,w191,w189],[w356,w3,w4,w2,w17,w21,w181,w191],[w88,w3,w4,w2,w181,w188,w191],[w601,w3,w4,w2,w21,w188,w191],[w3,w4,w2,w17,w240,w181,w188,w191],[w3,w4,w2,w17,w240,w181,w188],[w370,w3,w4,w2,w17,w181,w188],[w279,w3,w284,w2,w17,w21,w188],[w413,w279,w3,w2,w17,w21,w188],[w279,w3,w4,w54,w17,w181,w188],[w88,w279,w3,w4,w2,w181,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 437 [1971202363941919515,279007789036870491,12807868873668878777,15116645036592255438,16201073718560170944,2440720107869375824,16142291744315162098,15339291117634653872,2157824413344284160,1012678765548899362,13668493034747089109,2797124930616426944,5461682498017557190,4464145551176770783,1811818690987998656,1019146934364845611,2463201961763529229,4671325986622728974,12435087240699265236,5824577142959817551,12876548979276524322,12741288979752399549,14390627752156537522,13030969201908569813,12759787509435949266,1109804091375423728,3674199002493117,2656856655234731277,12735824314854584538,17680778859354169534,13118559711329604397,13741272731583234286,16938578190661499022,773417007762328395,13741993958659795632,2011717750351372721,66158313426525163,13092445422590419691,2058636175890100913,13069084060499228956,14893898411843707326,7926597793044410817,16207142154192780523,126116942586972100,9001546669406159296,3327793088312774379,3365700452954099691,13898929985808576286,17200178601309155875,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w264,w279,w3,w4,w2,w17,w21],[w3,w4,w2,w17,w181,w188,w314],[w3,w226,w2,w17,w181,w188,w259],[w3,w284,w2,w17,w21,w188,w259],[w441,w3,w284,w2,w17,w21,w188],[w3,w284,w2,w17,w21,w188,w602],[w603,w3,w284,w2,w17,w21,w188],[w3,w284,w2,w17,w21,w188,w189],[w356,w3,w284,w2,w17,w21,w188],[w434,w3,w4,w2,w17,w181,w188],[w604,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 465 [9848445207731549131,13898051049090698027,10188037313921470142,9001546727681780844,15127848617133403004,385811067263126283,18239312602832178463,1955039085581769652,12806584369225211662,12858885363349855137,12374514206622162721,16266191630410611627,13021232214777706897,13204306355784692155,1998396819286127335,13482546800831553294,12820266155820915627,6132497645327987431,1949631665948834795,13527629912896957211,16999817470567771051,15130582815235292090,13527541883254979099,18068085182743428927,15128408897749953489,18080575622124516622,13455558018236863053,3349304471465097918,13741979654915324907,13743474130005179323,13743503627907742642,3290740165013584570,12682504947463400363,13455268574468774657,12887818616308480699,2232450602602770666,13814721177637216045,12370071877391665863,12339207583009800219,8897982204613475243,1130437230206512123,12388011329611426574,16999697693593545707,11553327482105629451,13455537127835101738,9995927435522861995,12838375718111938795,11869980864089601202,11172510776657927099,13022805779655953563,11554923119538577588,12588099902517733930,13741013437044694538,14]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w3,w4,w2,w17,w526,w181,w188],[w3,w4,w2,w17,w21,w605,w188],[w606,w4,w2,w17,w21,w181,w188],[w3,w4,w2,w371,w21,w181,w188],[w3,w4,w2,w17,w21,w607,w188],[w437,w4,w2,w17,w21,w181,w188],[w3,w4,w438,w17,w21,w181,w188],[w3,w4,w2,w608,w21,w181,w188],[w3,w440,w4,w2,w17,w181,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 458 [795759562947500828,6583086131934508571,2432450807254244123,14685018043369419762,1016472228018789147,12804228201705749791,6176073314672440257,12739873126488939355,5493393127660695753,5695746258083990747,3071538215539946747,1054523716794016490,17429129698305882811,5899434814770033949,5700179626238615083,16873475609320994043,12953173777619511906,14585818251573050283,5184897097349930499,17357702330467688452,12516307303692296007,2207269365585261818,12881115307906742795,12748101941293964196,17296550224193801998,3293483403760157409,3173819137936571355,1953185973376076588,12805336509644464562,18352416643700666805,1971199340019692109,10505185998596533006,4333284297454565528,12876849825770811708,5616251195194519985,3322315237232495379,12329478349837245419,12805346405206253547,11212196279888241093,3107115536361429995,13744618489546785457,1955039090323668660,1953414468047989550,13092445392375100027,13292499403641068577,15788971491806342030,13741818089248505266,12804242473881744574,12682635036137206721,13065419372640791310,12805336509494244289,2211579800994742734,78951361]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w3,w609,w4,w2,w17,w21,w188],[w264,w441,w3,w4,w2,w17,w21],[w88,w561,w3,w4,w188],[w468,w3,w4,w2,w17,w21,w181,w188],[w88,w3,w4,w2,w181,w188,w189],[w610,w3,w4,w2,w21,w181,w188],[w229,w3,w4,w2,w17,w181,w189],[w3,w4,w2,w17,w184,w181,w188],[w3,w4,w2,w17,w21,w463,w188],[w3,w416,w4,w2,w17,w21,w181,w188],[w3,w448,w2,w17,w21,w181,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 455 [2083789330703915867,6191300558569872155,13380406431390047067,14822688665591462334,13092158411234983347,12812373375522747732,13600515405158400462,10520044467867335867,14896989194863850719,8976226865900547766,4260101217443375886,5601437507695430942,6791968965392458940,13837791011098350220,13320586820673187841,2288382592164020732,16083753683705929516,7404469969703203636,5616609900159706335,4558192712745754403,12949009171755463671,1075143064264851955,12442412364049919148,13669477869889713122,3327895558436935411,13238533081853208102,4594230306914481096,1124626362099298551,10308722994948196799,1036087309617384395,17757078593400538143,14827660588547321794,16070565266760069373,16097566063561433875,7417692889438811940,1131242636811968426,12979351402516436735,16977617231015967161,2252347659546406255,13459782505762245060,2368645863304773868,14421898045349231038,13500590865247174093,15856120895397113691,11285154163434756876,13028285685258313707,13380398717502076109,15873971373597379264,14268551369184775692,12682629148422019929,14111100007135181257,12807871072741470641,7155655418616660414,13842687957768280923,13382898818168324545,16938570150402181566,16941164295791252145,326080613355]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w3,w449,w2,w17,w21,w181,w188],[w3,w4,w362,w2,w17,w181,w188],[w3,w4,w417,w2,w17,w21,w188],[w88,w356,w3,w4,w2,w181,w188],[w229,w356,w3,w4,w2,w17,w181],[w264,w356,w3,w4,w2,w17,w21],[w88,w3,w4,w2,w181,w188,w307],[w88,w3,w4,w2,w481,w181,w188],[w229,w3,w4,w2,w17,w418,w188],[w356,w3,w4,w2,w17,w21,w578],[w611,w3,w4,w2,w17,w21,w578]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 473 [16927815707858215082,13523097925766217408,2164726416441846714,12726024225596967403,12766331314776223758,16999764695083264802,16700776643383987019,3236939677095881568,5831794443423181803,13387441072230022837,11190121172122145006,16701058116887616491,13528456758403448496,12959046104903957429,13891844230344658622,14533310309173411252,16050460464143228592,14895601558801936051,14894018273478651575,6191114674917781731,16974715701797719787,13741524519862353678,16950989271828709043,13742187240420731772,13023493905952060110,8579579089513003420,4461918504337736881,16099361883689839595,10096558811157874451,12892413894816926754,4477638931829146110,10136614033777509516,1019375169800249228,13975283939668832908,3365000925176312034,18352770751414418462,13978815666742881217,16999894476103412715,2187428969511578453,14174148436699635558,5409363461751883719,63527351085960011,6191196194363657130,1059155685801767147,705827847793265483,11226080359426493675,16954868747052641259,14685008794674200587,914489478612787947,12682638802018139150,14671544077916310716,13324809666575461323,60300]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w3,w4,w2,w17,w21,w612,w188],[w3,w4,w2,w17,w21,w612],[w613,w3,w4,w2,w17,w21,w188],[w613,w3,w4,w2,w17,w21],[w169,w4,w281,w2,w17,w21,w188],[w169,w3,w4,w2,w17,w21,w188,w614],[w354,w3,w394,w2,w17,w21,w188],[w354,w3,w4,w2,w17,w21,w188,w202],[w354,w3,w209,w4,w2,w17,w21,w188],[w354,w169,w4,w2,w17,w21,w188,w191],[w354,w169,w3,w2,w17,w21,w188,w259],[w354,w169,w3,w4,w2,w17,w188,w198],[w220,w3,w4,w394,w2,w17,w21,w188],[w169,w4,w394,w2,w17,w21,w188,w191],[w169,w3,w226,w394,w2,w17,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 381 [836274516950834944,6609977736842961051,11172305642109649376,1007063259367054092,15802246314622508258,15877921639113743260,54254625142523564,18303211486639861772,17999110941549042708,12416033694310785549,6609889641045404828,13889272344776325979,699563950206727360,54055293120678924,16148815412323187726,1074968371343134387,700810982706593085,2227942521230262427,14897546655600503520,14677425505955363767,7039609692158124036,1054581894803775967,1220670871621481695,15470412149570280970,1102075461725022137,11653657042493313265,12805358585180905243,14073169262909963185,16264663981790076443,3414611426203094512,15830629595672949450,13825827515146303421,8911266569318059505,17370173691876023261,16078207872146923328,17704225166962064948,734570211098469197,4962740585777722050,11736174255551750195,6874354969439426773,5616899870580269820,7227699263108566868,12915228675503159819,16265422006640817585,1991071817680165792,1954810384545980938,541919]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w615,w169,w3,w4,w17,w21,w188],[w475,w169,w3,w4,w2,w21,w188],[w395,w169,w3,w4,w2,w17,w21,w188],[w229,w169,w3,w4,w394,w2,w17,w188],[w169,w320,w4,w2,w17,w21,w188],[w169,w3,w4,w2,w17,w21,w188,w616],[w355,w396,w3,w2,w17,w21,w188],[w355,w3,w4,w2,w17,w21,w188,w202],[w355,w169,w4,w2,w17,w21,w188,w191],[w319,w355,w169,w3,w2,w17,w21,w188],[w355,w169,w3,w4,w2,w17,w188,w198],[w232,w396,w3,w4,w2,w17,w21,w188],[w220,w396,w3,w4,w2,w17,w21,w188],[w169,w3,w4,w2,w478,w21,w188],[w169,w3,w4,w2,w17,w21,w188,w397],[w169,w396,w4,w2,w17,w21,w188,w191],[w229,w169,w396,w3,w4,w2,w17,w188],[w396,w4,w2,w17,w21,w188,w191],[w87,w396,w3,w2,w17,w21,w188],[w52,w396,w3,w4,w17,w21,w188],[w396,w3,w4,w2,w17,w228,w21,w188],[w229,w396,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 498 [1009302316997261723,4268059728370839987,4042855032261721180,13334906825299048556,7142212243188597169,1967007325696668379,13093573465493070363,13128751240577817719,13133867720832508338,13527348057659785441,7736009116721664180,14430904753132391260,2262658925362623425,7065964023541347022,12805077003190777565,13097529595989341621,12803929138613055921,1953173489354584496,812019084512992028,14105878885054815260,13532099404599357395,15941647614839164747,1953352010885211490,411439568172854187,12806764329568197802,16078695301268131313,17757594048044857924,1085643087215881122,3187656067543666932,12952838734751876319,18433802575874903547,5616555176588735565,15460061554612166468,14252691856026119673,13025033547523933635,11724614457083288365,11625162460368269902,2306720435647736842,15872056982675542515,16076666887793850297,16115394640647793058,6115622427529444676,800269254682944241,18290904601297103899,837918821475592749,16116730100049464075,7299754476726846548,13452728981616963810,13453859279752116154,17705263924960017339,12804952957736696819,15680295541892950842,12950868983624559282,9463658462881451642,384177062195800940,5616867224513653755,5457101943353715573,13740677834003663819,6115690155938593724,9784823]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w230,w3,w4,w2,w575,w21,w188],[w617,w169,w3,w4,w2,w21,w188],[w88,w169,w3,w4,w2,w575,w188],[w169,w3,w443,w4,w2,w17,w21,w188],[w169,w443,w4,w2,w17,w21,w188],[w169,w3,w618,w2,w17,w21,w188],[w169,w3,w619,w2,w17,w21,w188],[w230,w357,w3,w4,w2,w21,w188],[w88,w357,w169,w3,w4,w2,w188],[w230,w169,w299,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 466 [15226006180580225869,13776009020404741332,15225885686044064567,2374288875983085108,3728333693863551787,6655329740174647884,9378635840012907387,1020363430133139139,13030666110569242422,8138956919318919987,4268064666202361651,2676049481862168803,2374351114438140405,4254125664823877875,17296924295118928927,12919871902760805709,14099081915841001913,7692446870118906570,1040577443930701838,6115796355543116972,10499497881079540427,6646288559561612187,1983491248653810524,17014066751596508718,14267898125338024731,13521610444879192513,12949726463370443690,14323885787303323571,7983379174215838342,17429599086865940970,7130558158721627792,13555569128909362735,15219835452948595927,4385611811307596644,15136453176613918307,1084889454403767652,13029956978769034226,7112676924062649955,2262530373703831100,7842580005694087014,5751031242916344755,7065974050080935373,17736906299578392822,16523141148854895949,13668673630704204834,2832004917231994813,16082005406432228018,2478351032924422500,447630933657347598]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w169,w3,w299,w4,w2,w21,w188],[w169,w299,w4,w2,w21,w188],[w230,w169,w3,w4,w2,w201,w188],[w230,w169,w3,w4,w2,w21,w188,w301],[w230,w169,w3,w4,w2,w21,w301],[w230,w169,w3,w4,w2,w303,w21,w188],[w230,w169,w3,w4,w2,w303,w21],[w230,w3,w4,w2,w21,w188,w202],[w220,w230,w3,w4,w2,w21,w188],[w230,w169,w3,w4,w2,w21,w188,w191],[w230,w169,w4,w2,w21,w188,w191],[w429,w230,w169,w4,w2,w21,w188],[w230,w169,w279,w3,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 505 [6664003787599753763,17522136666208697180,16294289966931592781,14900091568109249072,7371815835794611758,12865726072188956899,7130995857452448813,2910696602274106915,3614352608096308722,4333521173695597602,17743095949072415778,7430714699550248817,5708250689011435343,16078516027629893575,5616590332040719444,16133668417640390598,5582130124212563812,5616747594810271565,1679264481338897927,5618757474421465314,8010557170295037909,2626969860104203106,3915684124796544223,2481013762055140902,8873840923706281462,3108175150336138332,8421487627712815727,6290955177275297318,3114043422359387158,16081060646114503523,1108514607038670964,2405602201165853170,3985107743231266290,13098094660463943522,13148063341984173431,4333133730267733538,16097679221103485154,3491661010062764660,7347469818858382303,16128781026392404755,12910468502018800756,5580934531718297031,15809564567629115955,15527105692560346614,7369663560058041556,7828064542363427807,17682503324379632886,16297228713629912913,16078679904263556592,5619687353971765620,8421491944545640263,14393359263915064360,5748649199712514605,3115734293241604925,5620057890190647851,16122250084422197239,17524496669017502084,16299187093201111117,2674911894597329456,5706819543305018430,16386432950326141629,7145895358298082800,9821772869966934827]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w230,w169,w3,w4,w54,w21,w188],[w230,w169,w3,w4,w54,w188],[w230,w52,w169,w3,w4,w21,w188],[w230,w169,w3,w4,w2,w188,w198],[w229,w230,w169,w3,w4,w2,w188],[w169,w3,w4,w2,w17,w21,w365,w188],[w169,w4,w2,w17,w21,w365,w188],[w169,w370,w3,w4,w2,w17,w188],[w232,w3,w4,w2,w17,w21,w202],[w484,w232,w169,w3,w4,w2,w17,w188],[w232,w169,w3,w4,w54,w17,w188],[w88,w232,w169,w3,w4,w2,w188],[w169,w4,w2,w17,w21,w202,w191],[w169,w3,w226,w4,w2,w17,w188,w202]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 472 [3692374894549809974,8518554077225497446,2098174731359607859,16588555362093031219,2265863733235824176,7426271292034534903,17807064836399621837,3887560181844923249,3967615417331168758,7160498416562458061,9574441104017149427,14800815678223306230,7160501265116223247,7444228337007194975,7162754537923755507,3745812695848531443,15124171864529057468,1406801159188401649,16093417518012785887,16404447351324670580,16072839863300207296,7071534473540402850,3127246584831746294,3703663301577351858,16624560799429386598,3110636227647422928,5616697782794321871,15441502477013397880,13170862852906356077,12877527912342151008,3797876648938092130,9574484213362484403,939857516540419693,12733000803357341197,3796922710255390398,2308834500084282547,4683134801622390098,3935474738388985485,7147409280550100790,17429924735634764558,5616241680485128525,7349905498680123320,17538856345685663328,12889101968203898768,2442799247282474593,9574387171708704294,3595600676197518844,6481636572923870899,16379018034464076511,8421495242936773683,10727501457689353788,13622883736846675763,2465321532429492019,5616886695737749731,1948705918188123001,11738]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w169,w3,w4,w54,w17,w188,w202],[w88,w169,w3,w4,w2,w188,w202],[w620,w169,w3,w4,w2,w21,w188],[w229,w169,w3,w4,w2,w17,w202],[w279,w3,w4,w2,w17,w21,w202],[w3,w226,w4,w2,w17,w21,w188,w202],[w87,w3,w4,w2,w17,w21,w188,w202],[w3,w4,w54,w17,w21,w188,w202],[w52,w3,w4,w17,w21,w188,w202],[w356,w3,w4,w2,w17,w21,w202],[w88,w3,w4,w2,w21,w188,w202],[w3,w4,w2,w17,w228,w21,w202],[w169,w3,w245,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 476 [10727570149556547811,17501842807387524664,17379142731734928173,7372445724391459149,14275843891119522240,3706729738498273328,4149187022980325174,7345989713653306591,3329883333212696803,3704577888506720991,7366802407980946258,15793476122838249999,5905114282779102258,7797836916434084642,2525994635016450599,1024321757544255246,15234611074139645494,7358378983046396377,11357353049829618531,5418703561322892595,4072165259345289035,3508500633243925683,10727498837675199419,4962715531289906684,6574856193046174522,17534337901439381435,3919685856490519341,4412743449688323695,3745110275443968012,3978714163919404509,3820463171129630525,14534131312429024061,18183380519770840886,3718488587454701564,12915036186443903996,6011298410944478067,14631751249541017683,11514415883373866187,17635168976639831542,7799562450943933504,8199672820746984204,4166732065337822065,15788973622519787839,5859497831938601265,18172987099198497523,17526729606371626483,16083307899487662867,7794828695446633650,11351378980137811308,13021239913021649821,7190842664408101052,5617014438137607804,74]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w169,w245,w4,w2,w17,w21,w188],[w169,w3,w4,w2,w17,w240,w188],[w220,w3,w209,w4,w2,w17,w21],[w220,w484,w169,w3,w4,w2,w17,w188],[w220,w169,w3,w4,w54,w17,w188],[w220,w88,w169,w3,w4,w2,w188],[w220,w3,w4,w54,w17,w21,w188],[w220,w52,w3,w4,w17,w21,w188],[w220,w88,w3,w4,w2,w21,w188],[w169,w209,w4,w2,w17,w21,w191],[w169,w3,w621,w2,w17,w21,w188],[w622,w169,w3,w2,w17,w21,w188],[w169,w3,w4,w258,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 469 [7810437252823845835,13597470530905865324,8959080137868683836,13742071119625500284,13160890213575093102,14649306937746615998,4192285070037136139,6993827395268558294,4517304705447103142,17429881740968910646,16385852699153001261,18354601561085047649,16072900276975177617,6918023534510732196,14297907428097910278,17525472534921739366,18289372053234032528,17358604016604491538,7078598850992097869,7939579023633822494,17844633235334036732,13742241011441262489,12738917189960702654,3314279011044276083,940795878065388828,11880337228890031814,11172318636486258635,4284959178669943787,14042129027909760620,18162295810339306594,5538139381288531470,8893320069156428620,7234152313319044023,15424068059192597917,967329299538364000,3544635857363590963,4441921135574299827,13672341664258269710,3509675445790418143,3120415875978911518,10991346444758883123,1953175422124601619,12804628860305994571,2025243158314172657,13455419724627981086,13297645569027346091,5452190857588052282,4679497508648075507,4680117573444034730,1385342585071152435,7797053878644191921,16087127126308680523,7053481866835475876,1664830963]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w169,w3,w4,w2,w623,w21,w188],[w169,w3,w209,w226,w4,w2,w17,w188],[w169,w3,w209,w4,w54,w17,w188],[w88,w169,w3,w209,w4,w2,w188],[w229,w169,w3,w209,w4,w2,w17],[w169,w3,w4,w54,w17,w21,w188,w191],[w169,w3,w4,w54,w17,w188,w191],[w52,w169,w3,w4,w17,w21,w188,w191],[w169,w3,w4,w2,w17,w21,w191,w189],[w356,w169,w3,w4,w2,w17,w21,w191],[w88,w169,w3,w4,w2,w21,w188,w191],[w88,w169,w3,w4,w2,w188,w191],[w169,w3,w4,w2,w17,w228,w21,w191],[w229,w169,w3,w4,w2,w17,w21,w191],[w169,w3,w4,w2,w17,w240,w188,w191],[w193,w169,w3,w4,w2,w17,w188,w191],[w169,w376,w4,w2,w17,w21,w188,w191],[w169,w226,w4,w2,w17,w21,w188,w191],[w169,w226,w4,w2,w17,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 466 [1403020247826201379,7154849944140176204,17072059934871577163,3738610440425387554,5426274209635611958,4071786076990741275,16083764965123100462,16109641825895970498,3521868654801268916,3674993900616332511,17358622355021328886,4017525181257845581,7052410734062568946,17734909475214811647,3311080527147203149,14061137114492433276,3691630039375425763,16954727747336401423,17357764853350261603,7874088627748441133,8205420248711387267,11190865020948843776,16107124983820104927,16165202693148504177,16110202739104936439,128650595940565105,16171818085693464494,16093267507421634368,13496710899444415011,14648922162890323167,9726596861132295115,4753036711605046016,3105807310593635551,1010600433016359755,7268548927621674207,17447176224602530549,16072306913645140813,4759599061758468548,2244515747347129140,16086336834239409711,7065974161147821492,16072022522315583778,1216170589078551220,18209424441557664735,1386529159734697037,12733102147402646751,16078763250233860608,17353859525487178692,16071993368102521933,13427417277902222788,17341827581528199840,795823361293786189,10727329610386982111,3432306872474553843,1007163692411723425,1955125996993833559,27]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w484,w169,w4,w2,w17,w188,w191],[w87,w169,w4,w2,w17,w21,w188,w191],[w169,w253,w4,w2,w17,w21,w188,w191],[w169,w253,w4,w2,w17,w21,w188],[w388,w169,w4,w2,w17,w21,w188,w191],[w169,w4,w54,w17,w21,w188,w191],[w169,w4,w54,w17,w188,w191],[w52,w169,w4,w17,w21,w188,w191],[w169,w4,w2,w17,w21,w191,w189],[w356,w169,w4,w2,w17,w21,w191],[w88,w169,w4,w2,w21,w188,w191],[w88,w169,w4,w2,w188,w191],[w169,w4,w2,w17,w240,w21,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 505 [5616727946496187163,5617578260095363788,1054498940867698652,17370289252467417600,14147178535490490176,3072778490769366867,15339014731961638927,64262033563799024,16869107045007283423,16081969483405285968,276090797287342020,17370120918861172208,5616076219319541069,3313098249590681453,270721499037187159,14876761605216794752,13643749114586859229,17354919132193210557,938751967603138052,13672239409659846413,6473043811683588367,2025509329147458829,16110203288518938368,3456316997178093681,17379190086153769209,1366012978141650832,17361923857779639519,7881419636350193,5697880992469151772,22257345244507904,18383433065394663727,3392047453681815442,5696368500682060281,9724772288606948032,17084191841722883949,18148333892111906829,957283016417057869,13672274594031496973,960882238156758797,3151825661905077045,5457707761572588477,66375660942384203,15064467137021984030,13672122242355295467,12731882699356089516,854507597449087796,12151515481212958,16194307966185106251,15946668950210018258,2518284963152653245,10127484105792629547,2672131096784815138,15338994188647907900,15768473443901690072,5616224301626817499,17357450577919923709,17434104803308532258,16492010253130556402,14105887895183482656,17434667759702056739,2261922557133583903,17743989937438150134,13996101059100372045,17744008756425114147,18290489598494625101,16072826036394803185,16113120738490495363,963722900568669140,13]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w169,w4,w2,w17,w240,w188,w191],[w193,w169,w4,w2,w17,w188,w191],[w169,w493,w4,w2,w17,w21,w188],[w169,w494,w4,w2,w17,w21,w188],[w429,w169,w4,w54,w17,w21,w188],[w429,w169,w4,w54,w17,w188],[w429,w52,w169,w4,w17,w21,w188],[w429,w169,w4,w2,w17,w21,w189],[w429,w356,w169,w4,w2,w17,w21],[w429,w88,w169,w4,w2,w21,w188],[w429,w88,w169,w4,w2,w188],[w169,w279,w3,w4,w54,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 384 [1083972471766705375,15841346676576701937,15839161053621385899,17352598821743088171,15035933994775547664,2802610200158077136,9101195468931271437,16108898633209119967,16073612117303753188,16073614740484587220,3400694566078331620,16114982486017192501,8959100066824076260,2158082823577184892,16950956219762469703,2863978059493653019,13410342367766907771,16069123081181896929,16154430490904764660,1024709656205133141,233626191322460124,16083294480426208752,1365594480893180769,355837013142663171,8205503605357183968,10444806644941578037,10448034597450224371,16077352354974986543,612721911432167396,9799964996770259758,5617040087499339887,16160918707777696559,11241032135886113476,14400217760260685980,66197260154438121,44081662058580811,17449152586269272968,2676635585466220365,2171618113636970706,5616837497675915844,7057972805565887263,11398017879952810995,7058319563221246511,7058796713589743412,14146885626529838655,7052371717764732989,38911561213]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w169,w279,w3,w4,w54,w17,w188],[w88,w169,w279,w3,w4,w2,w21,w188],[w88,w169,w279,w3,w4,w2,w188],[w229,w169,w279,w3,w4,w2,w17,w21],[w624,w169,w4,w2,w17,w21,w188],[w169,w3,w4,w2,w17,w21,w188,w314],[w169,w3,w226,w2,w17,w21,w188,w259],[w52,w169,w3,w226,w4,w17,w188],[w169,w3,w4,w2,w17,w188,w314],[w169,w3,w226,w2,w17,w188,w259],[w169,w3,w4,w2,w486,w188],[w169,w3,w4,w2,w17,w188,w495],[w169,w3,w4,w2,w17,w21,w188,w282],[w319,w87,w169,w3,w2,w17,w21,w188],[w3,w4,w625,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 398 [16129112068626011734,15411323356132358276,2021563244611491437,8940411687951790816,17504195796966528593,1582134980947955533,17524705628538691105,1109610581446554209,7058863749018365474,18353623224355064651,13093471915332657040,6557717924732317872,12805356369705933659,27830983843038913,13238848497685611046,49838307105160369,5888001861741901023,11767328975627180987,2814625857042234655,65642288904169877,10727569894749374867,17429152590801789036,6948858444943236173,5616246922735996400,3389980368275976863,11682865564298158257,1956549448160760314,11592746412211575715,1946031929141369627,2171262917522299810,12449321191949874742,11912551520247934062,3360162180202712570,16874619166899740975,14656339044412300802,2020727485334535354,12952840383542517052,11675501471986482101,13500590185708737722,14054779627340997211,13405893222957167812,16166739361642815716,71412926840881]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w626,w3,w4,w2,w17,w21,w188],[w169,w4,w433,w2,w17,w21,w188],[w434,w169,w3,w4,w2,w17,w188],[w627,w3,w4,w2,w17,w21,w188],[w3,w628,w4,w2,w17,w21,w188],[w169,w315,w4,w2,w17,w21,w188],[w52,w169,w3,w4,w17,w21,w188,w259],[w169,w3,w4,w2,w17,w228,w21,w259],[w229,w169,w3,w4,w2,w17,w21,w259],[w169,w3,w4,w2,w17,w526,w188],[w629,w3,w4,w2,w17,w21,w188],[w630,w3,w4,w2,w17,w21,w188],[w169,w3,w4,w2,w371,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 483 [13380418474216241899,13094960070091129033,11821683636869381308,13502934204924584416,13141372094658202555,12270984189493062434,795829104507031202,1089350349343486432,5407596856441716980,13065540698973596427,1633549561021250478,13183149576014209713,46179087392120484,13380418474216239542,12804214011335065801,1950324384195132340,1097859894051879963,12758449372114803553,11172510594285812657,14178192386664696987,13527604576793243828,14059142045850776004,16552154632260694465,14251376159246474064,12731883665197479363,13961191948874265937,2481749209333948161,17644840543686966332,10866140845878284541,18155381402768695097,3104509516146577229,12897452674385834955,14042008950695874911,3454065192346817019,6560403689732945502,13117611444378733326,23991460136284592,13065875664704511004,866016810297412512,5497822888074648332,11892612043456230107,11763020377082867893,13565680512049866,14174435190044279587,12887978649575864752,11868592180834913725,6919218883231262238,12954247793142555330,18396626578222855862,2070725273153549019,1084987766466356458,273096898607320737,1090452055524378142,97]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w319,w52,w169,w3,w4,w17,w21,w188],[w631,w3,w4,w2,w17,w21,w188],[w632,w3,w4,w2,w17,w21,w188],[w169,w437,w4,w2,w17,w21,w188],[w169,w3,w4,w438,w17,w21,w188],[w169,w3,w4,w2,w608,w21,w188],[w169,w3,w440,w4,w2,w17,w188],[w229,w441,w169,w3,w4,w2,w17,w21],[w88,w169,w3,w4,w54,w188],[w169,w3,w4,w54,w17,w228,w188],[w229,w169,w3,w4,w54,w17,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 472 [364182753696723883,13902626080813697451,13095260133485007707,5497822888074464181,6582867705066110171,12906783594446015243,13962034314257055985,6583061008916626481,13025753779714854075,13020383387808805837,4679731159019863228,2045131274963393307,13093401295865497116,8140687960849101237,12804210014558104337,16262692544596361460,16263555643988056912,13963708619858919664,4680382664126132465,13382916176576453611,1950818073740121753,16946512458597288731,12804791134518713115,13132762474000540097,7460344405060727230,5411949191766399761,1953413446654190607,2026868041726407695,12807874780340577822,1254399511622641072,16262707920590123324,2739877544988459250,14127540501055087164,17946821610368086465,1097580490006066914,5617788496043777847,15452121290780309158,3895146520107757164,3702912425412998710,2265860152780853197,15339149614945607479,8139780572709183288,17757971331335153423,9823883468376317809,5617065173690220774,1039701352226438410,6978413344659992797,13863784518750887776,5647620108528327681,11880472755184895573,126593433964531187,9830283893912503904,16140371066395845702,16578578366178684610,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w88,w52,w169,w3,w4,w2,w188],[w52,w169,w3,w443,w4,w17,w21,w188],[w52,w169,w443,w4,w17,w21,w188],[w52,w169,w47,w4,w17,w21,w188],[w52,w169,w3,w4,w347,w17,w21,w188],[w52,w169,w3,w348,w4,w17,w21,w188],[w88,w52,w169,w3,w4,w188],[w229,w52,w169,w3,w4,w17,w188],[w633,w3,w4,w2,w17,w21,w188],[w3,w634,w4,w2,w17,w21,w188],[w169,w468,w3,w4,w2,w17,w21,w188],[w88,w169,w3,w4,w2,w188,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 509 [7184338973604930146,5619017233334740795,4340382264808759205,13814042124886173010,4279461654316431544,4385614320181408571,7359152405771063094,3718625432520684047,15953935568519059888,12941973542103985308,16117446741120650809,15423873615819099760,14610528074351791460,12397962340234275930,4158700698377831950,1026555951785361563,5787181941437694029,17537914177903464245,56626144038051933,14341113989740612667,2021002193800025697,17428838472545384854,652881612023649793,3726292439861718031,14312542915803865020,13142056424994946155,16077953969954699059,1111199850272351237,4590872633207562092,1895438504380905099,13560089933687442934,16121565001406086083,14704079004506208980,488702596190355707,9607972471792462600,16096726420992441734,9524336891823155028,6976884900015171267,5827593106705670109,15893483412663996668,13380418474216242959,13672310220046319817,13898334694879642829,14271587132639134909,17135669776968606445,13489367399930747312,16839817432107378099,5497823042586020912,3522029635688438539,15867198106855332939,4276653546016924636,16072794862614268892,17753860855140785157,4268114706305568861,16100921506597843174,2261929429081259444,8139818703762957862,2190754257059981071,25103]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_70 : List (List Nat) := [[w610,w169,w3,w4,w2,w21,w188],[w169,w3,w4,w2,w17,w189,w198],[w169,w3,w4,w2,w17,w184,w188],[w398,w3,w4,w2,w17,w21,w188],[w360,w3,w4,w2,w17,w21,w188],[w169,w3,w416,w4,w2,w17,w21,w188],[w169,w416,w4,w2,w17,w21,w188],[w169,w3,w448,w2,w17,w21,w188],[w169,w3,w449,w2,w17,w21,w188],[w169,w3,w4,w362,w2,w17,w188],[w88,w356,w169,w3,w4,w2,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 492 [16301732942613164763,8537570949793718883,14684974116597623223,7358355189715578408,14611384706068277023,14826238177790660090,7048941897685995373,16117268989916705247,76281806043637617,7349893215088922854,12733481242790159391,6853904751329849577,13117821752881369823,17370120973933546336,10446996168048250768,7393956353621189990,13381700506255500834,3515545153122448827,12733028261133241420,14750356457173072313,4409980740030357296,13528460007545647933,13024631921727747509,13597441264954166717,7265114580257391580,6464461946316744413,16203217757845691197,6466612572903725504,13126701785144736181,6470164917951398578,6980691619867116956,16617228152171003983,2011808514769444337,1628536944950205211,5411949144337269425,1953413446654192748,2018142317448376623,1365122602084622364,11077088974168895158,14175819983881416982,1364848982914021062,434067416254693610,7119837750130500192,6995950161374386955,15195021026593760433,17379352954527461557,6152521158020737554,13913350059599030726,16167348881255720903,6981641611431052767,4268264466966177314,16096427695512866150,7426278512948018644,466702]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_71 : List (List Nat) := [[w356,w169,w3,w4,w2,w17,w198],[w88,w169,w299,w4,w2,w21,w188],[w88,w169,w64,w4,w2,w21,w188],[w88,w169,w3,w4,w2,w21,w188,w307],[w88,w169,w3,w4,w2,w481,w21,w188],[w88,w169,w3,w4,w2,w228,w188],[w229,w88,w169,w3,w4,w2,w188],[w88,w169,w299,w4,w2,w188],[w88,w169,w64,w4,w2,w188],[w88,w169,w3,w4,w2,w188,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 383 [1253738938043004134,15451056412902749718,954497066815515405,3293216741825895776,2937064013728746715,15336108809948545676,1021965365630911012,8212531822064718421,10123124795702152332,2837023938655784060,6151394630767079987,3707011578629726802,2140190826985545526,3119889193614466956,16622889540585570956,16075093956796044880,2576880464142733988,1037330267936596214,4923857583321414673,644966095700502054,9574490650748375775,2370616391565190702,6133446803543278140,16135031949039642210,14105888343880234148,16103770631540172323,14219666976628668260,16127141711883355234,16096980244070529234,16318215105032680948,2679116305665257982,17854042868245717586,3557266376786090317,14475147880322755618,1575981685214941031,7168662801890029092,17761244912560360995,6769510049050164256,17465506784796074529,7052541693761064033,10101053066500596591,1108465391163729119,8802]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_72 : List (List Nat) := [[w88,w169,w3,w4,w2,w481,w188],[w169,w3,w399,w4,w2,w17,w188],[w635,w169,w3,w4,w2,w188],[w229,w169,w3,w245,w4,w2,w17,w188],[w229,w169,w245,w4,w2,w17,w188],[w229,w169,w373,w4,w2,w17,w188],[w229,w169,w3,w4,w445,w2,w17,w188],[w229,w169,w3,w446,w4,w2,w17,w188],[w88,w3,w636,w2,w21,w188],[w637,w3,w54,w17,w21,w188],[w88,w637,w3,w2,w21,w188],[w3,w4,w503,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 330 [7057811259964580369,13352596078432807714,16312422636978054687,1098354682820190706,8210642050231967586,1084859420431509279,17526271280998469809,6967265582958420752,1031341778309030430,11395060760209220066,16961136060472893711,7978063643785871030,16968696892432509931,7384896701774910955,7478162716878036971,11307319219681168363,7477882787450500659,14218407977288723251,15696380307834628039,16980502858285800952,3110839364820213674,13033732064978985650,6803564732820111846,6821649504409436641,16911553294173161284,3350827922647942211,18099475320497144292,1289170971783247336,8871600779327253294,16222269194656407838,12950065948209249090,209426745165495043,2178368387925555998,16081856252858601115,6195989]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_73 : List (List Nat) := [[w88,w3,w4,w638,w21,w188],[w504,w505,w3,w4,w17,w21,w188],[w506,w505,w3,w4,w2,w21,w188],[w505,w3,w4,w54,w17,w21,w188],[w505,w3,w4,w54,w17,w188],[w88,w505,w3,w4,w2,w21,w188],[w88,w505,w3,w4,w2,w188],[w504,w505,w3,w4,w17,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 332 [3319684766385711915,1432740870714614059,12817559145376047393,13296281201006435827,13374197621209333769,9961811981624819530,4746868836364468286,2648417747244806974,14251555130371531051,3324748829210130357,3336346947347685601,903738749275668961,4268076307012164364,4674882995750663991,9227455486743184096,360321565790778340,16467896413974965765,308461521180122609,4749114259718176996,13028264852525713438,2390019500713710797,4284954828355383893,1360673474543334324,1361460781002121742,3108243167394221134,2675716602054435918,12989424492864613925,2382936495924265907,5179155539646366433,16077366747400800286,1026895610712182549,25371231208]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_74 : List (List Nat) := [[w506,w505,w3,w4,w2,w188],[w3,w4,w507,w17,w21,w188],[w88,w639,w3,w4,w54,w21,w188],[w3,w508,w4,w2,w21,w188],[w269,w3,w4,w2,w17,w21,w188,w191],[w269,w3,w4,w2,w17,w21,w188],[w388,w3,w226,w2,w17,w21,w188,w191],[w52,w3,w226,w4,w17,w21,w188,w191],[w3,w226,w4,w2,w17,w228,w21,w191],[w229,w3,w226,w4,w2,w17,w21,w191],[w430,w4,w2,w17,w21,w188,w191],[w35,w3,w4,w2,w21,w188,w191],[w3,w4,w2,w17,w21,w422,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 375 [1289241340507500769,5698706403335475889,16446602560659382606,4467821537388420625,9358548478330830984,615219536223921182,14366060761504956648,14142204929592647496,18157181688801932359,6072950441394560071,2179113634370630670,3110820946086052836,3106942654823391963,2167571593571722270,4694403660646326756,797894150832120142,16117342891111594827,11593587216484118064,12908969150997968139,17360728178272501993,5430027626335715933,16080842072753496250,3521718997138450515,370947781212219950,2729025647033867760,17965948904037661352,3311693757133077581,12324272239025577792,13905333363081718636,6772495423997814239,16126082172305209970,2729060831547414565,12876269286003355834,12805055017319968946,12952833791041320372,13961389491868774625,14317545476424539281,15352075267440232117,1228967144006032208,1953273453546777387,3106123831905557276,944730607214861086,6200659663126997788,13020114690651138902,95466686]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_75 : List (List Nat) := [[w3,w4,w2,w17,w21,w422,w188],[w640,w4,w2,w17,w21,w188,w191],[w3,w4,w2,w486,w21,w188,w191],[w3,w4,w2,w17,w21,w424,w188,w191],[w3,w4,w2,w17,w21,w424,w188],[w320,w4,w2,w17,w21,w188,w191],[w3,w4,w425,w2,w17,w21,w188,w191],[w3,w4,w425,w2,w17,w21,w188],[w319,w87,w3,w2,w17,w21,w191],[w87,w3,w253,w2,w17,w21,w188,w191],[w87,w3,w253,w2,w17,w21,w188],[w52,w87,w3,w4,w17,w21,w188,w191],[w87,w3,w4,w2,w17,w228,w21,w191],[w229,w87,w3,w4,w2,w17,w21,w191],[w434,w3,w4,w2,w17,w21,w191],[w3,w586,w4,w2,w17,w240,w21,w191],[w193,w3,w586,w4,w2,w17,w21,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 457 [6043615312071105307,13021509291525333438,12741740795531277493,12736410393391774641,13025466554417524937,2157459290921481421,13441180395891284887,13063716263074439394,15040821052060685492,1969494761767227392,17352908254537099803,4369303877718887501,12685803128666962475,12879644997029228658,7196649629534966461,11892682026695544304,15754341685784152910,868362010087504816,14822685634683669659,15048141218669276596,12805053953621052320,1991068990943834544,5430034154937588555,8205327740599737371,13093578362502405626,14717515216407359937,8205525939275547171,12805539627795635706,13024198012140040369,12804231500290962864,6610136697594295233,12740471257059515323,6608132767924406713,6769409077584182197,1395539518112406531,1953347549106405183,12806728546852647354,12852694657145091509,4547406037634780699,16069618495999646479,14682401032431993653,16264101009056275214,13527607905477114800,12747362581370748092,13509597854574703025,14119969966488492885,14906111985467735931,16081211008631622022,10679687503091450723,1144580563851927484,12883130978439314621,16126138962828176564,856516490880414261,13020214990445001451,13022898163550368180,17447192614987014420,6769390413890413405,16074104104002727779,1845]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_76 : List (List Nat) := [[w3,w4,w2,w371,w21,w191],[w3,w4,w2,w17,w322,w21,w191],[w319,w52,w3,w4,w17,w21,w191],[w271,w3,w4,w2,w17,w21,w188,w191],[w52,w3,w253,w4,w17,w21,w188,w191],[w3,w253,w4,w2,w17,w228,w21,w191],[w3,w253,w4,w2,w17,w240,w21,w188],[w193,w3,w253,w4,w2,w17,w21,w188],[w271,w3,w4,w2,w17,w21,w188],[w52,w3,w253,w4,w17,w21,w188],[w3,w4,w2,w488,w21,w188,w191],[w3,w273,w4,w2,w17,w21,w188,w191],[w52,w388,w3,w4,w17,w21,w188,w191],[w388,w3,w4,w2,w17,w228,w21,w191],[w388,w3,w4,w2,w17,w240,w21,w188],[w193,w388,w3,w4,w2,w17,w21,w188],[w88,w3,w4,w54,w21,w188,w191],[w3,w4,w54,w17,w228,w21,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 489 [1362949303770694890,1014069378217716238,18775277412008682,4957131455724385284,6830591408468090354,13415301946632972960,17332327108696515764,3110777183682667357,16179215519297429282,6768985570945534081,16437576688911093923,7825289357442697344,13596576989958959332,767129121431705012,18217869247356723042,14704159788884321853,18361984719386354870,5889495366039733821,13050025426254433627,17850776729685833137,13634048989490826179,12739475763090537125,13525661795565488569,8867209115336488379,12349409745314975419,11199334018168895147,9910468583373904812,12339104251027065520,7820031996900883371,7801182310992165035,12805641126727610283,16076463846970208705,12804545943402886868,3881852583053851426,3153630001567543758,8205325267499707150,12880072693049843566,9029147035290366129,18071638795797836160,7009254427714772885,16135702798434190815,12359777633692372533,14324099551089119967,15328584895167432395,1123363044581465584,15831764968809828205,11942616904249363296,7736225659045987765,6771951011820678347,7196694086616976627,4930717959847804364,3599255215381376365,17355101509138607469,3599254673317662029,8563261421511216123,17525024991477159789,16484087228442605341,595751320048160896,16072941839367467055,4431775700879277937,22503740728]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_77 : List (List Nat) := [[w229,w3,w4,w54,w17,w21,w191],[w3,w4,w54,w17,w240,w21,w188,w191],[w3,w4,w54,w17,w240,w21,w188],[w88,w52,w3,w4,w21,w188,w191],[w88,w52,w3,w4,w188,w191],[w229,w52,w3,w4,w17,w21,w191],[w229,w52,w3,w4,w17,w191],[w52,w3,w4,w17,w240,w21,w188,w191],[w52,w3,w4,w17,w240,w21,w188],[w88,w3,w4,w2,w21,w191,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 387 [9500018220725092016,15939328960308991240,4448920400140565467,4399186967679372335,11334988577850211669,16347890922809447688,12746890662446435936,2191477073993378714,5766082231838947131,4464991676173991229,8703044712911855603,17598734410441614476,4777739606351339323,12487902168191274253,5458592391937016644,945272960069909519,6771238865516912116,15405211236314367380,15482186769962906704,7862805316898315206,16104813193959601876,1027875029726919493,17360189103298855995,5480720543187742253,13533246274204056591,4674995807903794248,16107191710548035716,5616218336213745731,17352608120941349067,16072571102897656669,16747856520210204485,14322973402078897857,17812544813058222166,16434829059618430753,16442909312472583810,16122127968825196017,11172475261848422469,6761660257809688076,980300013238278232,14503243496690512822,16081066106918033094,7859136177793842501,16443191030119148397,15975639391498131153,13001063376217787899,1474602453047716024,8392216993876069057]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_78 : List (List Nat) := [[w610,w3,w4,w2,w21,w191],[w3,w4,w2,w17,w184,w21,w191],[w3,w449,w2,w17,w21,w191],[w3,w4,w362,w2,w17,w21,w191],[w88,w356,w3,w4,w2,w21,w191],[w356,w3,w4,w2,w17,w240,w21,w191],[w193,w356,w3,w4,w2,w17,w21,w191],[w3,w299,w4,w2,w21,w188,w191],[w88,w3,w4,w2,w21,w188,w300],[w88,w3,w4,w2,w306,w21,w188,w191],[w88,w3,w4,w2,w306,w21,w188],[w88,w3,w4,w2,w228,w21,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_78 : LevelN true stop_T 7 stop_d_7_78 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 438 [12989423542706537956,2172116205184753187,11207378365564067531,4890899428332281547,5617999600549563971,14675617718621669611,5425701884126933215,9924170726191341048,10251845605439434980,12407077247364414648,12820109978756875242,11664724468590084324,9922529503217363262,7812686652944292280,4890778263446293309,3403896316467285524,13740565248888177628,6769362805448757262,17488235182542241045,16225109434784490845,1249149748961665312,5619318344826089535,1287270812683132818,16050467821786598283,13743812543405425843,15264408536294837004,16338143369683746291,3109002027282592288,15790202952784685858,17710323928949505458,16128619477836186717,3845500340550988373,5065972703835739615,12878256569294434851,10096559953920833730,2860364291762087135,10127587569294863227,4283687244174167292,2500989095103345591,4748165283246031403,12838405401708191597,3137930921390056114,12766330220883880844,3111510123342860989,14102778926295594930,14328422957402846136,5500386269311819256,10100407567762240219,3110598844324468191,13983132330773782852,5985513832642069186,5324557]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_79 : List (List Nat) := [[w229,w88,w3,w4,w2,w21,w191],[w88,w3,w4,w2,w240,w21,w188,w191],[w88,w3,w4,w2,w240,w21,w188],[w641,w3,w4,w2,w17,w21,w191],[w3,w4,w2,w17,w228,w240,w21,w191],[w3,w4,w2,w17,w240,w21,w365,w188],[w3,w4,w2,w17,w240,w21,w642,w188],[w643,w3,w4,w2,w17,w240,w21,w188],[w3,w4,w2,w490,w21,w188,w191],[w52,w3,w494,w4,w17,w21,w188],[w52,w3,w4,w644,w21,w188],[w3,w4,w2,w513,w21,w188],[w3,w4,w54,w17,w323,w21,w188],[w3,w4,w54,w17,w323,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_79 : LevelN true stop_T 7 stop_d_7_79 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 405 [2383601446150676779,1280216313702077013,15065038690810367116,17353566572723036912,9502402615896405085,5915554938880913697,5538131586276446527,5633433599155260635,8554506917363127573,6226584784406296379,1407562123917186338,16228867168822931730,3536188721857868976,15039290908514913227,7761310079326936240,3441355650096651229,16491914714791219889,13098633883872834230,15514182420874581447,15185490046349390100,12810971551364375904,1130415298462149305,8339182925373562638,2025682010549957559,8046556680471359944,4965040772274581425,4913480224201629726,16437014664651531501,14390096328759041905,11323392869361235397,11325235792694948428,6663953562007708959,6641503760390249595,12819343910768159611,11327312524083376365,2035070152619338510,908333072996080304,3979901909338173595,6187724007939109735,18303540614107713545,11235920086899361026,7150121776345815808,4410822646667367903,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_80 : List (List Nat) := [[w52,w3,w4,w17,w323,w21,w188],[w514,w3,w4,w2,w323,w21,w188],[w88,w3,w4,w2,w323,w21,w188],[w88,w3,w4,w2,w323,w188],[w429,w88,w3,w4,w54,w21,w188],[w429,w88,w52,w3,w4,w21,w188],[w429,w88,w52,w3,w4,w188],[w313,w3,w4,w2,w21,w188],[w645,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_80 : LevelN true stop_T 7 stop_d_7_80 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 412 [16347838911220485275,11148206985504457526,8319194401581566379,6251928721630901811,16308083064902133443,14390627755444871857,4275568845578793509,3292736276808249891,2171619866549374171,2789899394292535633,4131453657200965406,3915375349501653859,71535060344103478,13129034563879850533,14083709750008488179,10086731069187775992,3523278852568120203,12627463570462170611,283796254852052032,4548146564833342179,8304169181536257008,13310599479644406711,6769813296896525119,4933761508828201925,2178549506209080508,5459272887431263455,13005212390507967262,10069199054299672131,13561152925408676019,14118305188144726814,5641815046863207371,17015370917359759586,3119884192928951330,5617644762847914786,12836021870950230847,16079525489355457522,3653177132226625109,6582938137404320636,13025753779714853963,13023209132692191165,16985249220606080437,27804135095757488]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_81 : List (List Nat) := [[w87,w646,w3,w2,w17,w21,w188],[w370,w3,w4,w2,w17,w73,w188],[w87,w370,w3,w4,w2,w17,w188],[w370,w3,w4,w54,w17,w21,w188],[w88,w370,w3,w4,w2,w21,w188],[w3,w4,w515,w2,w17,w21,w188],[w279,w4,w281,w2,w17,w21,w188],[w229,w279,w3,w226,w4,w2,w17,w21],[w647,w3,w4,w2,w17,w21,w188],[w430,w279,w4,w2,w17,w21,w188],[w582,w279,w3,w4,w2,w17,w21],[w648,w3,w4,w2,w17,w21,w188],[w279,w3,w4,w2,w17,w21,w495],[w516,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_81 : LevelN true stop_T 7 stop_d_7_81 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 506 [3110768719012018971,13523002753773452219,6582949545122757563,13456280332943498107,6191301304287748602,6773054436365007916,10285859244748827637,5470485873901866680,16963124359726873419,16986253322276145387,2189526558175509483,11172493452092104373,9606433347282341019,16748522287831662822,15802246573642893408,8887549647269887052,5828066608508791659,1289414253984803605,6175876191056867505,5479925936829669979,13428409500961659867,16026806757602484,13476562268630081759,13532132769503011295,12257420937791209659,12443984969711919776,9358198860439145419,14633987351972351525,15088711639897078347,13092440071606959800,13093570184298282165,14825204288484651204,13021513685342180532,13960793539387240881,13092443292069646001,13596615445702620604,2025654142033310140,1035474656284755641,12809329977067564011,12821381056031736270,9562462233279902140,13095549300798960312,13741538963679723973,13599939261066293697,14535843661288422320,13093570180288459968,12588381518996808884,16933793030026160682,13451052230912159970,6823652154347096763,13448323582019743413,3155667334105975726,6578452611552987979,5488775908318530395,5457039880649235276,1953237719141038923,13965186477208574764,674959147721201]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_82 : List (List Nat) := [[w279,w3,w4,w2,w17,w21,w282],[w319,w87,w279,w3,w2,w17,w21],[w229,w87,w279,w3,w4,w2,w17,w21],[w279,w3,w4,w2,w371,w21],[w279,w3,w4,w2,w17,w322,w21],[w88,w279,w3,w4,w54,w21,w188],[w229,w279,w3,w4,w54,w17,w21],[w279,w3,w299,w4,w2,w21,w188],[w229,w88,w279,w3,w4,w2,w21],[w229,w649,w3,w4,w2,w17,w21],[w3,w281,w2,w17,w21,w188,w259],[w52,w3,w4,w281,w17,w21,w188],[w3,w4,w281,w2,w17,w228,w21,w188],[w229,w3,w4,w281,w2,w17,w21,w188],[w52,w3,w226,w4,w17,w21,w188,w314],[w517,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_82 : LevelN true stop_T 7 stop_d_7_82 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 473 [7740311292683733963,1948663474826189670,16282920923186285372,12446308671804918588,5425617351487794715,1958117726873456155,5417302469914598144,3234980135473904331,16446768574697163537,16878950323918594737,7340633326562984898,12803745477630747315,13022757215912772289,2500257342303013540,14157285106740240171,13009569827018132935,14827062413923507327,284926637098532541,9808286103865508068,15212588632525301828,4466781242810824024,15790392924061099176,3420398935737217714,2441715994845737654,14029323254978728690,17854452738255036110,4747377923020499749,15046773931926270228,16960360478059614490,9857030160113789740,1045733360146270993,3539410453636270897,12195175708551592891,2157710432731339643,6582902746584587110,6768940045429263179,13526481982907751238,773124468709731595,834256625138839723,673657943154951694,6429863988362075910,2304712376119117973,7040910029085458683,13410395582415397343,2002724585773251765,13598149679445863003,12323527972279967220,14684995316992358571,908490228830526395,1966748242903030604,11730693586692062027,7340599903759830202,54666845993]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_83 : List (List Nat) := [[w3,w4,w54,w17,w21,w188,w314],[w52,w3,w4,w17,w21,w188,w314],[w356,w3,w4,w2,w17,w21,w314],[w88,w3,w4,w2,w21,w188,w314],[w3,w4,w2,w17,w228,w21,w314],[w518,w4,w2,w17,w21,w188],[w650,w52,w3,w4,w17,w21,w188],[w465,w226,w4,w2,w17,w21,w188],[w3,w226,w4,w651,w17,w21,w188],[w652,w3,w226,w2,w17,w21,w188],[w52,w3,w226,w17,w21,w188,w259],[w88,w3,w226,w2,w21,w188,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_83 : LevelN true stop_T 7 stop_d_7_83 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 417 [6364407332538985387,17873802629330946744,10652829199414063901,14608189306250638741,15653939226025244358,16070743904600530940,13452356566326954085,16127952939611871322,6421689309311777637,13171826846245623148,13453332686713895866,12820270055317777932,12738907388845014196,2646229368356978633,12961955327256656763,16127936652853203431,13142549603771464549,7863246911945665366,7118990028132704203,14656552010810936139,16984407613393123019,2218918518616877745,16099994347415223995,15446774678188506213,11172318637049192059,15036300649374460843,4299546189419428542,66066109471042363,7790941465930890046,18060039099281963628,612746895406855773,13453365560617382577,17342024793451014660,12322036738185691192,1358320932131889323,5452570845030460203,12370239924060531501,6564871648445119295,7744902162792704859,7758131485556300651,13168166577236564843,9740710287453728407,645386739535287263,1048105853713430713,11459964200397176095,12891192961122277712,13166476605408836391,16127936622879027478,1890839365595253]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_84 : List (List Nat) := [[w3,w226,w2,w371,w21,w188],[w319,w52,w3,w226,w17,w21,w188],[w52,w3,w226,w347,w17,w21,w188],[w52,w3,w348,w226,w17,w21,w188],[w88,w52,w3,w226,w4,w188],[w229,w52,w3,w226,w4,w17,w188],[w653,w3,w4,w2,w17,w21,w188],[w3,w4,w654,w2,w17,w21,w188],[w3,w226,w4,w2,w17,w21,w365,w188],[w3,w245,w226,w4,w2,w17,w21,w188],[w229,w430,w3,w4,w2,w17,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_84 : LevelN true stop_T 7 stop_d_7_84 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 482 [13455269906731416507,13527607716027164600,7763039982595062648,10064290697079536398,13310014365109029803,13237969029915392186,9287971281329462887,15680044411783674795,11073220352706350738,716617382026197688,10055300715004932255,14462915674317266073,10864592808849255786,18068697559862696331,13454989389984438109,12730318991026523033,18134759095752404490,12938749006822685366,13459771413351086778,18125735039653822959,10032889061669867515,17273767170990651575,13257255880479215459,12787372509300831160,9358315656731148216,2232585829752041402,13601147744290835339,13140940440508193807,18088529751306407675,10983261849651874811,6899442858596013768,2258095560999143045,6772804736664256354,16629124248896769938,17338588029939779680,13093568119731915568,13892110518351611226,13094701581630029236,3317662789436230324,12370223431386078891,2368800680714152955,16143998048030019518,13453864749921819474,12957114232842403770,13669762741612626154,13892115809866986701,13453055489776204720,7417479122539445098,6770418474003667899,1953360894635248998,8493550706745916235,13290650178206744243,17373436583312513710,18073722430999015825,3211620465637174722,18355220497421149151,539717286201117]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_85 : List (List Nat) := [[w521,w430,w4,w2,w21,w188],[w655,w430,w4,w2,w17,w21,w188],[w520,w430,w4,w2,w17,w21,w188],[w229,w430,w4,w2,w17,w188],[w229,w3,w4,w2,w17,w431,w188],[w3,w656,w4,w2,w17,w21,w188],[w657,w3,w4,w2,w21,w188],[w658,w3,w4,w2,w17,w21,w188],[w356,w3,w4,w2,w17,w21,w495],[w658,w3,w4,w2,w17,w21,w495]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_85 : LevelN true stop_T 7 stop_d_7_85 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 417 [6637512398998294123,16095331936265726782,12813559783549416565,3852230372422238696,13963722198823410667,16567594500556090257,16951016788127039152,4389633172331826715,14491276672849612523,6128672712352829889,16085747478660258573,15114891508549997685,9736202761708618176,13451666674301825503,14896463617316532942,3183109313874349751,12501081048343130029,10520047838298057772,14713027723651477983,12881085172874921922,18076004935232833486,16999818094411901890,11808190088993141215,5439359800450086851,13597691847755860043,13093570214362198460,14825204288484651204,13021513685342180532,12956488670922261441,16692510443558121709,12876392444331183137,8427055406780892615,14390627751233825323,8597141283916858037,13527894856487349054,13024631921727747509,6680162838200503741,16937654099793721870,918365762809294010,13519817952306442987,18143819530949798891,14676082564980767611,14648818340768559840,908543616642427723,13351890254641732555,48338562987051924,13468953579053626027,17058204986710297260,3220895123494718368,52203]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_86 : List (List Nat) := [[w659,w3,w4,w2,w17,w21,w495],[w3,w4,w2,w17,w21,w660,w188],[w3,w4,w2,w17,w21,w660],[w661,w3,w4,w2,w17,w21,w188],[w661,w3,w4,w2,w17,w21],[w319,w3,w320,w2,w17,w21,w188],[w52,w3,w320,w4,w17,w21,w188],[w3,w320,w4,w2,w17,w228,w21,w188],[w3,w320,w4,w2,w17,w188,w198],[w229,w3,w320,w4,w2,w17,w21,w188],[w229,w3,w320,w4,w2,w17,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_86 : LevelN true stop_T 7 stop_d_7_86 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 407 [14685037355966636042,12388089672037530619,10140042632218337483,14685002308764036011,10140130795256019947,3314842887539831019,6609977739698744235,12325276495554223787,16946671476248713996,13025207061022039853,13380739566139192525,5452641348580915637,5452465702643215179,4515947146887839403,12365616479002864635,2232427720098028459,13477866359969655853,11235087695574096875,5538261286448311195,12325240211391601563,12392602157133966165,16981855846519270174,2227926100180118317,13383213420395540960,426348753485544122,13410346378861652862,12954246544707264737,12747071205893584566,6771850192761409009,13527524015611780018,14009459803822836555,16797334316621011809,2729005572600410560,13219113108495253965,9351382314393854403,13900561966760368313,13363833241782442955,14648832607192767985,6120922750931065675,2160090838051519023,1263354243326816167,11911918759179144011,12511827627655255290,16097584410952866813,8493697963289632549,12316196433553455832,10517702568462397437,9823918667016940902,8158661393]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_87 : List (List Nat) := [[w523,w3,w4,w2,w17,w21,w188],[w52,w3,w4,w17,w21,w188,w282],[w88,w3,w4,w2,w21,w188,w282],[w3,w4,w2,w17,w228,w21,w282],[w319,w524,w3,w2,w17,w21,w188],[w319,w87,w3,w2,w371,w21,w188],[w87,w3,w2,w371,w21,w188],[w319,w52,w87,w3,w17,w21,w188],[w319,w88,w87,w3,w2,w21,w188],[w52,w87,w3,w443,w4,w17,w21,w188],[w52,w87,w3,w348,w17,w21,w188],[w88,w52,w87,w3,w4,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_87 : LevelN true stop_T 7 stop_d_7_87 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 486 [11172387631345159115,15797742713650810011,6582938451110939867,13596854710318275403,2074936075264180668,7825405247802822175,13016493005587913580,16070744409943163336,16768455580599425653,12950303843779831024,7054544079773463480,13097533784934012613,15788975763753387702,7727090377298809537,6770686013683618155,8891859882476276663,14365917483748775861,14322948428859100342,7056215268451190374,16099167294014049227,11940659700476329333,13093570179902126490,13509509816054884023,16769922508759883627,7740398800232429233,1996984363504809658,13312207151524915121,7740416156927653816,7740404520783342396,12784517637834763227,6664055709204418790,4340524202185237450,14390625620955917963,12442353276349298117,13153861527339649515,6769167409586985144,9961391225516374391,5696644394119454603,12791876038053879286,7734241364861694183,2861956984099449614,12817826711232801643,14536142428502814952,10558090212805363978,13373065919767231577,11005329681716713656,13837510086950832825,5741061866118670522,4061678145403275982,13225730200817940140,14044683038366872504,8697498426461179836,16770216149937503115,1006229189960424946,16554122323625413613,4677194327960275120,2200886636215778443,145786335]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_88 : List (List Nat) := [[w229,w52,w87,w3,w4,w17,w188],[w229,w88,w87,w3,w4,w2,w188],[w87,w3,w4,w2,w17,w21,w365,w188],[w662,w87,w3,w2,w17,w21,w188],[w87,w3,w245,w4,w2,w17,w21,w188],[w87,w3,w446,w2,w17,w21,w188],[w229,w87,w3,w245,w4,w2,w17,w188],[w229,w87,w3,w446,w2,w17,w188],[w3,w663,w4,w2,w17,w21,w188],[w434,w3,w4,w54,w17,w21,w188],[w434,w3,w4,w54,w17,w188],[w88,w434,w3,w4,w2,w21,w188],[w88,w434,w3,w4,w2,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_88 : LevelN true stop_T 7 stop_d_7_88 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 421 [12322001098136644761,6899431641231125483,17764270553012471429,9659777445869671713,3528128645071502806,3393375986467123983,1249017154090269550,6155909857883745839,3199293938512322884,11941958315022868268,13095260628530787807,14392303444712734395,13093577880762039221,13527602386444139179,7690660159490077876,4605998956573058683,13526248103608695732,12807037484147652535,6610083018200256167,16937664069672614747,17201427010970486239,3246791572914432864,16962745235991358443,12892163752852172470,13093581179397516990,14825204288484651211,6103697708093754276,1058874428305843381,6535251838157860528,13219103711712823989,3315787022724304515,4488025313647440968,9808465321267887099,9127422613030287515,2180281744447389764,14822728097003880936,16290277283290467764,1015345367592818609,12974328362820313429,13024714428861271999,1346877435822154418,4270455066830561806,16222267004226838036,5366478872128]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_89 : List (List Nat) := [[w434,w3,w663,w4,w2,w17,w188],[w626,w434,w3,w4,w2,w17,w188],[w52,w315,w3,w4,w17,w21,w188],[w315,w3,w4,w2,w17,w228,w21],[w229,w315,w3,w4,w2,w17,w21],[w88,w52,w3,w4,w21,w188,w259],[w88,w52,w3,w4,w188,w259],[w229,w52,w3,w4,w17,w21,w259],[w229,w52,w3,w4,w17,w259],[w52,w3,w4,w17,w526,w21,w188],[w88,w3,w4,w2,w228,w21,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_89 : LevelN true stop_T 7 stop_d_7_89 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 423 [12591697458732133290,12374462042245999339,12766344962477046714,13523951927477321396,1347334588827679658,8636364454051659,12810964137305968418,10385021437227420361,16509179973605099534,12810938475717124544,13338655765266809064,7787282083233708440,14684945762753021407,3194601313590070091,17492767305433624364,14937871720503578619,13768049620534960042,14684833184547018239,17679026249038344239,1057661976584589104,16099362261974251807,14685727856728601989,1030417816526306508,3367719744269141131,8493738288476633267,5557246539367377072,13080808440489018847,2182192312548756312,2201077743712193787,5532873415322022372,14044673640778447854,16482099913967738443,16999869821381134513,4399600586327820459,5738676220668874632,7849578370593583215,17574321309158311391,6252522777644228561,7812652747743946860,3328424213178926789,13899246710691652319,16433214908325032678,10045719639755437713,6393261127561141744,6983032688210450520,14323042671769716191,6857903796550047222,17384202085971706081,23973825604609275]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_90 : List (List Nat) := [[w229,w88,w3,w4,w2,w21,w259],[w88,w3,w4,w2,w526,w21,w188],[w3,w4,w2,w17,w526,w21,w285,w188],[w3,w4,w2,w17,w21,w285,w188],[w52,w3,w606,w4,w17,w21,w188],[w3,w4,w2,w371,w21,w527,w188],[w3,w4,w2,w371,w322,w21,w188],[w319,w52,w3,w4,w371,w21,w188],[w319,w3,w4,w2,w324,w21,w188],[w497,w3,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_90 : LevelN true stop_T 7 stop_d_7_90 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 416 [6159535901193792379,15620947642931148155,3183168562417033978,4573508763327442193,13028269149482382673,5828715906350888141,16767947303653126481,8897800831580364640,13095657814870070261,13957132165666156976,1973058283467652595,6522865186141266399,907578617833567579,14107313747732925595,17344963834505645492,140945007027376052,16068912374781495728,16646351617115556689,1119593543283456768,1135188304985120524,17493364669763995340,16985249835106678877,7722665206248837825,5136262416885861307,9646508056166315052,8924759733350938556,1636691003450309595,13455553693523360698,13165828305879505847,12341912241283228139,8924759748819729590,13509527676447521755,12818594512523145659,13006302519536691978,4674924467043208042,18177807165075467022,13198690582437512443,14542540022574970815,13239604198594033588,15166757709908664167,16077423638218489385,13821462283554045813,14251554080909021874,3455632150813455822,8889081448596908830,13448504976547423207,6641503760390233714,12963585542614100859,45734354]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_91 : List (List Nat) := [[w52,w3,w4,w371,w21,w188],[w3,w4,w2,w324,w21,w188],[w319,w326,w4,w2,w17,w21,w188],[w319,w52,w3,w4,w17,w322,w21,w188],[w3,w4,w2,w17,w322,w21,w531,w188],[w3,w4,w2,w17,w21,w531,w188],[w3,w4,w54,w17,w322,w21,w188],[w52,w3,w4,w17,w322,w21,w188],[w664,w3,w4,w2,w322,w21,w188],[w88,w3,w4,w2,w322,w21,w188],[w319,w88,w52,w3,w4,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_91 : LevelN true stop_T 7 stop_d_7_91 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 429 [3312602799133325284,16081927533732006787,9465990573362974341,7546547220309242084,12962589529279001572,674961731846784455,4133726292479677919,17459880157487882141,10618918179717898082,17710319666265453234,14390624332310874141,13237700765688509893,1070482869486317170,3107093601673125163,16080842028780538426,11893625729044884357,733558065878150229,454598240393506466,13453902878083310064,13163951018521133818,839848566936433355,13478889312542665376,17319570236445013434,16069013948901132637,14822695018628393365,5695851812810862004,12370064140164379899,13973180379033483232,4299718744125524400,13456674871257559990,12738913560866167130,9898332389799276745,6370030486258909280,13131092369143999320,6770876146988301171,12856770168254868409,8923985974846580663,8279782941990838907,6641537845573957627,15815475838409517916,8897819514919246668,13203271972556183010,6320726854409973683,6773343158945540971,18103138149352602569,18110415541070969871,13903891577861241685,13905059446532607739,5480811459226090747,6770686552437362427,1044952072]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_92 : List (List Nat) := [[w319,w88,w52,w3,w4,w188],[w525,w3,w4,w2,w21,w188],[w229,w3,w437,w4,w2,w17,w21],[w437,w4,w2,w665,w21,w188],[w437,w4,w2,w17,w21,w666,w188],[w632,w437,w4,w2,w17,w21,w188],[w88,w437,w4,w2,w21,w188],[w88,w667,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_92 : LevelN true stop_T 7 stop_d_7_92 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 308 [4264420339467925499,2183050580275957499,13814994939919131787,13551203717932364879,5238782308945739704,12745948802629663502,13236840995409412839,3108094376134816439,13238246105203830395,18157154466538909618,12258493807754750763,2272119832497245064,2272290088705265177,13704191882145387801,4472604054762963430,1289308424158420587,2174070242663260481,4331085274492875233,1962474234226355739,12805336509584826347,9910483922919010741,12820362542706706667,5470495975875029778,13741803203652938571,8140687960849101233,12804210014558104337,13741293579292066036,1088529822059131313,12954339466567283140,2180277342016094898,16221469008487429345,1247014085801141937,16623035479480815124,16293532961005968961,16468328898617875987,24084]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_93 : List (List Nat) := [[w88,w3,w4,w438,w21,w188],[w3,w4,w668,w2,w17,w21,w188],[w669,w3,w440,w4,w2,w21,w188],[w88,w3,w440,w4,w2,w21,w188],[w533,w3,w4,w2,w21,w188],[w229,w88,w441,w3,w4,w2,w21],[w229,w442,w3,w4,w2,w17,w21],[w3,w299,w4,w54,w21,w188],[w3,w4,w54,w17,w21,w365,w188],[w3,w245,w4,w54,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_93 : LevelN true stop_T 7 stop_d_7_93 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 418 [4259960006138145579,16411648870334128414,12817559459890667027,2083789343429998771,6824619256168848155,14893883087182476635,12738917249804452033,13028277877000684750,12809562615578669237,13912379852468634062,2191861295106625044,5237992815566353479,13028264851934023966,16411746104007988429,4270458600745036624,12760587466953332539,1020975896633351752,1495442793120931435,13996127858219445022,10034549240398484419,12819881120619369700,6769239068077947678,16276836853158253033,16356710257510126576,13741807039157054699,18353493054155701948,14114082544984389981,12747415732450168336,17542913898271526095,7268656925202396020,11952548446936096570,13972412459604823232,4284041188923909112,13605288607362092156,2159331778015247567,3543756196647528276,5493811892528669407,13280535679246024180,12365393922071481846,932472773529356425,15352021759771217224,12958413416601116147,4746552243475432190,16135248537434471922,12388253973100802980,12736815126134172569,6381232223575848819,17001365876068088965,4205797692434170335,7915]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_94 : List (List Nat) := [[w670,w559,w3,w4,w2,w21,w188],[w88,w559,w3,w4,w2,w188],[w88,w3,w443,w4,w2,w21,w188],[w88,w3,w443,w4,w2,w188],[w3,w4,w2,w17,w21,w289],[w52,w3,w299,w4,w2,w21,w188],[w3,w443,w348,w4,w17,w21,w188],[w52,w498,w3,w4,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_94 : LevelN true stop_T 7 stop_d_7_94 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 391 [4760079467371313979,12949954890145938235,12947883227831825011,5567608278956131123,17807015494456419315,15336743881332182385,17519267417317041084,8141614353320489760,2178403306068303059,5569367195271803364,16409648978172165151,6115622952987671346,8893320068240112330,6173440771804607859,1097660137192736172,4305998437319101132,14184039591791748158,14182681710917613050,2180274090206282971,13563641950975626811,13458966563174759995,16445832177160272835,16407145735990080433,12991392785121360705,16437718543546060359,9922530227018394545,15126660843307944376,7130939068994417188,4014332104355384354,1041094777492386023,7482558119804892719,10121459591274165885,13579399421333587900,17358897061646007311,700787338761455458,692086540763806542,11212705888974117577,9774464310012076976,12397912282385068984,11244003631583235087,11212724747434372012,9895978172346448569,16072801371590011756,9018561585265750789,4027522811]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_95 : List (List Nat) := [[w88,w52,w3,w443,w4,w21,w188],[w88,w52,w3,w443,w4,w188],[w52,w499,w3,w4,w17,w21,w188],[w52,w3,w4,w48,w21,w188],[w52,w3,w4,w17,w21,w328],[w88,w52,w47,w3,w4,w21,w188],[w88,w52,w47,w3,w4,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_95 : LevelN true stop_T 7 stop_d_7_95 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 337 [4464431337558617147,3725372150060205948,1025497039074208827,6771947937780968573,13310599478607064096,8846576846717287119,2183061416746884679,5601437030652059195,12417583035490073933,13568708291925506007,13529855324577837540,15268245328214684387,12464693962751859655,14535901041897733515,1056969335954389425,4284959178970864027,9993989610437237433,2040233920346914987,13254339629364747435,5653675257103512047,3472340383367700027,8206715214819652068,12578228870276086335,3471799036294471296,13842941279819917360,11952441664395811841,10120551791073369674,12919998536310070771,4268058826386387171,6004766649449417723,3595168130868213557,14068055589542312899,5601559239156506187,5563305480074542135,13529855282179231164,10069199101535961315,6770242909497968819,26541951859025066]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_96 : List (List Nat) := [[w52,w535,w4,w17,w21,w188],[w52,w288,w3,w4,w17,w21,w188],[w52,w288,w4,w17,w21,w188],[w88,w52,w3,w4,w347,w21,w188],[w88,w52,w3,w4,w347,w188],[w52,w3,w4,w367,w17,w21,w188],[w52,w3,w348,w4,w249,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_96 : LevelN true stop_T 7 stop_d_7_96 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 348 [1049876038970624704,15616427325088640156,10579005015651838130,17647555152948333342,6048871675764656733,14607902346203496691,4510558133965478593,14038766171098713755,10504765000518733393,10105506581349263661,14341113902670814859,12887485315913880049,14038035675589886184,15053631996697428417,2200902521088826050,2030309916486147117,16090951981478779949,14785069688230379173,14752819567764836858,10029019169585335244,17920820984143383355,11952425577975892573,14462100447559338958,8614053678968954362,13106732255874340235,13603330274884563427,2183340607916438248,2178487931282095675,11952425576415607947,16499603507708618941,11212187003288347569,16116975825776720569,4967659505235723538,17348130307665758640,5781279421721980996,18157243821623527525,12947924744790932495,12952265545443686579,12745375696397482824,6770224464153768931,12991418948266353675,282552]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_97 : List (List Nat) := [[w52,w3,w4,w249,w21,w188],[w52,w3,w348,w4,w17,w21,w289],[w52,w3,w4,w17,w21,w289],[w88,w52,w3,w348,w4,w21,w188],[w88,w52,w3,w348,w4,w188],[w88,w52,w3,w299,w4,w21,w188],[w52,w3,w299,w4,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_97 : LevelN true stop_T 7 stop_d_7_97 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 386 [1025487779303751227,12364120373266333611,2181442889716724455,4487427647615972327,9995880377897952247,48284824296810667,6770224467785329579,1047872766930445323,10358192163567479620,12330445365155880440,13839082009592638208,3124918063246728970,16437728361990238692,16077363267684228596,13903667283542590901,12749611360668137467,13309184405763965875,18103362173828378851,4305716992675680251,18110657821370977083,18094974801235915895,4865540904619576078,2232393691073035070,10024726346551834507,13903654051255155595,5637252251829087803,12821673165034819323,4675776435175094456,10122372649841916686,8703079232399374535,10104755184400385932,14468879005314952251,16139648241292069832,18121180848488756917,10112142837383117708,18144153284498438971,16096695802886126796,10127676602958674085,13900290962590797756,4306301576285201911,8427286256932340668,10042459579501272563,13531285849099975820,14467747526410974131,13601138313946790087,14361759067969404028,61562359]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_98 : List (List Nat) := [[w88,w52,w64,w3,w4,w21,w188],[w88,w52,w3,w4,w37,w21,w188],[w88,w52,w3,w72,w4,w21,w188],[w88,w52,w3,w4,w21,w188,w307],[w229,w88,w52,w3,w4,w188],[w88,w52,w3,w299,w4,w188],[w88,w52,w64,w3,w4,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_98 : LevelN true stop_T 7 stop_d_7_98 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 439 [14101630747278434103,5562855058111323962,4268075134469779943,17853187786913690963,17429981911227550557,14086359116355969117,8698574168281102135,13222484636853651339,14967924161660303551,13816965279991253195,13067393711392142312,14467748912603313080,8698574550863624391,14101026291873254158,14969064453981582261,12948896451815590091,14718805643139986776,14756254979042817275,14373454233779881932,4270669494569354360,5405972722477712308,14969067639366271932,13971445856511720268,6076398489052766024,4878652352213791803,18175199092587918395,14577588832147860412,10087091111064288491,6771098398014962667,8964351819941541547,17875596085585895236,5034818698187947931,16102354693037960775,14044401185426666817,14183190821269796731,2159691202872792283,14757446867016715348,18090528440420617723,18121566518368783564,14756251715218963388,14158468384477280443,14966742202831887864,8917382057881817020,16121809548180960142,15257126519159706565,18144102378064107476,18090528440625192781,4898785597546286331,14077229841126505596,4592770912466225099,3606109566256060]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_99 : List (List Nat) := [[w88,w52,w3,w4,w37,w188],[w88,w52,w3,w72,w4,w188],[w88,w52,w3,w4,w188,w307],[w635,w52,w3,w4,w188],[w52,w3,w245,w4,w17,w21,w188],[w52,w3,w446,w4,w17,w21,w188],[w229,w52,w3,w245,w4,w17,w188],[w229,w52,w373,w3,w4,w17,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_99 : LevelN true stop_T 7 stop_d_7_99 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 369 [13568534756160224231,4255491784211938381,13241942527357877131,13813358917234701032,10020077938126868408,12355424090858239022,8696705465418760935,5601436761059614510,18103339703900801980,15389326927727397646,17274910680284116932,8632217169829607600,18104734096247028494,13105324569907690379,5148808953838132863,14758212706739960798,17927648986531778492,2181254996191650909,14969886807481627899,14758218892853541052,11235244585382727612,18100776054593155312,2445709434511418925,4284959178669895403,14395850253082659051,16135126493501545975,16913720960199081653,8591649466107998208,16549337244613916731,9646687443817826992,12821676373353347764,13169069254327582958,16971470837057507006,14064177272453514952,7786297614402613983,18354356371898199275,1035467582891944752,16933793450090596587,3705595099387554862,16973706958617884360,12902790310486806124,12420355814523166206,9865995208666442731,13900292213872341727,13170715326045146806,14]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_100 : List (List Nat) := [[w229,w52,w3,w4,w445,w17,w188],[w229,w52,w3,w446,w4,w17,w188],[w671,w468,w3,w4,w2,w21,w188],[w672,w3,w4,w2,w17,w21,w188],[w88,w468,w3,w4,w2,w21,w188],[w229,w468,w3,w4,w2,w17,w21],[w673,w3,w4,w2,w17,w21,w188],[w3,w299,w4,w2,w21,w188,w189],[w3,w4,w2,w469,w21,w188],[w88,w3,w4,w2,w184,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_100 : LevelN true stop_T 7 stop_d_7_100 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 464 [14708452286072102041,16964053256641440716,16135249284248285727,14399098571196382405,13170715325912495815,17856419253963372238,13298761251217009757,13170428490816600762,13172668736496123839,4467203730845859518,13241828564898970765,8970195100954966094,5493050054961589100,12948892212717686331,14827885424738158023,12949046192100724169,15853220701256926275,13478037400049684027,5479925936838892379,15896664676630453148,14375242192225291083,11268041301135466745,10149949020077726822,2116112201308474587,8893320065974000860,12948261341480382743,13674137956705848819,66632383312674243,17514251029388570827,5207999919436811056,908420198846671371,13496403918242749339,12369905329462008763,17432228799586691707,7690659556535024627,3419973157048491643,3396382434704910198,15411086331397660454,2476783385949122419,8130650840624579292,8486951892273645103,7574477016822347311,13219018128645550687,16090671106284637391,17926030064051607253,8206913522962805581,14186256211711048478,4284926885717921724,1025497156954601447,14827492502449284940,13028268092629562301,17499927457236759747,16455579376772349277,18155900943184674244,2178576991078702164,5387783893796578228,279583]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_101 : List (List Nat) := [[w185,w3,w4,w2,w17,w21,w189],[w3,w4,w2,w17,w184,w198],[w3,w245,w4,w2,w17,w21,w189],[w3,w4,w2,w17,w184,w21,w213,w188],[w3,w4,w2,w17,w21,w213,w188],[w334,w3,w4,w2,w17,w184,w21,w188],[w544,w3,w4,w2,w17,w184,w21,w188],[w212,w3,w4,w2,w184,w21,w188],[w3,w674,w4,w2,w17,w21,w188],[w88,w3,w416,w4,w2,w21,w188],[w229,w3,w416,w4,w2,w17,w21],[w88,w3,w448,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_101 : LevelN true stop_T 7 stop_d_7_101 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 454 [14502118203220282315,1760639841794587056,12703329643622948721,18438545479302756796,14443023380431101840,8036384430394047178,17946635578902548728,2291148319577066304,1360029687868161204,1093802490412473852,5752186634533466856,15905972790853884942,9840892443872931531,15411169619603612702,4753694673253219788,3335086535095399144,13596623234384385503,2159131240344568572,11149994269174982180,1211099867782367929,13382935251941372279,14271586586620507756,14920158316237512189,13673983818931304893,14676490087720488176,4464863776351530488,7410389246078344206,13536937507359235804,6770524004033816031,17361605085822409502,17364104218603998988,8019922879077391516,15793664287476397261,5472153987339455387,1097713774251199435,15856009255738622463,13534969456385330630,13536849292001398217,6771927023879039964,13899161566448050125,6769715337156944820,17608500887020225277,18155637056367476164,4313387669644631156,7224028735469761566,11172193773324951028,13093577864454872988,14825204288484651211,1037148087194473428,12957936302590725788,15792957372207357426,7184282777149366571,17320271185446253791,8337209075903986449,77093042986771798,13380723271759096811,17568789985344401689,1020975896637835312,12819132268324527723,7718671811728359907,6779293721527705886]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_102 : List (List Nat) := [[w675,w3,w4,w2,w17,w21,w188],[w3,w449,w2,w546,w21,w188],[w3,w449,w2,w17,w21,w547,w188],[w675,w3,w449,w2,w17,w21,w188],[w88,w3,w449,w2,w21,w188],[w3,w4,w2,w450,w17,w21,w188],[w88,w3,w4,w362,w2,w21,w188],[w356,w3,w299,w4,w2,w21,w188],[w356,w185,w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_102 : LevelN true stop_T 7 stop_d_7_102 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 428 [13500485375449868811,14179034339283344283,13527604701481647540,12748137672627041716,15054335892933557178,7690660161034894259,13523106878543707515,11606596673699986363,13478736222099845345,12745574985920536334,4299581100918525464,7952779367103009054,16135076572202868267,13501332051491203045,16981873235718826798,13454995066638277305,1347116250777172670,5470725363903200043,11212726940599995289,13524638621720318313,12748137672627295419,13540932902681557946,12959871726417296654,12838402704774228666,3319684749206205154,4477109857818829099,1233558717716107793,9085136760806105483,16420101415365704751,13528456703555725253,12738369723162803125,13384960573847482574,12734408217110823150,13244733237488826800,2390019509763493298,13236384273137361643,13069078527120684982,16937498745025679587,16080962419435839035,12876402165624780005,13198686781395158466,6771100208991054642,14711989022280657701,11181167351149610795,17586499143419665213,11172493452099963859,8711614731017718939,17500726665499331329,7349521332411710962,954714712691701343]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_103 : List (List Nat) := [[w356,w3,w245,w4,w2,w17,w21],[w3,w299,w4,w2,w21,w188,w307],[w3,w299,w4,w2,w481,w21,w188],[w88,w200,w3,w2,w21,w188],[w88,w302,w3,w2,w21,w188],[w200,w3,w299,w2,w21,w188],[w302,w3,w299,w2,w21,w188],[w3,w299,w4,w2,w550,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_103 : LevelN true stop_T 7 stop_d_7_103 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 374 [14631891294278642667,16701155482533637918,13380417391431696048,13669744303180026057,2500084793015674749,16103724438190689835,3103299102423566821,8875208046932046113,6771374138851023915,3137938809492334587,12564465382480879323,6695764922920018610,3108248435604544748,12876401748577297074,3110618140019701186,10101148340972124027,14032580615194487671,16697855276837431224,8897707816533867184,13749138093111895519,14057387008871362255,14258232996563759598,16625257689596948400,16768526249273706419,17710323920721209011,17014189295816916573,2044062166403681150,17040368081647181451,8929648416776973435,8929648416790445036,17721314905647016974,12326049450130441805,6773078214209122028,13312822879915535582,6773335455864348159,6668842091054693165,6695986626393038060,17072122460102257900,1034962514303839324,5617658631565602028,12821412675858656406,18329073165817409222,7664560080026984396,8992630029834368479,17045039266603502716,12747200696271449794,8889017676855821235,14067214193774050396,11673322168]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_104 : List (List Nat) := [[w3,w299,w4,w2,w21,w188,w300],[w551,w3,w299,w4,w2,w21,w188],[w3,w299,w4,w2,w228,w21,w188],[w229,w3,w299,w4,w2,w21,w188],[w88,w3,w4,w676,w21,w188],[w88,w3,w4,w2,w21,w188,w501],[w88,w3,w4,w2,w21,w501],[w88,w677,w3,w4,w2,w21],[w3,w4,w37,w2,w481,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_104 : LevelN true stop_T 7 stop_d_7_104 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 391 [16335163612691631659,2489416155888824000,2484617063673541260,16108404157536041820,1048321628623586517,3147556484265687235,2860545198520447666,8264862836239561399,2679393475692802743,16564009369212205250,2500256641619954735,12878257207218506892,14394263206819444322,10100303462051175927,13237700752585069234,14394268994711000562,13983161389778715319,14389718292900498935,3110709913953220037,7268665197331163955,16700567737521272775,3421764350111415312,6771094278295577342,2194304044996176811,2178368121669054946,5252246371181674978,12818011796257516318,16103779558049559229,12815869817942881557,14395395254330241570,7885006129589637063,1348761203869202219,12838393311372948757,2500939313646283554,16297167566107107883,6770835293356873433,14395429481160761291,16335166262614391863,2442110021264285252,16472230046399063102,17716926908684683188,8875235713937892018,3132107492024875819,8875234844744579883,8701208739424941867,2465920001160887]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_105 : List (List Nat) := [[w3,w72,w4,w2,w21,w188,w307],[w229,w88,w3,w4,w2,w21,w307],[w88,w3,w4,w2,w205,w21,w188],[w88,w4,w2,w205,w21,w188],[w678,w88,w4,w2,w21,w188],[w88,w3,w2,w679,w21,w188],[w680,w88,w3,w2,w21,w188],[w88,w3,w4,w336,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_105 : LevelN true stop_T 7 stop_d_7_105 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 338 [8628261036281199452,7740299263012116340,7722384094090001169,14029248766854873319,2511634962440435384,5538114566158056315,7548843609952037772,14143768728617888652,3110669393879326200,12989140117941542386,3160167784459924157,2454776540208214497,16073731839700033515,8893337206715717141,1361333089484611947,17427543101986137430,16335389137276985181,16336515037183819328,4333520829982993936,1247012018412458946,6773060586925133332,3108243174190080399,3106942654823391758,16221440172281160734,14029475768497647425,4963281709756900019,4340383464560683806,2167608607429276129,3110630642637938283,16695376113203817339,4485834483717316113,5743248495551071969,17503185379777700174,14770485249454849885,10614419954926877644,12818284546254305003,13420510415105801423,6164963]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_106 : List (List Nat) := [[w229,w88,w3,w4,w2,w481,w21],[w88,w3,w4,w2,w21,w365,w188],[w88,w3,w245,w4,w2,w21,w188],[w3,w402,w4,w2,w17,w21,w365,w188],[w3,w4,w2,w17,w21,w365,w554,w188],[w460,w3,w4,w2,w17,w21,w365,w188],[w403,w3,w4,w2,w17,w21,w365,w188],[w220,w3,w4,w2,w17,w21,w365,w188],[w555,w185,w3,w4,w2,w17,w21,w188],[w681,w185,w3,w4,w2,w17,w21,w188],[w216,w185,w3,w4,w2,w21,w188],[w3,w341,w4,w2,w21,w188],[w229,w246,w3,w4,w2,w17,w21,w188],[w246,w3,w245,w4,w2,w17,w21,w188],[w682,w3,w245,w4,w2,w17,w21,w188],[w229,w502,w3,w4,w2,w17,w21,w188],[w229,w3,w4,w2,w539,w21,w188],[w229,w373,w3,w4,w2,w122,w188],[w229,w540,w4,w2,w17,w21,w188],[w229,w290,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_106 : LevelN true stop_T 7 stop_d_7_106 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 505 [16952810666125368753,1347775549798924513,1933991535732711182,5859497913513077518,15785413747282932405,4552562129440070443,16739306730167522884,2179978304180171233,17716990567054537655,1503936727664103769,16964698919424409008,16999793468181983967,16999798101658346719,12786761367665994619,16356705875587173982,16999784566951504875,1504007859362336747,17874554630669465014,17703979081292033885,13789454397826091954,16072523195759988555,14263708486557482229,17754047263180453298,12823363020887370333,12933176349672317685,14098223261791141851,17716936036500594164,495114956363325247,8418203751076574001,3311037855972897458,17930482743709217679,6655329653084098141,12836023438663739259,2195433100002903986,16657445216114844866,13237700765720889265,13390093526953307762,13743103289560316850,3665731958649044155,7924019634901179903,17853120904210271008,13598860686892654484,12988359108551638715,6985289411096985269,1576061731561257755,5795562923747245753,8626018122751994635,3522586481001975275,7976124223580737835,6773061784295356703,12910433308519872172,16047225052465115826,13741897396795866809,18005023721104543310,16074843376224788589,16848880986718728514,16046535139368287920,13374824041573753016,14470979016501609926,13742672478622768823,16982246173186110158,12532247737199740383,13477896872474644203,14656167917416082203,11627729878229770059,191093261340651]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_107 : List (List Nat) := [[w229,w290,w4,w2,w17,w21,w188],[w229,w541,w3,w4,w2,w21,w188],[w229,w3,w4,w345,w2,w17,w21,w188],[w3,w376,w4,w683,w2,w17,w21,w188],[w461,w3,w376,w4,w2,w17,w21,w188],[w3,w376,w4,w2,w405,w21,w188],[w684,w376,w4,w2,w17,w21,w188],[w376,w4,w683,w2,w17,w21,w188],[w685,w376,w4,w2,w17,w21,w188],[w461,w376,w4,w2,w17,w21,w188],[w376,w4,w2,w405,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_107 : LevelN true stop_T 7 stop_d_7_107 := levelStep_fast (nl := 1135) (nx := stop_x_6) (decHints stop_P 375 [6582961927351285263,13098093590775511531,2300055652313198262,18353029592075952377,18286268065322560352,15798323675074980704,13236561900719532907,12876555829896525237,3103309082232603326,17792363024497437483,16135268180176022320,841806661138169541,5461570286018808667,14415797558930556383,12882183670671335922,8879898140485743413,16473936484386282575,6655329718426078737,16222865585010395003,3544634933860451377,1020964357619060494,3797397553970229523,2207744011411469100,17429956377828192271,14063668577591889664,17492893681243160818,12802758113529441037,14034538899500372658,2246246159510271154,3524122972727075534,1238739156304191404,12910777768663377203,3522598032324169268,3678926385101422366,6196129221026023596,3657849858490846205,17849939087271472428,5747997406275955396,1085930322040684796,17522441889431674840,4472605554524852333,2167008989460738532,3102439257059480292,21975603378793245]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ ((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12)))) ++ (((stop_d_7_13 ++ (stop_d_7_14 ++ stop_d_7_15)) ++ ((stop_d_7_16 ++ stop_d_7_17) ++ (stop_d_7_18 ++ stop_d_7_19))) ++ ((stop_d_7_20 ++ (stop_d_7_21 ++ stop_d_7_22)) ++ ((stop_d_7_23 ++ stop_d_7_24) ++ (stop_d_7_25 ++ stop_d_7_26))))) ++ ((((stop_d_7_27 ++ (stop_d_7_28 ++ stop_d_7_29)) ++ (stop_d_7_30 ++ (stop_d_7_31 ++ stop_d_7_32))) ++ ((stop_d_7_33 ++ (stop_d_7_34 ++ stop_d_7_35)) ++ ((stop_d_7_36 ++ stop_d_7_37) ++ (stop_d_7_38 ++ stop_d_7_39)))) ++ (((stop_d_7_40 ++ (stop_d_7_41 ++ stop_d_7_42)) ++ ((stop_d_7_43 ++ stop_d_7_44) ++ (stop_d_7_45 ++ stop_d_7_46))) ++ ((stop_d_7_47 ++ (stop_d_7_48 ++ stop_d_7_49)) ++ ((stop_d_7_50 ++ stop_d_7_51) ++ (stop_d_7_52 ++ stop_d_7_53)))))) ++ (((((stop_d_7_54 ++ (stop_d_7_55 ++ stop_d_7_56)) ++ (stop_d_7_57 ++ (stop_d_7_58 ++ stop_d_7_59))) ++ ((stop_d_7_60 ++ (stop_d_7_61 ++ stop_d_7_62)) ++ ((stop_d_7_63 ++ stop_d_7_64) ++ (stop_d_7_65 ++ stop_d_7_66)))) ++ (((stop_d_7_67 ++ (stop_d_7_68 ++ stop_d_7_69)) ++ ((stop_d_7_70 ++ stop_d_7_71) ++ (stop_d_7_72 ++ stop_d_7_73))) ++ ((stop_d_7_74 ++ (stop_d_7_75 ++ stop_d_7_76)) ++ ((stop_d_7_77 ++ stop_d_7_78) ++ (stop_d_7_79 ++ stop_d_7_80))))) ++ ((((stop_d_7_81 ++ (stop_d_7_82 ++ stop_d_7_83)) ++ (stop_d_7_84 ++ (stop_d_7_85 ++ stop_d_7_86))) ++ ((stop_d_7_87 ++ (stop_d_7_88 ++ stop_d_7_89)) ++ ((stop_d_7_90 ++ stop_d_7_91) ++ (stop_d_7_92 ++ stop_d_7_93)))) ++ (((stop_d_7_94 ++ (stop_d_7_95 ++ stop_d_7_96)) ++ ((stop_d_7_97 ++ stop_d_7_98) ++ (stop_d_7_99 ++ stop_d_7_100))) ++ ((stop_d_7_101 ++ (stop_d_7_102 ++ stop_d_7_103)) ++ ((stop_d_7_104 ++ stop_d_7_105) ++ (stop_d_7_106 ++ stop_d_7_107)))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_13 (LevelN_append stop_l_7_14 stop_l_7_15)) (LevelN_append (LevelN_append stop_l_7_16 stop_l_7_17) (LevelN_append stop_l_7_18 stop_l_7_19))) (LevelN_append (LevelN_append stop_l_7_20 (LevelN_append stop_l_7_21 stop_l_7_22)) (LevelN_append (LevelN_append stop_l_7_23 stop_l_7_24) (LevelN_append stop_l_7_25 stop_l_7_26))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_27 (LevelN_append stop_l_7_28 stop_l_7_29)) (LevelN_append stop_l_7_30 (LevelN_append stop_l_7_31 stop_l_7_32))) (LevelN_append (LevelN_append stop_l_7_33 (LevelN_append stop_l_7_34 stop_l_7_35)) (LevelN_append (LevelN_append stop_l_7_36 stop_l_7_37) (LevelN_append stop_l_7_38 stop_l_7_39)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_40 (LevelN_append stop_l_7_41 stop_l_7_42)) (LevelN_append (LevelN_append stop_l_7_43 stop_l_7_44) (LevelN_append stop_l_7_45 stop_l_7_46))) (LevelN_append (LevelN_append stop_l_7_47 (LevelN_append stop_l_7_48 stop_l_7_49)) (LevelN_append (LevelN_append stop_l_7_50 stop_l_7_51) (LevelN_append stop_l_7_52 stop_l_7_53)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_54 (LevelN_append stop_l_7_55 stop_l_7_56)) (LevelN_append stop_l_7_57 (LevelN_append stop_l_7_58 stop_l_7_59))) (LevelN_append (LevelN_append stop_l_7_60 (LevelN_append stop_l_7_61 stop_l_7_62)) (LevelN_append (LevelN_append stop_l_7_63 stop_l_7_64) (LevelN_append stop_l_7_65 stop_l_7_66)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_67 (LevelN_append stop_l_7_68 stop_l_7_69)) (LevelN_append (LevelN_append stop_l_7_70 stop_l_7_71) (LevelN_append stop_l_7_72 stop_l_7_73))) (LevelN_append (LevelN_append stop_l_7_74 (LevelN_append stop_l_7_75 stop_l_7_76)) (LevelN_append (LevelN_append stop_l_7_77 stop_l_7_78) (LevelN_append stop_l_7_79 stop_l_7_80))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_81 (LevelN_append stop_l_7_82 stop_l_7_83)) (LevelN_append stop_l_7_84 (LevelN_append stop_l_7_85 stop_l_7_86))) (LevelN_append (LevelN_append stop_l_7_87 (LevelN_append stop_l_7_88 stop_l_7_89)) (LevelN_append (LevelN_append stop_l_7_90 stop_l_7_91) (LevelN_append stop_l_7_92 stop_l_7_93)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_94 (LevelN_append stop_l_7_95 stop_l_7_96)) (LevelN_append (LevelN_append stop_l_7_97 stop_l_7_98) (LevelN_append stop_l_7_99 stop_l_7_100))) (LevelN_append (LevelN_append stop_l_7_101 (LevelN_append stop_l_7_102 stop_l_7_103)) (LevelN_append (LevelN_append stop_l_7_104 stop_l_7_105) (LevelN_append stop_l_7_106 stop_l_7_107)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1252 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w3,w4,w2,w346,w21,w188],[w224,w3,w4,w2,w17,w21,w188],[w3,w4,w2,w17,w21,w188,w227],[w0,w4,w2,w15,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 315 [5538261289934749195,15798188653447953931,3095868187334392638,17502992404552838075,3125176177723172728,3317845654016686223,13500414386094455643,912994227750480827,8924862654191046134,1011986369334125023,18305807834514404534,13527330799119601412,13527607901193485242,12807025385057008561,12657642432712325050,12350747375154473779,13237059498873319654,7475368166821968119,13170179747805046771,5623688576080786400,13495893194005220187,16103670766141942589,9204086487174069840,14680533882067726780,13500608315143207867,12392687347284298683,3372027300491477375,12739761665995488911,8907411861720914364,13597718264291311503,14653865179401735357,16191864301877120814,795743013615438738,823083459398721721,13356437738613958926,16192104958505197205,15190897924190550416,14988774370406243986,4548226584624696834,360509800693]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w169,w0,w4,w2,w17,w21,w188],[w0,w4,w2,w17,w21,w188,w191],[w0,w3,w226,w2,w17,w21,w188],[w87,w0,w3,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 381 [13092491473062059787,15207067607391909297,8133343628911910386,16191420922760166185,2161023769126337776,12541319957355475915,1007132908604088501,17418454471024450504,14963803047480432397,12660145337426209528,12461467929973733915,4331885331084228527,13969890899359702512,2492476273540734454,8140750967321522723,13555258374017413362,11028735704224497279,861861758094543627,13020153589391789934,2015657679579377840,724500900421169594,2016519693187812858,12806578871814779322,13614436580945763237,14916186728842592271,17306489976446258957,14119358836942777600,4549414018489511154,10732094933721643820,9015633410315581775,10168561374562941263,13498711654675451403,13383497063922908085,7763004644073913270,13582608791219019451,7751234514755232491,12257406898599046779,2016519693194164431,8915838195333831082,7718812481697332155,13473285382201588107,13239633886006975161,3024086574963341238,12746789714337712883,3340381588748166577,12805623474304211899,6608218518719245046,10498378624906541851,3322300187672275774,1016558911576060383,16623324134698983019,17086080829029266370,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w0,w3,w4,w54,w17,w21,w188],[w0,w3,w4,w2,w17,w21,w163,w188],[w52,w0,w3,w4,w2,w17,w21,w188],[w52,w0,w3,w4,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 414 [10019434470385037801,13310590508329569083,13453847843914359795,12790130078963968250,10055199427199074538,34615715432687792,11149110268188822479,16771320249871625662,908242317389023729,13308391621495921563,12325132869857620915,2158257331250109339,692060009855895582,3461861494666301067,12360989613902455263,16815198257058392985,18157122315419990320,8933887579836353387,11182454573845509017,13454986158642338571,702573683753925305,4303658997083867949,70308918382343865,12736401412579135388,868237851156396474,6535765090068048699,10419835204976167013,2157240211827691565,2206342565291101996,13369948880840327391,10060084563445747352,11217060327956675342,1070372068977139612,16275897659810421805,11006726814409141141,12747721292918004750,17148365475320561370,12948903191623989495,15612657141292547802,16856297127979768062,18090888096257071792,270742850924244363,1006989845694566381,11218373898353478648,16108138614453041579,11096798807076093824,71979252638605791,1053460898245363]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w3,w4,w2,w17,w21,w188,w189],[w0,w3,w4,w2,w17,w21,w189],[w356,w0,w3,w4,w2,w17,w21,w188],[w356,w0,w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 371 [905480513140665241,2281936925134336268,14685019349852056244,12325027593606384555,12365647676033444619,11037637326113841052,67559225127135408,50341964697963983,13308394081755959307,6599384632623054490,11284272176038713739,10046276685970275211,13819840880858336107,4509119450114359536,11212196958935226795,13221082728781057177,4751555664374631288,13383213412188032683,16802244774466591178,2158033661969610929,16837778753493663836,11311756434975135923,17428837364029692702,702808634454358448,16553420993918530015,13310589607008246448,11146946941293902278,10020081121785256716,13021237716366109457,5452640665113001146,17297916092142905675,10511571886117252125,14540321938660363022,11457423433981802905,14607912131686768125,1011550743636327097,16843999965236343529,11212196211084435089,13225796309360357577,1057171569231599800,10018460453944639126,12704629793123131438,488]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w88,w0,w3,w4,w2,w21,w188],[w0,w3,w4,w2,w17,w228,w21,w188],[w0,w3,w4,w2,w17,w21,w188,w198],[w229,w0,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 415 [13237752620048440187,7727749400461424573,7749423354372389739,10020081522802850574,2196481956549736375,13019828421829950293,12856388148796554007,10025851872779677926,17449691397096338658,14319395915418362604,13237142222118827955,13814986400601651126,13312562127733496319,17492758853391169535,1089247196076892112,5425442347245691581,67757343378570511,17633375282032283403,5425431261479947216,6049811841100729615,18234806408300383503,17298056792419450624,17501005542196371408,3023529114062180260,17999089528303976399,17849656168408944457,67804189156409252,3548141828410585103,3523278432445697835,12901488896194095091,12618509121483396400,5264130927204967411,12901468572154196963,16093910070230977328,17524791338683200912,12924129558327440290,15707605431809536821,11888643057400756537,13237965427705449971,4094303129480935350,13686966543182400459,12734157403922938076,12735249420008093904,13166727182035563963,16776805877884041143,17489959215102237936,10164159085462498108,5444023791972497398,15623004207990017355,17869860209375841784,16126279728148074381,14626496281981091008,6483735264091942317,13816513669065928719,16121776134803103216,3675209914145635264,15]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w566,w0,w3,w4,w2,w17,w21,w188],[w3,w4,w1,w2,w176,w21,w188],[w3,w4,w1,w2,w17,w21,w181,w188],[w169,w3,w4,w1,w2,w17,w21,w188],[w3,w4,w1,w2,w17,w21,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 445 [3800741076487834443,3746746345329832779,13527459668858440459,3943344783155502137,3463002266627411579,1020964357619060494,3800119669882695955,1089363973863584556,16403510960015281968,16190457351446135025,13165113210987132595,206934732933296304,14318835139490341042,12949739450546120373,7771923557922550710,7755452246670470107,17791665403746234638,12971175464059744301,14390627767853495751,12745383508979952626,1165854007802048689,13766292333477703179,12804219843430625459,11652415004987472555,12257421192244994490,6581371634105799093,1991077410738230715,18095191762219954656,4569779400807055405,795831084799997623,11542157531336538911,11593868235417263916,12805340907641219771,7741961540346795445,13884798543038937963,12817441128787679474,2237738949985546417,13410327757107278011,1991077138254404513,13410405891398807994,1081110398505065377,792965582682005031,795326097113422622,13024144088326074891,11651006517791080672,13094967684584552987,12876103083338347963,14648884792752454162,6578434261312588571,6578452542839806923,1021260523544520944,3310729427128384363,18159322602908344113,723889]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w279,w3,w4,w1,w2,w17,w21,w188],[w319,w3,w1,w2,w17,w21,w188],[w3,w4,w562,w2,w17,w21,w188],[w564,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 307 [12374218710623914796,6578452130515630923,8897823755181603419,815483528343923819,12952083195667094318,13410490100776878256,1347333970342093025,2002777245245743546,16348612023627856587,12807034524908909248,7757088292022756784,13455537092267807455,13432948092667933157,11653804806474150118,13428427230637954490,3355716857695089381,16623400212724454111,12881369016430359233,800420323466828709,12747080765840202682,16553573761788525217,10789092380610812825,13026293352161196300,11593871581414604214,10513289094517013067,12839317504280157998,13023489966064230886,14510135430533073836,7731672362151156624,5506613559542143947,1360029211524254540,16625719082210485690,6799207200064250288,7778535823285050219,2218900686905979881]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w52,w3,w4,w1,w17,w21,w188],[w88,w3,w4,w1,w2,w21,w188],[w3,w4,w1,w2,w17,w228,w21,w188],[w3,w4,w1,w2,w17,w21,w188,w198],[w229,w3,w4,w1,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 423 [1052068701766877680,17359439824266590619,16856292047373750017,3471704360037846515,17356923475686592139,16099973620671246376,17959114616344254482,17359547978391064877,3313825651119327595,1360001275346717665,8913170269615566335,13669241487404544604,16623323567022256358,4497731215041087408,13035308353273424763,12949739450537535160,13072637667680105398,5659642310723047654,3179132186225611487,16342735305023814431,17347337089257836016,16339643147779519021,3196354158943473137,212446286927674203,1347334799284251692,13415279577269580986,18208832530808157365,14484131978379315970,8893250280373551858,14036262922777230187,2590453737490002418,2282495922386760111,3310351468135984635,1004935300931072834,13491955392764980397,12876140464983227227,17455719120741539602,13452808765380971299,5718203690093534037,5716474283567476965,12821782842989432725,12469899057612268255,13237973898327359007,12822534424636815286,7074575276149902892,18159322397721174751,13500485166875513389,13095541608680307403,13166557116428365493,15150023327705642935,207074447861537496,3543752445667179222,17492757117065024959,4409292113627163952,1032105048230935944,1085027971367622188,16069456933166560435,2282671772234600738,3220631319849610750]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w566,w3,w4,w1,w2,w17,w21,w188],[w3,w4,w5,w17,w21,w188],[w3,w4,w2,w20,w21,w188],[w3,w4,w2,w17,w143,w188],[w3,w4,w77,w2,w17,w21,w188],[w3,w4,w77,w2,w17,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 258 [3220687235873451019,3174575035017530156,5430034021531040443,16069391893392022363,14389782259735645218,3180652697136318389,17492763870152016684,13970943058970948577,6174981731810723978,12824878774269725484,14636432899909534799,13095307396244432306,10586193496789870009,6813140153230130843,15802246926684593755,2223404218806127835,16684696318993194587,17450870994321718707,1144109905455624927,6799122301388711344,16623882706486632043,6560898081416224337,13334046450931952606,7713709284599717785,3665767211845045355,5431593715200015794,9120324384186920115,16623887124297626335,7054526195933851127,3665763189405463263,12686605738583899961,3665682237970889189,3312041502655277979,4818837505173544915,33445960083120]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w3,w4,w2,w17,w21,w188,w250],[w3,w4,w2,w17,w21,w250],[w3,w4,w572,w2,w17,w21],[w13,w3,w226,w2,w17,w21,w188],[w52,w13,w3,w4,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 289 [5406569202407128667,13165681669950869003,7711005179145745845,10432281928449321246,13456525251312667035,13165366128827221734,4818621576866823357,5831235502701673653,16553361969492221531,6799155803190572725,11212138080199319147,16625393025738840985,13493593499943316977,1866104194346562021,5448031304589979227,13807805636992493678,13334696313967326645,17646710091156993253,12371922226627154989,7757088283438068154,11653657403197102862,13523096806722286569,2205992918807865018,3311196798679395947,3312684695927100404,705306582633265429,13900675307828802281,2206440115383600121,4268173819182029115,16083249244249870825,4818609906189374514,10055305221733097112,17081819342046137325,13108241484364689897,16768118431230588136,17749494638356694001,226605]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w88,w13,w3,w4,w2,w21,w188],[w13,w3,w4,w2,w17,w228,w21,w188],[w13,w3,w4,w2,w17,w21,w188,w198],[w229,w13,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 378 [13281923903274081131,2722345395751927222,10024567865255681147,7736193897047419678,17561424694583458667,7743776192589451821,5993717943688189214,18068278337720431327,3345041962245526573,7749405773300020914,3831988138283545134,5971547439330775775,9425403736857979961,1020958224265522190,16081277140051104044,7256621461778315858,14174854287187830060,5425479427631742130,856232322655005740,14429301007055895823,3223440144870387938,4576765733620009230,3234138371567039176,4548128485731962156,3595013743417656114,16515563168150511403,3525389745229001520,13068132432876358475,16367190331582444341,2590202369778856113,6603327305353646303,3311135231648684987,4163922248882016085,3737158606907003615,14077187793159107435,16047932669275479602,6623611486849019384,17667050547001101147,13500485166875512205,3200787730193304009,16757117601998254892,3310911885032020176,10164159085462498051,10164285216740552182,12483570991530593099,3529364992140959518,7290756323463582479,12514907407062094559,12441165549665823]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w566,w13,w3,w4,w2,w17,w21,w188],[w354,w3,w4,w2,w17,w21,w188],[w3,w252,w4,w2,w17,w21,w188],[w3,w4,w2,w17,w21,w188,w389]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 390 [3796643196652182347,1598200833318957899,13488533444074605363,7753284472568136602,13899070983235815347,16117310940301233714,16515563160157230560,6065782120135783216,4554032087727125451,3328943247995232968,13524522899187940140,13525659541093071801,12807036350544853949,16984394621251204283,11653678092105005985,13448227199545096731,17792516731944221627,7124534816489031213,6808173860156074677,1971198996432908246,12374517505586830091,1980206676718590747,12734966854794272638,12739188816224564657,13024885982077499825,12748481914406944183,13020395469265810609,13239380802375105211,13524797570885602225,8515739211037127099,1016875755503332123,10821578583174814891,16085762878515977387,14390060496860986080,15906549381793146803,12808724130521267135,12747352672814412209,14635342866808698081,13500607834367970123,4376121681164090283,14680533138121931643,13500607559228963771,12329918427477822219,17058899673947511836,12739761665995485634,8880107938576058812,15837836278440446780,13718773481582841035,5831235505151144684,3771]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w391,w3,w4,w2,w17,w21,w188],[w167,w4,w2,w15,w17,w21,w188],[w11,w167,w4,w2,w17,w21,w188],[w167,w3,w4,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 296 [13383485064591621051,13527604692674918843,13025760029464837565,13476790969038491883,5655182661769743291,17055539568645415354,17792236600419412913,17356727464063870765,905470597066254259,11050585303848753849,2065933001749695579,11147228276904963755,12352978722110544219,16802189794830508217,15195213909982368464,10086706965196754946,852008395274530590,16192042329680427275,8277490820358998928,16190756267667959283,13452789407780768915,6814204285143396794,12963943024147491211,2238848868597572328,13225697765093004017,7731672826443707319,1949631257123716059,16695327266541604475,16190491286972533520,795825614020982450,13308619278214280575,13237970150096352951,13236561679979361975,12684590354473203383,12684581901972987656,3314015313334840823,219000306065319]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w167,w44,w4,w2,w17,w21,w188],[w167,w3,w4,w2,w17,w21,w181,w188],[w167,w169,w3,w4,w2,w17,w21,w188],[w167,w169,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 368 [5887750742790052619,12733277794402446875,4470802561498144949,853201166190477535,8277455593839401742,3311801930165141006,16190933037643464183,1991077138114681760,13068245089827008741,13410494498102139829,12829360061087330481,16120650258542744288,12804219843430625666,1971199342704049067,16140066573992664586,7781493508561437314,18433427577847376763,1101180685756872749,13068238534278359992,13410489202340377013,16262750161275067297,12807024303262014368,9286299328139993317,822887125802727099,9295077066388541195,792827108779560459,1004877810192216587,9430289181576137656,1016583961595932855,13262520401317010954,1993831157152477666,11592465215713031515,1953332684094814747,12421736032011138469,13583664735872709343,9430271000486195637,16100632748077478622,1115495425650666368,17479278403016253623,16093945271844550957,11653657367200638610,12074958860704195002,17295809395232903903,3310163157558729005,3313966387500867513,8138183609500430569,11736137022445420767,16079837654982209009,17699954995211785122,16607789]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w167,w3,w4,w2,w17,w21,w188,w191],[w167,w4,w2,w17,w21,w188,w191],[w429,w167,w4,w2,w17,w21,w188],[w167,w279,w3,w4,w2,w17,w21,w188],[w167,w3,w2,w156,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 437 [3110599451917290267,12748760034813025185,13597973338251375793,16192046727912274869,2355576166437401008,17346054727794734463,17501189924677425197,16265343385593645952,1971375264569735840,16071386642902806619,16103583070414580112,18436227105842657442,1984541222446562795,3904051446603231674,12805064588541409819,11939522799352880033,18019449366783941403,1007285751839857425,6985569124868561817,6565045588455022842,3598412154995585466,3310461290783845872,17874522638263578858,3247640884001377069,3310924122788068415,3188305286178553627,1108158253707837307,1097521454601175286,813794690424856822,6560349767900797742,17789420511310122507,16193133222824729389,12876039515503964592,1966716358489125553,1991402174736452366,4469456352904854126,17730532051543592434,12805339803834388320,12805339808129661877,13407975514376282336,2002725018446535585,13517851084060576587,13330826127599360795,17874784176393664438,12685244986246789933,9291124557774266544,12253762017547718155,17874521029523542512,868790971332791085,8554234002949253979,13455553622875486059,818281407221250993,1958620653463215707,7735941371872223038,12962964916065724734,12953169146466985398,949997773717172710]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w157,w167,w3,w2,w17,w21,w188],[w167,w3,w2,w17,w21,w188,w259],[w319,w167,w3,w2,w17,w21,w188],[w167,w3,w4,w54,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 328 [13334191721182596249,12747837929650073232,905476110976718520,8698574497169447865,12819811603267369835,11653264906756012214,10861171233469348379,10046157002424358585,10046276687530519435,1034652472461884719,1965308846472082409,1998220871744560059,13165908375501495115,1979664032397977265,16550928401892249371,4510833173417027251,12819131039032618587,6988094444829848293,12890911886122284559,13525629871190685115,10426655231612074928,13527606814572260283,3367403600443289079,13505056939185880667,7124464518024641323,2210023538334940087,1993436187844916921,11652518309148569082,13378975781880556302,12370150928275942906,13238250529743822699,6986788918498080694,14044770767072040975,12950302538157242544,12360887611461161194,13310645621893278492,16111959671651076872,9120036473103452818,10642251448172603787,12889054245121067838,1090840821726]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w167,w3,w4,w2,w17,w21,w163,w188],[w52,w167,w3,w4,w2,w17,w21,w188],[w52,w167,w3,w4,w17,w21,w188],[w167,w3,w4,w2,w17,w21,w188,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 444 [8336384709634927513,2025682010549957559,11221733989427162043,12360887600278186907,792844434735301353,10381343335824294064,1052357265949559566,1048099817209911597,10046276687796894715,3278885648426695675,13452755370043953439,795936169815357873,10787731940086829067,17499183547241904429,13891804647511764241,907961011522878128,12746783072267483916,2205278012608463306,17297916090312043920,16794469368978192685,15053716717528914097,18090549781153521298,16076895928848556027,15000415013744787906,13454955443208913394,15068812418920464312,13312322579406066162,3313158081821241795,17420422173303774294,16076877298638226989,15760377850583760226,8587801233323789982,3310210657311240443,906032319753682407,7723093824594485983,1006752088964247839,12889190780796320059,4255330700064848569,17564847770048396283,15069039456844205101,8948079351486492159,12365490450133129725,12329917997002824603,12379211937321036572,13523108238176537547,2065915947249277867,10018700306783251227,3311851072295661582,12685282446727569658,12334964350051805440,6610065537644599723,3283918877308590475,10046276685970275211,10100994656788253547,15193670556222866143,630738]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w167,w3,w4,w2,w17,w21,w189],[w356,w167,w3,w4,w2,w17,w21,w188],[w356,w167,w3,w4,w2,w17,w21],[w88,w167,w3,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 347 [11077055804654399977,12328805789579971340,11173055862546308110,10398418709485689771,16154001782999214381,9120035729318686194,15486061688531642763,12887553647511529650,13454980777150888889,14041945258690591417,11146661662901186571,15192533496460029371,908233892579635935,12329917997002824603,12329953816396671772,209887197529877451,17874506516274351755,12891988303017937709,13371982075529894586,18285423181985005496,12811256301611904045,16793363153067620794,14040466518587579058,11076898612634882777,10049984376519838107,12362874566345812657,17501039326643402985,2201044813844384301,12839335768450915195,13238252728862814951,16695097470433158840,13225730131168557232,8869755661454102759,2370784253434559292,16090843264410880875,2428248486935654818,8893337727117527822,8897771921130355563,16139770264282696555,18125857700979798978,71227660325339871]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w167,w3,w4,w2,w17,w228,w21,w188],[w167,w3,w4,w2,w17,w21,w188,w198],[w229,w167,w3,w4,w2,w17,w21,w188],[w566,w167,w3,w4,w2,w17,w21,w188],[w3,w4,w2,w15,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 483 [15891193181980535852,1088546523573301937,5425460668234707384,16586190883557958998,1093478558966747083,3183160917119660749,17874537529205768415,16105136940793933101,9293356910716518258,1005077734407089934,9294222058145430316,18064746800214924219,16946467987451293568,13166192937284006175,14952231975302991351,4543710910393319665,12876140464980567026,18436099763283688722,18283290450901837357,2016798263160937403,16073893661111428083,9430535408042310258,819925677710901210,18434309555178245117,1941525405968059693,6609983488036895279,3314597786103405499,11518479611981913948,17843082700812114221,12803571002054389530,9295385374873794486,13532187806107439101,16990704578332453819,7867208765845519291,13524509323420235279,13237971758391997877,1945505289872668343,12771513916241849773,17767246873740317362,5445398323976424395,1292849398298807627,17330659567783867103,16094226776617596973,16096135615093798562,15118334296040011954,12493262111996178666,7795151645796446943,18357480892994667231,949686122251931495,5457038390910244879,9292247320805619727,16104078385974328251,18136190004001568978,1124698931160046464,13373455782061667032,17777598953898606838,14033991455013449600,15072187971959178034,3185378355130127711,3226598223486579395,17874647282517561132,1117170127125426130,18437692958716190680,12695097048280076160,824353032019604448,1011976074249297675,15194929068235796967,16703057117752517563,16649257097132411809,8413541295461397432,64088588446185435,16100715292710211131,8126365138]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w3,w4,w2,w15,w17,w21,w181,w188],[w4,w2,w15,w17,w21,w181,w188],[w50,w4,w2,w15,w17,w21,w188],[w169,w3,w4,w2,w15,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 416 [792827246216785931,16131061585089000971,17361576723533051905,2012315117565587211,12369701318634176954,16150102572845938944,17992102272318611954,148060716579986337,13838613829989228684,11671554269673904560,2243533679646273691,4283972313857011194,10308636127203402231,1084821118114098284,13835550644108663823,12690051032841956097,1011933335127192010,29275455001583456,729490783545391647,729490832377913100,6946504390039506790,2233895374375092703,14564372957555067594,17753295979828480704,11672238877755550881,17774771641072673503,18070145997120920993,17783248316020094625,867975567451647137,16190452802471603723,12962168332710814197,1991066718933066208,1991077135570967456,6773976849834549690,2386342176235588127,2261335474136163296,14280301842808351786,12365102963938995306,13889114496505066252,868167482343136080,9273109233303532470,49555036320590956,16864732593855532555,3310176107455766272,7124730553917512798,6126318287074494048,1111876693169407494,105]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w3,w406,w4,w2,w17,w21,w188],[w3,w406,w2,w17,w21,w188],[w10,w3,w2,w17,w21,w188],[w3,w4,w2,w170,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 247 [11221013783764571577,4286084595475790638,13972897130620787470,13525352858500917680,13025751199011552701,13294113709153276139,13357178822345830020,10586192409727274651,9778128127799094939,17560574989447117662,18081158630966279469,17560574989351538221,4268246122001829421,16766389021925629883,13289730971385653681,13107935820019644857,16841463409512659941,1949561441123283889,12819599890732536543,4287034979851153897,699149063867785006,792844692200890011,1009056662578465792,2205367110826068511,4484277959738985392,16839170167112892896,11171664532154724544,13669468046727166110,16738614181301042611,425834453716415666]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w88,w3,w4,w2,w15,w21,w188],[w3,w686,w4,w2,w17,w21,w188],[w3,w4,w2,w687,w21,w188],[w3,w4,w2,w17,w688,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 210 [14879861145256980711,2442986325015586779,16661944780192451579,3312994621645791010,8350920752742134318,13703877211477981982,10028639918649716283,12949229071184578738,13682744062643517299,16406945749829768115,6560350524087024448,3358346165627849739,12736718167074188811,12951705692346041065,13525923012103422909,16407714829745802113,9123047002612440723,16839487553609084475,13028277881296236722,2223404492341871584,12821099326524328827,16744061514742143865,16842302286216683697,5974501991719887793,533394201345691]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w3,w4,w2,w411,w17,w21,w188],[w3,w4,w2,w411,w17,w188],[w11,w4,w2,w17,w21,w181,w188],[w88,w11,w3,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 301 [12732496053465460235,796024041473355968,796906212437134092,1998368884735916110,13448843281768888923,908353292226699697,17791946145504740399,14178373671553609538,15842290396429136820,5417413327827192891,16735145261812121147,805752113361772729,1012053039897566990,16734878255218826907,16077353409593932209,13411506433883878642,18041294811240984800,11664527952259518253,13448230786849421851,6858413096363473569,1991077732162386459,13835943103338405920,865548906182799610,3053174879572397996,6907799646720959026,16191246799357289258,14074580001746908000,16085582278501921014,3310759793561139186,7714168419867420559,6133405110710767163,17500758551393711419,10025594290647536563,17357451803891278475,2194348261613166501,4268091322936273074,1982951]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w3,w4,w2,w176,w21,w181,w188],[w169,w3,w4,w2,w176,w21,w188],[w3,w4,w2,w176,w21,w188,w191],[w4,w2,w176,w21,w188,w191],[w429,w4,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 463 [3310955726932740875,12813832442979683245,837438567494045872,12257568631518509582,12623011239432006171,3310663259874028315,54588691198360255,8078645193432293149,16077071242405558045,17365649261183569394,2323278862808449085,2097870192133791517,15974914656104619340,12848837847557209521,3892199819115090144,12769679525233373469,7717880152211894736,3415702923596203962,15842312132845946051,7495079608046367939,6281944102111609823,16190951798871113227,1991077079761829362,13410499351220560314,18087545721155754913,7353538024489336893,16136465626064424544,16083183375161171987,1431922730812252691,206899549180256100,16191582002186608818,17500722117672482512,12780665575385915577,1957706436537094320,8908588573559333306,4806474062672587547,4715618403088416240,13002051819445687263,12771639081549121283,17424776546019958571,5701297502497268029,16077201185256420559,17371014874118811683,1089274019777028669,16190955385913359870,3110670393717049040,17880380627349808095,16212412313525785149,2585032092923608561,15335387811480815324,1509336943809519430,1386533010476643295,16081003235614274527,4463826672006665267,17371722054393721187,1144186107510788064,17573241107075251710,13410359781822319348,17312597836666313633,16087318830426395453,18245172545058851635,4463840410186015549,2166197271793938692]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w279,w3,w4,w2,w176,w21,w188],[w3,w4,w2,w156,w176,w21,w188],[w157,w3,w4,w2,w176,w21,w188],[w3,w420,w4,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 298 [1015193250542170379,12775611592170594683,17357186385177598749,798510087685215293,1277363826419950606,1289195241821444638,2173888685805723969,7715866687422247393,12746225656218983214,4486114880930296752,8495671723078955495,12354417108034941879,4252444223849594295,1419775429377765390,809273843625770487,8336698419908938555,13308387276107537182,1217014490147107043,4285029409201286027,8350977429748298215,13310027752710552334,16662067886871496886,16455720122337620912,14317144102971422641,2195425338728036276,18026679754183896027,6805200388839133757,1043528955943676891,1348748604787993436,13166194030971565031,9058629695812519607,12963457861826322139,13349759318959078909,196825636533039805]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w197,w3,w4,w2,w176,w21,w188],[w3,w226,w4,w2,w176,w21,w188],[w3,w4,w2,w176,w21,w73,w188],[w484,w3,w4,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 369 [822835380652542827,16626646325238632155,8893226867375912880,15789188953865784939,2584814583136639851,15810971978072961462,16658493270266702654,15293658858749443571,17488020229494615771,12733842941804540989,13236281277086137255,13441973468777277360,13448235165925423281,12747362474020560801,16696967231086230392,12747077795108601264,10020763923996703511,13166194031035199595,13238245165425473207,8897764029049058998,10016158934009351019,8863236901117967856,12814462113245647839,12817720519346926054,13164216215657689270,2584814515610580657,13323532088468627896,12949739450731189992,16768963956579199862,14318570173847688643,1039165393882445493,7744885669102316507,10754017368723975035,1637713631987308211,16695038327974988667,13498377954727262384,13668961119219790775,7765681237359703997,16128865774645377806,13240393647035760211,1039077089950021302,10537853699841829403,7744902230742641179,8871280287971765115,10050780356143709035,12684581901878463232,876524809466327]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w87,w3,w4,w2,w176,w21,w188],[w3,w586,w4,w2,w176,w21,w188],[w3,w4,w2,w176,w21,w188,w259],[w319,w3,w4,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 377 [7713274639986396011,7743574206590662430,7740382002878864142,1038931002240625531,16623323550378473137,7714133595370283440,2125254118848826142,17791671200928177771,12926420942762747453,7473098740212413895,1352597074207825693,797332186728603915,1013842609869388561,16247665954541124123,2139732151540519856,17429342041322676523,5094712580675438141,8893337589393337195,1289158572383842667,2174014030131290433,1780127680766064097,1953402192058522382,12805616864305657521,4464956959256656054,16243194226246839093,17621257925157406898,13216810451800798781,7196572139837109174,3110681216160219836,12747084387750162780,4467025339396382493,2102736781374304742,16697793857675033451,12949040007058690224,3160360885587508088,15053194291219168219,8867142463906703281,1780127706616609387,2008881005917248270,13236197256316107290,13237970154374095542,1635206247304543734,4464346239961969803,12930924674505785639,1085696449254176690,123134]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w441,w3,w4,w2,w176,w21,w188],[w3,w4,w54,w176,w21,w188],[w3,w4,w2,w176,w21,w163,w188],[w52,w3,w4,w2,w176,w21,w188],[w52,w3,w4,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 322 [12817604345846632625,8349457234583949488,15788984440320368149,16221136922454469393,2180277341995351536,16257549619186217185,1445970252950410930,2166762177587784462,10055132342125781291,14928854217509523056,1431876417304411632,4890789614590246390,10018451482278387314,16692378665940808679,134109491027721717,12899161708482825099,15509820631941361843,8879843959726044132,8591599741767986747,17560633485104471867,9058950030764271421,1419775429424964686,12746241874775968571,4285088062535426992,4256942781684888039,12747166859616379828,5044542252939426675,10017104238732175166,4273480342999812272,16455713800150299111,16085711332149425075,16102404105430086275,16135627481302332547,17081655819721691906,17803819273796185373,4890709307008344637,15119802069524805495,8349592611373596145,8203139861600001858,2109804750169408479,5441438688480953311]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w3,w4,w2,w176,w21,w188,w189],[w3,w4,w2,w176,w21,w189],[w356,w3,w4,w2,w176,w21,w188],[w356,w3,w4,w2,w176,w21],[w3,w4,w2,w201,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 372 [1013564158744508592,9312868166108392944,4734195751560822260,9502378657444465467,1779074697396952700,3331391843794717508,12786131758080386923,16650344213303987731,9058964528258148114,5729668634594761486,2102682986908726294,2194299137464926439,8206603125614643003,13395708857721335902,797668962249420403,12817571360495886097,2167238433479463088,2139457698793774971,10655250713063551451,1013845415779372565,10465785959847837168,1279934824416755185,111198115004614119,8159140499139520273,8174280844632121201,12948096737452356321,4268026734357199635,12698765227134645175,1170355421406759096,8907689812627416928,5502566559962061916,15193835614547333298,17491422260712455665,13633485830677831997,8897823533753376370,17504849928317004636,6641503760390280253,16658493404659264379,17127714622616911347,6744490054806082225,15788809794891715551,14501011279047810862,16099686829395794907,179859]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w3,w4,w2,w201,w21,w188],[w419,w3,w4,w2,w176,w21,w188],[w230,w3,w4,w2,w21,w188],[w3,w4,w2,w414,w176,w21,w188],[w415,w3,w4,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 393 [9740711083641795871,2158666184300244471,15357077199309982880,16136465587868024305,2539461827676467219,16101287721648911647,16138998872406881603,4463810359290884259,11978998194145926485,8679526335229223903,8349520481345577951,17827567228160012762,16073025365189580861,4465217735516616099,16116762325446549386,5490083786781490083,6659518159412470979,11808281890039495531,13403240098223046269,12813842916641517805,18280646879490112274,1431918307515772957,16078752130755588785,6663954000082288435,2223418649864789115,7988011191554396903,13669198529571181355,17130006192074778109,2437043847860438963,2608674698958123823,8889115135225906143,4463884354616830812,3101640877206005624,13910231559968676987,2140547976176684052,1234335883545408219,16653771784593478623,1707175686607408657,16446568516918883295,8350056413757398139,13248201907769130481,2139457698787127789,13020996199179674075,13668810641844859373,12876548766550585629,798479367507456176,3110697801855236907,13444334692083807719,14389262161206694114,16081705399077025221,1431910567464871171,8264434256550163135,14389543664388922142,12876120484488791989,1217969178892202733,17127522379375705527,12123999909653266]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w3,w4,w2,w176,w228,w21,w188],[w3,w4,w2,w176,w21,w188,w198],[w229,w3,w4,w2,w176,w21,w188],[w566,w3,w4,w2,w176,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 410 [2166764529063742735,12793387273840095499,17372302349725403920,16221450316806160957,1252513919524345520,4255358369098720223,4688780162738950513,4463838749307810785,15123640551001172890,4874915644089511441,4463966438782239476,12906770341319209281,9437772265307708720,16080994878870794052,5061467445264506691,3941629463867941105,9436214708281220475,4726595917782926365,8660273915405239263,4463581477681710877,12267226893998038443,13093053809338471211,13492205940421554866,3106707155834887965,16221153395230842331,15798047732863005138,6969559034012546015,14114117846249496443,16097945018798925744,14114120371656637075,17932560618269511185,4909200064629268525,10187210465999720975,17375977944539807222,2374597529092197856,16080994947589869380,16096385497447620691,2166203099718292835,14356901953482093535,1982674174660068932,13420162375695602788,17491879657559860191,2097848474894666557,16081296475009651153,17776236641755468739,16238922490441714749,2168326958599762865,8952578476803742683,16083131684681211665,4891223865585192050,4747124080268684062,15181882013455228206,1284617894035055281]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w462,w3,w4,w2,w17,w21,w188],[w3,w4,w2,w46,w21,w188],[w3,w4,w2,w17,w21,w188,w392],[w44,w4,w2,w17,w21,w188,w191],[w44,w3,w4,w54,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 353 [13487730419681660427,13478354062354922252,13496368735746505548,5456985865001327374,503852625309715387,13455554680058332127,13527601300639298283,12365826807561251761,4464729388451068734,13105685866253122988,17573244541743713725,12821099320124886077,12877961507367269831,15798202823078736365,4463580384520176095,16194226137969929196,13410493395016921215,13709484680214944673,13487941876597791649,13844166185124060107,15267040038320594694,14631292615873719472,4746685824723897243,12839422982853139758,13672001360239572172,13597333946730626556,10105503484342234292,14717186011699874571,12745385616455187979,1991077351188902068,11653657651755348410,1993436202486839835,17297584264408723488,9024641353267797879,9153424443544934128,11330478375958471671,4552645692403886447,16072631416610451246,815388279193000659,770274487299007758,8071488522926743564,4824768777523562247,1144056009145053312,14330556534908534352,4468984106551938561,33358430983141]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w52,w44,w3,w4,w2,w17,w21,w188],[w52,w44,w3,w4,w17,w21,w188],[w44,w3,w4,w2,w17,w21,w188,w189],[w44,w3,w4,w2,w17,w21,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 357 [11171654689560923035,13636319868458109708,11265087827639732992,10878945725787430178,11169139009624058709,8087070801716162715,16177049180063379470,360783714507034197,11241000408029333952,458474218264566784,11241196444487294107,126594388847350751,11274754816740017820,16071386704473118591,991882078804707779,17113782853922712935,16207620451952808927,6835849527369870832,16055452784611355966,13842990283379579918,16056422681727540225,26973078027689325,864948070791223723,13020012148873953548,5425444180657425156,11212568460217331723,17429041471398214080,49551819509325687,703047644705987598,4497337481772796352,16585001078669417565,12722828012476013650,13837785512439450634,4255909376390398144,16184821814983001600,11271957640007147567,132760038]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w356,w44,w3,w4,w2,w17,w21,w188],[w356,w44,w3,w4,w2,w17,w21],[w88,w44,w3,w4,w2,w21,w188],[w44,w3,w4,w2,w17,w228,w21,w188],[w229,w44,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 395 [11177439427215166363,3332083852365203888,12250039140162931456,16169428743313014940,1209702143892232881,12703329663088332400,339089440500432380,636097811785509678,705305964833676318,2164455280152182368,16843634259058155676,867700013171154437,535929458400102832,16167940118617853959,2648763289992847471,4485006758173848283,2860364458185873890,4261445877184770667,3260027865264366962,4463315988114444514,16086384950627328669,2375122132332928211,10217194068845674070,5407434885406531016,5431548617719506507,14644929718878164555,15956098310405928118,819854022980472587,1139684964367208022,679958820035470957,5934941486697791644,7255493324237366629,12732996336789932875,11578964332443990238,15142738693154544411,4448498661615396197,7115339824564878728,1066056488723633681,6761600884084618422,7389718097738389022,15267016187330502501,1033106911281876591]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w3,w4,w2,w17,w21,w181,w188,w191],[w279,w3,w4,w2,w17,w21,w181,w188],[w3,w4,w2,w156,w17,w21,w181,w188],[w157,w3,w4,w2,w17,w21,w181,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 414 [16071952824673689355,796360928750596897,18352378148428066573,16072518738965901853,12097758271438436067,640600818973285134,16105109798578606093,17361641480019376611,12757883984924189197,2936959264210365202,987679066665562764,959501939848897503,13599939436723089621,13596602344307732692,13406067148465064796,13992315619692814769,16420102161207049912,5428162860662305983,809505199792057323,13741292492877247791,12089843590045417136,16941312204662106894,212759808005239775,10283979383215403243,4557078439210696463,12836031562645184177,13744058851017011376,12803763544655871484,7125173729968042416,12682611737720108571,1971375264290812337,13838700680935750235,1945726498307623344,13042454323644799744,13093472281826538833,17415449470311970138,8338202758745956979,17365615297263028027,1993418610030593736,2062901148123253275,11075929650541271836,1053858400848095516,1953338095753607842,13095265654304317888,14920177084536047035,702297225498921984,8355217319868239631,18378938409020536635,2261174512]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w3,w226,w4,w2,w17,w181,w188],[w3,w284,w4,w2,w17,w21,w188],[w3,w284,w2,w17,w21,w188],[w413,w3,w2,w17,w21,w188],[w3,w586,w4,w2,w17,w21,w181,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 358 [12806578867371903771,12257577843929324449,6492961089315054002,5887628179656600078,13447778305775493034,6150525460290870177,13449705476755666267,2171831499838791169,13500590654135972325,8880724338017024558,12746772141035117134,12739480186873688267,6110185933497939147,13023202536655467867,13452511248250551483,12748485140699328747,16985312659001531991,16912112945596415472,13451040309689138771,13110787351617931963,16078105459837336490,4466003192961716257,15815440862704024335,11474604167087774651,6898027791899680699,14933367624587782974,12691670944316257253,6618985075626942039,7763974820260342158,16076582099342189838,4490626757336412659,12252618521022111339,3363831490636004002,18354999013740290208,13063629310106787645,16870961112800029604,6623488537234484144,9874682172097096475,2211582077886327689,16999711021941829931,1271647051]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w3,w4,w2,w17,w21,w181,w188,w259],[w319,w3,w4,w2,w17,w21,w181,w188],[w441,w3,w4,w2,w17,w21,w181,w188],[w3,w4,w54,w17,w181,w188],[w561,w3,w4,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 416 [3322315237232483099,1948681001348742431,4466760607254387484,9168762729121127279,2011731736666028891,9879944439043047454,13957130354982461321,12786829008044192753,12833881509181795090,18108923503986209201,5887642186784119761,14685061893265341727,13093371826417770315,800414895609065909,1054036628416552874,6857471524432683168,13523102757965598375,3480708908964361562,13410499415486634779,3360249278688290033,5718370154541987407,7273842173556794806,2760425673461434633,13236689614080897310,13599943691341197745,1953225566906855604,13043795732628966155,351036343042638257,16508819052471366070,6564941419725631920,5620124778994816283,16263555648301177728,12804212860300410546,1971375263824346811,16934029108211227483,16941447297568903625,14029041725058333730,13021229160888119987,17573128829155458748,14928865549879668772,6868516595960843295,3404141387077145647,16509283573823554272,6286751572026203139,17460176819284103759,2266432249517040932,877809456155139676,3314323882649656987,5828711193572490024,5902000657320241182,2184783069451729726,88]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w3,w4,w2,w17,w21,w181,w188,w189],[w3,w4,w2,w17,w21,w181,w189],[w356,w3,w4,w2,w17,w21,w181,w188],[w356,w3,w4,w2,w17,w21,w181]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 475 [17234697771996376847,16419843754360139622,351012425417297673,4754305898322535675,2020218448434164703,166616632236155328,14132027633053266975,1058516620096358832,2252361383686433692,4751790522893320692,10118980184395706737,5620227527717289743,1109045776480600272,16136665881750031871,12979185144637120260,14684903563725554868,94010186025094060,6756977907068418485,2661733237671785952,968235851172732768,3317394376831139936,12322341169211228188,126131615027628316,774629866061721500,13456967461421976256,14132203703084775881,8510333987919241066,6980657447427655414,17590851214915585135,12979282435452415046,17419564969066843632,16947412612853473613,1035474665082893343,13384339325687163883,1504180197721224542,12686213540830666757,16936599895844252430,11309629292536691836,18352199275386943915,12738907422770245668,16934783556545789625,8208679024724769806,12686279269143800689,13192415412841869550,16993203715004743358,11242309301048762315,14154534097038082283,13244725652556302073,13741731422078762686,319733153475591865,6944836358305613374,3315465164983988092,12322341169211228188,702733104819407132,13878945113624809136,9001521371188673216,539339830649670687,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w88,w3,w4,w2,w181,w188],[w601,w3,w4,w2,w21,w188],[w229,w3,w4,w2,w17,w181,w188],[w264,w3,w4,w2,w17,w21,w188],[w3,w689,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 345 [1521642462471386850,3326494223466028837,8011325592315159263,17491486113740577823,4333559312921280317,2278907127105737666,16528577852686224892,15802215044201954737,8889081448390937614,3111111990246789607,16513428094474670567,13042055878753459827,12590745056854346731,16968453709793790799,15124689871990106050,17363860922376776184,17852939487298510607,10175353350554334749,1005769594125902303,7052614535344993703,16103788277845192946,18353766339690226529,7052620488601456564,16136677532576405442,5861176392014691844,6104043789874835025,17056662082676280078,13095541638694745264,13383776412709469116,13672011186974798028,6103797311237477580,5201086759917554958,18325674225175522365,16509625442750132285,16082014788117454749,2159990415712048371,5616811934090075877,17056228466831957392,4490630560858852850,6776610180187229707,16192004215243934635,14679970866783112116,14681096783870086064,13525641969965292372,16986095359446019004,1998396735988938674,6046843246341721787,8138947390]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w3,w4,w51,w17,w21,w188],[w3,w4,w2,w109,w21,w188],[w3,w4,w2,w17,w21,w188,w578],[w3,w4,w2,w17,w21,w578],[w3,w4,w2,w17,w21,w690],[w50,w3,w4,w2,w17,w21,w188,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 318 [2205565397495389707,877809532714434107,2198853100138925723,13669776983660212709,16509874207893533901,4490631655307199153,17128527409970000871,16086307478539279953,813900337057412193,2157710324327402254,12443979150704638534,14653529820006919883,14645238421432028091,14631293320516791472,18209150175678352283,13597718240599688733,16522421006815775933,810135521328452784,13410499097989865278,12997915896677604257,16069408330543144529,5619570655113401441,14684908104431541201,16725888533734825554,16509776103223934481,4492820791581521075,12685702926883118667,1225233090327871721,12739499192019337712,11169120638433168572,16234906837380172699,445300070583164672,11736411475394169630,16941989568616446491,7914756670551404700,3009121583020088460,1579260006132422]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w50,w3,w4,w2,w17,w21,w189],[w50,w356,w3,w4,w2,w17,w21,w188],[w50,w356,w3,w4,w2,w17,w21],[w354,w169,w3,w4,w2,w17,w21,w188],[w169,w3,w4,w394,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 407 [54231250823197152,1156312401068014000,4751301665627338496,16112754232707887584,454302888196181780,7622026380074419838,13459511908457950380,49580140040665520,14607876947221000203,1040349933964532480,16125988064839008528,3179010251754516,12748470090965568011,8948105681772790318,1059436748730184416,13242765360694415024,82436554317562606,651063380225530654,43639314516590763,1225102755049245708,703089428751269632,7701189360102382827,14897546653453019104,16871132893000348087,5618818994932419072,4777740533600680498,17467967664855693851,1953198533322178061,16116802303483334134,2657020108682995121,16188229401025093799,12927904746045833313,13093566878920416049,13165026397233290145,13957137612021155270,9430289247025553202,1968553572340707516,1016602188739359502,14001114114862816028,16076754573706923547,1953210885903334692,13045532956668612082,13773378868552447313,13989055774934703105,887043011]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w355,w169,w3,w4,w2,w17,w21,w188],[w169,w396,w3,w4,w2,w17,w21,w188],[w396,w3,w4,w2,w17,w21,w188],[w169,w3,w4,w2,w575,w17,w21,w188],[w357,w169,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 432 [1950988764045883931,1962473369129131022,13132762261105875882,10607348330322571489,6646288766525316124,14286348162361420636,13127460110709404082,1953466142547636657,2025500756560190268,5617048398891588704,13527593053328619123,12322036817325044507,12861008571413946147,11786850358034035121,720833274781698827,1959895602557743786,12920257832584284939,1993643476908654842,3360260006709535155,3809818657316609539,13095260157811997629,14679970866783109611,13528177469696560048,13524516066063793085,13525641948638329781,1061630959854611388,13410490136441593515,12892603562121813921,17531939317171862458,16911092327201316539,4962789199009675187,2021851311359975217,1011543770894708764,3768937651121664780,4504408010750689339,10444695273112031411,17510945356672277411,2531919520388100162,13065031238852822239,5616939688887787760,16097076687287640916,11969305904969852740,17730115527767573727,2020462163310737040,13133323594085105692,268602853648815027,9430391513389231232,10446397717278974783,301565691260985871,4962718753961765318,430331]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w230,w169,w3,w4,w2,w21,w188],[w232,w169,w3,w4,w2,w17,w21,w188],[w169,w3,w4,w2,w17,w21,w188,w202],[w3,w4,w2,w17,w21,w188,w202],[w220,w169,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 440 [18177899344960631542,7360621417242547277,2311437256696480991,2688070725925885151,14107440195875067103,3768936153376736197,17522205300934069750,16078610798627669325,1091595774863485105,7299756777977754146,10758528128262821087,13996099383628407746,5618896802757884963,2376868021766402997,5617912115964027126,5620304178560000997,7072347276931348998,3201706061944119054,12760629074574134774,5617131361470720866,1814378694593689126,1099158397047762390,5065976062616211044,16083308711305410022,3946064992941323556,4993914121237232083,14684886418795327971,1102874565143736547,3509769806828424689,13410492043935245579,7364377485041343985,15664890811608424496,11983501515742458093,6003504345198424291,10352401098866733835,3946060568061992753,8042646098833503037,13599855884477603378,14322526309095005364,7268701076427756502,14680378863621370685,4426085551384021851,5617892262233980268,12739752561442999047,2808515247085500860,12857718830837952307,14753155439050146540,3985119137138326708,14631011340832681675,5138033553594829643,6946250586809791711,6977821191439443490,14322530061078111455,16072899022848615382,1097959886398543188,15440923364204957172,17358580441277847149,16095418068953892685,101775988]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w220,w3,w4,w2,w17,w21,w188],[w169,w3,w209,w4,w2,w17,w21,w188],[w169,w3,w4,w2,w17,w21,w188,w191],[w169,w4,w2,w17,w21,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 410 [13095548235658808267,13383766586007795132,13672001360022518204,14643169125859114428,10214214518215511310,4426031544543346367,9803766663793735325,7812686656051400918,13118156037744401725,5617069296871657964,17058637991515090103,5617850657355570530,7083595629877709783,12910431669824795331,4680142388434506418,5815003996329833695,8421521248737635827,11753259566693065534,230111150946157791,18290000465756369967,16586951710691494706,5210088147818925552,15385667651622889011,966107830690921949,1310275365149719051,2095263629133607601,5425483969276349195,13099787579200681142,13223376695524897972,2517706462986998000,12839519479809049567,1084031560093585632,124441826809553652,10974692335186052319,3413834862245348575,15144907218589970978,5616287700722310445,7443870281306804216,5616183027191117157,3809959857644298098,1082269313521634805,3102455608826728329,17596653546811290159,16073616124269169442,5469425983084885604,2976299976844686351,5733356168545612981,5282145758701560560,1110504500283510029,17840129493936574708,17398213574342445389,10444462785410603341,13352603987527135311,18200417807711014157,4679538913804619584,1085632557006886111,3390404512193651449,1083764420445676274,2518654657064014068,15280470479426613807,5616451488211407088,4201283463874415914,3595]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w429,w169,w4,w2,w17,w21,w188],[w169,w279,w3,w4,w2,w17,w21,w188],[w169,w3,w4,w2,w156,w17,w21,w188],[w157,w169,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 392 [5616798751749245707,12259629282102217562,16071254665914358555,6115644967481111089,4679487072312881848,11653657379967398731,11651430022529539867,144601290892812730,4009575215933688079,16073611546889621248,3593778279448775076,13424652296971820530,4679821595449795807,4680730174877995251,11582893979880639333,3103373701983902491,5407427952524219615,17632916128849067187,7352719147134815040,1084896985486601680,813164580579893092,17357070940639062798,16130290709082562405,7346514007476342436,1090446489406463778,123357446665093364,917427395959172027,13092450902723042203,12949726529573990837,14323728418627599475,800245569566940038,1972824794443225883,12695114093694619419,445295730856407041,122072186238271920,2745790253696883536,14527391624594703298,13447952019817667473,6530723158984604320,12277316283510409742,13887794322802981819,12949551641017299136,7812762053805306483,13450298949338095272,2162292707754246577,1848218419725830]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w169,w3,w226,w4,w2,w17,w21,w188],[w169,w3,w226,w4,w2,w17,w188],[w484,w169,w3,w4,w2,w17,w188],[w87,w169,w3,w4,w2,w17,w21,w188],[w169,w3,w586,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 459 [12805340886166387285,1034486169660863925,8893319987899120570,15442269528141576114,11579358134972167158,4490565924410157579,3038251938117555423,3027562045288457499,5787306617915256410,8133309613539718405,840517636619314516,17418246720929356635,2441138306312553037,17759467900045127903,12252917628336289869,13410490100072032795,11653804808723897249,209996115048961247,1954182584094073514,1991077715685522080,5900417007700391135,6509121061264904629,6391979103523893326,13092450437417983822,2172549073412859313,13410374390037832927,1993436166490923233,12748031765599886250,11653657403298814881,1971199340066627611,13527330430467640075,800263128514408880,1955037343737664779,17418433379143326524,18136855908821194048,13165911297801974605,5617767430366933959,2016238182084036326,2025242596526318894,13496709400359549979,4346630169588735056,13033315390420872037,13525634295536679532,3103373740648150453,14684913589762044594,837879214746766155,16879766975980614378,17771456648618576386,1088479824342416205,2764929318762060708,1089736478]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w169,w3,w4,w2,w17,w21,w188,w259],[w319,w169,w3,w4,w2,w17,w21,w188],[w441,w169,w3,w4,w2,w17,w21,w188],[w169,w3,w4,w54,w17,w21,w188],[w169,w3,w4,w54,w17,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 484 [7124619303851244831,17980792717016413620,12804116556353835376,14186087470717514929,1960672987652141488,1979664028102935775,800251989043519246,14186087154204740379,5426258880402403778,2169399048832267487,126597514865525184,12746244843401648923,14186075994701373873,5887731169880314101,5617021978752558363,13442204709632523132,1054037419731361968,3398715531827257504,7273790269859106467,13093711100547677098,3103391489347591093,14684913589762372274,5700337259525565003,3360249277279019446,2162870330147452127,17429623378830607583,16082835519178870544,14186164784238803908,1953397090720788668,13746357274498763531,14186094398356259249,16508818764708557247,2011879439408783792,1661714504844270523,5411949144337269425,1953413446654217163,4680051124956410895,8138499070919557568,15339050272819002402,10504959126598402289,867424801907280560,6115720318859045110,7268590330129889146,1011848700562300783,18841518748570335,16502711848906276342,5616174887661264644,14269123453492977514,6925412251607126097,17312668400354522464,3339013777823903554,6259279809396823695,3338527278271550687,17337466871150133696,17802647198377611120,16111431921180821069,761916538330481796,4464913311870239472,17907683237601276096,1055213929098164557,2018112425631357998,17595290030284145088,17766543249067143234,429936]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w52,w169,w3,w4,w2,w17,w21,w188],[w52,w169,w3,w4,w17,w21,w188],[w169,w3,w4,w2,w17,w21,w188,w189],[w169,w3,w4,w2,w17,w21,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 439 [12734403763013007003,17745554361759301833,1953331544303498317,17766971031414793562,3513026149668836672,13117873256691833755,7812765704590357427,1096129061306768888,1121670150543695202,17654645247254263394,11250263019599488322,4158622757337523542,16099609949200036620,11334986923920025556,3410402846635281910,3311850351651000164,1005996299609609046,17853762018670754569,16084718139139651645,13969946401436557428,10583344972476460531,652456607212238396,10727460297980665557,15125020013286973244,5618538633082756957,1005399552679010108,16532106054999078153,13374200090375048689,6974309691896368234,13135675613869729553,15881016883211365564,4159556510294070495,10583261341057081308,5616094704478465901,16073611886191513512,18252509529471252900,13410595718306882607,3388400371170155425,17574750323860741124,1222271984505872946,6220567157804295391,14491645735166410838,11213008266764923025,7353816785170292928,6637725749302041500,4823361801895669984,13862086662665143904,2017643426952027145,6947295126716685312,14404372652030165148,112822820170185]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w356,w169,w3,w4,w2,w17,w21,w188],[w356,w169,w3,w4,w2,w17,w21],[w88,w169,w3,w4,w2,w21,w188],[w88,w169,w3,w4,w2,w188],[w169,w3,w4,w2,w17,w228,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 489 [4158200003268556443,5617690084854087067,13159712408650178414,7630469573192338929,16492012572126880270,12739198570247139338,6917941787174685113,7833474225577282379,8039733940261794998,1132741003414778077,18060805875675254260,3413759311403312704,17430693008065168900,7846641920849133133,13863939598945328158,11268037473845943401,16617269547065842790,12324413267772494833,1588655462112936128,16175836886291871350,996991389244468720,7883235847571040,11241156235608457244,4445949875391470592,17448285464253280844,17502199802046176845,17681803813810205234,5833532814147921202,8873977781781246478,3559292257354101622,16078199716862653663,1091596943094589633,10727513074523066962,2576897149650657071,6035452574921205052,15339029789140801311,6206230908040961877,2689481166348743903,5616592106012590895,2819022628019184191,6265878335694251807,6074783185508745742,7268653615232114491,6363017228418698741,17449810218817691122,16129727769116569133,13982355215595020452,5617993403326413859,7117470536945835790,3103382326374122719,819853820423221942,3798052587978931382,16090036817792131019,5616197463127751361,6224174843492693749,13431438610989899534,6935812552548293537,7065696276118984288,8133314144506307922,5647962]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w169,w3,w4,w2,w17,w188,w198],[w229,w169,w3,w4,w2,w17,w21,w188],[w229,w169,w3,w4,w2,w17,w188],[w3,w636,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 340 [3809803338817335525,9876257055473607671,5618345199611643379,5418128545737020373,3313455115280535029,1095679690840863728,4701186673880457017,17514763998516446707,17676823035213254416,17830278213483329309,4679538053303189125,1118573927538484645,17370153200082960633,3338345245990772544,2586544965078283279,7833350805277068789,5407428745353710539,8421528228517164214,6963041911498861413,16098915312495371782,13126604659433394756,1066003690425105906,15953336337582830771,17370120977423220310,17709525260969581389,17682632785196883277,7303273850172001613,813856506870975989,11479095690976605771,6970434089273455839,6947610901118668282,5617746124919431182,7522932559443307779,6115719044995610216,17777482276830667118,16138641382184378176,17772013061695655954,7283410685156877856,15064277939580362717,15136429164335141112,17370120928215506541,15447926603148027456,16482014315960261997,9720383959018497457,1217300432819226926,6480014401326]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w637,w3,w4,w2,w17,w21,w188],[w637,w3,w2,w17,w21,w188],[w3,w4,w638,w17,w21,w188],[w3,w4,w2,w691,w21,w188],[w3,w4,w2,w17,w692,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 206 [5407428263248858635,13910644775016515598,13046571106129009428,6578451797652519771,813826642484611915,1949701701466861131,9994306014773186235,8876050490124356382,2139510986611842635,12818565859102142939,3351492520314190816,16481005622369711327,16192099479944375824,12733000748325005745,1991077286025736932,16839246937832758859,16192099488534310423,16191792774969671093,6663989184455500977,16751172740459486331,17127711712309720241,9359799507823486133,5902000619649229086,5421859944675363646,94]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w505,w3,w4,w2,w17,w21,w188],[w505,w3,w4,w2,w17,w188],[w639,w3,w4,w54,w17,w21,w188],[w88,w639,w3,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 256 [11939523862099287563,9923695025401493691,12775669879051762104,5425744351680913181,5407498563166800782,12257421228818688046,5791052874134526747,16481005623442802143,5440451665400397328,6771339824455355294,5411644358079408272,4472611259211975454,5641748869825437259,5618999097657557128,2200859298379122943,4556269015095839756,17655763690866417290,1026896023012270173,16158424944160572384,16433213027557580417,1347098650706206194,12876105459351487967,16225112736911993634,12817789132603515170,2332288127357443575,16073717971080933857,16437611842842261253,1288625715975110177,26481620523283486]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w3,w226,w4,w2,w17,w21,w188,w191],[w3,w4,w2,w17,w21,w73,w188,w191],[w484,w3,w4,w2,w17,w21,w188,w191],[w87,w3,w4,w2,w17,w21,w188,w191],[w3,w586,w4,w2,w17,w21,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 452 [11773218297332414987,2584831580685737466,1966188420893978279,612747608048529850,13021237048216040113,14676029124310191020,16131997196715015115,18022175156485099269,6609977739693845141,10376599064055649759,13237962639848370320,7305707068606773174,4464124624589939125,1948680998045490050,12745666426465622795,16262728824414712254,1945785686212066227,14491489044436584527,12766317021626178705,7744901779331871154,979284364377569915,14635514938313625813,8168955872917801931,1971393335102524251,12111832694306577243,9579333326223749306,1950519029447732129,11910696794049891099,11627725089034455973,10537845515254175199,12806578560755094250,13447979048598956974,651051677062510011,16201619084648964621,17415895511255551312,1016418283229528413,1966843444582879368,6564941260763369163,16076544223805688603,13307885230462205205,11690768220959130033,12880543108577562139,15051509074141229761,18140241875686187440,13095260113959060061,14491488634902005169,13237964021522439313,4782259026230376374,12818565816213925695,3321986635303859376,5425653575795718683,13053084828521653432,13410492502700569780,209517557606763425,13125142009288202216,1918762172]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w319,w3,w4,w2,w17,w21,w191],[w3,w253,w4,w2,w17,w21,w188,w191],[w3,w253,w4,w2,w17,w21,w188],[w388,w3,w4,w2,w17,w21,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 379 [14631714750775102411,9393931354864660968,14668890238528637899,6560438213043538699,11666605215988718363,13410490136099760801,12259274281628377316,17059377961488202401,596758517507732912,10140009292151881856,12811353498657611544,13423835531253428972,4463817147631476388,1065975944615881394,11613423414116674746,12733000760432654861,2352493851797663932,14680414046816427946,13452476122615782331,14637485134951943356,16311471314720226251,13527894909874326475,13525641970113100725,13424803048326085547,13596851699554826913,11221734124188253100,15833490512443804859,16121580124297186491,12734966691574558773,13239381940125808059,13532115917506213355,13599376869738588942,8923634136484854970,18211624573727394606,795759507364580096,5693025914906725323,1275277588946426648,14648858691532542385,13531939515561348619,13957132212661853723,13372558445258096115,13957132212910484657,1954222605603003891,3881852253683567451,4378609111740304564,6007227711900529355,8313078374636838859,52171]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w3,w4,w54,w17,w21,w188,w191],[w52,w3,w4,w17,w21,w188,w191],[w3,w4,w2,w17,w21,w191,w189],[w356,w3,w4,w2,w17,w21,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 396 [5692789819845950704,7881648953203642120,17310163461204681695,9574381107605757245,13352603987535744503,7862231480590665736,7890215729383120,7874856944351881992,598838583978223680,5210450415779265804,9814996623356567775,4271450096385148628,6769987594733193069,6042764034927622307,16033061311322840893,15603196897086310479,16103233990094212350,16302454993358966434,16072517407997874660,3354849570177546628,2728914248986915812,18169174056129994370,16079871532514153309,3882053804310697013,4878652094189947022,9243039616424947335,17781737607192987103,995030365780166477,17588895612250808078,17312194249801105725,18051798439978564925,796715712093346125,13840093895452848360,10442925920377052161,877788852553902248,5448099597812086987,8363523561135292686,14646935208988275729,16741109035682688182,9921632957116760242,6771811073924156172,6794547229237136228,16184512113911743967,10465786176878620144,17929919740655123953,13732847146434080317,126131592553726180,17503400251711146923,11205176443103537284,10690971439384621793,4585893635133013174,13]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w88,w3,w4,w2,w21,w188,w191],[w3,w4,w2,w17,w228,w21,w191],[w229,w3,w4,w2,w17,w21,w191],[w3,w4,w2,w17,w240,w21,w188,w191]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 373 [16080994948126747435,12838393311777389843,12763960772000142402,18280880845731659186,1021981963107423325,15266963944726704863,16125224170769215705,1301721574177373572,4333520830557511970,12856436060793748513,7873562488146932679,16087389336763752260,4271503186863407941,4543556283403028333,6187687906250153457,2670026883860484306,3313821535994449678,12889586073571944586,16072517836264747492,16479762982606519940,6769139840666520481,16125986175258582834,5441672925965120821,1492019586099181582,12817794698817113675,16083864949809263796,12735252917147972693,12819720239926260460,14631714826170321692,10163229477022583563,16734701312617419487,16073978174490219473,14347889825375902833,15052366431977803149,16073888518880090243,3371861717256557333,15603343091904577965,10137679589374032003,16073589451717643448,2218898788034935921,3312065335097343157,16084309355086507051,12483398395596568371,4464397018282543883,11880224572603359149,10876453396847152625,16076621115987029963,16126207063830083109,5034940124598109749,7835333231701261489,14633705864333824689,16126206558613656431,12731883613708399701,15559009093570834644,834736]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w3,w4,w2,w17,w240,w21,w188],[w193,w3,w4,w2,w17,w21,w188,w191],[w3,w494,w4,w2,w17,w21,w188],[w3,w4,w2,w644,w21,w188],[w3,w4,w2,w17,w323,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 420 [15056680205292535055,17753769427896804063,3962558758432202016,13117592956852629686,8421556338628169060,7359156049679208694,6772207525496214031,15446057782161136485,16615745762725159120,6770769929749356738,7832339350820021955,15808979237567784651,14689938644956231414,14631011339052299979,15037749970390945035,1953331544136410288,943590986857581834,13596667247230050091,15327069843018790076,5417259507073350832,16125435283001797740,15050063345590597683,14642228091416038896,14487513275480926990,14685097495457375711,11843900431402481119,12740926960130837420,10439286536368885244,17056762711715393756,12732996340883435698,16192608763020435637,13478353866124316150,13496367846684081051,13046571108782554075,13532115508020362075,8876238261857245966,16099993797664665275,13455274346939070805,8920446887430462967,15807084390740965391,16680782494560898267,14633822147763629489,1897668208579424715,6835256274758078695,13092772455567375537,12385097647046047968,13520288380887349787,11653809168551926555,13862114956801712570,6187665080373517104,1032977293025566204,13943671439068280523,13787171966572288804,7340623516343066477,16191227686798384624,2218977961888664416,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w429,w3,w4,w54,w17,w21,w188],[w429,w52,w3,w4,w17,w21,w188],[w429,w3,w4,w2,w17,w21,w189],[w429,w356,w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 336 [867700013171146984,319886416421110496,16068931796964359995,11387438522804599893,16158925581395357700,9225772978861133301,9358550401940578432,4647961237114603520,9396161435718025695,11182026350386186308,10763023188182761704,4932749314887599028,6187722709675293499,16207612730170469774,11762827101653904880,16756291069723607524,9349503629457788624,9540276810251822110,14671805159253625726,13302377355126294699,4716526424617435340,9659881734831649713,868292620543821836,12915747604660126688,281644636288598340,16737038805760217832,12703386279666050226,9993659891698151908,1156880608069793804,6921114805655518743,16167442767926005323,2169666153626025603,16149365004784497376,31547009]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w429,w88,w3,w4,w2,w21,w188],[w646,w3,w4,w2,w17,w21,w188],[w370,w3,w4,w2,w17,w21,w188],[w279,w3,w226,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 357 [3108141654312409899,12856413206953704882,16317169561892977446,7340592918201443665,3110617536445870625,4805951180373245426,16455626557607764260,1281922787138559521,17375471075363725602,7340660908880158467,1242765985241783795,16480272937928842171,5481101316865920128,5497788877907016625,13143157083341131451,13525634273414328548,1015474931461176235,4473174209163541019,3351774024033054395,16216982341547059371,7309319154432260018,6585879743521614795,903456178284575723,10253372667060753601,16752033785684615053,16135096609808445713,9503916160462012387,7978238752288137502,7340637053060212191,6778168919380938378,13022919149770991071,13424041221248251067,13520058673745804196,6227206679785638331,13647560167239916389,16869274679950052256,13410342082547091585,13414539640403965108,10304494006139858609,16119492344978206723,3685]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := [[w279,w3,w4,w2,w17,w21,w73,w188],[w484,w279,w3,w4,w2,w17,w21,w188],[w87,w279,w3,w4,w2,w17,w21,w188],[w319,w279,w3,w4,w2,w17,w21],[w279,w3,w4,w54,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 413 [13963898120694340587,16567594501078215569,5412002417690459824,2011802106215488283,12732151899596219871,16941142523352559793,2035094778206227995,1982068459180241131,1346887535446573512,12821380602165664555,1683779676011803825,5941901486558852427,2206969016800819802,1021087599922553064,8493731330460332314,13095265861253180595,13166194031056690101,16941168103104886110,12730245798376909339,5430193170513047566,12805339533846256475,12732152994057204149,13410332874109386977,5412142953315217844,3174574962004143179,13166585894719053755,16096640108700546999,12808485498165246309,17492229161834623937,16281007219755738973,12882394860495839804,800457250009559476,9754218042080366155,13363833402251063777,13021232193991390388,13410342613391828149,11651060317913915825,1991077723295877659,2513323602934658527,14459667010420232072,8135765983465955200,7340732724157853928,2157438754923482762,16933785443222438083,16883429462639834079,13842943632921330408,3593642163084205697,9550067031787966092,2339757902]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := [[w88,w279,w3,w4,w2,w21,w188],[w229,w279,w3,w4,w2,w17,w21],[w624,w3,w4,w2,w17,w21,w188],[w3,w226,w2,w156,w17,w21,w188],[w693,w3,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 312 [17488235044117618097,3120451264076040029,8867049665300066529,1519135941490618593,12834768427207583199,13033411059317161470,1423766548460482064,4689624519486476830,16671750440255091937,14631047075497495371,5421792891485601466,13271628359572114222,17930448103996610276,16232167062546975533,1290311315041990864,8601310958539104062,16081814309127975656,13092181479757561205,14101809209417976245,13672289324911277252,9347983723962479811,12964090801523189835,5616799843724932019,13179137486983784491,4287034979851153897,13522914107437104174,13164555775855684011,1945584726291933958,12738919287009903024,13166110193256610485,6599386144435843301,12962962718400790123,7735965000527963574,13672279645677681454,12818847548860919219,11410747616431026665,131129259931]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := [[w3,w4,w2,w694,w17,w21,w188],[w88,w3,w4,w2,w156,w21,w188],[w157,w3,w226,w2,w17,w21,w188],[w88,w157,w3,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 305 [12730281601273634395,1025417410623746234,14332056999168770075,16551768655587763632,11172320834692893112,12950920661846145870,13671437246181721283,12891636950329770941,16662323969385489332,12949957452284788157,16662243758971271034,2577116975515509681,12891337460317174844,4273480328215445430,13059123627309524795,10512549094243373283,12738810930423654843,5830309437597200613,16986095359026784601,10046276756516314768,7713556323766147050,2214379427590616971,13164278326131136875,13166474410811898040,2443162178156961384,4290538717077290727,13046430538630925070,1025487768644172627,13220238326091921585,8336417027436711539,13009610195137694478,8338260450771168070,123918]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_62 : List (List Nat) := [[w3,w4,w281,w2,w17,w21,w188],[w3,w226,w4,w2,w17,w21,w188,w314],[w3,w4,w2,w17,w21,w188,w314],[w650,w3,w4,w2,w17,w21,w188],[w695,w3,w226,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_62 : LevelN true stop_T 8 stop_d_8_62 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 454 [12335002732560366267,16103649274377149194,11653804808824402259,7340763740585993439,12805347115473198013,8915908641201830821,13482575637247667122,912853773938188059,13237427360516254138,1948833483336824765,12446484428553394955,770127290187885387,16077862420922533343,17848463661248001377,13483540193480743005,11651070052890557099,13527330841267255835,16983706568547089335,13527323147081855987,13357411219648789431,13095154596166979819,11149131104405813941,13166192935798169515,13448007651482252903,12849859884056447675,6862919719561846567,12892880721210461690,13495139623293217968,13151038109421124523,2590202810153311739,13532115917801144251,14653505634687503291,9646618024253041499,3371903498798675653,14752029521963615711,11347778164045233328,13597707496902221691,10979209358444121277,14653529338974777035,6771931401724803915,873341033862052776,5529026967438597051,13527647505631394747,13526422803757878348,11738546575329967291,16985242344673430350,12335020422125251260,13109048224159752059,18022186111400063985,13478811563247516595,13456058457357810005,7740478236122331546,13527592885987005787,12802475962579986362,4560822314924186546,13527607922656340923,10352384367781800894,28845747918781107]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_63 : List (List Nat) := [[w3,w226,w2,w17,w21,w188,w259],[w319,w3,w226,w2,w17,w21,w188],[w3,w226,w4,w54,w17,w21,w188],[w52,w3,w226,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_63 : LevelN true stop_T 8 stop_d_8_63 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 344 [7124618864312056507,16623722868599627412,5616471368856105392,4547393114162388811,12963246391250625979,13492709261355757797,16797981702623196596,7751510460955385330,12890905112781119278,16553894768696865782,13527175812993473362,13516634770851452091,17851067941487623083,13051074841551771997,13455553982042454875,12747358178860830955,13505056939185909414,5456971159301765931,12364273835443957435,11149427414830594475,13166196003091229611,6896127818572674999,12730269779856692729,10018460471124531898,16792956424551589134,8698574293141592496,9646617539091184523,10657092008906123957,4491189823270923054,11074826480006798987,890406072821157019,6177701398427832521,15244453125752064875,43254422375740402,13452464057903057673,4254789602343827897,6983265214864636791,11005015838315557353,3285707538537470347,27375536981]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_64 : List (List Nat) := [[w52,w3,w226,w4,w17,w21,w188],[w3,w226,w4,w2,w17,w21,w188,w189],[w3,w226,w4,w2,w17,w21,w189],[w356,w3,w226,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_64 : LevelN true stop_T 8 stop_d_8_64 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 366 [10431139082786374128,12363390189667666331,6438106497484625375,17360720399663599405,12346105983449172061,18125770053075442607,3340440430595822559,6021032420265276639,4290658000613116686,7520434709085205909,13157468866240438187,13800682488772581736,6770593860023836154,6769444583462636377,12722839073929737577,907944823629757960,1689145197711825676,12379211937321036697,13523108238176537547,3290895045894052779,12365067728797013471,13356433744294753001,3251197444275682234,13164559095915796781,3343852048406329016,12324856907307766485,10018460441048770987,11076898612642832398,10049984376519838107,12365665884330200721,15486062032129222957,12682613613626058930,9898343206389266865,6600513143600556955,10055248871530539790,13452263879163063659,13380416230235091098,13021237728807162057,12370204738822470842,3358200537612372811,11037528397673245611,2087866596235]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_65 : List (List Nat) := [[w356,w3,w226,w4,w2,w17,w21],[w88,w3,w226,w4,w2,w21,w188],[w3,w226,w4,w2,w17,w228,w21,w188],[w229,w3,w226,w4,w2,w17,w21,w188],[w99,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_65 : LevelN true stop_T 8 stop_d_8_65 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 349 [13383205895173485024,2201014306478135994,12369992552779816493,10655532708668159465,12738884105531070891,12379992453899848472,2196392913190565865,8884594755037330395,8897858851268426603,8874257640903325067,6391215590629665566,12950021061395800622,17848182410587976631,13814431977597274205,16099096993503557560,17724829300617097365,7054320969984989533,7763970422654207455,16097379892816976861,12816269119501627925,13093753345577521842,7256818201394920635,16594440182317834187,6177732229677300657,10389720757042345486,13166192930141165869,12204176326594487639,13093570210051174838,13743777406134891964,13343371417861664997,9646535465237985206,6761860368893438162,9499602780637191670,7258348362773763032,7054077809223143115,16093144522488897453,6221118213762999957,6799029153554127630,5901604359910415211,136548809660688702]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_66 : List (List Nat) := [[w430,w3,w4,w2,w17,w21,w188],[w430,w4,w2,w17,w21,w188],[w581,w3,w4,w17,w21,w188],[w35,w3,w4,w2,w21,w188],[w229,w3,w4,w2,w17,w73,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_66 : LevelN true stop_T 8 stop_d_8_66 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 260 [907960877692063323,1975914115420154731,805670122947337179,5412142697447901979,17776183709148995163,17357354435061966141,16550858231461396829,16806960910779659957,13357098036210908755,10799383876880950709,6769400166305650364,16509750935998372841,16077377771061722771,3358311323839192981,2187375695289555724,2184496195800349499,4492030238295175656,15810972651936961000,6565926426466012318,13048580871661152030,2184781549233615537,13523724290339289375,13465406849086598379,5811296492095190990,15770532415961607454,14035841931666047738,10799451130711399127,14050871432772976319,15189184448668905260,14894181110734739402,16048674296918360775,16507123845925370586,12746677190524391090,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_67 : List (List Nat) := [[w582,w3,w4,w2,w17,w21,w188],[w3,w640,w4,w2,w17,w21,w188],[w3,w4,w583,w17,w21,w188],[w3,w4,w2,w486,w21,w188],[w3,w4,w2,w17,w21,w188,w495]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_67 : LevelN true stop_T 8 stop_d_8_67 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 350 [12748759971161377739,14527374043072816560,14320803316038420144,2203638681949260628,2184499507220147051,13165681636037045963,10656957540272395701,13527527203779372350,13452738808684157723,16114358740697458609,13092452006707181589,13446517905038226865,13672289082496043705,6175854922715278775,13460041827459577179,13485954019872127924,12329654132634703802,48132956502403963,11077481070453269477,13498377953647434683,16407151867800211683,16839173315706240595,2184782648644841664,17504842935498927035,16081100061360335453,4491194601761909013,8351115011782568891,2223454467729972030,12302157133522907621,6593796691220225915,16082015262097071918,18208247824082842485,8915908709838436957,16536012895737840095,13527629981625834195,13527506836323544523,12963043816388647883,921912316095412924,12962938398851177419,13597718264291310300,13063656492995235005,61567486805]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_68 : List (List Nat) := [[w3,w4,w2,w17,w21,w495],[w3,w4,w2,w17,w21,w584],[w484,w3,w4,w2,w17,w21,w188,w189],[w484,w3,w4,w2,w17,w21,w189],[w484,w356,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_68 : LevelN true stop_T 8 stop_d_8_68 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 355 [17850768779600702139,11665932848534906173,13527330819607088075,14680360772504632250,12963043816388668859,16544934607980182714,12302460169270115027,5828209039180425403,12818720161009650462,13381519077560713700,12730372448954463412,905480513140665098,12364933540863455500,14685019901755345739,11212744103345998763,10410736786253396405,12747722076131821744,15679481910396885688,13815001559507607186,13310028843662619112,5968749426480277439,11148943360508472217,14526846151043027145,13225796309360357568,13380734013442562232,9970392171317672633,1047940927628837865,13324369648508901344,12406849000675569304,6773056196459211821,12730439864589923738,905480513140665098,12364933540863455500,13453560367475805003,10497892607038503612,13166814176581051833,10018713347877681336,13375327958547010528,17199784362040201950,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_69 : List (List Nat) := [[w484,w356,w3,w4,w2,w17,w21],[w3,w320,w4,w2,w17,w21,w188],[w3,w4,w2,w17,w21,w188,w282],[w319,w87,w3,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_69 : LevelN true stop_T 8 stop_d_8_69 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 301 [13449401249458527147,1056939545686815210,11077090062437559184,8843013079102691739,2161984082702727351,17199784333936341737,4467826675304586897,2201044822462608873,13165122589759839835,1391034911110377910,13092212314703076123,14527374043072882097,14320803316038420144,13524785433190392244,13020395469265810609,16108913433048224229,11952323140240391077,16077405625980239516,18421376048521272741,13164559502382271325,13136748386802089462,13075602485218594289,1972010047670890684,2191847835612962395,11209675978259165929,12949501694040576201,14320803277652149478,5430774617524254388,13597700671282294475,6582958573854440635,7727774203159124923,7744887298402410347,3340312321018608414,7735877484301493727,12819860476766400091,5700165606464943798,6773201752927629750,10513290997514640369,16081909235980820270,14933923113344612789,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_70 : List (List Nat) := [[w52,w87,w3,w4,w17,w21,w188],[w88,w87,w3,w4,w2,w21,w188],[w87,w3,w4,w2,w17,w228,w21,w188],[w87,w3,w4,w2,w17,w188,w198],[w229,w87,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_70 : LevelN true stop_T 8 stop_d_8_70 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 431 [16076738624179968441,10068744689791298229,1053366698048328990,4292183251199239647,6771594531478010233,13308674809064909099,2184743960506154488,12820029541282340636,11003946586956207512,5902174800991269861,5506736223570747166,8880074249900645227,13051021998198316124,4327514336900447062,12949739448980082283,17776107224363873206,16623849113308052317,4333520830191495345,7723205748180328043,17693304103258939166,16959977738109438813,10215673650605317989,7328682266176724424,5457056302460575222,14648905552924202571,17419314422449747126,16585686906841070429,891139585841937329,6154565944087565915,12490264605131238246,14890553633921131237,9385268588617606130,3175287056593319980,11742331139871616075,11742379164839128108,14151399837990961375,4608293809516700146,4549746964670862031,2242330499272692978,6124683480249057998,5900493851548897087,5432666842675391822,16076543742499863499,16937576316601590213,13237972004902395835,10191546860584658615,6202216111153888597,15122888860854171211,17592713145734752990,17578410462190925661,16093144521418800959,6770429055617363381,3036907]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_71 : List (List Nat) := [[w229,w87,w3,w4,w2,w17,w188],[w3,w4,w433,w2,w17,w21,w188],[w3,w4,w2,w17,w585,w188],[w434,w3,w4,w2,w17,w21,w188],[w434,w3,w4,w2,w17,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_71 : LevelN true stop_T 8 stop_d_8_71 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 350 [17747397187281439590,7697438698122919005,6982090613995200429,6982177757471301549,3191751475313673862,15186923908462986925,7196591478530253050,3239213203807133029,14832163171755516431,7359152692144267746,13482400402581083869,4463525812570573755,13033313669582283110,13525912475743282366,12807027744819229115,11207691511580111291,11872011013300424904,13093298601216812302,5425463711983055588,12373047005198476472,1015390050711407546,2185337765349339621,13279790657266261579,18352373395686838500,13524515132062194781,9279873445563580091,12815859983984474267,6570271761102490653,9673152633883044539,17774264336730726625,16480120052403403597,13465406350735515264,3335950487901793211,6811630524807640040,14258253556300139339,12420358905138011640,16770188599133717983,16770185358088019473,9359800408517505297,5425463719334371614,320696]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_72 : List (List Nat) := [[w3,w586,w4,w54,w17,w21,w188],[w88,w3,w586,w4,w2,w21,w188],[w315,w3,w4,w2,w17,w21,w188],[w52,w3,w4,w17,w21,w188,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_72 : LevelN true stop_T 8 stop_d_8_72 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 291 [16430336408889589992,10956282826303487488,16733984813651902696,14258234096135538001,3353355335965937287,10354589244360393193,12815855730450705246,16441352972674390802,8867905579254492689,1301890082574920555,2168217223336917806,11267435371485548885,13237970150041010401,6779295106909432598,907960877692063323,5506736225679789163,16263935666990407451,16552049950178718896,1958620653463223955,12804275463543643950,3355716879170057701,7727102098807768543,16126207038059974430,9922811643912322757,4943595537292630798,17423616738725684191,6769730396455713869,2206629537830267340,18430382577306604008,10644672491024813405,9427687143701950087,686887906328796665]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_73 : List (List Nat) := [[w88,w3,w4,w2,w21,w188,w259],[w3,w4,w2,w17,w228,w21,w259],[w229,w3,w4,w2,w17,w21,w259],[w3,w4,w2,w17,w526,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_73 : LevelN true stop_T 8 stop_d_8_73 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 340 [3128695917071064107,12876320797895630443,6659657328982977298,14105990109387828843,7721053378297216035,10799401470893177902,3321042648354121392,18430382535570918283,13216810451800755549,5574877151262847926,16098985301280813375,13237967228237166293,16069673327650407158,1017078900571671218,5619137538983665227,17307275106697883468,13483296926915419229,1029965330958528331,213936699811869160,1501351439759620072,17307134681913445150,12892878857689221890,12811367154778827963,13099770421929778364,1129612935426694332,15077356926221023955,2274875065271467514,6769733455327498749,1373370224048881132,9299452954305302445,15411186247752564100,15098541539144326641,12811357573310388954,10513016394160493036,12747086230989794078,12806220696285737137,17572995107005980512,18211626391724581311,7710723705631824819,16833207227800144158,13165366086725361138,6769726892379784893,17056457861533428589,12966405069874658224]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_74 : List (List Nat) := [[w3,w606,w4,w2,w17,w21,w188],[w319,w3,w4,w2,w371,w21,w188],[w3,w4,w2,w371,w21,w188],[w319,w3,w4,w2,w17,w21,w527,w188],[w319,w3,w4,w2,w17,w322,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_74 : LevelN true stop_T 8 stop_d_8_74 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 441 [13451051124360163003,18022185781924313777,13411380060034371661,13023202522334082235,5521636042204750026,14180337381403376251,12806202005263814308,12374567576338283700,13509580290296359867,12329654888548776731,15411048201094998907,16725790676344421049,12882472777745412731,1877644394483600572,5480343682832370462,6769169427622465211,13526203502716414909,12877958161636804795,13526766062660562599,12745516162145282886,1255200235445468091,10036470279069330283,5527074347590137003,3133146195530594993,13482858853317390715,14640634725825437547,5619064472861520359,9393942237526489632,12965216709259424203,13105311893371313659,3346717343042941207,6772770697860077023,13455379908454701838,13527594728254520235,2159400961315299195,16081434168514231288,11653763031761663873,13459885300180982542,13525632131148528315,12748482949628081588,9423950010575551164,1346906244046105547,5461682980281613099,1061630955670428507,15411172496122821547,3223302028419382203,215242508081359797,13460029732026825658,13093296401590762171,16983850362877429172,14640742770048277680,17849932122107855275,5430034156555566049,52171]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_75 : List (List Nat) := [[w3,w4,w2,w17,w322,w21,w188],[w319,w3,w4,w54,w17,w21,w188],[w319,w52,w3,w4,w17,w21,w188],[w319,w3,w4,w2,w17,w21,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_75 : LevelN true stop_T 8 stop_d_8_75 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 387 [17850768779600702139,17346308984788424509,5617690388050427485,10546863779950688908,13527330835981610187,14176126247534836666,3223375959520163250,3223173242818051003,6974597781603921967,6799866687929494427,14658296181887560374,15815318595223994598,17787950095383639238,15964801047574837277,13597693349329619915,3179202020326620341,905478615736520363,10049689707983454953,12344624664268213063,4511117990680197813,1011126323454347444,9808447160381335816,10956855369570752665,15601675254329030836,17125952632187814867,17078339041924832752,6771106368188006632,9646617197736654077,6769725937353581819,16112386229527943278,4464278561283086354,9999362290857600039,13334676089820306936,9851025615567281658,16113419823157774606,66621672093813477,11207693349773905483,1447704406145436824,14438800663709141819,868169475241499520,293864381887460073,10466621805715187742,16743125964346747307,9116433608493688978]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_76 : List (List Nat) := [[w319,w356,w3,w4,w2,w17,w21],[w319,w88,w3,w4,w2,w21,w188],[w3,w437,w4,w2,w17,w21,w188],[w437,w4,w2,w17,w21,w188],[w667,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_76 : LevelN true stop_T 8 stop_d_8_76 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 323 [12378999797904095563,11207691511529779371,13597459578279039176,13021784126935792314,5430016631470181124,1290469509813286942,13348128233229443329,8924774494781316762,13236844254554611470,1013888788107607485,1043560451884664715,12747079092755191733,7722313795404244914,12817679140987284331,13164702838847354802,1018163335306721207,13240502315506174753,7715118464535869111,4939117263502881131,17371581879831619039,1014972989152771859,17357352219006857499,16482546673539301453,14455298852552828341,1286654819111619600,16076533132896717900,10257816652609797316,9562463521269635915,6770569075541216843,6769211403553950670,16076705382083387870,7951973643328995301,9562463521269635915,6794541358999735883,6799061373105675867,5425463750637839793,16479222850424726712,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_77 : List (List Nat) := [[w3,w4,w438,w17,w21,w188],[w3,w4,w2,w608,w21,w188],[w3,w440,w4,w2,w17,w21,w188],[w88,w441,w3,w4,w2,w21,w188],[w229,w441,w3,w4,w2,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_77 : LevelN true stop_T 8 stop_d_8_77 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 282 [1545824361739132507,17027531525930818318,16840900406553550411,5417652174494538642,1950882936964143966,2183115856089056479,6578455426694323803,2139742750738226907,16135002301085212379,16554322793986110453,1949521475129122433,12742054856513347563,11205167844665176548,1496533254023125896,13024933332308062683,10257816652609794277,9562466819804519243,9100472329193983563,2139613747246472625,7714150749154513371,1222128325075526686,12817643735758008862,1517175902347156979,16437693398191038229,7718628542857886753,1247014085140341086,17716962025380204052,13527897098577294520,16479200170274110654,1030140408204516851,17514407752772478136,16255529485613968688,2198272151334392304,15197450813241480161,140041483538058]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_78 : List (List Nat) := [[w88,w3,w4,w54,w21,w188],[w3,w4,w54,w17,w228,w21,w188],[w229,w3,w4,w54,w17,w21,w188],[w559,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_78 : LevelN true stop_T 8 stop_d_8_78 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 305 [2194789648204947319,16081883575209397243,6771221274872902356,13813073451188346662,16518776132659101624,14894212121380211185,5436934662010079229,16539479180806514702,1047427622520049138,1045931174305234908,16718198003538111369,13262125083902090816,4289465926069803097,6162865500008473992,8421517720331137085,16975151026702978747,14455292976475946411,6364629108041399104,4466214010904485662,5100113230929454175,4432901988259303903,17571767973966394847,15196624974867881797,4888176738165407114,5041847153494361477,6360352494234498373,14245391053369323096,877809455838463409,16085691541813476155,14198535449894305013,338588332985748560,16839173270006850015,16505195480002835379,9359955824196927107,4268947257585212190,24803135098674677]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_79 : List (List Nat) := [[w3,w696,w4,w2,w17,w21,w188],[w88,w3,w4,w2,w163,w188],[w697,w3,w4,w2,w21,w188],[w3,w443,w4,w2,w17,w21,w188],[w3,w348,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_79 : LevelN true stop_T 8 stop_d_8_79 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 307 [11221757216861916091,13237121306483354043,12736718171493257443,12951705692346041065,13045891029156545469,16407714829745802117,9122976633868271187,8463845286725190629,3337703866422262558,16437665743036610015,13668958263127791441,13024671483093169085,5902450790646657517,12819529676472051742,2161984771406601049,8349457359807704475,16071882331065082815,2070250551602181700,12740359796018584667,12951705692346041577,792838871615587261,2664359335060799680,16725245041336589979,5702947914690718129,16090864058156706226,12734974582664855285,2205560658476121003,11593311848224075419,10730301934082844702,4313282665337600780,6597994783631424475,7924289723056297401,4293313307125868544,12950580013007878462,16409350919081923305,6195122]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_80 : List (List Nat) := [[w88,w52,w3,w4,w2,w21,w188],[w88,w52,w3,w4,w2,w188],[w52,w3,w443,w4,w17,w21,w188],[w52,w47,w3,w4,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_80 : LevelN true stop_T 8 stop_d_8_80 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 286 [16102423095516364215,1025446829993390342,7714168224178173407,4256945573581229627,16716107875244630964,16558959529387848624,13203162614892154354,8439262684938721139,6030574141880788341,8414822828780818004,16411105906281612030,18125735035942932052,1040864189648974055,8336417027496589115,17121449851638987534,12950586377751178907,11207693323171328745,4268007244045458494,15942172871400457183,16752631911416835244,12437193587344406977,12949884609569669855,9280447326197959363,6771947916211665758,16086978767526946987,1052696190505616646,10443008512680172525,17864950945032302736,5984160082411876461,9254326506350494544,3331517188021289960,4259992745397993168,17646143375428141118,139131285901421]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_81 : List (List Nat) := [[w52,w3,w4,w347,w17,w21,w188],[w52,w3,w348,w4,w17,w21,w188],[w88,w52,w3,w4,w21,w188],[w88,w52,w3,w4,w188],[w52,w3,w4,w17,w188,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_81 : LevelN true stop_T 8 stop_d_8_81 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 296 [4295197754176143003,10800159199195639451,7922651638466735406,9502378866861013440,11334981690297738162,10799513037592703464,13203270855844961939,6809664022167458739,16785036749014257211,13343773309531699639,13374454197699449065,7922093063484967353,11505338249040023553,16085516100333074840,12487901963308217219,1255924731822584296,905755376188747255,1648051934961445721,12339365168731840387,16770100964351055327,9662155591400088499,17804663864952223614,8725407035605614957,8447445679860225759,4269533340219741919,16085697256928904927,17987169878109803798,17671049560985686317,6770244282329984317,16526343615591866323,16564235434961100274,17822381370511803721,1648174625344174005,16100692883927392127,16085538927254204966,1648101892463770118,1359961871791899574,3881897007576854014,6769145394837741054,1360063952723018926,4464269833903877631,16734885717670421656,2801053418421493329,22611]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_82 : List (List Nat) := [[w229,w52,w3,w4,w17,w21,w188],[w229,w52,w3,w4,w17,w188],[w468,w3,w4,w2,w17,w21,w188],[w3,w698,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_82 : LevelN true stop_T 8 stop_d_8_82 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 310 [17108220061888055736,16989633841526661099,13361228722743504109,4271461127697886718,11474755709523060101,7795157365837409786,18248010706903621444,10319399899842343653,16081886521083552782,6075611110151065013,9592259385721368148,7923740550430754021,9398439332603194466,1032578257366998892,17375696319987847144,13276035865607370029,4485840334315094244,12686247961854074760,908525382977040843,4272873963745193627,14104638215207992283,11267379120269295044,9277637094481274591,12948950303801837580,12704074067805224435,16112621637928308208,13842943631107406897,11212620699912904321,7922645073538068959,13317827946723641538,13383496376729186491,13237121337704259227,2205372430679974115,15797303934423309068,6608204225836735291,868236347170021307,10656558959646245064,16841543525564254238,406003573687]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_83 : List (List Nat) := [[w88,w3,w4,w2,w21,w188,w189],[w610,w3,w4,w2,w21,w188],[w3,w4,w2,w17,w21,w189,w198],[w229,w3,w4,w2,w17,w21,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_83 : LevelN true stop_T 8 stop_d_8_83 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 338 [1040861128473108343,13221918590896027505,8645657342995820019,2287914321598015291,1455891882384351076,2196673458245149620,5238839478256121659,13035505492757789505,4908716754501833651,1025505360751835969,4314126543205633653,3358413786405617371,17906845240585936679,13310302840970298461,2199983917784533175,16756818845159980191,4706125130531868146,16730395387575270086,16105495549620980913,2282305893739433536,14676047142662924996,4674604754889927865,11208527945898073742,1228991327045910728,1257695346636112372,16731837953637665652,9923695845138556082,12985811830206740492,12379160319389008108,14751711595280761032,900971374724989200,860399483479432024,1467943172760907181,9288357906949084260,7355575690875821870,16735913520792659629,6378625960791565490,8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_84 : List (List Nat) := [[w3,w4,w2,w17,w184,w21,w188],[w3,w416,w4,w2,w17,w21,w188],[w3,w448,w2,w17,w21,w188],[w3,w449,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_84 : LevelN true stop_T 8 stop_d_8_84 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 332 [12406836633180037599,665956273140739739,7923299451032833595,15946680859738169187,5617750148745478646,9194959029772716094,214974056266590648,2262423070490156891,16839214106195411444,11172454243845649329,9649446532731833358,15797303935497879195,13671018478943554619,9289151316744860387,13294846054073104459,12819552886719641732,14041957564680175849,4463376459529185723,1246919732364435753,208493676394860016,410326408484637515,1495489945573039035,15724001011395572187,5425533864994249811,12737504314357648396,2182869238236975593,5439956395223528624,5425627460905573275,2187425346753979569,1949517214521564827,2182994909809743071,11208997520268803675,13634330310973438254,13478072655915234788,1233594576189241787,16481568572324241787,5481095055458560432,5497788877907016625,13706388511739154107,5425530555315040452,16842220026669501452,16481287397023783856,11212638635697564082,25312080609]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_85 : List (List Nat) := [[w3,w449,w2,w17,w21,w188],[w3,w4,w362,w2,w17,w21,w188],[w88,w356,w3,w4,w2,w21,w188],[w356,w3,w4,w2,w17,w21,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_85 : LevelN true stop_T 8 stop_d_8_85 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 304 [10655254066541341371,11407048520867909140,16839210478245727051,2139733035706085649,12774143387409185713,4746563775766434996,16081819604778150330,12514710745258439238,3777955697319002847,1290762762820848619,1504179601895144945,6770234854641462964,16959408011209493364,16961648143179136443,16481719659009600429,882313053059021232,1052518628342830273,13889915702225865803,11190212088862796208,4561666229847581083,8150866003175269565,4474095439311039991,16098994355860879071,8147652601523871030,12745543659425976545,5620129627113044159,5034762417472990049,1783347110924979736,3320194939854133425,13303152873291320855,15707780667965437668,1233579216056153423,16993205876872942559,13636841454466649590,4472611422995300108,13636711616196378294,17503412848566181050,928882750858519565,15273361692911503800,61401724897]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_86 : List (List Nat) := [[w229,w356,w3,w4,w2,w17,w21],[w88,w3,w299,w4,w2,w21,w188],[w3,w299,w4,w2,w21,w188],[w88,w64,w3,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_86 : LevelN true stop_T 8 stop_d_8_86 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 322 [13206489157934036555,13387968842155748204,1209387515749632702,15268535580551433054,17358198142952268986,2201911533778063133,16965427027652777489,7978934563610159206,15842298916539293318,8137355878604008882,1070579069100691163,15822392272407250655,5630598476159810318,3108094243730482399,14318572996040322171,16680061659765980869,5497806982123506725,16650566675562701099,13237700765720889265,16708757000529333874,2170996372235928241,17500759328451079671,4962736300986593912,6769671505491283453,3262540320493925063,17502664642833706487,391235874281639029,13996101059100484551,1183874358850215795,5106940307396105951,5703085412085755381,15789881695457361335,13098640028940443566,16100947525149046214,2676635871372800854,17606505130687251650,13138934232026076525,5617363393162102215,2194011830617432046,3133199307071249531,2197500292653511911,45597483]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_87 : List (List Nat) := [[w88,w3,w4,w37,w2,w21,w188],[w88,w3,w72,w4,w2,w21,w188],[w88,w3,w4,w2,w21,w188,w307],[w88,w3,w4,w2,w481,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_87 : LevelN true stop_T 8 stop_d_8_87 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 340 [13672284940554918875,3376410194639437238,13237970133704988383,12961956177041142502,8893235359546257954,7734568175603768939,7744799837298935477,16645988093607759473,15793488043543413425,13213239609608858414,15818170202785758653,1043529423561587470,2462129936626576235,16671331522293193515,13026579988532741811,2193582302856772370,7722367602758744955,2801152579066096507,15842303928133426801,15818170169231427295,15786222463646283739,13987749115250323931,17645101475796438520,5034758486572804885,13098633647650185916,12745945037488723399,1648122260352381622,12785280698992979452,5959602274890019042,15822392280996975809,15842385778049474350,12749040797519560113,7922079265518372295,14226291925013361061,1102804258387833361,1013845456135320799,6259748059625681259,8871552263458894110,1256911069938545121,1519052148339655911,463292285608217621,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_88 : List (List Nat) := [[w88,w3,w4,w2,w228,w21,w188],[w229,w88,w3,w4,w2,w21,w188],[w3,w4,w2,w17,w21,w365,w188],[w662,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_88 : LevelN true stop_T 8 stop_d_8_88 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 353 [2181117370848717611,1519204139719728561,3310922820976775857,1301934875486577916,17608495177513512529,1259625469727097057,1419726029956649445,16507133081857970455,1495561127141790997,8421558022189033179,16963765390733094589,5861412079817487995,4463826266863971102,4912156344786320395,3140537204281251196,2462897189442448881,17600646842997625567,16074456680488953120,4760260129630449749,1437188544847487220,16537039646731130335,16507122282115495235,18234848589157224691,16073697276666518829,18234826507692218291,5620304176955084349,10799418678092647174,12927266051119435993,18137516183799623163,6769728406702220909,11205176443103537327,7412694161766763339,16482525151719672849,7922026166697156081,845478584579378038,900971373007715003,13524674790939134392,1061526026776681917,16480784159306660699,13524842625042332592,1015474931461176235,1434412199366144490,12746507209264773950,13020443819622130875,424666243787541380]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_89 : List (List Nat) := [[w185,w3,w4,w2,w17,w21,w188],[w3,w699,w4,w2,w17,w21,w188],[w349,w3,w4,w17,w21,w188],[w635,w3,w4,w2,w21,w188],[w229,w3,w245,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_89 : LevelN true stop_T 8 stop_d_8_89 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 348 [7923436737423864037,12901849889007426454,14587061271080440057,15827458862826075332,13063628280674173915,10319069591053746416,15194930935335366128,18045705186977582900,12915860216934013757,1121670368529019372,1089400426229669369,8039200690594954420,3954102477684838650,1098410221518257330,12734970168539397300,16914317604108876715,12447028678945335217,13383494933437722853,13671729707703054539,6103867656897254603,1061666142734212027,13509442890802903899,12748490638257087758,12379176891997639146,2186423662833558955,2205369699398364827,18181840189699977695,16409625963630648621,16725898303508061776,16130727413627240017,13025234433046592358,16509764906577801709,5901717433450712562,7923366547295088926,13741587136834400562,13600515452100984508,13600515452101901502,14867190932674047166,16999697147857073862,2219059990931043551,9502237729604689899,1035463637368250040,13024041673402764267,16990740393588410308,16049903450123365390,16990898233311428281,203]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_90 : List (List Nat) := [[w3,w245,w4,w2,w17,w21,w188],[w229,w373,w3,w4,w2,w17,w21,w188],[w229,w3,w4,w445,w2,w17,w21,w188],[w229,w3,w446,w4,w2,w17,w21,w188],[w3,w446,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_90 : LevelN true stop_T 8 stop_d_8_90 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 476 [9380425328034123467,1120671926609698701,8945307741179474175,6266993558150837615,16999784838700822396,2219126001612649695,7923448832974053355,12736815125343460326,5511294250067753406,5470550748255017963,5470549645260950507,17456479147829016011,16532569251664302064,14258374342669629377,8022872253508927153,13743849026583656389,7925419125220831486,6266696513727744835,13600504079611390955,18355755899085045436,1954223498688449366,13597153480585034443,18355228087064378558,17572677310483265133,16945646191717036357,12746522512346270481,15646313569927761500,16050460631548479176,9001322140666822328,13168787804758469500,16135163726041083390,14684897791323320694,16959249009608477675,6659588816971230155,16973446647324044235,16949136663520638687,16135127508503000799,13242778340332190964,13741024225428426430,2215410989829321694,13020284127440450225,12746817582605733470,7925973393297683646,16999872445918464898,13460111171858975691,17059278853525323452,13744062184042577585,10189233622804643516,16090797108831182827,12771514664610425803,16482806187764159154,8970127347253402800,17056475254281333739,14668907877054344881,13744628248471117291,13523096626482035900,16874560225456077579,13478181576186244277,13496367846684081051,13496086646589471707,5425636589470178235,13525923032773385147,6771139739004941755,7974501357104053036,13455835106425251551,14684882118624802746,1012736453499]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_91 : List (List Nat) := [[w3,w376,w4,w2,w17,w21,w188],[w376,w4,w2,w17,w21,w188],[w700,w4,w2,w17,w21,w188],[w3,w595,w2,w17,w21,w188],[w3,w596,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_91 : LevelN true stop_T 8 stop_d_8_91 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 246 [18024214945502269003,17857580758830658093,1352169564731378989,3883428774893831135,8565665302551388091,1209387515749632952,2139733034162581836,16478867733356004545,16725888659728965253,4490340308676722257,16115970689339846219,2201546496349698934,16479204360328765201,16725888659728965249,4490340308676722257,16725888533734850123,16509776103223934481,16479767311038067891,1496284765836404149,13669521846208423182,16479767380753759669,13455361211068268113,10068846706971881659,5641636290940834078,1495490336910966984,6570283143534588379,16738555295530946123,16509780501337562645,16479767311038067891,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_92 : List (List Nat) := [[w3,w596,w2,w17,w21,w188],[w3,w4,w377,w17,w21,w188],[w3,w4,w2,w701,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_92 : LevelN true stop_T 8 stop_d_8_92 := levelStep_fast (nl := 1252) (nx := stop_x_7) (decHints stop_P 114 [6646733684290071227,12759234436124266721,5902000619649096477,5421859944675363646,7124626638079450974,14114018580359884274,1290758364013596182,12736999646412531006,9100435993566167273,1363941874223307899,16518881407316308453,5425498697699026097,13024671483156292792,31764973]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ (stop_d_8_6 ++ stop_d_8_7)) ++ (stop_d_8_8 ++ (stop_d_8_9 ++ stop_d_8_10)))) ++ (((stop_d_8_11 ++ (stop_d_8_12 ++ stop_d_8_13)) ++ (stop_d_8_14 ++ (stop_d_8_15 ++ stop_d_8_16))) ++ ((stop_d_8_17 ++ (stop_d_8_18 ++ stop_d_8_19)) ++ (stop_d_8_20 ++ (stop_d_8_21 ++ stop_d_8_22))))) ++ ((((stop_d_8_23 ++ stop_d_8_24) ++ (stop_d_8_25 ++ (stop_d_8_26 ++ stop_d_8_27))) ++ ((stop_d_8_28 ++ (stop_d_8_29 ++ stop_d_8_30)) ++ (stop_d_8_31 ++ (stop_d_8_32 ++ stop_d_8_33)))) ++ (((stop_d_8_34 ++ (stop_d_8_35 ++ stop_d_8_36)) ++ (stop_d_8_37 ++ (stop_d_8_38 ++ stop_d_8_39))) ++ ((stop_d_8_40 ++ (stop_d_8_41 ++ stop_d_8_42)) ++ (stop_d_8_43 ++ (stop_d_8_44 ++ stop_d_8_45)))))) ++ (((((stop_d_8_46 ++ stop_d_8_47) ++ (stop_d_8_48 ++ (stop_d_8_49 ++ stop_d_8_50))) ++ ((stop_d_8_51 ++ (stop_d_8_52 ++ stop_d_8_53)) ++ (stop_d_8_54 ++ (stop_d_8_55 ++ stop_d_8_56)))) ++ (((stop_d_8_57 ++ (stop_d_8_58 ++ stop_d_8_59)) ++ (stop_d_8_60 ++ (stop_d_8_61 ++ stop_d_8_62))) ++ ((stop_d_8_63 ++ (stop_d_8_64 ++ stop_d_8_65)) ++ (stop_d_8_66 ++ (stop_d_8_67 ++ stop_d_8_68))))) ++ ((((stop_d_8_69 ++ (stop_d_8_70 ++ stop_d_8_71)) ++ (stop_d_8_72 ++ (stop_d_8_73 ++ stop_d_8_74))) ++ ((stop_d_8_75 ++ (stop_d_8_76 ++ stop_d_8_77)) ++ (stop_d_8_78 ++ (stop_d_8_79 ++ stop_d_8_80)))) ++ (((stop_d_8_81 ++ (stop_d_8_82 ++ stop_d_8_83)) ++ (stop_d_8_84 ++ (stop_d_8_85 ++ stop_d_8_86))) ++ ((stop_d_8_87 ++ (stop_d_8_88 ++ stop_d_8_89)) ++ (stop_d_8_90 ++ (stop_d_8_91 ++ stop_d_8_92)))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 (LevelN_append stop_l_8_6 stop_l_8_7)) (LevelN_append stop_l_8_8 (LevelN_append stop_l_8_9 stop_l_8_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_11 (LevelN_append stop_l_8_12 stop_l_8_13)) (LevelN_append stop_l_8_14 (LevelN_append stop_l_8_15 stop_l_8_16))) (LevelN_append (LevelN_append stop_l_8_17 (LevelN_append stop_l_8_18 stop_l_8_19)) (LevelN_append stop_l_8_20 (LevelN_append stop_l_8_21 stop_l_8_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_23 stop_l_8_24) (LevelN_append stop_l_8_25 (LevelN_append stop_l_8_26 stop_l_8_27))) (LevelN_append (LevelN_append stop_l_8_28 (LevelN_append stop_l_8_29 stop_l_8_30)) (LevelN_append stop_l_8_31 (LevelN_append stop_l_8_32 stop_l_8_33)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_34 (LevelN_append stop_l_8_35 stop_l_8_36)) (LevelN_append stop_l_8_37 (LevelN_append stop_l_8_38 stop_l_8_39))) (LevelN_append (LevelN_append stop_l_8_40 (LevelN_append stop_l_8_41 stop_l_8_42)) (LevelN_append stop_l_8_43 (LevelN_append stop_l_8_44 stop_l_8_45)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_46 stop_l_8_47) (LevelN_append stop_l_8_48 (LevelN_append stop_l_8_49 stop_l_8_50))) (LevelN_append (LevelN_append stop_l_8_51 (LevelN_append stop_l_8_52 stop_l_8_53)) (LevelN_append stop_l_8_54 (LevelN_append stop_l_8_55 stop_l_8_56)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_57 (LevelN_append stop_l_8_58 stop_l_8_59)) (LevelN_append stop_l_8_60 (LevelN_append stop_l_8_61 stop_l_8_62))) (LevelN_append (LevelN_append stop_l_8_63 (LevelN_append stop_l_8_64 stop_l_8_65)) (LevelN_append stop_l_8_66 (LevelN_append stop_l_8_67 stop_l_8_68))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_69 (LevelN_append stop_l_8_70 stop_l_8_71)) (LevelN_append stop_l_8_72 (LevelN_append stop_l_8_73 stop_l_8_74))) (LevelN_append (LevelN_append stop_l_8_75 (LevelN_append stop_l_8_76 stop_l_8_77)) (LevelN_append stop_l_8_78 (LevelN_append stop_l_8_79 stop_l_8_80)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_81 (LevelN_append stop_l_8_82 stop_l_8_83)) (LevelN_append stop_l_8_84 (LevelN_append stop_l_8_85 stop_l_8_86))) (LevelN_append (LevelN_append stop_l_8_87 (LevelN_append stop_l_8_88 stop_l_8_89)) (LevelN_append stop_l_8_90 (LevelN_append stop_l_8_91 stop_l_8_92)))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 415 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w0,w3,w4,w2,w17,w21,w188],[w3,w4,w1,w2,w17,w21,w188],[w13,w3,w4,w2,w17,w21,w188],[w167,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 415) (nx := stop_x_8) (decHints stop_P 380 [13886621710541327963,13884809554949681328,854289705467949236,17357072035809610763,12745383410336992151,8714993804311049652,12732467168075791883,6622558615381969136,4674555457246721465,12956780655773873852,13500590097538857909,12175920945093634907,17963446657816148729,7744999548446801831,14409186432955821947,16550928456340733071,833369389493587443,17938038211582267243,12816975627042541323,7952067413901895092,12746788683545686495,13095823079478707641,1034538315832149437,8871511710359414197,10024435428648246107,16077405904154571753,6596925395085818545,11194641406366518107,13026011839172294319,6618985211449161141,6605924264175225947,16077387964798709534,16089987471179117505,1144114075872376257,16094558210041288112,16081951739466856129,13313167363944650689,2160252137418650086,905470575474802620,13026293352163417003,17869074712202296759,13528463494648411419,12806178762351571380,51141244598923444,15922389319645445071,17345386225979820923,15122926049093930906,3022121712626823351,13096414474357415087,13200296160407713206,2158837985606745013,7753147650054011885,17501515444591221241,11499345572764973417,13166193456175618552,12644818556602424823,204491477461502]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w3,w4,w2,w15,w17,w21,w188],[w11,w3,w4,w2,w17,w21,w188],[w3,w4,w2,w176,w21,w188],[w44,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 415) (nx := stop_x_8) (decHints stop_P 339 [2165313260031020811,4254716335863237787,16072219099748305723,9803078595250090225,12894333065162857996,11194557359179160057,10416890940084253151,14533327970010972648,16197681704151397856,14536979396737419697,16840382442100357556,4268176164048712880,11172881325625406391,14407542541284760334,18282848348416297392,5497940338819174173,17428682734484922011,13020163499456399610,1012354500898124512,829472383506013707,12223809420301044750,4268863358499561097,819248252203546427,8123542701169753743,2157434167548907084,797187642908150783,4624624178680693471,4322819806775440063,1799754161814242015,3314089533867033311,10304567963390162928,3312170124358901618,8155444702889566017,1360047029077152479,3314011690058382778,16136729509106801617,818315974568439842,12731888017898146651,12733013911863406777,795970600294022576,13020103537358228556,3317828074179014128,2512795335569488303,16076621115528634549,1969658232311884289,3310243514471391674,17330464855540323682,18096271487355818541,17462039180733301293,6394871292630127149,6234847]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w3,w4,w2,w17,w21,w181,w188],[w50,w3,w4,w2,w17,w21,w188],[w169,w3,w4,w2,w17,w21,w188],[w639,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 415) (nx := stop_x_8) (decHints stop_P 404 [17347597401933713163,803044749338213917,16568952348338945631,5814346177984198495,17343418098552876814,3665687301948642093,6295784777133794547,16092824777614701279,3665742839953446450,16112746088741678583,6296003684773264178,14198792290903741007,15217088763378637648,2665905441597157967,16569839328859013855,6752387143280373237,18329498728234071372,4818603459026509685,5428318451650573652,4818582611970178571,8371621819625554102,5479486617490791179,13668627466432482059,5407504497465671856,838845979189775115,2158315741326035742,6332256041278769935,2157710324327390731,1991124414755633685,17311365285160288698,17594996117186207737,5922266436018762725,12777521348785397582,3311081270307794421,16112565747649359685,3671329850946860626,5971547696130903116,17357071714293120439,11902443524538991917,13642212259231650527,7862705188114329780,3389837357979521503,3670644741859635380,815345825343386415,7124426283189949151,16079590046358187504,5056966113682977634,7124525483098989279,11974501187300240887,16087689302128131263,3311323671736220770,17326156195293224934,8277377718453999405,17523316137846059763,16370399025401356082,17902617171716298737,17704183057767249371,8277417427156576045,11190120215315164667,13890425860411716319,16658249549281019056,2182922334955625291,17330659637291593205,5404598876282492973,11653695232405293835,16728671337167342363,3310956127583515825,6179640]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w3,w4,w2,w17,w21,w188,w191],[w429,w3,w4,w2,w17,w21,w188],[w279,w3,w4,w2,w17,w21,w188],[w3,w4,w2,w156,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 415) (nx := stop_x_8) (decHints stop_P 392 [17929356831704518411,5695792354620345274,797187708609900031,16091974930573238095,13786327584745762866,9579970804900475060,9430275864258957192,5438147122205044212,16090121416992404623,12667319307436161666,17892665535691763192,5469672292847507501,5695133732885245432,5699789168509157576,1491134442221204735,15837836211936501583,12867592602256733377,17623393806029028540,16124344604274940205,1011918256795768466,13886729462686092123,13884809554949681328,15783860149672784052,16191863476967967499,16194749693905415664,2158315727504484850,445283383099187027,9965071017423096651,3593772661280018872,5461682496563427861,3312407048644232321,3311474800223341497,16802351945306993113,1030141013786300747,17633198608488906575,11190208445763287341,15801964834008534091,3310397192397343819,17344683636431932170,3471695919479000010,3310340558165840139,4472611313963387670,17555839669696045791,9562728462960773677,13279790520711962414,1492019286723399908,17502594231944826443,16081891423718083641,4268132627551336866,16728108382014332699,8207162574411784385,13890761215453387611,14534770529266615728,13670031001176617952,6578734010875098549,5408360605528400607,4283965263578664539,25381449207]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w157,w3,w4,w2,w17,w21,w188],[w3,w226,w4,w2,w17,w21,w188],[w3,w4,w2,w17,w21,w73,w188],[w484,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 415) (nx := stop_x_8) (decHints stop_P 392 [12817456405564427931,13671166749159567557,16841508341768893641,17968119761385462656,17814848198297783548,16114779827767326507,1012284132142515042,13736787647444507451,12889519529134742421,16197672014317805769,16787781100854555569,13478042999952817077,13969985016549851007,9236310774977174454,4840795287685393275,9430437988808404469,13452473150292025252,15815318539098241977,5456971158776437691,12889226452686451423,12262727536580701683,11592084482536648185,12746610107199911610,16121579544057198005,3312797304552273586,17986020083010327931,18208862103226264365,17849272345142483757,12889156360120036141,12819811191832633183,13092497441845540534,14041993132014171568,13079261575904097714,1034538592412249585,890373872819955125,6600969786180176987,13026015294417847007,13670031005337367749,6175942650216852981,1034503395081379614,3311565563749712607,14243212118784533900,14220596980789917008,6540035742017278144,6103800655255459291,5412865794192977397,11573043459602105055,16099097220862162617,12591966026732559489,17705538792763663071,13066557159870547997,10046224254036038117,14042201845363791545,12962799185606926239,130320611254]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w87,w3,w4,w2,w17,w21,w188],[w3,w586,w4,w2,w17,w21,w188],[w3,w4,w2,w17,w21,w188,w259],[w319,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 415) (nx := stop_x_8) (decHints stop_P 387 [12731928702781165147,12736432331983733221,13026026085508560069,15194879454629197237,6569095947608974771,1038951586945165598,8659843428443444507,3340423964389465883,5561367083764046699,6714296765515721563,7867215382790452201,17929638634808352363,16072866973588888877,13095259029661596626,1016690772967066549,5425577708132445690,885801880337560719,5497501289003326283,2182922333076577099,18289926357918756341,12779955393155296557,1034626542071385621,18243504745326775883,17501285344450228712,15122857043692293677,7716553745774512286,5446591315568680731,16081891423721081803,6582973333339746786,1505808335171334879,5417317947508623032,868731886763292824,16347902917676735323,13670031005186069683,14649697167060874437,7939271874618515403,13500384436649537115,840114550315285003,907959777911967307,16348026576081237185,13025747136533085113,17706846290391543291,13524562280416525869,9841666712751775221,134852618703829785,18209384127187763104,16110962321920858157,6564631834414922305,13500384436665975263,5561371301428769503,17981045146885245771,17891655825871134253,2157522386540887597,1246124004187667200,325541645131]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w441,w3,w4,w2,w17,w21,w188],[w3,w4,w54,w17,w21,w188],[w3,w4,w2,w17,w21,w163,w188],[w52,w3,w4,w2,w17,w21,w188],[w52,w3,w4,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 415) (nx := stop_x_8) (decHints stop_P 379 [6575024502464257627,12736713786512050974,873235842107815349,17500947862405274380,16552070883930125750,13093573745401813840,2234593629748454836,5461724759431518990,3352007319333264158,3319404405560385161,5449124608269152991,8808827618930039183,16139227583092888287,18186343832358966818,16129692585028474413,8808792434829818514,3312772988448423710,13111070097826249213,17822426038328573452,17500841090037559085,2159927436831285083,12949864295841008670,17500757920434560595,6030855617119002253,16840570611391503134,868239793847174576,16093400323406389147,13671156922274398194,16717429959638496457,11190208501900173505,1052452796175595534,16112572814653823755,13381542153959817731,16839206142541150653,2159919877388671872,868239306618965038,3311187750164494139,1012217613144511858,12819279787270540443,1012217591446056435,908370381521161371,8447411063473609550,3351808279792449397,16112560318960701061,279112608298677763,9921677110336010680,8943577877866936475,13110843692245300895,7124507153128972091,17561990354125905807,3311651725785112245,4291616943111010397,16120066828215999327,17692456319237093635,418902917951500349]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w3,w4,w2,w17,w21,w188,w189],[w3,w4,w2,w17,w21,w189],[w356,w3,w4,w2,w17,w21,w188],[w356,w3,w4,w2,w17,w21],[w88,w3,w4,w2,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 415) (nx := stop_x_8) (decHints stop_P 358 [11172318305249237903,17559944046501236236,8277609510300783149,14496516520382334128,16158338123581470795,3310460671985655308,17913213451932400043,11236549213037526573,908332997052111707,868239919507348318,9561163859309605275,5520089999102687352,16112713551899777947,4465355580584014099,3358349681573251889,14258923744711991493,1359932816011931840,17522936752849501045,873305901614580447,16112668763693202206,908332996037943234,16117991037703265134,17704188555261752595,1432034298086252861,5520019628341935607,1052519170209209243,9155268910439786933,1566990016105281946,18140222419605053198,17631754027870660397,17573360259128088877,10440673302408710957,13177748790027935563,3319400082380546249,16479035047454315487,13023306072217173490,17719888589166733748,3312135708107315639,1454095481414817649,8150965806721614559,905736857943465751,4466748257601679710,16130751738792631265,9058950046874972195,4466922272570674764,2159689186942496562,2512865594881603470,3311397929507544925,10583205334493618007,11736339044911164926,16099574774798409599,3310694241728852194,17725937191582824335,16109443985350537277,18019992206502230531,5850784940605]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := [[w3,w4,w2,w17,w228,w21,w188],[w3,w4,w2,w17,w21,w188,w198],[w229,w3,w4,w2,w17,w21,w188],[w566,w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 415) (nx := stop_x_8) (decHints stop_P 402 [16931777440468827263,16478919393803309544,13784193596378988016,12867592599830525272,13092215577993183460,6895819562658446836,13034225786045672949,5448030690406727908,9823968366343965452,13669749513835268939,2584808149268870340,16480111723046757556,18059342275586017522,4674488202210894861,4674487102706101757,13599943674751299165,17880380483249179476,4674488202210894861,14648957441440813549,1032931329260735435,12699576471094853979,12771633189961463883,6464086419589320901,3340897826465522655,6752387143282921803,5428169213634000204,17346939937004342101,14208290288704668221,16085501057404117983,16069756021030371107,5042264235838320947,13968982814821237004,14636119892027303092,17907543288483398111,17435387039988511045,16092560895642886134,12939650743632918642,5041925328716297404,3311566492459267825,13022953130351785324,1869802311939665404,9824704785306482760,4465402388303053791,18405949723752314929,1492138296370877942,16081874146577933489,16071973003532825139,5427750101372417075,8304063990591081307,13273198384867118155,13025730364242704820,5466045668516541620,17358198198783200331,1233576866853998552,9359801522924364511,5902000619649229086,5421859944675363646,308590]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := (((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ stop_d_9_3)) ++ ((stop_d_9_4 ++ stop_d_9_5) ++ (stop_d_9_6 ++ (stop_d_9_7 ++ stop_d_9_8))))
set_option maxRecDepth 16384 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 stop_l_9_3)) (LevelN_append (LevelN_append stop_l_9_4 stop_l_9_5) (LevelN_append stop_l_9_6 (LevelN_append stop_l_9_7 stop_l_9_8))))
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 38 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w17,w21,w188]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 38) (nx := stop_x_9) (decHints stop_P 58 [14919432649295003487,16484246987706501362,17559439261943078384,13254316351419027276,18198984469556282799,14942098657262800663,12817045656485094598,17350031662601072837,9199479583815994141,14924450650416932045,190214200847096]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18440589157721077623
def wit : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 10]⟩, ⟨.not, [8]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 17) (p3 := 19) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129119__k13

theorem PEqualNP.Outside.V_meta_129119__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440589157721077623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440589157721077623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129119__k13.upper, PEqualNP.Outside.V_meta_129119__k13.lower⟩
