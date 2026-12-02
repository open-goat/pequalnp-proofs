import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129096__k13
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
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 11551909312352788560
def w4 : Nat := 13513256877861419912
def w5 : Nat := 16493559407081481444
def w6 : Nat := 18391855615719571260
def w7 : Nat := 2893606913523066920
def w8 : Nat := 3742548397101429744
def w9 : Nat := 790956753599204090
def w10 : Nat := 1234568085866942754
def w11 : Nat := 12786477398219731314
def w12 : Nat := 16490181655820559576
def w13 : Nat := 18374966859414961920
def w14 : Nat := 67555025218437360
def w15 : Nat := 11574427654092267680
def w16 : Nat := 3674993371882992384
def w17 : Nat := 15625477333024561368
def w18 : Nat := 17294086455919964160
def w19 : Nat := 18432388630850633676
def w20 : Nat := 2459565876494606882
def w21 : Nat := 57421771435671756
def w22 : Nat := 18442521884633399280
def w23 : Nat := 4919131752989213764
def w24 : Nat := 6868094230541131600
def w25 : Nat := 3744800231275377656
def w26 : Nat := 9838263505978427528
def w27 : Nat := 69806859392385272
def w28 : Nat := 16186184042337591456
def w29 : Nat := 1436670202978767856
def w30 : Nat := 11207378683738758024
def w31 : Nat := 3735792894579586008
def w32 : Nat := 11085779638345570776
def w33 : Nat := 3679497040230888208
def w34 : Nat := 17303093792615755808
def w35 : Nat := 4340410370284600380
def w36 : Nat := 3472328296227680304
def w37 : Nat := 17510262536618963712
def w38 : Nat := 47851476196393130
def w39 : Nat := 11596945995831746800
def w40 : Nat := 862452488622050296
def w41 : Nat := 11574990612635754658
def w42 : Nat := 15697536026590894552
def w43 : Nat := 6401964556533913816
def w44 : Nat := 17216961135462248174
def w45 : Nat := 1943895850660535034
def w46 : Nat := 1220494122279768304
def w47 : Nat := 1934888513964743386
def w48 : Nat := 17159539364026576418
def w49 : Nat := 16494122365624968422
def w50 : Nat := 790393795055717112
def w51 : Nat := 18431262713763659720
def w52 : Nat := 16584195732582884902
def w53 : Nat := 633891319966337228
def w54 : Nat := 18154287110368066544
def w55 : Nat := 18378344610675883788
def w56 : Nat := 17721934948970067440
def w57 : Nat := 2013139751509433328
def w58 : Nat := 16126510436727971788
def w59 : Nat := 16457530060298314852
def w60 : Nat := 1952903187356326682
def w61 : Nat := 17724749741687502330
def w62 : Nat := 6579859456275798864
def w63 : Nat := 781949416903412442
def w64 : Nat := 14051445245434970880
def w65 : Nat := 18085043209519168250
def w66 : Nat := 16475544733689898148
def w67 : Nat := 13531271551253003208
def w68 : Nat := 863015447165537274
def w69 : Nat := 4251462920413657856
def w70 : Nat := 6904123577324298192
def w71 : Nat := 14699973487531969536
def w72 : Nat := 61925439783567580
def w73 : Nat := 3038287259199220266
def w74 : Nat := 18229723555195321596
def w75 : Nat := 12153149036796881064
def w76 : Nat := 13889313184910721216
def w77 : Nat := 1431040617543898076
def w78 : Nat := 9856278179370010824
def w79 : Nat := 13527330841448594362
def w80 : Nat := 17207390840222969548
def w81 : Nat := 18422818335611355050
def w82 : Nat := 6172840429334713770
def w83 : Nat := 3684563667122271010
def w84 : Nat := 12249977906276641280
def w85 : Nat := 17198946462070664878
def w86 : Nat := 4307758774762355656
def w87 : Nat := 11683078652985254434
def w88 : Nat := 1080880403494997760
def w89 : Nat := 1446803456761533460
def w90 : Nat := 12713855746109911152
def w91 : Nat := 18380596444849831700
def w92 : Nat := 15498248702196504340
def w93 : Nat := 16945052158958037800
def w94 : Nat := 2930199218849720490
def w95 : Nat := 3544949948337500466
def w96 : Nat := 17652128089577682168
def w97 : Nat := 16933792988088298240
def w98 : Nat := 16981644464284691370
def w99 : Nat := 14179799793350001864
def w100 : Nat := 17149969068787297792
def w101 : Nat := 18413248040372076424
def w102 : Nat := 17188250249744412296
def w103 : Nat := 13474975696904305408
def w104 : Nat := 18384537154654240546
def w105 : Nat := 13484545992143584034
def w106 : Nat := 16474418816602924192
def w107 : Nat := 15046755950319947984
def w108 : Nat := 17908837185407744136
def w109 : Nat := 17940362863843014904
def w110 : Nat := 3396328892856938274
def w111 : Nat := 4253714754587605768
def w112 : Nat := 4254277713131092746
def w113 : Nat := 5787213827046133840
def w114 : Nat := 13524516048731159472
def w115 : Nat := 17447774138291909154
def w116 : Nat := 12898506148373639936
def w117 : Nat := 14738254668489084040
def w118 : Nat := 9291067801709084912
def w119 : Nat := 9869789184413698296
def w120 : Nat := 18444773718807347192
def w121 : Nat := 17053140199307537576
def w122 : Nat := 17870556004450629632
def w123 : Nat := 1263278971584778632
def w124 : Nat := 17153909778591706638
def w125 : Nat := 11599197830005694712
def w126 : Nat := 6845575888801652480
def w127 : Nat := 12175667378536360184
def w128 : Nat := 12288259087233755784
def w129 : Nat := 17197820544983690922
def w130 : Nat := 646276407923050744
def w131 : Nat := 13522827173100698538
def w132 : Nat := 11560916649048580208
def w133 : Nat := 17005851681654631424
def w134 : Nat := 17044132862611745928
def w135 : Nat := 6847827722975600392
def w136 : Nat := 561832626400004044
def w137 : Nat := 12171163710188464360
def w138 : Nat := 12259548201515919906
def w139 : Nat := 11719107999768421026
def w140 : Nat := 18377218693588909832
def w141 : Nat := 17363893315312349432
def w142 : Nat := 17798497310884296448
def w143 : Nat := 17325612134355234928
def w144 : Nat := 17812008315927983920
def w145 : Nat := 17866052336102733808
def w146 : Nat := 8102099357864587376
def w147 : Nat := 3526372316402430192
def w148 : Nat := 8574984534393648896
def w149 : Nat := 7378697629483820646
def w150 : Nat := 18388477864458649392
def w151 : Nat := 16204198715729174752
def w152 : Nat := 11013720944779237592
def w153 : Nat := 13328606475597691128
def w154 : Nat := 17577817561837401072
def w155 : Nat := 9860781847717906648
def w156 : Nat := 12150897202622933152
def w157 : Nat := 17050888365133589664
def w158 : Nat := 1369115177760330496
def w159 : Nat := 2497847057451721386
def w160 : Nat := 3684000708578784032
def w161 : Nat := 2604246222170760228
def w162 : Nat := 7214876693329110048
def w163 : Nat := 8606510212828919664
def w164 : Nat := 14767528512750406896
def w165 : Nat := 8594125124872206148
def w166 : Nat := 13902824189954408688
def w167 : Nat := 18156538944542014456
def w168 : Nat := 2810289049086994176
def w169 : Nat := 12943542831852598176
def w170 : Nat := 3688504376926679856
def w171 : Nat := 14703351238792891404
def w172 : Nat := 12295014589755599520
def w173 : Nat := 2495032264734286496
def w174 : Nat := 1247516132367143248
def w175 : Nat := 17053703157851024554
def w176 : Nat := 254457261656114056
def w177 : Nat := 8246779703540740722
def w178 : Nat := 18014673391583296000
def w179 : Nat := 70369817935872250
def w180 : Nat := 2820985261413246758
def w181 : Nat := 13369139490728753544
def w182 : Nat := 18377781652132396810
def w183 : Nat := 17654379923751630080
def w184 : Nat := 13526767882905107384
def w185 : Nat := 18158790778715962368
def w186 : Nat := 70932776479359228
def w187 : Nat := 12587190073825341102
def w188 : Nat := 13517760546209315736
def w189 : Nat := 17433700174704734704
def w190 : Nat := 16208702384077070576
def w191 : Nat := 11718545041224934048
def w192 : Nat := 12369888076039367594
def w193 : Nat := 12153711995340368042
def w194 : Nat := 17362204439681888498
def w195 : Nat := 17352634144442609872
def w196 : Nat := 15564677810327967744
def w197 : Nat := 60799522696593624
def w198 : Nat := 17364456273855836410
def w199 : Nat := 17316604797659443280
def w200 : Nat := 6124988953138320640
def w201 : Nat := 12718359414457806976
def w202 : Nat := 12297266423929547432
def w203 : Nat := 18086732085149629184
def w204 : Nat := 17582321230185296896
def w205 : Nat := 17649876255403734256
def w206 : Nat := 12749885092893077744
def w207 : Nat := 12658122850304700330
def w208 : Nat := 11577242446809702570
def w209 : Nat := 5859272520612467024
def w210 : Nat := 614750729487779976
def w211 : Nat := 4289744101370772360
def w212 : Nat := 12936787329330754440
def w213 : Nat := 11592442327483850976
def w214 : Nat := 14761898927315537116
def w215 : Nat := 17651002172490708212
def w216 : Nat := 17213020425657839328
def w217 : Nat := 18075472914279889624
def w218 : Nat := 1214864536844898524
def w219 : Nat := 723401728380766730
def w220 : Nat := 5642533481369980494
def w221 : Nat := 18420003542893920160
def w222 : Nat := 7270046630590833892
def w223 : Nat := 3738044728753533920
def w224 : Nat := 66992066674950382
def w225 : Nat := 17162917115287498286
def w226 : Nat := 17307597460963651632
def w227 : Nat := 1084258154755919628
def w228 : Nat := 16918030148870662856
def w229 : Nat := 16927600444109941482
def w230 : Nat := 17153346820048219660
def w231 : Nat := 17206264923135995592
def w232 : Nat := 17160665281113550374
def w233 : Nat := 18389040823002136370
def w234 : Nat := 17151094985874271748
def w235 : Nat := 16211517176794505466
def w236 : Nat := 2233819500556328704
def w237 : Nat := 17366145149486297344
def w238 : Nat := 2237197251817250572
def w239 : Nat := 16141147358858633216
def w240 : Nat := 17298590124267859984
def w241 : Nat := 1075813776603614958
def w242 : Nat := 17351508227355635916
def w243 : Nat := 298930986591585318
def w244 : Nat := 18070969245931993800
def w245 : Nat := 16150154695554424864
def w246 : Nat := 64177273957515492
def w247 : Nat := 56295854348697800
def w248 : Nat := 17709549861013353924
def w249 : Nat := 1138302174930669516
def w250 : Nat := 18084480250975681272
def w251 : Nat := 14468034567615334600
def w252 : Nat := 17723060866057041396
def w253 : Nat := 3617008641903833650
def w254 : Nat := 18378907569219370766
def w255 : Nat := 1292552815846101488
def w256 : Nat := 18360329937284300492
def w257 : Nat := 768438411859724970
def w258 : Nat := 12320347724212513530
def w259 : Nat := 18216212550151634124
def w260 : Nat := 632765402879363272
def w261 : Nat := 158191350719840818
def w262 : Nat := 12306273760625339080
def w263 : Nat := 1279041810802414016
def w264 : Nat := 732409065076558378
def w265 : Nat := 18429010879589711808
def w266 : Nat := 4539697694678990592
def w267 : Nat := 13455272147882261178
def w268 : Nat := 9857404096456984780
def w269 : Nat := 16583069815495910946
def w270 : Nat := 12315844055864617706
def w271 : Nat := 12261800035689867818
def w272 : Nat := 17365019232399323388
def w273 : Nat := 18288271243717967308
def w274 : Nat := 18438018216285503456
def w275 : Nat := 18379470527762857744
def w276 : Nat := 17222027762353630976
def w277 : Nat := 18439144133372477412
def w278 : Nat := 1945584726290995968
def w279 : Nat := 18397485201154441040
def w280 : Nat := 12610271374108307200
def w281 : Nat := 17063273453090303180
def w282 : Nat := 18383974196110753568
def w283 : Nat := 13473286821273844474
def w284 : Nat := 18433514547937607632
def w285 : Nat := 12252792698994076170
def w286 : Nat := 759431075163933322
def w287 : Nat := 1229501458975559952
def w288 : Nat := 17177554037418159714
def w289 : Nat := 1286923230411231708
def w290 : Nat := 17164043032374472242
def w291 : Nat := 17189376166831386252
def w292 : Nat := 17514766204966859536
def w293 : Nat := 16294835041230578210
def w294 : Nat := 18382848279023779612
def w295 : Nat := 18414373957459050380
def w296 : Nat := 14973571339666640844
def w297 : Nat := 16069088665292300032
def w298 : Nat := 17519269873314755360
def w299 : Nat := 12752699885610512634
def w300 : Nat := 13542530722122742768
def w301 : Nat := 17438203843052630528
def w302 : Nat := 18394107449893519172
def w303 : Nat := 1082006320581971716
def w304 : Nat := 11597508954375233778
def w305 : Nat := 3743674314188403700
def w306 : Nat := 68117983761924338
def w307 : Nat := 18298404497500732912
def w308 : Nat := 4263285049826884394
def w309 : Nat := 792645629229665024
def w310 : Nat := 3386758597617659648
def w311 : Nat := 3733541060405638096
def w312 : Nat := 3444180369053331404
def w313 : Nat := 13489049660491479858
def w314 : Nat := 3110345952765553450
def w315 : Nat := 17568810225141609424
def w316 : Nat := 12704848409414119504
def w317 : Nat := 16127636353814945744
def w318 : Nat := 18100243090193316656
def w319 : Nat := 13488486701947992880
def w320 : Nat := 68680942305411316
def w321 : Nat := 17519832831858242338
def w322 : Nat := 17303656751159242786
def w323 : Nat := 18389603781545623348
def w324 : Nat := 12908076443612918562
def w325 : Nat := 4261033215652936482
def w326 : Nat := 17595832235228984368
def w327 : Nat := 18376092776501935876
def w328 : Nat := 15924971278159633664
def w329 : Nat := 12731870419501494448
def w330 : Nat := 5692636791740321536
def w331 : Nat := 2373433219341099248
def w332 : Nat := 17348130476094714048
def w333 : Nat := 3689067335470166834
def w334 : Nat := 12659248767391674286
def w335 : Nat := 4968672104816067828
def w336 : Nat := 4901117079597630468
def w337 : Nat := 18157101903085501434
def w338 : Nat := 14482108531202509050
def w339 : Nat := 18017488184300730890
def w340 : Nat := 14915586609687482110
def w341 : Nat := 14124629856088278020
def w342 : Nat := 13514382794948393868
def w343 : Nat := 17808067606123575074
def w344 : Nat := 3675556330426479362
def w345 : Nat := 14902075604643794638
def w346 : Nat := 11538398307309101088
def w347 : Nat := 5823243173829300432
def w348 : Nat := 14178673876263027908
def w349 : Nat := 11576679488266215592
def w350 : Nat := 11595820078744772844
def w351 : Nat := 12655308057587265440
def w352 : Nat := 13479479365252201232
def w353 : Nat := 1195723946366341272
def w354 : Nat := 5711777382218878788
def w355 : Nat := 4267788718174780218
def w356 : Nat := 6147507294877799760
def w357 : Nat := 13545908473383664636
def w358 : Nat := 14770906264011328764
def w359 : Nat := 14756269341880667336
def w360 : Nat := 14844090874664635904
def w361 : Nat := 17940925822386501882
def w362 : Nat := 16909585770718358186
def w363 : Nat := 3074316605982386858
def w364 : Nat := 9280934547926319308
def w365 : Nat := 11881803018836157668
def w366 : Nat := 13545345514840177658
def w367 : Nat := 9802797117738747914
def w368 : Nat := 17015421976893910050
def w369 : Nat := 3029279922503428618
def w370 : Nat := 9847833801217706154
def w371 : Nat := 16932104112457837306
def w372 : Nat := 4299314396610050986
def w373 : Nat := 13844839459975249954
def w374 : Nat := 2518113565017252594
def w375 : Nat := 15983518966682279376
def w376 : Nat := 17523773541662651184
def w377 : Nat := 11599760788549181690
def w378 : Nat := 17072280789786094828
def w379 : Nat := 778571665642490574
def w380 : Nat := 3036035425025272354
def w381 : Nat := 6866968313454157644
def w382 : Nat := 66429108131463404
def w383 : Nat := 17014859018350423072
def w384 : Nat := 18387351947371675436
def w385 : Nat := 17009229432915553292
def w386 : Nat := 1079191527864536826
def w387 : Nat := 18396359284067467084
def w388 : Nat := 5497853135693827148
def w389 : Nat := 8309268101867795280
def w390 : Nat := 4610630471158349820
def w391 : Nat := 6902997660237324236
def w392 : Nat := 4249774044783196922
def w393 : Nat := 14916149568230969088
def w394 : Nat := 6848953640062574348
def w395 : Nat := 2929636260306233512
def w396 : Nat := 6915945706737524730
def w397 : Nat := 3732415143318664140
def w398 : Nat := 6510615555426900570
def w399 : Nat := 270220100873749440
def w400 : Nat := 18406492537850232688
def w401 : Nat := 6076574518398440532
def w402 : Nat := 17339123139398922400
def w403 : Nat := 6871471981802053468
def w404 : Nat := 3745363189818864634
def w405 : Nat := 14450019894223751304
def w406 : Nat := 3697511713622471504
def w407 : Nat := 15982393049595305420
def w408 : Nat := 4030783171366762480
def w409 : Nat := 6916508665281011708
def w410 : Nat := 12319784765669026552
def w411 : Nat := 4955161099772380356
def w412 : Nat := 4923635421337109588
def w413 : Nat := 4319017945632095216
def w414 : Nat := 14754017507706719424
def w415 : Nat := 5494475384432905280
def w416 : Nat := 1373618846108226320
def w417 : Nat := 15914838024376868060
def w418 : Nat := 10127624197330734220
def w419 : Nat := 15986896717943201244
def w420 : Nat := 9839389423065401484
def w421 : Nat := 14739380585576057996
def w422 : Nat := 9847270842674219176
def w423 : Nat := 12649678472152395660
def w424 : Nat := 18143027939498326984
def w425 : Nat := 4957412933946328268
def w426 : Nat := 11578931322440163504
def w427 : Nat := 1239071754214838578
def w428 : Nat := 11587938659135955152
def w429 : Nat := 17215835218375274218
def w430 : Nat := 777445748555516618
def w431 : Nat := 2531624570060940066
def w432 : Nat := 3963228146148325120
def w433 : Nat := 12316969972951591662
def w434 : Nat := 17072843748329581806
def w435 : Nat := 12605204747216924398
def w436 : Nat := 5533882482476993740
def w437 : Nat := 14901512646100307660
def w438 : Nat := 14180925710436975820
def w439 : Nat := 345656545701004492
def w440 : Nat := 17207953798766456526
def w441 : Nat := 57984729979158734
def w442 : Nat := 18430136796676685764
def w443 : Nat := 788704919425256178
def w444 : Nat := 4264973925457345328
def w445 : Nat := 17724186783144015352
def w446 : Nat := 14702225321705917448
def w447 : Nat := 17667890928795317552
def w448 : Nat := 3540446279989604642
def w449 : Nat := 774630955838081728
def w450 : Nat := 2461817710668554794
def w451 : Nat := 2495595223277773474
def w452 : Nat := 12144141700101089416
def w453 : Nat := 12727366751153598624
def w454 : Nat := 840497105426058154
def w455 : Nat := 16357323439557632768
def w456 : Nat := 2589609300040098800
def w457 : Nat := 8093092021168795728
def w458 : Nat := 17532780878358442832
def w459 : Nat := 2894169872066553898
def w460 : Nat := 238694422438478672
def w461 : Nat := 3612504973555937826
def w462 : Nat := 2464069544842502706
def w463 : Nat := 16782920098433788136
def w464 : Nat := 1579098714480973290
def w465 : Nat := 1148435428713435120
def w466 : Nat := 15336116641672254676
def w467 : Nat := 12987453598244582460
def w468 : Nat := 18386226030284701480
def w469 : Nat := 15492619116761634560
def w470 : Nat := 4938272343467771016
def w471 : Nat := 16888756304609340
def w472 : Nat := 15991963344834584046
def w473 : Nat := 17434263133248221682
def w474 : Nat := 16199695047381278928
def w475 : Nat := 5809732168785612960
def w476 : Nat := 9404222468949967490
def w477 : Nat := 12261237077146380840
def w478 : Nat := 4377002675611253950
def w479 : Nat := 4329151199414860820
def w480 : Nat := 8483222291805271482
def w481 : Nat := 2899236498957936700
def w482 : Nat := 4323521613979991040
def w483 : Nat := 13744632839234567870
def w484 : Nat := 13708040533907914300
def w485 : Nat := 1458062627631273020
def w486 : Nat := 4334780784849730600
def w487 : Nat := 12129504777970427988
def w488 : Nat := 4357299126589209720
def w489 : Nat := 14110555892501103570
def w490 : Nat := 17279449533789302732
def w491 : Nat := 14919527319491890956
def w492 : Nat := 4338721494654139446
def w493 : Nat := 4367432380371975324
def w494 : Nat := 3037724300655733288
def w495 : Nat := 17211894508570865372
def w496 : Nat := 4124234289585600828
def w497 : Nat := 7325779526396044714
def w498 : Nat := 1378685472999609122
def w499 : Nat := 14161785119958418568
def w500 : Nat := 17506321826814554866
def w501 : Nat := 8391460049216894068
def w502 : Nat := 13310591802206107832
def w503 : Nat := 2314885530818453536
def w504 : Nat := 38281180957114504
def w505 : Nat := 16348879061405328098
def w506 : Nat := 3327647950551526958
def w507 : Nat := 2516987647930278638
def w508 : Nat := 18062524867779689130
def w509 : Nat := 8138128704647753968
def w510 : Nat := 9151454082924314368
def w511 : Nat := 8613265715350763400
def w512 : Nat := 9799982325021313024
def w513 : Nat := 8140380538821701880
def w514 : Nat := 17834526657667463040
def w515 : Nat := 9259542123273814144
def w516 : Nat := 12934535495156806528
def w517 : Nat := 18410996206198128512
def w518 : Nat := 18386788988828188458
def w519 : Nat := 15348501729628968192
def w520 : Nat := 17938111029669066992
def w521 : Nat := 7416978810440935150
def w522 : Nat := 8632406305829320652
def w523 : Nat := 8429741230174008572
def w524 : Nat := 13272310621248993328
def w525 : Nat := 8622836010590042026
def w526 : Nat := 8285060884497855226
def w527 : Nat := 8642539559612086256
def w528 : Nat := 9867537350239750384
def w529 : Nat := 17330115802703130752
def w530 : Nat := 3713274552840106888
def w531 : Nat := 31525678435270768
def w532 : Nat := 1157442765409226768
def w533 : Nat := 28710885717835878
def w534 : Nat := 1083132237668945672
def w535 : Nat := 18422255377067868072
def w536 : Nat := 3490342969619263600
def w537 : Nat := 4541949528852938504
def w538 : Nat := 17917844522103535784
def w539 : Nat := 17546291883402130304
def w540 : Nat := 4051049678932293688
def w541 : Nat := 3528624150576378104
def w542 : Nat := 17926851858799327432
def w543 : Nat := 17690409270534796672
def w544 : Nat := 12648552555065421704
def w545 : Nat := 17332367636877078664
def w546 : Nat := 8680820740569200760
def w547 : Nat := 16638239752757634790
def w548 : Nat := 17178679954505133670
def w549 : Nat := 1224997790627664128
def w550 : Nat := 17853667248146020292
def w551 : Nat := 17844096952906741666
def w552 : Nat := 3510609477184794808
def w553 : Nat := 6944656592455360608
def w554 : Nat := 10304393179985645312
def w555 : Nat := 9866974391696263406
def w556 : Nat := 8825501086245354106
def w557 : Nat := 17852541331059046336
def w558 : Nat := 9870915101500672252
def w559 : Nat := 8140943497365188858
def w560 : Nat := 8462392825696253296
def w561 : Nat := 8970181431921507452
def w562 : Nat := 17843533994363254688
def w563 : Nat := 9870352142957185274
def w564 : Nat := 8141506455908675836
def w565 : Nat := 8318275438563586928
def w566 : Nat := 9182979761359585136
def w567 : Nat := 8536140394893047414
def w568 : Nat := 10995706271387654296
def w569 : Nat := 10416984888683040912
def w570 : Nat := 18403677745132797798
def w571 : Nat := 17795682518166861558
def w572 : Nat := 7234017283807667300
def w573 : Nat := 1175457438800810064
def w574 : Nat := 8390334132129920112
def w575 : Nat := 18226345803934399728
def w576 : Nat := 22518341739479120
def w577 : Nat := 2350914877601620128
def w578 : Nat := 14736002834315136128
def w579 : Nat := 3722844848079385514
def w580 : Nat := 14747824963728362666
def w581 : Nat := 9802234159195260936
def w582 : Nat := 8607073171372406642
def w583 : Nat := 14771469222554815742
def w584 : Nat := 9851774511022115000
def w585 : Nat := 2478706466973164134
def w586 : Nat := 3530875984750326016
def w587 : Nat := 8103225274951561332
def w588 : Nat := 17922348190451431608
def w589 : Nat := 10342674360942759816
def w590 : Nat := 13297080797162420360
def w591 : Nat := 2449995581255328256
def w592 : Nat := 3458817291183992832
def w593 : Nat := 9570295239278626
def w594 : Nat := 11063261296606091656
def w595 : Nat := 10054439586677427080
def w596 : Nat := 8584554829632927522
def w597 : Nat := 15963252459116748168
def w598 : Nat := 9261793957447762056
def w599 : Nat := 7089336938131513954
def w600 : Nat := 8246216744997253744
def w601 : Nat := 13801491652126752648
def w602 : Nat := 2748926567846913574
def w603 : Nat := 8102662316408074354
def w604 : Nat := 17931355527147223256
def w605 : Nat := 3544386989794013488
def w606 : Nat := 12258985242972432928
def w607 : Nat := 17076784458133990652
def w608 : Nat := 2353729670319055018
def w609 : Nat := 8224261361801261602
def w610 : Nat := 2482084218234086002
def w611 : Nat := 2819859344326272802
def w612 : Nat := 3381691970726276846
def w613 : Nat := 17068903038525172960
def w614 : Nat := 16352256812666249966
def w615 : Nat := 11596383037288259822
def w616 : Nat := 3741985438557942766
def w617 : Nat := 18370463191067066096
def w618 : Nat := 3674430413339505406
def w619 : Nat := 12799425444719931808
def w620 : Nat := 6144129543616877892
def w621 : Nat := 54044020174749888
def w622 : Nat := 18028747355170470450
def w623 : Nat := 1282419562063335884
def w624 : Nat := 1223308914997203194
def w625 : Nat := 17420189169661047232
def w626 : Nat := 16208139425533583598
def w627 : Nat := 355226840940283118
def w628 : Nat := 16204761674272661730
def w629 : Nat := 14073963587174450
def w630 : Nat := 1012762419733073422
def w631 : Nat := 4195730024608447034
def w632 : Nat := 17169109659265855044
def w633 : Nat := 12307399677712313036
def w634 : Nat := 63051356870541536
def w635 : Nat := 16195191379033383104
def w636 : Nat := 65866149587976426
def w637 : Nat := 17221464803810143998
def w638 : Nat := 18080539541171272426
def w639 : Nat := 16496374199798916334
def w640 : Nat := 16207576466990096620
def w641 : Nat := 17213583384201326306
def w642 : Nat := 787579002338282222
def w643 : Nat := 9982943851654580874
def w644 : Nat := 17718557197709145572
def w645 : Nat := 19140590478557252
def w646 : Nat := 2814792717434890
def w647 : Nat := 18374403900871474942
def w648 : Nat := 18441958926089912302
def w649 : Nat := 18371026149610553074
def w650 : Nat := 1211486785583976656
def w651 : Nat := 18067028536127584954
def w652 : Nat := 39407098044088460
def w653 : Nat := 4966983229185606894
def w654 : Nat := 18316982129435803186
def w655 : Nat := 16348316102861841120
def w656 : Nat := 3318640613855735310
def w657 : Nat := 17573313893489505248
def w658 : Nat := 4543638404483399438
def w659 : Nat := 18082228416801733360
def w660 : Nat := 16924785651392506592
def w661 : Nat := 12542153390346382862
def w662 : Nat := 4552645741179191086
def w663 : Nat := 13407420671685868048
def w664 : Nat := 4485090715960753726
def w665 : Nat := 1272849266824057258
def w666 : Nat := 1083695196212432650
def w667 : Nat := 1223871873540690172
def w668 : Nat := 17411181832965255584
def w669 : Nat := 211109453807616750
def w670 : Nat := 16205324632816148708
def w671 : Nat := 12252229740450589192
def w672 : Nat := 16207013508446609642
def w673 : Nat := 3472891254771167282
def w674 : Nat := 624321024727058602
def w675 : Nat := 931696389470948590
def w676 : Nat := 18220716218499529948
def w677 : Nat := 17573876852032992226
def w678 : Nat := 1205294241605619898
def w679 : Nat := 16492433489994507488
def w680 : Nat := 2372870260797612270
def w681 : Nat := 6191981019813271022
def w682 : Nat := 17717431280622171616
def w683 : Nat := 3530313026206839038
def w684 : Nat := 1291989857302614510
def w685 : Nat := 71495735022846206
def w686 : Nat := 1224434832084177150
def w687 : Nat := 17365582190942810366
def w688 : Nat := 17429196506356838880
def w689 : Nat := 17217524094005735152
def w690 : Nat := 1084821113299406606
def w691 : Nat := 17357137812790505696
def w692 : Nat := 17578380520380888050
def w693 : Nat := 13893816853258617040
def w694 : Nat := 18302908165848628736
def w695 : Nat := 1080317444951510782
def w696 : Nat := 17361078522594914542
def w697 : Nat := 1147872470169948142
def w698 : Nat := 922126094231669964
def w699 : Nat := 16448522723602523204
def w700 : Nat := 2462943627755528750
def w701 : Nat := 3324270199290605090
def w702 : Nat := 13892690936171643084
def w703 : Nat := 2513609896669356770
def w704 : Nat := 13494116287382862660
def w705 : Nat := 12751011009980051700
def w706 : Nat := 17631861582012150960
def w707 : Nat := 15770157678700714714
def w708 : Nat := 7359557039005263394
def w709 : Nat := 4899991162510656512
def w710 : Nat := 13532397468339977164
def w711 : Nat := 13329732392684665084
def w712 : Nat := 8372319458738336816
def w713 : Nat := 3182967604875373612
def w714 : Nat := 2372307302254125292
def w715 : Nat := 3395765934313451296
def w716 : Nat := 17343626807746818224
def w717 : Nat := 13764336388256612100
def w718 : Nat := 17312101129311547456
def w719 : Nat := 17496751531575276240
def w720 : Nat := 18443647801720373236
def w721 : Nat := 12876550765177647794
def w722 : Nat := 3694133962361549636
def w723 : Nat := 18443084843176886258
def w724 : Nat := 4540823611765964548
def w725 : Nat := 17483803485075075746
def w726 : Nat := 17460722184792109648
def w727 : Nat := 11741626341507900146
def w728 : Nat := 12269118496755198532
def w729 : Nat := 3671052662078583538
def w730 : Nat := 17492247863227380416
def w731 : Nat := 17452277806639804978
def w732 : Nat := 12611397291195281156
def w733 : Nat := 212235370894590706
def w734 : Nat := 17313227046398521412
def w735 : Nat := 14844653833208122882
def w736 : Nat := 18375529817958448898
def w737 : Nat := 18230849472282295552
def w738 : Nat := 11593568244570824932
def w739 : Nat := 202102117111825102
def w740 : Nat := 18210582964716764344
def w741 : Nat := 3491468886706237556
def w742 : Nat := 18424507211241815984
def w743 : Nat := 14988208261797302272
def w744 : Nat := 58547688522645712
def w745 : Nat := 11024980115648977152
def w746 : Nat := 13520012380383263648
def w747 : Nat := 12682330067674640384
def w748 : Nat := 3390136348878581516
def w749 : Nat := 13477790489621740298
def w750 : Nat := 18073221080105941712
def w751 : Nat := 3398580727030886186
def w752 : Nat := 13766588222430560012
def w753 : Nat := 17505758868271067888
def w754 : Nat := 18392981532806545216
def w755 : Nat := 13021231110853801140
def w756 : Nat := 15635047628263839994
def w757 : Nat := 15055763287015739632
def w758 : Nat := 13802617569213726604
def w759 : Nat := 8237209408301462096
def w760 : Nat := 13599952493558414524
def w761 : Nat := 16339308766166049472
def w762 : Nat := 3318077655312248332
def w763 : Nat := 2507417352691000012
def w764 : Nat := 13812750822996492208
def w765 : Nat := 2517550606473765616
def w766 : Nat := 14709543782771248162
def w767 : Nat := 11863788345444574372
def w768 : Nat := 4549267989918269218
def w769 : Nat := 17627357913664255136
def w770 : Nat := 11598071912918720756
def w771 : Nat := 3761688987579986996
def w772 : Nat := 3527498233489404148
def w773 : Nat := 17637491167447020740
def w774 : Nat := 12619841669347585826
def w775 : Nat := 356915716570744052
def w776 : Nat := 17583447147272270852
def w777 : Nat := 14766965554206919918
def w778 : Nat := 3964354063235299076
def w779 : Nat := 12539338597628947972
def w780 : Nat := 337212167548699822
def w781 : Nat := 13452457355164826288
def w782 : Nat := 2376810970602021116
def w783 : Nat := 12734685212218929338
def w784 : Nat := 17703920275578484144
def w785 : Nat := 18208331130542816432
def w786 : Nat := 2520365399191200506
def w787 : Nat := 12753262844153999612
def w788 : Nat := 12948046500200494000
def w789 : Nat := 7349986743765984768
def w790 : Nat := 17601461820663854148
def w791 : Nat := 13308339968032159920
def w792 : Nat := 8427489396000060660
def w793 : Nat := 18445899635894321148
def w794 : Nat := 14719114078010526788
def w795 : Nat := 14701099404618943492
def w796 : Nat := 13511005043687472
def w797 : Nat := 14612714913291487946
def w798 : Nat := 2459002917951119904
def w799 : Nat := 2315448489361940514
def w800 : Nat := 14123503939001304064
def w801 : Nat := 12734122253675442360
def w802 : Nat := 17614972825707541620
def w803 : Nat := 14846905667382070794
def w804 : Nat := 5769199153654550544
def w805 : Nat := 5788339744133107796
def w806 : Nat := 5826620925090222300
def w807 : Nat := 4918005835902239808
def w808 : Nat := 14717988160923552832
def w809 : Nat := 7957419012188434030
def w810 : Nat := 13511005043687472000
def w811 : Nat := 8282809050323907314
def w812 : Nat := 13477227531078253320
def w813 : Nat := 17470292480031388274
def w814 : Nat := 14177547959176053952
def w815 : Nat := 18445336677350834170
def w816 : Nat := 13835269164735971328
def w817 : Nat := 8603695420111484774
def w818 : Nat := 17646498504142812388
def w819 : Nat := 2521491316278174462
def w820 : Nat := 6126114870225294596
def w821 : Nat := 18134583561346022314
def w822 : Nat := 17605965489011749972
def w823 : Nat := 12803929113067827632
def w824 : Nat := 16498063075429377268
def w825 : Nat := 11529390970613309440
def w826 : Nat := 45036683478958240
def w827 : Nat := 9946914504871414282
def w828 : Nat := 153687682371944994
def w829 : Nat := 17501818158466659042
def w830 : Nat := 3399706644117860142
def w831 : Nat := 16353382729753223922
def w832 : Nat := 15602958991285082248
def w833 : Nat := 17214146342744813284
def w834 : Nat := 3529750067663352060
def w835 : Nat := 17699416607230588320
def w836 : Nat := 7397838219962377898
def w837 : Nat := 8426363478913086704
def w838 : Nat := 13326354641423743216
def w839 : Nat := 12442509728149187756
def w840 : Nat := 3362551380247719594
def w841 : Nat := 16333116222187692714
def w842 : Nat := 3673304496252531450
def w843 : Nat := 18441395967546425324
def w844 : Nat := 1244138381106221380
def w845 : Nat := 3326522033464553002
def w846 : Nat := 16330864388013744802
def w847 : Nat := 12172289627275438316
def w848 : Nat := 931133430927461612
def w849 : Nat := 16188998835055026346
def w850 : Nat := 17508573660988502778
def w851 : Nat := 6075448601311466576
def w852 : Nat := 2488276762212442760
def w853 : Nat := 15587196152067446864
def w854 : Nat := 16351130895579276010
def w855 : Nat := 12944105790396085154
def w856 : Nat := 3363677297334693550
def w857 : Nat := 3655289822860948154
def w858 : Nat := 17486055319249023658
def w859 : Nat := 3434610073814052778
def w860 : Nat := 15875430926332779600
def w861 : Nat := 17564306556793713600
def w862 : Nat := 4543075445939912460
def w863 : Nat := 14142644529479861316
def w864 : Nat := 4391076639198428400
def w865 : Nat := 4607252719897427952
def w866 : Nat := 4597119466114662348
def w867 : Nat := 4394454390459350268
def w868 : Nat := 4587549170875383722
def w869 : Nat := 12397473044670229516
def w870 : Nat := 11586812742048981196
def w871 : Nat := 11721359833942368938
def w872 : Nat := 25333134456914010
def w873 : Nat := 3720030055361950624
def w874 : Nat := 12439131976888265888
def w875 : Nat := 4548705031374782240
def w876 : Nat := 18203827462194920608
def w877 : Nat := 17555299220097921952
def w878 : Nat := 12173415544362412272
def w879 : Nat := 4337032619023678512
def w880 : Nat := 18059710075062254240
def w881 : Nat := 932259348014435568
def w882 : Nat := 14766402595663432940
def w883 : Nat := 12586064156738367146
def w884 : Nat := 17567684308054635468
def w885 : Nat := 17558114012815356842
def w886 : Nat := 912555798992391338
def w887 : Nat := 13470472028556409584
def w888 : Nat := 11600323747092668668
def w889 : Nat := 3529187109119865082
def w890 : Nat := 8498422172479419888
def w891 : Nat := 3512861311358742720
def w892 : Nat := 6913130914020089840
def w893 : Nat := 3745926148362351612
def w894 : Nat := 11934721121923933600
def w895 : Nat := 18400299993871875930
def w896 : Nat := 11889684438444975360
def w897 : Nat := 13541967763579255790
def w898 : Nat := 9809552620260591650
def w899 : Nat := 17581195313098322940
def w900 : Nat := 13848780169779658800
def w901 : Nat := 9548902814626120836
def w902 : Nat := 2515861730843304682
def w903 : Nat := 16495811241255429356
def w904 : Nat := 17161791198200524330
def w905 : Nat := 3729037392057742272
def w906 : Nat := 4553208699722678064
def w907 : Nat := 12317532931495078640
def w908 : Nat := 6848390681519087370
def w909 : Nat := 18228597638108347640
def w910 : Nat := 2498972974538695342
def w911 : Nat := 17070028955612146916
def w912 : Nat := 3678371123143914252
def w913 : Nat := 18172301783759649840
def w914 : Nat := 3670489703535096560
def w915 : Nat := 13808247154648596384
def w916 : Nat := 11790603734791267232
def w917 : Nat := 11577805405353189548
def w918 : Nat := 18181309120455441488
def w919 : Nat := 3598431009968763376
def w920 : Nat := 17073406706873068784
def w921 : Nat := 11565420317396476032
def w922 : Nat := 12658685808848187308
def w923 : Nat := 3677808164600427274
def w924 : Nat := 3516239062619664588
def w925 : Nat := 3650786154513052330
def w926 : Nat := 12460524401540771052
def w927 : Nat := 9838826464521914506
def w928 : Nat := 273597852134671308
def w929 : Nat := 2569905751018054570
def w930 : Nat := 745920070120245850
def w931 : Nat := 12695841072718327856
def w932 : Nat := 13416990966925146674
def w933 : Nat := 15403671666890692036
def w934 : Nat := 4556586450983599932
def w935 : Nat := 3972798441387603746
def w936 : Nat := 12157652705144776888
def w937 : Nat := 3635023315295416946
def w938 : Nat := 12360317780800088968
def w939 : Nat := 14472538235963230424
def w940 : Nat := 935637099275357436
def w941 : Nat := 17341937932116357290
def w942 : Nat := 408144944028059050
def w943 : Nat := 12577619778586062476
def w944 : Nat := 18037191733322775120
def w945 : Nat := 14772032181098302720
def w946 : Nat := 13441198184295086728
def w947 : Nat := 8228765030149157426
def w948 : Nat := 13454709189338774200
def w949 : Nat := 8463518742783227252
def w950 : Nat := 6195358771074192890
def w951 : Nat := 18068717411758045888
def w952 : Nat := 17711801695187301836
def w953 : Nat := 12613649125369229068
def w954 : Nat := 4556023492440112954
def w955 : Nat := 12263488911320328752
def w956 : Nat := 359167550744691964
def w957 : Nat := 17339686097942409378
def w958 : Nat := 214487205068538618
def w959 : Nat := 17349256393181688004
def w960 : Nat := 17350382310268661960
def w961 : Nat := 646839366466537722
def w962 : Nat := 17359952605507940586
def w963 : Nat := 936200057818844414
def w964 : Nat := 12667693145543978956
def w965 : Nat := 17708423943926379968
def w966 : Nat := 18028184396626983472
def w967 : Nat := 18071532204475480778
def w968 : Nat := 12320910682756000508
def w969 : Nat := 3832621764059346224
def w970 : Nat := 3906369333256140342
def w971 : Nat := 3977302109735499570
def w972 : Nat := 12301770092277443256
def w973 : Nat := 3976739151192012592
def w974 : Nat := 359730509288178942
def w975 : Nat := 17357700771333992674
def w976 : Nat := 12299518258103495344
def w977 : Nat := 4553771658266165042
def w978 : Nat := 417715239267337676
def w979 : Nat := 4182219019564759562
def w980 : Nat := 18436892299198529500
def w981 : Nat := 1151250221430870010
def w982 : Nat := 14911082941339586286
def w983 : Nat := 5764695485306654720
def w984 : Nat := 3619260476077781562
def w985 : Nat := 12289385004320729740
def w986 : Nat := 427848493050103280
def w987 : Nat := 4193478190434499122
def w988 : Nat := 1151813179974356988
def w989 : Nat := 430663285767538170
def w990 : Nat := 12302333050820930234
def w991 : Nat := 14829453952533974476
def w992 : Nat := 12288822045777242762
def w993 : Nat := 12278688791994477158
def w994 : Nat := 17326738051442208884
def w995 : Nat := 17345878641920766136
def w996 : Nat := 1119161584452112264
def w997 : Nat := 12262925952776841774
def w998 : Nat := 12313592221690669794
def w999 : Nat := 724527645467740686
def w1000 : Nat := 3039413176286194222
def w1001 : Nat := 11737122673160004322
def w1002 : Nat := 10002084442133138126
def w1003 : Nat := 12313029263147182816
def w1004 : Nat := 12253918616081050126
def w1005 : Nat := 17362767398225375476
def w1006 : Nat := 1100020993973555012
def w1007 : Nat := 18082791375345220338
def w1008 : Nat := 55169937261723844
def w1009 : Nat := 16925348609935993570
def w1010 : Nat := 12551160727042174510
def w1011 : Nat := 12318095890038565618
def w1012 : Nat := 17310975212224573500
def w1013 : Nat := 1134924423669747648
def w1014 : Nat := 12304021926451391168
def w1015 : Nat := 4192915231891012144
def w1016 : Nat := 17702231399948023210
def w1017 : Nat := 720586935663331840
def w1018 : Nat := 788141960881769200
def w1019 : Nat := 12298955299560008366
def w1020 : Nat := 14702788280249404426
def w1021 : Nat := 4542512487396425482
def w1022 : Nat := 17341374973572870312
def w1023 : Nat := 17317730714746417236
def w1024 : Nat := 3475706047488602172
def w1025 : Nat := 12613086166825742090
def w1026 : Nat := 17296901248637399050
def w1027 : Nat := 14755143424793693380
def w1028 : Nat := 12295577548299086498
def w1029 : Nat := 12253355657537563148
def w1030 : Nat := 3475143088945115194
def w1031 : Nat := 647402325010024700
def w1032 : Nat := 17346441600464253114
def w1033 : Nat := 18175679535020571708
def w1034 : Nat := 5832250510525092080
def w1035 : Nat := 17360515564051427564
def w1036 : Nat := 792082670686178046
def w1037 : Nat := 17308160419507138610
def w1038 : Nat := 17356011895703531740
def w1039 : Nat := 5479838462302243852
def w1040 : Nat := 16484552070385689796
def w1041 : Nat := 3093457196460944110
def w1042 : Nat := 14970193588405718976
def w1043 : Nat := 6269106340270987008
def w1044 : Nat := 12322036599842974464
def w1045 : Nat := 18398611118241414996
def w1046 : Nat := 12547782975781252642
def w1047 : Nat := 11740500424420926190
def w1048 : Nat := 18040006526040210010
def w1049 : Nat := 12316407014408104684
def w1050 : Nat := 17216398176918761196
def w1051 : Nat := 4921383587163161676
def w1052 : Nat := 12264051869863815730
def w1053 : Nat := 12307962636255800014
def w1054 : Nat := 736912733424454202
def w1055 : Nat := 5495601301519879236
def w1056 : Nat := 13763210471169638144
def w1057 : Nat := 11072831591845370282
def w1058 : Nat := 13767714139517533968
def w1059 : Nat := 16352819771209736944
def w1060 : Nat := 10064009881916705706
def w1061 : Nat := 13306651092401698986
def w1062 : Nat := 2522054274821661440
def w1063 : Nat := 13306088133858212008
def w1064 : Nat := 9861907764804880604
def w1065 : Nat := 12730181543871033514
def w1066 : Nat := 8286749760128316160
def w1067 : Nat := 15972822754356026794
def w1068 : Nat := 8296320055367594786
def w1069 : Nat := 10137194492570012846
def w1070 : Nat := 13311154760749594810
def w1071 : Nat := 17918407480647022762
def w1072 : Nat := 10159149875766004988
def w1073 : Nat := 9991951188350372522
def w1074 : Nat := 12632789715847786320
def w1075 : Nat := 13450768479534365354
def w1076 : Nat := 15910334356028972236
def w1077 : Nat := 12465028069888666876
def w1078 : Nat := 3506668767380385962
def w1079 : Nat := 4326899365240912908
def w1080 : Nat := 12677826399326744560
def w1081 : Nat := 283731105917436912
def w1082 : Nat := 4544201363026886416
def w1083 : Nat := 11741063382964413168
def w1084 : Nat := 12272496248016120400
def w1085 : Nat := 9982380893111093896
def w1086 : Nat := 18206642254912355498
def w1087 : Nat := 264027556895392682
def w1088 : Nat := 16929289319740402416
def w1089 : Nat := 13776721476213325616
def w1090 : Nat := 12646300720891473792
def w1091 : Nat := 8354304785346753520
def w1092 : Nat := 13891565019084669128
def w1093 : Nat := 12619278710804098848
def w1094 : Nat := 12966061173592077296
def w1095 : Nat := 16861734294521965056
def w1096 : Nat := 13522264214557211560
def w1097 : Nat := 8318838397107073906
def w1098 : Nat := 18162168529976884236
def w1099 : Nat := 9852337469565601978
def w1100 : Nat := 13513819836404906890
def w1101 : Nat := 12433502391453396108
def w1102 : Nat := 6555652238905858810
def w1103 : Nat := 10136068575483038890
def w1104 : Nat := 10126498280243760264
def w1105 : Nat := 12946357624570033066
def w1106 : Nat := 13901135314323947754
def w1107 : Nat := 16915778314696714944
def w1108 : Nat := 18182435037542415444
def w1109 : Nat := 6123863036051346684
def w1110 : Nat := 12541590431802895884
def w1111 : Nat := 17555862178641408930
def w1112 : Nat := 913681716079365294
def w1113 : Nat := 3511172435728281786
def w1114 : Nat := 7407408515201656524
def w1115 : Nat := 8282246091780420336
def w1116 : Nat := 13799239817952804736
def w1117 : Nat := 3026465129785993728
def w1118 : Nat := 17653254006664656124
def w1119 : Nat := 11822129413226538
def w1120 : Nat := 18440833009002938346
def w1121 : Nat := 1166450102105018416
def w1122 : Nat := 3092331279373970154
def w1123 : Nat := 12286007253059807872
def w1124 : Nat := 16486803904559637708
def w1125 : Nat := 9271364252687040682
def w1126 : Nat := 4551519824092217130
def w1127 : Nat := 13416428008381659696
def w1128 : Nat := 16879748967913548352
def w1129 : Nat := 786453085251308266
def w1130 : Nat := 16198569130294304972
def w1131 : Nat := 18373840942327987964
def w1132 : Nat := 1513232564892996864
def w1133 : Nat := 17204013088962047680
def w1134 : Nat := 7668058320836127338
def w1135 : Nat := 15402545749803718080
def w1136 : Nat := 6143003626529903936
def w1137 : Nat := 13811061947366031274
def w1138 : Nat := 16873556423935191594
def w1139 : Nat := 15384531076412134784
def w1140 : Nat := 9163276212337540906
def w1141 : Nat := 17639743001620968652
def w1142 : Nat := 3096834947721865978
def w1143 : Nat := 18026495520996522538
def w1144 : Nat := 15407049418151613904
def w1145 : Nat := 4593741714853740480
def w1146 : Nat := 8444378152304670000
def w1147 : Nat := 12176793295623334140
def w1148 : Nat := 18206079296368868520
def w1149 : Nat := 13871298511519137920
def w1150 : Nat := 47288517652906152
def w1151 : Nat := 18326552424675081812
def w1152 : Nat := 3463320959531888656
def w1153 : Nat := 11673508357745975808
def w1154 : Nat := 2319389199166349360
def w1155 : Nat := 9277556796665397440
def w1156 : Nat := 4191226356260551210
def w1157 : Nat := 12595634451977645772
def w1158 : Nat := 3042790927547116090
def w1159 : Nat := 16918593107414149834
def w1160 : Nat := 3703704257600828262
def w1161 : Nat := 3467824627879784480
def w1162 : Nat := 23644258826453076
def w1163 : Nat := 18350759642045021866
def w1164 : Nat := 3707082008861750130
def w1165 : Nat := 12321473641299487486
def w1166 : Nat := 12369325117495880616
def w1167 : Nat := 18278137989935201704
def w1168 : Nat := 3706519050318263152
def w1169 : Nat := 12657559891761213352
def w1170 : Nat := 14760773010228563160
def w1171 : Nat := 12105860519143974912
def w1172 : Nat := 215613122155512574
def w1173 : Nat := 17358263729877479652
def w1174 : Nat := 14954993707731570570
def w1175 : Nat := 191968863329059498
def w1176 : Nat := 13890439101997695172
def w1177 : Nat := 6124425994594833662
def w1178 : Nat := 12367073283321932704
def w1179 : Nat := 3743111355644916722
def w1180 : Nat := 14758521176054615248
def w1181 : Nat := 18230286513738808574
def w1182 : Nat := 45599642022445218
def w1183 : Nat := 18301782248761654780
def w1184 : Nat := 38844139500601482
def w1185 : Nat := 3686815501296218922
def w1186 : Nat := 12154274953883855020
def w1187 : Nat := 12441383811062213800
def w1188 : Nat := 3720593013905437602
def w1189 : Nat := 287108857178358780
def w1190 : Nat := 12008468691120727718
def w1191 : Nat := 17326175092898721906
def w1192 : Nat := 17354885978616557784
def w1193 : Nat := 11722485751029342894
def w1194 : Nat := 12538212680541974016
def w1195 : Nat := 12583812322564419234
def w1196 : Nat := 48977393283367086
def w1197 : Nat := 12583249364020932256
def w1198 : Nat := 11578368363896676526
def w1199 : Nat := 3508357643010846896
def w1200 : Nat := 18227471721021373684
def w1201 : Nat := 3724533723709846448
def w1202 : Nat := 12655871016130752418
def w1203 : Nat := 17319419590376878170
def w1204 : Nat := 13892127977628156106
def w1205 : Nat := 18423944252698329006
def w1206 : Nat := 17676898265491109200
def w1207 : Nat := 18184686871716363356
def w1208 : Nat := 5836754178872987904
def w1209 : Nat := 6704836252929907980
def w1210 : Nat := 13853283838127554624
def w1211 : Nat := 18427322003959250874
def w1212 : Nat := 14964001044427362218
def w1213 : Nat := 6072070850050544708
def w1214 : Nat := 12586627115281854124
def w1215 : Nat := 3727348516427281338
def w1216 : Nat := 11791166693334754210
def w1217 : Nat := 12443072686692674734
def w1218 : Nat := 16928726361196915438
def w1219 : Nat := 11082401887084648908
def w1220 : Nat := 12821943786459410928
def w1221 : Nat := 16496937158342403312
def w1222 : Nat := 9996454856698268346
def w1223 : Nat := 13402917003337972224
def w1224 : Nat := 13441761142838573706
def w1225 : Nat := 52355144544288954
def w1226 : Nat := 772942080207620794
def w1227 : Nat := 13405731796055407114
def w1228 : Nat := 8084084684473004080
def w1229 : Nat := 17941488780929988860
def w1230 : Nat := 17927977775886301388
def w1231 : Nat := 10014469530089851642
def w1232 : Nat := 11957239463663412720
def w1233 : Nat := 14249606652742387136
def w1234 : Nat := 6129492621486216464
def w1235 : Nat := 14469160484702308556
def w1236 : Nat := 17269879238550024106
def w1237 : Nat := 15010726603536781392
def w1238 : Nat := 12163282290579646668
def w1239 : Nat := 4231759371391613626
def w1240 : Nat := 6893427364998045610
def w1241 : Nat := 10000958525046164170
def w1242 : Nat := 13419242801099094586
def w1243 : Nat := 4380943385415662796
def w1244 : Nat := 4227255703043717802
def w1245 : Nat := 12451517064844979404
def w1246 : Nat := 229687085742687024
def w1247 : Nat := 6533133897166379690
def w1248 : Nat := 765623619142290080
def w1249 : Nat := 12680641192044179450
def w1250 : Nat := 11532205763330744330
def w1251 : Nat := 3691882128187601724
def w1252 : Nat := 3691319169644114746
def w1253 : Nat := 12298392341016521388
def w1254 : Nat := 12275311040733555290
def w1255 : Nat := 11793418527508702122
def w1256 : Nat := 12441946769605700778
def w1257 : Nat := 12266303704037763642
def w1258 : Nat := 12306836719168826058
def w1259 : Nat := 14987082344710328316
def w1260 : Nat := 11937535914641368490
def w1261 : Nat := 9223512776490647552
def w1262 : Nat := 36029346783166592
def w1263 : Nat := 2251834173947912
def w1264 : Nat := 8070573679429316608
def w1265 : Nat := 9836011671804479616
def w1266 : Nat := 18446462594437808126
def w1267 : Nat := 4503668347895824
def w1268 : Nat := 3940709804408846
def w1269 : Nat := 1152939097061330944
def w1270 : Nat := 18369900232523579118
def w1271 : Nat := 2305878194122661888
def w1272 : Nat := 9007336695791648
def w1273 : Nat := 49540351826854064
def w1274 : Nat := 18014673391583296
def w1275 : Nat := 562958543486978
def w1276 : Nat := 4629771061636907072
def w1277 : Nat := 868082074056920076
def w1278 : Nat := 2450558539798815234
def w1279 : Nat := 18373277983784500986
def w1280 : Nat := 21392424652505164
def w1281 : Nat := 14721365912184474700
def w1282 : Nat := 9268549459969605792
def w1283 : Nat := 3602934678316659200
def w1284 : Nat := 18086169126606142206
def w1285 : Nat := 14757958217511128270
def w1286 : Nat := 6182410724573992396
def w1287 : Nat := 5835065303242526970
def w1288 : Nat := 14465782733441386688
def w1289 : Nat := 3616445683360346672
def w1290 : Nat := 15923845361072659708
def w1291 : Nat := 9944099712153979392
def w1292 : Nat := 18225219886847425772
def w1293 : Nat := 12250540864820128258
def w1294 : Nat := 13898320521606512864
def w1295 : Nat := 868645032600407054
def w1296 : Nat := 18420566501437407138
def w1297 : Nat := 904111420840086668
def w1298 : Nat := 1128731879691390890
def w1299 : Nat := 18413810998915563402
def w1300 : Nat := 8430867147260982528
def w1301 : Nat := 6192543978356758000
def w1302 : Nat := 18446462603027742720
def w1303 : Nat := 18446744069414584320

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 12442509728149187756
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,128]
def s1_QM : List Nat := [1,2,16,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 2006384248987589592
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (12297829382473034410,3,[1,3,2],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (3689348814741910323,3,[3,2,0],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_3 : SliceProp true s2_R s2_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_4 : SliceProp true s2_R s2_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_5 : SliceProp true s2_R s2_T (17361641481138401520,3,[3,0,1],true) := mkSlice (w := 4) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_6 : SliceProp true s2_R s2_T (71777214294589695,3,[1,2,0],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_7 : SliceProp true s2_R s2_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(6148914691236517205,3,[2,3,1],false),(12297829382473034410,3,[1,3,2],false),(3689348814741910323,3,[3,2,0],false),(14757395258967641292,3,[0,2,3],false),(1085102592571150095,3,[0,3,1],false),(17361641481138401520,3,[3,0,1],true),(71777214294589695,3,[1,2,0],false),(18374966859414961920,3,[2,1,0],true)]
set_option maxRecDepth 16384 in
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_7
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0,2]],[3,4,6,7,8,9,11,12],[0,1,2,5,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16,64,128,256,512,2048,4096]
def s2_QM : List Nat := [1,2,4,32,1024,8192,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 8 8 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,1,4,2,7,5,6,77,80,268,28,14,10,41,15],[30,45,267,1271,8,9,12,11,42,6006,1276,72,16,33,287,34],[81,7015,56,1811,121,58,32,36,74,75,521,13,61,92,802,52],[82,207,7010,21,38,39,43,85,5753,22,40,83,111,115,7016,125],[126,29,50,65,78,522,6027,5780,18,20,31,35,49,64,70,68],[91,47,253,1647,616,5767,122,152,44,26,79,218,119,46,1206,271],[273,1632,835,849,1278,149,55,84,117,1211,426,254,619,671,717,5803],[6118,148,51,164,165,57,180,93,208,95,99,114,205,1478,1560,1180],[657,665,796,4571,5105,25,62,71,86,206,252,633,775,1024,5819,797],[2118,2501,19,124,23,27,147,66,69,87,204,98,101,102,112,130],[155,248,265,1407,295,332,1475,1629,1727,617,711,872,5825,4544,17,153],[156,37,54,73,193,195,200,96,217,116,1209,160,266,330,1750,674],[673,2065,715,6509,2299,2498,4446,151,159,48,216,103,105,1146,1144,110],[264,286,288,327,1640,1280,488,562,656,845,937,2071,94,5866,2117,2293],[2528,3703,128,146,150,166,67,202,90,203,97,229,118,1262,1279,209],[251,308,356,482,499,500,1645,1646,487,558,1726,1753,631,638,629,771],[795,794,828,930,974,1028,1084,6020,2304,2348,2496]]
def s2_d_1 : List (List Nat) := [[w3,w4],[w5,w6],[w7,w8],[w9,w10],[w0,w11],[w12,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 6 = s2_d_1.length := rfl
def s2_d_2_0 : List (List Nat) := [[w14,w15,w4],[w16,w17,w18],[w14,w5,w19],[w9,w20,w16],[w21,w5,w22],[w21,w23,w24],[w25,w26,w15],[w27,w15,w4],[w8,w26,w15],[w8,w26,w28],[w29,w26,w15],[w14,w30,w15],[w31,w17,w2],[w8,w17,w2],[w8,w32,w2],[w9,w0,w4],[w33,w17,w18],[w16,w17,w34],[w35,w17,w13],[w36,w17,w37],[w38,w39,w4],[w40,w0,w4],[w14,w41,w4],[w16,w42,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2_0 : LevelN true s2_T 2 s2_d_2_0 := levelStep_fast (nl := 6) (nx := s2_x_1) (decHints s2_P 3 [10165019]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_d_2_1 : List (List Nat) := [[w16,w43,w18],[w16,w26,w3],[w9,w44,w19],[w8,w1,w5],[w45,w44,w19],[w46,w5,w19],[w47,w48,w13],[w9,w48,w13],[w14,w49,w19],[w50,w44,w19],[w9,w44,w51],[w9,w52,w13],[w53,w5,w22],[w21,w5,w54],[w35,w5,w13],[w36,w5,w55],[w38,w48,w56],[w57,w1,w5],[w14,w58,w5],[w21,w59,w22],[w21,w60,w22],[w21,w44,w61],[w21,w23,w62],[w63,w20,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2_1 : LevelN true s2_T 2 s2_d_2_1 := levelStep_fast (nl := 6) (nx := s2_x_1) (decHints s2_P 5 [323392088987]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_d_2_2 : List (List Nat) := [[w20,w64,w65],[w14,w66,w19],[w14,w15,w67],[w68,w20,w16],[w9,w20,w69],[w21,w23,w70],[w20,w71,w61],[w72,w23,w24],[w7,w71,w22],[w73,w8,w74],[w8,w35,w0],[w8,w75,w76],[w77,w24,w0],[w8,w78,w15],[w21,w24,w79],[w10,w18,w65],[w9,w80,w81],[w9,w82,w1],[w9,w83,w84],[w9,w85,w19],[w9,w86,w0],[w9,w16,w87],[w21,w88,w89],[w14,w7,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2_2 : LevelN true s2_T 2 s2_d_2_2 := levelStep_fast (nl := 6) (nx := s2_x_1) (decHints s2_P 8 [12934090512564701979,2]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_d_2_3 : List (List Nat) := [[w7,w1,w6],[w10,w3,w0],[w7,w64,w2],[w10,w61,w13],[w0,w11,w13],[w0,w12,w13],[w84,w0,w11],[w0,w11,w81],[w10,w0,w90],[w7,w1,w91],[w0,w11,w1],[w35,w1,w92],[w0,w11,w2],[w7,w1,w92],[w0,w11,w61],[w0,w11],[w35,w1,w93],[w10,w0,w11],[w3,w0,w11],[w94,w1,w6],[w95,w3,w0],[w84,w12,w13],[w12,w13,w81],[w10,w96,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2_3 : LevelN true s2_T 2 s2_d_2_3 := levelStep_fast (nl := 6) (nx := s2_x_1) (decHints s2_P 9 [18234999082734828815,900048]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_d_2_4 : List (List Nat) := [[w7,w97,w2],[w0,w93,w2],[w35,w92,w2],[w35,w93,w2],[w12,w2,w13],[w7,w93,w2],[w3,w12,w13],[w12,w13],[w10,w12,w13],[w12,w61,w13],[w98,w2,w6],[w3,w99,w13],[w38,w0,w11],[w36,w1,w92],[w38,w12,w13],[w36,w93,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2_4 : LevelN true s2_T 2 s2_d_2_4 := levelStep_fast (nl := 6) (nx := s2_x_1) (decHints s2_P 3 [225834847]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_d_2 : List (List Nat) := ((s2_d_2_0 ++ s2_d_2_1) ++ (s2_d_2_2 ++ (s2_d_2_3 ++ s2_d_2_4)))
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := (LevelN_append (LevelN_append s2_l_2_0 s2_l_2_1) (LevelN_append s2_l_2_2 (LevelN_append s2_l_2_3 s2_l_2_4)))
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 112 = s2_d_2.length := by decide +kernel
def s2_d_3_0 : List (List Nat) := [[w0,w100,w2,w101],[w0,w102,w2,w13],[w0,w4,w2,w13],[w0,w103,w2,w104],[w0,w105,w2,w13],[w0,w4,w2,w104],[w0,w48,w2,w101],[w0,w48,w2,w13],[w0,w103,w2,w101],[w26,w106,w2,w13],[w15,w4,w2,w13],[w16,w17,w2,w13],[w0,w4,w18,w2],[w14,w0,w4,w2],[w14,w26,w15,w103],[w16,w26,w107,w18],[w0,w103,w2,w108],[w14,w23,w15,w101],[w20,w16,w18,w109],[w110,w1,w109,w13],[w20,w111,w2,w13],[w20,w8,w26,w2],[w0,w100,w2,w104],[w5,w2,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_0 : LevelN true s2_T 3 s2_d_3_0 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 9 [12365665886694845339,43]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_1 : List (List Nat) := [[w14,w23,w15,w19],[w20,w16,w18,w65],[w9,w20,w1,w13],[w21,w5,w2,w13],[w21,w23,w15,w22],[w20,w112,w2,w13],[w21,w88,w23,w113],[w21,w0,w114,w2],[w0,w48,w2,w22],[w14,w1,w5,w13],[w20,w8,w0,w2],[w16,w0,w2,w115],[w0,w116,w2,w101],[w73,w83,w2,w13],[w73,w1,w56,w13],[w75,w117,w2,w13],[w118,w75,w1,w13],[w119,w15,w1,w13],[w26,w15,w71,w120],[w15,w4,w109,w13],[w27,w16,w26,w15],[w25,w26,w0,w2],[w26,w121,w2,w13],[w75,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_1 : LevelN true s2_T 3 s2_d_3_1 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 19 [989591027107732267,17586322924176634079,30009394404176]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_2 : List (List Nat) := [[w14,w16,w26,w15],[w16,w113,w26,w18],[w8,w26,w0,w2],[w0,w4,w18,w109],[w0,w4,w2,w122],[w27,w0,w4,w2],[w123,w0,w2,w13],[w123,w0,w100,w2],[w123,w0,w2,w101],[w0,w124,w2,w101],[w125,w0,w1,w13],[w27,w126,w0,w1],[w15,w127,w1,w13],[w25,w0,w1,w2],[w128,w129,w2,w13],[w130,w15,w1,w13],[w9,w0,w1,w13],[w84,w131,w2,w101],[w128,w131,w2,w13],[w39,w75,w1,w13],[w130,w75,w1,w13],[w8,w0,w1,w2],[w132,w0,w1,w101],[w0,w133,w2,w101]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_2 : LevelN true s2_T 3 s2_d_3_2 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 7 [21282270205483804]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_3 : List (List Nat) := [[w0,w134,w2,w13],[w14,w135,w0,w1],[w9,w0,w1,w101],[w136,w0,w1,w2],[w137,w1,w2,w13],[w138,w4,w2,w13],[w139,w4,w2,w13],[w0,w4,w2,w140],[w0,w4,w141,w13],[w0,w4,w2,w142],[w0,w4,w143,w13],[w138,w129,w2,w13],[w138,w131,w2,w13],[w39,w0,w1,w140],[w83,w0,w2,w142],[w0,w1,w2,w144],[w26,w15,w71,w145],[w146,w15,w4,w13],[w146,w0,w4,w18],[w147,w0,w1,w145],[w9,w148,w0,w1],[w149,w0,w2,w55],[w149,w0,w2,w37],[w149,w0,w2,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_3 : LevelN true s2_T 3 s2_d_3_3 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 2 [39964]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_4 : List (List Nat) := [[w149,w39,w1,w13],[w0,w4,w100,w2],[w119,w1,w151,w13],[w4,w129,w2,w13],[w152,w1,w2,w13],[w15,w153,w1,w13],[w147,w16,w26,w15],[w26,w15,w71,w154],[w155,w15,w1,w13],[w16,w71,w17,w2],[w8,w26,w15,w1],[w8,w26,w15,w0],[w14,w15,w0,w4],[w156,w117,w2,w13],[w8,w0,w117,w2],[w26,w157,w2,w13],[w26,w15,w133,w22],[w152,w71,w2,w13],[w14,w158,w26,w15],[w8,w26,w129,w2],[w14,w26,w15,w116],[w159,w8,w26,w2],[w26,w15,w71,w22],[w14,w160,w26,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_4 : LevelN true s2_T 3 s2_d_3_4 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 12 [9286370692329053212,14388889999147782387,449]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_5 : List (List Nat) := [[w161,w1,w2,w13],[w162,w26,w2,w13],[w8,w26,w15,w13],[w8,w26,w15,w2],[w163,w26,w15,w71],[w8,w26,w15,w71],[w8,w26,w15,w22],[w8,w26,w15],[w26,w15,w164,w13],[w14,w165,w15,w1],[w21,w24,w26,w1],[w14,w15,w4,w1],[w15,w4,w154,w13],[w15,w4,w166,w13],[w14,w16,w15,w4],[w14,w26,w15,w4],[w15,w4,w167,w13],[w168,w71,w17,w2],[w15,w4,w18,w2],[w15,w4,w13,w22],[w14,w15,w4,w2],[w14,w15,w4,w13],[w14,w15,w4],[w14,w26,w15,w169]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_5 : LevelN true s2_T 3 s2_d_3_5 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 10 [5424601117381154735,10675155868572]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_6 : List (List Nat) := [[w16,w24,w26,w13],[w14,w8,w26,w15],[w16,w8,w26,w15],[w14,w170,w26,w15],[w26,w15,w171,w22],[w8,w26,w172,w2],[w170,w24,w26,w13],[w173,w8,w26,w2],[w174,w8,w26,w2],[w26,w175,w2,w13],[w176,w0,w71,w2],[w16,w177,w0,w18],[w0,w4,w18,w65],[w0,w4,w2,w178],[w179,w0,w4,w2],[w9,w16,w26,w0],[w180,w1,w2,w13],[w0,w181,w2,w13],[w0,w4,w2,w182],[w0,w4,w2,w183],[w21,w88,w1,w17],[w21,w0,w184,w2],[w16,w0,w17,w18],[w83,w17,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_6 : LevelN true s2_T 3 s2_d_3_6 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 13 [15541656354563653855,16126147789013661694,2265839488]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_7 : List (List Nat) := [[w0,w4,w2,w185],[w186,w0,w4,w2],[w187,w4,w2,w13],[w0,w4,w2,w55],[w0,w4,w2,w37],[w0,w188,w2,w13],[w16,w1,w17,w18],[w0,w4,w189,w13],[w0,w4,w190,w13],[w191,w4,w2,w13],[w33,w17,w2,w13],[w0,w4,w18,w154],[w192,w4,w2,w13],[w193,w4,w2,w13],[w0,w4,w166,w18],[w16,w113,w4,w18],[w16,w26,w17,w18],[w0,w4,w194,w13],[w0,w4,w195,w13],[w16,w196,w17,w2],[w197,w16,w17,w2],[w16,w17,w18,w2],[w16,w17,w18,w13],[w16,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_7 : LevelN true s2_T 3 s2_d_3_7 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 4 [11888957143329018079]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_8 : List (List Nat) := [[w14,w16,w17,w2],[w14,w113,w4,w2],[w84,w4,w2,w81],[w0,w4,w198,w13],[w0,w4,w199,w13],[w38,w200,w4,w2],[w0,w4,w56,w13],[w39,w0,w4,w13],[w14,w0,w201,w4],[w202,w4,w2,w13],[w0,w4,w18,w167],[w0,w4,w2,w203],[w41,w4,w2,w13],[w0,w4,w2,w204],[w197,w88,w1,w17],[w168,w1,w17,w18],[w0,w4,w205,w13],[w0,w206,w4,w13],[w14,w0,w4,w18],[w172,w4,w2,w13],[w170,w17,w2,w13],[w207,w4,w2,w13],[w208,w4,w2,w13],[w16,w42,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_8 : LevelN true s2_T 3 s2_d_3_8 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 17 [1007259164547525517,795932129337860024,17978615296024936671,264975874512909]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_9 : List (List Nat) := [[w16,w209,w26,w18],[w16,w113,w18,w108],[w210,w16,w113,w18],[w16,w82,w26,w2],[w36,w113,w26,w37],[w38,w16,w26,w39],[w211,w0,w2,w13],[w211,w0,w18,w2],[w0,w212,w2,w13],[w26,w3,w1,w13],[w83,w26,w39,w13],[w26,w213,w1,w150],[w0,w184,w2,w150],[w155,w39,w1,w13],[w26,w39,w214,w13],[w26,w39,w0,w116],[w163,w208,w1,w13],[w119,w208,w1,w13],[w0,w103,w48,w2],[w14,w44,w215,w19],[w21,w44,w215,w22],[w0,w216,w2,w104],[w44,w2,w217,w13],[w14,w23,w151,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_9 : LevelN true s2_T 3 s2_d_3_9 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 15 [18140658590543282399,3217243113347917837,196947489525391115]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_10 : List (List Nat) := [[w9,w20,w44,w13],[w21,w23,w151,w22],[w218,w23,w2,w13],[w110,w0,w100,w2],[w21,w88,w44,w65],[w21,w219,w44,w22],[w9,w1,w44,w13],[w14,w220,w0,w19],[w21,w220,w0,w22],[w0,w48,w2,w221],[w222,w1,w2,w13],[w147,w1,w5,w13],[w15,w0,w48,w22],[w21,w24,w0,w44],[w223,w0,w1,w2],[w8,w0,w1,w151],[w224,w24,w0,w1],[w128,w48,w2,w13],[w0,w225,w2,w19],[w44,w226,w65,w19],[w21,w227,w44,w65],[w21,w5,w2,w19],[w228,w44,w2,w13],[w229,w80,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_10 : LevelN true s2_T 3 s2_d_3_10 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 12 [17639395086673948603,10013946244880883589]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_11 : List (List Nat) := [[w0,w230,w2,w19],[w0,w80,w2,w55],[w0,w100,w2,w51],[w0,w231,w2,w13],[w0,w232,w2,w13],[w0,w100,w2,w233],[w9,w0,w44,w19],[w9,w1,w44,w19],[w0,w234,w2,w19],[w14,w1,w5,w19],[w45,w0,w1,w13],[w0,w1,w235,w13],[w179,w236,w0,w1],[w179,w0,w1,w237],[w14,w238,w0,w1],[w239,w44,w65,w19],[w44,w240,w65,w19],[w9,w44,w2,w19],[w9,w44,w13,w19],[w241,w44,w65,w19],[w9,w44,w18,w19],[w9,w44,w65,w19],[w9,w44,w19],[w44,w18,w65,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_11 : LevelN true s2_T 3 s2_d_3_11 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 5 [2444543097454540]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_12 : List (List Nat) := [[w44,w242,w65,w13],[w243,w44,w2,w13],[w44,w2,w244,w13],[w14,w0,w5,w19],[w5,w2,w182,w19],[w5,w2,w183,w19],[w21,w88,w48,w65],[w151,w48,w65,w13],[w224,w5,w2,w19],[w5,w80,w2,w13],[w14,w5,w44,w19],[w245,w48,w65,w13],[w246,w5,w2,w19],[w5,w18,w2,w19],[w5,w13,w19,w22],[w14,w5,w2,w19],[w14,w5,w13,w19],[w14,w5,w19],[w49,w2,w13,w19],[w247,w88,w44,w65],[w14,w44,w248,w19],[w21,w236,w44,w65],[w21,w9,w44,w13],[w21,w249,w44,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_12 : LevelN true s2_T 3 s2_d_3_12 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 16 [10316518565413333803,7204667897981090748,80402991]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_13 : List (List Nat) := [[w14,w9,w44,w19],[w9,w16,w1,w44],[w44,w18,w250,w19],[w9,w251,w44,w13],[w14,w44,w252,w19],[w9,w253,w44,w13],[w45,w1,w44,w13],[w0,w124,w2,w19],[w0,w80,w2,w254],[w255,w0,w2,w19],[w9,w1,w229,w13],[w229,w2,w256,w13],[w14,w257,w44,w19],[w258,w44,w18,w19],[w9,w44,w259,w13],[w257,w249,w44,w2],[w260,w9,w44,w13],[w261,w9,w44,w13],[w262,w44,w2,w13],[w263,w0,w2,w19],[w14,w264,w44,w19],[w131,w48,w2,w13],[w73,w48,w2,w13],[w0,w48,w2,w265]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_13 : LevelN true s2_T 3 s2_d_3_13 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 13 [14032577145339628364,21633705356354764]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_14 : List (List Nat) := [[w266,w0,w48,w2],[w267,w48,w2,w13],[w268,w5,w2,w13],[w0,w48,w2,w150],[w39,w1,w5,w13],[w21,w0,w5,w22],[w0,w269,w2,w13],[w21,w1,w5,w22],[w0,w48,w141,w13],[w0,w48,w143,w13],[w138,w100,w2,w81],[w270,w48,w2,w13],[w271,w48,w2,w13],[w0,w48,w272,w22],[w5,w2,w273,w13],[w53,w5,w2,w13],[w0,w48,w226,w22],[w21,w219,w5,w22],[w21,w5,w44,w22],[w0,w48,w2,w274],[w46,w1,w5,w13],[w0,w151,w48,w22],[w224,w1,w5,w22],[w0,w48,w2,w275]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_14 : LevelN true s2_T 3 s2_d_3_14 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 5 [52783114389814559]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_15 : List (List Nat) := [[w0,w48,w276,w2],[w0,w48,w189,w13],[w0,w190,w48,w13],[w0,w48,w205,w13],[w0,w206,w48,w13],[w21,w5,w2,w277],[w21,w278,w5,w2],[w21,w5,w2,w22],[w21,w5,w13,w22],[w21,w5,w22],[w21,w14,w5,w13],[w21,w88,w5,w2],[w0,w48,w2,w279],[w0,w280,w48,w2],[w14,w16,w1,w5],[w84,w48,w2,w81],[w0,w48,w198,w13],[w0,w48,w199,w13],[w38,w200,w48,w2],[w0,w48,w56,w13],[w39,w0,w48,w13],[w5,w281,w2,w13],[w0,w48,w2,w282],[w0,w245,w48,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_15 : LevelN true s2_T 3 s2_d_3_15 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 16 [2286642219181324719,16793357380066603696,11592080716722666895,1]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_16 : List (List Nat) := [[w14,w1,w5,w277],[w246,w1,w5,w22],[w283,w48,w2,w13],[w0,w48,w2,w284],[w14,w278,w1,w5],[w0,w48,w194,w13],[w0,w48,w195,w13],[w5,w2,w259,w13],[w257,w48,w2,w13],[w14,w1,w5,w22],[w258,w48,w2,w13],[w285,w48,w2,w13],[w21,w59,w2,w13],[w21,w286,w44,w22],[w21,w219,w216,w22],[w21,w219,w287,w22],[w0,w288,w2,w13],[w21,w82,w44,w2],[w21,w200,w44,w198],[w38,w21,w44,w56],[w289,w0,w2,w13],[w289,w0,w2,w22],[w0,w290,w2,w13],[w0,w291,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_16 : LevelN true s2_T 3 s2_d_3_16 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 16 [8138321018737565919,16090662141607540543,5984718271860833936,9070584344799]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_17 : List (List Nat) := [[w0,w1,w2,w292],[w16,w0,w293,w2],[w73,w44,w2,w55],[w73,w1,w189,w13],[w0,w44,w2,w6],[w0,w1,w151,w294],[w0,w1,w190,w55],[w0,w44,w198,w233],[w271,w44,w2,w55],[w0,w225,w2,w55],[w83,w0,w2,w37],[w0,w293,w2,w37],[w0,w44,w199,w295],[w255,w0,w80,w2],[w241,w0,w296,w2],[w0,w296,w124,w2],[w0,w297,w48,w2],[w0,w1,w205,w150],[w0,w1,w2,w298],[w75,w206,w1,w13],[w0,w299,w1,w13],[w21,w0,w300,w2],[w83,w0,w2,w301],[w21,w5,w2,w302]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_17 : LevelN true s2_T 3 s2_d_3_17 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 1 [2367]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_18 : List (List Nat) := [[w21,w303,w23,w113],[w14,w1,w5,w302],[w304,w0,w1,w13],[w305,w0,w1,w2],[w306,w0,w1,w183],[w9,w0,w1,w302],[w213,w1,w215,w13],[w0,w103,w2,w295],[w73,w1,w307,w13],[w20,w308,w2,w13],[w21,w103,w5,w2],[w21,w23,w15,w54],[w21,w309,w23,w113],[w63,w20,w1,w13],[w310,w0,w48,w2],[w14,w103,w1,w5],[w20,w311,w0,w2],[w161,w1,w107,w13],[w161,w1,w215,w13],[w0,w103,w2,w115],[w311,w0,w1,w2],[w312,w0,w1,w2],[w0,w313,w2,w13],[w9,w0,w103,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_18 : LevelN true s2_T 3 s2_d_3_18 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 10 [16102610257229607135,48117631810008992]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_19 : List (List Nat) := [[w314,w1,w2,w13],[w72,w0,w103,w2],[w0,w1,w18,w315],[w128,w103,w2,w81],[w0,w316,w103,w1],[w73,w1,w317,w13],[w0,w1,w226,w54],[w0,w1,w2,w318],[w63,w0,w1,w13],[w21,w0,w319,w2],[w16,w17,w2,w104],[w14,w0,w4,w215],[w320,w0,w4,w2],[w20,w16,w34,w65],[w0,w114,w2,w104],[w84,w129,w2,w104],[w0,w1,w34,w154],[w16,w0,w2,w321],[w16,w0,w322,w2],[w83,w0,w322,w2],[w0,w1,w215,w323],[w0,w324,w2,w13],[w8,w0,w1,w215],[w69,w0,w2,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_19 : LevelN true s2_T 3 s2_d_3_19 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 4 [12299259198031]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_20 : List (List Nat) := [[w325,w0,w2,w13],[w0,w1,w326,w22],[w0,w4,w2,w327],[w0,w80,w2,w327],[w0,w1,w199,w203],[w16,w17,w328,w2],[w14,w0,w329,w4],[w21,w23,w330,w113],[w331,w0,w1,w154],[w8,w0,w329,w1],[w20,w24,w0,w71],[w20,w8,w15,w0],[w20,w16,w183,w65],[w21,w227,w23,w113],[w9,w20,w16,w0],[w14,w23,w15,w4],[w20,w16,w17,w18],[w14,w15,w4,w19],[w16,w17,w18,w65],[w16,w17,w2,w178],[w179,w16,w17,w2],[w14,w0,w4,w332],[w14,w227,w0,w4],[w333,w17,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_20 : LevelN true s2_T 3 s2_d_3_20 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 11 [12974620619347791259,100792878435836]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_21 : List (List Nat) := [[w334,w4,w2,w13],[w20,w35,w65,w13],[w20,w36,w37,w65],[w38,w23,w39,w19],[w14,w23,w5,w19],[w14,w15,w5,w19],[w9,w20,w71,w13],[w20,w8,w2,w65],[w14,w335,w15,w19],[w14,w336,w15,w19],[w9,w20,w1,w19],[w9,w23,w0,w19],[w9,w20,w16,w1],[w20,w16,w18,w337],[w20,w16,w338,w18],[w9,w20,w16,w2],[w9,w20,w16,w13],[w9,w20,w16,w18],[w9,w20,w16,w65],[w9,w20,w16],[w20,w16,w2,w339],[w9,w20,w340,w13],[w9,w20,w341,w13],[w0,w342,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_21 : LevelN true s2_T 3 s2_d_3_21 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 20 [13303879025705864735,14612561489242667728,12902248949891779764,204529597]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_22 : List (List Nat) := [[w0,w67,w2,w13],[w14,w0,w67,w2],[w14,w23,w41,w19],[w16,w0,w2,w343],[w21,w23,w24,w1],[w73,w344,w2,w13],[w9,w73,w1,w13],[w21,w23,w213,w22],[w9,w20,w345,w13],[w21,w23,w346,w22],[w21,w88,w23,w347],[w9,w20,w348,w13],[w21,w23,w349,w22],[w21,w23,w113,w126],[w21,w23,w15,w279],[w21,w23,w24,w0],[w21,w23,w350,w22],[w21,w23,w5,w22],[w21,w5,w2,w221],[w21,w126,w5,w2],[w21,w15,w5,w22],[w21,w23,w24,w2],[w21,w23,w24,w13],[w21,w23,w24,w15]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_22 : LevelN true s2_T 3 s2_d_3_22 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 13 [1004820860606610860,13524556917310954954,11]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_23 : List (List Nat) := [[w21,w23,w24,w22],[w21,w23,w24],[w21,w23,w351,w2],[w21,w0,w352,w2],[w353,w23,w2,w13],[w21,w249,w23,w113],[w14,w9,w20,w16],[w21,w23,w354,w113],[w21,w88,w23,w24],[w21,w23,w113,w24],[w20,w355,w2,w13],[w21,w88,w23,w356],[w21,w23,w208,w22],[w21,w0,w357,w2],[w9,w20,w358,w13],[w9,w20,w171,w13],[w20,w1,w61,w13],[w20,w82,w71,w2],[w20,w117,w56,w13],[w20,w200,w71,w198],[w38,w20,w71,w56],[w20,w359,w56,w13],[w20,w0,w360,w56],[w20,w39,w0,w116]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_23 : LevelN true s2_T 3 s2_d_3_23 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 11 [16793354905674517773,1049256229670026063]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_24 : List (List Nat) := [[w20,w229,w2,w37],[w20,w0,w64,w2],[w20,w1,w252,w55],[w20,w1,w37,w361],[w20,w362,w2,w37],[w363,w48,w2,w13],[w14,w1,w5,w221],[w364,w5,w2,w13],[w14,w126,w1,w5],[w14,w23,w15,w58],[w365,w1,w2,w13],[w20,w8,w366,w2],[w20,w8,w367,w2],[w0,w368,w2,w13],[w14,w1,w66,w13],[w369,w83,w2,w13],[w83,w8,w0,w2],[w72,w88,w23,w113],[w20,w8,w131,w2],[w20,w16,w18,w361],[w20,w8,w370,w2],[w20,w16,w371,w18],[w20,w372,w2,w13],[w14,w257,w20,w16]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_24 : LevelN true s2_T 3 s2_d_3_24 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 13 [1008480171494674300,18388443268745150458,875295406605]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_25 : List (List Nat) := [[w20,w16,w258,w18],[w16,w0,w373,w2],[w20,w8,w258,w2],[w20,w8,w285,w2],[w170,w0,w2,w115],[w257,w374,w1,w13],[w257,w1,w375,w13],[w374,w170,w0,w2],[w0,w1,w2,w376],[w0,w1,w226,w154],[w8,w0,w1,w226],[w377,w0,w1,w13],[w179,w126,w0,w1],[w9,w126,w0,w1],[w14,w15,w348,w19],[w350,w348,w2,w13],[w21,w15,w348,w22],[w378,w2,w248,w13],[w21,w88,w129,w65],[w21,w219,w378,w22],[w21,w24,w0,w71],[w179,w0,w1,w183],[w21,w24,w0,w1],[w9,w0,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_25 : LevelN true s2_T 3 s2_d_3_25 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 9 [13483701603818278859,311515]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_26 : List (List Nat) := [[w379,w0,w1,w22],[w9,w16,w0,w1],[w380,w129,w2,w13],[w21,w24,w0,w378],[w8,w0,w1,w28],[w29,w15,w0,w1],[w14,w381,w0,w1],[w382,w24,w0,w1],[w75,w383,w2,w13],[w378,w2,w244,w13],[w161,w251,w2,w13],[w161,w378,w2,w13],[w0,w378,w2,w384],[w9,w1,w129,w13],[w0,w385,w2,w19],[w29,w0,w1,w2],[w386,w0,w1,w13],[w78,w378,w2,w13],[w8,w268,w0,w2],[w8,w0,w1,w205],[w8,w0,w206,w1],[w39,w0,w1,w387],[w21,w388,w24,w0],[w9,w159,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_26 : LevelN true s2_T 3 s2_d_3_26 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 5 [15191089548747]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_27 : List (List Nat) := [[w147,w0,w1,w154],[w8,w15,w0,w1],[w350,w0,w1,w279],[w147,w0,w169,w1],[w389,w0,w1,w18],[w257,w24,w1,w13],[w8,w1,w362,w2],[w363,w8,w1,w2],[w257,w356,w1,w13],[w257,w258,w1,w13],[w0,w281,w2,w55],[w363,w83,w2,w13],[w390,w0,w1,w2],[w14,w391,w0,w1],[w160,w0,w171,w2],[w0,w1,w199,w37],[w208,w283,w1,w13],[w170,w0,w171,w2],[w208,w258,w1,w13],[w38,w356,w126,w1],[w392,w0,w1,w393],[w39,w0,w1,w55],[w147,w381,w0,w1],[w14,w394,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_27 : LevelN true s2_T 3 s2_d_3_27 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 1 [28]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_28 : List (List Nat) := [[w395,w147,w1,w13],[w179,w396,w0,w1],[w147,w390,w0,w1],[w397,w0,w1,w198],[w397,w0,w1,w199],[w397,w0,w1,w56],[w397,w39,w0,w1],[w397,w229,w2,w13],[w73,w397,w2,w13],[w397,w75,w2,w13],[w83,w398,w2,w13],[w179,w24,w0,w1],[w179,w381,w0,w1],[w128,w157,w2,w13],[w8,w1,w229,w2],[w7,w71,w2,w13],[w73,w71,w74,w22],[w73,w8,w1,w2],[w35,w0,w71,w22],[w15,w84,w117,w22],[w8,w0,w76,w74],[w399,w0,w1,w2],[w15,w117,w56,w13],[w15,w117,w205,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_28 : LevelN true s2_T 3 s2_d_3_28 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 11 [17446805284350718495,17874517600607723461,810938]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_29 : List (List Nat) := [[w15,w0,w117,w400],[w8,w75,w1,w2],[w218,w401,w2,w13],[w306,w83,w15,w0],[w83,w24,w0,w13],[w38,w200,w24,w1],[w15,w0,w1,w6],[w83,w0,w71,w198],[w8,w0,w1,w402],[w186,w24,w0,w1],[w14,w403,w0,w1],[w380,w71,w198,w13],[w404,w0,w1,w198],[w333,w0,w71,w198],[w15,w405,w2,w37],[w406,w0,w1,w199],[w8,w0,w407,w2],[w8,w0,w1,w56],[w8,w39,w0,w1],[w8,w15,w366,w1],[w8,w367,w15,w1],[w408,w0,w1,w2],[w14,w409,w0,w1],[w128,w169,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_29 : LevelN true s2_T 3 s2_d_3_29 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 5 [12969980857234095023,3423]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_30 : List (List Nat) := [[w14,w16,w15,w128],[w8,w0,w251,w2],[w15,w410,w1,w13],[w253,w8,w0,w2],[w14,w15,w131,w19],[w14,w411,w15,w19],[w14,w412,w15,w19],[w21,w70,w0,w1],[w413,w0,w1,w2],[w21,w24,w0,w414],[w21,w170,w24,w0],[w21,w415,w24,w0],[w21,w416,w24,w0],[w21,w15,w79,w22],[w8,w15,w131,w1],[w8,w0,w417,w2],[w8,w370,w15,w1],[w8,w418,w0,w2],[w406,w0,w1,w18],[w8,w15,w258,w1],[w8,w15,w285,w1],[w14,w16,w78,w15],[w8,w0,w296,w2],[w8,w0,w359,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_30 : LevelN true s2_T 3 s2_d_3_30 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 15 [4752176243823844251,18257342321806070559,44245]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_31 : List (List Nat) := [[w333,w8,w0,w2],[w8,w0,w419,w2],[w8,w420,w0,w2],[w8,w202,w1,w2],[w333,w24,w0,w13],[w8,w78,w0,w2],[w72,w24,w0,w1],[w8,w0,w421,w2],[w8,w0,w1,w189],[w8,w270,w1,w2],[w8,w271,w1,w2],[w8,w192,w1,w2],[w8,w193,w1,w2],[w422,w39,w1,w13],[w0,w423,w1,w226],[w179,w0,w1,w248],[w9,w0,w1,w279],[w423,w131,w2,w13],[w16,w417,w18,w65],[w9,w16,w0,w19],[w16,w113,w128,w18],[w229,w2,w37,w19],[w229,w2,w203,w19],[w229,w2,w424,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_31 : LevelN true s2_T 3 s2_d_3_31 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 5 [14609449454138732767,9]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_32 : List (List Nat) := [[w10,w2,w65,w13],[w229,w18,w74,w19],[w0,w80,w237,w65],[w9,w0,w80,w13],[w73,w111,w2,w13],[w331,w73,w1,w19],[w9,w425,w0,w13],[w35,w0,w18,w19],[w83,w84,w18,w65],[w9,w84,w1,w81],[w9,w0,w117,w13],[w9,w83,w0,w13],[w426,w0,w1,w55],[w38,w9,w200,w1],[w179,w257,w200,w1],[w179,w427,w0,w2],[w73,w1,w393,w65],[w73,w333,w2,w13],[w9,w0,w1,w265],[w9,w266,w0,w1],[w3,w0,w1,w19],[w428,w128,w1,w13],[w9,w187,w1,w13],[w9,w139,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_32 : LevelN true s2_T 3 s2_d_3_32 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 14 [17350312038333545551,926832200024816397,621742523748829311]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_33 : List (List Nat) := [[w9,w0,w1,w55],[w9,w0,w1,w37],[w0,w1,w56,w150],[w429,w56,w13,w19],[w430,w0,w1,w150],[w39,w202,w1,w13],[w431,w393,w2,w65],[w363,w1,w393,w65],[w50,w0,w1,w19],[w9,w0,w1,w51],[w9,w432,w0,w1],[w9,w16,w0,w251],[w431,w251,w2,w13],[w50,w0,w1,w13],[w128,w85,w2,w13],[w9,w0,w1,w327],[w9,w0,w1,w203],[w9,w253,w16,w0],[w9,w0,w340,w19],[w9,w0,w341,w19],[w9,w0,w345,w19],[w9,w433,w1,w13],[w9,w0,w348,w19],[w9,w138,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_33 : LevelN true s2_T 3 s2_d_3_33 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 8 [14718009790371191611,1220]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_34 : List (List Nat) := [[w430,w0,w1,w22],[w9,w0,w358,w19],[w9,w0,w171,w19],[w21,w88,w434,w65],[w68,w16,w0,w1],[w68,w0,w1,w13],[w9,w16,w0,w259],[w16,w87,w18,w65],[w257,w249,w113,w1],[w260,w9,w16,w0],[w261,w9,w16,w0],[w9,w356,w1,w13],[w9,w208,w1,w13],[w9,w1,w362,w13],[w9,w363,w1,w13],[w9,w435,w1,w13],[w9,w87,w1,w13],[w9,w0,w281,w13],[w9,w436,w0,w13],[w9,w0,w359,w13],[w9,w333,w0,w13],[w9,w0,w214,w13],[w9,w0,w421,w13],[w9,w270,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_34 : LevelN true s2_T 3 s2_d_3_34 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 10 [3521702818474942444,9855017267838815179]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_35 : List (List Nat) := [[w9,w0,w1,w142],[w9,w1,w85,w13],[w9,w69,w0,w1],[w9,w0,w437,w13],[w9,w0,w438,w13],[w439,w0,w296,w2],[w41,w258,w1,w13],[w0,w440,w2,w55],[w9,w0,w1,w140],[w441,w0,w1,w56],[w138,w429,w2,w13],[w9,w0,w1,w442],[w443,w0,w1,w13],[w112,w138,w2,w13],[w21,w444,w0,w2],[w138,w1,w445,w13],[w123,w138,w2,w13],[w123,w131,w2,w13],[w138,w79,w2,w13],[w270,w80,w2,w13],[w271,w1,w56,w13],[w170,w0,w446,w2],[w53,w170,w0,w2],[w389,w0,w1,w226]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_35 : LevelN true s2_T 3 s2_d_3_35 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 2 [204529644]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_36 : List (List Nat) := [[w0,w1,w447,w22],[w38,w258,w1,w183],[w448,w0,w2,w183],[w399,w0,w1,w226],[w399,w0,w1,w154],[w379,w0,w1,w154],[w449,w0,w1,w22],[w21,w219,w429,w22],[w112,w417,w2,w13],[w21,w0,w80,w56],[w21,w0,w1,w61],[w21,w429,w56,w13],[w21,w0,w437,w56],[w21,w412,w39,w13],[w21,w89,w2,w13],[w21,w88,w229,w74],[w21,w88,w401,w76],[w21,w88,w35,w0],[w21,w75,w1,w145],[w21,w401,w393,w2],[w21,w401,w276,w2],[w21,w303,w401,w1],[w450,w1,w56,w13],[w9,w271,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_36 : LevelN true s2_T 3 s2_d_3_36 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 9 [10019938590182471775,11172860096265713935,2319]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_37 : List (List Nat) := [[w9,w451,w1,w13],[w452,w131,w2,w13],[w8,w0,w453,w1],[w454,w113,w1,w13],[w0,w417,w455,w2],[w456,w0,w1,w2],[w87,w131,w2,w13],[w8,w0,w1,w190],[w457,w0,w1,w37],[w257,w209,w1,w13],[w0,w1,w18,w458],[w36,w0,w171,w154],[w459,w1,w154,w13],[w0,w214,w2,w37],[w75,w421,w2,w13],[w257,w1,w371,w13],[w460,w0,w1,w18],[w16,w113,w452,w18],[w16,w3,w0,w1],[w16,w0,w117,w199],[w380,w16,w198,w13],[w16,w452,w199,w13],[w16,w0,w421,w199],[w16,w1,w229,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_37 : LevelN true s2_T 3 s2_d_3_37 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 2 [11420]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_38 : List (List Nat) := [[w73,w16,w2,w55],[w73,w16,w2,w140],[w331,w73,w16,w1],[w7,w16,w2,w13],[w14,w73,w16,w74],[w14,w16,w75,w76],[w14,w16,w35,w0],[w461,w0,w2,w37],[w462,w8,w0,w2],[w8,w0,w214,w2],[w7,w35,w1,w13],[w10,w82,w0,w2],[w35,w0,w1,w6],[w35,w0,w64,w1],[w7,w35,w2,w13],[w10,w82,w2,w13],[w35,w0,w2,w6],[w35,w0,w64,w2],[w14,w0,w80,w56],[w0,w80,w61,w13],[w3,w0,w80,w13],[w3,w0,w80,w81],[w35,w1,w463,w13],[w35,w1,w229,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_38 : LevelN true s2_T 3 s2_d_3_38 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 17 [18383617808857628447,1107208180659593157,40204347376]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_39 : List (List Nat) := [[w35,w64,w1,w229],[w229,w2,w74,w6],[w35,w463,w2,w13],[w35,w229,w2,w6],[w35,w64,w229,w2],[w10,w0,w18,w2],[w14,w10,w0,w2],[w439,w229,w2,w22],[w14,w264,w80,w13],[w464,w1,w2,w13],[w14,w0,w80,w189],[w465,w0,w80,w2],[w73,w1,w393,w22],[w73,w1,w2,w6],[w73,w64,w1,w2],[w35,w1,w466,w13],[w73,w1,w74,w6],[w73,w35,w1,w6],[w73,w35,w64,w1],[w35,w466,w2,w13],[w73,w64,w2,w74],[w73,w35,w2,w6],[w73,w35,w64,w2],[w73,w1,w297,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_39 : LevelN true s2_T 3 s2_d_3_39 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 12 [16124282884686608767,421789555070967472]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_40 : List (List Nat) := [[w0,w467,w2,w13],[w73,w446,w2,w22],[w14,w425,w349,w13],[w7,w1,w13,w22],[w14,w7,w1,w13],[w465,w73,w1,w13],[w75,w1,w2,w6],[w83,w0,w61,w13],[w3,w0,w117,w13],[w83,w3,w0,w13],[w7,w1,w2,w6],[w7,w64,w1,w2],[w10,w0,w61,w13],[w10,w3,w0,w13],[w75,w76,w1,w6],[w83,w3,w84,w0],[w7,w76,w1,w6],[w10,w3,w84,w0],[w7,w1,w74,w6],[w10,w3,w0,w81],[w35,w75,w1,w6],[w83,w82,w0,w61],[w35,w75,w64,w1],[w83,w82,w3,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_40 : LevelN true s2_T 3 s2_d_3_40 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 16 [6633226935414682143,15345664845875523533,9154707509493612767,1481]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_41 : List (List Nat) := [[w35,w0,w1,w468],[w35,w0,w1,w469],[w10,w470,w0,w2],[w7,w0,w1,w6],[w7,w35,w1,w468],[w7,w35,w1,w469],[w7,w35,w1,w6],[w7,w1,w13,w6],[w7,w1,w6],[w471,w7,w1,w13],[w7,w35,w64,w1],[w3,w0,w1,w472],[w35,w0,w1,w91],[w35,w0,w1,w97],[w10,w3,w0,w1],[w10,w82,w0,w473],[w10,w82,w0,w474],[w10,w475,w0,w2],[w10,w82,w0,w61],[w10,w82,w3,w0],[w10,w3,w0,w2],[w10,w3,w0],[w476,w0,w1,w6],[w3,w0,w1,w61]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_41 : LevelN true s2_T 3 s2_d_3_41 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 33 [14625528711211776895,5747718334317180921,1005931952508737246,16072885945451261845,18082760298603999424,6980365077683892335,4]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_42 : List (List Nat) := [[w35,w477,w1,w13],[w95,w82,w0,w2],[w35,w477,w1,w6],[w95,w82,w0,w61],[w35,w1,w98,w13],[w94,w35,w1,w13],[w35,w64,w1,w98],[w94,w35,w64,w1],[w478,w0,w1,w13],[w479,w0,w1,w13],[w480,w0,w1,w2],[w481,w0,w1,w13],[w83,w84,w61,w13],[w3,w84,w117,w13],[w7,w76,w64,w2],[w10,w84,w61,w13],[w7,w64,w2,w74],[w10,w61,w13,w81],[w35,w75,w2,w6],[w83,w82,w61,w13],[w35,w75,w64,w2],[w83,w82,w3,w13],[w35,w0,w2,w468],[w35,w0,w469,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_42 : LevelN true s2_T 3 s2_d_3_42 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 19 [5047955468527624415,17298312946666438463,15050773724722572301,13897929233872660214,8195570]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_43 : List (List Nat) := [[w10,w470,w2,w13],[w7,w0,w64,w2],[w7,w35,w2,w468],[w7,w35,w469,w2],[w7,w482,w2,w13],[w7,w35,w2,w6],[w7,w35,w64,w2],[w7,w64,w2,w13],[w7,w64,w2],[w0,w483,w2,w6],[w35,w0,w2,w91],[w35,w0,w97,w2],[w10,w1,w61,w13],[w10,w82,w473,w13],[w10,w82,w474,w13],[w10,w82,w61,w13],[w10,w2,w61,w13],[w10,w61,w13],[w471,w89,w2,w13],[w10,w82,w3,w13],[w476,w0,w64,w2],[w3,w1,w61,w13],[w35,w477,w2,w13],[w95,w82,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_43 : LevelN true s2_T 3 s2_d_3_43 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 33 [6736555949022642063,6980400915228032782,17081587554199604731,15562295026091282655,16122057565767528463,9156083509527772256,16095021674875588090,4264351036128]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_44 : List (List Nat) := [[w35,w477,w2,w6],[w95,w82,w61,w13],[w35,w98,w2,w13],[w94,w35,w2,w13],[w35,w64,w98,w2],[w94,w35,w64,w2],[w0,w484,w2,w13],[w485,w0,w2,w13],[w486,w0,w2,w13],[w487,w1,w2,w13],[w14,w75,w1,w37],[w14,w75,w1,w142],[w488,w0,w2,w13],[w160,w75,w18,w2],[w14,w160,w75,w2],[w465,w75,w1,w13],[w83,w0,w18,w198],[w0,w489,w2,w13],[w83,w371,w18,w13],[w14,w401,w490,w2],[w83,w0,w18,w194],[w465,w83,w0,w2],[w7,w1,w2,w55],[w10,w0,w198,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_44 : LevelN true s2_T 3 s2_d_3_44 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 7 [5693939777159428735,382416]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_45 : List (List Nat) := [[w35,w0,w1,w491],[w7,w36,w1,w55],[w7,w35,w1,w55],[w10,w82,w0,w198],[w35,w0,w491,w2],[w10,w200,w198,w13],[w7,w35,w2,w55],[w10,w82,w198,w13],[w492,w0,w1,w13],[w7,w1,w2,w37],[w10,w0,w199,w13],[w35,w0,w1,w376],[w10,w200,w0,w199],[w7,w35,w1,w37],[w10,w82,w0,w199],[w35,w0,w2,w376],[w7,w36,w2,w37],[w7,w35,w2,w37],[w10,w82,w199,w13],[w493,w0,w1,w13],[w7,w1,w2,w150],[w10,w0,w56,w13],[w7,w1,w393,w2],[w10,w39,w0,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_45 : LevelN true s2_T 3 s2_d_3_45 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 12 [14509473155238550681,16111061]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_46 : List (List Nat) := [[w38,w470,w0,w56],[w38,w10,w39,w0],[w38,w470,w0,w61],[w38,w10,w3,w0],[w7,w35,w1,w150],[w10,w82,w0,w56],[w7,w35,w1,w393],[w10,w82,w39,w0],[w7,w36,w1,w6],[w10,w200,w3,w0],[w38,w10,w56,w13],[w38,w470,w39,w13],[w38,w470,w3,w13],[w38,w10,w61,w13],[w7,w35,w2,w150],[w10,w82,w56,w13],[w7,w35,w393,w2],[w10,w82,w39,w13],[w7,w36,w64,w2],[w10,w200,w61,w13],[w494,w170,w2,w13],[w258,w495,w2,w13],[w496,w0,w1,w13],[w497,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_46 : LevelN true s2_T 3 s2_d_3_46 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 20 [6673912332046876895,13897828009099064777,1107042139188960242,33837486832]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_d_3_47 : List (List Nat) := [[w257,w498,w2,w13],[w208,w499,w2,w13],[w257,w396,w1,w13],[w170,w390,w0,w2],[w399,w0,w171,w2],[w399,w0,w296,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3_47 : LevelN true s2_T 3 s2_d_3_47 := levelStep_fast (nl := 112) (nx := s2_x_2) (decHints s2_P 0 []) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_d_3 : List (List Nat) := (((((s2_d_3_0 ++ (s2_d_3_1 ++ s2_d_3_2)) ++ (s2_d_3_3 ++ (s2_d_3_4 ++ s2_d_3_5))) ++ ((s2_d_3_6 ++ (s2_d_3_7 ++ s2_d_3_8)) ++ (s2_d_3_9 ++ (s2_d_3_10 ++ s2_d_3_11)))) ++ (((s2_d_3_12 ++ (s2_d_3_13 ++ s2_d_3_14)) ++ (s2_d_3_15 ++ (s2_d_3_16 ++ s2_d_3_17))) ++ ((s2_d_3_18 ++ (s2_d_3_19 ++ s2_d_3_20)) ++ (s2_d_3_21 ++ (s2_d_3_22 ++ s2_d_3_23))))) ++ ((((s2_d_3_24 ++ (s2_d_3_25 ++ s2_d_3_26)) ++ (s2_d_3_27 ++ (s2_d_3_28 ++ s2_d_3_29))) ++ ((s2_d_3_30 ++ (s2_d_3_31 ++ s2_d_3_32)) ++ (s2_d_3_33 ++ (s2_d_3_34 ++ s2_d_3_35)))) ++ (((s2_d_3_36 ++ (s2_d_3_37 ++ s2_d_3_38)) ++ (s2_d_3_39 ++ (s2_d_3_40 ++ s2_d_3_41))) ++ ((s2_d_3_42 ++ (s2_d_3_43 ++ s2_d_3_44)) ++ (s2_d_3_45 ++ (s2_d_3_46 ++ s2_d_3_47))))))
set_option maxRecDepth 16384 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_3_0 (LevelN_append s2_l_3_1 s2_l_3_2)) (LevelN_append s2_l_3_3 (LevelN_append s2_l_3_4 s2_l_3_5))) (LevelN_append (LevelN_append s2_l_3_6 (LevelN_append s2_l_3_7 s2_l_3_8)) (LevelN_append s2_l_3_9 (LevelN_append s2_l_3_10 s2_l_3_11)))) (LevelN_append (LevelN_append (LevelN_append s2_l_3_12 (LevelN_append s2_l_3_13 s2_l_3_14)) (LevelN_append s2_l_3_15 (LevelN_append s2_l_3_16 s2_l_3_17))) (LevelN_append (LevelN_append s2_l_3_18 (LevelN_append s2_l_3_19 s2_l_3_20)) (LevelN_append s2_l_3_21 (LevelN_append s2_l_3_22 s2_l_3_23))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_3_24 (LevelN_append s2_l_3_25 s2_l_3_26)) (LevelN_append s2_l_3_27 (LevelN_append s2_l_3_28 s2_l_3_29))) (LevelN_append (LevelN_append s2_l_3_30 (LevelN_append s2_l_3_31 s2_l_3_32)) (LevelN_append s2_l_3_33 (LevelN_append s2_l_3_34 s2_l_3_35)))) (LevelN_append (LevelN_append (LevelN_append s2_l_3_36 (LevelN_append s2_l_3_37 s2_l_3_38)) (LevelN_append s2_l_3_39 (LevelN_append s2_l_3_40 s2_l_3_41))) (LevelN_append (LevelN_append s2_l_3_42 (LevelN_append s2_l_3_43 s2_l_3_44)) (LevelN_append s2_l_3_45 (LevelN_append s2_l_3_46 s2_l_3_47))))))
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 1134 = s2_d_3.length := by decide +kernel
def s2_d_4_0 : List (List Nat) := [[w149,w0,w1,w2,w13],[w149,w0,w2,w13],[w0,w44,w2,w13,w101],[w26,w0,w100,w2,w13],[w146,w0,w1,w500,w13],[w177,w0,w1,w2,w13],[w16,w26,w0,w2,w13],[w0,w4,w1,w2,w13],[w0,w103,w1,w2,w101],[w20,w26,w103,w2,w13],[w20,w1,w2,w215,w13],[w146,w0,w1,w215,w13],[w501,w0,w1,w2,w13],[w16,w26,w0,w2,w104],[w83,w26,w0,w2,w13],[w0,w502,w1,w2,w13],[w0,w329,w1,w109,w13],[w16,w26,w0,w328,w2],[w20,w0,w103,w2,w13],[w20,w44,w2,w109,w13],[w20,w1,w2,w65,w13],[w20,w0,w71,w2,w101],[w20,w0,w117,w2,w13],[w20,w148,w0,w71,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_0 : LevelN true s2_T 4 s2_d_4_0 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 16 [8421485199873518491,12943287858119191033,1]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_1 : List (List Nat) := [[w20,w26,w100,w2,w13],[w26,w0,w4,w2,w13],[w20,w1,w17,w2,w13],[w20,w26,w1,w56,w13],[w20,w26,w39,w1,w13],[w26,w0,w48,w2,w13],[w20,w26,w129,w2,w13],[w20,w0,w4,w2,w13],[w20,w26,w131,w2,w13],[w20,w0,w71,w2,w13],[w75,w1,w2,w13],[w26,w0,w103,w2,w13],[w503,w1,w2,w109,w13],[w503,w26,w71,w2,w13],[w20,w1,w500,w109,w13],[w20,w1,w107,w109,w13],[w0,w103,w4,w2,w13],[w0,w4,w2,w13],[w504,w0,w103,w2,w13],[w26,w0,w103,w2,w101],[w0,w103,w2,w13,w101],[w0,w103,w2,w101],[w146,w26,w1,w107,w13],[w26,w15,w103,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_1 : LevelN true s2_T 4 s2_d_4_1 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 24 [16076772371148681442,16667258673394482804,13321101344870567708,17136476360056652226]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_2 : List (List Nat) := [[w16,w26,w107,w2,w13],[w26,w0,w103,w18,w2],[w14,w26,w0,w103,w2],[w0,w4,w2,w13,w101],[w20,w71,w2,w109,w13],[w20,w16,w2,w109,w13],[w20,w1,w18,w109,w13],[w14,w23,w0,w2,w101],[w73,w1,w2,w13],[w20,w1,w2,w109,w13],[w504,w23,w113,w2,w13],[w20,w26,w48,w2,w13],[w20,w26,w71,w2,w22],[w14,w23,w26,w15,w13],[w20,w26,w4,w2,w13],[w20,w16,w26,w18,w2],[w14,w20,w16,w26,w2],[w20,w1,w2,w108,w13],[w26,w0,w114,w2,w13],[w20,w119,w1,w2,w13],[w110,w26,w1,w2,w13],[w0,w1,w2,w13],[w0,w44,w2,w13,w104],[w20,w0,w100,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_2 : LevelN true s2_T 4 s2_d_4_2 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 34 [16105169127287945055,16071180971224388996,2245130168089048964,16667253015553003006,18362881348270420895,5617695048417094564,1606063119556456]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_3 : List (List Nat) := [[w21,w0,w44,w2,w13],[w0,w1,w2,w282],[w0,w206,w1,w13],[w0,w1,w18,w2,w302],[w14,w0,w103,w1,w2],[w0,w80,w2,w13],[w83,w0,w2,w13],[w14,w0,w1,w215,w13],[w0,w1,w2,w327],[w0,w1,w195,w13],[w0,w329,w1,w13,w22],[w0,w4,w2,w13,w19],[w20,w71,w2,w65,w13],[w20,w16,w2,w65,w13],[w20,w1,w18,w65,w13],[w14,w23,w0,w2,w19],[w21,w23,w15,w2,w13],[w21,w23,w113,w2,w13],[w21,w23,w0,w2,w22],[w21,w88,w23,w0,w2],[w20,w0,w1,w56,w13],[w20,w39,w0,w1,w13],[w0,w1,w505,w2,w13],[w20,w1,w229,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_3 : LevelN true s2_T 4 s2_d_4_3 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 20 [9574380463871811403,15331029957458294270,15696052815237610440,2873489226954]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_4 : List (List Nat) := [[w506,w0,w1,w2,w13],[w20,w0,w1,w2,w55],[w20,w0,w1,w2,w37],[w0,w1,w5,w2,w13],[w20,w0,w48,w2,w13],[w15,w1,w5,w2,w13],[w0,w48,w2,w13],[w20,w0,w71,w2,w22],[w14,w23,w15,w1,w13],[w507,w0,w1,w2,w13],[w20,w16,w0,w18,w2],[w14,w20,w16,w0,w2],[w0,w1,w2,w115,w13],[w20,w1,w2,w508,w13],[w0,w114,w1,w2,w13],[w20,w0,w414,w2,w13],[w374,w0,w1,w2,w13],[w20,w258,w1,w2,w13],[w20,w0,w171,w2,w13],[w110,w0,w1,w2,w13],[w0,w1,w2,w140],[w0,w1,w143,w13],[w73,w1,w2,w109,w13],[w73,w1,w109,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_4 : LevelN true s2_T 4 s2_d_4_4 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 20 [5620441297322528240,15835709289464331641,16117746763967607499,993445023348]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_5 : List (List Nat) := [[w73,w1,w2,w13,w101],[w73,w148,w1,w2,w13],[w73,w16,w26,w2,w13],[w26,w0,w116,w2,w13],[w159,w1,w2,w109,w13],[w159,w16,w26,w2,w13],[w509,w0,w1,w2,w101],[w146,w510,w0,w1,w13],[w511,w0,w1,w2,w13],[w16,w512,w0,w2,w101],[w511,w0,w1,w2,w101],[w511,w0,w1,w2],[w513,w0,w1,w2,w13],[w0,w1,w2,w514,w13],[w515,w1,w17,w2,w13],[w26,w0,w516,w2,w13],[w515,w0,w4,w2,w13],[w73,w1,w2,w13,w517],[w73,w510,w1,w2,w13],[w73,w1,w44,w2,w13],[w73,w1,w2,w65,w13],[w73,w1,w2,w13,w81],[w73,w200,w1,w2,w13],[w73,w1,w2,w13,w518]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_5 : LevelN true s2_T 4 s2_d_4_5 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 19 [4739098860324858692,7729059828477943812]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_6 : List (List Nat) := [[w73,w1,w519,w2,w13],[w73,w1,w2,w74,w13],[w73,w1,w2,w13,w19],[w73,w16,w1,w2,w13],[w73,w1,w2,w13,w22],[w14,w425,w0,w2,w13],[w159,w1,w2,w520,w13],[w159,w1,w2,w65,w13],[w14,w148,w0,w1,w2],[w363,w1,w2,w13],[w271,w1,w2,w13],[w521,w0,w1,w2,w13],[w522,w0,w1,w2,w13],[w523,w0,w1,w2,w13],[w83,w515,w0,w2,w13],[w0,w524,w1,w2,w13],[w515,w0,w1,w56,w13],[w525,w0,w1,w2,w13],[w83,w512,w0,w2,w13],[w526,w0,w1,w2,w13],[w0,w516,w1,w2,w13],[w527,w0,w1,w2,w13],[w528,w0,w1,w2,w13],[w0,w1,w143,w2,w101]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_6 : LevelN true s2_T 4 s2_d_4_6 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 15 [1183041526841750063,196231727]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_7 : List (List Nat) := [[w0,w1,w143,w101],[w146,w15,w1,w109,w13],[w146,w75,w1,w2,w13],[w75,w1,w2,w13,w101],[w0,w1,w18,w109,w101],[w0,w1,w529,w109,w13],[w0,w1,w2,w108,w13],[w138,w1,w2,w109,w13],[w0,w1,w143,w109,w13],[w118,w0,w1,w109,w13],[w119,w0,w1,w2,w13],[w146,w0,w71,w2,w101],[w146,w0,w117,w2,w13],[w146,w0,w1,w18,w101],[w27,w148,w0,w1,w2],[w149,w0,w2,w109,w13],[w149,w0,w2,w13,w101],[w26,w0,w100,w2,w101],[w26,w0,w102,w2,w13],[w530,w26,w0,w2,w13],[w530,w26,w0,w2,w101],[w26,w15,w71,w2,w101],[w16,w26,w15,w109,w13],[w26,w15,w1,w13,w120]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_7 : LevelN true s2_T 4 s2_d_4_7 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 19 [16073908435298505728,8138763252308860820,1987067927385919]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_8 : List (List Nat) := [[w27,w26,w15,w1,w13],[w26,w15,w117,w2,w13],[w16,w26,w75,w2,w13],[w16,w0,w4,w2,w13],[w16,w26,w15,w2,w13],[w16,w113,w26,w2,w13],[w16,w26,w0,w18,w2],[w14,w16,w26,w0,w2],[w26,w0,w1,w2,w150],[w26,w39,w0,w1,w13],[w14,w26,w15,w1,w101],[w531,w26,w15,w1,w13],[w0,w4,w2,w109,w13],[w16,w26,w0,w18,w109],[w16,w26,w0,w2,w122],[w27,w16,w26,w0,w2],[w163,w0,w1,w2,w13],[w170,w26,w0,w2,w13],[w26,w0,w358,w2,w13],[w21,w0,w44,w2,w101],[w0,w1,w151,w109,w13],[w0,w1,w463,w2,w13],[w0,w100,w44,w2,w101],[w0,w100,w2,w13,w101]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_8 : LevelN true s2_T 4 s2_d_4_8 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 35 [1131238582899757343,1127016319574472653,17855171069035193342,1004730288195452689,2284184768439443379,2113048026969777150,48572144461]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_9 : List (List Nat) := [[w0,w100,w2,w101],[w224,w0,w44,w2,w101],[w532,w1,w2,w109,w13],[w0,w102,w44,w2,w13],[w0,w102,w2,w13,w101],[w0,w102,w2,w13],[w533,w0,w44,w2,w13],[w0,w44,w18,w2,w101],[w14,w0,w44,w2,w101],[w530,w0,w1,w2,w13],[w16,w0,w71,w2,w101],[w530,w0,w1,w2,w101],[w147,w0,w1,w2,w101],[w36,w0,w71,w2,w101],[w15,w0,w1,w13,w120],[w27,w15,w0,w1,w13],[w0,w129,w2,w13,w101],[w530,w0,w71,w2,w13],[w530,w0,w2,w13],[w15,w76,w1,w109,w13],[w15,w251,w1,w2,w13],[w15,w1,w18,w109,w13],[w0,w1,w226,w2,w101],[w21,w534,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_9 : LevelN true s2_T 4 s2_d_4_9 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 24 [17759065088012005599,5617256406397450061,13033183460401143563,16117146330453755379,14192167197623580276,815]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_10 : List (List Nat) := [[w16,w0,w117,w2,w13],[w0,w131,w2,w13,w101],[w16,w84,w0,w2,w101],[w16,w128,w0,w2,w13],[w16,w0,w18,w2,w101],[w75,w1,w2,w13,w81],[w36,w0,w117,w2,w13],[w75,w76,w1,w109,w13],[w75,w251,w1,w2,w13],[w75,w1,w18,w109,w13],[w75,w1,w2,w122,w13],[w27,w75,w1,w2,w13],[w75,w1,w2,w13,w535],[w536,w0,w117,w2,w13],[w75,w76,w1,w2,w13],[w15,w0,w117,w2,w13],[w21,w75,w1,w2,w13],[w75,w1,w18,w2,w13],[w14,w75,w1,w2,w13],[w0,w1,w18,w2,w19],[w14,w16,w0,w1,w2],[w0,w80,w2,w109,w13],[w537,w0,w1,w2,w13],[w83,w0,w2,w109,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_10 : LevelN true s2_T 4 s2_d_4_10 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 27 [3136741483995842687,8596792211479601116,5864232914651493599,74365402226753407]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_11 : List (List Nat) := [[w0,w1,w402,w109,w13],[w0,w1,w2,w538,w13],[w0,w1,w199,w109,w13],[w0,w1,w2,w539,w13],[w39,w0,w1,w109,w13],[w127,w0,w1,w2,w13],[w0,w80,w2,w13,w101],[w540,w0,w1,w2,w13],[w266,w0,w1,w109,w13],[w540,w0,w1,w109,w13],[w0,w1,w199,w2,w101],[w0,w1,w199,w101],[w0,w1,w2,w109,w150],[w39,w0,w1,w13,w101],[w16,w0,w251,w2,w13],[w0,w1,w2,w150],[w39,w0,w1,w13],[w0,w378,w2,w13,w101],[w541,w0,w1,w2,w13],[w14,w15,w0,w1,w101],[w0,w1,w18,w109,w19],[w0,w1,w332,w109,w13],[w0,w1,w529,w65,w13],[w0,w1,w2,w542,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_11 : LevelN true s2_T 4 s2_d_4_11 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 29 [5812910451587990528,17442693205311414023,18036737267056314865,7597919309]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_12 : List (List Nat) := [[w0,w345,w2,w13,w101],[w0,w1,w226,w109,w13],[w0,w1,w2,w543,w13],[w21,w88,w0,w1,w109],[w531,w219,w0,w1,w13],[w0,w280,w1,w2,w101],[w0,w544,w1,w2,w13],[w16,w0,w1,w18,w109],[w27,w16,w0,w1,w2],[w130,w0,w1,w2,w13],[w130,w0,w1,w18,w13],[w130,w0,w1,w109,w13],[w0,w1,w18,w2,w101],[w0,w1,w545,w2,w13],[w202,w1,w2,w13],[w193,w1,w2,w13],[w69,w26,w0,w2,w13],[w16,w26,w138,w2,w13],[w16,w26,w139,w2,w13],[w146,w0,w1,w141,w13],[w16,w26,w0,w2,w140],[w146,w0,w1,w2,w140],[w16,w26,w0,w141,w13],[w146,w0,w1,w142,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_12 : LevelN true s2_T 4 s2_d_4_12 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 18 [2039550934616556767,1004519255565016898,1008348734956941508,133]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_13 : List (List Nat) := [[w16,w26,w0,w2,w142],[w146,w0,w1,w2,w142],[w146,w0,w1,w142],[w16,w26,w0,w143,w13],[w146,w546,w0,w1,w13],[w111,w26,w0,w2,w13],[w504,w1,w17,w2,w13],[w504,w0,w4,w2,w13],[w138,w1,w2,w141,w13],[w138,w1,w141,w13],[w138,w1,w2,w65,w13],[w15,w348,w1,w2,w13],[w16,w138,w0,w2,w13],[w0,w1,w143,w141,w13],[w16,w0,w1,w2,w140],[w36,w0,w1,w141,w13],[w0,w1,w18,w2,w140],[w0,w1,w44,w2,w140],[w16,w0,w1,w141,w13],[w36,w0,w1,w2,w140],[w0,w1,w143,w65,w13],[w0,w1,w143,w74,w13],[w14,w0,w1,w2,w142],[w0,w1,w44,w143,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_13 : LevelN true s2_T 4 s2_d_4_13 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [5616185229463605471,16126682514961260364,18263467940778801232,17707113550343543885,877480905549]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_14 : List (List Nat) := [[w36,w0,w1,w2,w142],[w16,w0,w1,w143,w13],[w0,w1,w547,w2,w13],[w0,w548,w44,w2,w13],[w0,w548,w2,w13],[w504,w0,w100,w2,w13],[w504,w549,w0,w2,w13],[w0,w1,w2,w550,w13],[w111,w0,w1,w2,w13],[w504,w0,w1,w56,w13],[w504,w39,w0,w1,w13],[w0,w1,w2,w551,w13],[w504,w401,w1,w2,w13],[w552,w0,w1,w2,w13],[w504,w0,w1,w393,w2],[w504,w0,w129,w2,w13],[w504,w88,w0,w71,w2],[w16,w530,w0,w2,w13],[w504,w0,w131,w2,w13],[w146,w1,w17,w2,w13],[w146,w0,w1,w145,w13],[w26,w15,w1,w145,w13],[w26,w15,w1,w13,w400],[w118,w26,w15,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_14 : LevelN true s2_T 4 s2_d_4_14 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 32 [6967081060084186687,14186163058002216159,16090044200989356300,11880434201598809524,256122320342520]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_15 : List (List Nat) := [[w146,w148,w0,w1,w18],[w149,w146,w0,w2,w13],[w553,w26,w1,w2,w13],[w149,w146,w1,w2,w13],[w146,w26,w1,w151,w13],[w146,w26,w15,w71,w13],[w16,w146,w26,w15,w13],[w14,w148,w26,w15,w1],[w146,w0,w4,w2,w13],[w16,w146,w26,w0,w18],[w83,w148,w0,w2,w13],[w16,w418,w0,w2,w13],[w15,w0,w1,w145,w13],[w36,w0,w1,w145,w13],[w15,w0,w1,w13,w400],[w21,w0,w1,w2,w145],[w21,w554,w0,w1,w2],[w118,w0,w1,w74,w13],[w555,w0,w1,w2,w13],[w224,w148,w0,w1,w2],[w147,w148,w0,w1,w2],[w146,w556,w0,w1,w13],[w146,w0,w1,w183,w13],[w0,w1,w2,w557,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_15 : LevelN true s2_T 4 s2_d_4_15 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 20 [14186170935802126080,8069027235375151870,16353085778252728048,62010253560577599]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_16 : List (List Nat) := [[w146,w0,w80,w2,w13],[w558,w0,w1,w2,w13],[w83,w146,w0,w2,w13],[w186,w148,w0,w1,w2],[w559,w0,w1,w2,w13],[w146,w0,w1,w198,w13],[w560,w0,w1,w2,w13],[w146,w0,w1,w56,w13],[w266,w146,w0,w1,w13],[w146,w0,w1,w2,w55],[w146,w0,w1,w2,w37],[w146,w561,w0,w1,w13],[w146,w0,w1,w37,w13],[w146,w0,w1,w37],[w0,w1,w2,w562,w13],[w14,w148,w15,w0,w1],[w563,w0,w1,w2,w13],[w146,w0,w1,w18,w19],[w179,w148,w0,w1,w2],[w564,w0,w1,w2,w13],[w146,w0,w1,w272,w13],[w21,w88,w146,w0,w1],[w565,w0,w1,w2,w13],[w146,w0,w1,w154,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_16 : LevelN true s2_T 4 s2_d_4_16 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 6 [18811403465781280]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_17 : List (List Nat) := [[w16,w146,w0,w1,w18],[w14,w527,w0,w1,w2],[w146,w566,w0,w1,w13],[w149,w15,w1,w2,w13],[w149,w0,w2,w13,w19],[w21,w149,w0,w2,w13],[w16,w149,w0,w2,w13],[w149,w84,w1,w2,w13],[w149,w0,w2,w74,w13],[w38,w149,w1,w2,w13],[w36,w149,w0,w2,w13],[w0,w4,w44,w2,w13],[w16,w26,w0,w100,w2],[w26,w0,w44,w2,w55],[w26,w0,w44,w2,w37],[w26,w0,w44,w2,w150],[w26,w39,w1,w44,w13],[w567,w0,w1,w2,w13],[w568,w0,w1,w2,w13],[w26,w0,w1,w2,w275],[w26,w0,w1,w190,w13],[w26,w569,w1,w2,w13],[w0,w44,w2,w13,w570],[w149,w0,w151,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_17 : LevelN true s2_T 4 s2_d_4_17 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 19 [17641971094710657604,8005695477944475401,5213944010450673]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_18 : List (List Nat) := [[w224,w149,w1,w2,w13],[w149,w0,w100,w2,w13],[w224,w149,w0,w2,w13],[w553,w149,w0,w2,w13],[w149,w0,w2,w571,w13],[w533,w149,w1,w2,w13],[w149,w569,w0,w2,w13],[w553,w149,w1,w2,w13],[w149,w0,w2,w13,w570],[w533,w149,w0,w2,w13],[w149,w569,w1,w2,w13],[w149,w0,w18,w2,w13],[w149,w0,w2,w13,w22],[w14,w149,w0,w2,w13],[w14,w149,w1,w2,w13],[w0,w100,w102,w2,w13],[w26,w0,w100,w2,w22],[w14,w26,w1,w151,w13],[w26,w568,w1,w2,w13],[w568,w1,w2,w13],[w0,w44,w2,w108,w13],[w26,w0,w216,w2,w13],[w26,w0,w124,w2,w13],[w119,w1,w44,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_18 : LevelN true s2_T 4 s2_d_4_18 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 6 [6980439760302975408,10]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_19 : List (List Nat) := [[w572,w0,w1,w2,w13],[w572,w0,w378,w2,w13],[w16,w26,w129,w2,w13],[w26,w378,w2,w13,w81],[w26,w0,w133,w2,w13],[w573,w26,w1,w2,w13],[w574,w0,w1,w2,w13],[w26,w15,w1,w575,w13],[w160,w26,w0,w2,w13],[w0,w153,w1,w2,w13],[w147,w26,w15,w1,w13],[w147,w16,w26,w0,w2],[w397,w26,w0,w2,w13],[w15,w1,w17,w2,w13],[w16,w0,w4,w71,w2],[w26,w15,w1,w13,w279],[w576,w26,w15,w1,w13],[w16,w26,w15,w71,w2],[w16,w113,w26,w15,w13],[w83,w26,w15,w2,w13],[w26,w15,w1,w56,w13],[w26,w15,w39,w1,w13],[w26,w0,w157,w2,w13],[w26,w15,w0,w71,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_19 : LevelN true s2_T 4 s2_d_4_19 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 30 [1008559577097440752,18257838275351741126,3128265472384937033,1221442920234132703,17591038575138174111,34541133]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_20 : List (List Nat) := [[w15,w0,w4,w2,w13],[w26,w0,w169,w2,w13],[w26,w15,w131,w2,w13],[w14,w16,w26,w15,w0],[w163,w15,w0,w1,w13],[w8,w26,w0,w1,w2],[w170,w26,w0,w71,w2],[w119,w15,w0,w1,w13],[w159,w0,w117,w2,w13],[w75,w1,w2,w13,w221],[w147,w0,w117,w2,w13],[w15,w75,w1,w13,w22],[w14,w15,w75,w1,w13],[w572,w15,w1,w2,w13],[w159,w26,w129,w2,w13],[w572,w15,w378,w2,w13],[w26,w378,w2,w13,w221],[w26,w15,w133,w2,w13],[w573,w26,w71,w2,w13],[w26,w15,w378,w13,w22],[w14,w26,w15,w378,w13],[w572,w26,w1,w2,w13],[w572,w1,w2,w13],[w21,w26,w378,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_20 : LevelN true s2_T 4 s2_d_4_20 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 22 [1146150780319814879,5620350583402595574,17379346216854219854,16108898652355878674,17820175413403318756]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_21 : List (List Nat) := [[w26,w84,w129,w2,w13],[w577,w26,w71,w2,w13],[w26,w15,w116,w2,w13],[w159,w26,w71,w2,w22],[w14,w388,w26,w15,w13],[w26,w15,w71,w2,w221],[w26,w15,w578,w2,w13],[w160,w26,w15,w2,w13],[w14,w26,w15,w1,w221],[w26,w15,w1,w13,w22],[w147,w26,w15,w71,w13],[w14,w126,w26,w15,w1],[w501,w15,w1,w2,w13],[w579,w26,w0,w2,w13],[w26,w0,w580,w2,w13],[w26,w15,w1,w2,w55],[w26,w15,w1,w2,w37],[w15,w502,w1,w2,w13],[w26,w15,w1,w2,w150],[w26,w15,w1,w393,w2],[w26,w15,w157,w2,w13],[w26,w157,w2,w13],[w26,w15,w71,w2,w22],[w26,w15,w71,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_21 : LevelN true s2_T 4 s2_d_4_21 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 37 [17586422391831196447,16073680489704394629,5834594599088029552,16585616319744439567,9286272833125240304,16100636402673208817,5617383874914808960,9286255365823979359,7]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_22 : List (List Nat) := [[w14,w26,w15,w71,w13],[w177,w0,w71,w2,w13],[w14,w26,w15,w1,w19],[w26,w350,w1,w2,w13],[w26,w15,w71,w2,w13],[w21,w26,w15,w1,w22],[w15,w4,w1,w2,w13],[w26,w15,w1,w154,w13],[w26,w15,w166,w1,w13],[w14,w16,w26,w15,w1],[w16,w15,w4,w2,w13],[w26,w15,w4,w2,w13],[w15,w4,w2,w13],[w26,w15,w169,w2,w13],[w16,w26,w15,w154,w13],[w16,w26,w15,w166,w13],[w16,w26,w15,w18,w2],[w16,w26,w15,w13,w22],[w14,w16,w26,w15,w2],[w14,w16,w26,w15,w13],[w14,w16,w26,w15],[w15,w1,w2,w108,w13],[w14,w26,w15,w1,w13],[w8,w26,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_22 : LevelN true s2_T 4 s2_d_4_22 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 63 [16121914132130201823,14722536626965694848,17370649535578800351,9286360919040909060,18424072123273711101,16075684631082432525,17744101136559501456,1223994897375801250,14573519716103544700,14708624501542729207,18027705856823922167,9286272958094958407,18095402802522623486,74415121]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_23 : List (List Nat) := [[w26,w15,w414,w2,w13],[w170,w26,w15,w2,w13],[w14,w26,w15,w1,w22],[w163,w26,w15,w1,w13],[w8,w26,w0,w71,w2],[w8,w26,w0,w2,w22],[w8,w26,w0,w2],[w26,w15,w414,w13,w22],[w170,w26,w15,w13,w22],[w119,w15,w1,w2,w13],[w26,w15,w358,w2,w13],[w26,w15,w171,w2,w13],[w14,w119,w15,w1,w13],[w26,w119,w15,w1,w13],[w119,w15,w1,w13],[w14,w581,w15,w1,w13],[w14,w26,w15,w358,w13],[w14,w26,w15,w171,w13],[w26,w0,w164,w2,w13],[w16,w177,w0,w2,w13],[w177,w0,w1,w18,w13],[w14,w165,w0,w1,w2],[w0,w4,w2,w65,w13],[w16,w26,w0,w18,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_23 : LevelN true s2_T 4 s2_d_4_23 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 48 [5192075803993927446,6344995798367728063,18160167195776549087,1004883101755674584,423214455023787832,10439151474728525302,17590875422359246590,16103843089178624349,1005324022445897856,12319948091573985176,1007186985245395007,122]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_24 : List (List Nat) := [[w16,w26,w0,w2,w178],[w179,w16,w26,w0,w2],[w9,w26,w0,w1,w13],[w582,w0,w1,w2,w13],[w333,w26,w0,w2,w13],[w26,w0,w583,w2,w13],[w584,w0,w1,w2,w13],[w585,w0,w1,w2,w13],[w585,w433,w1,w2,w13],[w26,w213,w1,w2,w13],[w586,w26,w0,w2,w13],[w587,w0,w1,w2,w13],[w16,w26,w0,w2,w182],[w344,w26,w0,w2,w13],[w0,w1,w2,w588,w13],[w16,w26,w0,w2,w183],[w112,w26,w0,w2,w13],[w21,w1,w17,w2,w13],[w21,w88,w113,w26,w1],[w21,w0,w4,w2,w13],[w21,w163,w0,w1,w2],[w21,w170,w26,w0,w2],[w21,w589,w0,w1,w2],[w16,w0,w17,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_24 : LevelN true s2_T 4 s2_d_4_24 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 29 [17609320134829865279,16123716115941718541,9203684115781384608,10474801081153506806,17772575570073002207,16103985909185095693,4117533494738336]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_25 : List (List Nat) := [[w84,w1,w17,w2,w13],[w0,w4,w2,w74,w13],[w38,w1,w17,w2,w13],[w36,w0,w4,w2,w13],[w0,w4,w1,w18,w2],[w14,w0,w4,w1,w2],[w0,w590,w1,w2,w13],[w33,w26,w0,w2,w13],[w155,w0,w1,w2,w13],[w26,w0,w214,w2,w13],[w16,w1,w17,w2,w13],[w16,w113,w26,w0,w18],[w16,w401,w26,w2,w13],[w16,w26,w0,w2,w185],[w186,w16,w26,w0,w2],[w16,w26,w187,w2,w13],[w16,w26,w0,w2,w55],[w16,w26,w0,w2,w37],[w16,w26,w0,w393,w2],[w591,w0,w4,w2,w13],[w0,w4,w131,w2,w13],[w532,w1,w17,w2,w13],[w370,w0,w4,w2,w13],[w592,w0,w4,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_25 : LevelN true s2_T 4 s2_d_4_25 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 28 [1004497192240413487,2728983796835016475,13262533648544062961,16075332734115229919,6773027770363410096,12744935217168441297,15339220934149737970,6759730273783]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_26 : List (List Nat) := [[w0,w4,w2,w154,w13],[w576,w1,w17,w2,w13],[w0,w4,w166,w2,w13],[w16,w113,w4,w2,w13],[w16,w0,w4,w18,w2],[w14,w16,w0,w4,w2],[w16,w26,w17,w2,w13],[w26,w0,w4,w18,w2],[w14,w26,w0,w4,w2],[w128,w0,w4,w2,w13],[w593,w0,w4,w2,w13],[w16,w17,w2,w13],[w84,w0,w4,w2,w13],[w0,w4,w2,w13,w81],[w38,w0,w4,w2,w13],[w36,w1,w17,w2,w13],[w0,w201,w4,w2,w13],[w0,w4,w2,w167,w13],[w197,w1,w17,w2,w13],[w168,w1,w17,w2,w13],[w503,w1,w17,w2,w13],[w0,w4,w18,w2,w13],[w0,w4,w18,w2],[w0,w4,w2,w13,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_26 : LevelN true s2_T 4 s2_d_4_26 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 80 [17880943752591999199,16114545740096715533,17932630990306278181,12745103381247290125,16721302126632570363,6769033054761566431,13897994091452489698,12101318292443885778,17780456915322847455,18108819474168642573,5761791326601129930,12924764913452408305,5472032838263059935,15262944521759499743,6651238606614715889,17784960446230644191,16113120768558045453,212572841262839365,4854304416876198063,17673777697286075871,5034950776173071618,2266]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_27 : List (List Nat) := [[w14,w0,w4,w2,w13],[w14,w0,w4,w2],[w14,w1,w17,w2,w13],[w591,w26,w131,w2,w13],[w26,w84,w131,w2,w13],[w16,w594,w0,w2,w13],[w16,w26,w0,w189,w13],[w16,w26,w0,w190,w13],[w16,w0,w590,w2,w13],[w16,w26,w191,w2,w13],[w16,w209,w26,w2,w13],[w16,w26,w0,w18,w154],[w16,w595,w0,w2,w13],[w16,w26,w192,w2,w13],[w16,w26,w193,w2,w13],[w16,w26,w0,w166,w18],[w16,w113,w26,w18,w2],[w16,w113,w26,w18],[w14,w16,w113,w26,w2],[w16,w26,w84,w2,w81],[w16,w596,w0,w2,w13],[w16,w26,w0,w198,w13],[w16,w26,w0,w199,w13],[w38,w16,w200,w26,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_27 : LevelN true s2_T 4 s2_d_4_27 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 60 [18338623529861446191,17996629995131875171,5034941224046682067,9799214638123470332,17488193195139456811,16140071999004187405,17487724604600217824,16130501869307948365,1005922156927647408,2728991562370768891,2165659403582967293,1007187149796335839,17573291808833372060,16079361355571703595,3361546975441888]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_28 : List (List Nat) := [[w16,w0,w597,w2,w13],[w16,w26,w0,w56,w13],[w16,w26,w39,w0,w13],[w16,w0,w2,w108,w13],[w210,w16,w0,w2,w13],[w14,w16,w26,w0,w18],[w16,w0,w18,w2,w108],[w210,w16,w0,w18,w2],[w16,w26,w172,w2,w13],[w16,w356,w26,w2,w13],[w14,w8,w26,w0,w2],[w16,w8,w26,w0,w2],[w16,w589,w0,w2,w13],[w16,w598,w0,w2,w13],[w16,w26,w207,w2,w13],[w16,w26,w208,w2,w13],[w599,w0,w1,w2,w13],[w599,w1,w229,w2,w13],[w600,w0,w1,w2,w13],[w0,w601,w1,w2,w13],[w35,w26,w0,w2,w13],[w83,w26,w84,w2,w13],[w501,w75,w1,w2,w13],[w83,w596,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_28 : LevelN true s2_T 4 s2_d_4_28 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 23 [17789463770518381810,16203808582660054786,16089103371817782770,1006801769282271888,6770974981826338781,8469]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_29 : List (List Nat) := [[w36,w401,w26,w2,w13],[w26,w39,w1,w13,w81],[w602,w0,w1,w2,w13],[w602,w187,w1,w2,w13],[w602,w1,w2,w13],[w603,w0,w1,w2,w13],[w603,w0,w1,w198,w13],[w0,w1,w2,w604,w13],[w0,w1,w199,w604,w13],[w36,w26,w0,w2,w37],[w38,w26,w39,w1,w13],[w0,w502,w1,w2,w150],[w39,w0,w1,w597,w13],[w75,w502,w1,w2,w13],[w605,w26,w0,w2,w13],[w560,w0,w1,w56,w13],[w26,w606,w1,w2,w150],[w605,w26,w0,w56,w13],[w170,w26,w0,w2,w150],[w26,w0,w607,w2,w13],[w39,w127,w0,w1,w13],[w576,w26,w39,w1,w13],[w26,w39,w0,w607,w13],[w608,w26,w1,w393,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_29 : LevelN true s2_T 4 s2_d_4_29 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 22 [6769157278101165535,13807488863382140533,2291784624916861456,17379075264177110724,54621]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_30 : List (List Nat) := [[w609,w0,w1,w2,w13],[w119,w0,w1,w18,w13],[w163,w0,w1,w18,w2],[w170,w26,w0,w18,w2],[w465,w26,w0,w1,w2],[w14,w163,w0,w1,w2],[w26,w172,w414,w2,w13],[w170,w26,w172,w2,w13],[w0,w184,w1,w2,w13],[w170,w356,w26,w2,w13],[w14,w170,w26,w0,w2],[w170,w0,w184,w2,w13],[w26,w0,w184,w2,w13],[w26,w208,w1,w13,w22],[w14,w589,w0,w1,w2],[w610,w0,w1,w2,w13],[w611,w0,w1,w2,w13],[w611,w26,w1,w2,w13],[w611,w207,w1,w2,w13],[w14,w26,w208,w1,w13],[w21,w0,w44,w2,w302],[w0,w1,w151,w500,w13],[w21,w0,w103,w44,w2],[w224,w0,w103,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_30 : LevelN true s2_T 4 s2_d_4_30 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 18 [14817087971163201014,17361621878638073594,17507002454894414413,12631088909]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_31 : List (List Nat) := [[w20,w44,w2,w215,w13],[w0,w1,w151,w215,w13],[w224,w0,w1,w328,w2],[w20,w251,w44,w2,w13],[w20,w1,w151,w65,w13],[w224,w23,w0,w2,w19],[w20,w348,w44,w2,w13],[w20,w1,w5,w2,w13],[w20,w0,w44,w2,w55],[w20,w0,w44,w2,w37],[w0,w48,w44,w2,w13],[w20,w0,w100,w2,w104],[w44,w2,w215,w13,w19],[w21,w44,w2,w215,w13],[w0,w100,w44,w2,w104],[w0,w100,w2,w13,w104],[w0,w100,w2,w104],[w224,w0,w44,w2,w104],[w532,w1,w2,w215,w13],[w0,w48,w2,w13,w104],[w0,w44,w2,w104,w22],[w14,w1,w44,w215,w13],[w593,w44,w2,w65,w13],[w593,w0,w100,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_31 : LevelN true s2_T 4 s2_d_4_31 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [17600179353421143842,1508951074649726960,6617843924400560910,17356696002640373215,100379543860147]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_32 : List (List Nat) := [[w20,w0,w328,w100,w2],[w20,w17,w44,w2,w13],[w20,w100,w2,w65,w13],[w20,w44,w18,w65,w13],[w14,w23,w44,w2,w19],[w20,w5,w44,w2,w13],[w21,w23,w151,w2,w13],[w21,w532,w23,w2,w13],[w21,w23,w44,w2,w22],[w21,w88,w23,w44,w2],[w0,w100,w48,w2,w13],[w20,w0,w100,w2,w22],[w14,w23,w1,w151,w13],[w0,w44,w2,w115,w13],[w20,w0,w216,w2,w13],[w20,w0,w124,w2,w13],[w110,w0,w44,w2,w13],[w21,w0,w48,w2,w13],[w21,w44,w2,w65,w13],[w21,w219,w44,w2,w13],[w21,w0,w44,w2,w22],[w21,w88,w0,w44,w2],[w507,w1,w2,w65,w13],[w21,w220,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_32 : LevelN true s2_T 4 s2_d_4_32 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 34 [17682785632053862235,8421589526110068582,16118116958521459197,15399607986960594160,1005350989025664511,18267971574582796159,18435237692872908788,18397056378685742961,31446621]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_33 : List (List Nat) := [[w507,w0,w1,w2,w22],[w14,w220,w0,w1,w13],[w257,w1,w44,w2,w13],[w363,w1,w44,w2,w13],[w612,w0,w1,w2,w13],[w21,w0,w44,w2,w221],[w0,w1,w151,w575,w13],[w0,w1,w613,w2,w13],[w285,w1,w44,w2,w13],[w0,w1,w614,w2,w13],[w0,w1,w44,w199,w13],[w364,w0,w44,w2,w13],[w615,w0,w1,w2,w13],[w21,w126,w0,w44,w2],[w224,w126,w0,w1,w2],[w397,w0,w44,w2,w13],[w14,w15,w0,w44,w19],[w15,w0,w48,w2,w13],[w21,w15,w0,w44,w22],[w616,w0,w1,w2,w13],[w83,w0,w71,w2,w13],[w15,w0,w1,w617,w13],[w15,w0,w1,w100,w22],[w618,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_33 : LevelN true s2_T 4 s2_d_4_33 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 22 [1161349257173558751,11988007263839221215,134854336572289247,4620117081626992113,3225986765372127007,375238456799]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_34 : List (List Nat) := [[w253,w0,w71,w2,w13],[w83,w15,w0,w2,w13],[w224,w15,w0,w1,w22],[w0,w619,w1,w2,w13],[w15,w131,w1,w2,w13],[w15,w0,w1,w189,w13],[w8,w0,w1,w44,w2],[w0,w48,w2,w13,w19],[w21,w128,w44,w2,w13],[w21,w620,w44,w2,w13],[w21,w0,w100,w2,w19],[w21,w0,w80,w2,w13],[w21,w0,w48,w2,w19],[w621,w0,w44,w2,w19],[w0,w44,w226,w2,w19],[w21,w44,w2,w65,w19],[w21,w219,w44,w2,w19],[w21,w227,w0,w44,w2],[w229,w44,w2,w13,w19],[w73,w44,w2,w13,w19],[w84,w251,w44,w2,w13],[w84,w1,w229,w2,w13],[w0,w44,w2,w55,w19],[w0,w44,w2,w37,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_34 : LevelN true s2_T 4 s2_d_4_34 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 27 [8078892253791069599,10325477375901857247,14996417743729588145,17312679201566647775,5976296356140015645,7]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_35 : List (List Nat) := [[w38,w1,w151,w65,w13],[w38,w1,w229,w2,w13],[w602,w0,w251,w2,w13],[w0,w44,w2,w13,w51],[w247,w0,w44,w2,w13],[w128,w1,w151,w2,w13],[w0,w44,w2,w13,w233],[w253,w0,w100,w2,w13],[w0,w80,w2,w65,w13],[w0,w44,w18,w65,w19],[w0,w44,w2,w178,w19],[w179,w0,w44,w2,w19],[w0,w44,w2,w244,w13],[w138,w44,w2,w65,w13],[w0,w48,w2,w65,w13],[w0,w44,w2,w622,w13],[w21,w88,w0,w44,w65],[w623,w0,w1,w2,w13],[w623,w0,w1,w100,w2],[w0,w1,w239,w2,w19],[w46,w0,w1,w2,w19],[w179,w0,w1,w151,w13],[w0,w1,w240,w2,w19],[w224,w227,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_35 : LevelN true s2_T 4 s2_d_4_35 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 29 [17442968175464314335,16075702172752228637,17659141128472883333,16105186682803806493,6771027760675420789,6771309232970391384,1287942760766496664,51894730578932476]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_36 : List (List Nat) := [[w0,w1,w2,w275],[w0,w1,w190,w13],[w624,w0,w1,w2,w13],[w14,w0,w1,w151,w19],[w0,w1,w240,w65,w13],[w0,w1,w2,w625,w13],[w224,w88,w0,w1,w65],[w257,w1,w44,w65,w13],[w241,w0,w1,w2,w19],[w9,w0,w1,w44,w13],[w0,w1,w626,w65,w13],[w0,w1,w44,w2,w55],[w439,w0,w44,w2,w13],[w627,w0,w1,w2,w13],[w0,w1,w628,w2,w13],[w151,w44,w65,w13,w19],[w224,w44,w2,w65,w19],[w44,w18,w2,w65,w19],[w44,w18,w65,w19],[w14,w44,w2,w65,w19],[w44,w332,w65,w13,w19],[w179,w44,w2,w65,w19],[w44,w2,w244,w65,w13],[w44,w2,w244,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_36 : LevelN true s2_T 4 s2_d_4_36 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 32 [2783082792786190112,470027074881320559,13877243095717224252,5917153911750401523,17552180491509440991,7340701769974892893,135010535903041274,9575934]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_37 : List (List Nat) := [[w629,w44,w2,w65,w13],[w0,w5,w2,w13,w19],[w0,w44,w2,w182,w19],[w0,w44,w2,w183,w19],[w21,w88,w1,w44,w65],[w21,w48,w2,w65,w13],[w5,w44,w2,w13,w19],[w5,w2,w13,w19],[w21,w44,w272,w65,w13],[w21,w44,w226,w65,w13],[w247,w44,w2,w65,w13],[w44,w2,w248,w13,w19],[w44,w2,w65,w13,w19],[w21,w151,w44,w65,w13],[w21,w630,w44,w65,w13],[w21,w229,w44,w2,w13],[w21,w44,w18,w65,w13],[w21,w44,w2,w65,w22],[w21,w88,w44,w2,w65],[w21,w88,w44,w65,w13],[w21,w88,w44,w65],[w0,w423,w44,w2,w13],[w16,w251,w44,w2,w13],[w16,w1,w229,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_37 : LevelN true s2_T 4 s2_d_4_37 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 58 [10907138520358986207,12204184987335417328,18272757225384285663,16078728016403825437,7142134178630070693,17956378943539327455,18397109223973576449,16107790368375552349,11681767266879142705,18344814754997936607,8035017617479563613,2254717914590682617,16098783105877275895,6773187199952093061,11952520554349977578,12276244350903148016,288223]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_38 : List (List Nat) := [[w16,w1,w44,w18,w65],[w506,w1,w2,w65,w13],[w631,w1,w44,w2,w13],[w128,w44,w2,w13,w81],[w0,w100,w2,w81,w19],[w0,w129,w2,w13,w19],[w0,w80,w2,w13,w81],[w0,w632,w2,w13,w19],[w0,w44,w198,w13,w19],[w0,w44,w199,w13,w19],[w0,w633,w44,w2,w13],[w0,w44,w56,w13,w19],[w39,w0,w44,w13,w19],[w602,w1,w2,w65,w13],[w253,w251,w44,w2,w13],[w532,w251,w1,w2,w13],[w602,w1,w44,w2,w13],[w128,w0,w100,w2,w13],[w602,w251,w2,w65,w13],[w44,w2,w250,w13,w19],[w128,w44,w18,w2,w19],[w14,w128,w44,w2,w19],[w128,w44,w332,w2,w13],[w253,w1,w229,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_38 : LevelN true s2_T 4 s2_d_4_38 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 29 [12907035143468927343,17357071913946132985,10037947009676142379,2440709234109684651,11123312418110053882,664031]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_39 : List (List Nat) := [[w44,w2,w252,w13,w19],[w253,w44,w18,w65,w13],[w14,w620,w44,w2,w19],[w0,w239,w44,w2,w19],[w634,w0,w44,w2,w19],[w0,w151,w80,w2,w13],[w14,w0,w151,w44,w19],[w0,w44,w2,w254,w19],[w0,w44,w2,w237,w19],[w224,w1,w151,w65,w13],[w224,w1,w229,w2,w13],[w224,w88,w1,w44,w65],[w623,w0,w44,w2,w13],[w224,w0,w100,w2,w19],[w46,w0,w44,w2,w19],[w623,w0,w100,w44,w2],[w623,w0,w2,w13,w19],[w623,w0,w2,w13],[w0,w100,w2,w19,w22],[w224,w0,w80,w2,w13],[w0,w44,w240,w2,w19],[w0,w131,w2,w13,w19],[w14,w549,w0,w2,w19],[w0,w80,w18,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_39 : LevelN true s2_T 4 s2_d_4_39 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 28 [2158704023570349839,17595433953276148804,4746664230262908509,13105293899820719608,18133145258286862134,3160619145395934237,598577070559]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_40 : List (List Nat) := [[w14,w0,w80,w2,w19],[w0,w80,w332,w2,w13],[w179,w1,w229,w2,w13],[w0,w635,w80,w2,w13],[w636,w1,w229,w2,w13],[w0,w80,w2,w13,w22],[w14,w0,w80,w2,w13],[w44,w2,w508,w13,w19],[w257,w44,w2,w13,w19],[w9,w1,w44,w2,w13],[w14,w0,w44,w18,w19],[w44,w18,w2,w508,w19],[w257,w44,w18,w2,w19],[w241,w0,w44,w2,w19],[w14,w0,w44,w2,w19],[w9,w1,w44,w18,w13],[w9,w1,w44,w65,w13],[w9,w1,w44,w13],[w0,w216,w2,w13,w19],[w258,w44,w2,w13,w19],[w285,w44,w2,w13,w19],[w0,w124,w2,w13,w19],[w14,w258,w44,w2,w19],[w14,w285,w44,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_40 : LevelN true s2_T 4 s2_d_4_40 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 44 [8001126183774196191,16115832695567696632,14654144120740507937,16137556326226524527,16437569530421179169,17528536699766683103,5899479070179021853,8150941858488720880,18316666771994714591,16128549092113454109,2926761010396481]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_41 : List (List Nat) := [[w14,w0,w637,w2,w19],[w14,w0,w124,w2,w19],[w0,w124,w44,w2,w19],[w0,w124,w2,w19],[w0,w44,w18,w2,w19],[w14,w0,w44,w332,w19],[w14,w227,w0,w44,w19],[w0,w44,w242,w2,w13],[w44,w2,w638,w13,w19],[w439,w44,w2,w65,w13],[w16,w0,w48,w2,w13],[w84,w1,w5,w2,w13],[w0,w48,w2,w74,w13],[w38,w1,w5,w2,w13],[w36,w0,w48,w2,w13],[w21,w0,w5,w2,w13],[w0,w1,w5,w13,w22],[w14,w0,w1,w5,w13],[w271,w1,w44,w2,w13],[w0,w1,w639,w2,w13],[w0,w1,w151,w272,w13],[w0,w1,w640,w2,w13],[w0,w1,w641,w2,w13],[w53,w0,w44,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_41 : LevelN true s2_T 4 s2_d_4_41 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 29 [10877127543268178079,17989029774550132191,17627684849816928797,17379917994538249309,5899474674883972189,12420359676419137017,18095990884175532511,15744800687965]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_42 : List (List Nat) := [[w642,w0,w1,w2,w13],[w224,w0,w1,w2,w183],[w21,w1,w5,w2,w13],[w21,w219,w0,w44,w22],[w21,w73,w44,w2,w13],[w21,w0,w44,w2,w265],[w21,w266,w0,w44,w2],[w21,w401,w44,w2,w13],[w21,w0,w378,w2,w13],[w21,w0,w44,w2,w55],[w21,w267,w44,w2,w13],[w21,w643,w44,w2,w13],[w21,w0,w345,w2,w13],[w21,w0,w44,w2,w150],[w21,w0,w393,w44,w2],[w21,w131,w44,w2,w13],[w21,w236,w0,w1,w2],[w21,w0,w1,w151,w22],[w0,w1,w2,w644,w13],[w21,w401,w1,w2,w13],[w21,w630,w0,w1,w22],[w218,w0,w1,w2,w13],[w21,w0,w1,w276,w2],[w21,w0,w1,w189,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_42 : LevelN true s2_T 4 s2_d_4_42 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 19 [15879128588290629106,17821270825869595103,16108353292599264541,6770407635932805969,788375270285242760]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_43 : List (List Nat) := [[w21,w0,w1,w190,w13],[w21,w0,w548,w2,w13],[w21,w0,w44,w141,w13],[w21,w0,w44,w143,w13],[w504,w0,w48,w2,w13],[w0,w433,w48,w2,w13],[w21,w0,w129,w2,w13],[w645,w138,w44,w2,w13],[w645,w0,w48,w2,w13],[w138,w0,w48,w2,w13],[w138,w44,w2,w13,w81],[w138,w0,w100,w2,w13],[w532,w348,w1,w2,w13],[w621,w0,w48,w2,w13],[w0,w48,w2,w272,w13],[w646,w1,w5,w2,w13],[w0,w48,w226,w2,w13],[w21,w219,w5,w2,w13],[w21,w0,w48,w2,w22],[w21,w88,w0,w48,w2],[w21,w5,w44,w2,w13],[w0,w151,w48,w2,w13],[w0,w48,w2,w647,w13],[w224,w1,w5,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_43 : LevelN true s2_T 4 s2_d_4_43 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 48 [2157613306995404875,2254986136934014726,13021348146183479045,14186103472241201653,16101808992635198970,6771044251718253205,5899637850086170445,10817074979258584571,18109501343754707423,16115601293919092061,2161483588247093141,17302783717631451062,61771547421]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_44 : List (List Nat) := [[w532,w0,w48,w2,w13],[w0,w48,w2,w13,w648],[w224,w0,w48,w2,w13],[w532,w1,w5,w2,w13],[w0,w48,w44,w2,w22],[w14,w1,w5,w44,w13],[w0,w48,w129,w2,w13],[w503,w1,w5,w2,w13],[w21,w5,w2,w13],[w16,w1,w5,w2,w13],[w84,w0,w48,w2,w13],[w0,w48,w2,w13,w81],[w38,w0,w48,w2,w13],[w36,w1,w5,w2,w13],[w0,w245,w48,w2,w13],[w0,w48,w2,w649,w13],[w246,w1,w5,w2,w13],[w650,w0,w48,w2,w13],[w593,w0,w48,w2,w13],[w0,w48,w18,w2,w13],[w0,w48,w2,w13,w22],[w0,w48,w2,w22],[w14,w0,w48,w2,w13],[w14,w1,w5,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_44 : LevelN true s2_T 4 s2_d_4_44 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 78 [8102503452774060511,6769162990129118063,3593816831231647629,16077391006841917938,6277453899005555429,17902335696471224799,1132406792796477213,16653743961804791295,13042268252625826495,17474493323848745439,16073168893197098845,2158123481854505973,16564090024649678696,16111660612528856563,512842467808901761,2159317345333732831,10511365650100903896,6799863231171681776,17628741782885889503,16104412632523463773,6771044252410312577,16140119440352206847,441863871789541]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_45 : List (List Nat) := [[w14,w1,w5,w13],[w21,w270,w44,w2,w13],[w21,w271,w44,w2,w13],[w21,w0,w225,w2,w13],[w21,w0,w44,w272,w22],[w21,w0,w641,w2,w13],[w21,w44,w2,w651,w13],[w21,w286,w44,w2,w13],[w21,w0,w44,w226,w22],[w21,w219,w44,w2,w22],[w21,w219,w44,w22],[w21,w14,w219,w44,w13],[w112,w1,w44,w2,w13],[w652,w0,w44,w2,w13],[w21,w0,w44,w2,w279],[w21,w0,w280,w44,w2],[w21,w88,w113,w0,w44],[w21,w653,w0,w2,w13],[w21,w84,w44,w2,w81],[w21,w0,w100,w2,w81],[w21,w0,w632,w2,w13],[w21,w0,w44,w198,w13],[w21,w0,w44,w199,w13],[w38,w21,w200,w44,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_45 : LevelN true s2_T 4 s2_d_4_45 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 59 [17947371633420374495,16115882747689403165,2160744718292352625,13069972891883781942,5268637438016577012,17695170178036634079,16104131159895535197,2159865108826552533,10511235632765984678,16365511936384589303,9880324185645774623,18421375965842928095,13807461365723418205,2746625752688958962,16116445660330262619,2160199360810185089,194109224]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_46 : List (List Nat) := [[w21,w0,w44,w56,w13],[w21,w39,w0,w44,w13],[w21,w0,w44,w2,w274],[w21,w236,w0,w44,w2],[w21,w0,w151,w44,w22],[w0,w44,w2,w654,w13],[w21,w630,w0,w44,w22],[w218,w0,w44,w2,w13],[w21,w0,w44,w2,w275],[w21,w0,w44,w276,w2],[w21,w0,w100,w2,w648],[w21,w0,w100,w2,w22],[w21,w0,w44,w189,w13],[w21,w0,w190,w44,w13],[w21,w623,w0,w2,w13],[w21,w0,w131,w2,w13],[w21,w44,w2,w508,w13],[w21,w257,w44,w2,w13],[w21,w0,w216,w2,w13],[w21,w287,w0,w2,w13],[w21,w88,w0,w44,w22],[w21,w0,w216,w2,w22],[w21,w287,w0,w2,w22],[w21,w258,w44,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_46 : LevelN true s2_T 4 s2_d_4_46 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 32 [5196581919498928607,18074598194313650655,17356716821991904029,1005629964027819193,16094465518758649775,6772203081605017969,17717100589526147039,8727410455874182655,168415]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_47 : List (List Nat) := [[w21,w285,w44,w2,w13],[w21,w0,w637,w2,w13],[w21,w0,w124,w2,w13],[w21,w249,w0,w44,w2],[w14,w9,w1,w44,w13],[w72,w0,w44,w2,w13],[w0,w417,w100,w2,w13],[w599,w418,w0,w2,w13],[w0,w44,w2,w13,w295],[w370,w1,w151,w2,w13],[w0,w1,w151,w154,w13],[w0,w1,w655,w2,w13],[w0,w1,w151,w13,w279],[w224,w0,w1,w2,w154],[w369,w1,w44,w2,w13],[w656,w0,w1,w2,w13],[w224,w0,w280,w1,w2],[w0,w1,w2,w657,w13],[w634,w16,w0,w1,w2],[w14,w16,w0,w1,w151],[w658,w0,w1,w2,w13],[w16,w0,w1,w2,w254],[w224,w88,w113,w0,w1],[w46,w16,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_47 : LevelN true s2_T 4 s2_d_4_47 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 15 [2159651844902851039,16138963676425215987,17726695076993641734,2241818653]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_48 : List (List Nat) := [[w224,w616,w0,w1,w2],[w16,w0,w1,w240,w2],[w257,w113,w1,w44,w13],[w241,w16,w0,w1,w2],[w16,w0,w1,w124,w2],[w84,w1,w44,w198,w13],[w38,w425,w44,w2,w13],[w506,w1,w229,w2,w13],[w73,w506,w1,w2,w13],[w73,w44,w2,w74,w13],[w73,w1,w2,w647,w13],[w224,w425,w0,w2,w13],[w73,w1,w100,w2,w13],[w73,w1,w2,w13,w648],[w224,w73,w1,w2,w13],[w532,w425,w0,w2,w13],[w0,w1,w151,w659,w13],[w0,w1,w660,w2,w13],[w0,w661,w1,w2,w13],[w224,w266,w0,w1,w2],[w35,w0,w44,w2,w13],[w662,w0,w1,w2,w13],[w83,w0,w76,w2,w13],[w84,w0,w1,w2,w254]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_48 : LevelN true s2_T 4 s2_d_4_48 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 20 [7924259399343841759,17775753840001736449,8101400280780181869,567438389792]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_49 : List (List Nat) := [[w0,w663,w1,w2,w13],[w84,w0,w1,w2,w275],[w664,w0,w1,w2,w13],[w83,w84,w0,w2,w13],[w585,w0,w117,w2,w13],[w75,w1,w151,w2,w13],[w75,w1,w100,w2,w13],[w224,w75,w1,w2,w13],[w83,w0,w151,w2,w13],[w224,w401,w1,w2,w13],[w83,w0,w100,w2,w13],[w83,w0,w100,w2],[w665,w0,w1,w2,w13],[w0,w100,w80,w2,w81],[w665,w0,w1,w100,w2],[w186,w0,w1,w151,w13],[w224,w666,w0,w1,w2],[w667,w0,w1,w2,w13],[w0,w1,w2,w668,w13],[w669,w0,w1,w2,w13],[w0,w1,w670,w2,w13],[w0,w1,w505,w2,w55],[w0,w1,w505,w2,w37],[w0,w632,w80,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_49 : LevelN true s2_T 4 s2_d_4_49 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 26 [5616475956713484576,1250693455038177143,1198618381848886]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_50 : List (List Nat) := [[w671,w1,w44,w2,w13],[w0,w1,w151,w198,w13],[w532,w0,w1,w198,w13],[w0,w1,w672,w2,w13],[w671,w1,w44,w2,w55],[w673,w0,w44,w198,w13],[w36,w0,w44,w2,w55],[w621,w0,w44,w2,w55],[w0,w1,w151,w2,w55],[w532,w0,w1,w2,w55],[w0,w1,w672,w198,w13],[w674,w1,w44,w2,w13],[w675,w0,w1,w2,w13],[w0,w1,w199,w647,w13],[w224,w0,w1,w2,w37],[w257,w1,w44,w199,w13],[w0,w44,w199,w676,w13],[w674,w1,w44,w2,w37],[w675,w0,w1,w2,w37],[w0,w1,w151,w2,w37],[w532,w0,w1,w2,w37],[w38,w1,w44,w56,w13],[w0,w1,w2,w677,w13],[w38,w401,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_50 : LevelN true s2_T 4 s2_d_4_50 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 34 [1041984234901690479,7923135625339985668,16092656822017712000,17532318142544935301,729007688875282797,17744881348237159927,52]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_51 : List (List Nat) := [[w38,w0,w1,w2,w237],[w678,w0,w1,w2,w13],[w38,w0,w1,w276,w2],[w38,w0,w1,w189,w13],[w38,w0,w1,w190,w13],[w572,w643,w1,w2,w13],[w0,w1,w151,w56,w13],[w0,w1,w679,w2,w13],[w0,w1,w151,w13,w150],[w224,w0,w1,w2,w56],[w0,w1,w151,w150],[w224,w0,w1,w56,w13],[w224,w0,w1,w56],[w0,w1,w679,w56,w13],[w680,w0,w1,w2,w13],[w224,w0,w1,w393,w2],[w680,w0,w1,w393,w2],[w224,w39,w0,w1,w13],[w224,w681,w0,w1,w2],[w0,w1,w2,w682,w13],[w683,w0,w1,w2,w13],[w224,w88,w0,w1,w2],[w241,w0,w1,w2,w13],[w0,w1,w151,w617,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_51 : LevelN true s2_T 4 s2_d_4_51 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 21 [18304563352886440454,2315715734877221149,1]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_52 : List (List Nat) := [[w0,w1,w216,w2,w13],[w0,w1,w626,w2,w13],[w224,w236,w0,w1,w2],[w684,w0,w1,w2,w13],[w684,w0,w1,w100,w2],[w684,w0,w1,w2],[w685,w0,w1,w151,w13],[w0,w1,w151,w13,w275],[w0,w1,w151,w275],[w0,w1,w151,w100,w22],[w686,w0,w1,w2,w13],[w0,w1,w151,w687,w13],[w224,w0,w1,w151,w22],[w0,w1,w2,w688,w13],[w0,w1,w151,w189,w13],[w15,w0,w1,w13,w22],[w0,w129,w80,w2,w13],[w0,w80,w2,w617,w13],[w46,w0,w80,w2,w13],[w0,w100,w80,w2,w22],[w21,w88,w0,w1,w2],[w0,w1,w2,w55],[w0,w1,w199,w13],[w0,w281,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_52 : LevelN true s2_T 4 s2_d_4_52 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 16 [13105232070112032223,2157693927693422118,208858]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_53 : List (List Nat) := [[w0,w1,w151,w13,w22],[w0,w437,w2,w13],[w255,w0,w1,w2,w13],[w255,w0,w1,w100,w2],[w255,w0,w1,w2,w22],[w0,w1,w689,w2,w13],[w224,w690,w0,w1,w2],[w83,w0,w691,w2,w13],[w685,w401,w1,w2,w13],[w83,w0,w2,w692,w13],[w83,w0,w693,w2,w13],[w83,w0,w18,w2,w13],[w14,w401,w1,w2,w13],[w253,w0,w2,w694,w13],[w695,w0,w1,w2,w13],[w0,w1,w696,w2,w13],[w333,w0,w2,w13],[w0,w214,w2,w13],[w224,w0,w1,w2,w237],[w224,w630,w0,w1,w22],[w224,w0,w1,w276,w2],[w224,w0,w1,w189,w13],[w224,w0,w1,w190,w13],[w224,w684,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_53 : LevelN true s2_T 4 s2_d_4_53 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 11 [17506294523701239282,14838565]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_54 : List (List Nat) := [[w224,w0,w1,w2,w189],[w224,w0,w1,w189],[w224,w697,w0,w1,w2],[w14,w695,w0,w1,w13],[w0,w417,w276,w2,w13],[w0,w417,w276,w2],[w0,w1,w190,w189,w13],[w14,w0,w1,w189,w13],[w0,w1,w190,w13,w22],[w44,w2,w508,w259,w13],[w257,w44,w2,w259,w13],[w0,w1,w293,w2,w13],[w257,w698,w44,w2,w13],[w14,w257,w1,w44,w13],[w257,w1,w699,w2,w13],[w0,w293,w44,w2,w13],[w257,w1,w44,w13,w22],[w14,w241,w0,w1,w13],[w241,w0,w1,w2,w22],[w0,w296,w44,w18,w2],[w465,w0,w1,w44,w2],[w700,w0,w1,w2,w13],[w0,w1,w626,w13,w22],[w14,w0,w296,w44,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_54 : LevelN true s2_T 4 s2_d_4_54 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 18 [284186231188632097,18164951821614709359,16134741584886348637,4001]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_55 : List (List Nat) := [[w701,w0,w1,w2,w13],[w701,w0,w702,w2,w13],[w701,w0,w44,w2,w13],[w703,w0,w1,w2,w13],[w14,w0,w1,w626,w13],[w20,w643,w71,w2,w13],[w0,w378,w2,w13,w104],[w20,w378,w2,w65,w13],[w20,w0,w133,w2,w13],[w0,w329,w1,w205,w13],[w20,w0,w71,w2,w282],[w0,w1,w2,w500,w282],[w20,w1,w2,w65,w282],[w0,w206,w1,w2,w302],[w0,w206,w103,w1,w2],[w0,w206,w1,w215,w13],[w20,w0,w71,w297,w2],[w0,w206,w1,w13,w302],[w0,w206,w1,w302],[w0,w206,w103,w1],[w20,w1,w297,w2,w65],[w0,w704,w1,w2,w13],[w0,w704,w1,w2,w302],[w0,w704,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_55 : LevelN true s2_T 4 s2_d_4_55 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 16 [11334989365908696562,2157897526194331467,1253846769148427]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_56 : List (List Nat) := [[w0,w705,w1,w2,w13],[w0,w1,w2,w706,w13],[w20,w1,w707,w2,w13],[w20,w0,w383,w2,w13],[w503,w0,w48,w2,w13],[w0,w378,w2,w13,w282],[w0,w378,w2,w282],[w0,w206,w1,w205,w13],[w15,w0,w1,w205,w13],[w36,w0,w1,w205,w13],[w14,w0,w1,w205,w13],[w20,w0,w1,w205,w13],[w0,w1,w2,w65,w282],[w38,w0,w1,w205,w13],[w21,w0,w1,w297,w2],[w0,w206,w1,w74,w13],[w0,w206,w1,w13,w22],[w20,w0,w206,w1,w13],[w38,w0,w206,w1,w13],[w0,w206,w1,w13,w19],[w20,w708,w0,w2,w13],[w503,w1,w2,w215,w13],[w593,w709,w0,w2,w13],[w0,w710,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_56 : LevelN true s2_T 4 s2_d_4_56 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 23 [14258198470815096610,17307615606918880760,4259824872309857053,17482858639525617138,43]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_57 : List (List Nat) := [[w0,w710,w2,w13,w19],[w0,w710,w2,w13],[w503,w251,w1,w2,w13],[w503,w348,w1,w2,w13],[w21,w709,w0,w2,w22],[w0,w711,w1,w2,w13],[w503,w0,w117,w2,w13],[w712,w0,w1,w2,w13],[w503,w0,w1,w56,w13],[w713,w0,w1,w2,w13],[w503,w0,w1,w2,w55],[w503,w0,w1,w2,w37],[w0,w1,w106,w2,w13],[w714,w0,w1,w2,w13],[w0,w300,w1,w2,w13],[w715,w0,w1,w2,w13],[w0,w1,w716,w2,w302],[w73,w1,w2,w500,w13],[w21,w0,w103,w2,w302],[w0,w80,w2,w500,w13],[w0,w717,w1,w2,w13],[w16,w0,w2,w500,w104],[w83,w0,w2,w500,w13],[w14,w0,w1,w215,w302]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_57 : LevelN true s2_T 4 s2_d_4_57 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 31 [18263467903417808095,2801047677660273741,7923367796403990817,16077889700004749090,10532350661363121]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_58 : List (List Nat) := [[w0,w1,w34,w500,w13],[w0,w1,w718,w215,w13],[w0,w1,w195,w500,w13],[w0,w1,w2,w719,w13],[w331,w0,w1,w500,w13],[w14,w0,w329,w1,w302],[w306,w0,w1,w328,w2],[w149,w0,w2,w500,w13],[w149,w0,w2,w13,w302],[w20,w1,w500,w215,w13],[w20,w1,w2,w571,w13],[w0,w4,w2,w13,w302],[w21,w23,w15,w2,w302],[w21,w23,w113,w2,w302],[w21,w23,w0,w2,w720],[w21,w303,w23,w0,w2],[w0,w48,w2,w500,w13],[w14,w23,w15,w1,w302],[w20,w16,w0,w18,w500],[w20,w16,w0,w2,w301],[w306,w20,w16,w0,w2],[w0,w329,w1,w500,w13],[w0,w721,w1,w2,w13],[w722,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_58 : LevelN true s2_T 4 s2_d_4_58 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 24 [17975237212962563807,16117691602254815017,5617438851768119444,3223621986293309400,10738789875364319]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_59 : List (List Nat) := [[w722,w0,w1,w2,w302],[w147,w0,w1,w2,w302],[w15,w0,w1,w13,w723],[w306,w15,w0,w1,w13],[w0,w1,w226,w2,w302],[w21,w303,w0,w1,w2],[w73,w1,w2,w13,w302],[w724,w0,w1,w2,w13],[w75,w1,w2,w13,w302],[w0,w1,w402,w500,w13],[w0,w1,w718,w74,w13],[w0,w1,w2,w725,w13],[w0,w1,w199,w500,w13],[w0,w1,w2,w726,w13],[w39,w0,w1,w500,w13],[w727,w0,w1,w2,w13],[w306,w200,w0,w1,w2],[w0,w80,w2,w13,w302],[w0,w1,w402,w2,w302],[w728,w0,w1,w2,w13],[w0,w1,w2,w500,w150],[w39,w0,w1,w13,w302],[w728,w0,w1,w2,w302],[w39,w0,w1,w2,w302]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_59 : LevelN true s2_T 4 s2_d_4_59 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 13 [18064465400362968799,7922573287613244013,67510338]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_60 : List (List Nat) := [[w39,w0,w1,w302],[w147,w0,w1,w500,w13],[w729,w0,w1,w2,w13],[w14,w15,w0,w1,w302],[w0,w1,w18,w500,w19],[w0,w1,w332,w500,w13],[w0,w1,w718,w65,w13],[w0,w1,w2,w730,w13],[w0,w1,w226,w500,w13],[w0,w1,w2,w731,w13],[w21,w88,w0,w1,w500],[w0,w732,w1,w2,w13],[w16,w0,w1,w18,w500],[w306,w16,w0,w1,w2],[w733,w0,w1,w2,w13],[w733,w0,w1,w18,w13],[w733,w0,w1,w500,w13],[w0,w1,w734,w2,w13],[w0,w345,w2,w13,w104],[w20,w345,w2,w65,w13],[w20,w0,w360,w2,w13],[w75,w1,w107,w2,w13],[w75,w1,w107,w13],[w75,w1,w2,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_60 : LevelN true s2_T 4 s2_d_4_60 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 14 [7922590879932931873,18335525226216901570,17885005]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_61 : List (List Nat) := [[w75,w1,w328,w2,w13],[w20,w75,w71,w2,w13],[w0,w103,w1,w716,w2],[w645,w0,w103,w2,w19],[w0,w103,w704,w1,w2],[w20,w0,w735,w2,w13],[w645,w1,w5,w2,w13],[w645,w0,w4,w2,w13],[w0,w345,w2,w13,w736],[w75,w1,w2,w13,w736],[w75,w1,w2,w737,w13],[w738,w0,w1,w2,w13],[w739,w0,w1,w2,w13],[w645,w0,w80,w2,w13],[w0,w1,w2,w740,w13],[w645,w75,w1,w2,w13],[w741,w0,w1,w2,w13],[w645,w0,w1,w393,w2],[w370,w1,w107,w2,w13],[w0,w107,w80,w2,w13],[w83,w0,w107,w2,w13],[w73,w1,w2,w13,w104],[w310,w0,w1,w2,w104],[w14,w0,w103,w1,w215]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_61 : LevelN true s2_T 4 s2_d_4_61 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 17 [1324605893262394396,30235473782636415]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_62 : List (List Nat) := [[w320,w0,w103,w1,w2],[w128,w1,w107,w2,w13],[w0,w103,w1,w2,w327],[w0,w103,w1,w2,w742],[w73,w1,w328,w2,w13],[w0,w329,w1,w54,w13],[w21,w0,w329,w103,w2],[w14,w0,w329,w103,w1],[w149,w0,w107,w2,w13],[w149,w0,w103,w2,w13],[w20,w1,w466,w2,w13],[w20,w1,w107,w215,w13],[w20,w73,w71,w2,w13],[w20,w73,w16,w2,w13],[w20,w1,w107,w707,w13],[w21,w23,w15,w103,w2],[w21,w23,w113,w103,w2],[w21,w23,w0,w2,w54],[w21,w309,w23,w0,w2],[w0,w107,w48,w2,w13],[w20,w0,w71,w2,w284],[w20,w310,w0,w71,w2],[w14,w23,w15,w103,w1],[w20,w16,w0,w743,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_62 : LevelN true s2_T 4 s2_d_4_62 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 31 [192863968289779188,13969915484145340895,2160272900416609778,9574455024331185980,13267024195770195453,18123011924935754207,16099275722184397677,50932406209]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_63 : List (List Nat) := [[w744,w20,w16,w0,w2],[w20,w16,w0,w107,w18],[w73,w1,w417,w2,w13],[w83,w0,w103,w2,w13],[w593,w0,w103,w2,w13],[w0,w103,w1,w198,w13],[w0,w103,w1,w199,w13],[w0,w105,w1,w2,w13],[w0,w103,w1,w2,w104],[w20,w0,w103,w71,w2],[w20,w0,w105,w2,w13],[w0,w103,w105,w2,w13],[w0,w105,w2,w13],[w20,w745,w0,w2,w13],[w20,w0,w103,w2,w104],[w0,w103,w2,w13,w104],[w0,w103,w2,w104],[w20,w0,w103,w328,w2],[w20,w0,w103,w18,w2],[w14,w20,w0,w103,w2],[w0,w746,w1,w2,w13],[w0,w103,w1,w2,w221],[w15,w0,w1,w54,w13],[w14,w15,w0,w103,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_63 : LevelN true s2_T 4 s2_d_4_63 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 27 [17494618833270915551,917534463441742925,17491905959072493600,13555268321579856749,1018615488258]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_64 : List (List Nat) := [[w0,w747,w1,w65,w13],[w748,w0,w1,w2,w13],[w253,w0,w103,w2,w13],[w0,w103,w1,w18,w65],[w179,w0,w103,w1,w2],[w0,w749,w1,w2,w13],[w0,w103,w1,w2,w182],[w21,w310,w0,w1,w2],[w21,w88,w0,w1,w107],[w0,w103,w417,w2,w13],[w0,w1,w2,w315,w13],[w744,w16,w0,w1,w2],[w16,w0,w1,w107,w18],[w0,w103,w2,w81,w19],[w21,w0,w103,w2,w81],[w73,w1,w107,w74,w13],[w713,w0,w1,w107,w13],[w0,w103,w1,w402,w2],[w39,w0,w103,w1,w2],[w39,w0,w103,w1],[w21,w0,w103,w2,w19],[w128,w0,w103,w2,w13],[w14,w0,w103,w2,w19],[w138,w0,w103,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_64 : LevelN true s2_T 4 s2_d_4_64 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 33 [18166956580510840543,18318074633552511455,14708180432674888989,12809312523395453407,3132009939492270092,206246063946849308]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_65 : List (List Nat) := [[w73,w1,w2,w13,w284],[w73,w310,w1,w2,w13],[w14,w425,w0,w103,w2],[w15,w0,w1,w13,w284],[w21,w0,w1,w2,w54],[w21,w309,w0,w1,w2],[w73,w103,w1,w2,w13],[w0,w1,w2,w750,w13],[w75,w103,w1,w2,w13],[w751,w0,w1,w2,w13],[w186,w0,w103,w1,w2],[w0,w752,w1,w2,w13],[w0,w103,w1,w2,w55],[w0,w319,w1,w2,w13],[w0,w103,w1,w2,w150],[w21,w36,w0,w103,w2],[w147,w0,w103,w1,w2],[w0,w103,w710,w1,w2],[w0,w103,w1,w226,w2],[w21,w0,w710,w2,w13],[w21,w14,w0,w103,w2],[w14,w0,w300,w1,w2],[w0,w103,w300,w1,w2],[w20,w1,w2,w361,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_65 : LevelN true s2_T 4 s2_d_4_65 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 23 [16099557220470255088,17367077395549255633,2158522873395780893,5106900686714560381,249060319011]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_66 : List (List Nat) := [[w20,w370,w71,w2,w13],[w0,w80,w2,w13,w104],[w0,w80,w2,w104],[w20,w80,w2,w65,w13],[w0,w1,w2,w753,w104],[w0,w329,w1,w13,w754],[w0,w755,w1,w2,w13],[w591,w0,w71,w2,w104],[w0,w755,w1,w215,w13],[w0,w755,w1,w13],[w20,w1,w756,w2,w13],[w591,w1,w17,w2,w13],[w591,w0,w48,w2,w13],[w370,w1,w757,w2,w13],[w0,w80,w2,w753,w13],[w0,w757,w80,w2,w13],[w0,w758,w1,w2,w13],[w759,w0,w1,w2,w13],[w0,w760,w1,w2,w13],[w591,w0,w117,w2,w13],[w0,w1,w761,w2,w13],[w591,w1,w229,w2,w13],[w762,w0,w1,w2,w13],[w591,w0,w1,w2,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_66 : LevelN true s2_T 4 s2_d_4_66 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 19 [376598287577624923,1459327931001522]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_67 : List (List Nat) := [[w763,w0,w1,w2,w13],[w0,w764,w1,w2,w13],[w765,w0,w1,w2,w13],[w0,w1,w2,w194,w104],[w0,w1,w194,w104],[w16,w0,w328,w2,w104],[w83,w0,w328,w2,w13],[w149,w0,w2,w13,w104],[w149,w0,w2,w215,w13],[w0,w4,w2,w215,w13],[w20,w16,w2,w65,w104],[w20,w83,w2,w65,w13],[w14,w23,w0,w215,w19],[w20,w1,w34,w65,w13],[w320,w23,w0,w2,w19],[w21,w23,w113,w215,w13],[w21,w23,w401,w2,w13],[w21,w23,w0,w215,w22],[w20,w0,w766,w2,w13],[w20,w0,w766,w2,w104],[w20,w16,w0,w34,w2],[w20,w1,w215,w65,w13],[w0,w105,w2,w13,w104],[w20,w1,w215,w13,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_67 : LevelN true s2_T 4 s2_d_4_67 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 32 [16127663248888647904,2158861255763164437,11592227086706794445,6772230566935727615,15122907357615611700,17468895146460061180,15933167947825344735,215976670622943]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_68 : List (List Nat) := [[w14,w20,w1,w215,w13],[w16,w0,w71,w2,w104],[w0,w129,w2,w13,w104],[w15,w76,w1,w215,w13],[w14,w15,w1,w215,w13],[w0,w1,w34,w2,w19],[w179,w0,w1,w215,w13],[w767,w0,w1,w2,w13],[w0,w1,w2,w154,w104],[w767,w0,w1,w215,w13],[w38,w113,w1,w215,w13],[w16,w0,w1,w34,w2],[w0,w131,w2,w13,w104],[w16,w0,w766,w2,w13],[w767,w1,w2,w13],[w16,w84,w0,w2,w104],[w14,w113,w1,w215,w13],[w83,w84,w0,w2,w104],[w83,w138,w0,w2,w13],[w14,w401,w1,w215,w13],[w83,w0,w34,w2,w13],[w320,w401,w1,w2,w13],[w0,w80,w2,w215,w13],[w266,w0,w1,w2,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_68 : LevelN true s2_T 4 s2_d_4_68 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [5617314424768241140,17357399848953241544,17488005068965948189,6259946014496329245,300539785886480]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_69 : List (List Nat) := [[w768,w0,w1,w2,w13],[w83,w0,w2,w215,w13],[w0,w1,w2,w769,w13],[w0,w1,w199,w215,w13],[w0,w1,w2,w321,w13],[w39,w0,w1,w215,w13],[w770,w0,w1,w2,w13],[w73,w1,w2,w215,w13],[w771,w0,w1,w2,w13],[w0,w1,w2,w659,w104],[w771,w0,w1,w215,w13],[w0,w1,w2,w198,w104],[w0,w1,w198,w104],[w0,w1,w2,w215,w150],[w39,w0,w1,w13,w104],[w159,w1,w2,w215,w13],[w147,w0,w1,w215,w13],[w772,w0,w1,w2,w13],[w15,w0,w1,w104,w22],[w14,w0,w1,w215,w19],[w0,w1,w332,w215,w13],[w0,w1,w34,w65,w13],[w0,w1,w2,w773,w13],[w138,w1,w2,w215,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_69 : LevelN true s2_T 4 s2_d_4_69 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 30 [16078486058033172258,351807605886810484,7922171965850313998,16108564364156335173,1701705046]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_70 : List (List Nat) := [[w0,w1,w2,w326,w13],[w21,w0,w1,w215,w22],[w0,w280,w1,w2,w104],[w0,w774,w1,w2,w13],[w14,w16,w0,w1,w215],[w320,w16,w0,w1,w2],[w775,w0,w1,w2,w13],[w0,w1,w322,w2,w13],[w14,w0,w1,w776,w13],[w0,w1,w322,w2,w104],[w20,w1,w2,w250,w13],[w20,w128,w71,w2,w13],[w20,w777,w2,w65,w13],[w0,w329,w1,w13,w327],[w20,w1,w194,w65,w13],[w0,w329,w1,w2,w327],[w0,w329,w1,w327],[w20,w0,w71,w194,w13],[w20,w1,w195,w65,w13],[w0,w329,w1,w2,w203],[w20,w0,w71,w195,w13],[w0,w329,w755,w1,w13],[w20,w1,w2,w217,w13],[w593,w1,w17,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_70 : LevelN true s2_T 4 s2_d_4_70 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [17356765340354092530,630270515812900340,2729030687926772191,5034845720805731824,16085159058539552241,358301295308837]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_71 : List (List Nat) := [[w128,w1,w195,w2,w13],[w128,w1,w195,w13],[w0,w1,w195,w194,w13],[w16,w0,w1,w2,w327],[w84,w0,w1,w2,w327],[w0,w1,w18,w2,w327],[w20,w0,w1,w2,w327],[w15,w0,w1,w2,w327],[w36,w0,w1,w2,w327],[w0,w1,w195,w65,w13],[w38,w0,w1,w2,w203],[w14,w0,w1,w2,w203],[w20,w0,w1,w2,w203],[w36,w0,w1,w2,w203],[w15,w0,w1,w2,w203],[w20,w602,w1,w2,w13],[w0,w1,w2,w217,w13],[w778,w0,w1,w2,w13],[w593,w0,w1,w56,w13],[w593,w39,w0,w1,w13],[w0,w779,w1,w2,w13],[w593,w1,w229,w2,w13],[w780,w0,w1,w2,w13],[w593,w0,w1,w2,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_71 : LevelN true s2_T 4 s2_d_4_71 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 27 [9398437703652939008,17356723232195878390,264337942424543750,745028400436309490]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_72 : List (List Nat) := [[w15,w767,w1,w2,w13],[w593,w0,w129,w2,w13],[w593,w0,w131,w2,w13],[w593,w16,w0,w18,w2],[w149,w0,w328,w2,w13],[w149,w0,w329,w2,w13],[w0,w329,w4,w2,w13],[w20,w16,w328,w2,w65],[w14,w23,w0,w329,w19],[w21,w23,w113,w329,w13],[w21,w23,w0,w2,w742],[w21,w23,w330,w0,w2],[w21,w23,w0,w329,w22],[w0,w328,w48,w2,w13],[w331,w20,w16,w0,w2],[w763,w0,w1,w328,w2],[w331,w0,w1,w2,w19],[w179,w0,w329,w1,w13],[w0,w329,w1,w13,w279],[w331,w16,w0,w1,w2],[w0,w781,w1,w2,w13],[w0,w329,w80,w2,w13],[w0,w329,w1,w659,w13],[w84,w0,w1,w2,w742]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_72 : LevelN true s2_T 4 s2_d_4_72 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [18234947290928952095,16131363895836128621,16007728208052735713,16124854503230005114,16108908434188792358,3798855921]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_73 : List (List Nat) := [[w782,w0,w1,w2,w13],[w83,w0,w329,w2,w13],[w0,w783,w1,w2,w13],[w0,w329,w1,w198,w13],[w38,w330,w0,w1,w2],[w0,w1,w2,w784,w13],[w0,w329,w1,w56,w13],[w75,w329,w1,w2,w13],[w15,w0,w1,w307,w13],[w21,w330,w0,w1,w2],[w0,w329,w1,w13,w265],[w0,w329,w1,w2,w55],[w0,w329,w1,w2,w37],[w0,w329,w760,w1,w13],[w0,w329,w1,w13,w55],[w0,w329,w1,w55],[w0,w1,w2,w785,w13],[w0,w329,w1,w575,w13],[w15,w0,w1,w328,w22],[w786,w0,w1,w2,w13],[w14,w0,w329,w1,w19],[w179,w0,w1,w328,w2],[w0,w787,w1,w2,w13],[w21,w0,w329,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_73 : LevelN true s2_T 4 s2_d_4_73 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 8 [35525131969280]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_74 : List (List Nat) := [[w0,w788,w1,w2,w13],[w0,w329,w1,w154,w13],[w14,w16,w0,w329,w1],[w765,w0,w1,w328,w2],[w765,w0,w1,w2,w22],[w20,w23,w0,w2,w55],[w20,w23,w0,w2,w37],[w20,w23,w0,w2,w150],[w20,w23,w39,w1,w13],[w20,w789,w0,w2,w13],[w533,w23,w0,w2,w13],[w20,w1,w2,w790,w13],[w20,w0,w114,w2,w13],[w20,w335,w0,w2,w13],[w20,w335,w1,w2,w13],[w159,w521,w1,w2,w13],[w577,w23,w1,w2,w13],[w20,w0,w116,w2,w13],[w0,w791,w1,w2,w13],[w20,w0,w71,w2,w221],[w20,w0,w578,w2,w13],[w792,w0,w1,w2,w13],[w20,w126,w0,w71,w2],[w20,w398,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_74 : LevelN true s2_T 4 s2_d_4_74 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 15 [16071643304188572127,18361702980063864928,17442474298699620381,399197]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_75 : List (List Nat) := [[w20,w0,w157,w2,w13],[w20,w15,w0,w71,w22],[w20,w0,w169,w2,w13],[w20,w15,w131,w2,w13],[w14,w20,w16,w15,w0],[w15,w0,w1,w375,w13],[w20,w24,w0,w1,w13],[w374,w15,w0,w1,w13],[w20,w15,w258,w1,w13],[w21,w0,w4,w2,w19],[w20,w348,w2,w65,w13],[w20,w1,w183,w65,w13],[w21,w23,w15,w2,w19],[w21,w23,w113,w2,w19],[w21,w23,w0,w2,w793],[w21,w227,w23,w0,w2],[w20,w117,w2,w65,w13],[w20,w1,w402,w65,w13],[w186,w23,w0,w2,w19],[w20,w794,w2,w65,w13],[w20,w1,w198,w65,w13],[w20,w1,w199,w65,w13],[w20,w1,w56,w65,w13],[w14,w23,w15,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_75 : LevelN true s2_T 4 s2_d_4_75 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 34 [2976303217640534319,11238844881171575263,11880312533377408892,3395150442685361656,17639121156276663151,16095616520190677021,5617662050450668960,14186087098151722842,10456780154294394356,753887]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_76 : List (List Nat) := [[w20,w16,w0,w18,w65],[w20,w16,w0,w2,w178],[w179,w20,w16,w0,w2],[w9,w20,w0,w1,w13],[w20,w0,w359,w2,w13],[w20,w0,w795,w2,w13],[w20,w71,w17,w2,w13],[w20,w16,w17,w2,w13],[w20,w1,w17,w18,w13],[w14,w23,w0,w4,w2],[w15,w4,w2,w13,w19],[w16,w17,w2,w65,w13],[w0,w4,w2,w13,w648],[w253,w1,w17,w2,w13],[w0,w4,w18,w2,w19],[w14,w0,w4,w2,w19],[w0,w4,w332,w2,w13],[w0,w4,w2,w13,w793],[w796,w0,w4,w2,w13],[w179,w1,w17,w2,w13],[w20,w631,w1,w2,w13],[w20,w76,w65,w74,w13],[w20,w251,w2,w74,w13],[w20,w1,w2,w65,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_76 : LevelN true s2_T 4 s2_d_4_76 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 45 [7412681372315066591,16087172290401232627,2160269731180705126,15122963432626839518,11465592844571254267,932772609777136095,2160023437371636127,18307016409457221599,17415665757399801629,9574391527518887883,14577585087639920114,17385828672094090719,39558548301]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_77 : List (List Nat) := [[w20,w1,w2,w37,w65],[w38,w23,w200,w2,w19],[w20,w797,w1,w2,w13],[w20,w1,w2,w65,w150],[w20,w1,w393,w2,w65],[w20,w251,w2,w647,w13],[w20,w16,w251,w2,w13],[w20,w1,w2,w65,w327],[w20,w1,w2,w65,w203],[w20,w16,w71,w2,w65],[w14,w23,w15,w0,w19],[w20,w48,w2,w65,w13],[w15,w5,w2,w13,w19],[w20,w71,w18,w65,w13],[w20,w71,w2,w65,w22],[w14,w23,w15,w13,w19],[w14,w23,w15,w2,w19],[w14,w23,w15,w19],[w20,w1,w18,w65,w19],[w20,w1,w332,w65,w13],[w179,w23,w0,w2,w19],[w20,w1,w2,w244,w13],[w629,w23,w0,w2,w13],[w20,w1,w272,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_77 : LevelN true s2_T 4 s2_d_4_77 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 53 [16105422161501107679,3881859899056255094,13033161607800545084,8133290052189052408,16079941934381145585,3310931461298582786,423138657558650720,16739302111223754225,7203280965584040415,206954674191336159,11465592844565290485,11597545389633763759,2160231597842462431,142240560570274]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_78 : List (List Nat) := [[w20,w1,w226,w65,w13],[w21,w88,w20,w1,w65],[w20,w1,w2,w337,w13],[w20,w338,w1,w2,w13],[w20,w16,w1,w18,w65],[w20,w16,w2,w337,w13],[w20,w16,w338,w2,w13],[w20,w16,w18,w2,w65],[w20,w16,w18,w65,w13],[w20,w16,w18,w65],[w14,w20,w16,w2,w65],[w14,w23,w113,w2,w19],[w20,w16,w2,w178,w65],[w179,w20,w16,w2,w65],[w9,w20,w1,w2,w13],[w14,w23,w0,w18,w19],[w9,w20,w1,w18,w13],[w9,w20,w1,w65,w13],[w9,w20,w1,w13],[w798,w1,w2,w65,w13],[w0,w114,w2,w13,w19],[w20,w414,w2,w65,w13],[w20,w170,w2,w65,w13],[w20,w358,w2,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_78 : LevelN true s2_T 4 s2_d_4_78 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 55 [18259246105721640415,2729122060676622413,18234507555561475571,17708399888758014687,16069175483255746605,3312328117902506225,1359824501721980880,3310927491219140082,18412086682531364673,17492768142361664525,3454311437619416861,5849597653889920496,6930459556694069983,3310166478328560143,16110605098916699953,3026058448]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_79 : List (List Nat) := [[w20,w171,w2,w65,w13],[w20,w1,w2,w339,w13],[w110,w1,w2,w65,w13],[w799,w1,w2,w65,w13],[w14,w335,w0,w2,w19],[w14,w336,w0,w2,w19],[w14,w23,w0,w332,w19],[w14,w227,w23,w0,w19],[w0,w184,w2,w13,w19],[w20,w359,w2,w65,w13],[w20,w333,w2,w65,w13],[w20,w583,w2,w65,w13],[w20,w795,w2,w65,w13],[w611,w1,w2,w65,w13],[w138,w1,w548,w2,w13],[w20,w348,w2,w13,w81],[w20,w0,w800,w2,w13],[w20,w69,w0,w2,w13],[w0,w801,w1,w2,w13],[w20,w16,w0,w2,w182],[w20,w0,w446,w2,w13],[w0,w1,w2,w802,w13],[w20,w16,w0,w2,w183],[w20,w0,w803,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_79 : LevelN true s2_T 4 s2_d_4_79 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 29 [17764131251246876127,16077287483852685357,11592032271875052255,16126264305039662589,4177236947332102309,13815352959524675060,13812872041634127629,10]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_80 : List (List Nat) := [[w21,w23,w378,w2,w13],[w21,w23,w15,w1,w22],[w20,w112,w0,w2,w13],[w21,w88,w23,w113,w1],[w21,w23,w75,w2,w13],[w21,w23,w0,w2,w150],[w21,w23,w0,w393,w2],[w21,w0,w114,w1,w2],[w21,w354,w0,w1,w2],[w21,w23,w0,w296,w2],[w73,w1,w345,w2,w13],[w73,w1,w2,w13,w182],[w73,w1,w2,w183,w13],[w21,w425,w0,w2,w22],[w21,w88,w425,w0,w2],[w20,w348,w345,w2,w13],[w21,w23,w213,w2,w13],[w21,w23,w804,w2,w13],[w21,w23,w433,w2,w22],[w21,w88,w23,w433,w2],[w20,w348,w2,w13,w182],[w21,w138,w548,w2,w13],[w21,w23,w346,w2,w13],[w21,w23,w347,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_80 : LevelN true s2_T 4 s2_d_4_80 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 24 [17611009413672292831,17616342174300946733,18001414672790573357,10727558017024247917,16098115248295325171,3311153836851066001,34]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_81 : List (List Nat) := [[w21,w23,w138,w2,w22],[w21,w88,w23,w138,w2],[w20,w1,w547,w2,w13],[w20,w348,w2,w74,w13],[w20,w348,w2,w13,w19],[w21,w23,w113,w272,w13],[w21,w23,w349,w2,w13],[w21,w23,w805,w2,w13],[w21,w23,w0,w272,w22],[w21,w23,w113,w226,w13],[w21,w23,w0,w226,w22],[w21,w23,w0,w2,w221],[w21,w23,w126,w0,w2],[w21,w23,w113,w15,w13],[w21,w23,w15,w0,w22],[w21,w23,w350,w2,w13],[w21,w23,w5,w2,w13],[w21,w15,w5,w2,w13],[w21,w23,w15,w2,w221],[w21,w23,w126,w15,w2],[w21,w23,w15,w2,w22],[w21,w23,w15,w13,w22],[w21,w23,w15,w22],[w21,w14,w23,w15,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_81 : LevelN true s2_T 4 s2_d_4_81 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 49 [17447753206698418911,16087471330371021901,7922995986586008454,5921652972732783910,18253616308760748767,16090338889006281261,3312717342820923313,2512940619838709666,17663926758756187338,13801032556149176093,10533340235570490878,18384502469015904991,2160825951873598253,167]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_82 : List (List Nat) := [[w21,w88,w23,w15,w2],[w20,w1,w2,w248,w13],[w21,w88,w23,w0,w65],[w21,w219,w20,w1,w22],[w20,w112,w1,w2,w13],[w21,w23,w0,w2,w279],[w21,w23,w0,w280,w2],[w21,w88,w23,w113,w0],[w21,w23,w806,w2,w13],[w20,w16,w112,w2,w13],[w20,w112,w2,w13],[w652,w23,w113,w2,w13],[w21,w23,w113,w2,w279],[w21,w23,w113,w280,w2],[w21,w23,w113,w18,w13],[w21,w23,w113,w2,w22],[w21,w88,w23,w113,w2],[w21,w88,w23,w113,w13],[w21,w88,w23,w113],[w21,w23,w0,w198,w13],[w21,w23,w0,w199,w13],[w21,w23,w0,w56,w13],[w21,w23,w39,w0,w13],[w21,w0,w114,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_82 : LevelN true s2_T 4 s2_d_4_82 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 43 [15812665837329086175,16599698539064815097,3311046086318265567,13970010110927757154,7074578410393726449,11382933762219154845,2512981576625463244,16092256465688423933,2159250480116397222,3665810447349768012,15142401]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_83 : List (List Nat) := [[w21,w23,w172,w2,w13],[w21,w23,w356,w2,w13],[w21,w88,w23,w0,w22],[w21,w807,w0,w2,w22],[w21,w23,w0,w114,w2],[w21,w0,w114,w2,w22],[w21,w0,w114,w2],[w21,w23,w172,w2,w22],[w21,w23,w356,w2,w22],[w21,w335,w0,w2,w13],[w21,w23,w207,w2,w13],[w21,w23,w208,w2,w13],[w21,w249,w23,w0,w2],[w14,w9,w20,w1,w13],[w21,w23,w354,w0,w2],[w21,w88,w23,w207,w2],[w21,w88,w23,w208,w2],[w20,w0,w71,w2,w279],[w20,w0,w808,w2,w13],[w20,w0,w421,w2,w13],[w20,w0,w280,w71,w2],[w14,w16,w23,w15,w1],[w20,w16,w113,w0,w18],[w73,w809,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_83 : LevelN true s2_T 4 s2_d_4_83 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 37 [18172833407056783071,11321483433222189869,14064161623273098444,17408347599017903839,16137292459597058861,18004448888960710194,14347898712013920877,1006044167731188191,4183272094942870680,182847]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_84 : List (List Nat) := [[w0,w810,w1,w2,w13],[w811,w0,w1,w2,w13],[w20,w82,w1,w2,w13],[w20,w84,w71,w2,w81],[w20,w84,w117,w2,w13],[w20,w84,w129,w2,w13],[w20,w84,w131,w2,w13],[w83,w0,w597,w2,w13],[w20,w1,w56,w13,w81],[w20,w200,w117,w2,w13],[w20,w579,w0,w2,w13],[w20,w0,w580,w2,w13],[w139,w1,w547,w2,w13],[w0,w812,w1,w2,w13],[w0,w812,w1,w2,w55],[w20,w200,w1,w198,w13],[w20,w0,w71,w198,w13],[w20,w16,w0,w198,w13],[w0,w1,w2,w813,w13],[w0,w1,w199,w813,w13],[w20,w0,w71,w199,w13],[w20,w16,w0,w199,w13],[w38,w20,w1,w56,w13],[w38,w20,w200,w71,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_84 : LevelN true s2_T 4 s2_d_4_84 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 33 [18406738429802988255,2512957874178888749,4623876459234214623,584890995163016693,8437526819937463797,17384702995525026527,19190818000548909]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_85 : List (List Nat) := [[w501,w0,w1,w2,w150],[w501,w0,w1,w393,w2],[w20,w0,w814,w2,w13],[w0,w319,w1,w2,w150],[w20,w1,w56,w13,w815],[w20,w0,w814,w56,w13],[w20,w605,w0,w56,w13],[w20,w0,w71,w56,w13],[w20,w16,w0,w56,w13],[w608,w23,w1,w2,w13],[w39,w727,w0,w1,w13],[w20,w39,w258,w1,w13],[w20,w39,w0,w607,w13],[w608,w23,w1,w393,w2],[w20,w39,w0,w71,w13],[w20,w16,w39,w0,w13],[w73,w1,w505,w2,w13],[w38,w23,w80,w2,w13],[w20,w229,w2,w74,w13],[w20,w71,w229,w2,w13],[w20,w16,w229,w2,w13],[w20,w0,w76,w2,w37],[w20,w1,w362,w2,w13],[w20,w16,w0,w816,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_85 : LevelN true s2_T 4 s2_d_4_85 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [18038569748407799569,4043658807520416813,7922638845978619378,2789662271037628251,1881933185406703071]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_86 : List (List Nat) := [[w20,w0,w71,w2,w265],[w20,w270,w1,w2,w13],[w20,w266,w0,w71,w2],[w20,w35,w0,w2,w13],[w20,w131,w76,w2,w13],[w83,w817,w0,w2,w13],[w0,w1,w2,w818,w13],[w819,w0,w1,w2,w13],[w506,w0,w1,w2,w55],[w506,w0,w1,w2,w37],[w20,w820,w1,w2,w13],[w20,w16,w0,w2,w55],[w0,w783,w1,w198,w13],[w20,w671,w1,w2,w55],[w20,w820,w1,w2,w55],[w20,w0,w171,w2,w55],[w20,w1,w2,w821,w13],[w20,w0,w71,w2,w37],[w20,w16,w0,w2,w37],[w0,w1,w199,w822,w13],[w20,w1,w2,w37,w821],[w674,w20,w1,w2,w37],[w20,w36,w0,w2,w37],[w20,w0,w816,w2,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_86 : LevelN true s2_T 4 s2_d_4_86 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 23 [17961164026733351391,3311364267426385965,17429458267563745188,17776884156262773869,16121230741393609773,3138]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_87 : List (List Nat) := [[w38,w23,w39,w1,w13],[w568,w267,w1,w2,w13],[w20,w267,w71,w2,w13],[w0,w823,w1,w2,w13],[w20,w0,w71,w2,w150],[w0,w823,w1,w56,w13],[w0,w1,w824,w2,w13],[w20,w0,w71,w393,w2],[w39,w0,w1,w824,w13],[w16,w0,w71,w48,w2],[w20,w283,w1,w2,w13],[w20,w147,w16,w0,w2],[w20,w397,w0,w2,w13],[w20,w131,w71,w2,w13],[w20,w0,w71,w2,w154],[w20,w8,w0,w1,w2],[w20,w0,w48,w2,w22],[w14,w23,w1,w5,w13],[w515,w1,w5,w2,w13],[w159,w0,w48,w2,w13],[w825,w1,w5,w2,w13],[w0,w48,w2,w575,w13],[w826,w1,w5,w2,w13],[w147,w0,w48,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_87 : LevelN true s2_T 4 s2_d_4_87 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 36 [10745011479640520415,17632345010612805106,5899561128716649997,6444077189801012725,17852796255189047007,18137930118833717293,16140280312748236580,18070095361295121025,264214893]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_88 : List (List Nat) := [[w15,w1,w5,w13,w22],[w14,w15,w1,w5,w13],[w20,w512,w129,w2,w13],[w20,w0,w71,w205,w13],[w20,w0,w206,w71,w13],[w15,w1,w699,w2,w13],[w20,w71,w362,w2,w13],[w20,w363,w71,w2,w13],[w14,w23,w15,w1,w221],[w701,w0,w71,w2,w13],[w20,w283,w71,w2,w13],[w20,w827,w71,w2,w13],[w14,w23,w126,w15,w1],[w15,w1,w2,w790,w13],[w828,w0,w71,w2,w13],[w20,w71,w2,w508,w13],[w257,w20,w71,w2,w13],[w20,w8,w0,w2,w13],[w14,w23,w15,w1,w22],[w20,w8,w0,w71,w2],[w20,w8,w0,w2,w22],[w20,w8,w0,w2],[w20,w258,w71,w2,w13],[w20,w285,w71,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_88 : LevelN true s2_T 4 s2_d_4_88 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 40 [18321452271801213663,8205367158849340717,495351213847600931,16442076278254689791,13177487406118444107,11046750799240965629,17334882591172511455,16130044424706046317,3311081271670668950,18052361829261885253,16080416928088181101,913]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_89 : List (List Nat) := [[w20,w0,w164,w2,w13],[w110,w0,w71,w2,w13],[w799,w0,w71,w2,w13],[w14,w335,w15,w1,w13],[w14,w336,w15,w1,w13],[w253,w567,w0,w2,w13],[w20,w1,w2,w252,w13],[w0,w1,w2,w115,w19],[w9,w23,w0,w1,w13],[w374,w0,w1,w2,w19],[w20,w0,w171,w2,w19],[w0,w1,w2,w829,w13],[w20,w1,w2,w638,w13],[w830,w0,w1,w2,w13],[w20,w1,w2,w651,w13],[w568,w0,w417,w2,w13],[w72,w23,w0,w2,w13],[w0,w352,w1,w2,w13],[w0,w1,w831,w2,w13],[w20,w1,w371,w2,w13],[w16,w0,w1,w2,w115],[w374,w16,w0,w1,w2],[w20,w16,w0,w171,w2],[w83,w370,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_89 : LevelN true s2_T 4 s2_d_4_89 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 21 [17871091828295509727,287065129512363309,18087265327401251295,16132859178222743576,2418837422545]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_90 : List (List Nat) := [[w83,w0,w2,w154,w13],[w83,w0,w166,w2,w13],[w16,w83,w0,w18,w2],[w14,w16,w83,w0,w2],[w20,w370,w131,w2,w13],[w16,w594,w131,w2,w13],[w20,w131,w166,w2,w13],[w72,w23,w113,w2,w13],[w20,w16,w131,w18,w2],[w14,w20,w16,w131,w2],[w20,w594,w0,w2,w13],[w20,w16,w2,w361,w13],[w20,w16,w370,w18,w2],[w14,w20,w16,w370,w2],[w20,w16,w0,w18,w154],[w20,w16,w371,w2,w13],[w20,w369,w16,w2,w13],[w20,w16,w0,w166,w18],[w16,w0,w2,w115,w13],[w20,w16,w2,w508,w13],[w257,w20,w16,w2,w13],[w14,w20,w16,w0,w18],[w20,w16,w0,w2,w115],[w16,w0,w18,w2,w115]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_90 : LevelN true s2_T 4 s2_d_4_90 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 26 [16275994722401464111,16084973265227165169,7924737615535667538,18109783020863446908,18253897624100783405,5971726024302359853,17667041220699172350]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_91 : List (List Nat) := [[w16,w0,w2,w115],[w828,w16,w0,w18,w2],[w20,w16,w18,w2,w508],[w257,w20,w16,w18,w2],[w20,w16,w258,w2,w13],[w20,w16,w285,w2,w13],[w20,w374,w16,w0,w2],[w14,w20,w8,w0,w2],[w20,w16,w8,w0,w2],[w14,w20,w16,w258,w2],[w14,w20,w16,w285,w2],[w110,w16,w0,w2,w13],[w14,w0,w1,w790,w13],[w0,w1,w2,w115,w22],[w20,w1,w832,w2,w13],[w0,w590,w2,w259,w13],[w14,w257,w20,w1,w13],[w257,w20,w1,w13,w22],[w374,w0,w1,w18,w13],[w20,w258,w1,w18,w13],[w20,w170,w0,w18,w2],[w465,w20,w0,w1,w2],[w0,w114,w1,w18,w2],[w465,w20,w0,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_91 : LevelN true s2_T 4 s2_d_4_91 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 32 [3183126939601854943,12024417915683951327,7669053346457988597,18181840546181960415,16070582839382342253,3311435312431756436,16137855371701079110,17321652635776710242,20784825901]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_92 : List (List Nat) := [[w14,w0,w114,w1,w2],[w20,w0,w641,w2,w13],[w172,w1,w833,w2,w13],[w14,w20,w170,w0,w2],[w374,w0,w1,w2,w22],[w20,w0,w171,w2,w22],[w14,w354,w0,w1,w13],[w14,w354,w0,w1,w2],[w20,w258,w358,w2,w13],[w20,w258,w171,w2,w13],[w20,w155,w1,w2,w13],[w155,w258,w1,w2,w13],[w14,w23,w0,w296,w2],[w20,w285,w358,w2,w13],[w20,w285,w171,w2,w13],[w20,w0,w225,w2,w13],[w208,w1,w639,w2,w13],[w14,w23,w208,w1,w13],[w159,w433,w1,w2,w13],[w138,w1,w129,w2,w13],[w16,w138,w0,w71,w2],[w147,w0,w1,w272,w13],[w834,w0,w1,w2,w13],[w15,w0,w1,w182,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_92 : LevelN true s2_T 4 s2_d_4_92 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 19 [7124582932722180831,7917573485724593655,356724706767923]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_93 : List (List Nat) := [[w16,w0,w1,w226,w2],[w0,w1,w2,w835,w13],[w0,w1,w226,w575,w13],[w15,w0,w1,w56,w13],[w15,w0,w1,w183,w22],[w397,w0,w1,w2,w13],[w397,w0,w1,w2],[w147,w0,w1,w2,w19],[w179,w15,w0,w1,w13],[w21,w0,w129,w2,w19],[w21,w88,w0,w1,w575],[w21,w0,w1,w393,w2],[w21,w88,w147,w0,w1],[w21,w0,w1,w2,w154],[w21,w75,w71,w2,w13],[w21,w401,w71,w2,w13],[w21,w227,w0,w71,w2],[w21,w0,w71,w2,w154],[w21,w8,w0,w1,w2],[w21,w170,w0,w71,w2],[w9,w15,w0,w1,w13],[w21,w0,w71,w296,w2],[w21,w433,w129,w2,w13],[w21,w138,w129,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_93 : LevelN true s2_T 4 s2_d_4_93 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 18 [17352243392647985439,15483311944546364781,3054248765866108667,1375560415]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_94 : List (List Nat) := [[w15,w348,w378,w2,w13],[w138,w0,w129,w2,w13],[w138,w129,w2,w13],[w159,w138,w71,w2,w13],[w15,w348,w2,w13,w19],[w21,w15,w348,w2,w13],[w15,w348,w1,w13,w22],[w14,w15,w348,w1,w13],[w397,w0,w2,w13],[w21,w129,w2,w65,w13],[w21,w219,w378,w2,w13],[w21,w0,w129,w2,w22],[w21,w88,w0,w129,w2],[w21,w0,w157,w2,w13],[w21,w15,w0,w71,w22],[w15,w1,w2,w248,w13],[w21,w88,w0,w71,w65],[w21,w0,w803,w2,w13],[w21,w219,w15,w1,w22],[w112,w15,w1,w2,w13],[w21,w88,w113,w0,w71],[w21,w8,w0,w71,w2],[w21,w249,w0,w71,w2],[w16,w0,w1,w2,w182]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_94 : LevelN true s2_T 4 s2_d_4_94 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 31 [16133633288598319332,7587985323347541858,9574624417849307871,16069391520632761853,17840129345708872562,16075367922844772141,3314041154737929430,3672763758804131591]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_95 : List (List Nat) := [[w0,w1,w226,w2,w19],[w0,w1,w226,w65,w13],[w21,w227,w0,w1,w2],[w350,w0,w1,w2,w13],[w21,w126,w0,w1,w2],[w21,w15,w0,w1,w22],[w0,w1,w2,w248,w13],[w21,w88,w0,w1,w65],[w379,w0,w1,w2,w13],[w21,w219,w0,w1,w22],[w112,w0,w1,w2,w13],[w21,w0,w280,w1,w2],[w21,w88,w113,w0,w1],[w0,w633,w1,w2,w13],[w631,w0,w1,w2,w13],[w21,w0,w1,w56,w13],[w21,w39,w0,w1,w13],[w0,w1,w242,w2,w13],[w9,w0,w1,w2,w13],[w21,w249,w0,w1,w2],[w14,w9,w0,w1,w13],[w9,w0,w1,w13],[w73,w1,w378,w2,w13],[w73,w378,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_95 : LevelN true s2_T 4 s2_d_4_95 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [4498518987049399087,18397026829317075679,17762040767265605421,283737593179242093,17296572306049584972,40013]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_96 : List (List Nat) := [[w73,w1,w2,w13,w221],[w73,w126,w1,w2,w13],[w73,w15,w1,w13,w22],[w0,w378,w2,w13,w517],[w836,w0,w1,w2,w13],[w836,w1,w129,w2,w13],[w836,w1,w2,w13],[w837,w0,w1,w2,w13],[w0,w838,w1,w2,w13],[w527,w0,w71,w1,w2],[w8,w512,w0,w1,w2],[w370,w1,w129,w2,w13],[w0,w839,w1,w2,w13],[w257,w1,w378,w2,w13],[w363,w1,w129,w2,w13],[w840,w0,w1,w2,w13],[w21,w0,w378,w2,w221],[w156,w1,w129,w2,w13],[w0,w1,w28,w575,w13],[w0,w1,w157,w2,w13],[w285,w1,w378,w2,w13],[w0,w1,w841,w2,w13],[w0,w1,w378,w199,w13],[w364,w0,w378,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_96 : LevelN true s2_T 4 s2_d_4_96 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 17 [18243800892562269235,686219026]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_97 : List (List Nat) := [[w39,w0,w1,w378,w13],[w21,w126,w0,w378,w2],[w382,w126,w0,w1,w2],[w397,w0,w1,w129,w2],[w397,w0,w129,w2,w13],[w15,w251,w378,w2,w13],[w15,w1,w463,w2,w13],[w14,w15,w0,w378,w19],[w21,w15,w0,w378,w22],[w579,w0,w1,w2,w13],[w15,w0,w1,w2,w55],[w15,w0,w1,w2,w37],[w15,w0,w1,w575,w13],[w15,w0,w1,w133,w22],[w842,w0,w1,w2,w13],[w14,w15,w0,w1,w843],[w382,w15,w0,w1,w22],[w0,w169,w1,w2,w13],[w15,w0,w1,w154,w13],[w14,w158,w15,w0,w1],[w8,w0,w1,w129,w2],[w75,w76,w378,w2,w13],[w21,w75,w378,w2,w13],[w75,w1,w133,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_97 : LevelN true s2_T 4 s2_d_4_97 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [17542329497350436332,8133411239302575917,16081506437961297400,13190474997810724722,18190847977063048927,35130498669]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_98 : List (List Nat) := [[w382,w75,w1,w2,w13],[w128,w1,w129,w2,w13],[w378,w2,w65,w13,w19],[w21,w378,w2,w65,w13],[w128,w0,w129,w2,w13],[w128,w129,w2,w13,w19],[w128,w129,w2,w13],[w253,w378,w2,w65,w13],[w0,w102,w129,w2,w13],[w0,w102,w2,w13,w19],[w844,w0,w2,w13,w19],[w73,w1,w129,w2,w13],[w845,w0,w1,w2,w13],[w75,w1,w129,w2,w13],[w0,w1,w121,w2,w13],[w0,w1,w846,w2,w13],[w0,w1,w378,w198,w13],[w268,w0,w378,w2,w13],[w847,w0,w1,w2,w13],[w0,w1,w378,w56,w13],[w713,w0,w378,w2,w13],[w0,w378,w2,w13,w265],[w0,w1,w378,w2,w55],[w0,w1,w378,w2,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_98 : LevelN true s2_T 4 s2_d_4_98 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 21 [16073186484465795807,17314848664368050678,5201077440361234273,102]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_99 : List (List Nat) := [[w0,w378,w2,w13,w150],[w0,w378,w2,w150],[w0,w378,w18,w2,w19],[w14,w0,w378,w2,w19],[w21,w0,w383,w2,w13],[w0,w383,w378,w2,w13],[w21,w0,w378,w2,w22],[w21,w88,w0,w378,w2],[w0,w1,w28,w13,w22],[w0,w1,w18,w2,w843],[w382,w88,w0,w1,w2],[w14,w158,w0,w1,w2],[w0,w129,w2,w259,w13],[w257,w1,w129,w2,w13],[w848,w0,w1,w2,w13],[w172,w1,w129,w2,w13],[w0,w296,w129,w2,w13],[w0,w1,w849,w2,w13],[w285,w1,w129,w2,w13],[w268,w0,w71,w2,w22],[w159,w1,w2,w205,w13],[w147,w0,w1,w205,w13],[w15,w0,w1,w282,w22],[w159,w0,w1,w205,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_99 : LevelN true s2_T 4 s2_d_4_99 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 29 [7506924395526435601,8277352267446806239,8029344151327698419,7923319899944318687,16070240808586239871,42796546690]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_100 : List (List Nat) := [[w159,w1,w205,w13],[w0,w206,w1,w575,w13],[w15,w0,w1,w297,w22],[w159,w0,w206,w1,w13],[w159,w836,w1,w2,w13],[w15,w0,w1,w317,w13],[w503,w24,w0,w1,w13],[w147,w0,w1,w850,w13],[w14,w15,w0,w1,w387],[w0,w116,w1,w2,w221],[w14,w15,w0,w116,w1],[w14,w388,w15,w0,w19],[w21,w388,w0,w2,w221],[w21,w388,w126,w0,w2],[w21,w388,w15,w0,w22],[w159,w1,w362,w2,w13],[w159,w851,w1,w2,w13],[w159,w0,w1,w2,w37],[w159,w283,w1,w2,w13],[w159,w0,w1,w393,w2],[w14,w388,w126,w0,w1],[w159,w131,w1,w2,w13],[w159,w397,w0,w1,w2],[w852,w0,w71,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_100 : LevelN true s2_T 4 s2_d_4_100 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 22 [7925824287858685663,17789129940016750479,13584535442482015739,13793950511746826464,11218163]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_101 : List (List Nat) := [[w159,w128,w71,w2,w13],[w159,w397,w0,w2,w13],[w159,w8,w0,w1,w2],[w36,w0,w1,w850,w13],[w0,w1,w18,w2,w387],[w0,w116,w1,w2,w81],[w14,w0,w116,w1,w2],[w159,w83,w0,w2,w13],[w159,w1,w853,w2,w13],[w0,w516,w2,w13,w19],[w159,w1,w18,w65,w13],[w14,w388,w0,w2,w19],[w21,w388,w0,w2,w22],[w21,w88,w388,w0,w2],[w159,w1,w2,w659,w13],[w159,w0,w1,w56,w13],[w159,w39,w0,w1,w13],[w159,w525,w1,w2,w13],[w159,w1,w2,w56,w13],[w159,w1,w56,w13],[w0,w1,w854,w2,w13],[w159,w1,w229,w2,w13],[w0,w855,w1,w2,w13],[w159,w401,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_101 : LevelN true s2_T 4 s2_d_4_101 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 11 [7925480882993738527,2512848011704267967]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_102 : List (List Nat) := [[w856,w0,w1,w2,w13],[w159,w0,w1,w2,w55],[w857,w0,w1,w2,w13],[w159,w267,w1,w2,w13],[w159,w0,w1,w2,w150],[w159,w620,w1,w2,w13],[w0,w1,w2,w858,w13],[w159,w1,w2,w508,w13],[w159,w356,w1,w2,w13],[w159,w258,w1,w2,w13],[w859,w0,w1,w2,w13],[w147,w0,w1,w154,w13],[w8,w0,w1,w2,w13],[w0,w351,w1,w2,w13],[w0,w280,w1,w2,w221],[w16,w0,w71,w1,w198],[w16,w0,w71,w1,w199],[w147,w16,w0,w2,w19],[w16,w128,w0,w71,w2],[w16,w8,w0,w1,w2],[w8,w0,w71,w1,w2],[w147,w16,w0,w1,w154],[w825,w0,w1,w13,w279],[w15,w0,w1,w279,w221]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_102 : LevelN true s2_T 4 s2_d_4_102 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 10 [18316121464996368496,61293]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_103 : List (List Nat) := [[w147,w0,w71,w1,w154],[w147,w0,w1,w2,w154],[w147,w0,w1,w154],[w8,w0,w1,w2,w154],[w8,w0,w1,w2],[w15,w0,w71,w1,w154],[w21,w15,w0,w1,w279],[w15,w0,w1,w13,w279],[w576,w126,w0,w1,w13],[w147,w16,w0,w166,w1],[w15,w0,w1,w860,w13],[w147,w16,w15,w0,w1],[w842,w16,w0,w1,w2],[w16,w0,w1,w803,w2],[w21,w113,w126,w0,w1],[w389,w15,w0,w1,w13],[w147,w16,w0,w1,w2],[w147,w8,w0,w1,w2],[w14,w16,w15,w0,w1],[w0,w423,w1,w2,w13],[w16,w0,w1,w18,w65],[w179,w16,w0,w1,w2],[w389,w0,w1,w2,w13],[w16,w113,w0,w1,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_103 : LevelN true s2_T 4 s2_d_4_103 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 34 [7923326924344652007,3310870163971182414,18316121465099050855,17368096615356096482,17296038402651774804,15707886469502691117,17623393508495181135,171919661]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_104 : List (List Nat) := [[w16,w0,w1,w198,w13],[w16,w0,w1,w199,w13],[w0,w1,w2,w861,w13],[w862,w0,w1,w2,w13],[w16,w0,w1,w2,w55],[w14,w8,w0,w1,w2],[w15,w863,w1,w2,w13],[w257,w15,w1,w13,w22],[w0,w281,w2,w13,w221],[w15,w0,w281,w13,w22],[w363,w0,w1,w575,w13],[w363,w147,w0,w1,w13],[w363,w1,w2,w575,w13],[w363,w1,w575,w13],[w363,w147,w1,w13],[w363,w71,w1,w2,w22],[w864,w0,w1,w2,w13],[w864,w0,w1,w575,w13],[w864,w0,w1,w13],[w865,w0,w71,w1,w2],[w8,w0,w816,w1,w2],[w257,w1,w281,w2,w13],[w257,w281,w2,w13],[w257,w0,w1,w13,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_104 : LevelN true s2_T 4 s2_d_4_104 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 22 [567270132132667204,3312528998624674612,3963220989668679529,2301490063]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_105 : List (List Nat) := [[w14,w257,w0,w1,w13],[w363,w1,w362,w2,w13],[w21,w0,w281,w2,w13],[w38,w1,w362,w2,w13],[w0,w281,w2,w65,w13],[w0,w281,w2,w13,w81],[w0,w281,w2,w13,w22],[w363,w1,w2,w65,w13],[w363,w1,w2,w13,w81],[w363,w1,w2,w74,w13],[w363,w1,w2,w13,w19],[w363,w1,w2,w13,w22],[w866,w0,w1,w2,w13],[w866,w0,w1,w2,w19],[w866,w0,w1,w2],[w825,w0,w1,w13,w815],[w179,w825,w0,w1,w13],[w867,w0,w1,w2,w13],[w825,w0,w117,w2,w13],[w83,w825,w0,w2,w13],[w868,w0,w1,w2,w13],[w83,w0,w816,w2,w13],[w0,w869,w1,w2,w13],[w825,w0,w1,w2,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_105 : LevelN true s2_T 4 s2_d_4_105 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 28 [16087301524022513420,4584802904751147922,6781845543816932849,12190668096907715073,4]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_106 : List (List Nat) := [[w392,w0,w1,w2,w13],[w14,w825,w0,w1,w19],[w870,w0,w1,w2,w13],[w865,w0,w1,w2,w13],[w865,w0,w1,w2,w22],[w865,w0,w1,w2],[w170,w0,w816,w1,w2],[w825,w0,w258,w1,w13],[w871,w0,w1,w575,w13],[w39,w0,w1,w13,w221],[w14,w126,w0,w1,w221],[w397,w0,w1,w2,w575],[w179,w15,w0,w1,w221],[w872,w15,w0,w1,w13],[w397,w0,w2,w575,w13],[w15,w0,w71,w1,w22],[w14,w160,w15,w0,w1],[w8,w0,w1,w2,w575],[w8,w0,w1,w2,w22],[w873,w0,w1,w2,w13],[w873,w0,w71,w1,w2],[w873,w0,w1,w2,w221],[w0,w874,w1,w2,w13],[w156,w1,w2,w13,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_106 : LevelN true s2_T 4 s2_d_4_106 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 16 [17951081564191358448,4595410981920661629,17676440473964604913,221247245]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_107 : List (List Nat) := [[w38,w851,w1,w2,w13],[w160,w0,w1,w18,w2],[w14,w160,w0,w1,w2],[w0,w80,w2,w575,w13],[w875,w0,w1,w2,w13],[w83,w0,w2,w575,w13],[w0,w1,w402,w575,w13],[w0,w1,w2,w876,w13],[w0,w1,w199,w575,w13],[w0,w1,w2,w877,w13],[w39,w0,w1,w575,w13],[w878,w0,w1,w2,w13],[w0,w80,w2,w13,w221],[w73,w1,w2,w575,w13],[w879,w0,w1,w2,w13],[w73,w0,w1,w575,w13],[w73,w1,w575,w13],[w879,w0,w1,w575,w13],[w139,w0,w1,w575,w13],[w0,w1,w2,w575,w150],[w0,w1,w332,w575,w13],[w0,w1,w2,w880,w13],[w881,w0,w1,w2,w13],[w257,w0,w1,w575,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_107 : LevelN true s2_T 4 s2_d_4_107 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 11 [1315307474838560246,2547527]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_108 : List (List Nat) := [[w881,w0,w1,w575,w13],[w208,w0,w1,w575,w13],[w380,w0,w71,w2,w13],[w15,w285,w1,w13,w22],[w147,w871,w0,w1,w13],[w147,w0,w1,w2,w37],[w147,w0,w1,w37],[w826,w126,w0,w1,w22],[w147,w864,w0,w1,w13],[w826,w24,w0,w1,w13],[w285,w1,w882,w2,w13],[w0,w883,w1,w2,w37],[w871,w0,w1,w2,w37],[w0,w1,w199,w65,w13],[w0,w1,w199,w74,w13],[w38,w0,w1,w2,w37],[w14,w0,w1,w2,w37],[w36,w0,w1,w2,w37],[w0,w1,w199,w676,w13],[w674,w0,w1,w2,w37],[w0,w1,w2,w884,w13],[w826,w0,w1,w56,w13],[w0,w1,w2,w885,w13],[w826,w401,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_108 : LevelN true s2_T 4 s2_d_4_108 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [15706206041299224543,3814564822853320095,2591316843027178486,14214641908]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_109 : List (List Nat) := [[w886,w0,w1,w2,w13],[w826,w0,w1,w2,w37],[w14,w15,w0,w1,w58],[w15,w377,w0,w1,w13],[w147,w397,w0,w1,w2],[w179,w126,w15,w0,w1],[w147,w397,w0,w2,w13],[w147,w865,w0,w71,w1],[w39,w0,w1,w58,w13],[w0,w283,w1,w18,w13],[w14,w0,w1,w58,w2],[w364,w39,w0,w1,w13],[w147,w75,w1,w2,w13],[w147,w401,w1,w2,w13],[w147,w0,w1,w2,w793],[w208,w0,w1,w13,w22],[w208,w39,w0,w1,w13],[w147,w0,w1,w2,w55],[w14,w208,w0,w1,w13],[w39,w0,w1,w13,w22],[w14,w126,w0,w1,w22],[w21,w126,w0,w1,w22],[w38,w126,w0,w1,w22],[w147,w170,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_109 : LevelN true s2_T 4 s2_d_4_109 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 28 [14056107030485286720,932546556016492016,1440879063949039327,10309859772753310863,17694506196526919156,18341849]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_110 : List (List Nat) := [[w21,w126,w39,w0,w1],[w147,w0,w1,w296,w2],[w38,w126,w39,w0,w1],[w39,w0,w1,w74,w13],[w38,w0,w1,w393,w2],[w39,w0,w1,w607,w13],[w608,w0,w1,w393,w2],[w38,w39,w0,w1,w13],[w39,w0,w1,w13,w19],[w147,w15,w0,w1,w19],[w21,w14,w126,w0,w1],[w21,w391,w0,w1,w2],[w147,w392,w0,w1,w13],[w21,w126,w0,w1,w65],[w0,w887,w1,w2,w13],[w147,w0,w80,w2,w13],[w888,w0,w1,w2,w13],[w147,w83,w0,w2,w13],[w186,w126,w0,w1,w2],[w889,w0,w1,w2,w13],[w147,w0,w1,w198,w13],[w38,w88,w147,w0,w1],[w890,w0,w1,w2,w13],[w147,w0,w1,w56,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_110 : LevelN true s2_T 4 s2_d_4_110 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 30 [7922059349859637215,17549453265361355693,3313966389071311635,10111001112483071050,119871455]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_111 : List (List Nat) := [[w73,w147,w0,w1,w13],[w73,w147,w1,w13],[w38,w14,w126,w0,w1],[w147,w867,w0,w1,w13],[w147,w139,w0,w1,w13],[w377,w0,w1,w2,w13],[w147,w0,w1,w18,w19],[w179,w126,w0,w1,w2],[w891,w0,w1,w2,w19],[w147,w0,w1,w491,w2],[w377,w0,w1,w65,w13],[w377,w0,w1,w13],[w147,w0,w1,w332,w19],[w179,w126,w0,w1,w13],[w179,w126,w0,w1,w65],[w179,w126,w0,w1],[w257,w147,w0,w1,w13],[w14,w892,w0,w1,w13],[w147,w865,w0,w1,w13],[w147,w208,w0,w1,w13],[w397,w84,w0,w1,w2],[w397,w0,w1,w2,w81],[w38,w397,w0,w1,w2],[w36,w398,w0,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_111 : LevelN true s2_T 4 s2_d_4_111 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [9956891852768817987,12496909316049989671,17988185742072534751,17339667029048131965,16118803065353517613,3095]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_112 : List (List Nat) := [[w397,w0,w76,w2,w13],[w397,w0,w2,w74,w13],[w38,w398,w1,w2,w13],[w36,w397,w0,w2,w13],[w397,w0,w1,w18,w2],[w397,w0,w1,w2,w22],[w14,w397,w0,w1,w2],[w14,w398,w0,w1,w13],[w15,w80,w2,w65,w13],[w73,w71,w2,w13,w19],[w15,w117,w2,w65,w13],[w83,w15,w2,w65,w13],[w15,w0,w1,w65,w55],[w15,w0,w1,w37,w65],[w15,w0,w1,w65,w150],[w15,w0,w1,w393,w65],[w8,w0,w1,w2,w19],[w179,w15,w0,w1,w22],[w893,w0,w1,w2,w13],[w15,w0,w359,w2,w13],[w333,w15,w0,w2,w13],[w894,w0,w1,w2,w13],[w15,w0,w1,w13,w895],[w896,w0,w1,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_112 : LevelN true s2_T 4 s2_d_4_112 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 22 [17416227948104491743,3313831147380736637,1720141059232096011,13942576101363645945,602201107103220]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_113 : List (List Nat) := [[w397,w128,w0,w1,w2],[w253,w398,w0,w1,w13],[w397,w0,w1,w332,w2],[w179,w398,w0,w1,w13],[w852,w397,w0,w1,w2],[w397,w0,w897,w1,w2],[w844,w397,w0,w1,w2],[w397,w898,w0,w1,w2],[w891,w397,w0,w1,w2],[w397,w0,w1,w2,w899],[w872,w398,w0,w1,w13],[w397,w0,w900,w1,w2],[w397,w15,w0,w1,w2],[w397,w0,w1,w2,w65],[w21,w398,w0,w1,w13],[w16,w398,w0,w1,w13],[w842,w15,w0,w1,w13],[w842,w0,w1,w2,w19],[w179,w15,w0,w1,w19],[w350,w0,w1,w65,w13],[w15,w0,w338,w1,w13],[w179,w16,w15,w0,w1],[w893,w0,w71,w1,w2],[w893,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_113 : LevelN true s2_T 4 s2_d_4_113 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 5 [5417252179859832304,2]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_114 : List (List Nat) := [[w179,w377,w0,w1,w13],[w901,w15,w1,w2,w13],[w0,w897,w2,w13,w19],[w397,w128,w0,w2,w13],[w253,w398,w1,w2,w13],[w397,w0,w332,w2,w13],[w179,w398,w1,w2,w13],[w852,w397,w0,w2,w13],[w397,w0,w897,w2,w13],[w844,w397,w0,w2,w13],[w397,w898,w0,w2,w13],[w891,w397,w0,w2,w13],[w397,w0,w2,w899,w13],[w872,w398,w1,w2,w13],[w397,w0,w900,w2,w13],[w397,w15,w0,w2,w13],[w397,w0,w2,w65,w13],[w21,w398,w1,w2,w13],[w16,w398,w1,w2,w13],[w128,w0,w102,w2,w13],[w15,w128,w71,w2,w13],[w16,w15,w251,w2,w13],[w0,w157,w2,w13,w19],[w15,w1,w2,w244,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_114 : LevelN true s2_T 4 s2_d_4_114 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 9 [6570174747876549343,1661604670966]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_115 : List (List Nat) := [[w350,w1,w2,w65,w13],[w15,w338,w1,w2,w13],[w902,w0,w1,w2,w13],[w902,w1,w229,w2,w13],[w15,w0,w80,w13,w22],[w14,w15,w0,w80,w13],[w0,w1,w903,w2,w13],[w73,w1,w904,w2,w13],[w73,w71,w2,w74,w13],[w73,w71,w1,w2,w22],[w14,w425,w15,w0,w13],[w905,w0,w1,w2,w13],[w905,w0,w1,w2,w265],[w905,w0,w1,w2],[w35,w0,w71,w2,w13],[w15,w84,w117,w2,w13],[w15,w84,w1,w81,w22],[w8,w0,w76,w1,w2],[w906,w0,w71,w1,w2],[w15,w0,w907,w1,w13],[w834,w75,w1,w2,w13],[w834,w401,w1,w2,w13],[w834,w0,w1,w393,w2],[w834,w0,w1,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_115 : LevelN true s2_T 4 s2_d_4_115 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 29 [17544667299468967410,8697259687989709613,2873114811585736183,7097103636970024437,17776516674207885279,1956777877468846893,14]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_116 : List (List Nat) := [[w14,w908,w0,w1,w13],[w15,w1,w56,w13,w81],[w36,w75,w71,w2,w13],[w15,w0,w1,w909,w13],[w75,w1,w121,w2,w13],[w503,w75,w71,w2,w13],[w15,w0,w117,w909,w13],[w536,w15,w0,w117,w13],[w15,w0,w117,w13,w22],[w14,w15,w0,w117,w13],[w15,w0,w1,w692,w13],[w83,w0,w855,w2,w13],[w83,w15,w131,w2,w13],[w83,w15,w0,w692,w13],[w83,w15,w0,w693,w13],[w83,w15,w0,w13,w22],[w14,w83,w15,w0,w13],[w8,w0,w1,w2,w74],[w910,w0,w1,w2,w13],[w0,w1,w911,w2,w13],[w912,w0,w1,w2,w13],[w912,w0,w1,w2,w55],[w38,w15,w1,w56,w13],[w38,w200,w15,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_116 : LevelN true s2_T 4 s2_d_4_116 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 27 [18169737422831224799,3253814482022309751,13487717005755428338,3310774844072124194,16078833571952796236,415139867223542962]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_117 : List (List Nat) := [[w38,w24,w0,w1,w13],[w38,w356,w15,w1,w13],[w38,w15,w258,w1,w13],[w0,w1,w2,w913,w150],[w39,w0,w1,w835,w13],[w0,w1,w2,w913,w22],[w14,w0,w1,w835,w13],[w36,w8,w0,w1,w2],[w763,w0,w80,w2,w13],[w914,w0,w1,w2,w13],[w0,w915,w1,w2,w13],[w83,w84,w0,w71,w2],[w35,w15,w0,w1,w13],[w8,w84,w0,w1,w2],[w579,w0,w117,w2,w13],[w83,w579,w0,w2,w13],[w38,w83,w0,w71,w2],[w83,w0,w71,w2,w22],[w14,w401,w15,w1,w13],[w15,w0,w1,w74,w55],[w8,w0,w1,w2,w81],[w15,w0,w1,w185,w22],[w186,w15,w0,w1,w22],[w15,w258,w1,w74,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_117 : LevelN true s2_T 4 s2_d_4_117 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [18376902391509944287,16081706515870726701,16099293286211911090,9075462631710470054,17925135229982457683,2277746047065224061,4]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_118 : List (List Nat) := [[w14,w15,w0,w1,w793],[w404,w0,w1,w2,w13],[w333,w0,w71,w2,w13],[w916,w0,w1,w2,w13],[w15,w192,w1,w2,w13],[w0,w839,w1,w2,w55],[w0,w839,w1,w2,w37],[w75,w839,w1,w2,w13],[w673,w0,w71,w2,w13],[w15,w0,w1,w55,w22],[w14,w15,w0,w1,w55],[w889,w0,w1,w198,w13],[w15,w671,w1,w2,w55],[w673,w0,w71,w198,w13],[w36,w15,w0,w1,w55],[w15,w0,w1,w55,w793],[w917,w0,w1,w2,w13],[w15,w1,w2,w821,w13],[w14,w15,w0,w1,w37],[w0,w1,w199,w918,w13],[w15,w1,w2,w37,w821],[w674,w15,w1,w2,w37],[w15,w0,w1,w37,w154],[w38,w0,w71,w1,w56]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_118 : LevelN true s2_T 4 s2_d_4_118 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [16097598138514850527,7284536716733314466,13177369979338176479,14042077643069947377,3310782884469006190,68]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_119 : List (List Nat) := [[w38,w8,w0,w1,w2],[w623,w0,w407,w2,w13],[w15,w267,w1,w13,w22],[w919,w0,w1,w2,w13],[w15,w0,w1,w150,w22],[w919,w0,w1,w56,w13],[w0,w1,w920,w2,w13],[w15,w0,w1,w393,w22],[w39,w0,w1,w920,w13],[w36,w24,w0,w1,w13],[w8,w15,w0,w1,w13],[w8,w15,w0,w1,w2],[w8,w15,w0,w71,w1],[w8,w15,w0,w1,w22],[w8,w15,w0,w1],[w15,w0,w1,w164,w13],[w14,w921,w0,w1,w19],[w921,w0,w1,w13,w22],[w14,w381,w15,w0,w1],[w21,w381,w0,w1,w2],[w14,w381,w0,w1,w19],[w842,w0,w1,w18,w13],[w842,w0,w1,w2,w22],[w14,w381,w0,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_119 : LevelN true s2_T 4 s2_d_4_119 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 29 [9075456077049247711,4026094294471794436,16084621412639473151,3311976272720949990,16636066598323674941,17996234637257416948,17530225458803695458,55413034605]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_120 : List (List Nat) := [[w14,w381,w0,w1,w2],[w14,w381,w0,w1],[w16,w15,w128,w2,w13],[w14,w15,w128,w1,w19],[w15,w128,w1,w13,w22],[w14,w15,w128,w1,w13],[w14,w620,w15,w1,w19],[w253,w0,w2,w654,w13],[w15,w1,w2,w644,w13],[w253,w0,w71,w2,w22],[w14,w620,w15,w1,w13],[w0,w169,w2,w13,w19],[w15,w131,w2,w13,w19],[w14,w16,w15,w0,w19],[w14,w15,w0,w1,w19],[w9,w0,w71,w1,w13],[w8,w0,w1,w2,w65],[w14,w39,w0,w1,w19],[w14,w15,w258,w1,w19],[w14,w15,w285,w1,w19],[w14,w15,w0,w358,w19],[w14,w15,w0,w171,w19],[w0,w922,w1,w2,w13],[w21,w350,w0,w1,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_120 : LevelN true s2_T 4 s2_d_4_120 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 35 [17857581188327592671,16108582001603436496,18142982956987053895,15195093430584720685,13559486162687307260,17726977340299641567,15195036488514592517,8803962926459153915,17365015045021556732,33325]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_121 : List (List Nat) := [[w350,w0,w1,w13,w22],[w14,w350,w0,w1,w13],[w21,w346,w0,w1,w22],[w346,w0,w1,w13,w22],[w923,w0,w1,w2,w13],[w21,w0,w169,w1,w2],[w21,w15,w0,w1,w154],[w21,w0,w169,w2,w13],[w21,w15,w131,w2,w13],[w21,w24,w0,w1,w2],[w21,w24,w0,w1,w13],[w21,w24,w15,w0,w1],[w21,w24,w0,w1,w22],[w21,w24,w0,w1],[w21,w15,w0,w414,w22],[w21,w170,w15,w0,w22],[w21,w0,w351,w1,w2],[w14,w15,w0,w169,w1],[w0,w169,w1,w18,w2],[w14,w0,w169,w1,w2],[w15,w131,w1,w154,w13],[w15,w131,w166,w1,w13],[w14,w16,w15,w131,w1],[w218,w0,w71,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_121 : LevelN true s2_T 4 s2_d_4_121 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 33 [2181957813658440415,16088878765967551991,9079013718870588274,16347818355030417395,4480518640076533234,17654637927150707423,16074242055687074349,14551942794973147618,8992894569320230031]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_122 : List (List Nat) := [[w218,w0,w417,w2,w13],[w15,w131,w1,w13,w22],[w14,w15,w131,w1,w13],[w370,w15,w1,w154,w13],[w370,w15,w166,w1,w13],[w14,w16,w370,w15,w1],[w370,w15,w1,w13,w22],[w14,w370,w15,w1,w13],[w406,w0,w1,w2,w13],[w15,w0,w1,w18,w154],[w14,w15,w0,w1,w154],[w406,w0,w71,w1,w2],[w406,w0,w1,w2,w279],[w16,w24,w0,w1,w13],[w14,w8,w15,w0,w1],[w16,w8,w15,w0,w1],[w14,w16,w39,w0,w1],[w14,w16,w15,w258,w1],[w14,w16,w15,w285,w1],[w924,w0,w1,w2,w13],[w924,w0,w2,w259,w13],[w15,w405,w1,w2,w13],[w925,w0,w1,w2,w13],[w461,w0,w71,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_122 : LevelN true s2_T 4 s2_d_4_122 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 33 [15194904727107939826,8466195316698189340,3310855452197314343,17789066236984287228,16122374236976169471,10245116181606825186,18150314833394438367,1059717127497309741]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_123 : List (List Nat) := [[w0,w926,w1,w2,w13],[w8,w0,w1,w18,w2],[w465,w15,w0,w1,w13],[w14,w24,w0,w1,w22],[w14,w24,w0,w1,w13],[w15,w79,w1,w2,w13],[w14,w170,w15,w0,w1],[w15,w258,w1,w13,w22],[w15,w0,w171,w1,w22],[w8,w172,w0,w1,w2],[w8,w0,w1,w2,w815],[w646,w8,w0,w1,w2],[w170,w24,w0,w1,w13],[w8,w0,w414,w1,w2],[w8,w0,w1,w2,w793],[w646,w24,w0,w1,w13],[w170,w8,w0,w1,w2],[w173,w8,w0,w1,w2],[w8,w0,w366,w1,w2],[w174,w8,w0,w1,w2],[w8,w367,w0,w1,w2],[w621,w8,w0,w1,w2],[w8,w0,w171,w1,w2],[w576,w24,w0,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_123 : LevelN true s2_T 4 s2_d_4_123 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 53 [6331918342827794272,6331875212709096956,18271349244227966972,16073116172154827901,9074867460745590583,16348041418716405747,1332487592712547826,5971515261785692402,1093800707997117939,17434242601359016671,10360300015038988077,5561369751640702448,18042229000683254495,7484866573561749336,10]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_124 : List (List Nat) := [[w893,w0,w1,w2,w22],[w15,w0,w359,w13,w22],[w333,w15,w0,w13,w22],[w646,w356,w15,w1,w13],[w404,w0,w1,w2,w22],[w15,w202,w1,w13,w22],[w333,w0,w71,w2,w22],[w917,w0,w1,w13,w22],[w15,w79,w1,w13,w22],[w927,w15,w1,w13,w22],[w928,w0,w1,w2,w13],[w928,w0,w296,w2,w13],[w78,w15,w1,w2,w13],[w929,w0,w1,w2,w13],[w431,w0,w71,w2,w13],[w0,w1,w175,w2,w13],[w39,w285,w0,w1,w13],[w39,w0,w1,w358,w13],[w208,w0,w1,w393,w2],[w15,w285,w258,w1,w13],[w14,w930,w0,w1,w13],[w15,w258,w1,w358,w13],[w14,w930,w258,w1,w13],[w14,w78,w15,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_124 : LevelN true s2_T 4 s2_d_4_124 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 28 [567259136825654776,17500941413997076367,16137943356857639664,9430470510958736866,14041992680597151529,62537958461403336]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_125 : List (List Nat) := [[w928,w0,w71,w1,w2],[w928,w0,w1,w2],[w14,w411,w15,w1,w13],[w14,w422,w15,w1,w13],[w14,w412,w15,w1,w13],[w462,w0,w71,w2,w13],[w128,w433,w1,w2,w13],[w253,w0,w348,w2,w13],[w0,w1,w332,w272,w13],[w16,w0,w226,w2,w19],[w179,w0,w1,w2,w183],[w21,w0,w1,w56,w19],[w21,w39,w0,w1,w19],[w21,w0,w131,w2,w19],[w9,w0,w1,w65,w13],[w621,w227,w0,w1,w2],[w21,w227,w0,w1,w272],[w21,w227,w0,w1,w226],[w0,w1,w226,w65,w19],[w16,w0,w1,w183,w65],[w0,w1,w226,w2,w793],[w9,w0,w1,w183,w13],[w0,w1,w226,w332,w19],[w179,w0,w1,w183,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_125 : LevelN true s2_T 4 s2_d_4_125 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 23 [3310953944436629307,3390683755059270367,7923999873550937587,3670538888585666398,28119869169067743]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_126 : List (List Nat) := [[w179,w0,w1,w183,w65],[w179,w0,w1,w183],[w0,w1,w2,w622,w19],[w21,w227,w0,w1,w65],[w379,w0,w1,w2,w19],[w21,w0,w423,w1,w2],[w21,w227,w113,w0,w1],[w179,w9,w0,w1,w13],[w128,w131,w1,w2,w13],[w253,w418,w0,w2,w13],[w0,w1,w18,w154,w19],[w0,w1,w332,w154,w13],[w0,w280,w1,w18,w65],[w179,w0,w280,w1,w2],[w16,w229,w2,w13,w19],[w73,w16,w2,w13,w19],[w257,w113,w1,w65,w13],[w9,w113,w0,w1,w13],[w16,w0,w171,w2,w19],[w14,w16,w0,w1,w332],[w14,w227,w16,w0,w1],[w16,w128,w131,w2,w13],[w16,w417,w2,w65,w13],[w128,w0,w131,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_126 : LevelN true s2_T 4 s2_d_4_126 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 22 [7484804932208942950,17428788093840973741,16068894494116887797,8502628829284397059,1180639]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_127 : List (List Nat) := [[w128,w131,w2,w13,w19],[w128,w131,w2,w13],[w253,w417,w2,w65,w13],[w0,w131,w18,w2,w19],[w14,w0,w131,w2,w19],[w16,w370,w128,w2,w13],[w16,w0,w18,w65,w19],[w16,w0,w2,w244,w13],[w112,w0,w2,w13,w19],[w21,w88,w113,w1,w65],[w16,w0,w423,w2,w13],[w16,w113,w128,w2,w13],[w16,w113,w0,w18,w19],[w16,w128,w0,w18,w2],[w14,w16,w128,w0,w2],[w9,w113,w1,w65,w13],[w16,w8,w0,w2,w19],[w84,w1,w199,w65,w13],[w38,w80,w2,w65,w13],[w862,w1,w229,w2,w13],[w128,w1,w229,w2,w13],[w0,w1,w635,w65,w13],[w0,w1,w228,w2,w13],[w593,w80,w2,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_127 : LevelN true s2_T 4 s2_d_4_127 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 30 [18306859247909265169,1692778208556862765,17583142665664398303,279189040561850237,3998624776966764756,207198517461219295,375775328223]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_128 : List (List Nat) := [[w229,w2,w74,w13,w19],[w0,w635,w80,w65,w13],[w636,w1,w229,w2,w19],[w0,w228,w80,w2,w13],[w0,w80,w18,w65,w13],[w14,w1,w229,w2,w19],[w0,w80,w2,w13,w815],[w179,w0,w80,w2,w13],[w73,w862,w1,w2,w13],[w0,w931,w1,w65,w13],[w0,w932,w1,w2,w13],[w73,w620,w1,w2,w13],[w73,w348,w2,w13,w19],[w73,w1,w2,w518,w19],[w73,w1,w519,w2,w19],[w73,w1,w933,w2,w13],[w73,w1,w18,w2,w19],[w14,w73,w1,w2,w19],[w73,w1,w2,w13,w793],[w179,w425,w0,w2,w13],[w862,w0,w1,w2,w55],[w862,w0,w1,w18,w2],[w14,w862,w0,w1,w2],[w35,w0,w2,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_128 : LevelN true s2_T 4 s2_d_4_128 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 30 [8637626528369637343,8610302907968139048,17311857935093793759,5510118754596470845,16125470466976964356,4030592631]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_129 : List (List Nat) := [[w83,w84,w2,w65,w13],[w84,w1,w18,w65,w81],[w84,w0,w1,w2,w233],[w9,w84,w0,w1,w13],[w934,w0,w1,w2,w13],[w84,w0,w359,w2,w13],[w333,w84,w0,w2,w13],[w935,w0,w1,w2,w13],[w83,w0,w251,w2,w13],[w936,w0,w1,w2,w13],[w253,w0,w117,w2,w13],[w937,w0,w1,w2,w13],[w937,w0,w117,w2,w13],[w75,w1,w18,w2,w19],[w14,w75,w1,w2,w19],[w75,w1,w332,w2,w13],[w0,w938,w1,w2,w13],[w83,w0,w1,w2,w178],[w179,w83,w0,w1,w2],[w83,w0,w939,w2,w13],[w83,w0,w18,w65,w13],[w14,w401,w1,w2,w19],[w83,w0,w2,w178,w13],[w83,w0,w2,w178]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_129 : LevelN true s2_T 4 s2_d_4_129 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 31 [8610307448285692895,1230572319630260191,77651772800959455,2458615611237982034,17299415932401606432,107295037]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_130 : List (List Nat) := [[w179,w83,w0,w2],[w940,w0,w1,w2,w19],[w9,w0,w1,w13,w81],[w0,w1,w941,w65,w13],[w928,w0,w1,w2,w185],[w942,w0,w1,w2,w13],[w942,w0,w1,w2,w178],[w128,w187,w1,w2,w13],[w0,w943,w1,w2,w13],[w253,w0,w794,w2,w13],[w0,w1,w2,w861,w55],[w128,w0,w1,w2,w55],[w253,w0,w1,w198,w13],[w0,w1,w332,w2,w55],[w0,w1,w199,w944,w13],[w36,w0,w2,w37,w19],[w128,w0,w1,w2,w37],[w253,w0,w1,w199,w13],[w0,w1,w199,w178,w13],[w796,w0,w1,w2,w37],[w0,w1,w18,w2,w861],[w14,w0,w1,w2,w861],[w38,w200,w1,w18,w65],[w38,w0,w1,w945,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_130 : LevelN true s2_T 4 s2_d_4_130 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [1431882164313656914,17582170764246859250,3312713593253655890,9076182476149093595,40]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_131 : List (List Nat) := [[w38,w9,w0,w1,w13],[w38,w0,w1,w56,w13],[w0,w946,w1,w2,w13],[w0,w267,w1,w332,w13],[w179,w0,w1,w407,w2],[w947,w0,w1,w2,w13],[w128,w0,w1,w2,w150],[w253,w0,w1,w56,w13],[w179,w0,w1,w56,w13],[w179,w0,w1,w56],[w924,w0,w1,w393,w2],[w39,w0,w251,w1,w13],[w253,w39,w0,w1,w13],[w179,w39,w0,w1,w13],[w0,w258,w1,w18,w13],[w14,w0,w1,w296,w2],[w0,w948,w1,w2,w13],[w949,w0,w1,w2,w13],[w257,w200,w1,w65,w13],[w9,w200,w0,w1,w13],[w179,w200,w0,w1,w18],[w36,w0,w171,w2,w19],[w36,w0,w1,w2,w55],[w14,w227,w36,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_131 : LevelN true s2_T 4 s2_d_4_131 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 28 [1241012526133225439,14280335247369714934,17438165362493408847,1432039669386960740,17654530510117879029,181853964]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_132 : List (List Nat) := [[w179,w950,w0,w1,w2],[w179,w200,w0,w1,w198],[w631,w1,w229,w2,w13],[w73,w36,w1,w65,w13],[w73,w631,w1,w2,w13],[w73,w1,w65,w74,w13],[w73,w253,w1,w2,w13],[w73,w1,w18,w65,w13],[w14,w425,w0,w2,w19],[w73,w1,w2,w178,w13],[w73,w1,w2,w13,w815],[w179,w73,w1,w2,w13],[w796,w425,w0,w2,w13],[w0,w1,w18,w659,w19],[w0,w1,w332,w659,w13],[w0,w1,w332,w65,w13],[w0,w1,w2,w951,w13],[w271,w1,w2,w65,w13],[w0,w1,w2,w952,w13],[w0,w953,w1,w2,w13],[w266,w0,w1,w18,w65],[w179,w266,w0,w1,w2],[w39,w84,w0,w1,w19],[w0,w1,w2,w65,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_132 : LevelN true s2_T 4 s2_d_4_132 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 17 [16071117118877668319,16088248275474599442,1838243267217543]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_133 : List (List Nat) := [[w35,w0,w1,w65,w13],[w9,w0,w76,w1,w13],[w208,w76,w1,w65,w13],[w84,w0,w1,w2,w55],[w84,w1,w2,w638,w13],[w954,w0,w1,w2,w13],[w333,w0,w76,w2,w13],[w955,w0,w1,w2,w13],[w84,w0,w1,w2,w150],[w722,w0,w117,w2,w13],[w75,w1,w2,w178,w13],[w179,w75,w1,w2,w13],[w83,w128,w0,w2,w13],[w83,w128,w2,w13],[w83,w0,w18,w2,w19],[w83,w0,w332,w2,w13],[w179,w401,w1,w2,w13],[w128,w80,w2,w13,w81],[w771,w0,w251,w2,w13],[w128,w1,w402,w2,w13],[w253,w0,w2,w185,w13],[w9,w0,w1,w74,w13],[w956,w0,w1,w2,w13],[w0,w1,w957,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_133 : LevelN true s2_T 4 s2_d_4_133 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 29 [3310865975724378079,5980346957392433121,1193803486368325108,16078244422881461489,11143]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_134 : List (List Nat) := [[w958,w0,w1,w2,w13],[w0,w1,w959,w2,w13],[w0,w777,w18,w2,w19],[w530,w0,w794,w2,w13],[w139,w1,w18,w65,w13],[w0,w1,w18,w198,w19],[w0,w1,w332,w198,w13],[w0,w1,w960,w2,w13],[w253,w0,w1,w2,w55],[w0,w1,w960,w198,w13],[w128,w1,w199,w2,w13],[w253,w0,w2,w37,w13],[w961,w0,w1,w2,w13],[w0,w1,w18,w199,w19],[w179,w0,w1,w2,w37],[w36,w0,w1,w37,w65],[w128,w1,w199,w13],[w253,w0,w1,w2,w37],[w253,w0,w2,w37],[w961,w0,w1,w2,w37],[w38,w39,w0,w1,w19],[w253,w664,w0,w2,w13],[w38,w249,w0,w1,w2],[w0,w1,w962,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_134 : LevelN true s2_T 4 s2_d_4_134 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 23 [1047051665607002079,207069366850190832,206927329838096450,16752824948904984051,1017823]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_135 : List (List Nat) := [[w963,w0,w1,w2,w13],[w0,w633,w1,w56,w13],[w39,w0,w633,w1,w13],[w0,w633,w80,w2,w13],[w0,w964,w1,w2,w13],[w606,w1,w2,w65,w13],[w14,w0,w1,w56,w19],[w0,w1,w332,w56,w13],[w796,w0,w1,w56,w13],[w0,w1,w2,w965,w13],[w606,w1,w2,w65,w150],[w605,w0,w56,w13,w19],[w128,w0,w1,w56,w13],[w0,w1,w226,w65,w150],[w0,w1,w2,w966,w150],[w0,w1,w2,w967,w13],[w608,w1,w2,w65,w13],[w39,w0,w1,w18,w19],[w39,w0,w1,w13,w793],[w179,w0,w1,w393,w2],[w39,w0,w607,w13,w19],[w608,w1,w393,w2,w65],[w825,w39,w0,w1,w19],[w889,w0,w1,w393,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_135 : LevelN true s2_T 4 s2_d_4_135 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 20 [16102085546435503988,5295662250344707107,16108286792072421171,1303]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_136 : List (List Nat) := [[w39,w128,w0,w1,w13],[w9,w36,w0,w1,w13],[w36,w0,w1,w198,w13],[w14,w227,w200,w0,w1],[w439,w36,w0,w2,w13],[w0,w968,w1,w2,w13],[w36,w0,w359,w2,w13],[w969,w0,w1,w2,w13],[w36,w0,w1,w56,w13],[w0,w1,w18,w250,w19],[w0,w1,w332,w250,w13],[w0,w1,w2,w244,w13],[w247,w88,w0,w1,w65],[w432,w0,w1,w18,w65],[w179,w432,w0,w1,w2],[w16,w0,w251,w18,w65],[w16,w0,w251,w2,w178],[w179,w16,w0,w251,w2],[w970,w0,w1,w2,w13],[w970,w0,w251,w2,w13],[w970,w0,w2,w13],[w128,w1,w691,w2,w13],[w9,w0,w251,w1,w13],[w128,w1,w2,w638,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_136 : LevelN true s2_T 4 s2_d_4_136 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 32 [9076196322240859223,2584824422254580281,7601506769461411320,8637671685656097247,16090280588043501042,4465921423629480769,162914226]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_137 : List (List Nat) := [[w971,w0,w1,w2,w13],[w333,w0,w251,w2,w13],[w170,w128,w0,w2,w13],[w0,w972,w1,w2,w13],[w128,w0,w358,w2,w13],[w128,w334,w1,w2,w13],[w0,w80,w2,w250,w13],[w432,w1,w229,w2,w13],[w16,w251,w229,w2,w13],[w0,w1,w18,w2,w51],[w247,w88,w0,w1,w2],[w14,w432,w0,w1,w2],[w16,w0,w2,w424,w13],[w128,w1,w2,w217,w13],[w16,w0,w251,w18,w2],[w14,w16,w0,w251,w2],[w128,w1,w2,w508,w13],[w973,w0,w1,w2,w13],[w170,w0,w251,w2,w13],[w128,w0,w414,w2,w13],[w0,w410,w1,w2,w13],[w208,w251,w1,w2,w13],[w128,w207,w1,w2,w13],[w9,w0,w1,w647,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_137 : LevelN true s2_T 4 s2_d_4_137 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 22 [10943489742913531938,6304465339433975291,16075490215589306176,18232505516475482897,51581]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_138 : List (List Nat) := [[w695,w0,w1,w65,w13],[w974,w0,w1,w2,w13],[w0,w1,w975,w2,w13],[w0,w1,w18,w194,w19],[w0,w1,w332,w194,w13],[w253,w0,w1,w2,w327],[w253,w0,w2,w203,w13],[w0,w1,w18,w195,w19],[w179,w0,w1,w2,w203],[w253,w0,w1,w2,w203],[w253,w0,w2,w203],[w253,w970,w0,w2,w13],[w0,w1,w322,w2,w19],[w593,w249,w0,w1,w2],[w14,w0,w1,w252,w19],[w0,w1,w332,w252,w13],[w14,w426,w0,w1,w19],[w179,w0,w1,w945,w2],[w253,w16,w0,w18,w65],[w253,w16,w0,w2,w178],[w179,w253,w16,w0,w2],[w9,w253,w0,w1,w13],[w14,w227,w620,w0,w1],[w439,w253,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_138 : LevelN true s2_T 4 s2_d_4_138 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 26 [17791890331032027660,18273320065278619531,4701178860907456893,2392501207814763215,14921338113990020110,34]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_139 : List (List Nat) := [[w253,w0,w359,w2,w13],[w253,w0,w795,w2,w13],[w14,w0,w1,w252,w13],[w426,w0,w1,w13,w22],[w253,w16,w0,w18,w2],[w14,w253,w16,w0,w2],[w257,w620,w1,w2,w13],[w0,w976,w1,w2,w13],[w253,w0,w414,w2,w13],[w253,w0,w171,w2,w13],[w977,w0,w1,w2,w13],[w9,w0,w1,w2,w19],[w9,w0,w1,w13,w19],[w9,w0,w1,w18,w19],[w9,w0,w1,w65,w19],[w9,w0,w1,w19],[w0,w1,w18,w65,w19],[w0,w1,w242,w65,w13],[w978,w0,w1,w2,w13],[w978,w0,w1,w2,w178],[w978,w0,w1,w2,w19],[w0,w345,w2,w182,w19],[w0,w345,w2,w183,w19],[w21,w88,w433,w1,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_139 : LevelN true s2_T 4 s2_d_4_139 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 26 [2157542938781756918,17663644688587214626,16096179473583383357,12695077868604880657,16636047406169649247,5704510351530401269,15]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_140 : List (List Nat) := [[w0,w345,w18,w2,w19],[w14,w0,w345,w2,w19],[w138,w1,w272,w65,w13],[w138,w1,w226,w65,w13],[w21,w88,w138,w1,w65],[w111,w0,w348,w2,w13],[w111,w0,w2,w13,w19],[w16,w138,w2,w65,w13],[w138,w1,w18,w65,w13],[w14,w0,w348,w2,w19],[w430,w0,w1,w2,w13],[w0,w1,w226,w65,w22],[w14,w0,w1,w183,w19],[w16,w0,w1,w226,w65],[w430,w0,w1,w226,w13],[w430,w0,w1,w65,w13],[w14,w0,w1,w248,w19],[w16,w0,w1,w2,w622],[w16,w0,w2,w622,w13],[w0,w1,w2,w622,w22],[w14,w0,w1,w248,w13],[w21,w9,w0,w1,w13],[w21,w249,w0,w1,w65],[w14,w9,w0,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_140 : LevelN true s2_T 4 s2_d_4_140 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 30 [15483175948687484895,8304063493962790140,3737850517832216052,4466499765403513928,18316666474991968083,16137274826424265341,2157263664933894451,4]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_141 : List (List Nat) := [[w21,w88,w207,w1,w65],[w21,w88,w208,w1,w65],[w21,w88,w0,w1,w198],[w979,w0,w1,w2,w13],[w16,w0,w1,w18,w337],[w0,w1,w18,w2,w980],[w16,w0,w338,w1,w18],[w0,w423,w1,w18,w2],[w14,w0,w423,w1,w2],[w9,w16,w0,w1,w2],[w9,w16,w0,w1,w13],[w179,w16,w0,w1,w18],[w16,w0,w18,w65,w259],[w257,w113,w1,w18,w19],[w9,w16,w0,w1,w18],[w9,w16,w0,w1,w65],[w9,w16,w0,w1],[w16,w0,w1,w2,w339],[w14,w227,w113,w0,w1],[w16,w0,w359,w2,w13],[w179,w404,w0,w1,w2],[w16,w404,w0,w1,w2],[w179,w16,w0,w1,w198],[w87,w1,w2,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_141 : LevelN true s2_T 4 s2_d_4_141 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 36 [18101057113244018655,12096524550257240189,85004355800935931,4466910985453434063,3737725104757661444,12843687875210542590,17457041858649732063,17384421751939780428,16082686304719957789,16081442635355386898,1163787458]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_142 : List (List Nat) := [[w14,w257,w0,w1,w19],[w14,w249,w0,w1,w18],[w9,w0,w1,w18,w13],[w9,w0,w1,w13,w22],[w14,w249,w0,w1,w2],[w170,w0,w18,w2,w19],[w465,w0,w1,w2,w19],[w0,w358,w18,w2,w19],[w208,w1,w18,w65,w13],[w0,w1,w18,w2,w55],[w14,w227,w0,w1,w18],[w0,w258,w1,w18,w19],[w202,w1,w18,w2,w13],[w333,w0,w18,w2,w13],[w981,w0,w1,w2,w13],[w0,w281,w18,w2,w19],[w363,w1,w18,w65,w13],[w392,w0,w1,w18,w13],[w9,w0,w816,w1,w13],[w9,w0,w1,w259,w13],[w0,w982,w18,w2,w19],[w87,w1,w18,w65,w13],[w257,w249,w0,w1,w2],[w0,w964,w1,w18,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_142 : LevelN true s2_T 4 s2_d_4_142 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 33 [16097887564826341839,16088051883221840567,7223197348419927361,4890720345528983308,14979884947800546550,17527435073964178929,17777923638116762591,16137556348108758637,3338307]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_143 : List (List Nat) := [[w9,w592,w0,w1,w13],[w0,w281,w18,w65,w13],[w363,w1,w18,w2,w19],[w866,w0,w1,w18,w2],[w9,w825,w0,w1,w13],[w9,w0,w1,w508,w13],[w257,w983,w1,w65,w13],[w257,w9,w0,w1,w13],[w257,w0,w1,w13,w815],[w179,w257,w0,w1,w13],[w9,w983,w0,w1,w13],[w9,w0,w1,w178,w13],[w9,w0,w1,w13,w815],[w796,w249,w0,w1,w2],[w9,w0,w258,w1,w13],[w576,w9,w0,w1,w13],[w260,w9,w0,w1,w13],[w9,w0,w1,w340,w13],[w261,w9,w0,w1,w13],[w9,w0,w341,w1,w13],[w621,w249,w0,w1,w2],[w202,w1,w18,w2,w19],[w333,w0,w18,w65,w13],[w981,w0,w1,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_143 : LevelN true s2_T 4 s2_d_4_143 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 47 [16083190687907200496,7277081285573343555,7273533931339183695,4890754097096815567,4467183136383712763,4890896267204616164,368714987538103800,17452538520746935263,4890771697380037917,2683581482519309814,17494196591009149919,14250583263648099197,0]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_144 : List (List Nat) := [[w170,w0,w1,w18,w2],[w981,w0,w1,w18,w13],[w981,w0,w1,w13],[w796,w227,w0,w1,w18],[w0,w429,w2,w13,w19],[w912,w0,w414,w2,w13],[w0,w79,w2,w13,w19],[w450,w1,w2,w65,w13],[w984,w0,w1,w2,w13],[w985,w0,w1,w2,w13],[w170,w0,w1,w2,w178],[w179,w170,w0,w1,w2],[w986,w0,w1,w2,w13],[w439,w0,w1,w2,w22],[w986,w0,w1,w2,w178],[w41,w0,w1,w13,w22],[w451,w1,w2,w65,w13],[w14,w0,w1,w56,w13],[w0,w262,w1,w2,w13],[w0,w258,w1,w332,w13],[w179,w0,w1,w296,w2],[w380,w1,w2,w65,w13],[w987,w0,w1,w2,w13],[w431,w1,w2,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_144 : LevelN true s2_T 4 s2_d_4_144 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 20 [2158322493511563551,9015628648252713777,17304270070160948783,17330535214167833725,203677497]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_145 : List (List Nat) := [[w0,w85,w2,w13,w19],[w905,w0,w171,w2,w13],[w14,w264,w0,w1,w13],[w179,w981,w0,w1,w2],[w14,w41,w0,w1,w13],[w0,w258,w1,w2,w55],[w208,w702,w1,w65,w13],[w285,w0,w1,w2,w55],[w14,w0,w440,w2,w19],[w14,w411,w0,w2,w19],[w208,w207,w1,w65,w13],[w0,w207,w1,w198,w13],[w14,w412,w0,w2,w19],[w208,w0,w1,w13,w815],[w14,w905,w0,w1,w2],[w14,w0,w85,w2,w19],[w14,w905,w0,w171,w2],[w905,w0,w1,w2,w19],[w179,w208,w0,w1,w13],[w14,w170,w0,w1,w2],[w671,w0,w1,w2,w55],[w673,w0,w1,w198,w13],[w14,w227,w0,w1,w332],[w14,w264,w0,w1,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_145 : LevelN true s2_T 4 s2_d_4_145 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 34 [9074970922892272607,3311926796091258428,9940699186489319258,3312641423689864159,16107679254056939501,17926065895190559143,5899465891665751896,4]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_146 : List (List Nat) := [[w14,w988,w0,w1,w2],[w179,w981,w0,w1,w65],[w14,w41,w0,w1,w19],[w202,w1,w332,w2,w13],[w333,w0,w2,w178,w13],[w989,w0,w1,w2,w13],[w333,w0,w1,w2,w178],[w333,w0,w2,w178],[w989,w0,w1,w2,w178],[w989,w0,w1,w2],[w0,w990,w1,w332,w13],[w179,w333,w0,w1,w2],[w179,w333,w0,w2],[w170,w202,w0,w2,w13],[w170,w202,w2,w13],[w333,w0,w359,w2,w13],[w179,w989,w0,w1,w2],[w179,w0,w1,w991,w2],[w0,w258,w1,w198,w13],[w0,w334,w1,w2,w55],[w41,w0,w1,w2,w55],[w0,w990,w1,w2,w150],[w992,w0,w358,w2,w13],[w992,w0,w1,w2,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_146 : LevelN true s2_T 4 s2_d_4_146 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 14 [6994694293980836559,26104598302]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_147 : List (List Nat) := [[w606,w0,w1,w2,w150],[w605,w0,w1,w56,w13],[w21,w88,w0,w794,w2],[w0,w345,w2,w13,w140],[w0,w1,w226,w141,w13],[w21,w88,w0,w1,w141],[w0,w433,w1,w141,w13],[w0,w345,w2,w140],[w0,w1,w143,w272,w13],[w21,w88,w0,w1,w143],[w0,w433,w1,w143,w13],[w993,w0,w1,w2,w13],[w993,w433,w1,w2,w13],[w993,w1,w2,w13],[w0,w1,w994,w2,w13],[w0,w1,w995,w2,w13],[w21,w996,w0,w1,w2],[w504,w249,w0,w1,w2],[w271,w433,w1,w2,w13],[w997,w0,w1,w2,w13],[w349,w433,w1,w2,w13],[w213,w0,w1,w272,w13],[w0,w998,w1,w2,w13],[w0,w433,w1,w2,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_147 : LevelN true s2_T 4 s2_d_4_147 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 20 [9076398659565602033,5616884838628319084,13249427917127540571,148494]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_148 : List (List Nat) := [[w53,w0,w345,w2,w13],[w441,w0,w1,w2,w183],[w0,w433,w1,w2,w150],[w0,w433,w1,w226,w22],[w21,w219,w0,w345,w22],[w21,w213,w0,w1,w22],[w21,w999,w0,w1,w22],[w397,w0,w433,w1,w2],[w397,w0,w433,w2,w13],[w21,w433,w131,w2,w13],[w21,w0,w897,w2,w13],[w9,w0,w1,w345,w13],[w21,w0,w735,w2,w13],[w738,w433,w1,w2,w13],[w21,w0,w345,w2,w22],[w21,w88,w0,w345,w2],[w0,w433,w80,w2,w13],[w186,w0,w345,w2,w13],[w0,w433,w1,w198,w13],[w0,w433,w1,w199,w13],[w728,w433,w1,w2,w13],[w0,w345,w2,w13,w55],[w0,w345,w2,w55],[w213,w0,w1,w74,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_148 : LevelN true s2_T 4 s2_d_4_148 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 16 [9740714006887879647,16106893165870397215,17311557889155061703,153140282173]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_149 : List (List Nat) := [[w213,w0,w1,w13,w22],[w441,w200,w0,w1,w2],[w441,w88,w0,w1,w2],[w73,w433,w1,w2,w13],[w1000,w0,w1,w2,w13],[w75,w433,w1,w2,w13],[w1001,w0,w1,w2,w13],[w0,w433,w1,w2,w37],[w268,w0,w345,w2,w13],[w1002,w0,w1,w2,w13],[w39,w0,w1,w345,w13],[w370,w433,w1,w2,w13],[w257,w433,w1,w2,w13],[w0,w1003,w1,w2,w13],[w285,w433,w1,w2,w13],[w1004,w0,w1,w2,w13],[w208,w433,w1,w2,w13],[w75,w348,w1,w2,w13],[w75,w348,w2,w13],[w75,w1,w2,w13,w182],[w75,w1,w2,w183,w13],[w21,w88,w0,w117,w2],[w138,w1,w2,w1005,w13],[w138,w993,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_149 : LevelN true s2_T 4 s2_d_4_149 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 13 [17997755224018211807,18360605773]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_150 : List (List Nat) := [[w21,w1006,w0,w1,w2],[w645,w249,w0,w1,w2],[w138,w270,w1,w2,w13],[w208,w348,w1,w2,w13],[w69,w0,w1,w2,w182],[w344,w0,w348,w2,w13],[w138,w0,w414,w2,w13],[w138,w0,w1,w2,w55],[w0,w1,w226,w1007,w13],[w138,w1,w2,w651,w13],[w138,w0,w1,w2,w150],[w21,w88,w0,w1,w1007],[w1008,w219,w0,w1,w22],[w21,w88,w347,w0,w1],[w21,w219,w138,w1,w22],[w397,w138,w0,w1,w2],[w397,w138,w0,w2,w13],[w21,w0,w105,w2,w13],[w21,w138,w131,w2,w13],[w9,w0,w348,w1,w13],[w73,w1,w2,w13,w442],[w73,w69,w1,w2,w13],[w73,w348,w2,w74,w13],[w0,w1,w18,w2,w442]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_150 : LevelN true s2_T 4 s2_d_4_150 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 24 [4946427922888999727,9077131353694008399,15483131624883937036,3314107124844818942,3737747163880611634,2893934598]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_151 : List (List Nat) := [[w1008,w88,w0,w1,w2],[w14,w69,w0,w1,w2],[w138,w0,w1,w56,w13],[w39,w138,w0,w1,w13],[w21,w113,w348,w2,w13],[w21,w0,w348,w2,w22],[w21,w88,w0,w348,w2],[w540,w0,w348,w2,w13],[w186,w0,w348,w2,w13],[w138,w1,w2,w198,w13],[w138,w1,w198,w13],[w0,w1,w1009,w2,w13],[w138,w1,w229,w2,w13],[w308,w0,w1,w2,w13],[w83,w0,w348,w2,w13],[w0,w1010,w1,w2,w13],[w138,w0,w1,w2,w37],[w138,w267,w1,w2,w13],[w39,w0,w348,w1,w13],[w138,w131,w1,w2,w13],[w16,w0,w105,w2,w13],[w138,w0,w105,w2,w13],[w16,w898,w0,w2,w13],[w16,w138,w131,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_151 : LevelN true s2_T 4 s2_d_4_151 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 24 [14402361036138792927,6520647471679876603,17439104690680528368,205802760248349]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_152 : List (List Nat) := [[w138,w0,w131,w2,w13],[w138,w131,w2,w13],[w16,w370,w138,w2,w13],[w138,w1,w2,w508,w13],[w444,w0,w1,w2,w13],[w170,w138,w0,w2,w13],[w0,w1011,w1,w2,w13],[w138,w258,w1,w2,w13],[w138,w0,w358,w2,w13],[w138,w207,w1,w2,w13],[w0,w270,w1,w272,w13],[w0,w270,w1,w226,w13],[w0,w437,w2,w13,w182],[w0,w437,w2,w182],[w0,w437,w2,w183],[w21,w88,w270,w1,w2],[w271,w1,w2,w272,w13],[w21,w88,w271,w1,w2],[w21,w0,w85,w2,w13],[w21,w88,w0,w171,w2],[w0,w1,w1012,w2,w13],[w0,w1,w1012,w272,w13],[w0,w1,w1012,w13],[w21,w1013,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_152 : LevelN true s2_T 4 s2_d_4_152 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 23 [203053267741965135,2755638655659097585,2053068996972080626,3409990037539683827,3]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_153 : List (List Nat) := [[w271,w270,w1,w2,w13],[w21,w0,w437,w2,w13],[w84,w270,w1,w2,w13],[w16,w270,w1,w2,w13],[w0,w437,w2,w13,w81],[w14,w0,w437,w2,w13],[w208,w438,w1,w2,w13],[w208,w438,w2,w13],[w36,w0,w438,w2,w13],[w271,w1,w2,w74,w13],[w16,w271,w1,w2,w13],[w14,w0,w438,w2,w13],[w621,w219,w0,w1,w22],[w0,w1014,w1,w2,w13],[w621,w0,w80,w2,w13],[w1015,w0,w1,w2,w13],[w621,w0,w1,w56,w13],[w0,w1,w2,w1016,w13],[w621,w75,w1,w2,w13],[w621,w401,w1,w2,w13],[w576,w1017,w0,w1,w13],[w16,w905,w0,w1,w2],[w621,w0,w1,w2,w154],[w621,w170,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_153 : LevelN true s2_T 4 s2_d_4_153 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 33 [8502816733244122079,3737817738600699871,7196507014355087400,16079635035555062084,1565193992076071]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_154 : List (List Nat) := [[w1018,w0,w1,w2,w13],[w14,w1018,w0,w1,w13],[w1018,w0,w1,w13],[w621,w0,w1,w296,w2],[w0,w1019,w1,w272,w13],[w0,w1,w2,w272,w150],[w0,w1,w226,w272,w22],[w21,w349,w0,w1,w22],[w397,w0,w1,w2,w272],[w21,w0,w1,w272,w154],[w21,w0,w1,w2,w899],[w397,w0,w2,w272,w13],[w9,w0,w1,w13,w182],[w16,w0,w1020,w1,w2],[w917,w0,w1,w272,w13],[w36,w0,w446,w2,w13],[w349,w0,w1,w13,w22],[w14,w349,w0,w1,w13],[w344,w0,w76,w2,w13],[w0,w80,w2,w272,w13],[w266,w0,w1,w2,w182],[w1021,w0,w1,w2,w13],[w83,w0,w2,w272,w13],[w0,w1,w1022,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_154 : LevelN true s2_T 4 s2_d_4_154 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 12 [3311960878297913311,15555401182305218370,56151229939]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_155 : List (List Nat) := [[w0,w1,w199,w272,w13],[w0,w1,w1023,w2,w13],[w39,w0,w1,w272,w13],[w0,w80,w2,w13,w182],[w73,w1,w2,w272,w13],[w1024,w0,w1,w2,w13],[w0,w1,w229,w272,w13],[w0,w80,w2,w182],[w1024,w0,w1,w272,w13],[w0,w187,w1,w272,w13],[w39,w0,w1,w13,w182],[w0,w280,w1,w2,w182],[w0,w1025,w1,w2,w13],[w170,w0,w1,w2,w182],[w0,w1,w1026,w2,w13],[w0,w258,w1,w272,w13],[w0,w1,w1026,w2,w182],[w21,w0,w429,w2,w13],[w21,w88,w0,w414,w2],[w0,w1019,w1,w226,w13],[w0,w1,w226,w2,w55],[w0,w1,w226,w55],[w646,w14,w0,w1,w183],[w0,w1,w226,w1012,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_155 : LevelN true s2_T 4 s2_d_4_155 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 15 [6043766860984217936,17574980147308614842,21820]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_156 : List (List Nat) := [[w646,w9,w0,w1,w13],[w172,w1027,w1,w2,w13],[w0,w1019,w1,w2,w55],[w1028,w0,w1,w2,w55],[w646,w39,w0,w1,w13],[w1029,w0,w1,w2,w13],[w646,w1,w229,w2,w13],[w1030,w0,w1,w2,w13],[w646,w0,w1,w393,w2],[w21,w286,w0,w1,w22],[w397,w0,w1,w226,w2],[w21,w0,w1,w2,w376],[w21,w0,w1,w226,w154],[w397,w0,w226,w2,w13],[w21,w1013,w0,w1,w226],[w0,w1,w2,w651,w150],[w53,w0,w1,w56,w13],[w53,w0,w1,w2,w22],[w14,w286,w0,w1,w13],[w16,w113,w0,w1,w226],[w0,w80,w226,w2,w13],[w0,w1,w226,w659,w13],[w83,w0,w226,w2,w13],[w1031,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_156 : LevelN true s2_T 4 s2_d_4_156 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 18 [3312609767901369335,7196721375624683399,6278738118]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_157 : List (List Nat) := [[w0,w1,w1032,w2,w13],[w0,w1,w226,w198,w13],[w0,w1,w2,w447,w13],[w0,w1,w226,w56,w13],[w36,w0,w1,w183,w22],[w75,w1,w226,w2,w13],[w83,w0,w2,w183,w13],[w576,w0,w1,w183,w13],[w0,w1,w226,w2,w37],[w257,w0,w1,w56,w13],[w0,w1,w229,w226,w13],[w0,w80,w2,w183],[w38,w0,w1,w183,w22],[w38,w14,w0,w1,w183],[w0,w187,w1,w226,w13],[w0,w1,w226,w1033,w13],[w38,w0,w1,w183,w56],[w0,w1,w2,w376,w13],[w0,w1,w226,w154,w13],[w14,w16,w0,w1,w226],[w16,w0,w1,w2,w376],[w0,w1,w226,w2,w376],[w0,w1,w2,w376],[w16,w0,w900,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_157 : LevelN true s2_T 4 s2_d_4_157 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 32 [10313533365420552784,17550500230535671283,17858707074695858477,1469736425600835388,10032623805151]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_158 : List (List Nat) := [[w16,w0,w1,w226,w154],[w0,w1,w226,w2,w154],[w0,w1,w226,w154],[w16,w0,w166,w1,w226],[w170,w0,w1,w226,w2],[w14,w0,w1,w183,w22],[w0,w258,w1,w183,w13],[w1018,w0,w1,w13,w22],[w170,w0,w1,w2,w183],[w1018,w0,w1,w2,w183],[w0,w258,w1,w226,w13],[w21,w379,w0,w1,w22],[w379,w16,w0,w1,w2],[w379,w0,w1,w2,w22],[w379,w0,w1,w22],[w14,w379,w0,w1,w13],[w21,w219,w0,w1,w154],[w21,w112,w0,w2,w13],[w21,w0,w1,w56,w22],[w21,w219,w172,w1,w22],[w21,w219,w170,w0,w22],[w16,w806,w0,w2,w13],[w21,w0,w964,w1,w2],[w0,w280,w964,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_158 : LevelN true s2_T 4 s2_d_4_158 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [18186625694069273311,7275010906297802726,4467077411368428511,576007615373244006,18254179825918440159,16102934918725582087,3799]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_159 : List (List Nat) := [[w21,w389,w0,w1,w2],[w21,w113,w131,w2,w13],[w21,w249,w113,w0,w1],[w14,w9,w16,w0,w1],[w21,w88,w24,w0,w1],[w21,w113,w24,w0,w1],[w73,w797,w1,w2,w13],[w21,w200,w0,w80,w2],[w21,w0,w80,w2,w81],[w21,w0,w80,w2,w22],[w21,w88,w0,w80,w2],[w21,w88,w0,w1,w659],[w21,w88,w1034,w0,w1],[w21,w84,w0,w1,w56],[w21,w82,w0,w1,w2],[w21,w170,w84,w0,w2],[w83,w616,w0,w2,w13],[w0,w1,w1035,w2,w13],[w1036,w0,w1,w2,w13],[w767,w187,w1,w2,w13],[w21,w88,w0,w777,w2],[w0,w1,w1037,w2,w13],[w0,w1,w1037,w198,w13],[w21,w200,w0,w1,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_159 : LevelN true s2_T 4 s2_d_4_159 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 23 [17668430499241485279,17479365122783666989,9835290621262174013,17470552670417291231,5821041030297786653,11621630426608]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_160 : List (List Nat) := [[w21,w16,w0,w1,w198],[w0,w1,w1038,w2,w13],[w21,w88,w0,w1,w199],[w0,w1,w199,w1038,w13],[w21,w16,w0,w1,w199],[w38,w21,w0,w1,w56],[w631,w0,w1,w2,w150],[w631,w0,w1,w393,w2],[w21,w605,w0,w2,w13],[w21,w88,w0,w1,w56],[w0,w1,w2,w447,w150],[w21,w0,w814,w56,w13],[w21,w605,w0,w56,w13],[w21,w16,w0,w1,w56],[w621,w219,w0,w1,w150],[w21,w0,w607,w2,w13],[w21,w39,w0,w1,w22],[w39,w888,w0,w1,w13],[w21,w39,w0,w607,w13],[w21,w1039,w39,w0,w13],[w21,w16,w39,w0,w1],[w0,w1,w1040,w2,w13],[w0,w1040,w80,w2,w13],[w21,w229,w2,w74,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_160 : LevelN true s2_T 4 s2_d_4_160 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 26 [14568581328641172191,17569452069002624498,16130255555187832327,17534551788856669219,8349505749935778349,7]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_161 : List (List Nat) := [[w21,w16,w229,w2,w13],[w21,w1,w229,w2,w22],[w21,w88,w1,w229,w2],[w1041,w0,w1,w2,w13],[w73,w1041,w1,w2,w13],[w21,w73,w16,w2,w13],[w21,w73,w1,w2,w22],[w21,w88,w73,w1,w2],[w266,w866,w0,w1,w2],[w21,w401,w76,w2,w13],[w21,w35,w0,w2,w13],[w21,w88,w0,w76,w74],[w21,w906,w0,w1,w2],[w21,w0,w1,w1042,w2],[w75,w1,w2,w913,w13],[w83,w0,w2,w835,w13],[w21,w1043,w0,w1,w2],[w75,w847,w1,w2,w13],[w21,w75,w1,w2,w535],[w21,w1043,w75,w1,w2],[w21,w16,w75,w2,w13],[w21,w75,w1,w2,w22],[w21,w88,w75,w1,w2],[w21,w0,w1044,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_161 : LevelN true s2_T 4 s2_d_4_161 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 29 [4464078222862033631,17782320136513777783,16097903530364331837,4465164961328265587,149121461975768967,9790562923359925215,0]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_162 : List (List Nat) := [[w21,w36,w401,w2,w13],[w83,w308,w0,w2,w13],[w21,w532,w401,w2,w13],[w21,w401,w1,w2,w1045],[w21,w401,w1044,w1,w2],[w21,w16,w401,w2,w13],[w21,w401,w1,w2,w22],[w21,w88,w401,w1,w2],[w21,w0,w393,w2,w74],[w21,w192,w1,w2,w13],[w21,w193,w1,w2,w13],[w21,w928,w0,w1,w2],[w0,w1046,w1,w2,w13],[w1047,w0,w1,w2,w13],[w0,w1,w199,w1048,w13],[w38,w219,w39,w1,w13],[w38,w14,w219,w200,w1],[w38,w219,w356,w1,w13],[w38,w219,w258,w1,w13],[w834,w0,w1,w2,w150],[w21,w88,w0,w1,w154],[w872,w219,w0,w1,w13],[w397,w0,w131,w1,w2],[w397,w370,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_162 : LevelN true s2_T 4 s2_d_4_162 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 23 [14042059931670770655,9075271385194380786,16106910698021187842,16091711078527875955,7484729022453446802,46]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_163 : List (List Nat) := [[w397,w0,w1,w2,w154],[w397,w0,w166,w1,w2],[w891,w16,w0,w1,w2],[w0,w1,w2,w376,w154],[w21,w844,w0,w2,w13],[w397,w0,w131,w2,w13],[w397,w370,w0,w2,w13],[w397,w0,w2,w154,w13],[w397,w0,w166,w2,w13],[w852,w16,w0,w2,w13],[w0,w105,w131,w2,w13],[w21,w0,w982,w2,w13],[w21,w465,w0,w1,w2],[w0,w1049,w1,w2,w13],[w21,w0,w1050,w2,w13],[w355,w0,w1,w2,w13],[w21,w88,w356,w0,w1],[w170,w893,w0,w2,w13],[w21,w0,w79,w2,w13],[w21,w88,w170,w0,w2],[w14,w9,w0,w1,w22],[w21,w208,w0,w1,w22],[w172,w0,w1,w2,w150],[w170,w0,w1,w56,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_163 : LevelN true s2_T 4 s2_d_4_163 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [6973506458830663492,3311960880818549248,9078907062988961203,17420818320111635483,4050557]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_164 : List (List Nat) := [[w172,w0,w1,w56,w13],[w21,w0,w1050,w2,w22],[w21,w1051,w0,w2,w22],[w21,w170,w172,w0,w2],[w21,w170,w0,w414,w2],[w21,w0,w429,w2,w22],[w21,w893,w0,w1,w2],[w170,w893,w0,w2,w22],[w21,w0,w79,w2,w22],[w1052,w0,w1,w2,w13],[w0,w1053,w1,w2,w13],[w21,w0,w440,w2,w13],[w894,w207,w1,w2,w13],[w21,w412,w0,w2,w13],[w21,w0,w434,w2,w13],[w826,w9,w0,w1,w13],[w9,w285,w0,w1,w13],[w621,w9,w0,w1,w13],[w9,w0,w1,w358,w13],[w796,w9,w0,w1,w13],[w9,w0,w171,w1,w13],[w14,w430,w0,w1,w13],[w21,w88,w0,w437,w2],[w21,w88,w0,w438,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_164 : LevelN true s2_T 4 s2_d_4_164 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 29 [15770159933642604017,16071893390621818367,16137591475795787318,10609915791605038963,17522926174349750367,17350737547368604639,62625973494842173]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_165 : List (List Nat) := [[w14,w1054,w0,w1,w13],[w21,w88,w0,w434,w2],[w21,w88,w1055,w0,w2],[w826,w219,w258,w1,w13],[w21,w88,w192,w1,w2],[w21,w88,w193,w1,w2],[w0,w131,w80,w2,w13],[w131,w80,w2,w13],[w0,w80,w2,w154,w13],[w0,w166,w80,w2,w13],[w14,w16,w0,w80,w2],[w0,w1056,w417,w2,w13],[w1057,w0,w1,w2,w13],[w1057,w131,w1,w2,w13],[w1057,w1,w2,w13],[w0,w1058,w1,w2,w13],[w0,w1,w1059,w2,w13],[w765,w16,w0,w1,w2],[w591,w8,w0,w1,w2],[w1060,w0,w1,w2,w13],[w0,w131,w2,w259,w13],[w39,w0,w1,w417,w13],[w191,w131,w1,w2,w13],[w0,w453,w1,w154,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_165 : LevelN true s2_T 4 s2_d_4_165 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 24 [3737790251066187532,17418654480641981947,2369305848663821181,146435601026]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_166 : List (List Nat) := [[w0,w131,w1,w2,w37],[w0,w131,w296,w2,w13],[w193,w131,w1,w2,w13],[w0,w1061,w1,w2,w13],[w369,w131,w1,w2,w13],[w72,w0,w280,w1,w2],[w16,w113,w0,w417,w18],[w14,w16,w0,w453,w1],[w72,w88,w113,w0,w1],[w1062,w113,w0,w1,w18],[w8,w0,w131,w1,w2],[w16,w0,w417,w18,w2],[w14,w16,w0,w417,w2],[w665,w131,w1,w2,w13],[w266,w0,w417,w2,w13],[w83,w84,w131,w2,w13],[w0,w131,w1,w198,w13],[w0,w131,w1,w199,w13],[w39,w131,w1,w2,w13],[w39,w131,w1,w13],[w83,w0,w453,w2,w13],[w72,w401,w1,w2,w13],[w0,w453,w1,w13,w22],[w72,w88,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_166 : LevelN true s2_T 4 s2_d_4_166 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 32 [17439027876483571503,17500894134901399459,11902438301863587318,9502460171302396639,2269235885709360626,16308962481401225951,52492832457303921]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_167 : List (List Nat) := [[w14,w1062,w0,w1,w2],[w73,w131,w1,w2,w13],[w75,w131,w1,w2,w13],[w0,w1063,w1,w2,w13],[w139,w131,w1,w2,w13],[w0,w131,w1,w2,w55],[w1064,w0,w1,w2,w13],[w0,w131,w1,w2,w150],[w454,w0,w1,w2,w13],[w257,w1,w417,w2,w13],[w172,w131,w1,w2,w13],[w285,w131,w1,w2,w13],[w285,w1,w417,w2,w13],[w208,w131,w1,w2,w13],[w0,w1065,w1,w2,w13],[w14,w16,w0,w407,w2],[w0,w280,w1,w2,w275],[w14,w16,w0,w1,w189],[w370,w0,w1,w189,w13],[w370,w1,w190,w2,w13],[w0,w1,w190,w154,w13],[w14,w16,w0,w1,w190],[w370,w0,w1,w190,w13],[w370,w1,w190,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_167 : LevelN true s2_T 4 s2_d_4_167 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 18 [4463104958097884127,7923297865805848376,16102887507475951717,1923]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_168 : List (List Nat) := [[w370,w1057,w1,w2,w13],[w255,w16,w0,w1,w2],[w532,w24,w0,w1,w13],[w370,w0,w1,w393,w2],[w457,w0,w1,w154,w13],[w33,w418,w0,w2,w13],[w370,w0,w1,w18,w154],[w370,w0,w1,w2,w37],[w370,w192,w1,w2,w13],[w0,w280,w1,w2,w295],[w370,w1,w371,w2,w13],[w16,w0,w1,w18,w361],[w16,w457,w0,w1,w18],[w16,w113,w370,w1,w18],[w8,w370,w0,w1,w2],[w84,w0,w1,w2,w295],[w0,w1,w18,w2,w295],[w38,w1066,w0,w1,w2],[w14,w1066,w0,w1,w2],[w370,w0,w117,w2,w13],[w16,w0,w758,w2,w13],[w370,w1,w756,w2,w13],[w16,w418,w0,w18,w2],[w14,w16,w418,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_168 : LevelN true s2_T 4 s2_d_4_168 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 22 [7385338479885164024,7247100526640625631,3313333070222361567,5971681451165605705,16347907759142743548,9]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_169 : List (List Nat) := [[w266,w418,w0,w2,w13],[w370,w0,w1,w56,w13],[w370,w39,w0,w1,w13],[w370,w1,w1067,w2,w13],[w370,w39,w1,w2,w13],[w370,w39,w1,w13],[w370,w1,w229,w2,w13],[w1068,w0,w1,w2,w13],[w83,w418,w0,w2,w13],[w1069,w0,w1,w2,w13],[w370,w187,w1,w2,w13],[w370,w0,w1,w2,w55],[w0,w1070,w1,w2,w13],[w370,w0,w1,w2,w150],[w0,w1,w2,w1071,w13],[w170,w418,w0,w2,w13],[w370,w258,w1,w2,w13],[w1072,w0,w1,w2,w13],[w370,w207,w1,w2,w13],[w1073,w0,w1,w154,w13],[w1073,w0,w166,w1,w13],[w16,w452,w0,w2,w13],[w14,w16,w0,w2,w259],[w39,w0,w1,w13,w279]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_169 : LevelN true s2_T 4 s2_d_4_169 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 8 [17252711296213413890,3]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_170 : List (List Nat) := [[w39,w0,w1,w279],[w0,w1074,w1,w2,w13],[w14,w592,w0,w1,w154],[w0,w1074,w1,w2,w279],[w0,w1074,w1,w2],[w592,w8,w0,w1,w2],[w0,w1075,w2,w259,w13],[w39,w0,w1,w1076,w13],[w1073,w0,w1,w393,w2],[w0,w1077,w1,w2,w13],[w592,w0,w117,w2,w13],[w1078,w0,w1,w2,w13],[w592,w0,w1,w198,w13],[w1079,w0,w1,w2,w13],[w592,w0,w1,w2,w55],[w0,w1080,w1,w2,w13],[w193,w0,w1,w154,w13],[w193,w1,w154,w13],[w0,w280,w1,w18,w279],[w0,w280,w1,w199,w13],[w16,w209,w0,w1,w18],[w1081,w16,w0,w1,w2],[w1081,w16,w0,w1,w154],[w191,w0,w1,w2,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_170 : LevelN true s2_T 4 s2_d_4_170 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 24 [17439683618232298995,7354695741858386167,8856456696543]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_171 : List (List Nat) := [[w33,w0,w1,w199,w13],[w33,w0,w1,w18,w2],[w14,w33,w0,w1,w2],[w73,w1,w2,w13,w279],[w1082,w0,w1,w2,w13],[w75,w1,w2,w13,w279],[w0,w1,w402,w154,w13],[w0,w1,w199,w154,w13],[w0,w1,w2,w458,w13],[w38,w0,w1,w18,w154],[w39,w0,w1,w154,w13],[w1083,w0,w1,w2,w13],[w0,w80,w2,w13,w279],[w73,w1,w2,w154,w13],[w75,w0,w1,w154,w13],[w75,w1,w154,w13],[w1084,w0,w1,w2,w13],[w0,w1,w2,w154,w150],[w36,w0,w1,w18,w154],[w14,w36,w0,w1,w154],[w268,w0,w1,w2,w279],[w1084,w0,w1,w2,w279],[w36,w0,w1,w37,w154],[w170,w0,w1,w2,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_171 : LevelN true s2_T 4 s2_d_4_171 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 33 [4540340873011535347,178600130285657858,10519968049088487780,12645539872541113967,414430338931]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_172 : List (List Nat) := [[w1081,w0,w1,w2,w13],[w14,w0,w1,w18,w154],[w257,w0,w1,w13,w279],[w1081,w0,w1,w18,w2],[w1081,w0,w1,w2],[w257,w0,w1,w154,w13],[w1081,w0,w1,w154,w13],[w208,w0,w1,w13,w279],[w208,w0,w1,w154,w13],[w16,w1085,w0,w2,w13],[w14,w16,w0,w296,w2],[w0,w280,w214,w2,w13],[w14,w16,w192,w1,w2],[w193,w0,w166,w1,w13],[w193,w166,w1,w2,w13],[w193,w166,w1,w13],[w14,w16,w193,w1,w2],[w0,w280,w1074,w1,w2],[w0,w192,w296,w2,w13],[w258,w214,w2,w13],[w193,w192,w1,w2,w13],[w38,w192,w1,w2,w13],[w84,w0,w214,w2,w13],[w14,w192,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_172 : LevelN true s2_T 4 s2_d_4_172 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 23 [7924245031789516511,16356782336333045728,16347833484283869151,5990470244747914750,250061346799094]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_173 : List (List Nat) := [[w16,w0,w421,w2,w13],[w193,w1,w2,w13,w81],[w193,w76,w1,w2,w13],[w14,w193,w1,w2,w13],[w576,w0,w80,w2,w13],[w576,w425,w0,w2,w13],[w0,w1,w2,w1086,w13],[w576,w75,w1,w2,w13],[w1087,w0,w1,w2,w13],[w576,w0,w1,w2,w37],[w576,w16,w0,w1,w18],[w576,w257,w0,w1,w13],[w14,w1081,w0,w1,w2],[w576,w208,w0,w1,w13],[w16,w0,w1,w371,w18],[w8,w0,w166,w1,w2],[w0,w280,w1,w198,w13],[w75,w166,w1,w2,w13],[w83,w0,w280,w2,w13],[w1079,w0,w166,w1,w13],[w75,w0,w166,w1,w13],[w75,w166,w1,w13],[w268,w0,w280,w1,w2],[w38,w1,w371,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_173 : LevelN true s2_T 4 s2_d_4_173 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 24 [2157520019651360735,16734796911432097785,17350929963104329474,431592258252390244,3]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_174 : List (List Nat) := [[w0,w1,w371,w18,w13],[w14,w0,w1,w490,w2],[w369,w1,w2,w13,w81],[w0,w1,w1088,w2,w13],[w73,w280,w1,w2,w13],[w75,w280,w1,w2,w13],[w186,w0,w280,w1,w2],[w0,w280,w1,w2,w55],[w0,w1089,w1,w2,w13],[w0,w280,w1,w2,w150],[w257,w0,w166,w1,w13],[w0,w280,w1080,w1,w2],[w208,w0,w166,w1,w13],[w16,w389,w0,w1,w18],[w389,w0,w1,w18,w2],[w389,w0,w1,w18],[w14,w389,w0,w1,w2],[w16,w0,w1,w18,w199],[w16,w113,w0,w18,w259],[w257,w16,w113,w1,w18],[w73,w556,w1,w2,w13],[w0,w1090,w1,w2,w13],[w1091,w0,w1,w2,w13],[w16,w82,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_174 : LevelN true s2_T 4 s2_d_4_174 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 17 [5971659160156079071,4466183109108166951,17455751142369910696,16081806650605807677,1041101459]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_175 : List (List Nat) := [[w16,w84,w0,w117,w2],[w83,w0,w580,w2,w13],[w16,w0,w1,w199,w81],[w38,w16,w0,w117,w2],[w16,w0,w117,w18,w2],[w14,w16,w0,w117,w2],[w257,w113,w1,w74,w13],[w14,w16,w0,w1,w402],[w14,w666,w16,w0,w1],[w579,w0,w1,w198,w13],[w579,w0,w1,w199,w13],[w16,w0,w1092,w2,w13],[w16,w0,w1,w18,w198],[w0,w953,w1,w2,w55],[w16,w0,w1092,w198,w13],[w673,w16,w0,w198,w13],[w674,w113,w1,w2,w13],[w14,w16,w0,w1,w199],[w0,w1,w199,w458,w13],[w36,w113,w0,w1,w37],[w16,w0,w199,w676,w13],[w674,w113,w1,w2,w37],[w576,w16,w0,w1,w199],[w38,w16,w39,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_175 : LevelN true s2_T 4 s2_d_4_175 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 27 [2014297871583797026,6284737598178936543,2592529530993500005,10655293383800557044,10655350958386765669,48930]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_176 : List (List Nat) := [[w268,w0,w710,w2,w13],[w14,w16,w268,w0,w2],[w0,w1093,w1,w2,w13],[w14,w16,w0,w1,w56],[w0,w1093,w1,w2,w150],[w0,w1094,w1,w2,w13],[w39,w0,w1094,w1,w13],[w0,w80,w2,w944,w13],[w73,w1,w2,w861,w13],[w636,w16,w0,w1,w2],[w0,w943,w80,w2,w13],[w16,w1,w1095,w229,w2],[w636,w16,w1,w229,w2],[w16,w1,w229,w18,w2],[w14,w16,w1,w229,w2],[w16,w0,w1,w2,w518],[w38,w425,w113,w2,w13],[w73,w308,w1,w2,w13],[w504,w425,w113,w2,w13],[w73,w16,w1,w2,w518],[w73,w16,w1,w519,w2],[w73,w16,w2,w74,w13],[w73,w16,w1,w18,w2],[w14,w73,w16,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_176 : LevelN true s2_T 4 s2_d_4_176 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 27 [2596080899771237087,639347517225931743,10230621304983920118,17562136368339944560,14501015322530990397]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_177 : List (List Nat) := [[w16,w0,w76,w2,w55],[w16,w75,w76,w2,w13],[w16,w35,w0,w2,w13],[w14,w16,w0,w76,w74],[w0,w1096,w1,w2,w13],[w75,w1096,w1,w2,w13],[w16,w75,w1,w18,w2],[w14,w16,w75,w1,w2],[w1097,w0,w1,w2,w13],[w83,w1097,w0,w2,w13],[w16,w401,w1,w18,w2],[w14,w16,w401,w1,w2],[w940,w16,w0,w1,w2],[w16,w0,w1,w2,w1098],[w186,w893,w0,w1,w2],[w862,w0,w1,w2,w37],[w36,w16,w0,w2,w55],[w38,w88,w113,w200,w1],[w1099,w0,w1,w2,w13],[w0,w1100,w1,w2,w13],[w894,w0,w1,w56,w13],[w257,w113,w200,w1,w13],[w36,w16,w0,w171,w2],[w0,w1101,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_177 : LevelN true s2_T 4 s2_d_4_177 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 30 [15653944492336649183,18208862436272608223,1218573333497366845,17738997094909402982,639339952154289021,16093886578104741372,2947]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_178 : List (List Nat) := [[w16,w0,w405,w2,w13],[w372,w0,w1,w2,w13],[w14,w257,w16,w0,w1],[w257,w1102,w1,w2,w13],[w16,w87,w0,w2,w13],[w14,w698,w16,w0,w2],[w465,w16,w0,w1,w2],[w14,w8,w0,w1,w18],[w16,w0,w258,w1,w18],[w0,w1,w199,w508,w13],[w0,w1,w199,w259,w13],[w257,w0,w1,w2,w37],[w257,w113,w1,w259,w13],[w16,w0,w405,w18,w2],[w461,w16,w0,w18,w2],[w257,w113,w1,w508,w13],[w16,w452,w0,w18,w2],[w16,w866,w0,w1,w2],[w257,w1102,w1,w18,w13],[w16,w87,w0,w18,w2],[w16,w420,w0,w2,w13],[w16,w78,w0,w2,w13],[w826,w8,w0,w1,w2],[w8,w0,w258,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_178 : LevelN true s2_T 4 s2_d_4_178 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 33 [4562954589314408224,3677153259580416479,18233068284096687608,18149497561710649123,16122069995102402877,3312418276816846643,11808261399092846374,5389633269232]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_179 : List (List Nat) := [[w576,w8,w0,w1,w2],[w8,w285,w0,w1,w2],[w8,w0,w1,w358,w2],[w796,w8,w0,w1,w2],[w14,w873,w0,w1,w2],[w14,w16,w78,w0,w2],[w14,w462,w16,w0,w2],[w14,w406,w0,w1,w2],[w14,w16,w0,w214,w2],[w14,w16,w0,w421,w2],[w14,w16,w270,w1,w2],[w14,w16,w271,w1,w2],[w796,w16,w0,w171,w2],[w285,w1,w2,w1048,w13],[w380,w16,w0,w2,w13],[w1103,w0,w1,w2,w13],[w16,w1104,w0,w2,w13],[w0,w1105,w1,w2,w13],[w73,w187,w1,w2,w13],[w139,w1,w229,w2,w13],[w0,w80,w2,w198,w13],[w73,w1,w2,w13,w55],[w266,w0,w1,w2,w55],[w0,w1,w229,w2,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_179 : LevelN true s2_T 4 s2_d_4_179 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 24 [17925135204212646879,9569636781567987309,18294430450966721247,17412006523533003325,17631361617723621165,79799941570392]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_180 : List (List Nat) := [[w0,w80,w198,w13],[w73,w0,w1,w2,w55],[w73,w1,w2,w55],[w0,w80,w199,w2,w13],[w73,w1,w2,w37,w13],[w0,w1,w199,w659,w13],[w0,w1,w229,w2,w37],[w0,w80,w199,w13],[w73,w0,w1,w2,w37],[w73,w1,w2,w37],[w35,w0,w1,w2,w13],[w35,w0,w1,w13],[w84,w1,w777,w198,w13],[w139,w0,w76,w2,w37],[w84,w1,w199,w198,w13],[w35,w0,w2,w13],[w38,w425,w80,w2,w13],[w38,w80,w2,w659,w13],[w38,w425,w1034,w2,w13],[w84,w1106,w1,w2,w13],[w38,w1,w1107,w2,w13],[w84,w1,w2,w1108,w13],[w38,w1109,w1,w2,w13],[w0,w187,w1,w2,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_180 : LevelN true s2_T 4 s2_d_4_180 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 28 [16077360982760496628,325435596788926611,8440273705610163935,6502622421657909455,17916409283977061343,123641]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_181 : List (List Nat) := [[w0,w187,w1,w2,w37],[w139,w0,w1,w2,w55],[w139,w0,w1,w2,w37],[w0,w1,w199,w198,w13],[w0,w1110,w1,w2,w13],[w0,w1,w2,w1111,w13],[w1112,w0,w1,w2,w13],[w1113,w0,w1,w2,w13],[w0,w1,w941,w2,w13],[w940,w0,w1,w2,w13],[w73,w1,w229,w2,w13],[w73,w1,w2,w13,w265],[w73,w266,w1,w2,w13],[w0,w80,w2,w520,w13],[w509,w0,w80,w2,w13],[w1114,w0,w1,w2,w13],[w1114,w0,w80,w2,w13],[w1114,w0,w2,w13],[w1115,w0,w1,w2,w13],[w0,w1116,w1,w2,w13],[w73,w36,w1,w229,w13],[w1117,w1,w229,w2,w13],[w0,w80,w2,w1118,w13],[w1119,w1,w229,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_181 : LevelN true s2_T 4 s2_d_4_181 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 18 [4913145993635054144,3698433]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_182 : List (List Nat) := [[w0,w931,w80,w2,w13],[w73,w1,w229,w74,w13],[w73,w229,w2,w74,w13],[w73,w1,w1095,w2,w13],[w73,w1,w2,w13,w1120],[w636,w73,w1,w2,w13],[w1121,w425,w0,w2,w13],[w257,w1,w80,w2,w13],[w363,w1,w229,w2,w13],[w1122,w0,w1,w2,w13],[w1123,w1,w229,w2,w13],[w0,w1,w635,w659,w13],[w0,w1,w1107,w2,w13],[w271,w1,w229,w2,w13],[w0,w1,w1124,w2,w13],[w1125,w1,w229,w2,w13],[w636,w266,w0,w1,w2],[w268,w0,w80,w2,w13],[w0,w1,w229,w2,w150],[w39,w0,w1,w80,w13],[w35,w0,w1,w229,w13],[w35,w0,w229,w2,w13],[w0,w1107,w80,w2,w13],[w84,w229,w80,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_182 : LevelN true s2_T 4 s2_d_4_182 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 21 [17439983880784577552,17437231838216979010,1090]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_183 : List (List Nat) := [[w1126,w1,w229,w2,w13],[w83,w76,w229,w2,w13],[w0,w1110,w80,w2,w13],[w84,w0,w80,w2,w55],[w0,w1127,w80,w2,w13],[w84,w0,w80,w2,w150],[w1126,w0,w1,w2,w13],[w0,w1127,w1,w2,w13],[w257,w80,w2,w13],[w1122,w1,w229,w2,w13],[w1122,w1,w2,w13],[w266,w1,w229,w2,w13],[w229,w2,w74,w13,w265],[w0,w635,w80,w659,w13],[w636,w1,w229,w2,w265],[w0,w1124,w80,w2,w13],[w0,w1124,w2,w13],[w0,w80,w2,w659,w13],[w36,w266,w1,w229,w13],[w266,w1,w229,w74,w13],[w266,w1,w1095,w229,w2],[w636,w266,w1,w229,w2],[w0,w80,w2,w56,w13],[w0,w80,w56,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_183 : LevelN true s2_T 4 s2_d_4_183 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 39 [145328019281505026,9855137006165505,1040518696973530887,11698944701407]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_184 : List (List Nat) := [[w39,w0,w80,w2,w13],[w39,w0,w80,w13],[w14,w200,w0,w80,w2],[w35,w1,w229,w2,w13],[w84,w0,w102,w2,w13],[w10,w84,w0,w2,w13],[w35,w1,w229,w74,w13],[w35,w1,w229,w13],[w84,w0,w102,w2,w81],[w10,w84,w0,w2,w81],[w35,w229,w2,w74,w13],[w35,w229,w2,w13],[w84,w102,w2,w13,w81],[w10,w84,w2,w13,w81],[w906,w1,w229,w2,w13],[w0,w907,w80,w2,w13],[w0,w229,w80,w2,w13],[w73,w1,w80,w2,w13],[w229,w80,w2,w13],[w73,w76,w80,w2,w13],[w73,w80,w2,w13],[w762,w0,w76,w2,w13],[w762,w0,w80,w2,w13],[w0,w80,w2,w13,w265]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_184 : LevelN true s2_T 4 s2_d_4_184 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 31 [1792311215553946591,10370169240637389642,12961353396632128758,1962992897762627056,17772294095900947423,16090022210615333261,1009984389456457768,1327]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_185 : List (List Nat) := [[w83,w1,w229,w2,w13],[w83,w229,w2,w13],[w186,w0,w80,w2,w13],[w0,w1,w229,w198,w13],[w0,w1,w229,w199,w13],[w0,w187,w80,w2,w13],[w38,w1,w1128,w2,w13],[w0,w761,w80,w2,w13],[w38,w1,w229,w198,w13],[w0,w80,w2,w13,w55],[w0,w80,w2,w55],[w38,w1,w229,w199,w13],[w0,w80,w2,w37],[w0,w267,w80,w2,w13],[w0,w80,w2,w13,w150],[w0,w80,w2,w150],[w75,w1,w229,w2,w13],[w439,w0,w229,w2,w13],[w0,w1,w635,w13,w22],[w0,w1,w229,w240,w13],[w636,w88,w0,w1,w2],[w257,w1,w229,w2,w13],[w0,w229,w2,w259,w13],[w1129,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_185 : LevelN true s2_T 4 s2_d_4_185 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 11 [2526932287422132450]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_186 : List (List Nat) := [[w172,w1,w229,w2,w13],[w285,w1,w229,w2,w13],[w0,w1,w1130,w2,w13],[w208,w1,w229,w2,w13],[w0,w80,w2,w194,w13],[w0,w80,w194,w13],[w0,w80,w195,w2,w13],[w0,w80,w195,w13],[w0,w102,w80,w2,w13],[w0,w102,w2,w13,w81],[w10,w0,w2,w13,w81],[w10,w0,w2,w13],[w0,w80,w18,w2,w81],[w14,w0,w80,w2,w81],[w0,w80,w402,w2,w13],[w186,w1,w229,w2,w13],[w635,w229,w80,w2,w13],[w439,w1095,w229,w2,w13],[w439,w229,w2,w13],[w636,w1,w1095,w2,w13],[w0,w635,w2,w1131,w13],[w0,w635,w80,w13,w22],[w14,w0,w635,w80,w13],[w202,w80,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_186 : LevelN true s2_T 4 s2_d_4_186 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 36 [9075035031183853296,16104940385149325383,16070730092208059623,16095440589545142135,12961111530791007923,2945198635306094071,146005781]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_187 : List (List Nat) := [[w636,w1,w229,w198,w13],[w636,w1,w229,w240,w13],[w0,w80,w2,w237],[w636,w1132,w1,w2,w13],[w636,w1,w229,w2,w22],[w636,w88,w1,w229,w2],[w0,w80,w276,w2],[w0,w80,w2,w189,w13],[w0,w80,w189,w13],[w0,w190,w80,w2,w13],[w0,w190,w80,w13],[w14,w549,w0,w80,w2],[w0,w80,w2,w508,w13],[w229,w2,w259,w13],[w1129,w1,w229,w2,w13],[w0,w80,w18,w2,w22],[w170,w1,w229,w2,w13],[w0,w1133,w80,w2,w13],[w14,w0,w80,w2,w22],[w0,w258,w80,w2,w13],[w0,w230,w80,w2,w13],[w14,w88,w0,w80,w2],[w0,w207,w80,w2,w13],[w0,w1130,w80,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_187 : LevelN true s2_T 4 s2_d_4_187 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 26 [16667978325844526835,1705525015805115889,12961318074890575729,2158683755478507322,196337409]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_188 : List (List Nat) := [[w73,w1,w2,w13,w754],[w73,w1056,w1,w2,w13],[w73,w1134,w1,w2,w13],[w266,w0,w1,w2,w518],[w0,w931,w1,w659,w13],[w73,w1,w1107,w2,w13],[w73,w1126,w1,w2,w13],[w73,w83,w76,w2,w13],[w73,w1106,w1,w2,w13],[w73,w76,w1,w198,w13],[w73,w1,w1135,w2,w13],[w73,w76,w1,w56,w13],[w73,w267,w1,w2,w13],[w73,w0,w1,w2,w150],[w73,w0,w1,w393,w2],[w73,w1,w362,w2,w13],[w73,w1136,w1,w2,w13],[w73,w270,w1,w2,w13],[w73,w0,w171,w2,w13],[w73,w1137,w1,w2,w13],[w73,w35,w0,w1,w13],[w73,w35,w0,w2,w13],[w73,w1,w2,w518,w265],[w73,w266,w1,w2,w518]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_188 : LevelN true s2_T 4 s2_d_4_188 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 16 [17375502568949705474,70672381346109]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_189 : List (List Nat) := [[w73,w1,w519,w2,w265],[w73,w266,w1,w519,w2],[w73,w36,w1,w13,w265],[w73,w1,w2,w13,w150],[w73,w1,w2,w150],[w73,w1,w393,w2,w13],[w73,w1,w393,w2],[w73,w36,w1,w13,w22],[w73,w1,w1138,w2,w13],[w73,w1,w74,w13,w265],[w73,w1122,w1,w2,w13],[w73,w171,w2,w13],[w73,w266,w2,w74,w13],[w7,w76,w1,w2,w13],[w84,w0,w105,w2,w13],[w73,w35,w1,w2,w13],[w7,w76,w1,w74,w13],[w84,w0,w105,w2,w81],[w73,w35,w1,w74,w13],[w73,w35,w1,w13],[w7,w76,w2,w74,w13],[w84,w105,w2,w13,w81],[w73,w35,w2,w74,w13],[w73,w35,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_189 : LevelN true s2_T 4 s2_d_4_189 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 39 [16393452274164122371,3595221869492125168,16130554599973539315,16108528319188500147,16098390436183146419,10229543782533951939,14114065994031030035,6646738112245022196,443359]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_190 : List (List Nat) := [[w73,w906,w1,w2,w13],[w73,w1,w1042,w2,w13],[w73,w0,w446,w2,w13],[w73,w83,w0,w2,w13],[w14,w0,w1,w1118,w13],[w73,w0,w1,w56,w13],[w331,w73,w0,w1,w13],[w0,w931,w1,w13,w22],[w73,w1,w2,w659,w13],[w73,w0,w117,w2,w13],[w73,w1,w1139,w2,w13],[w0,w524,w2,w74,w13],[w73,w117,w2,w13,w81],[w73,w117,w2,w13],[w73,w83,w1,w2,w13],[w73,w83,w2,w13,w81],[w73,w83,w2,w13],[w186,w425,w0,w2,w13],[w73,w1,w777,w2,w13],[w73,w1,w2,w198,w13],[w73,w1,w198,w13],[w73,w39,w0,w1,w13],[w73,w1140,w1,w2,w13],[w36,w523,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_190 : LevelN true s2_T 4 s2_d_4_190 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 11 [481886141176491827]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_191 : List (List Nat) := [[w73,w1,w407,w2,w13],[w73,w200,w1,w56,w13],[w73,w1,w2,w56,w13],[w73,w1,w56,w13],[w73,w200,w39,w1,w13],[w73,w39,w1,w13],[w73,w401,w1,w2,w13],[w0,w1,w2,w1141,w13],[w73,w1,w2,w508,w13],[w73,w356,w1,w2,w13],[w1142,w0,w1,w2,w13],[w73,w258,w1,w2,w13],[w73,w0,w358,w2,w13],[w73,w207,w1,w2,w13],[w73,w1,w2,w13,w140],[w73,w1,w2,w140],[w73,w1,w2,w142,w13],[w73,w1,w2,w142],[w73,w1,w2,w13,w282],[w73,w1,w2,w282],[w73,w1,w297,w2,w13],[w73,w1,w297,w2],[w503,w73,w1,w13,w22],[w73,w438,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_191 : LevelN true s2_T 4 s2_d_4_191 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 24 [4464246057247908595,14114063064470914201,17853358778429145143,23837]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_192 : List (List Nat) := [[w1117,w1,w2,w13,w518],[w0,w931,w2,w1118,w13],[w73,w446,w2,w13,w518],[w73,w446,w2,w13],[w73,w83,w2,w13,w518],[w73,w1,w2,w518,w22],[w14,w425,w0,w1118,w13],[w73,w1,w195,w13],[w1119,w1,w519,w2,w13],[w73,w1,w519,w56,w13],[w331,w73,w1,w519,w13],[w331,w73,w1,w13],[w73,w1,w519,w2,w22],[w14,w425,w0,w931,w13],[w7,w1,w2,w74,w13],[w7,w1,w2,w13],[w73,w1,w466,w2,w13],[w0,w105,w2,w13,w81],[w73,w1,w74,w13,w22],[w14,w73,w1,w74,w13],[w73,w1,w2,w185,w13],[w186,w73,w1,w2,w13],[w73,w1,w2,w1143,w13],[w73,w1,w2,w259,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_192 : LevelN true s2_T 4 s2_d_4_192 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 36 [11258420606846515423,14114010494071748831,4463598444952653306,17573091874931204048,16121828916806515501,4939091975688113347,58038933046239]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_193 : List (List Nat) := [[w73,w1,w18,w13,w22],[w73,w1,w1144,w2,w13],[w73,w170,w1,w2,w13],[w14,w425,w0,w2,w22],[w73,w1142,w1,w2,w13],[w73,w1,w358,w2,w13],[w73,w358,w2,w13],[w14,w88,w73,w1,w13],[w73,w751,w1,w2,w13],[w73,w1,w296,w2,w13],[w0,w281,w2,w659,w13],[w363,w1,w2,w13,w265],[w1145,w0,w1,w2,w13],[w1145,w0,w1,w2,w265],[w1145,w0,w1,w2],[w39,w0,w1,w659,w13],[w0,w907,w1,w2,w13],[w35,w0,w1,w13,w265],[w35,w0,w2,w13,w265],[w906,w0,w1,w2,w13],[w75,w1,w2,w13,w265],[w83,w0,w2,w659,w13],[w0,w1,w402,w659,w13],[w0,w1,w2,w659,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_193 : LevelN true s2_T 4 s2_d_4_193 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 13 [3472890439764132831,803856413116711903]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_194 : List (List Nat) := [[w39,w0,w1,w13,w265],[w450,w1,w2,w659,w13],[w426,w0,w1,w13,w265],[w1018,w0,w1,w659,w13],[w266,w270,w1,w2,w13],[w266,w271,w1,w2,w13],[w266,w1145,w0,w1,w2],[w266,w0,w1,w2,w150],[w35,w266,w0,w1,w13],[w35,w266,w0,w2,w13],[w266,w1104,w0,w2,w13],[w83,w266,w0,w2,w13],[w266,w0,w1,w198,w13],[w266,w457,w0,w1,w13],[w266,w0,w117,w2,w13],[w266,w0,w1,w199,w13],[w266,w75,w1,w2,w13],[w83,w1034,w0,w2,w13],[w186,w266,w0,w1,w2],[w266,w865,w0,w1,w2],[w14,w84,w0,w1,w56],[w906,w0,w1,w2,w150],[w39,w84,w0,w1,w22],[w39,w0,w907,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_194 : LevelN true s2_T 4 s2_d_4_194 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 5 [2945259864530804561,10]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_195 : List (List Nat) := [[w39,w84,w0,w1,w407],[w268,w84,w0,w1,w56],[w39,w84,w0,w1,w56],[w1113,w0,w76,w1,w13],[w36,w0,w1106,w1,w13],[w1146,w84,w0,w1,w2],[w36,w0,w1,w1135,w13],[w0,w267,w1,w2,w150],[w39,w0,w1,w407,w13],[w268,w0,w1,w56,w13],[w268,w39,w0,w1,w13],[w39,w0,w1,w56,w13],[w1147,w0,w1,w2,w13],[w1146,w0,w1,w2,w13],[w84,w0,w1,w61,w13],[w3,w84,w0,w1,w13],[w0,w1,w2,w74,w6],[w3,w0,w1,w13,w81],[w35,w75,w1,w2,w13],[w83,w82,w0,w2,w13],[w7,w35,w1,w2,w13],[w10,w82,w0,w2,w13],[w35,w0,w1,w2,w6],[w0,w1,w2,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_195 : LevelN true s2_T 4 s2_d_4_195 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 39 [10230951156979343616,18000820150707937202,2314073888094409613,18429819574213802447,4887495406032919869,17497574568828916703,18349599241190974605,68517208484909]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_196 : List (List Nat) := [[w35,w0,w64,w1,w2],[w3,w0,w1,w13],[w35,w0,w1,w18,w13],[w35,w0,w1,w13,w22],[w14,w35,w0,w1,w13],[w14,w82,w0,w1,w2],[w75,w1,w463,w2,w13],[w75,w76,w1,w13,w22],[w14,w75,w76,w1,w13],[w83,w0,w105,w2,w13],[w83,w84,w0,w18,w2],[w14,w83,w84,w0,w2],[w84,w0,w1,w61,w81],[w3,w84,w0,w1,w81],[w35,w75,w76,w1,w13],[w83,w82,w84,w0,w2],[w7,w35,w76,w1,w13],[w10,w82,w84,w0,w2],[w35,w0,w76,w1,w6],[w35,w0,w76,w64,w1],[w7,w35,w1,w74,w13],[w10,w82,w0,w2,w81],[w35,w0,w1,w74,w6],[w35,w0,w64,w1,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_196 : LevelN true s2_T 4 s2_d_4_196 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 61 [16086353418850128863,2971803249879677408,18141589946902980831,16134495295858780973,9078064838562674355,16129991696231371154,17776797483026818483,16078288267436322429,4463939005372560456,17928806193440219005,16104095959182463629,4466771346033868451,14114274901277007773,3187968766586949105,18165515032161399775,16126613988189388093,10231848360655846216,212]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_197 : List (List Nat) := [[w35,w75,w0,w1,w13],[w35,w75,w1,w13],[w83,w82,w0,w1,w2],[w83,w82,w0,w2],[w35,w0,w1,w185,w13],[w186,w35,w0,w1,w13],[w7,w35,w0,w1,w13],[w7,w35,w1,w13],[w35,w0,w483,w1,w13],[w10,w82,w0,w1,w2],[w10,w82,w0,w2],[w35,w476,w0,w1,w13],[w482,w35,w0,w1,w13],[w35,w0,w1,w13,w6],[w35,w0,w1,w6],[w471,w35,w0,w1,w13],[w35,w0,w64,w1,w13],[w35,w0,w64,w1],[w35,w84,w0,w1,w13],[w35,w0,w1,w13,w81],[w38,w35,w0,w1,w13],[w36,w82,w0,w1,w2],[w0,w1110,w1,w2,w81],[w84,w0,w1,w2,w1111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_197 : LevelN true s2_T 4 s2_d_4_197 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 74 [17095097747484768463,18290207709451232223,16077355824583802173,7561641490200260696,17790308548902970335,16113384655962471997,11929462084524178147,18366769095048386783,16140406215961161277,4463898320304992499,17572868990730231615,16137960925907881206,10230194694127482851,16419911202272173942,6502624964272098808,17971860256773728479,16079695623982369341,4466994548001600872,6403861994173685678,6236910043639746044,5616657235145847775,7556784598169214736,16158207]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_198 : List (List Nat) := [[w0,w1127,w1,w2,w81],[w1147,w0,w76,w1,w13],[w83,w84,w0,w117,w2],[w186,w75,w76,w1,w13],[w83,w84,w0,w402,w2],[w84,w1,w61,w13,w81],[w3,w84,w1,w13,w81],[w35,w75,w76,w2,w13],[w83,w82,w84,w2,w13],[w7,w35,w76,w2,w13],[w10,w82,w84,w2,w13],[w35,w0,w76,w2,w6],[w35,w0,w76,w64,w2],[w7,w35,w2,w74,w13],[w10,w82,w2,w13,w81],[w35,w0,w2,w74,w6],[w35,w0,w64,w2,w74],[w35,w75,w0,w2,w13],[w35,w75,w2,w13],[w83,w82,w1,w2,w13],[w83,w82,w2,w13],[w35,w0,w2,w185,w13],[w186,w35,w0,w2,w13],[w7,w35,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_198 : LevelN true s2_T 4 s2_d_4_198 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 46 [18381687277671774431,17343119782732325261,16081015010370736205,12463610672272242339,17381888366554035167,16085518618588049485,4464390902605804995,2945213753614131052,11551160717794102768,18159885339621685471,16091799034022311821,10229825259994741252,351228329300647745,1246932466958093822]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_199 : List (List Nat) := [[w7,w35,w2,w13],[w35,w0,w483,w2,w13],[w10,w82,w1,w2,w13],[w10,w82,w2,w13],[w35,w476,w0,w2,w13],[w482,w35,w0,w2,w13],[w35,w0,w2,w13,w6],[w35,w0,w2,w6],[w471,w35,w0,w2,w13],[w35,w0,w64,w2,w13],[w35,w0,w64,w2],[w35,w84,w0,w2,w13],[w35,w0,w2,w13,w81],[w38,w35,w0,w2,w13],[w36,w82,w1,w2,w13],[w0,w1107,w2,w74,w13],[w1126,w84,w1,w2,w13],[w1126,w0,w2,w74,w13],[w84,w1,w2,w1148,w13],[w83,w84,w117,w2,w13],[w75,w76,w2,w185,w13],[w186,w401,w76,w2,w13],[w1119,w1,w1107,w2,w13],[w83,w0,w1149,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_199 : LevelN true s2_T 4 s2_d_4_199 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 67 [17443812798080383199,16091728654289023309,5618263485055890964,9862751852248489873,94008333815598585,18308504475216910559,16073995713844867405,4464233671671279768,18341154954040811370,16094050831705258381,10231484422252524820,17553025812503519144,16107755150875001421,5617001245707203108,1504027788118908834,4777740418597080561,18168892235007435743,16137046168757588557,10231937422792192052,7719989507096109017]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_200 : List (List Nat) := [[w36,w1109,w0,w2,w13],[w1126,w0,w117,w2,w13],[w83,w1126,w0,w2,w13],[w1121,w1109,w0,w2,w13],[w1150,w1109,w1,w2,w13],[w83,w0,w2,w677,w13],[w84,w1,w2,w1151,w13],[w0,w1127,w2,w74,w13],[w0,w1110,w1,w2,w55],[w0,w1110,w1,w2,w37],[w1117,w1106,w1,w2,w13],[w1152,w0,w1106,w1,w13],[w36,w0,w1110,w2,w13],[w1153,w0,w1,w2,w55],[w1030,w0,w76,w1,w13],[w1030,w0,w1,w198,w13],[w38,w1,w1135,w2,w13],[w0,w1127,w1,w2,w150],[w39,w0,w1,w1135,w13],[w0,w1127,w2,w1131,w13],[w1154,w0,w1,w1135,w13],[w1155,w0,w1,w56,w13],[w969,w0,w76,w1,w13],[w969,w0,w1,w56,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_200 : LevelN true s2_T 4 s2_d_4_200 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 29 [8443971068808835648,17924402588897112100,2463224918084405645,61]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_201 : List (List Nat) := [[w1079,w0,w2,w259,w13],[w1156,w0,w1,w2,w13],[w0,w1157,w1,w2,w13],[w465,w84,w0,w1,w2],[w84,w1,w429,w2,w13],[w431,w0,w76,w2,w13],[w1158,w0,w1,w2,w13],[w0,w1,w1159,w2,w13],[w942,w207,w1,w2,w13],[w83,w0,w117,w2,w13],[w83,w0,w2,w909,w13],[w0,w1,w402,w909,w13],[w0,w1,w2,w1148,w13],[w1150,w401,w1,w2,w13],[w536,w83,w0,w2,w13],[w186,w1043,w0,w1,w2],[w1160,w0,w1,w2,w13],[w1160,w0,w117,w2,w13],[w1160,w0,w2,w13],[w75,w1,w2,w694,w13],[w685,w75,w1,w2,w13],[w36,w401,w75,w2,w13],[w38,w83,w0,w117,w2],[w1161,w0,w117,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_201 : LevelN true s2_T 4 s2_d_4_201 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 20 [2316173530769907456,17867224558255611922]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_202 : List (List Nat) := [[w75,w1,w2,w13,w1045],[w1162,w75,w1,w2,w13],[w75,w1044,w1,w2,w13],[w75,w117,w2,w74,w13],[w75,w1,w2,w1148,w13],[w75,w1,w199,w74,w13],[w75,w1,w2,w1108,w13],[w39,w75,w1,w74,w13],[w75,w1147,w1,w2,w13],[w75,w267,w1,w2,w13],[w75,w0,w1,w2,w150],[w39,w0,w117,w1,w13],[w75,w187,w1,w2,w13],[w75,w0,w1,w2,w55],[w75,w0,w1,w2,w37],[w75,w1,w2,w1163,w13],[w1164,w0,w1,w2,w13],[w333,w0,w117,w2,w13],[w170,w75,w0,w2,w13],[w75,w1165,w1,w2,w13],[w0,w1166,w1,w2,w13],[w75,w192,w1,w2,w13],[w75,w0,w117,w2,w13],[w160,w75,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_202 : LevelN true s2_T 4 s2_d_4_202 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 23 [2544360006520795393,1192877806249438240,8837539359]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_203 : List (List Nat) := [[w0,w1,w18,w2,w535],[w75,w0,w1,w145,w13],[w39,w75,w0,w1,w13],[w14,w1043,w0,w1,w2],[w83,w75,w0,w2,w13],[w741,w0,w117,w2,w13],[w741,w0,w2,w74,w13],[w75,w117,w2,w13],[w83,w75,w2,w13,w81],[w83,w75,w2,w13],[w75,w1,w402,w2,w13],[w139,w0,w117,w2,w13],[w75,w1,w199,w2,w13],[w75,w1,w199,w13],[w75,w0,w1,w56,w13],[w268,w75,w1,w2,w13],[w36,w0,w2,w740,w13],[w75,w1,w2,w1167,w13],[w36,w0,w117,w2,w150],[w75,w1,w56,w13],[w36,w0,w117,w393,w2],[w39,w75,w1,w2,w13],[w39,w75,w1,w13],[w75,w1,w2,w508,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_203 : LevelN true s2_T 4 s2_d_4_203 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 13 [17734929046646501247,354039]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_204 : List (List Nat) := [[w1168,w0,w1,w2,w13],[w170,w0,w117,w2,w13],[w75,w0,w414,w2,w13],[w75,w258,w1,w2,w13],[w0,w1169,w1,w2,w13],[w75,w207,w1,w2,w13],[w83,w0,w402,w2,w13],[w186,w401,w1,w2,w13],[w75,w1,w2,w185,w535],[w186,w75,w1,w2,w535],[w536,w0,w117,w402,w13],[w186,w1043,w75,w1,w2],[w38,w666,w0,w117,w2],[w36,w75,w2,w185,w13],[w75,w1,w2,w13,w150],[w75,w1,w2,w150],[w39,w0,w117,w2,w13],[w39,w0,w117,w13],[w75,w1,w2,w13,w55],[w75,w1,w2,w55],[w75,w1,w2,w37,w13],[w75,w1,w2,w37],[w38,w88,w0,w117,w2],[w940,w75,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_204 : LevelN true s2_T 4 s2_d_4_204 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 27 [14014628447764147282,1279723718447652625,16072890810867266783,25946878516]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_205 : List (List Nat) := [[w75,w1,w2,w1098,w13],[w186,w75,w1,w2,w13],[w1164,w0,w117,w2,w13],[w1164,w0,w2,w13],[w170,w75,w2,w13],[w75,w1,w2,w185,w13],[w75,w1166,w1,w2,w13],[w0,w1170,w2,w13],[w75,w1,w2,w13,w282],[w75,w1,w2,w282],[w75,w1,w297,w2,w13],[w75,w1,w297,w2],[w75,w1,w2,w13,w140],[w75,w1,w2,w140],[w75,w1,w2,w142,w13],[w75,w1,w2,w142],[w504,w88,w0,w117,w2],[w75,w281,w2,w13],[w1171,w1,w2,w13,w535],[w536,w0,w2,w909,w13],[w75,w117,w2,w909,w13],[w160,w75,w2,w13,w535],[w160,w75,w2,w13],[w75,w1,w18,w2,w535]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_205 : LevelN true s2_T 4 s2_d_4_205 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 40 [5931845861034499622,2100892942583627253,17524877653469093734,2461936215371262797,7155644990391981599,341215]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_206 : List (List Nat) := [[w14,w75,w1,w2,w535],[w75,w1,w141,w13],[w1150,w1043,w1,w2,w13],[w536,w0,w117,w2,w400],[w75,w1,w145,w13],[w536,w0,w117,w393,w2],[w536,w0,w117,w18,w13],[w14,w1043,w75,w1,w2],[w75,w1,w2,w538,w13],[w257,w0,w117,w2,w13],[w14,w75,w1,w18,w13],[w75,w1,w18,w13,w22],[w1168,w0,w117,w2,w13],[w75,w414,w1,w2,w13],[w75,w414,w2,w13],[w75,w127,w1,w2,w13],[w208,w0,w117,w2,w13],[w14,w88,w75,w1,w13],[w75,w702,w1,w2,w13],[w75,w1169,w1,w2,w13],[w1172,w0,w1,w2,w13],[w0,w1,w1173,w2,w13],[w83,w0,w2,w1005,w13],[w83,w0,w716,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_206 : LevelN true s2_T 4 s2_d_4_206 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 21 [7419665718232436208,6216487729140475871,5617655878249565680,115]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_207 : List (List Nat) := [[w83,w1160,w0,w2,w13],[w0,w1,w402,w692,w13],[w186,w0,w1044,w1,w2],[w83,w268,w0,w2,w13],[w83,w0,w1,w56,w13],[w83,w39,w0,w1,w13],[w83,w0,w2,w1148,w13],[w83,w0,w2,w37,w81],[w83,w0,w2,w1111,w13],[w83,w0,w393,w2,w81],[w83,w0,w1174,w2,w13],[w1175,w401,w1,w2,w13],[w83,w0,w359,w2,w13],[w83,w258,w1,w2,w13],[w83,w0,w421,w2,w13],[w83,w0,w1176,w2,w13],[w83,w0,w794,w2,w13],[w83,w0,w1,w198,w13],[w83,w0,w1,w199,w13],[w83,w0,w1,w2,w37],[w306,w83,w0,w1,w2],[w0,w1,w18,w2,w1045],[w83,w1,w371,w2,w13],[w14,w0,w1044,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_207 : LevelN true s2_T 4 s2_d_4_207 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 13 [3422721371924205042,1060595512561]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_208 : List (List Nat) := [[w83,w0,w2,w185,w13],[w83,w0,w1,w2,w55],[w38,w1177,w1,w2,w13],[w83,w662,w0,w2,w13],[w83,w139,w0,w2,w13],[w38,w401,w1,w198,w13],[w83,w0,w2,w55],[w38,w401,w1,w199,w13],[w83,w0,w2,w37,w13],[w83,w0,w2,w37],[w83,w643,w0,w2,w13],[w83,w0,w393,w2,w13],[w83,w0,w393,w2],[w257,w401,w1,w2,w13],[w0,w1178,w1,w2,w13],[w83,w0,w414,w2,w13],[w1179,w0,w1,w2,w13],[w83,w285,w1,w2,w13],[w83,w0,w171,w2,w13],[w83,w0,w702,w2,w13],[w83,w0,w402,w692,w13],[w186,w401,w1,w2,w1045],[w83,w0,w693,w402,w13],[w186,w401,w1044,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_208 : LevelN true s2_T 4 s2_d_4_208 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 18 [2464859974299612850,19030613]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_209 : List (List Nat) := [[w38,w83,w0,w402,w2],[w186,w36,w401,w2,w13],[w83,w0,w2,w56,w13],[w83,w0,w56,w13],[w83,w39,w0,w2,w13],[w83,w39,w0,w13],[w940,w401,w1,w2,w13],[w38,w83,w0,w18,w2],[w83,w0,w941,w2,w13],[w83,w0,w1170,w2,w13],[w83,w1164,w0,w2,w13],[w83,w258,w2,w13],[w83,w0,w2,w198,w13],[w83,w0,w198,w13],[w83,w0,w199,w2,w13],[w83,w0,w199,w13],[w83,w0,w2,w189,w13],[w83,w0,w189,w13],[w83,w0,w190,w2,w13],[w83,w0,w190,w13],[w83,w0,w2,w282],[w1161,w0,w2,w692,w13],[w0,w693,w2,w692,w13],[w83,w0,w18,w692,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_209 : LevelN true s2_T 4 s2_d_4_209 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 33 [9075507574033251826,6133380988404114078,3809858328942097631,16708109610730332760,1385385466]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_210 : List (List Nat) := [[w14,w401,w1,w2,w1045],[w83,w0,w2,w37,w692],[w306,w83,w0,w2,w692],[w306,w83,w0,w2],[w83,w192,w2,w13],[w1162,w1044,w1,w2,w13],[w83,w693,w371,w2,w13],[w83,w371,w2,w13],[w73,w83,w693,w2,w13],[w83,w0,w693,w18,w13],[w14,w401,w1044,w1,w2],[w83,w0,w2,w194,w13],[w83,w0,w194,w13],[w83,w0,w195,w2,w13],[w83,w0,w195,w13],[w593,w83,w0,w18,w2],[w83,w0,w2,w321,w13],[w257,w83,w0,w2,w13],[w14,w401,w1,w18,w13],[w83,w0,w18,w2,w22],[w83,w0,w1180,w2,w13],[w83,w172,w0,w2,w13],[w83,w1179,w0,w2,w13],[w83,w285,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_210 : LevelN true s2_T 4 s2_d_4_210 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 32 [9075811937624731474,3809796961417617342,5616449765485743610,2158839340025499571,17464729686364639038,381773]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_211 : List (List Nat) := [[w83,w285,w2,w13],[w14,w88,w83,w0,w2],[w83,w768,w0,w2,w13],[w83,w208,w0,w2,w13],[w1147,w1,w2,w13,w81],[w36,w0,w2,w1148,w13],[w1161,w0,w2,w1148,w13],[w0,w1,w2,w1111,w55],[w0,w1,w402,w2,w55],[w0,w1,w199,w1181,w13],[w0,w1,w199,w1108,w13],[w886,w0,w1,w2,w37],[w886,w0,w1,w2,w81],[w0,w1,w199,w185,w13],[w38,w0,w1,w2,w1111],[w36,w0,w2,w1111,w13],[w1171,w1,w2,w1108,w13],[w1182,w0,w1,w2,w1111],[w38,w1147,w1,w2,w13],[w1112,w0,w1,w2,w81],[w1147,w0,w1,w56,w13],[w186,w0,w1,w56,w13],[w39,w0,w1,w1183,w13],[w39,w1147,w0,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_211 : LevelN true s2_T 4 s2_d_4_211 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 23 [17532236625153438943,16087695207004520244,16230348374324]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_212 : List (List Nat) := [[w1078,w0,w1,w393,w2],[w1078,w0,w1,w2,w81],[w186,w39,w0,w1,w13],[w38,w0,w1,w1174,w2],[w1162,w1147,w1,w2,w13],[w1184,w0,w1,w1174,w2],[w1113,w0,w1,w2,w81],[w0,w1,w18,w198,w81],[w0,w1,w402,w198,w13],[w0,w1,w941,w198,w13],[w14,w0,w1,w37,w74],[w186,w0,w1,w2,w37],[w940,w0,w1,w2,w37],[w0,w187,w1,w37,w74],[w139,w0,w1,w74,w55],[w0,w1,w199,w198,w81],[w0,w1,w402,w56,w13],[w186,w0,w1,w393,w2],[w0,w267,w2,w74,w150],[w268,w39,w1,w13,w81],[w39,w1,w56,w13,w81],[w452,w1,w2,w13,w81],[w465,w0,w1,w2,w81],[w1185,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_212 : LevelN true s2_T 4 s2_d_4_212 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 12 [3809908180558811532,795281740848914]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_213 : List (List Nat) := [[w1186,w0,w1,w2,w13],[w1024,w0,w414,w2,w13],[w1081,w0,w1,w2,w185],[w380,w1,w2,w13,w81],[w879,w0,w702,w2,w13],[w0,w1187,w1,w2,w13],[w1188,w0,w1,w2,w13],[w186,w988,w0,w1,w2],[w202,w1,w2,w185,w13],[w333,w0,w402,w2,w13],[w1189,w0,w1,w2,w13],[w1189,w0,w1,w2,w185],[w1189,w0,w1,w2],[w461,w0,w2,w185,w13],[w0,w1,w402,w2,w387],[w186,w192,w1,w2,w13],[w186,w193,w1,w2,w13],[w186,w1189,w0,w1,w2],[w441,w666,w0,w1,w2],[w186,w0,w440,w2,w13],[w0,w1,w199,w141,w13],[w0,w187,w1,w2,w140],[w0,w1,w143,w198,w13],[w0,w187,w1,w2,w142]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_213 : LevelN true s2_T 4 s2_d_4_213 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 4 [8256]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_214 : List (List Nat) := [[w1190,w0,w1,w2,w13],[w1190,w187,w1,w2,w13],[w1190,w1,w2,w13],[w0,w1,w1191,w2,w13],[w0,w1,w1191,w198,w13],[w0,w1,w1191,w13],[w0,w1,w1192,w2,w13],[w0,w1,w199,w1192,w13],[w0,w1,w1192,w13],[w285,w1,w777,w2,w13],[w1193,w0,w1,w2,w13],[w671,w187,w1,w2,w13],[w0,w1194,w1,w2,w55],[w1152,w0,w1,w198,w13],[w671,w187,w1,w2,w55],[w673,w0,w777,w198,w13],[w36,w0,w187,w2,w55],[w0,w1195,w1,w2,w13],[w674,w187,w1,w2,w13],[w1196,w0,w1,w2,w37],[w0,w777,w199,w676,w13],[w674,w187,w1,w2,w37],[w1112,w0,w1,w199,w13],[w36,w0,w187,w1,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_214 : LevelN true s2_T 4 s2_d_4_214 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 19 [14218691840672355296,632631540535368]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_215 : List (List Nat) := [[w35,w0,w187,w1,w13],[w35,w0,w187,w2,w13],[w0,w187,w1,w198,w13],[w0,w187,w1,w199,w13],[w369,w1,w777,w2,w13],[w0,w187,w1,w687,w13],[w268,w0,w777,w2,w13],[w0,w187,w1,w2,w150],[w39,w0,w1,w777,w13],[w257,w187,w1,w2,w13],[w0,w1197,w1,w2,w13],[w285,w187,w1,w2,w13],[w0,w187,w296,w2,w13],[w1198,w0,w1,w2,w13],[w0,w1,w199,w194,w13],[w139,w0,w1,w2,w327],[w0,w1,w195,w198,w13],[w139,w0,w1,w2,w203],[w139,w1190,w1,w2,w13],[w0,w1,w1192,w198,w13],[w0,w1,w199,w1191,w13],[w1199,w0,w1,w198,w13],[w673,w0,w794,w2,w13],[w1113,w0,w1,w198,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_215 : LevelN true s2_T 4 s2_d_4_215 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 5 [37728228031]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_216 : List (List Nat) := [[w139,w671,w1,w2,w55],[w673,w0,w794,w198,w13],[w36,w139,w0,w1,w55],[w139,w0,w414,w2,w13],[w0,w1,w199,w1200,w13],[w1182,w0,w1,w2,w37],[w139,w1,w2,w821,w13],[w139,w1,w2,w37,w821],[w674,w139,w1,w2,w37],[w36,w139,w0,w2,w37],[w35,w139,w0,w1,w13],[w35,w139,w0,w2,w13],[w139,w0,w578,w2,w13],[w139,w0,w1,w307,w13],[w39,w139,w0,w1,w13],[w139,w0,w1,w56,w13],[w139,w267,w1,w2,w13],[w139,w0,w1,w2,w150],[w39,w0,w794,w1,w13],[w139,w1,w2,w508,w13],[w1201,w0,w1,w2,w13],[w170,w139,w0,w2,w13],[w139,w258,w1,w2,w13],[w0,w1202,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_216 : LevelN true s2_T 4 s2_d_4_216 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 12 [5617752506436482372,9162]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_217 : List (List Nat) := [[w0,w883,w1,w2,w55],[w871,w0,w1,w2,w55],[w0,w1,w1203,w2,w13],[w0,w1,w1203,w198,w13],[w0,w1,w1203,w13],[w36,w0,w1,w37,w55],[w36,w0,w2,w37,w55],[w0,w1,w2,w821,w55],[w674,w0,w1,w2,w55],[w671,w0,w1,w2,w37],[w673,w0,w1,w199,w13],[w35,w0,w1,w13,w55],[w35,w0,w2,w13,w55],[w1112,w0,w1,w2,w55],[w38,w0,w1,w198,w37],[w38,w0,w1,w393,w198],[w940,w0,w1,w2,w55],[w35,w0,w1,w2,w55],[w38,w0,w1,w61,w13],[w38,w377,w0,w1,w13],[w36,w35,w0,w1,w55],[w35,w0,w1,w55],[w38,w200,w0,w1,w61],[w38,w200,w377,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_217 : LevelN true s2_T 4 s2_d_4_217 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 30 [3620688699085636864,4104852565263601140,1463089632559906291,17628178675896829151,66021215489186365]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_218 : List (List Nat) := [[w36,w35,w0,w2,w55],[w35,w0,w2,w55],[w38,w200,w1,w61,w13],[w38,w200,w377,w1,w13],[w39,w0,w1,w198,w13],[w36,w0,w1,w18,w55],[w0,w1,w199,w2,w55],[w0,w1,w199,w55],[w0,w1,w2,w198,w150],[w39,w0,w1,w13,w55],[w0,w267,w1,w198,w13],[w36,w0,w1204,w1,w13],[w1029,w0,w1,w2,w55],[w36,w0,w1,w198,w150],[w0,w1,w198,w150],[w36,w0,w1,w393,w198],[w39,w0,w1,w2,w55],[w39,w0,w1,w55],[w380,w1,w2,w198,w13],[w0,w1,w2,w198,w233],[w0,w1,w2,w508,w55],[w257,w0,w1,w2,w55],[w0,w1,w2,w259,w55],[w172,w0,w1,w2,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_218 : LevelN true s2_T 4 s2_d_4_218 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 17 [17562032231390159839,11496069124394542157,17317821303912238591,31820882]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_219 : List (List Nat) := [[w170,w0,w1,w198,w13],[w170,w0,w1,w2,w55],[w170,w0,w2,w55],[w0,w207,w1,w2,w55],[w208,w0,w1,w2,w55],[w0,w1,w1026,w198,w13],[w671,w0,w80,w2,w55],[w380,w1092,w1,w198,w13],[w380,w1,w198,w13],[w673,w0,w1092,w1,w13],[w671,w0,w1,w2,w1205],[w193,w1,w198,w13],[w0,w1,w194,w55],[w1182,w820,w0,w1,w2],[w673,w0,w1,w198,w233],[w0,w1,w198,w233],[w673,w0,w1,w393,w198],[w0,w267,w1,w2,w55],[w268,w0,w1,w198,w13],[w36,w0,w1,w2,w6],[w36,w0,w1,w491,w2],[w377,w0,w1,w198,w13],[w36,w0,w171,w2,w55],[w0,w1,w434,w198,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_219 : LevelN true s2_T 4 s2_d_4_219 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 25 [16178887374285631717,17778204739798792433,10046958618345761677,365289620197]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_220 : List (List Nat) := [[w451,w0,w1,w2,w55],[w0,w270,w1,w2,w55],[w0,w437,w198,w13],[w271,w0,w1,w2,w55],[w271,w1,w2,w55],[w202,w0,w1,w2,w55],[w202,w1,w2,w55],[w333,w0,w1,w198,w13],[w333,w0,w198,w13],[w0,w1019,w1,w2,w37],[w1028,w0,w1,w2,w37],[w0,w1,w199,w1203,w13],[w35,w0,w1,w37,w13],[w35,w0,w2,w37,w13],[w38,w0,w1,w199,w37],[w1113,w0,w1,w199,w13],[w38,w0,w1,w393,w199],[w0,w1,w199,w941,w13],[w35,w0,w1,w2,w37],[w38,w0,w1,w1206,w13],[w38,w3,w0,w1,w13],[w36,w35,w0,w1,w37],[w35,w0,w1,w37],[w38,w200,w0,w1,w1206]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_220 : LevelN true s2_T 4 s2_d_4_220 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 32 [6144187652901576180,631349361476195135,1438466373234279647,18066435483876672735,16089740774377247821,2609771939]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_221 : List (List Nat) := [[w38,w200,w3,w0,w1],[w36,w35,w0,w2,w37],[w35,w0,w2,w37],[w38,w200,w1,w1206,w13],[w38,w200,w3,w1,w13],[w0,w1,w199,w56,w13],[w14,w36,w0,w1,w37],[w452,w1,w199,w2,w13],[w0,w1,w199,w2,w295],[w0,w1,w199,w2,w37],[w0,w1,w199,w37],[w38,w0,w1,w2,w885],[w0,w1,w199,w1207,w13],[w0,w267,w1,w199,w13],[w39,w0,w1,w2,w37],[w39,w0,w1,w37],[w172,w0,w1,w2,w37],[w170,w0,w1,w199,w13],[w881,w0,w1,w2,w37],[w0,w258,w1,w199,w13],[w0,w296,w2,w37],[w0,w207,w1,w2,w37],[w208,w0,w1,w2,w37],[w0,w258,w1,w2,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_221 : LevelN true s2_T 4 s2_d_4_221 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 22 [5620386731610282207,11808170551767523077,5711702312257321464,8531796675371792243]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_222 : List (List Nat) := [[w285,w0,w1,w2,w37],[w0,w207,w1,w199,w13],[w0,w1,w362,w2,w37],[w0,w281,w199,w13],[w363,w0,w1,w2,w37],[w363,w1,w2,w37],[w0,w435,w1,w2,w37],[w87,w0,w1,w2,w37],[w257,w200,w1,w199,w13],[w0,w267,w1,w2,w37],[w268,w0,w1,w199,w13],[w36,w0,w1,w2,w376],[w0,w1,w199,w1206,w13],[w36,w0,w64,w1,w2],[w363,w1,w199,w13],[w1153,w0,w1,w2,w821],[w452,w1,w199,w676,w13],[w452,w1,w199,w13],[w83,w0,w2,w37,w821],[w674,w0,w1,w2,w821],[w674,w0,w1,w37,w361],[w0,w1,w199,w295],[w674,w0,w1,w199,w37],[w674,w1208,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_222 : LevelN true s2_T 4 s2_d_4_222 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 28 [4628212636050533876,238440701369479267,4558866845565181726,17734711024605076978,7309]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_223 : List (List Nat) := [[w0,w1,w199,w275],[w0,w192,w1,w2,w37],[w0,w214,w199,w13],[w193,w0,w1,w2,w37],[w193,w1,w2,w37],[w38,w470,w0,w2,w13],[w38,w10,w0,w2,w13],[w35,w0,w1,w2,w150],[w35,w0,w1,w393,w2],[w7,w36,w1,w2,w13],[w10,w200,w0,w2,w13],[w38,w14,w0,w1,w56],[w0,w1,w2,w376,w150],[w38,w356,w1,w56,w13],[w38,w39,w0,w1,w22],[w39,w377,w0,w1,w13],[w38,w39,w258,w1,w13],[w38,w82,w0,w1,w56],[w38,w82,w39,w0,w1],[w38,w470,w200,w0,w2],[w38,w10,w200,w0,w2],[w38,w470,w82,w0,w2],[w38,w10,w82,w0,w2],[w38,w82,w0,w1,w61]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_223 : LevelN true s2_T 4 s2_d_4_223 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 47 [17826382980588298086,16137327616152554125,17821809011701185092,4993919509638112589,2834135622996088031,5618725278601573158,6115661304925052805,9605614681012145657,17966230847702148063,16115372585148943245,10230864299086967620,173334427]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_224 : List (List Nat) := [[w38,w82,w3,w0,w1],[w35,w0,w267,w1,w13],[w35,w643,w0,w1,w13],[w35,w0,w1,w13,w150],[w35,w0,w1,w150],[w35,w0,w1,w393,w13],[w35,w0,w1,w393],[w7,w36,w35,w1,w13],[w10,w200,w82,w0,w2],[w36,w35,w0,w1,w6],[w36,w35,w0,w64,w1],[w38,w39,w0,w1,w407],[w38,w268,w0,w1,w56],[w38,w39,w0,w1,w56],[w1112,w36,w0,w1,w13],[w38,w1209,w0,w1,w2],[w36,w1209,w0,w1,w13],[w38,w1146,w0,w1,w2],[w38,w82,w1,w56,w13],[w38,w82,w39,w1,w13],[w38,w470,w200,w2,w13],[w38,w10,w200,w2,w13],[w38,w470,w82,w2,w13],[w38,w10,w82,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_224 : LevelN true s2_T 4 s2_d_4_224 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 42 [18182403565392144607,16094244339292552333,4464373312504331860,7268780446707933018,1607221382038769136,18105841620106626271,8709933701688982669,15820571652705504752,5616181336930936031,7268787318517456694,2760131822803893747,17610446714436892895,24292551198471245]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_225 : List (List Nat) := [[w38,w82,w1,w61,w13],[w38,w82,w3,w1,w13],[w35,w0,w267,w2,w13],[w35,w643,w0,w2,w13],[w35,w0,w2,w13,w150],[w35,w0,w2,w150],[w35,w0,w393,w2,w13],[w35,w0,w393,w2],[w7,w36,w35,w2,w13],[w10,w200,w82,w2,w13],[w36,w35,w0,w2,w6],[w36,w35,w0,w64,w2],[w38,w1,w407,w56,w13],[w38,w268,w39,w1,w13],[w38,w39,w1,w56,w13],[w1112,w0,w1,w2,w1205],[w1113,w0,w1,w2,w150],[w1113,w0,w1,w393,w2],[w1113,w0,w1210,w1,w13],[w1113,w0,w1,w2,w1211],[w1184,w0,w1,w393,w2],[w38,w0,w1,w1212,w2],[w39,w0,w1077,w1,w13],[w38,w1213,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_225 : LevelN true s2_T 4 s2_d_4_225 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 33 [17489974714661976287,16095176732685846093,9047160338595313827,5617788498325578719,7268658400884744070,11352998812319108601,630878496058459359,229308283041985]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_226 : List (List Nat) := [[w38,w465,w0,w1,w2],[w170,w934,w0,w2,w13],[w0,w1214,w1,w2,w13],[w1215,w0,w1,w2,w13],[w1084,w258,w1,w2,w13],[w1216,w0,w1,w2,w13],[w0,w1217,w1,w2,w13],[w38,w1,w1218,w2,w13],[w39,w0,w1,w205,w13],[w0,w267,w1,w2,w282],[w0,w206,w1,w56,w13],[w0,w206,w1,w407,w13],[w1219,w0,w1,w2,w13],[w1219,w0,w407,w2,w13],[w1219,w0,w2,w13],[w0,w1220,w1,w2,w13],[w0,w1220,w1,w56,w13],[w0,w1220,w1,w13],[w0,w1,w1221,w2,w13],[w39,w0,w1,w1221,w13],[w0,w1,w1221,w13],[w1222,w0,w1,w2,w13],[w0,w267,w2,w259,w13],[w606,w267,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_226 : LevelN true s2_T 4 s2_d_4_226 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 17 [161396071138616543,1041143465647654879]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_227 : List (List Nat) := [[w0,w1223,w1,w2,w150],[w1154,w0,w1,w56,w13],[w606,w267,w1,w2,w150],[w605,w0,w407,w56,w13],[w0,w1224,w1,w2,w13],[w608,w267,w1,w2,w13],[w1225,w0,w1,w393,w2],[w39,w0,w407,w607,w13],[w608,w267,w1,w393,w2],[w0,w267,w2,w256,w13],[w0,w267,w1,w718,w13],[w1226,w0,w1,w2,w13],[w257,w1,w407,w2,w13],[w172,w267,w1,w2,w13],[w0,w1227,w1,w2,w13],[w208,w267,w1,w2,w13],[w39,w0,w1,w189,w13],[w268,w0,w1,w189,w13],[w0,w1,w190,w56,w13],[w268,w0,w1,w190,w13],[w268,w1219,w0,w2,w13],[w0,w1,w1221,w56,w13],[w39,w0,w1220,w1,w13],[w1228,w0,w1,w56,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_227 : LevelN true s2_T 4 s2_d_4_227 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 11 [4409631820873978959]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_228 : List (List Nat) := [[w605,w268,w0,w2,w13],[w1146,w0,w1,w2,w150],[w268,w0,w814,w56,w13],[w605,w268,w0,w56,w13],[w268,w207,w1,w2,w13],[w39,w0,w1,w1229,w13],[w268,w0,w607,w2,w13],[w268,w39,w0,w607,w13],[w608,w643,w1,w393,w2],[w344,w643,w0,w2,w13],[w268,w0,w1,w2,w150],[w118,w643,w0,w1,w13],[w268,w0,w1,w393,w2],[w0,w1,w2,w1230,w13],[w170,w268,w0,w2,w13],[w268,w0,w358,w2,w13],[w1231,w0,w1,w2,w13],[w268,w208,w1,w2,w13],[w0,w1075,w1,w2,w150],[w1073,w0,w1,w2,w150],[w1232,w0,w1,w2,w13],[w1232,w0,w1,w56,w13],[w1232,w0,w1,w13],[w0,w1,w607,w56,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_228 : LevelN true s2_T 4 s2_d_4_228 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 12 [10733643748549181]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_229 : List (List Nat) := [[w608,w0,w1,w2,w150],[w39,w0,w814,w1,w13],[w605,w39,w0,w1,w13],[w36,w0,w1,w56,w150],[w0,w907,w1,w56,w13],[w0,w1,w2,w56,w150],[w39,w0,w1,w13,w150],[w36,w0,w1233,w1,w13],[w955,w0,w1,w2,w150],[w0,w1,w56,w150],[w36,w0,w1,w393,w56],[w39,w0,w1,w150],[w0,w1050,w2,w13,w150],[w213,w0,w1,w13,w150],[w0,w1,w2,w508,w150],[w257,w0,w1,w2,w150],[w986,w0,w1,w56,w13],[w285,w0,w1,w56,w13],[w0,w207,w1,w2,w150],[w208,w0,w1,w2,w150],[w0,w258,w1,w2,w150],[w285,w0,w1,w2,w150],[w208,w0,w1,w56,w13],[w208,w1,w56,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_229 : LevelN true s2_T 4 s2_d_4_229 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 20 [3692183076344050197,1083079903372337973]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_230 : List (List Nat) := [[w606,w0,w1050,w2,w150],[w0,w1050,w2,w150],[w73,w814,w1,w56,w13],[w605,w0,w814,w1,w13],[w606,w0,w1,w2,w1211],[w333,w0,w2,w150],[w0,w1,w143,w150],[w1184,w1234,w0,w1,w2],[w605,w0,w1,w56,w150],[w605,w0,w1,w360,w56],[w213,w0,w1,w150],[w202,w0,w1,w2,w150],[w202,w1,w2,w150],[w333,w0,w1,w56,w13],[w333,w0,w56,w13],[w0,w79,w1,w2,w150],[w927,w0,w1,w2,w150],[w0,w270,w1,w2,w150],[w0,w437,w56,w13],[w271,w0,w1,w2,w150],[w271,w1,w2,w150],[w39,w0,w1,w991,w13],[w39,w0,w1235,w1,w13],[w39,w1232,w0,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_230 : LevelN true s2_T 4 s2_d_4_230 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 32 [1290245118845064271,4430654589163663905,17371710734757392867,16082659089308531565,112456168321767]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_231 : List (List Nat) := [[w1146,w39,w0,w1,w13],[w906,w0,w1,w393,w2],[w431,w0,w393,w2,w13],[w39,w0,w116,w1,w2],[w257,w39,w0,w1,w13],[w257,w39,w1,w13],[w39,w0,w1,w259,w13],[w257,w0,w1,w393,w2],[w39,w172,w0,w1,w13],[w39,w0,w414,w1,w13],[w170,w39,w0,w1,w13],[w39,w0,w1,w296,w13],[w39,w0,w702,w1,w13],[w39,w0,w1080,w1,w13],[w78,w39,w0,w1,w13],[w462,w39,w0,w1,w13],[w39,w0,w1,w214,w13],[w39,w0,w214,w13],[w39,w0,w421,w1,w13],[w39,w0,w421,w13],[w39,w270,w1,w13],[w1155,w0,w1,w607,w13],[w608,w0,w1,w1236,w2],[w39,w75,w1,w607,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_231 : LevelN true s2_T 4 s2_d_4_231 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 18 [16078382167458001202,10228499447391596256,8669]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_232 : List (List Nat) := [[w431,w0,w393,w1236,w2],[w431,w0,w393,w2],[w39,w0,w1,w297],[w1154,w1039,w0,w1,w13],[w608,w0,w1,w393,w198],[w608,w0,w1,w393,w1237],[w39,w0,w116,w1],[w39,w0,w1,w281,w13],[w39,w0,w281,w13],[w363,w0,w1,w393,w2],[w363,w1,w393,w2],[w1146,w1155,w0,w1,w13],[w1238,w0,w1,w2,w13],[w1239,w0,w1,w2,w13],[w257,w1240,w1,w2,w13],[w465,w36,w0,w1,w13],[w450,w200,w1,w2,w13],[w1241,w0,w1,w2,w13],[w0,w1242,w1,w2,w13],[w208,w1,w2,w1016,w13],[w36,w1104,w0,w2,w13],[w257,w1,w362,w2,w13],[w0,w362,w2,w259,w13],[w0,w281,w2,w508,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_232 : LevelN true s2_T 4 s2_d_4_232 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 33 [4503025836367945599,18437982579001776351,4464037266057557037,16082482770468893554,13149937066943983219,3]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_233 : List (List Nat) := [[w362,w2,w259,w13],[w363,w1,w2,w508,w13],[w363,w1,w2,w259,w13],[w1243,w0,w1,w2,w13],[w1243,w0,w2,w259,w13],[w1243,w0,w2,w13],[w1244,w0,w1,w2,w13],[w0,w1245,w1,w2,w13],[w452,w1,w2,w508,w13],[w87,w1,w2,w508,w13],[w257,w1213,w1,w2,w13],[w0,w296,w18,w2,w259],[w285,w1,w2,w508,w13],[w208,w1,w2,w508,w13],[w465,w0,w1,w2,w508],[w170,w0,w18,w2,w259],[w465,w0,w1,w2,w259],[w1246,w0,w1,w18,w2],[w172,w1,w2,w508,w13],[w257,w435,w1,w2,w13],[w257,w1247,w1,w2,w13],[w257,w1,w1076,w2,w13],[w257,w258,w1,w18,w13],[w257,w258,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_233 : LevelN true s2_T 4 s2_d_4_233 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 10 [16100507193578565639,8112961031]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_234 : List (List Nat) := [[w14,w257,w0,w1,w22],[w14,w257,w258,w1,w13],[w257,w0,w258,w1,w13],[w257,w258,w1,w13],[w14,w257,w285,w1,w13],[w257,w207,w1,w2,w13],[w257,w465,w0,w1,w2],[w0,w1,w18,w2,w376],[w257,w356,w1,w18,w13],[w257,w465,w0,w1,w13],[w257,w356,w1,w2,w13],[w1248,w0,w1,w13,w22],[w257,w0,w1,w1206,w13],[w0,w1,w2,w376,w22],[w257,w172,w1,w13,w22],[w257,w356,w0,w1,w13],[w257,w356,w1,w13,w22],[w257,w356,w1,w13],[w14,w0,w1,w296,w18],[w465,w0,w1,w2,w13],[w465,w0,w1,w2],[w14,w170,w0,w1,w18],[w465,w172,w0,w1,w2],[w465,w170,w0,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_234 : LevelN true s2_T 4 s2_d_4_234 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 10 [17911624103734079715,16079906730818898221,488]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_235 : List (List Nat) := [[w465,w172,w0,w1,w13],[w465,w170,w0,w1,w2],[w170,w0,w1,w2,w376],[w0,w1249,w1,w18,w13],[w1250,w0,w1,w13,w22],[w1248,w465,w0,w1,w2],[w465,w0,w1249,w1,w2],[w1246,w465,w0,w1,w13],[w465,w1250,w0,w1,w2],[w1248,w465,w0,w1,w13],[w465,w0,w1249,w1,w13],[w1246,w465,w0,w1,w2],[w465,w1250,w0,w1,w13],[w172,w1,w429,w2,w13],[w450,w356,w1,w2,w13],[w208,w172,w1,w13,w22],[w1251,w0,w1,w2,w13],[w172,w0,w359,w2,w13],[w333,w172,w0,w2,w13],[w1251,w0,w414,w2,w13],[w1251,w0,w2,w13],[w172,w359,w1,w2,w13],[w172,w359,w2,w13],[w1252,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_235 : LevelN true s2_T 4 s2_d_4_235 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 9 [16133932318818598387,155399]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_236 : List (List Nat) := [[w333,w0,w414,w2,w13],[w0,w1253,w1,w2,w13],[w172,w79,w1,w2,w13],[w172,w207,w1,w2,w13],[w172,w258,w1,w2,w13],[w170,w0,w359,w2,w13],[w170,w1028,w0,w2,w13],[w170,w1251,w0,w2,w13],[w170,w420,w0,w2,w13],[w170,w0,w171,w2,w22],[w170,w0,w702,w2,w13],[w170,w0,w171,w2,w13],[w14,w170,w0,w358,w2],[w14,w170,w0,w171,w2],[w170,w0,w171,w1,w2],[w170,w0,w171,w2],[w14,w208,w0,w1,w22],[w0,w883,w296,w2,w13],[w1254,w0,w1,w2,w13],[w1254,w258,w1,w2,w13],[w1254,w1,w2,w13],[w1255,w0,w1,w2,w13],[w0,w1256,w1,w2,w13],[w271,w258,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_236 : LevelN true s2_T 4 s2_d_4_236 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 13 [2369753589567655504,48]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_237 : List (List Nat) := [[w1257,w0,w1,w2,w13],[w422,w258,w1,w2,w13],[w78,w0,w358,w2,w13],[w0,w1258,w1,w2,w13],[w451,w258,w1,w2,w13],[w462,w0,w171,w2,w13],[w465,w0,w258,w1,w2],[w465,w0,w258,w1,w13],[w14,w208,w258,w1,w13],[w14,w377,w0,w1,w13],[w208,w258,w1,w2,w13],[w14,w0,w358,w296,w2],[w14,w0,w171,w296,w2],[w208,w0,w258,w1,w13],[w208,w258,w1,w13],[w14,w0,w1,w1259,w2],[w14,w0,w1,w491,w2],[w377,w0,w258,w1,w13],[w285,w1,w214,w2,w13],[w208,w192,w1,w2,w13],[w285,w0,w214,w2,w13],[w285,w214,w2,w13],[w193,w207,w1,w2,w13],[w193,w702,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_237 : LevelN true s2_T 4 s2_d_4_237 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 11 [9074779497623924208,17352156668668469170,1608]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_238 : List (List Nat) := [[w285,w1254,w1,w2,w13],[w285,w270,w1,w2,w13],[w380,w207,w1,w2,w13],[w431,w0,w702,w2,w13],[w285,w1,w85,w2,w13],[w208,w1,w1218,w2,w13],[w465,w285,w0,w1,w2],[w465,w285,w0,w1,w13],[w14,w1250,w0,w1,w13],[w14,w208,w285,w1,w13],[w285,w207,w1,w2,w13],[w0,w207,w437,w2,w13],[w271,w0,w358,w2,w13],[w271,w1,w358,w2,w13],[w271,w358,w2,w13],[w1260,w0,w1,w2,w13],[w1260,w207,w1,w2,w13],[w1260,w1,w2,w13],[w465,w0,w207,w1,w13],[w465,w0,w207,w1,w2],[w208,w1235,w1,w2,w13],[w208,w1260,w1,w2,w13],[w465,w208,w0,w1,w13],[w465,w208,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_238 : LevelN true s2_T 4 s2_d_4_238 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 8 [1037111130092724070,5]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_d_4_239 : List (List Nat) := [[w208,w377,w0,w1,w13],[w14,w1246,w0,w1,w2],[w14,w1248,w0,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4_239 : LevelN true s2_T 4 s2_d_4_239 := levelStep_fast (nl := 1134) (nx := s2_x_3) (decHints s2_P 3 [484495]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_d_4 : List (List Nat) := (((((((s2_d_4_0 ++ (s2_d_4_1 ++ s2_d_4_2)) ++ ((s2_d_4_3 ++ s2_d_4_4) ++ (s2_d_4_5 ++ s2_d_4_6))) ++ (((s2_d_4_7 ++ s2_d_4_8) ++ (s2_d_4_9 ++ s2_d_4_10)) ++ ((s2_d_4_11 ++ s2_d_4_12) ++ (s2_d_4_13 ++ s2_d_4_14)))) ++ (((s2_d_4_15 ++ (s2_d_4_16 ++ s2_d_4_17)) ++ ((s2_d_4_18 ++ s2_d_4_19) ++ (s2_d_4_20 ++ s2_d_4_21))) ++ (((s2_d_4_22 ++ s2_d_4_23) ++ (s2_d_4_24 ++ s2_d_4_25)) ++ ((s2_d_4_26 ++ s2_d_4_27) ++ (s2_d_4_28 ++ s2_d_4_29))))) ++ ((((s2_d_4_30 ++ (s2_d_4_31 ++ s2_d_4_32)) ++ ((s2_d_4_33 ++ s2_d_4_34) ++ (s2_d_4_35 ++ s2_d_4_36))) ++ (((s2_d_4_37 ++ s2_d_4_38) ++ (s2_d_4_39 ++ s2_d_4_40)) ++ ((s2_d_4_41 ++ s2_d_4_42) ++ (s2_d_4_43 ++ s2_d_4_44)))) ++ (((s2_d_4_45 ++ (s2_d_4_46 ++ s2_d_4_47)) ++ ((s2_d_4_48 ++ s2_d_4_49) ++ (s2_d_4_50 ++ s2_d_4_51))) ++ (((s2_d_4_52 ++ s2_d_4_53) ++ (s2_d_4_54 ++ s2_d_4_55)) ++ ((s2_d_4_56 ++ s2_d_4_57) ++ (s2_d_4_58 ++ s2_d_4_59)))))) ++ (((((s2_d_4_60 ++ (s2_d_4_61 ++ s2_d_4_62)) ++ ((s2_d_4_63 ++ s2_d_4_64) ++ (s2_d_4_65 ++ s2_d_4_66))) ++ (((s2_d_4_67 ++ s2_d_4_68) ++ (s2_d_4_69 ++ s2_d_4_70)) ++ ((s2_d_4_71 ++ s2_d_4_72) ++ (s2_d_4_73 ++ s2_d_4_74)))) ++ (((s2_d_4_75 ++ (s2_d_4_76 ++ s2_d_4_77)) ++ ((s2_d_4_78 ++ s2_d_4_79) ++ (s2_d_4_80 ++ s2_d_4_81))) ++ (((s2_d_4_82 ++ s2_d_4_83) ++ (s2_d_4_84 ++ s2_d_4_85)) ++ ((s2_d_4_86 ++ s2_d_4_87) ++ (s2_d_4_88 ++ s2_d_4_89))))) ++ ((((s2_d_4_90 ++ (s2_d_4_91 ++ s2_d_4_92)) ++ ((s2_d_4_93 ++ s2_d_4_94) ++ (s2_d_4_95 ++ s2_d_4_96))) ++ (((s2_d_4_97 ++ s2_d_4_98) ++ (s2_d_4_99 ++ s2_d_4_100)) ++ ((s2_d_4_101 ++ s2_d_4_102) ++ (s2_d_4_103 ++ s2_d_4_104)))) ++ (((s2_d_4_105 ++ (s2_d_4_106 ++ s2_d_4_107)) ++ ((s2_d_4_108 ++ s2_d_4_109) ++ (s2_d_4_110 ++ s2_d_4_111))) ++ (((s2_d_4_112 ++ s2_d_4_113) ++ (s2_d_4_114 ++ s2_d_4_115)) ++ ((s2_d_4_116 ++ s2_d_4_117) ++ (s2_d_4_118 ++ s2_d_4_119))))))) ++ ((((((s2_d_4_120 ++ (s2_d_4_121 ++ s2_d_4_122)) ++ ((s2_d_4_123 ++ s2_d_4_124) ++ (s2_d_4_125 ++ s2_d_4_126))) ++ (((s2_d_4_127 ++ s2_d_4_128) ++ (s2_d_4_129 ++ s2_d_4_130)) ++ ((s2_d_4_131 ++ s2_d_4_132) ++ (s2_d_4_133 ++ s2_d_4_134)))) ++ (((s2_d_4_135 ++ (s2_d_4_136 ++ s2_d_4_137)) ++ ((s2_d_4_138 ++ s2_d_4_139) ++ (s2_d_4_140 ++ s2_d_4_141))) ++ (((s2_d_4_142 ++ s2_d_4_143) ++ (s2_d_4_144 ++ s2_d_4_145)) ++ ((s2_d_4_146 ++ s2_d_4_147) ++ (s2_d_4_148 ++ s2_d_4_149))))) ++ ((((s2_d_4_150 ++ (s2_d_4_151 ++ s2_d_4_152)) ++ ((s2_d_4_153 ++ s2_d_4_154) ++ (s2_d_4_155 ++ s2_d_4_156))) ++ (((s2_d_4_157 ++ s2_d_4_158) ++ (s2_d_4_159 ++ s2_d_4_160)) ++ ((s2_d_4_161 ++ s2_d_4_162) ++ (s2_d_4_163 ++ s2_d_4_164)))) ++ (((s2_d_4_165 ++ (s2_d_4_166 ++ s2_d_4_167)) ++ ((s2_d_4_168 ++ s2_d_4_169) ++ (s2_d_4_170 ++ s2_d_4_171))) ++ (((s2_d_4_172 ++ s2_d_4_173) ++ (s2_d_4_174 ++ s2_d_4_175)) ++ ((s2_d_4_176 ++ s2_d_4_177) ++ (s2_d_4_178 ++ s2_d_4_179)))))) ++ (((((s2_d_4_180 ++ (s2_d_4_181 ++ s2_d_4_182)) ++ ((s2_d_4_183 ++ s2_d_4_184) ++ (s2_d_4_185 ++ s2_d_4_186))) ++ (((s2_d_4_187 ++ s2_d_4_188) ++ (s2_d_4_189 ++ s2_d_4_190)) ++ ((s2_d_4_191 ++ s2_d_4_192) ++ (s2_d_4_193 ++ s2_d_4_194)))) ++ (((s2_d_4_195 ++ (s2_d_4_196 ++ s2_d_4_197)) ++ ((s2_d_4_198 ++ s2_d_4_199) ++ (s2_d_4_200 ++ s2_d_4_201))) ++ (((s2_d_4_202 ++ s2_d_4_203) ++ (s2_d_4_204 ++ s2_d_4_205)) ++ ((s2_d_4_206 ++ s2_d_4_207) ++ (s2_d_4_208 ++ s2_d_4_209))))) ++ ((((s2_d_4_210 ++ (s2_d_4_211 ++ s2_d_4_212)) ++ ((s2_d_4_213 ++ s2_d_4_214) ++ (s2_d_4_215 ++ s2_d_4_216))) ++ (((s2_d_4_217 ++ s2_d_4_218) ++ (s2_d_4_219 ++ s2_d_4_220)) ++ ((s2_d_4_221 ++ s2_d_4_222) ++ (s2_d_4_223 ++ s2_d_4_224)))) ++ (((s2_d_4_225 ++ (s2_d_4_226 ++ s2_d_4_227)) ++ ((s2_d_4_228 ++ s2_d_4_229) ++ (s2_d_4_230 ++ s2_d_4_231))) ++ (((s2_d_4_232 ++ s2_d_4_233) ++ (s2_d_4_234 ++ s2_d_4_235)) ++ ((s2_d_4_236 ++ s2_d_4_237) ++ (s2_d_4_238 ++ s2_d_4_239))))))))
set_option maxRecDepth 16384 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_4_0 (LevelN_append s2_l_4_1 s2_l_4_2)) (LevelN_append (LevelN_append s2_l_4_3 s2_l_4_4) (LevelN_append s2_l_4_5 s2_l_4_6))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_7 s2_l_4_8) (LevelN_append s2_l_4_9 s2_l_4_10)) (LevelN_append (LevelN_append s2_l_4_11 s2_l_4_12) (LevelN_append s2_l_4_13 s2_l_4_14)))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_15 (LevelN_append s2_l_4_16 s2_l_4_17)) (LevelN_append (LevelN_append s2_l_4_18 s2_l_4_19) (LevelN_append s2_l_4_20 s2_l_4_21))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_22 s2_l_4_23) (LevelN_append s2_l_4_24 s2_l_4_25)) (LevelN_append (LevelN_append s2_l_4_26 s2_l_4_27) (LevelN_append s2_l_4_28 s2_l_4_29))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_4_30 (LevelN_append s2_l_4_31 s2_l_4_32)) (LevelN_append (LevelN_append s2_l_4_33 s2_l_4_34) (LevelN_append s2_l_4_35 s2_l_4_36))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_37 s2_l_4_38) (LevelN_append s2_l_4_39 s2_l_4_40)) (LevelN_append (LevelN_append s2_l_4_41 s2_l_4_42) (LevelN_append s2_l_4_43 s2_l_4_44)))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_45 (LevelN_append s2_l_4_46 s2_l_4_47)) (LevelN_append (LevelN_append s2_l_4_48 s2_l_4_49) (LevelN_append s2_l_4_50 s2_l_4_51))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_52 s2_l_4_53) (LevelN_append s2_l_4_54 s2_l_4_55)) (LevelN_append (LevelN_append s2_l_4_56 s2_l_4_57) (LevelN_append s2_l_4_58 s2_l_4_59)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_4_60 (LevelN_append s2_l_4_61 s2_l_4_62)) (LevelN_append (LevelN_append s2_l_4_63 s2_l_4_64) (LevelN_append s2_l_4_65 s2_l_4_66))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_67 s2_l_4_68) (LevelN_append s2_l_4_69 s2_l_4_70)) (LevelN_append (LevelN_append s2_l_4_71 s2_l_4_72) (LevelN_append s2_l_4_73 s2_l_4_74)))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_75 (LevelN_append s2_l_4_76 s2_l_4_77)) (LevelN_append (LevelN_append s2_l_4_78 s2_l_4_79) (LevelN_append s2_l_4_80 s2_l_4_81))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_82 s2_l_4_83) (LevelN_append s2_l_4_84 s2_l_4_85)) (LevelN_append (LevelN_append s2_l_4_86 s2_l_4_87) (LevelN_append s2_l_4_88 s2_l_4_89))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_4_90 (LevelN_append s2_l_4_91 s2_l_4_92)) (LevelN_append (LevelN_append s2_l_4_93 s2_l_4_94) (LevelN_append s2_l_4_95 s2_l_4_96))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_97 s2_l_4_98) (LevelN_append s2_l_4_99 s2_l_4_100)) (LevelN_append (LevelN_append s2_l_4_101 s2_l_4_102) (LevelN_append s2_l_4_103 s2_l_4_104)))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_105 (LevelN_append s2_l_4_106 s2_l_4_107)) (LevelN_append (LevelN_append s2_l_4_108 s2_l_4_109) (LevelN_append s2_l_4_110 s2_l_4_111))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_112 s2_l_4_113) (LevelN_append s2_l_4_114 s2_l_4_115)) (LevelN_append (LevelN_append s2_l_4_116 s2_l_4_117) (LevelN_append s2_l_4_118 s2_l_4_119))))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_4_120 (LevelN_append s2_l_4_121 s2_l_4_122)) (LevelN_append (LevelN_append s2_l_4_123 s2_l_4_124) (LevelN_append s2_l_4_125 s2_l_4_126))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_127 s2_l_4_128) (LevelN_append s2_l_4_129 s2_l_4_130)) (LevelN_append (LevelN_append s2_l_4_131 s2_l_4_132) (LevelN_append s2_l_4_133 s2_l_4_134)))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_135 (LevelN_append s2_l_4_136 s2_l_4_137)) (LevelN_append (LevelN_append s2_l_4_138 s2_l_4_139) (LevelN_append s2_l_4_140 s2_l_4_141))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_142 s2_l_4_143) (LevelN_append s2_l_4_144 s2_l_4_145)) (LevelN_append (LevelN_append s2_l_4_146 s2_l_4_147) (LevelN_append s2_l_4_148 s2_l_4_149))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_4_150 (LevelN_append s2_l_4_151 s2_l_4_152)) (LevelN_append (LevelN_append s2_l_4_153 s2_l_4_154) (LevelN_append s2_l_4_155 s2_l_4_156))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_157 s2_l_4_158) (LevelN_append s2_l_4_159 s2_l_4_160)) (LevelN_append (LevelN_append s2_l_4_161 s2_l_4_162) (LevelN_append s2_l_4_163 s2_l_4_164)))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_165 (LevelN_append s2_l_4_166 s2_l_4_167)) (LevelN_append (LevelN_append s2_l_4_168 s2_l_4_169) (LevelN_append s2_l_4_170 s2_l_4_171))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_172 s2_l_4_173) (LevelN_append s2_l_4_174 s2_l_4_175)) (LevelN_append (LevelN_append s2_l_4_176 s2_l_4_177) (LevelN_append s2_l_4_178 s2_l_4_179)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_4_180 (LevelN_append s2_l_4_181 s2_l_4_182)) (LevelN_append (LevelN_append s2_l_4_183 s2_l_4_184) (LevelN_append s2_l_4_185 s2_l_4_186))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_187 s2_l_4_188) (LevelN_append s2_l_4_189 s2_l_4_190)) (LevelN_append (LevelN_append s2_l_4_191 s2_l_4_192) (LevelN_append s2_l_4_193 s2_l_4_194)))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_195 (LevelN_append s2_l_4_196 s2_l_4_197)) (LevelN_append (LevelN_append s2_l_4_198 s2_l_4_199) (LevelN_append s2_l_4_200 s2_l_4_201))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_202 s2_l_4_203) (LevelN_append s2_l_4_204 s2_l_4_205)) (LevelN_append (LevelN_append s2_l_4_206 s2_l_4_207) (LevelN_append s2_l_4_208 s2_l_4_209))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_4_210 (LevelN_append s2_l_4_211 s2_l_4_212)) (LevelN_append (LevelN_append s2_l_4_213 s2_l_4_214) (LevelN_append s2_l_4_215 s2_l_4_216))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_217 s2_l_4_218) (LevelN_append s2_l_4_219 s2_l_4_220)) (LevelN_append (LevelN_append s2_l_4_221 s2_l_4_222) (LevelN_append s2_l_4_223 s2_l_4_224)))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_225 (LevelN_append s2_l_4_226 s2_l_4_227)) (LevelN_append (LevelN_append s2_l_4_228 s2_l_4_229) (LevelN_append s2_l_4_230 s2_l_4_231))) (LevelN_append (LevelN_append (LevelN_append s2_l_4_232 s2_l_4_233) (LevelN_append s2_l_4_234 s2_l_4_235)) (LevelN_append (LevelN_append s2_l_4_236 s2_l_4_237) (LevelN_append s2_l_4_238 s2_l_4_239))))))))
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 5739 = s2_d_4.length := by decide +kernel
def s2_d_5_0 : List (List Nat) := [[w26,w0,w1,w44,w2,w13],[w26,w0,w44,w2,w13],[w26,w0,w1,w2,w500,w13],[w26,w0,w103,w1,w2,w13],[w26,w0,w1,w2,w215,w13],[w26,w0,w329,w1,w2,w13],[w20,w23,w0,w1,w2,w13],[w20,w23,w0,w2,w13],[w20,w0,w1,w2,w109,w13],[w20,w146,w0,w1,w2,w13],[w20,w0,w1,w2,w13,w101],[w20,w148,w0,w1,w2,w13],[w20,w26,w44,w2,w13],[w20,w23,w26,w2,w13],[w20,w26,w1,w2,w65,w13],[w20,w113,w26,w1,w2,w13],[w20,w26,w1,w2,w13,w81],[w20,w200,w26,w1,w2,w13],[w20,w26,w0,w71,w2,w13],[w20,w16,w26,w0,w2,w13],[w20,w0,w1,w2,w13],[w26,w0,w1,w2,w13],[w0,w1,w2,w13],[w503,w26,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_0 : LevelN true s2_T 5 s2_d_5_0 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 223 [12826299752742133915,5408207481829307948,7858570360432040976,37751723401480031,1004594495508472303,2349476604695085953,2315087024090032928,2229317787542580767,12826480484425267830,2321713288421837627,17299933719196737264,2341438731561432606,13549746952310157553,17583398068597687297,2396561705826972215,6985746474185269012,12512399249549942543,505813857488208381,432923912628646926,122966142112695555,4702112062342562306,17222061499711107393,102189843624257889]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_1 : List (List Nat) := [[w20,w26,w1,w2,w500,w13],[w20,w26,w1,w107,w2,w13],[w26,w0,w103,w2,w13],[w20,w26,w1,w2,w13,w104],[w20,w26,w1,w328,w2,w13],[w20,w26,w1,w2,w109,w13],[w20,w1,w2,w109,w13],[w504,w23,w0,w2,w13],[w20,w146,w26,w1,w2,w13],[w20,w26,w1,w2,w13,w101],[w20,w148,w26,w1,w2,w13],[w20,w26,w71,w2,w13],[w20,w16,w26,w2,w13],[w20,w26,w1,w18,w2,w13],[w20,w26,w1,w2,w13,w22],[w14,w20,w26,w1,w2,w13],[w14,w23,w26,w0,w2,w13],[w20,w26,w1,w2,w13],[w20,w0,w44,w2,w13],[w0,w1,w44,w2,w13],[w503,w0,w1,w2,w13],[w20,w0,w1,w2,w500,w13],[w0,w1,w2,w500,w13],[w645,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_1 : LevelN true s2_T 5 s2_d_5_1 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 233 [13848581098958102262,16785705394641444612,1005665282853761311,12894405680482946899,1561803430068642287,17225870684460238612,2258381420058691681,2233668999921476349,7665671150656155814,2144573180135170543,4896550403459206912,508695980864893664,4924703200396512351,17251966013700052081,17374408185229879905,8940121215912243009,15736121481986437345,612289858830912591,2259507317295086415,13123191085604979012,9227136709068243751,4647983124571942976,2234383588416163329,4111790166851469359,5765453107644494434,16154708414209392732,4774116880292032560,16313558950419034113,23136346078048064]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_2 : List (List Nat) := [[w20,w0,w1,w107,w2,w13],[w0,w103,w1,w2,w13],[w591,w0,w1,w2,w13],[w20,w0,w1,w2,w13,w104],[w0,w1,w2,w215,w13],[w593,w0,w1,w2,w13],[w20,w0,w1,w328,w2,w13],[w0,w329,w1,w2,w13],[w20,w0,w1,w2,w65,w13],[w20,w1,w2,w65,w13],[w21,w23,w0,w2,w13],[w20,w113,w0,w1,w2,w13],[w20,w0,w1,w2,w13,w81],[w20,w200,w0,w1,w2,w13],[w20,w0,w76,w1,w2,w13],[w38,w23,w0,w1,w2,w13],[w20,w0,w71,w1,w2,w13],[w20,w0,w71,w2,w13],[w21,w20,w0,w1,w2,w13],[w20,w16,w0,w2,w13],[w20,w0,w1,w18,w2,w13],[w20,w0,w1,w2,w13,w22],[w14,w20,w0,w1,w2,w13],[w14,w23,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_2 : LevelN true s2_T 5 s2_d_5_2 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 256 [148056593771618799,4559632321055161298,878051600296535604,40803989004800270,2797009929195567895,76070259072852066,76005212269011489,10740507868687101792,144435901959045200,17602096158070604002,14065339952973935578,15297767094004096756,5388028027567391730,10710109687958750196,17577672469395763428,17391538787108773133,17397200911267231262,17221832465895694118,7881844007229148513,17930553035728045076,1278004074148681033,4257887347982397711,1014736743516401945,18214279811687977250,13123193607790137092,2230694626502455102,7056892547083666886,4066995659221307356,1147399687183075776,17671666593628811042,3824381890]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_3 : List (List Nat) := [[w504,w0,w1,w2,w13],[w73,w26,w1,w2,w13],[w159,w26,w1,w2,w13],[w146,w26,w0,w1,w2,w13],[w26,w0,w1,w2,w520,w13],[w509,w26,w0,w1,w2,w13],[w515,w0,w1,w2,w109,w13],[w515,w0,w1,w109,w13],[w146,w515,w0,w1,w13],[w515,w0,w1,w2,w13,w101],[w146,w512,w0,w1,w2,w13],[w16,w512,w26,w0,w2,w13],[w16,w515,w26,w0,w2,w13],[w73,w515,w1,w2,w13],[w73,w0,w1,w2,w13],[w73,w1,w2,w13],[w159,w512,w1,w2,w13],[w159,w0,w1,w2,w13],[w146,w0,w1,w2,w13],[w1261,w0,w1,w2,w13],[w515,w0,w1,w2,w13,w517],[w0,w1,w2,w520,w13],[w1262,w0,w1,w2,w13],[w509,w512,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_3 : LevelN true s2_T 5 s2_d_5_3 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 278 [3460987859308134624,2163995036663219215,1080934731927719428,16071006222730857973,16159162303440175488,16161182604692168432,7196995223854904433,17297710456728518704,17244547059498838029,1004549348453728097,17734882820061413623,3816271750910570246,17847615849553256576,17602308281337898526,18145017081177372190,10956683402314118686,9224620021441855711,16180008601680621632,13110102004982628384,11164602628739166272,14479126007786812912,12181661072489759216,578465107641849588,2369016611859284096,977070494483243072,8309986016903700592,1004314842115556352,16100422270952882202,2369016588073365904,7162806982390375456,5782889120093232896,213392048721895158]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_4 : List (List Nat) := [[w509,w0,w1,w2,w13],[w515,w0,w1,w44,w2,w13],[w515,w0,w1,w2,w65,w13],[w515,w0,w1,w2,w13,w81],[w36,w512,w0,w1,w2,w13],[w515,w0,w1,w2,w74,w13],[w515,w0,w1,w2,w13,w19],[w16,w515,w0,w1,w2,w13],[w515,w0,w1,w2,w13,w22],[w14,w512,w0,w1,w2,w13],[w504,w0,w1,w2,w101],[w146,w0,w1,w2,w109,w13],[w0,w1,w2,w109,w13,w101],[w504,w0,w1,w2,w109,w13],[w146,w0,w1,w2,w13,w101],[w26,w0,w44,w2,w109,w13],[w26,w0,w44,w2,w13,w101],[w26,w15,w1,w2,w109,w13],[w26,w15,w1,w109,w13],[w16,w26,w0,w2,w13,w101],[w26,w75,w1,w2,w109,w13],[w26,w75,w1,w2,w13],[w26,w0,w1,w2,w65,w13],[w16,w26,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_4 : LevelN true s2_T 5 s2_d_5_4 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 155 [32478475064705568,7205204283487122244,4618194002786677231,17812143274585881263,17312243715106998046,11561285227799451422,9175799058686636527,10439319806985838325,18018322530130987261,7863095835620323551,1004350055793090304,6561176483932532539,7162606730548289270,17734885821177639135,8209840243342243080,12745128731399479122,18090390566602927933,7074044479920980191,1019817864026066207,17301437720205324046,17290007190975162142,9186232693377926001,2258978384521661947,17225720812465418253,1004350055771052129,15928670062288760891,13677661577137058287,1044]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_5 : List (List Nat) := [[w16,w26,w0,w2,w13],[w26,w0,w1,w2,w74,w13],[w36,w26,w0,w1,w2,w13],[w26,w15,w1,w2,w13,w101],[w16,w26,w0,w2,w109,w13],[w26,w0,w1,w18,w2,w101],[w14,w26,w0,w1,w2,w101],[w26,w0,w1,w529,w2,w13],[w26,w0,w1,w2,w13,w120],[w27,w26,w0,w1,w2,w13],[w531,w26,w0,w1,w2,w13],[w26,w0,w1,w2,w109,w13],[w0,w1,w44,w2,w109,w13],[w0,w44,w2,w13,w101],[w15,w0,w1,w2,w109,w13],[w15,w0,w1,w109,w13],[w15,w1,w2,w109,w13],[w21,w0,w1,w2,w101],[w16,w0,w1,w2,w13,w101],[w16,w0,w2,w13,w101],[w75,w0,w1,w2,w109,w13],[w75,w0,w1,w2,w13],[w75,w1,w2,w109,w13],[w75,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_5 : LevelN true s2_T 5 s2_d_5_5 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 273 [6129755480948657839,17357144398555840351,2233010330713294366,16103291097732480055,3246531692509132224,15335002184516878559,15050771555202895345,11970277336071081461,8209918844340531209,10372649692282375940,3488897662603562480,18414959880918380767,3971880507686288397,211733713817272130,9011134956261209348,1098049225821434079,5124808715630817288,3301384185316319766,16170282144594259750,1012746763803364849,4471508486952444127,2231217913991586015,17296321619413564743,16154505811207673630,8462807985316360256,6156965009143766768,16203931728070778608,6156965850736172799,16128922913626070774,17356591922447082480,4642945069111066725,1005800134653376596,16075158356056032383,17703102566711097840,17703384008653469030,432380752457691483,2332899863831146991,435026306452713552,7430640807359967727,17248893027810221817,8434349635942001,2314276332620480865,10980320154183802358,288757056836399200,17227981621844996591,1798755880149264241,6]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_6 : List (List Nat) := [[w0,w1,w2,w65,w13],[w16,w0,w1,w2,w13],[w84,w0,w1,w2,w109,w13],[w0,w1,w2,w109,w13,w81],[w38,w0,w1,w2,w109,w13],[w36,w0,w1,w2,w13,w101],[w84,w0,w1,w2,w13,w101],[w84,w0,w1,w2,w101],[w38,w0,w1,w2,w101],[w36,w0,w1,w2,w109,w13],[w128,w0,w1,w2,w13,w101],[w128,w0,w1,w2,w13],[w0,w1,w2,w74,w13],[w36,w0,w1,w2,w13],[w15,w0,w1,w2,w13,w101],[w0,w1,w2,w109,w13,w19],[w21,w0,w1,w2,w109,w13],[w16,w0,w1,w2,w109,w13],[w0,w1,w18,w2,w109,w13],[w0,w1,w18,w2,w101],[w14,w0,w1,w2,w109,w13],[w14,w0,w1,w2,w101],[w0,w1,w529,w2,w13,w101],[w0,w1,w529,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_6 : LevelN true s2_T 5 s2_d_5_6 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 315 [12682455687717126322,3558091104868181870,14996417724316457796,8583562238692844015,17595530148624592905,1287860316058026269,8209869600698861058,16000709514247623159,17266345702139490367,17356843766420351089,17305912996554809082,8209813686081259294,16072788715930443686,3316990051532798481,2158423655012495589,6998014797206908865,8209786151881040367,6926550319187214262,9736484289555484720,15785217846170021977,8376942985887027714,4346277385065333073,17375414252150519569,15596509789550536222,2440792796949012975,2158387363413102067,6996745892315199058,2440783532415087087,2158806802906424905,9903960283760489906,17770942280868229473,17721909738183586333,2189085729722165022,2229292424637178079,7430645036408045447,18273108052293941180,18417223244499031838,4995618325165811486,10236110616420969461,7598117044881404127,13823361379020921429,3900644081351874054,58687790191636]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_7 : List (List Nat) := [[w0,w1,w2,w13,w120],[w27,w0,w1,w2,w109,w13],[w27,w0,w1,w2,w13],[w531,w0,w1,w2,w13],[w515,w0,w1,w2,w13],[w26,w138,w1,w2,w13],[w26,w139,w1,w2,w13],[w26,w0,w1,w2,w141,w13],[w26,w0,w1,w2,w140],[w26,w0,w1,w143,w2,w13],[w26,w0,w1,w143,w13],[w504,w146,w0,w1,w2,w13],[w504,w148,w0,w1,w2,w13],[w504,w148,w0,w1,w2],[w504,w113,w26,w1,w2,w13],[w504,w16,w26,w0,w2,w13],[w504,w138,w1,w2,w13],[w138,w0,w1,w2,w13],[w504,w0,w794,w2,w13],[w139,w0,w1,w2,w13],[w504,w0,w1,w2,w141,w13],[w504,w0,w1,w141,w13],[w0,w1,w2,w141,w13],[w0,w1,w2,w140]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_7 : LevelN true s2_T 5 s2_d_5_7 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 351 [2316593893794046175,1905567331629080310,8209893147662508321,4621257156285298681,7156358766985032721,2158673867193585142,4832698859859109123,13987603546416771567,505813848899387475,16163427518873919616,3593665412722647104,16159162167015276553,3593597668521102800,995430147408725515,17223186857794601998,5307244705782721137,626245552283857375,995482923983048179,10019928907408110063,8209780693198503984,2229528384695824330,16125153804233427879,17917323695179643697,18421726818085938974,12042327299587094541,2229483159280885498,18133496473640170919,17956379101889520669,9224931089613579037,1011412019571454016,306033677522255877,5776134863103263494,594722158521294576,433473723375289614,37187615233344770,290836076979634655,6941173270372499935,16088619295348039408,7761706498958380865,6935566644481975141,12353918057837960944,16437562857477764196,1700811231]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_8 : List (List Nat) := [[w1263,w0,w1,w2,w13],[w504,w0,w1,w143,w2,w13],[w504,w0,w1,w143,w13],[w0,w1,w143,w2,w13],[w0,w1,w143,w13],[w0,w1,w2,w109,w13],[w504,w0,w1,w44,w2,w13],[w504,w0,w44,w2,w13],[w504,w0,w1,w2,w65,w13],[w504,w113,w0,w1,w2,w13],[w504,w200,w0,w1,w2,w13],[w504,w0,w1,w2,w74,w13],[w504,w36,w0,w1,w2,w13],[w504,w0,w71,w2,w13],[w504,w16,w0,w1,w2,w13],[w504,w16,w0,w2,w13],[w504,w0,w1,w18,w2,w13],[w504,w88,w0,w1,w2,w13],[w503,w146,w26,w1,w2,w13],[w16,w148,w26,w0,w2,w13],[w1264,w26,w0,w1,w2,w13],[w26,w0,w1,w2,w145,w13],[w118,w26,w0,w1,w2,w13],[w146,w148,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_8 : LevelN true s2_T 5 s2_d_5_8 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 220 [6868128390832996576,16211285136675565672,5800181052783587392,16069408641983230175,4995018933091370065,2049682317252046851,3478219204924349936,4995018943927087184,8209839166022698307,434043276071399196,17294140389269188022,6661368542663776030,17356951380858466799,4623804888501957917,16096586232388997599,18142503686316684369,17475970948312708894,5899508559376201502,5899542209372757502,6205388261545156341,2230519994309886431,17658127700033029815,1006662128553457181,16092651324353666974,17430521504794016097,5989211696690865693,14515646320921506287,16131196903479516918,7886347399582970544,435830876076564308,4919935137658830735,12325771680237419903,7052418973308038915,16102575520666849087,1910455393]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_9 : List (List Nat) := [[w146,w26,w0,w44,w2,w13],[w146,w26,w1,w44,w2,w13],[w146,w26,w15,w1,w2,w13],[w146,w26,w15,w1,w13],[w146,w26,w0,w71,w2,w13],[w16,w146,w26,w0,w2,w13],[w146,w26,w0,w1,w18,w13],[w14,w148,w26,w0,w1,w2],[w146,w0,w1,w2,w65,w13],[w146,w643,w0,w1,w2,w13],[w268,w0,w1,w2,w13],[w146,w0,w1,w2,w74,w13],[w146,w418,w0,w1,w2,w13],[w370,w0,w1,w2,w13],[w1264,w0,w1,w2,w13],[w146,w0,w1,w2,w13,w400],[w0,w1,w2,w145,w13],[w146,w554,w0,w1,w2,w13],[w118,w0,w1,w2,w13],[w146,w0,w1,w44,w2,w13],[w146,w15,w0,w1,w13],[w21,w148,w0,w1,w2,w13],[w21,w148,w0,w1,w2],[w146,w84,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_9 : LevelN true s2_T 5 s2_d_5_9 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 225 [2818678829477884383,18289228526990597617,121842388294380301,17356940094197587726,8205372832185222686,17930834488529450678,18136241762626885406,1761434319851575069,2231940294660452687,12744920903224065943,15366292313265872381,16154447254503497206,2482627111792280097,3884107231328682356,432909673893474836,2451934290269110787,17236246879175708960,17735210982724055153,16113441788426245917,16581962519255347057,4253402390076601960,17542470746789642784,2388934306018617118,17181777102544761379,281226422124546051,9664426826007512110,4347397110268922,17806657065848860900,17308168030193807855,886406350877]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_10 : List (List Nat) := [[w146,w0,w1,w2,w13,w81],[w38,w146,w0,w1,w2,w13],[w36,w148,w0,w1,w2,w13],[w146,w0,w76,w1,w13],[w38,w148,w0,w1,w2,w13],[w38,w148,w0,w1,w2],[w146,w0,w71,w1,w2,w13],[w146,w0,w1,w2,w13,w19],[w21,w146,w0,w1,w2,w13],[w16,w146,w0,w1,w2,w13],[w146,w0,w1,w18,w13],[w146,w0,w1,w2,w13,w22],[w14,w148,w0,w1,w2,w13],[w14,w148,w0,w1,w2],[w149,w26,w0,w1,w2,w13],[w149,w0,w1,w44,w2,w13],[w149,w0,w1,w2,w13],[w26,w15,w1,w44,w2,w13],[w26,w0,w44,w2,w13,w19],[w21,w26,w0,w44,w2,w13],[w16,w26,w0,w44,w2,w13],[w26,w84,w1,w44,w2,w13],[w26,w0,w44,w2,w74,w13],[w38,w26,w1,w44,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_10 : LevelN true s2_T 5 s2_d_5_10 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 217 [5724619531694317301,17806937880052674783,1429925811414228742,17847609121509962223,4615700354778257181,17265127448368848448,2229290471819038577,18406755995516538615,3533107932403106287,585173589505994564,4148342131216290098,16083683707517436399,2130729324678298769,2158342553468834271,3751232677037072311,16111942076777837872,10480421348972638369,2159434299928420083,11923073308775542554,4622953946591387494,1171517408439968000,7363913285722325520,2158386410200454515,17222189317573701434,17516784799579050369,2414474008598649373,17290150303864758751,16094209154886918273,5340693263579092641,16094209162891887106,7646531774287051728,11664120320471376351,1738099288693805096,10100217]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_11 : List (List Nat) := [[w36,w26,w0,w44,w2,w13],[w26,w0,w1,w151,w2,w13],[w26,w0,w1,w2,w647,w13],[w224,w26,w0,w1,w2,w13],[w532,w26,w0,w1,w2,w13],[w149,w26,w0,w44,w2,w13],[w149,w26,w0,w2,w13],[w149,w0,w44,w2,w13],[w149,w0,w2,w13],[w26,w0,w151,w44,w2,w13],[w224,w26,w1,w44,w2,w13],[w26,w0,w100,w44,w2,w13],[w26,w0,w100,w2,w13],[w224,w26,w0,w44,w2,w13],[w532,w26,w1,w2,w13],[w26,w0,w44,w18,w2,w13],[w26,w0,w44,w2,w13,w22],[w14,w26,w0,w44,w2,w13],[w14,w26,w1,w44,w2,w13],[w26,w0,w1,w378,w2,w13],[w26,w0,w378,w2,w13],[w26,w0,w1,w2,w575,w13],[w147,w26,w0,w1,w2,w13],[w26,w15,w1,w2,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_11 : LevelN true s2_T 5 s2_d_5_11 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 201 [17508614497749819138,17238883130683493872,2157349024389183585,371579886296493851,16080979826149643268,162446448202281905,180689194449830926,17300329414408401120,16149942173036448781,2157829918726757872,3004427768522797691,18136522374620295647,18352695708130200349,17420450076781324318,2157789379111495710,9362803434056703804,2160467913817054995,1007031563094908811,2157999239533937389,15956798653359767420,2157471474138347903,10096494095874781141,16126103896874779119,16117290087880719025,2454856942213798849,4331893050213327071,2157268068278780383,2511915646407614540,17933579302922535391,17996911241401269277,1009933960713604381,17428950477764153823,15123038628747515422,306324072454807299,2229419383196868358,2157228194857501512,14847792154689860701,7769236766815715807,1954672435]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_12 : List (List Nat) := [[w16,w26,w0,w71,w2,w13],[w16,w26,w0,w71,w2],[w26,w15,w1,w2,w13,w81],[w36,w26,w0,w71,w2,w13],[w26,w15,w0,w71,w2,w13],[w16,w26,w15,w0,w2,w13],[w26,w15,w0,w1,w13,w22],[w14,w26,w15,w0,w1,w13],[w15,w75,w1,w2,w13],[w26,w15,w1,w378,w2,w13],[w26,w15,w378,w2,w13],[w26,w0,w129,w2,w13],[w159,w26,w0,w71,w2,w13],[w159,w26,w71,w2,w13],[w26,w15,w1,w2,w13,w221],[w147,w26,w0,w71,w2,w13],[w26,w15,w76,w1,w2,w13],[w26,w15,w1,w2,w74,w13],[w38,w26,w0,w71,w2,w13],[w36,w26,w15,w1,w2,w13],[w26,w15,w71,w2,w13],[w26,w15,w1,w2,w13,w19],[w21,w26,w15,w1,w2,w13],[w16,w26,w15,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_12 : LevelN true s2_T 5 s2_d_5_12 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 213 [5395557915920990703,5679566174375039455,5424619811468407835,5568734963469065793,1005377899453993439,17251898319381323676,1004372009790993537,2230528790432440286,17912538606738534984,11393539296326338590,16108244340236911087,2232907867156773857,17967144796747135064,1017238193103298523,2160988370005860831,17224958089708495038,6349776541075912305,1927430620733771533,9362708686716105199,2229528652116189206,644542321201709416,13771433063113945567,17475798268257300959,2837794495972075550,14636701948548607758,5112112308062141250,2229566448516325134,3471700821621493096,10312664742895190511,17799034281502507743,1165852731475001389,6349781321391993311,17274996705496866288,17316074442507380609,7502698356061191949,17674508812087910171,13223113483655045165,16078182657817763669,1006189715599201042,16069813169004081052,16072909392987420017,16091693518826697746,18178813965308457218,6305584080943003422,6853948642735653359,1359832558835150335,2229625421245263351,3314472392555689926,6484078312679464865,3313825654081715327,16073630941638221793,305000929]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_13 : List (List Nat) := [[w16,w26,w15,w2,w13],[w26,w15,w1,w18,w2,w13],[w26,w15,w1,w2,w13,w22],[w26,w15,w1,w13,w22],[w14,w26,w15,w1,w2,w13],[w14,w26,w15,w1,w13],[w14,w26,w0,w71,w2,w13],[w177,w26,w0,w1,w2,w13],[w177,w0,w1,w2,w65,w13],[w177,w0,w1,w2,w13],[w16,w26,w0,w2,w13,w19],[w253,w26,w0,w1,w2,w13],[w16,w26,w0,w2,w65,w13],[w26,w0,w1,w18,w2,w19],[w14,w26,w0,w1,w2,w19],[w26,w0,w1,w332,w2,w13],[w26,w0,w1,w2,w13,w815],[w179,w26,w0,w1,w2,w13],[w796,w26,w0,w1,w2,w13],[w26,w0,w433,w1,w2,w13],[w26,w0,w345,w2,w13],[w26,w15,w1,w2,w13],[w26,w0,w1,w2,w272,w13],[w26,w0,w1,w226,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_13 : LevelN true s2_T 5 s2_d_5_13 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 229 [17591868501074780895,17735983845178561069,12664454144042431021,17924158420349411100,2512887843230244628,16102334744421871098,17957856080820112674,18057216749710836269,11462555986256945453,15429050462367030268,13771430635392208378,9362976486797509103,17232322413144960778,16127722279787239553,17003396328428796194,16114774402946432159,2512794676648016690,16128285251752413690,2161502280544550450,4818574721671094110,17570546533520951793,17830277784337084373,16104922793520385821,3312981227038702338,4818783629052403474,7890638553837215474,2450557294236327170,16068881357824090945,2230481241875806482,4818589986780737720,4818593161341289462,14276121934424190455,12114394452584439289,6593815096050851583,15713867602490965828,2230216529063538438,17601318518004773816,4818576212780696621,16110552321223512141,212845648100392514,2440676925466676738,167442201317412360,76004892573830576,13834202618372545806,17533321516380446574,3310159478318413854,17793967564215234661,9362943501433698078,868140]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_14 : List (List Nat) := [[w21,w113,w26,w1,w2,w13],[w21,w16,w26,w0,w2,w13],[w21,w26,w0,w1,w2,w22],[w21,w88,w26,w0,w1,w2],[w16,w0,w4,w1,w2,w13],[w26,w0,w4,w1,w2,w13],[w0,w4,w1,w2,w13],[w26,w0,w131,w1,w2,w13],[w592,w26,w0,w1,w2,w13],[w26,w0,w1,w2,w154,w13],[w576,w26,w0,w1,w2,w13],[w26,w0,w280,w1,w2,w13],[w16,w113,w26,w0,w2,w13],[w16,w26,w0,w76,w2,w13],[w16,w26,w0,w2,w74,w13],[w38,w113,w26,w1,w2,w13],[w36,w16,w26,w0,w2,w13],[w16,w26,w0,w1,w18,w2],[w14,w16,w26,w0,w1,w2],[w16,w26,w0,w4,w2,w13],[w16,w0,w4,w2,w13],[w26,w0,w4,w2,w13],[w0,w4,w2,w13],[w591,w16,w26,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_14 : LevelN true s2_T 5 s2_d_5_14 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 227 [8210021996830687727,16081371237149962099,14780244785951865170,2230888399490899829,18181840182214653048,17705936008373063981,8751039318555465758,3313965290766597951,17086077659920855205,288708800484077329,17229313921755824642,14611963067590760545,15592006299998822146,18142785123684410930,4855689486424544813,18109782539584700911,15136974577942585322,7797735323384876767,3314246762856681951,9362939588334514417,63577397732177060,2231483166526153183,2726963640042190151,14420228312120906463,212059368528505339,3313913614056684719,12042338259774554086,3313761053423705845,3904043027183533862,729019235648692959,5612012106046962767,16074492958514438879,16072926984823239538,17902616784176002674,18361703064889780254,16078464134319458334,18262905485503322994,16071392132759006513,17259797020917298384,8209932357669461857,15701834130438169197,9430265138389376811,16726072710006255089,17249962999316199920,17186280837913463937,17763005450123772639,17979178438395885598,16134417210586560542,9430396340783414064,5753910936509885949,16115275568097271541,959312754]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_15 : List (List Nat) := [[w16,w26,w0,w131,w2,w13],[w26,w0,w131,w2,w13],[w532,w113,w26,w1,w2,w13],[w16,w26,w370,w0,w2,w13],[w592,w16,w26,w0,w2,w13],[w16,w26,w0,w2,w154,w13],[w576,w113,w26,w1,w2,w13],[w16,w26,w0,w166,w2,w13],[w16,w113,w26,w2,w13],[w16,w26,w84,w0,w2,w13],[w16,w26,w0,w2,w13,w81],[w38,w16,w26,w0,w2,w13],[w36,w113,w26,w1,w2,w13],[w16,w26,w0,w18,w2,w13],[w16,w26,w0,w18,w2],[w16,w26,w0,w2,w13,w22],[w14,w16,w26,w0,w2,w13],[w14,w16,w26,w0,w2],[w14,w113,w26,w1,w2,w13],[w26,w0,w1,w229,w2,w13],[w26,w0,w80,w2,w13],[w26,w0,w1,w2,w659,w13],[w266,w26,w0,w1,w2,w13],[w26,w84,w1,w2,w13,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_15 : LevelN true s2_T 5 s2_d_5_15 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 194 [3445555226708570847,11969998197563388653,13629179859524771618,2231278661540585202,3310494211326800137,17470271684797862503,3313039773738917660,18127797367833251682,10515747427022870317,6885302271242006400,8227507465551224304,16726082536889120468,2233020288208477945,9430305583705028407,10515634847607655411,16127550722521010096,17679993673819608194,16093663792841338637,3311169230953381378,16098730351012025808,1810148084556977794,3311580721735868147,16129692583254225272,657243313802181538,17811169671632268795,13343589651361727199,16134759125161931327,3312804205060554658,17339666792175558530,17291621307592662872,16109989335584950145,18384502288580210866,3313983982465316313,11736208202964066091,5694852295387243773,11686273555625996485,17242301413250048735,1338113358623142289,10583339766896562671,2932651541222386674,937275406432530912,12684113549338378719,17356029274165895212,2159495671253023533,4192278584137045001,897759]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_16 : List (List Nat) := [[w501,w26,w0,w1,w2,w13],[w501,w0,w1,w2,w74,w13],[w501,w0,w1,w2,w13],[w26,w75,w1,w2,w74,w13],[w83,w26,w0,w1,w2,w13],[w83,w26,w0,w2,w13,w81],[w83,w26,w0,w2,w13],[w36,w26,w0,w2,w74,w13],[w26,w0,w1,w402,w2,w13],[w186,w26,w0,w1,w2,w13],[w26,w0,w187,w1,w2,w13],[w26,w0,w777,w2,w13],[w26,w0,w1,w2,w198,w13],[w26,w0,w1,w2,w55],[w26,w0,w1,w199,w2,w13],[w26,w0,w1,w199,w13],[w38,w200,w26,w1,w2,w13],[w36,w0,w502,w1,w2,w13],[w26,w0,w502,w1,w2,w13],[w0,w502,w1,w2,w13],[w26,w0,w267,w1,w2,w13],[w36,w26,w0,w1,w2,w150],[w26,w0,w1,w2,w56,w13],[w26,w0,w1,w2,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_16 : LevelN true s2_T 5 s2_d_5_16 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 249 [3310161188408651521,10515658927932305387,8081199431473951394,17334900049409283925,2315279151125421892,2500221203041350673,17595470221560979745,6530465372838020894,15573152712939216373,2229478155412516343,16082445460290010153,9358208275024195601,3313384747048300633,2963071549814530022,15573150507465252606,17321081789965409098,11479060537584606253,17241258843229785665,206899834473354129,7998519241388662527,11609702604646318863,925523743290126831,3498221520942133006,16100912929076802816,1011366112476037615,2230470520507040239,17830474332177824632,8803962966433347870,2168264550767345681,17357189819515469840,7143008289074123053,8714501430850180896,17755618413825355537,16275982793624844317,1291457720292077316,2158346144007610863,5987288262068268993,17226825056327900917,17589123844719765601,17618626840496114989,185055]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_17 : List (List Nat) := [[w36,w26,w0,w1,w393,w2],[w26,w39,w0,w1,w2,w13],[w26,w39,w0,w1,w13],[w26,w0,w1,w2,w108,w13],[w0,w1,w18,w2,w108,w13],[w0,w1,w2,w108,w13],[w210,w0,w1,w18,w2,w13],[w210,w0,w1,w2,w13],[w26,w0,w1,w2,w508,w13],[w14,w26,w0,w1,w18,w13],[w14,w26,w0,w1,w2,w13],[w26,w0,w1,w18,w2,w22],[w1265,w0,w1,w2,w13,w22],[w1265,w0,w1,w2,w13],[w163,w26,w0,w1,w2,w13],[w163,w0,w1,w2,w13,w22],[w163,w0,w1,w2,w13],[w26,w172,w1,w2,w13,w22],[w26,w172,w1,w2,w13],[w170,w26,w0,w1,w2,w13],[w170,w26,w0,w2,w13,w22],[w170,w26,w0,w2,w13],[w14,w26,w0,w1,w2,w22],[w14,w119,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_17 : LevelN true s2_T 5 s2_d_5_17 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 250 [4594395025847325167,17587083430079880973,2158417388929931038,17243489073688080222,2159232028472712561,3311801450813841361,16078494017004953437,12406838367745786033,17260039674368852463,16874417265115876193,13969997540718223088,5431885992832802556,4756370861420520159,7186106701150351649,10889412188550747907,11736276802110668607,18281581445910031,17356943944158507013,16128230992028047646,3312204260235487442,17672176630603051226,18073753872611852040,4675010177963900205,4931985877880549472,1051624542870427634,2315428357766156783,14852291258447442961,5971620831845712367,15194956653539438076,8210057750169329405,3314318231723962180,7056874560882147581,2233170651005650478,17366129610733779864,17281769717838582227,15195007901201876865,4480504260523339263,3255523852768568031,3665742518568280543,16347993177578872561,11519413956474642162,645876417202892284,799455]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_18 : List (List Nat) := [[w26,w119,w0,w1,w2,w13],[w119,w0,w1,w2,w13],[w14,w581,w0,w1,w2,w13],[w598,w0,w1,w2,w13],[w26,w0,w258,w1,w2,w13],[w14,w26,w0,w358,w2,w13],[w26,w0,w207,w1,w2,w13],[w26,w0,w358,w2,w13],[w14,w26,w0,w171,w2,w13],[w26,w208,w1,w2,w13],[w26,w0,w1,w18,w2,w13],[w26,w0,w1,w2,w13,w22],[w14,w88,w26,w0,w1,w2],[w0,w1,w44,w2,w500,w13],[w0,w103,w1,w44,w2,w13],[w0,w1,w44,w2,w215,w13],[w0,w329,w1,w44,w2,w13],[w20,w23,w44,w2,w13],[w20,w1,w44,w2,w65,w13],[w21,w23,w0,w44,w2,w13],[w20,w0,w76,w44,w2,w13],[w38,w23,w1,w44,w2,w13],[w20,w0,w71,w44,w2,w13],[w21,w20,w0,w44,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_18 : LevelN true s2_T 5 s2_d_5_18 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 206 [153354581617868483,13970013625115681044,3312734938530184911,16136839398154170339,17702258090543348178,17248791031260045064,16086865587074006625,3800794535856555442,2946162765568275779,3699023125805133585,4695318146454594133,17667719327587972123,1010831475222582317,16145528773115011567,16103515429999148498,3488897663962576354,3971883964414128623,2229559961663366393,3313944832864351303,17250724871798910925,2807675706631419281,17231351574516802114,3312377932258688353,17500745568466690046,2321027402960002913,2438015229994868466,1093794174652772132,3310778142705590002,7056930192867061583,2779265325281001711,17383935167042478815,17500711526522382622,1281417034]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_19 : List (List Nat) := [[w20,w0,w1,w151,w2,w13],[w224,w23,w0,w1,w2,w13],[w20,w0,w1,w100,w2,w13],[w224,w20,w0,w1,w2,w13],[w20,w0,w44,w2,w500,w13],[w20,w0,w107,w44,w2,w13],[w20,w0,w44,w2,w13,w104],[w0,w44,w2,w13,w104],[w593,w0,w44,w2,w13],[w20,w0,w328,w44,w2,w13],[w20,w44,w2,w65,w13],[w21,w23,w44,w2,w13],[w20,w0,w151,w44,w2,w13],[w224,w23,w1,w44,w2,w13],[w20,w0,w100,w44,w2,w13],[w20,w0,w100,w2,w13],[w224,w20,w0,w44,w2,w13],[w532,w23,w1,w2,w13],[w20,w0,w44,w18,w2,w13],[w20,w0,w44,w2,w13,w22],[w14,w20,w0,w44,w2,w13],[w14,w23,w1,w44,w2,w13],[w21,w0,w71,w44,w2,w13],[w21,w0,w1,w44,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_19 : LevelN true s2_T 5 s2_d_5_19 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 197 [16347855708364431855,2229850206671773501,16140388644902011862,10515694493472065010,4715514005307508677,2522585540985174784,17493685178329924864,7574767983474341406,18370991150080794359,10308807648117522221,9870001374164364792,15072985523065979871,17320912272315321868,13259687072405451029,16102217974081117984,16068889666574493187,10515639355070937859,16072869825660327047,4463089083253390851,788938166368215825,14271340677566508535,3311185173868057567,17392620552215257023,8727688022426026045,1114956412110183977,2413685378448224761,278960267644235553,2328710600244195618,10515694289809325552,2315520077120921527,10515843084530947039,16122954788527616568,7881844213387568147,20]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_20 : List (List Nat) := [[w21,w0,w44,w2,w13],[w159,w0,w1,w44,w2,w13],[w507,w0,w71,w1,w2,w13],[w507,w0,w1,w44,w2,w13],[w507,w0,w1,w2,w13],[w825,w0,w1,w44,w2,w13],[w0,w1,w44,w2,w575,w13],[w826,w0,w1,w44,w2,w13],[w147,w0,w1,w44,w2,w13],[w15,w1,w44,w2,w65,w13],[w15,w0,w44,w2,w13,w19],[w21,w15,w0,w44,w2,w13],[w15,w0,w1,w2,w647,w13],[w224,w0,w71,w1,w2,w13],[w15,w0,w1,w100,w2,w13],[w15,w0,w1,w2,w13,w648],[w224,w15,w0,w1,w2,w13],[w532,w0,w71,w1,w2,w13],[w15,w0,w1,w44,w13,w22],[w14,w15,w0,w1,w44,w13],[w21,w0,w44,w2,w13,w19],[w21,w0,w44,w2,w19],[w84,w1,w44,w2,w65,w13],[w38,w1,w44,w2,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_20 : LevelN true s2_T 5 s2_d_5_20 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 167 [1486099014042771200,6878394616264848449,306404458361798660,5139173862277267490,16073813889810251252,10515645492847636515,16071537205101850600,2584826660681377315,2230023152482197240,2229696958214321817,12218810706890274969,17980937027169744438,3737709780295730718,16091992584307563761,11033522441715973411,2229371237297626878,4463192133187601049,17233747381434839891,6639395506292210321,10515803141585493840,17837229731893866346,12186454208059771166,3737744964849114873,16107284523554913782,17527429430374756643,1316140794153812959,17673214640863016751,4465112181760418877,6598318349048013188,4890640441762615791,17994447828111321596,2303499374868766]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_21 : List (List Nat) := [[w128,w0,w1,w44,w2,w13],[w128,w1,w44,w2,w13],[w253,w0,w44,w2,w13],[w0,w44,w2,w65,w13,w19],[w21,w0,w44,w2,w65,w13],[w0,w1,w151,w2,w65,w13],[w0,w1,w151,w65,w13],[w224,w0,w1,w2,w19],[w0,w1,w229,w2,w13],[w0,w1,w2,w647,w13],[w532,w0,w1,w2,w13],[w0,w1,w151,w2,w13,w19],[w224,w0,w1,w2,w65,w13],[w0,w1,w44,w18,w2,w19],[w14,w0,w1,w44,w2,w19],[w0,w1,w44,w332,w2,w13],[w179,w0,w1,w44,w2,w13],[w44,w2,w65,w13,w19],[w21,w1,w44,w2,w65,w13],[w21,w44,w2,w65,w13],[w16,w1,w44,w2,w65,w13],[w84,w0,w44,w2,w13,w19],[w0,w44,w2,w13,w81,w19],[w38,w0,w44,w2,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_21 : LevelN true s2_T 5 s2_d_5_21 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 285 [5645577627559390992,17427683639501070065,2229299103311771934,1536817107175544761,7295259792564625489,16096114427881786913,17727257936485361491,16115354982678496573,16128865749102885715,2233596158603558483,15749632305598952377,145508128325705458,1298512172373676527,2233443599983088111,16092576726971789257,2404691241319155299,16287815915794275858,3399829791465992752,1019263909649065000,3607913620234703231,1502265997481473314,17566605861183222562,3908545225356694845,1973666654691721525,15645208399585343009,17250917353934700024,17538107310481558673,6144000390673139517,13852495707864142319,15645218561905693167,3556878265653260073,4989410117576892146,17118726573188391505,6214399398488281583,2231379542573683183,17228399357967856617,17706217462428544657,3139553578938490941,12051057459997537247,14356902668234617823,8349531399422644719,8349566583800544765,17784642987499208191,16037863418533737533,4464320940082106863,2229837201888501576,4465745501601264377,4465112182489739176,9502569091718963144,665956296334626639,17551617541018850271,45580445720463677,4465200143313796159,17316518616193167241,17427028388108810557,11808430792406460733,8054783472]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_22 : List (List Nat) := [[w36,w1,w44,w2,w65,w13],[w128,w0,w44,w2,w13,w19],[w128,w0,w44,w2,w13],[w128,w44,w2,w13,w19],[w253,w1,w44,w2,w65,w13],[w253,w44,w2,w65,w13],[w0,w151,w44,w2,w13,w19],[w224,w1,w44,w2,w65,w13],[w0,w100,w44,w2,w13,w19],[w0,w100,w44,w2,w19],[w0,w100,w2,w13,w19],[w224,w0,w44,w2,w13,w19],[w224,w0,w44,w2,w19],[w532,w1,w2,w65,w13],[w0,w80,w44,w2,w13],[w0,w80,w2,w13,w19],[w0,w80,w2,w13],[w0,w44,w18,w2,w13,w19],[w0,w44,w18,w2,w19],[w0,w44,w2,w13,w19,w22],[w14,w0,w44,w2,w13,w19],[w14,w0,w44,w2,w19],[w14,w1,w44,w2,w65,w13],[w0,w44,w332,w2,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_22 : LevelN true s2_T 5 s2_d_5_22 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 287 [17284993421217492771,2229283610562916513,2229528250603733274,2229284835600298778,834255618522943065,1520561849360121759,1882212144602915807,18276697772515139089,17591254776286407229,11808195206165195325,2170880017173704486,11668575112420561391,2230839956572725201,4464109428013921657,17784551367368761163,3648460105171558461,18065028388165809119,8204219301744327485,3355726115285954911,16077204015436239343,17374803661724447667,4465276415621999134,14114124076641023945,4465163741148495344,4340891539794335524,5493816173841462239,2231661017345220369,2531086895167707641,3637287759196331762,7056876802347757362,790697250301866285,1525065445785073936,17298504225520869143,17853358668156377630,4188049796463823933,17306596622196634357,10655237485873890621,1673684235115689742,8777476357464993559,5661569046735209439,2230077723515154295,16086081572840602054,4465727909633324243,16082532320423309223,16085518647063149731,16081577977560561107,17530858525467539155,3187982258144561694,16101760294128042975,16076957727711950547,14946389424351411667,18248021451110956537,17430020235115934687,16081577962119310909,16428643117164262627,18119070930859459551,17951065510665775390,7727599390006328831,7799663649825661423,17627633673269797855,2230191609329590767,16088443294106646665,4465815871989611635,103620200881998]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_23 : List (List Nat) := [[w179,w1,w44,w2,w65,w13],[w138,w0,w1,w44,w2,w13],[w15,w0,w1,w44,w2,w13],[w21,w0,w1,w48,w2,w13],[w0,w1,w5,w44,w2,w13],[w0,w1,w5,w2,w13],[w621,w0,w1,w44,w2,w13],[w0,w1,w44,w2,w272,w13],[w646,w0,w1,w44,w2,w13],[w0,w1,w44,w226,w2,w13],[w21,w219,w0,w44,w2,w13],[w21,w0,w76,w44,w2,w13],[w21,w0,w44,w2,w74,w13],[w38,w219,w1,w44,w2,w13],[w21,w36,w0,w44,w2,w13],[w21,w16,w0,w44,w2,w13],[w21,w0,w1,w151,w2,w13],[w21,w0,w1,w2,w647,w13],[w21,w630,w0,w1,w2,w13],[w21,w532,w0,w1,w2,w13],[w21,w0,w1,w100,w2,w13],[w21,w549,w0,w1,w2,w13],[w21,w0,w1,w44,w2,w22],[w21,w88,w0,w1,w44,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_23 : LevelN true s2_T 5 s2_d_5_23 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 175 [11210003766180479967,12411354822223372783,2229305600797020655,17536807393750437622,1336832346761778718,3890269910575479108,10817348200522194674,2231519180067774192,6238029937062643670,16104135522284805872,5229224158225706336,11668754332858851058,92704356492894069,8225332017371823600,16078400284048357205,17245477035751437043,7274403261488029329,17228135473061688287,16798130197738220945,17231726816659054334,17222124111358211745,17562102306296518305,7323397499621719869,18299215792127837151,6917315709028527933,16014233382715145490,17511366580963828703,2584890599073439660,17615116380345875967,278999923946708797,10398239814478618446,11668627643839259119,16117525903075337270,16131979583398214660,17808426958388797187,17366247395811071549,7646813185459837470,10515835096056258326,16073696653674147789,1155]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_24 : List (List Nat) := [[w504,w21,w0,w44,w2,w13],[w21,w0,w433,w44,w2,w13],[w645,w21,w0,w44,w2,w13],[w21,w138,w0,w44,w2,w13],[w138,w0,w44,w2,w13],[w21,w0,w48,w44,w2,w13],[w21,w0,w48,w2,w13],[w0,w48,w44,w2,w13],[w0,w48,w2,w13],[w621,w21,w0,w44,w2,w13],[w21,w0,w44,w2,w272,w13],[w646,w219,w1,w44,w2,w13],[w21,w0,w44,w226,w2,w13],[w0,w44,w2,w13,w19],[w21,w219,w44,w2,w13],[w21,w113,w0,w44,w2,w13],[w21,w84,w0,w44,w2,w13],[w21,w0,w44,w2,w13,w81],[w38,w21,w0,w44,w2,w13],[w21,w200,w0,w44,w2,w13],[w21,w0,w151,w44,w2,w13],[w21,w0,w44,w2,w647,w13],[w21,w630,w0,w44,w2,w13],[w21,w532,w0,w44,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_24 : LevelN true s2_T 5 s2_d_5_24 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 218 [17515870184885261535,5858602853550046477,5619615884089618500,5617982008313831281,4899624057376359569,15365702937450907919,11668740107847945712,16091728654289027448,16118152141290207252,16116309318194560276,5620267893997301796,8631326735205266529,10515623870989477087,17230651157300506406,16071393895386183841,16080561994021598500,5618562550875420708,2232700057237450658,5619969927639070874,4463405741417557825,17246149871729242085,17452820513065777569,17341707349351412557,17557880144350110541,3809848412377944909,18144918571130167034,18062283332680405837,17457323333895563806,16127757493704012877,5618385532725622083,11668557949672223044,4890630254362943430,10970196142522125814,11671154160072721631,1157522488050597361,16090866624152854897,9952669896690210515,10515769056682450687,3809836712304369496,17961726872898838256,18105842298711751198,15298155888002906654,16133105487591350767,16108514214523109188,5616645002396299828,2688078395483676577,5615996849832023263,5616100120833875781,2230700318546779971,17966230577119445162,18411805246209094989,6115844579758694236,7083595230384311802,2999942706341172447,16133386995654149583,5616557043294797652,264148833591046]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_25 : List (List Nat) := [[w21,w0,w100,w44,w2,w13],[w21,w0,w100,w2,w13],[w21,w0,w44,w2,w13,w648],[w21,w224,w0,w44,w2,w13],[w21,w549,w0,w44,w2,w13],[w21,w549,w0,w2,w13],[w21,w0,w44,w18,w2,w13],[w21,w0,w44,w2,w13,w22],[w21,w0,w44,w2,w22],[w21,w14,w0,w44,w2,w13],[w21,w88,w0,w44,w2,w13],[w21,w88,w0,w44,w2],[w0,w417,w44,w2,w13],[w370,w0,w1,w44,w2,w13],[w370,w1,w44,w2,w13],[w0,w187,w1,w2,w13],[w0,w1,w44,w2,w154,w13],[w0,w280,w1,w44,w2,w13],[w16,w0,w1,w151,w2,w13],[w224,w113,w0,w1,w2,w13],[w16,w0,w1,w100,w2],[w224,w16,w0,w1,w2,w13],[w224,w16,w0,w1,w2],[w16,w0,w1,w44,w18,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_25 : LevelN true s2_T 5 s2_d_5_25 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 243 [2159236662547267057,4466681819283382229,16660308108526876452,17946723903652384240,11695268181460325437,5617847043070615409,5618053952980705136,2233312483915724646,16077418994888415114,5617365184273054516,17608803229823721350,5616944070470528956,2657060343404355494,4921868371319999986,16070801721589777631,4463511292279123987,6115787473793900479,16595198811625049596,4467066016107459679,8421457859784793965,17272516195452931569,8328246059892458401,18276151783656809695,11105581070832411119,17820680288765353720,10655242106489266163,6115725162240884210,9372688047837151488,8421487427814551810,2229915351442718758,10061586094806209258,7071814797485203200,11668586009613836324,5617723733442491035,15514328876274836151,2484274088090636783,9574511266600231407,5616155096357936880,16102501579522781464,6911370603828998788,16071180985755639538,2230452185028761220,17830898937874028522,9574390519302158413,2492828097756218392,2230658262866648849,18023106983178925465,193257333]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_26 : List (List Nat) := [[w14,w16,w0,w1,w44,w2],[w38,w84,w1,w44,w2,w13],[w38,w0,w1,w44,w2,w13],[w84,w0,w80,w44,w2,w13],[w73,w76,w1,w44,w2,w13],[w73,w0,w1,w44,w2,w13],[w73,w1,w44,w2,w13],[w506,w0,w76,w1,w2,w13],[w506,w0,w1,w44,w2,w13],[w506,w0,w1,w2,w13],[w0,w1,w44,w2,w659,w13],[w266,w0,w1,w44,w2,w13],[w84,w1,w44,w2,w13,w81],[w84,w0,w1,w151,w2,w13],[w84,w0,w1,w2,w647,w13],[w224,w0,w76,w1,w2,w13],[w532,w84,w0,w1,w2,w13],[w84,w0,w1,w2,w13,w648],[w224,w84,w0,w1,w2,w13],[w75,w0,w1,w44,w2,w13],[w75,w1,w44,w2,w13],[w83,w0,w44,w2,w13],[w0,w1,w151,w2,w74,w13],[w0,w1,w151,w74,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_26 : LevelN true s2_T 5 s2_d_5_26 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 215 [18195913758683837407,5616568983834553661,16129727767735562040,15645208057476025988,11668808363451497982,4614305029256311471,17294771588901897216,18105560803669121357,17267345406995713853,7587990966939241971,16138734975655653871,670460475990806676,3900187800703738352,13411431153857230167,7535893441169781020,8329723006874653919,16104577457980567330,17801356023988943764,18023112911680251213,17548643129258991375,17873413562477507049,17241275473611787038,6238857310386757809,8188915257817404639,2233216001052855793,17565128172336184587,17224782167852333389,2229827937537136737,16075059717805720950,72374354937058980,11668560692574167330,2468449711512936358,17232217732770604255,16979115337195688097,2229621681124910303,13411429535722837787,17371586744972026398,275212664380190]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_27 : List (List Nat) := [[w224,w0,w1,w2,w81],[w0,w1,w378,w2,w13],[w0,w1,w151,w2,w13,w81],[w224,w0,w1,w2,w74,w13],[w0,w1,w44,w402,w2,w13],[w186,w0,w1,w44,w2,w13],[w84,w0,w1,w44,w2,w13],[w139,w0,w1,w44,w2,w13],[w38,w0,w1,w632,w2,w13],[w0,w1,w505,w44,w2,w13],[w0,w1,w505,w2,w13],[w38,w0,w1,w44,w198,w13],[w0,w1,w44,w2,w198,w13],[w0,w1,w44,w2,w55],[w38,w0,w1,w44,w199,w13],[w0,w1,w44,w199,w2,w13],[w0,w1,w44,w199,w13],[w38,w200,w1,w44,w2,w13],[w38,w0,w1,w151,w2,w13],[w38,w0,w1,w2,w647,w13],[w38,w630,w0,w1,w2,w13],[w38,w532,w0,w1,w2,w13],[w38,w0,w1,w100,w2,w13],[w38,w549,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_27 : LevelN true s2_T 5 s2_d_5_27 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 247 [17447259589180392736,1297840504671570765,1369121370507616751,17231358313406604785,12821504290826686897,5619677729719132865,2531972011281145722,1954265531517350383,17229394619387928351,289360937741184865,149377377757163296,2500042189124420640,18017247285054562799,8216308516085807646,194199045861668693,7646823790805656543,16097826533392117548,17643447417055673012,2232389168299020077,11493944842469109962,13033293772305149425,886645853977329150,17680335124031659878,2229610702400989982,2229751933797478105,5616885022510431787,10484924203989593948,2230924618869841648,34988636355097705,1890935953325343967,4260112523446342879,8336707535263362869,5617557403138568687,9165074764121038812,6651242727071035199,12821484002386096623,15339068170211582194,5617460658726325744,3107186969190457133,14577571933336575739,12821680733623833055,84997198634867]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_28 : List (List Nat) := [[w0,w407,w44,w2,w13],[w268,w0,w1,w44,w2,w13],[w268,w0,w44,w2,w13],[w0,w433,w1,w2,w13],[w0,w1,w44,w2,w56,w13],[w0,w1,w44,w2,w150],[w39,w0,w1,w44,w2,w13],[w39,w0,w1,w44,w13],[w36,w0,w1,w151,w13],[w224,w200,w0,w1,w2,w13],[w224,w200,w0,w1,w2],[w36,w0,w1,w100,w2,w13],[w224,w36,w0,w1,w2,w13],[w0,w100,w80,w44,w2,w13],[w224,w0,w1,w100,w2,w13],[w224,w0,w1,w44,w2,w13],[w224,w0,w1,w2,w13],[w0,w1,w239,w44,w2,w13],[w0,w1,w44,w2,w617,w13],[w634,w0,w1,w44,w2,w13],[w46,w0,w1,w44,w2,w13],[w0,w1,w151,w2,w647,w13],[w0,w1,w151,w647,w13],[w532,w0,w1,w151,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_28 : LevelN true s2_T 5 s2_d_5_28 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 264 [2891828426738376720,194642073514092816,10490715246045110000,2468221628373201122,2748075538008941039,16084026051519456544,17232504819410151124,16283360361566909617,17284993418250297072,16075663873975336097,12821486100181882116,1750526902557339492,17963485564019012117,17449842302484838942,17488798893615446558,5349698112747342621,2455058066999694559,5618474589725667809,801345245344293293,5616585005570776957,18002258947932684846,17806752572919434573,5860560661568899870,16219137655640675551,12961144489348521840,4617317854995745069,2730552813378745955,18269167387626565437,17711002530338519869,16078521982998969933,17459116500141930531,17231998262695920189,6174979616686435489,2230719010352799474,12821504995152045659,6565951894063096161,5616695863278747432,881886187806718]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_29 : List (List Nat) := [[w0,w1,w151,w100,w2,w13],[w0,w1,w151,w2,w13,w648],[w224,w0,w1,w151,w2,w13],[w532,w0,w1,w100,w2,w13],[w0,w1,w151,w44,w13,w22],[w14,w0,w1,w151,w44,w13],[w0,w1,w151,w44,w2,w13],[w15,w0,w1,w2,w13],[w0,w1,w151,w229,w2,w13],[w0,w100,w80,w2,w13],[w21,w0,w1,w2,w13],[w84,w0,w1,w2,w13],[w0,w1,w151,w378,w2,w13],[w38,w0,w1,w2,w13],[w0,w1,w239,w2,w13],[w0,w1,w151,w2,w13,w274],[w0,w1,w2,w617,w13],[w634,w0,w1,w2,w13],[w46,w0,w1,w100,w2,w13],[w46,w0,w1,w2,w13],[w0,w1,w151,w2,w13,w22],[w0,w1,w151,w13,w22],[w14,w0,w1,w151,w13],[w14,w0,w1,w100,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_29 : LevelN true s2_T 5 s2_d_5_29 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 318 [16491959407110955503,4027589649024087608,5616772820032943327,11407040762138980234,4466079751722032950,5617383876777080219,1663712752527601511,6115861432966353391,17573695892143529836,17776797625467046174,3077681425976154910,505812749369868838,12186445066507848719,17800746765832425006,8588214793913065465,8578823979211027679,5048042747231948273,15068498675202560323,504969432594857996,5616422075845254896,16150261222743338842,10588807359163809808,750727792457474080,4881674688894463779,3707431040451862275,16080840478912066031,7450664710201959731,228675461745484647,3686282011022147604,8591448479848144630,8301878158820639264,4464045929003848175,4188056343934197574,17527669034217774840,2230187946059590430,11668657769807396473,1802811056065553132,7718886547394082609,10826076471368486463,4701188197121127218,3712337966676536371,14967346053016057614,1849]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_30 : List (List Nat) := [[w224,w0,w1,w2,w648],[w224,w0,w1,w2,w647,w13],[w0,w1,w44,w691,w2,w13],[w685,w0,w1,w44,w2,w13],[w83,w0,w1,w2,w13],[w83,w0,w2,w13,w648],[w83,w0,w2,w13],[w253,w0,w1,w2,w13],[w253,w0,w2,w647,w13],[w0,w1,w18,w2,w647,w13],[w14,w0,w1,w2,w647,w13],[w0,w1,w691,w2,w13,w648],[w0,w1,w691,w2,w13],[w0,w1,w2,w13,w1266],[w685,w0,w1,w2,w647,w13],[w685,w0,w1,w2,w13],[w1267,w0,w1,w2,w13],[w593,w224,w0,w44,w2,w13],[w0,w1,w151,w2,w13],[w0,w1,w44,w2,w687,w13],[w1268,w0,w1,w44,w2,w13],[w0,w1,w44,w240,w2,w13],[w224,w630,w0,w1,w2,w13],[w224,w532,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_30 : LevelN true s2_T 5 s2_d_5_30 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 257 [2230977121316120613,3618062731704135787,17491724913895072354,1590368948851931934,2203631451303576851,1247852505084441071,8871794565382611586,17406515853433901651,3737780149061525597,5925133963275398953,2339534172935183858,6999281364673569282,6769581114384724959,17284918683056927440,17319470859762509745,144720402084035358,6211926377826959586,98500966715683363,1707409068361458982,16300325032473796642,3607768066406375697,1170359500781158226,771838430033146207,4770194020077006642,17557836430126944321,17644843413431003678,2946725411211763555,18269167384690552637,2230169004916558909,2231079990814190971,16082739038647180667,17546826484]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_31 : List (List Nat) := [[w224,w549,w0,w1,w2,w13],[w224,w549,w0,w1,w2],[w224,w0,w1,w44,w2,w22],[w224,w88,w0,w1,w44,w2],[w224,w0,w433,w1,w2,w13],[w224,w0,w1,w777,w2,w13],[w224,w0,w1,w2,w687,w13],[w0,w1,w2,w687,w13],[w1268,w0,w1,w2,w13],[w224,w0,w1,w240,w2,w13],[w0,w1,w240,w2,w13],[w224,w0,w1,w18,w2,w13],[w224,w0,w1,w2,w22],[w224,w88,w0,w1,w2,w13],[w224,w88,w0,w1,w2],[w0,w1,w44,w2,w189,w13],[w0,w1,w44,w2,w275],[w0,w1,w190,w44,w2,w13],[w0,w1,w190,w44,w13],[w532,w267,w1,w2,w13],[w0,w267,w1,w2,w13],[w532,w0,w417,w2,w13],[w0,w131,w1,w2,w13],[w1269,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_31 : LevelN true s2_T 5 s2_d_5_31 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 288 [1576067858528199903,1021724337567555350,5702279910984638241,16112931615422488311,2410656301011825908,1442574786876882418,2231074354279703826,1471000455827030266,1441750449468270100,6189317344990389824,17515647100356861984,4144683187307232030,6769813171751875870,3698924058363355120,8799745822620644690,8871798101349831207,9202695853739204441,5620039195861000755,5616937801940398696,18040046758741041775,2290677388995101021,2454266028556082962,2229924694558552559,14564344558472470891,1310401389430972988,16073930003617607906,16080093338142913892,2455063372183250453,8215183723204775459,1575993938761867858,14921237220375485948,7075952096675243815,2838639252419510898,10515749644543402254,77]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_32 : List (List Nat) := [[w532,w0,w1,w2,w13,w275],[w532,w0,w1,w2,w275],[w0,w1,w2,w189,w13],[w0,w1,w2,w275],[w532,w0,w1,w276,w2,w13],[w532,w0,w1,w276,w2],[w0,w1,w190,w2,w13],[w0,w1,w190,w13],[w532,w0,w1,w2,w13,w22],[w14,w549,w0,w1,w2,w13],[w0,w44,w18,w2,w259,w13],[w0,w44,w2,w259,w13],[w257,w0,w1,w44,w2,w13],[w257,w1,w44,w18,w2,w13],[w257,w1,w44,w2,w13],[w0,w1,w18,w2,w1270,w13],[w0,w1,w2,w1270,w13],[w241,w0,w1,w44,w2,w13],[w241,w0,w1,w18,w2,w13],[w241,w0,w1,w2,w13],[w14,w0,w1,w44,w18,w13],[w14,w0,w1,w44,w2,w13],[w0,w1,w44,w18,w2,w22],[w172,w0,w1,w44,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_32 : LevelN true s2_T 5 s2_d_5_32 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 277 [16319227689782207711,11002838289469092368,3257192361919091183,4711258555659853862,3924589511168893249,8799737018796678646,12821487714346262314,17533380969944248803,12821508176582707998,12821516236107145880,3603446096734486424,17227135076450049778,2728960605118649265,2229899819652871984,17227153496317831546,16082637178591630257,18125615165750063141,4545784729008372510,17448597601295713247,16129802521936804382,11790968155291972835,13766962070631064047,18341787923689599235,12127630175986819645,2728937686320160498,289679391603899892,7196516573763493364,15266921795693010735,17880943598604013040,2464051904382980701,3519723565074240118,2728941491119759855,3747346879799303929,2232616767313830754,6772152558115747578,2231856731551559586,17664770470334887067,9384923908965346621,17908879428065096227,11177635599332109629,17276474432665542451,3187384814001]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_33 : List (List Nat) := [[w0,w1,w216,w44,w2,w13],[w0,w1,w216,w2,w13,w22],[w0,w1,w216,w2,w13],[w287,w0,w1,w2,w13,w22],[w287,w0,w1,w2,w13],[w14,w0,w1,w44,w2,w22],[w14,w258,w1,w44,w2,w13],[w0,w296,w44,w2,w13],[w14,w285,w1,w44,w2,w13],[w285,w0,w1,w44,w2,w13],[w285,w1,w44,w2,w13],[w208,w0,w1,w44,w2,w13],[w14,w0,w1,w637,w2,w13],[w0,w1,w637,w2,w13],[w14,w0,w1,w124,w2,w13],[w0,w1,w626,w44,w2,w13],[w0,w1,w626,w2,w13],[w0,w1,w44,w18,w2,w13],[w0,w1,w44,w2,w13,w22],[w14,w88,w0,w1,w44,w2],[w20,w643,w1,w2,w13],[w20,w0,w378,w2,w13],[w20,w0,w1,w2,w13,w282],[w20,w0,w1,w2,w282]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_33 : LevelN true s2_T 5 s2_d_5_33 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 271 [11668657395073585647,7718878021320761229,16105859559597142587,2229846971120547347,4463138998992172362,7076688172874522541,17934705591858453151,2454711275695495710,573402126304747254,17396738983708403490,11668590905756202573,11177637648114082685,1170605910185340726,17747031303357853456,16213258129173568030,6772048104682250640,18248014532988580594,14533660548032831219,15266921493516890607,12821467030075428348,17248331305986420713,410372034327954865,4463948441496719842,11177637566564672150,2229382004034387449,259272526769615497,144828904152506102,11668690990577171954,1477077254388445156,18313289153965875972,17230572196142924637,7948275226354112657,17251776647314087666,6769581553224103601,68220296764519362,50680902090558984,17513944878052357599,16070873027488801629,361602019465631797,17298572543919349239,336396614655587165,118041303893012750]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_34 : List (List Nat) := [[w20,w0,w1,w297,w2,w13],[w20,w0,w1,w297,w2],[w503,w0,w1,w2,w500,w13],[w503,w0,w1,w500,w13],[w503,w0,w1,w107,w13],[w503,w0,w1,w2,w13,w104],[w503,w0,w1,w328,w2,w13],[w503,w20,w1,w2,w65,w13],[w503,w20,w0,w71,w2,w13],[w503,w643,w1,w2,w13],[w503,w0,w378,w2,w13],[w1271,w0,w1,w2,w13],[w503,w0,w1,w2,w13,w282],[w503,w0,w1,w2,w282],[w0,w1,w2,w205,w13],[w0,w1,w2,w282],[w1272,w0,w1,w2,w13],[w503,w0,w1,w297,w2,w13],[w503,w0,w1,w297,w2],[w0,w206,w1,w2,w13],[w0,w206,w1,w13],[w503,w23,w0,w1,w2,w13],[w503,w23,w1,w2,w13],[w503,w0,w1,w2,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_34 : LevelN true s2_T 5 s2_d_5_34 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 282 [11146953931688472656,5034764585302433520,507406057397608464,3462611838094221040,307897413130695151,3881834262664594911,17222079448487763707,2229528293821848497,9439841745813567659,1056972595215134944,18062564769782427697,12821549891739433758,6771801815720523594,6772431834824695747,5034922532466450259,216463056478009008,5034746241618030862,17374327783469374973,5034984122098921531,16073593887815299085,7057047921820372549,2316574611514527963,2455609778826929184,17298435464412651367,361137161980787486,17369453503248577007,13483481872555817758,6651980536770268685,16189228925730889461,2230132608759427089,2229899749676355243,17614531566348018123,2554532052207957341,8256608786926318063,3762570431075540466,17819430768082441695,5526462013341895965,1017516508004347664,18254741856000172527,4998426911756110622,7123439]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_35 : List (List Nat) := [[w503,w1,w2,w65,w13],[w21,w709,w0,w2,w13],[w503,w0,w1,w2,w13,w81],[w503,w200,w0,w1,w2,w13],[w38,w709,w0,w1,w2,w13],[w503,w0,w71,w1,w2,w13],[w21,w503,w0,w1,w2,w13],[w503,w0,w1,w2,w13,w22],[w14,w709,w0,w1,w2,w13],[w645,w0,w1,w2,w302],[w0,w103,w1,w2,w13,w302],[w591,w0,w1,w2,w500,w13],[w0,w1,w2,w500,w13,w104],[w593,w0,w1,w2,w500,w13],[w0,w329,w1,w2,w13,w302],[w20,w23,w0,w2,w500,w13],[w20,w23,w0,w2,w13,w302],[w20,w1,w2,w500,w65,w13],[w21,w23,w0,w2,w13,w302],[w21,w23,w0,w2,w302],[w504,w23,w0,w2,w13,w302],[w20,w0,w71,w2,w500,w13],[w20,w16,w0,w2,w500,w13],[w20,w0,w1,w18,w500,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_35 : LevelN true s2_T 5 s2_d_5_35 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 149 [13596911594357006067,2229956774822982127,14636404411698514379,6770896258935506766,986832768613701446,12821516906390775263,4961593445758924747,15789327665074165215,15789332590333615606,18259245916973899511,17567168810805228837,15789338591470672670,17456201482618887674,17450563582215456605,15584419577800541,7448379245358592495,12821581519611933167,18047576711857960270,17237026106783414109,11435183976120008289,17279944460462848111,1074986968874540721,8493578486720175856,2836692506684744818,17763849875859211743,11052378627276503133,16942252102077446687,17759346238986076895,2232728851911235421,6772153660330605990,47391088692101320]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_36 : List (List Nat) := [[w14,w23,w0,w1,w2,w302],[w20,w0,w1,w2,w301,w13],[w20,w0,w1,w2,w13,w723],[w306,w20,w0,w1,w2,w13],[w1273,w23,w0,w1,w2,w13],[w20,w0,w1,w2,w13,w302],[w15,w0,w1,w2,w500,w13],[w15,w0,w1,w500,w13],[w21,w0,w1,w2,w302],[w16,w0,w1,w2,w13,w302],[w139,w0,w1,w2,w500,w13],[w84,w0,w1,w2,w500,w13],[w0,w1,w2,w500,w13,w81],[w38,w0,w1,w2,w500,w13],[w36,w0,w1,w2,w13,w302],[w84,w0,w1,w2,w13,w302],[w0,w1,w2,w302,w81],[w36,w0,w1,w2,w500,w13],[w36,w0,w1,w500,w13],[w253,w0,w1,w2,w500,w13],[w15,w0,w1,w2,w13,w302],[w0,w1,w2,w500,w13,w19],[w21,w0,w1,w2,w500,w13],[w16,w0,w1,w2,w500,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_36 : LevelN true s2_T 5 s2_d_5_36 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 193 [14050516015106617570,17235530795749836255,17273659659692494513,17298659456882515553,17657240920233576205,18196195265402103645,17316498561626990110,3508218275070343966,2229492586488271072,4870043940833725691,17894000102326002722,4925070975728668205,17237349385770108181,17441349474665369793,7608232780563155998,7359648554275619311,17248106933010601439,17238103850751201473,3232211180787314881,6769159008235618386,16132107097524556330,1013313283884512421,17445853076443480559,17246008382163459102,2230720109638336961,6772470319981392809,3433395864756745946,1972000922382759521,16267546275762845151,100459138997745]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_37 : List (List Nat) := [[w0,w1,w18,w2,w500,w13],[w0,w1,w18,w2,w302],[w14,w0,w1,w2,w500,w13],[w14,w0,w1,w2,w302],[w0,w1,w718,w2,w13,w302],[w0,w1,w718,w2,w13],[w0,w1,w2,w13,w723],[w306,w0,w1,w2,w500,w13],[w306,w0,w1,w2,w13],[w1273,w0,w1,w2,w13],[w20,w0,w345,w2,w13],[w20,w75,w1,w2,w13],[w20,w0,w1,w2,w13,w736],[w20,w0,w1,w2,w737,w13],[w645,w0,w1,w2,w215,w13],[w645,w0,w329,w1,w2,w13],[w645,w0,w103,w1,w2,w13],[w645,w0,w103,w1,w2],[w645,w23,w15,w1,w2,w13],[w645,w23,w0,w2,w13,w19],[w645,w433,w1,w2,w13],[w645,w0,w117,w2,w13],[w1274,w0,w1,w2,w13],[w645,w0,w1,w2,w1005,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_37 : LevelN true s2_T 5 s2_d_5_37 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 250 [17253784880251581919,3179248143049224641,18353891374969659122,7061913888700509214,13974593081514712917,3843294582253397457,16074495229295534112,2980806079704611477,98505333273657862,16608912719888060005,7056970415414977024,13974451244482383932,7303534527733691648,16163668931213664342,1288217913375197202,9286453999094707679,16130589775831765472,55695828980797109,1009118981300220942,2232618966234896133,2229584937278049580,10690967353390200108,17450089692703088418,16336513540769666141,2230450896507788784,2230608869273315628,2231292805875953724,14258316141513340460,2675758036647313959,13974428009389786126,17240560791051194963,17236333432497384049,52577217]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_38 : List (List Nat) := [[w0,w1,w2,w1005,w13],[w1275,w0,w1,w2,w13],[w645,w0,w1,w716,w2,w13],[w0,w1,w716,w2,w13],[w645,w20,w0,w1,w2,w13],[w645,w15,w0,w1,w2,w13],[w645,w219,w0,w1,w2,w13],[w645,w84,w0,w1,w2,w13],[w645,w0,w1,w2,w74,w13],[w645,w36,w0,w1,w2,w13],[w645,w16,w0,w1,w2,w13],[w645,w0,w1,w18,w2,w13],[w645,w88,w0,w1,w2,w13],[w591,w0,w1,w107,w2,w13],[w0,w103,w1,w2,w215,w13],[w593,w0,w1,w107,w2,w13],[w0,w329,w103,w1,w2,w13],[w20,w23,w0,w107,w2,w13],[w20,w23,w0,w103,w2,w13],[w20,w1,w107,w2,w65,w13],[w20,w73,w1,w107,w2,w13],[w20,w73,w1,w2,w13],[w21,w23,w0,w103,w2,w13],[w21,w23,w0,w103,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_38 : LevelN true s2_T 5 s2_d_5_38 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 164 [6206545299249307682,17726456419571492195,2478453273594676766,4702110825391879647,6625971474915471908,8341211249685284319,11952332898561335791,2230650011496423155,16082290359897290855,9646461216230731989,17993533384175871743,16093457065057578752,2164953647549379285,2230975896409588207,15411157816792461644,12821639691079376759,7141568829758500861,15411164826180507103,16564236534641188669,13974421557770329840,3179245767141290196,18272826554437738238,17345035484446857053,6769012897980880733,16090901804203696333,16088470985519363557,3311295548709814901,16135656343152227566,6771696263057242085,174]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_39 : List (List Nat) := [[w20,w0,w71,w107,w2,w13],[w20,w16,w0,w107,w2,w13],[w20,w0,w1,w743,w2,w13],[w20,w0,w1,w2,w13,w284],[w744,w20,w0,w1,w2,w13],[w20,w310,w0,w1,w2,w13],[w20,w0,w1,w107,w18,w13],[w14,w23,w0,w103,w1,w2],[w0,w103,w131,w1,w2,w13],[w38,w0,w103,w1,w2,w13],[w20,w0,w103,w1,w2,w13],[w20,w0,w103,w2,w13],[w15,w0,w103,w1,w2,w13],[w0,w103,w1,w2,w65,w13],[w21,w0,w1,w107,w2,w13],[w16,w0,w1,w107,w2,w13],[w0,w103,w1,w2,w13,w81],[w0,w103,w1,w2,w81],[w36,w0,w1,w107,w13],[w0,w103,w1,w2,w13,w19],[w0,w103,w2,w13,w19],[w73,w0,w1,w107,w2,w13],[w73,w1,w107,w2,w13],[w0,w747,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_39 : LevelN true s2_T 5 s2_d_5_39 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 266 [6769714970229367279,6772540686232317774,17853629979070427102,6769855952912244675,18338410696011014142,597886892416823506,16088478476602044166,704937444781522149,69206928713036273,6771000815102161119,66254299900014558,18069886471709327791,4606722822232833373,15402855380038984318,6770897118182105021,505088557568089935,17399927500359818736,16122103787767660855,6772558280995502837,17717142646070566735,1183871613913820671,16069695450779612130,3421881741709083654,2231259696139263755,13974426061110113543,7924654050312843079,5223083704392218544,18376620882366570227,2510158416374071661,8166987382903674591,8209823807690708703,7923264267765280576,2306957774464085857,2229998830090641182,16078574981304558476,1443457423515855126,1254465729953132302,17820732863284515891,5867611268012360045,17225834224109579767,16104334466507341665,2229285543326264342,217127134787730838,248100346049978179,17235599988951015216,3474534667902834881,3994943285162361617]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_40 : List (List Nat) := [[w0,w103,w1,w2,w54,w13],[w0,w1,w2,w54,w13],[w744,w0,w1,w2,w13],[w310,w0,w1,w107,w2,w13],[w310,w0,w1,w2,w13],[w84,w0,w1,w107,w2,w13],[w0,w103,w1,w2,w74,w13],[w38,w0,w1,w107,w2,w13],[w36,w0,w103,w1,w2,w13],[w15,w0,w1,w107,w13],[w21,w0,w103,w1,w2,w13],[w21,w0,w103,w1,w2],[w21,w0,w103,w2,w13],[w0,w103,w1,w18,w2],[w0,w103,w1,w2,w13,w22],[w14,w0,w103,w1,w2,w13],[w14,w0,w103,w1,w2],[w20,w370,w1,w2,w13],[w20,w0,w80,w2,w13],[w20,w0,w1,w2,w753,w13],[w20,w0,w1,w757,w2,w13],[w591,w0,w1,w2,w13,w104],[w591,w0,w1,w2,w104],[w591,w0,w1,w328,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_40 : LevelN true s2_T 5 s2_d_5_40 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 304 [16123721690973258223,13974410245424834054,17802279688549621736,17307934810347718174,3761087733984143885,3561772302577120526,2801233891288240355,3918203230003138097,17570194935425922830,2162580109599546398,513128041249515231,11704282902764130672,4007111797589679856,17861959980218244880,16145651995954448158,2229486058138896432,6769810112627541100,7922995858620303349,5684351022956340243,7923000383910975199,17396832583465956434,13938061841624413919,8378772756677152247,17447515463984887519,2195425618104922221,8391462191094325743,12821580396792627959,4436291813472219053,17449043060303425015,18070539874764542829,18121393046953078893,465685122765939053,8133550808513962112,1744827127731011808,17309406980359590368,11776342614708600157,17433631442328225536,13974603045750050306,3096432512905354,17540950641327290079,880136670214688257,7925398693336588016,9998536010856530419,0]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_41 : List (List Nat) := [[w591,w20,w1,w2,w65,w13],[w591,w20,w0,w71,w2,w13],[w591,w370,w1,w2,w13],[w591,w0,w80,w2,w13],[w591,w0,w1,w2,w753,w13],[w0,w1,w2,w753,w13],[w591,w0,w1,w757,w2,w13],[w0,w1056,w1,w2,w13],[w591,w23,w0,w1,w2,w13],[w591,w0,w1,w2,w65,w13],[w591,w113,w0,w1,w2,w13],[w591,w0,w1,w2,w13,w81],[w591,w0,w76,w1,w2,w13],[w38,w1276,w0,w1,w2,w13],[w21,w591,w0,w1,w2,w13],[w591,w0,w1,w2,w13,w22],[w14,w591,w0,w1,w2,w13],[w593,w0,w1,w2,w104],[w0,w329,w1,w2,w215,w13],[w20,w23,w0,w2,w13,w104],[w20,w23,w0,w2,w215,w13],[w20,w1,w2,w65,w13,w104],[w21,w23,w0,w2,w215,w13],[w20,w0,w71,w2,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_41 : LevelN true s2_T 5 s2_d_5_41 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 148 [6000728901074761439,7923035572102772447,505888456758001907,8389625994992976142,9998535637281988464,7421954262325797088,465117561749463911,2550783487659606542,15429036731356361794,5106866206594645490,18344251038458926073,14154234961136565278,13974402766803276271,6259865990138556315,17709876659942814448,1011567350987406366,5827734256353730305,14708459531485138952,528855258052173552,9614616713424205279,14708465463901352671,2232473556835724788,13974560525519353804,18194530872360886020,16564072707183271778,19100640169210]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_42 : List (List Nat) := [[w20,w16,w0,w2,w13,w104],[w20,w16,w0,w2,w104],[w20,w83,w0,w2,w13,w104],[w20,w83,w0,w2,w13],[w20,w0,w1,w2,w104,w22],[w14,w23,w0,w1,w215,w13],[w20,w0,w1,w34,w2,w13],[w320,w23,w0,w1,w2,w13],[w20,w0,w1,w2,w215,w13],[w20,w1,w2,w215,w13],[w15,w0,w1,w2,w215,w13],[w15,w1,w2,w215,w13],[w0,w1,w2,w104,w19],[w16,w0,w1,w2,w13,w104],[w16,w0,w1,w2,w104],[w16,w0,w2,w13,w104],[w83,w0,w1,w2,w13,w104],[w83,w0,w2,w13,w104],[w84,w0,w1,w2,w215,w13],[w0,w1,w2,w215,w13,w81],[w38,w0,w1,w2,w215,w13],[w36,w0,w1,w2,w13,w104],[w84,w0,w1,w2,w13,w104],[w84,w0,w1,w2,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_42 : LevelN true s2_T 5 s2_d_5_42 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 272 [1325992698316949749,6155841340159528206,2232192082006372577,9867657122876881612,2220593728443571985,16074777353772234207,18110908396300539478,6656864783427161118,17446963715990744832,17858425601177899069,6769770603698642742,317186869313074055,17930483035646861042,17223457587835889005,1177249234238252737,6187835257955233264,7790932574013513213,9646663526477733626,13974420887532625394,11094449316155155574,17983417591219025442,15861393482906976751,7412669861191610212,14298349262793203563,16232451904492019441,582545183079775216,104029665510563572,14826394304698511632,10839589111429271949,8565619364587822868,6158355115546740980,6516523353889489391,16073698974269972213,1520122411187774515,7923405617950309877,8565686795504865959,16676250084565775708,435419931715355119,17231494218178806255,2913250759789224641,13974394780971394594,2230966602142507006,7922148137322746108,8088396688823283603,4201286117333254639,10983698992887435488,15861380883626979072,9924086]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_43 : List (List Nat) := [[w38,w0,w1,w2,w104],[w36,w0,w1,w2,w215,w13],[w138,w0,w1,w2,w13,w104],[w15,w0,w1,w2,w13,w104],[w0,w1,w2,w215,w13,w19],[w21,w0,w1,w2,w215,w13],[w16,w0,w1,w2,w215,w13],[w0,w1,w18,w2,w215,w13],[w0,w1,w2,w104,w22],[w14,w0,w1,w2,w215,w13],[w14,w0,w1,w215,w13],[w0,w1,w34,w2,w13,w104],[w0,w1,w34,w2,w13],[w320,w0,w1,w2,w215,w13],[w320,w0,w1,w2,w13],[w20,w128,w1,w2,w13],[w20,w0,w777,w2,w13],[w20,w0,w1,w2,w194,w13],[w20,w0,w1,w194,w13],[w20,w0,w1,w195,w2,w13],[w20,w0,w1,w195,w13],[w593,w0,w1,w328,w2,w13],[w593,w0,w1,w328,w2],[w593,w20,w1,w2,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_43 : LevelN true s2_T 5 s2_d_5_43 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 305 [9718689303220981984,6187680162147282444,2233089283724426749,215080937255737852,12064570243153940512,13974488207651648991,10609914456935780543,14928855698798450399,10871471169932304113,1254654870247567204,6981838835502817014,12704089343456275952,2231061297634045428,7922219674297046285,6874658999907514313,2230411973494402558,18245223631942364,7056950758420374909,18018091713301636396,16627393145979520621,13894149153488126497,14298352234537410406,10871471170028756844,14276118105703278204,4853030959651706210,14203846860425916737,7923853055799550725,2752844239376279255,16176936929267242595,16087667455763017744,581773676892848806,6923070885917175301,3850000463655870192,16144004603015451119,16091367293089505297,2098380683288249430,11127814594204077571,50395522200176129,753753708546402015,16073593780823852291,11151457058683816614,78076122836881903,14610222007018520846,17294699012747501296,16116815122627775085,4405602973253286]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_44 : List (List Nat) := [[w593,w20,w0,w71,w2,w13],[w593,w128,w1,w2,w13],[w593,w0,w777,w2,w13],[w593,w0,w1,w2,w194,w13],[w593,w0,w1,w194,w13],[w0,w1,w2,w194,w13],[w0,w1,w2,w327],[w593,w0,w1,w195,w2,w13],[w593,w0,w1,w195,w13],[w0,w1,w195,w2,w13],[w0,w1,w195,w13],[w593,w23,w0,w1,w2,w13],[w593,w23,w0,w2,w13],[w593,w0,w1,w2,w65,w13],[w593,w113,w0,w1,w2,w13],[w593,w200,w0,w1,w2,w13],[w593,w0,w76,w1,w2,w13],[w593,w1277,w0,w1,w2,w13],[w593,w0,w71,w1,w2,w13],[w593,w0,w71,w2,w13],[w593,w16,w0,w2,w13],[w593,w0,w1,w18,w2,w13],[w593,w88,w0,w1,w2,w13],[w20,w23,w0,w328,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_44 : LevelN true s2_T 5 s2_d_5_44 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 247 [17989311117724460767,74309781285751405,22548157140754190,94581149997785109,1216030645737450992,7923249362374454768,1017003108608573509,1446805703181136386,5068298173694471936,17465658017044983282,5239620709345545069,17750475509125799749,16072787104580897645,14276114736050405814,13177253242344572163,1525909870010778377,445045968604451584,3502514014696632065,3251301204585541712,17236737375255785237,1356128650485785297,17267594745743593967,17302115218723238545,17993814985920210269,18171214113485556845,13974456463548581662,16105666042710323007,17238774363153440341,6660247643885662929,17677422313441402608,2509049996984155245,17723197181266153967,16077377794332638494,17425818810721368518,16091672385023959387,3471464970869234630,15127425178436093663,2232878177093545826,4624537146568054]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_45 : List (List Nat) := [[w20,w23,w0,w329,w2,w13],[w20,w1,w328,w2,w65,w13],[w21,w23,w0,w329,w2,w13],[w20,w0,w71,w328,w2,w13],[w532,w23,w329,w1,w2,w13],[w20,w16,w0,w328,w2,w13],[w20,w16,w0,w328,w2],[w20,w0,w1,w2,w307,w13],[w331,w20,w0,w1,w2,w13],[w20,w0,w1,w328,w2,w22],[w14,w23,w0,w329,w1,w13],[w0,w329,w267,w1,w2,w13],[w21,w0,w1,w328,w2,w13],[w20,w0,w329,w1,w2,w13],[w0,w329,w1,w2,w65,w13],[w0,w329,w1,w65,w13],[w16,w0,w1,w328,w2],[w84,w0,w329,w1,w2,w13],[w0,w329,w1,w2,w13,w81],[w38,w0,w329,w1,w2,w13],[w36,w0,w1,w328,w2,w13],[w0,w329,w1,w2,w74,w13],[w159,w0,w1,w328,w2,w13],[w0,w329,w1,w2,w13,w742]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_45 : LevelN true s2_T 5 s2_d_5_45 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 179 [16078652476202272479,17819651890009276358,15483358192942968157,5579383617574759921,1088958442465777375,6259757457518173948,5696512234253377366,18430663845360361242,17249789320420408606,2229816311081362625,13850944757076000061,2230345446762606857,18391890469479579197,16129463937548558608,2315466857847914453,16082609759503991058,13529357685710994821,9254319049271091712,76575427794358767,5698545698845782241,7922040024545367066,17819651901178720461,17231396685883895149,2442885806745957585,5998352644197244674,17253578046651557599,2072200629856966097,12625616185749291841,45]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_46 : List (List Nat) := [[w0,w1,w2,w307,w13],[w331,w0,w1,w328,w2,w13],[w331,w0,w1,w2,w13],[w84,w0,w1,w328,w2],[w38,w0,w1,w328,w2,w13],[w38,w0,w1,w328,w2],[w15,w0,w1,w328,w2,w13],[w0,w329,w1,w2,w13,w19],[w21,w0,w329,w1,w2,w13],[w16,w0,w329,w1,w2,w13],[w0,w329,w1,w2,w13,w22],[w0,w329,w1,w13,w22],[w14,w0,w329,w1,w13],[w14,w0,w1,w328,w2,w13],[w20,w149,w0,w1,w2,w13],[w20,w23,w15,w1,w2,w13],[w20,w23,w0,w2,w13,w19],[w21,w20,w23,w0,w2,w13],[w20,w16,w23,w0,w2,w13],[w20,w23,w84,w1,w2,w13],[w20,w23,w0,w2,w74,w13],[w38,w20,w23,w1,w2,w13],[w20,w36,w23,w0,w2,w13],[w20,w23,w149,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_46 : LevelN true s2_T 5 s2_d_5_46 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 198 [11876536613614446303,17248846455249125702,4689375450461854817,17571746052174131251,15483363226421583134,16145651439585029624,31531094900738160,15127421625699123695,602671941296195445,17501170473048068591,16103848755145170206,4181344807909538022,17236673115347611409,5828841470914725585,10335182249493391071,2232368003926122289,7862994069080456636,7925593306823466742,4914092617613132927,5723502341878176499,14276125753714865887,1414657025840923253,2157645531838160628,2450148550470922058,2157340898326061535,2229633833783727226,17481317860706809965,1492611155232682226,2]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_47 : List (List Nat) := [[w20,w149,w0,w2,w13],[w20,w149,w1,w2,w13],[w20,w23,w0,w18,w2,w13],[w20,w23,w0,w2,w13,w22],[w14,w20,w23,w0,w2,w13],[w14,w20,w23,w1,w2,w13],[w20,w388,w0,w1,w2,w13],[w20,w388,w0,w2,w13],[w20,w0,w1,w2,w13,w221],[w20,w126,w0,w1,w2,w13],[w20,w15,w1,w2,w65,w13],[w20,w15,w0,w71,w2,w13],[w20,w16,w15,w0,w2,w13],[w20,w15,w0,w1,w13,w22],[w14,w20,w15,w0,w1,w13],[w20,w0,w1,w17,w2,w13],[w0,w4,w1,w2,w13,w19],[w21,w23,w0,w2,w13,w19],[w21,w23,w0,w2,w19],[w20,w113,w1,w2,w65,w13],[w20,w84,w1,w2,w65,w13],[w20,w1,w2,w65,w13,w81],[w38,w20,w1,w2,w65,w13],[w20,w200,w1,w2,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_47 : LevelN true s2_T 5 s2_d_5_47 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 180 [17297866506414120992,16072786097661310317,2229529501469896967,14708459260408175595,9646429014961811219,15127375772864290546,2230620879521181926,2472614682483958492,6952980610572623344,513121870675833876,17513938737303651342,16084555418840005662,2229370626109298951,17301712525770749309,2232935625681042718,4022259258008468380,15122865713781348081,13920062432550804989,107518794467980255,16176361447813009903,9079080459806250975,4719205912407490849,10799402580725653500,1720335895863852530,17397184461221756406,9078911735250780541,649608111755226945,12651031309312921611,17738587082795904846,13055368069982293278,4704607148617691876,18237291238195271647,447860768912695677,17224921531317875343,16119911319471115393,18271054199701565735,16087559302220302957,17504508715819988263,10248829]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_48 : List (List Nat) := [[w20,w0,w251,w1,w2,w13],[w20,w0,w71,w2,w65,w13],[w20,w16,w0,w2,w65,w13],[w20,w0,w1,w18,w65,w13],[w14,w23,w0,w1,w2,w19],[w20,w0,w1,w2,w178,w13],[w20,w0,w1,w2,w13,w815],[w179,w20,w0,w1,w2,w13],[w796,w23,w0,w1,w2,w13],[w20,w1,w17,w2,w65,w13],[w20,w1,w17,w2,w13],[w0,w4,w2,w13,w19],[w20,w76,w1,w2,w65,w13],[w20,w1,w2,w65,w74,w13],[w38,w23,w0,w2,w13,w19],[w20,w36,w1,w2,w65,w13],[w20,w251,w1,w2,w65,w13],[w20,w251,w1,w2,w13],[w20,w1,w2,w65,w647,w13],[w593,w23,w0,w2,w13,w19],[w20,w253,w1,w2,w65,w13],[w20,w71,w1,w2,w65,w13],[w20,w71,w2,w65,w13],[w20,w1,w2,w65,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_48 : LevelN true s2_T 5 s2_d_5_48 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 189 [6043623935357612066,17255772797394231038,10168832143500913105,11708788555882069496,2873027198556340719,7922842055149256184,2873226459628101455,18429274414774349575,18107037832284459767,17788938987985538334,7923253584326148179,2232140406879022943,10393727603019019097,16099350447258698223,17454860335996402818,5530964825850222110,9075959675920295647,251621591029899234,4025960522909864431,4025963177716817650,17255272394070175220,4026045984610965601,11780846218639539703,10483811840942592495,4026216425917030895,9362711779371875836,16128373161264608015,2230418843522629175,7506920086836279981,16102670989950797791,2230486739439186503,6088300345156578477,4552559532054940148,1100154575507578356,17250050960973618952,17674340469333555665,15127311468376123678,16072715878400126763,10515699761202463362,17263561759441153998,17851458562557959121,15695589932417612062,17276926682618954223,18250801724953443425,13533861876465656957,13267319195605651951,17236821628640281585,129794003353730001]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_49 : List (List Nat) := [[w21,w20,w1,w2,w65,w13],[w20,w16,w1,w2,w65,w13],[w20,w16,w2,w65,w13],[w20,w1,w18,w2,w65,w13],[w20,w1,w18,w65,w13],[w20,w1,w2,w65,w13,w22],[w14,w20,w1,w2,w65,w13],[w14,w23,w0,w2,w13,w19],[w14,w23,w0,w2,w19],[w20,w1,w2,w178,w65,w13],[w20,w1,w2,w65,w13,w815],[w179,w20,w1,w2,w65,w13],[w796,w23,w0,w2,w13,w19],[w20,w0,w348,w1,w2,w13],[w20,w0,w348,w2,w13],[w20,w0,w1,w2,w13,w182],[w20,w0,w1,w2,w183,w13],[w21,w23,w15,w1,w2,w13],[w21,w23,w113,w1,w2,w13],[w21,w23,w0,w2,w74,w13],[w21,w36,w23,w0,w2,w13],[w21,w16,w23,w0,w2,w13],[w21,w23,w0,w1,w2,w22],[w21,w88,w23,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_49 : LevelN true s2_T 5 s2_d_5_49 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 203 [6331908784912208863,16110921751778520312,9077946091961186914,6259939151912099684,9430312760981839659,15383733131788250611,7056909256905086943,9079071991386992588,15127351995723669254,2230221339449876460,2231084877002701048,16137701415601435357,18012180733008736311,16124432520679773309,9077119256817954919,2230087890621685654,17273131937684191942,16129217646555004369,18070164630170173031,8637652230425540221,14276114396750622193,7926015519396536062,17827463891148185569,17255117515548215165,13852509010436332641,17354304253165229023,5178951517270381437,14780516386782674426,8610309057308687860,17301409645461164527,17086363060675931422,10168840401408458227,8637824362072579833,16119365968270097916,17504681388117259623,11780837857402875166,1010762206050669023,9238023793201647,9074930811421520607,1009237183497629943,16084744542637649669,15691086458216453255,12789642429674102512,6980412837571624432,4466424172649455348,9790756861711474607,17288986844586647289,16136465613196304337,17221890249471163671,1720202419429682897,9790808263754194686,9015924046472707581,17984808437018482042,17299416852018331501,17770393781344901245,16076018836748306813,3095261459]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_50 : List (List Nat) := [[w21,w425,w0,w2,w13],[w21,w23,w0,w433,w2,w13],[w21,w23,w433,w2,w13],[w21,w23,w138,w0,w2,w13],[w21,w23,w138,w2,w13],[w20,w348,w1,w2,w13],[w21,w23,w0,w2,w272,w13],[w21,w23,w0,w226,w2,w13],[w21,w23,w15,w0,w2,w13],[w21,w23,w15,w2,w13],[w21,w23,w0,w2,w65,w13],[w21,w219,w20,w1,w2,w13],[w21,w23,w113,w0,w2,w13],[w21,w23,w113,w2,w13],[w21,w23,w84,w0,w2,w13],[w21,w23,w0,w2,w13,w81],[w38,w21,w23,w0,w2,w13],[w21,w23,w200,w0,w2,w13],[w21,w23,w0,w18,w2,w13],[w21,w23,w0,w2,w13,w22],[w21,w23,w0,w2,w22],[w21,w14,w23,w0,w2,w13],[w21,w88,w23,w0,w2,w13],[w21,w88,w23,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_50 : LevelN true s2_T 5 s2_d_5_50 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 258 [15127380377064108100,18402252679240676591,17768916430272011849,16469699992048499998,16456929221714779889,12213192195184360945,2229542064512276447,1017518864139678222,5011695994846191346,10943722346712504287,3061869024985644543,6770158383065931508,16090533539170348854,17280856323350545319,7673559441466253807,18309348596009904095,16098347696755175411,9077471102736662167,16419843498674438104,15744017670300401151,12096403943752378335,14276125048282119679,238112127343885815,18277823346541626847,13249374040876376058,8898539708340731380,1017519976765503455,16139483584676360015,5460085659624471223,17728172524637740276,16130625013241294366,2233706112270335671,3323358316289454172,10943532131349831420,15095496025417874937,16136465592437465583,6770464808139358038,17638312515666960270,16103884866438782077,17224799488049019079,17584057304836201169,1648272804263366174,16074840138280394566,12474679600665721799,17864792350805423943,14402364025184509214,4928591041267758070,17354585273144428511,16094033225342459261,9074937828214699109,9790792046119214986,16075156828895395325,9076589292867679446,12096507511903346509,3323364844631719422,10195577637976178166,16428446303932776255,16087823173324232671,18075161309608867767,17498700740392631677,6760447869665135997,1908958446782683103,18435449539658700767,1431870846600679037,16117114198665676273,3034512715808695]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_51 : List (List Nat) := [[w20,w177,w0,w1,w2,w13],[w16,w165,w0,w1,w2,w13],[w20,w418,w0,w1,w2,w13],[w20,w983,w0,w1,w2,w13],[w20,w0,w1,w2,w13,w279],[w576,w20,w0,w1,w2,w13],[w20,w0,w280,w1,w2,w13],[w20,w113,w0,w71,w2,w13],[w20,w16,w113,w0,w2,w13],[w20,w113,w0,w1,w18,w13],[w14,w16,w23,w0,w1,w2],[w20,w425,w0,w1,w2,w13],[w20,w425,w0,w2,w13],[w20,w0,w1,w2,w659,w13],[w20,w1034,w0,w1,w2,w13],[w20,w84,w1,w2,w13,w81],[w20,w84,w0,w71,w2,w13],[w20,w16,w84,w0,w2,w13],[w20,w0,w1,w597,w2,w13],[w0,w502,w1,w2,w74,w13],[w20,w200,w1,w2,w13,w81],[w20,w0,w71,w2,w13,w81],[w20,w16,w0,w2,w13,w81],[w20,w0,w117,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_51 : LevelN true s2_T 5 s2_d_5_51 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 143 [17600104843461004066,7862991478521302317,17431146309304124676,16076100122093629053,12208685794019181543,3971885780838546935,16077426201795895031,17528818029790426343,4912854244283118100,7961783606292214255,7918442237407056367,17719377203470046943,2229287241735158285,2229300240673800798,17438061107598000540,10983702651798053089,713784260012921327,16708264998611189939,5617514247313325563,16708124954599747363,17412872898728590845,157317982742083437,4763223042920747611,3696876916041643999,3422168265181856239,4900518892046790130]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_52 : List (List Nat) := [[w20,w0,w117,w2,w13,w81],[w20,w0,w117,w2,w13],[w20,w83,w0,w2,w13,w81],[w20,w0,w1,w402,w2,w13],[w186,w23,w0,w1,w2,w13],[w20,w0,w794,w1,w2,w13],[w20,w0,w794,w2,w13],[w20,w0,w1,w2,w198,w13],[w20,w0,w1,w198,w13],[w20,w0,w1,w199,w2,w13],[w20,w0,w1,w199,w13],[w38,w20,w200,w1,w2,w13],[w38,w20,w0,w71,w2,w13],[w38,w20,w16,w0,w2,w13],[w20,w596,w0,w1,w2,w13],[w36,w501,w0,w1,w2,w13],[w20,w268,w0,w1,w2,w13],[w20,w200,w0,w1,w56,w13],[w20,w0,w1,w2,w56,w13],[w20,w0,w1,w56,w13],[w20,w200,w39,w0,w1,w13],[w20,w39,w0,w1,w2,w13],[w20,w39,w0,w1,w13],[w20,w200,w0,w71,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_52 : LevelN true s2_T 5 s2_d_5_52 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 251 [2469118252010410479,4332167124961617375,17245888732416712442,2229325655389251025,1419187898212546557,17513256361067014111,17443142780044155229,16114563316832312350,2229809880823165479,2873030505230368606,6951800732165159683,15127512455685480176,2229528153467379605,17654135698925948633,15127421625693161581,4791258726146302117,17861152418368577280,906876104146935561,2584800126440505523,15127315184004620042,5944181330264776821,16708211646133140976,17861257971443400186,9077277587180221535,17663108802132893647,6187802925589278589,16068999549856849954,13178077051445383432,7522664042236803039,9926477862911352566,639239555349096415,6769520705633525522,18167230517864261254,15127347065197981176,9077283358350303142,639318242908167951,7935052310465514998,3528955068970044924,703621204521082355,16085165853523189489,2648059664995908104,10229711521714724722,2232669271820988336,639230213043832958,11668676559500250622,17501144244107026954,65405]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_53 : List (List Nat) := [[w20,w16,w200,w0,w2,w13],[w20,w0,w1,w505,w2,w13],[w84,w0,w1,w632,w2,w13],[w20,w0,w1,w229,w2,w13],[w20,w76,w1,w229,w2,w13],[w20,w1,w229,w2,w13],[w20,w73,w76,w1,w2,w13],[w38,w23,w84,w1,w2,w13],[w20,w0,w816,w1,w2,w13],[w20,w0,w1,w2,w13,w265],[w621,w20,w0,w1,w2,w13],[w20,w266,w0,w1,w2,w13],[w20,w0,w76,w2,w74,w13],[w20,w0,w76,w71,w2,w13],[w20,w16,w0,w76,w2,w13],[w20,w401,w0,w1,w2,w13],[w20,w401,w1,w2,w13],[w20,w0,w71,w2,w74,w13],[w20,w0,w1,w2,w185,w13],[w186,w20,w0,w1,w2,w13],[w38,w653,w0,w1,w2,w13],[w20,w506,w0,w1,w2,w13],[w20,w0,w187,w1,w2,w13],[w826,w23,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_53 : LevelN true s2_T 5 s2_d_5_53 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 151 [16105028333205073394,17849136414436118280,17222367782351109662,3765608281296282289,7922821038449148399,2230907854175465428,16280268071506167885,17296990871771209671,10306736164398104973,5813872347852201462,17819933318067835375,10228578410870833549,16100377936132173969,1792211244215795574,6493903796967800306,16074179288167976438,10231779091641399320,17343184447647309761,2229598579619470109,17430551165419006094,1082206216414620702,6771066515331735373,327670945070117148,1792152531520512495,13322191956575195231,16430262013525549551,420557681193840672]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_54 : List (List Nat) := [[w38,w23,w0,w1,w198,w13],[w20,w0,w1,w2,w13,w55],[w20,w0,w1,w2,w55],[w646,w23,w0,w1,w2,w13],[w38,w23,w0,w1,w199,w13],[w20,w0,w1,w2,w37,w13],[w20,w0,w1,w2,w37],[w38,w23,w15,w1,w2,w13],[w38,w23,w113,w1,w2,w13],[w38,w23,w200,w1,w2,w13],[w20,w0,w267,w1,w2,w13],[w20,w267,w1,w2,w13],[w20,w0,w1,w2,w13,w150],[w20,w0,w1,w2,w150],[w20,w0,w1,w393,w2,w13],[w20,w0,w1,w393,w2],[w20,w36,w0,w71,w2,w13],[w20,w0,w1,w48,w2,w13],[w15,w0,w1,w5,w2,w13],[w20,w0,w1,w129,w2,w13],[w21,w20,w0,w71,w2,w13],[w20,w0,w1,w2,w575,w13],[w20,w147,w0,w1,w2,w13],[w20,w0,w71,w2,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_54 : LevelN true s2_T 5 s2_d_5_54 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 237 [16095128322429215215,17223188074342997830,17521499689788167377,17542610779582513585,5106807932476368477,17938645798549910879,7197297508584054637,17809730340818069727,3342215773160419981,16280452050675655151,5219091758338473992,17833249566130894704,11713292159796937357,6770485973142921028,11393815784408966838,7924632060126064118,16101461509468452079,10229109478231243816,7057037871867813858,6908026999267061854,5617569966171496188,2231126928976699388,17386110092846782878,13969906069481335581,1313044485491593771,16280236681383047505,16272614945550032873,12546730942922382832,17236540152179716368,12546729581544965089,1552649996738688769,1673332707961061871,4242935167841672945,3585409569191301489,7862987078577877777,10230276331217084187,17884884534670856563,16092309188442582589,17631361594112734264,9649940826438586,6569014922940709903,6919712586482310912,1366312655436652272,16085069922143198704,16100898559894686264,4210293175186488120,800991]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_55 : List (List Nat) := [[w20,w16,w0,w71,w2,w13],[w20,w16,w0,w71,w2],[w20,w0,w71,w1,w2,w22],[w14,w23,w15,w0,w1,w13],[w20,w0,w71,w48,w2,w13],[w20,w0,w48,w2,w13],[w15,w1,w5,w2,w13],[w20,w512,w0,w71,w2,w13],[w20,w0,w71,w129,w2,w13],[w20,w0,w129,w2,w13],[w20,w159,w0,w71,w2,w13],[w503,w23,w15,w1,w2,w13],[w20,w0,w816,w71,w2,w13],[w20,w0,w71,w2,w575,w13],[w826,w23,w15,w1,w2,w13],[w20,w147,w0,w71,w2,w13],[w20,w0,w71,w18,w2,w13],[w20,w0,w71,w2,w13,w22],[w20,w0,w71,w2,w22],[w14,w20,w0,w71,w2,w13],[w14,w23,w15,w1,w2,w13],[w14,w23,w15,w1,w13],[w20,w620,w0,w1,w2,w13],[w20,w620,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_55 : LevelN true s2_T 5 s2_d_5_55 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 209 [10839595734762009567,1459474378207235569,2177735864566233311,16071931028477396959,16280303725772208952,17434523920127025041,5179093353448323677,15429037338570453322,4332173145445522936,16090504153926622705,18106686165555739188,17223046949552987678,17985722087811042017,2232677016756286029,17679477323438421974,2230793695071782029,16124151038660702910,17962852874177634743,18378958830189328158,11857402646744048781,7923404179087501778,4598719538631466918,5250990659714541535,2230526595686326051,17434082833946572478,16469100535672782366,4247087557017290975,1229407802360979951,17680931896819442159,1095938156347225229,4098242546431659505,16280428325552135931,6403966447727992588,18146725766016302584,17263860873456186812,10228932728005287137,9078470557235801860,2230686025012207377,16119946508242972718,17275071428371020888,16137960963304283361,3323373078080188520,15916266221346955507,17318556935418492127,17241624300010579341,12493530335632567009,17313208696648583391,18367332500805435349,16101070106219447693,9076925742754692935,16280251109862403934,17312212434172322317,123781211789]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_56 : List (List Nat) := [[w20,w0,w1,w18,w2,w19],[w14,w20,w0,w1,w2,w19],[w20,w0,w1,w332,w2,w13],[w179,w23,w0,w1,w2,w13],[w21,w507,w0,w1,w2,w13],[w20,w507,w0,w1,w2,w13],[w20,w0,w433,w1,w2,w13],[w20,w0,w1,w2,w272,w13],[w20,w0,w1,w226,w2,w13],[w21,w20,w16,w0,w2,w13],[w21,w20,w0,w1,w2,w22],[w21,w88,w20,w0,w1,w2],[w20,w0,w131,w1,w2,w13],[w20,w131,w1,w2,w13],[w20,w0,w1,w2,w154,w13],[w20,w0,w166,w1,w2,w13],[w20,w16,w0,w1,w18,w2],[w14,w20,w16,w0,w1,w2],[w16,w83,w0,w2,w13],[w20,w16,w0,w131,w2,w13],[w20,w16,w131,w2,w13],[w20,w0,w131,w2,w13],[w20,w16,w370,w0,w2,w13],[w20,w16,w370,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_56 : LevelN true s2_T 5 s2_d_5_56 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 210 [4017755635058009055,2701586364448417247,17696487864342081615,16280351290781836941,6769767209913945938,17452994404021040090,2231067281811103262,18160448085594731734,2613125784206853501,13974394806560814624,17510476795698732935,9619109252147907421,1081494993564306929,16005495913295859473,5042859636345609971,17967074435650467295,16005495113121601566,1224259776480743978,1792359954802638324,2229387429284470556,17245639697660509406,16397026845052076769,17371230905859465439,8709707890236077965,6980369887960358772,8709692283280147706,7461900777350589941,10228273857184263948,17408538953124802935,12073571248843604797,6426067975382202591,16273631845319937522,10228210825567899120,10230751320392327123,2488484190594064136,12424855738376225263,17501536733067643938,6781428038651443085,4075186152395274463,6381025115762778607]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_57 : List (List Nat) := [[w20,w16,w0,w2,w154,w13],[w20,w16,w0,w166,w2,w13],[w20,w16,w0,w18,w2,w13],[w20,w16,w0,w18,w2],[w20,w16,w0,w2,w13,w22],[w14,w20,w16,w0,w2,w13],[w14,w20,w16,w0,w2],[w14,w23,w113,w1,w2,w13],[w20,w0,w1,w2,w115,w13],[w0,w1,w18,w2,w115,w13],[w0,w1,w2,w115,w13],[w828,w0,w1,w18,w2,w13],[w828,w0,w1,w2,w13],[w20,w0,w1,w2,w508,w13],[w20,w1,w18,w2,w508,w13],[w20,w1,w2,w508,w13],[w257,w20,w1,w18,w2,w13],[w257,w20,w1,w2,w13],[w257,w23,w0,w1,w2,w13],[w14,w20,w0,w1,w18,w13],[w14,w23,w0,w1,w18,w13],[w20,w0,w1,w18,w2,w22],[w20,w0,w1,w18,w13,w22],[w798,w0,w1,w2,w13,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_57 : LevelN true s2_T 5 s2_d_5_57 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 225 [17501533387556944095,7533957225702578143,10230340928275097823,16280381321292341223,6771594006639980291,10230989640027398064,9862608847142182840,5747995856005991933,688487281394748926,18052080964975302879,16089265733009088349,10992713333199272488,17881506283785459935,17383365633875375485,1104825556884483709,17442199335114018289,6150102847827449229,7606014110000734703,17913313231031563743,16116568844673209741,7857756024550522248,17588772441150294239,4891453933843588733,2229951357720453615,3961046575649521110,17353199844469204959,8138548851635120269,15127398999887929839,928285867999502566,18052924604732106975,2233109073847585165,16961101451198035727,3460453436160052723,7317768882486857951,2994314185587302129,2233390549625346800,9862730961513839119,16083200548940218555,117338781581702040,220117627434632238,1913463081498152439,2229298897152420063,4219295790011766230,11015573279452335600,17571231514901837116,1293077719216507533,14276117775527291103,4008952302280437]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_58 : List (List Nat) := [[w798,w0,w1,w2,w13],[w20,w0,w1,w375,w2,w13],[w0,w114,w1,w2,w13,w22],[w0,w114,w1,w2,w13],[w20,w356,w0,w1,w2,w13],[w20,w0,w414,w1,w2,w13],[w20,w0,w414,w2,w13,w22],[w20,w0,w414,w2,w13],[w20,w170,w0,w2,w13,w22],[w20,w170,w0,w2,w13],[w14,w20,w0,w1,w2,w22],[w14,w23,w0,w1,w2,w22],[w14,w374,w0,w1,w2,w13],[w20,w374,w0,w1,w2,w13],[w374,w0,w1,w2,w13],[w14,w1278,w0,w1,w2,w13],[w1278,w0,w1,w2,w13],[w14,w20,w258,w1,w2,w13],[w20,w0,w258,w1,w2,w13],[w20,w258,w1,w2,w13],[w14,w20,w285,w1,w2,w13],[w20,w285,w1,w2,w13],[w14,w20,w0,w358,w2,w13],[w20,w0,w358,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_58 : LevelN true s2_T 5 s2_d_5_58 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 255 [8072074511733756128,17751890035527376656,16079780252808592926,16130803289469875671,17452981714229986311,18412931645136997662,16098835909312511101,2469223770039908520,17250568259446792415,17989874194968421601,15455775738382589726,1220868442281992687,1277489520440176943,1518114941931886047,17286642705323074062,16121353898070885345,15267747053709507752,16107843105854302431,14108244856046291544,11015686911681491465,6197804332906193414,7556969608137244151,14595588774493130233,8133397512532914671,231659416376643080,17557528456742353119,17449512975596439070,17397162161531224445,4995391540690889613,14975013069469381666,4219297363344592368,17706147796936159727,12217701491002272653,586557627754929920,16137960901872574547,17706147175726257560,211986916887688113,2454834604740120865,88757947034140145]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_59 : List (List Nat) := [[w14,w20,w0,w171,w2,w13],[w20,w0,w171,w1,w2,w13],[w20,w0,w171,w2,w13],[w14,w88,w20,w0,w1,w2],[w14,w88,w20,w0,w1,w13],[w14,w335,w0,w1,w2,w13],[w20,w110,w0,w1,w2,w13],[w110,w0,w1,w2,w13],[w14,w336,w0,w1,w2,w13],[w799,w0,w1,w2,w13],[w20,w0,w702,w1,w2,w13],[w20,w0,w207,w1,w2,w13],[w15,w0,w1,w345,w2,w13],[w15,w0,w348,w1,w2,w13],[w15,w0,w1,w2,w13,w182],[w15,w0,w1,w2,w183,w13],[w15,w0,w1,w2,w65,w13],[w15,w0,w1,w65,w13],[w21,w0,w1,w129,w2,w13],[w21,w159,w0,w1,w2,w13],[w21,w0,w1,w2,w575,w13],[w21,w147,w0,w1,w2,w13],[w21,w16,w0,w1,w2,w13],[w21,w16,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_59 : LevelN true s2_T 5 s2_d_5_59 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 222 [10228074486125092659,6493893861987971034,10230604810947716110,3688200669147120743,16280239415515825491,17395028178423987044,17701643813999598221,16084116726068354846,17433978802876118952,3931075330233987701,9312876960028063711,3483312623832007200,1716416271374631135,5629203180916560367,16581967512021143028,16088702833092978166,4351021910630204791,988011214465401600,17376732275118305550,5124801954092913213,373551315230924533,1004514857374052098,868918076118081718,146418797903016431,17236115310945432047,17433187989587014385,17638593354102933458,4548338815667814174,10128017356882046721,5104301252951117298,17303235346578333588,4702541822718684045,17588153645462122991,14474355591618030477,10231273316745606471,16072861948681917532,2046786015432]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_60 : List (List Nat) := [[w21,w0,w71,w2,w74,w13],[w21,w36,w0,w71,w2,w13],[w21,w0,w71,w2,w19],[w21,w16,w0,w71,w2],[w21,w0,w71,w1,w2,w22],[w21,w88,w0,w71,w1,w2],[w21,w0,w433,w71,w2,w13],[w21,w138,w0,w71,w2,w13],[w15,w348,w1,w2,w13],[w21,w0,w71,w2,w272,w13],[w21,w0,w71,w226,w2,w13],[w15,w1,w2,w65,w13],[w21,w0,w71,w129,w2,w13],[w21,w0,w129,w2,w13],[w21,w159,w0,w71,w2,w13],[w21,w15,w0,w71,w2,w13],[w21,w0,w71,w2,w65,w13],[w21,w219,w15,w1,w2,w13],[w21,w113,w0,w71,w2,w13],[w21,w0,w71,w2,w575,w13],[w21,w147,w0,w71,w2,w13],[w21,w16,w0,w2,w13],[w21,w0,w71,w2,w22],[w21,w88,w0,w71,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_60 : LevelN true s2_T 5 s2_d_5_60 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 191 [8437317743256833521,10229174804521382116,16088903834855044109,17506036709688570328,10229132216520089329,16076664159025098557,17279341978565178840,16070050105246509937,17282015978227452179,17538670190910195873,2230494709897813952,17250178482447447375,17430619937976578801,16135709161343143309,729290073468923864,17356790440105550392,7056931936277561444,10229602057889641613,7052546366779219837,17627056291070599063,2201684406884605069,16086450989130117615,1503933826651079912,17791716022704201478,10228342290261692190,17583283431790927646,17270897695441018253,6299666025225151985,12030537982493029687,5701263852707307281,7340654697006857561,16780225234198236660,17897832130312894301,5660449818015321886,2107664461893111]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_61 : List (List Nat) := [[w21,w0,w433,w1,w2,w13],[w21,w138,w0,w1,w2,w13],[w21,w0,w71,w2,w13],[w621,w0,w1,w2,w13],[w21,w0,w1,w2,w272,w13],[w0,w1,w2,w272,w13],[w646,w0,w1,w2,w13],[w21,w0,w1,w226,w2,w13],[w0,w1,w226,w2,w13],[w21,w0,w1,w2,w19],[w21,w15,w0,w1,w2,w13],[w21,w0,w1,w2,w65,w13],[w21,w219,w0,w1,w2,w13],[w21,w113,w0,w1,w2,w13],[w21,w84,w0,w1,w2,w13],[w21,w200,w0,w1,w2,w13],[w21,w0,w1,w2,w74,w13],[w21,w36,w0,w1,w2,w13],[w21,w0,w1,w18,w2,w13],[w21,w0,w1,w2,w22],[w21,w88,w0,w1,w2,w13],[w21,w88,w0,w1,w2],[w73,w15,w1,w2,w13],[w159,w0,w71,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_61 : LevelN true s2_T 5 s2_d_5_61 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 250 [10860183059786448932,16101640007011201252,7718873170021991956,4990848491386242092,6854187241157444404,3847271729349132810,5778388818974344785,2314955439723115590,17933127094241458399,7139266658288045552,1735028858750776147,4897909798623711556,12666361826738710000,17231407661428412196,10227815001466279665,17630731583318066319,2618546242866175836,16139486608614617583,17433230953514138872,17433395674524644502,13321385671705075650,18121095796375478110,8427296280284575701,13047308520902029423,17512774194368212831,1384699101722930974,16104746919917909329,811174727980551416,31698877444726275,17945119415852794628,74782697824413]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_62 : List (List Nat) := [[w15,w0,w1,w2,w13,w517],[w509,w0,w71,w1,w2,w13],[w515,w0,w1,w378,w2,w13],[w515,w0,w378,w2,w13],[w515,w0,w1,w2,w13,w221],[w147,w512,w0,w1,w2,w13],[w515,w15,w0,w1,w13,w22],[w159,w0,w1,w129,w2,w13],[w16,w0,w71,w1,w129,w2],[w16,w0,w1,w129,w2,w13],[w825,w0,w1,w378,w2,w13],[w0,w1,w378,w2,w13,w221],[w826,w0,w1,w378,w2,w13],[w147,w0,w1,w129,w2,w13],[w15,w75,w1,w378,w2,w13],[w15,w0,w1,w378,w65,w13],[w15,w1,w378,w2,w65,w13],[w15,w0,w378,w2,w13,w19],[w21,w15,w0,w378,w2,w13],[w15,w0,w1,w2,w74,w13],[w38,w0,w71,w1,w2,w13],[w15,w0,w1,w133,w2,w13],[w15,w0,w1,w2,w13,w843],[w382,w15,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_62 : LevelN true s2_T 5 s2_d_5_62 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 163 [364238546052778463,17817497779109595959,6620836225650483357,17906064661478764768,17221959167498616606,9160022609434205153,17601333014640565754,14407560156058961949,16087550689954755055,16078207052976965361,9160024915015758617,5881121767072538111,16069563783475830513,2231562061452540145,12798655478421722255,9867931045072859457,2353396814638356959,2232535403571650290,18270856243081772175,1084057025211717406,17239373786730405628,17753926357343009009,2229292841249296158,16780131228881782726,18194281489281703746,11033520337486578333,17698899099538890495,2230419921199079198,16086522560633599375,4220417150426217769,16091436204768045535,60682793]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_63 : List (List Nat) := [[w573,w0,w71,w1,w2,w13],[w15,w0,w1,w378,w13,w22],[w14,w15,w0,w1,w378,w13],[w75,w0,w1,w378,w2,w13],[w75,w1,w378,w2,w13],[w15,w0,w1,w378,w2,w13],[w0,w1,w378,w2,w65,w13],[w0,w129,w2,w13,w19],[w84,w0,w1,w378,w2,w13],[w0,w1,w378,w2,w13,w81],[w38,w0,w1,w378,w2,w13],[w36,w0,w1,w129,w2,w13],[w84,w0,w1,w129,w2,w13],[w84,w1,w129,w2,w13],[w38,w0,w1,w129,w2,w13],[w36,w0,w378,w2,w13],[w15,w0,w1,w129,w2,w13],[w0,w378,w2,w13,w19],[w21,w0,w1,w378,w2,w13],[w21,w0,w378,w2,w13],[w0,w1,w28,w129,w2,w13],[w0,w1,w28,w2,w13],[w0,w1,w2,w1279,w13],[w382,w0,w1,w378,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_63 : LevelN true s2_T 5 s2_d_5_63 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 286 [2230542482667074031,18347417470079303071,13771444294453710622,16105608918090054079,2229327853363526953,16084318820920852303,2306751068154754857,17226286821356273920,15501103319055702113,17742457472513077250,11381004855538702925,1080934285925347715,17240889807948963324,8579970615214164721,16102456580021875183,7925836027709488185,17314615535147806620,5323145280579638429,17433181033106329074,15122823318546157802,7250216008742302195,16081212903273660706,13771710796144703561,7778261209625600516,17262101590990975471,17294631043846838257,5148741885123288701,2231462280101884399,16708085176783239359,11271937442110770813,372320058971463415,6475915783218135312,17513957105841053168,8078886926573857310,2232160195694235938,269967587083881551,2734022909879492081,9790824619104214769,16088438898000222712,16089500673763390809,1257323293478615175,11668588426493795831,9362739957566730934,7718874131108851699,5990354938892526346,2229917205365645168,7264058750348173735,16250005564705154343,0]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_64 : List (List Nat) := [[w382,w0,w1,w2,w13],[w573,w0,w1,w2,w13],[w0,w1,w378,w18,w2,w13],[w0,w1,w378,w2,w13,w22],[w14,w0,w1,w378,w2,w13],[w14,w0,w1,w129,w2,w13],[w268,w0,w71,w2,w13],[w15,w0,w1,w2,w13,w282],[w15,w0,w1,w2,w282],[w15,w0,w1,w297,w2,w13],[w15,w0,w1,w297,w2],[w503,w388,w0,w1,w2,w13],[w503,w388,w0,w2,w13],[w503,w0,w1,w2,w13,w221],[w503,w126,w0,w1,w2,w13],[w503,w15,w0,w1,w13,w22],[w504,w159,w0,w71,w2,w13],[w577,w0,w71,w1,w2,w13],[w15,w0,w1,w2,w13,w387],[w1280,w15,w0,w1,w2,w13],[w15,w0,w116,w1,w2,w13],[w159,w71,w1,w2,w65,w13],[w21,w388,w15,w0,w2,w13],[w159,w0,w816,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_64 : LevelN true s2_T 5 s2_d_5_64 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 249 [5900054587713520160,8209853355727149535,5589511886071804458,7850318628311650783,17388853323911591791,6475915841467109150,18324899452740558638,17269599971224544669,2229635249446665457,2229865741075479503,6476164109117750479,2316712724083373363,17533304031096217330,5134745983045193502,6770940616860910628,16077551950391013332,16156860916509902080,17500740693365481233,1004846996684791582,7394330059000913648,10047616470156248323,17433153842276900339,17222617117499519085,17238206930215795681,7922376200132982769,10948795493323309072,16077568984801620192,13254638296378593283,17433356925175067119,17755969214649153293,18431859973695710877,1089303593770280605,8787067894115033567,75117667858525687,11381626633646109167,17366225268124475143,17302880279269414813,1027614732589409181,18194302736096162287,16098009070696351645,2006842649]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_65 : List (List Nat) := [[w159,w0,w1,w2,w575,w13],[w826,w388,w0,w1,w2,w13],[w159,w147,w0,w1,w2,w13],[w159,w16,w0,w71,w1,w2],[w159,w16,w0,w1,w2,w13],[w159,w0,w71,w1,w2,w19],[w159,w0,w71,w2,w13,w19],[w159,w0,w71,w1,w2,w22],[w14,w388,w15,w0,w1,w13],[w159,w0,w794,w1,w2,w13],[w577,w0,w1,w2,w13],[w159,w0,w1,w2,w850,w13],[w0,w1,w2,w850,w13],[w1280,w0,w1,w2,w13],[w159,w0,w1,w1237,w2,w13],[w0,w116,w1,w2,w13],[w159,w0,w1,w2,w13,w81],[w159,w0,w1,w2,w65,w13],[w159,w1,w2,w65,w13],[w21,w388,w0,w2,w13],[w159,w113,w0,w1,w2,w13],[w159,w84,w1,w2,w13],[w159,w200,w0,w1,w2,w13],[w159,w200,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_65 : LevelN true s2_T 5 s2_d_5_65 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 217 [14551674663095705334,17433301794997268975,16329472045772374056,16071792219973607200,5183395716279499641,16073718744372675585,16134037867832741241,16071268950018489747,17433205656450453897,2231233581605838622,2854702145049392087,2556319730251889119,360341021925589216,252340052558999408,16096430346275324686,8065699473805951881,6067582642207876391,9286176282244608006,1256633531058126323,8134681131438174023,17428772711040939892,801765467834850800,307651183051923251,4933535001706274288,2230464891146236399,11384125550867290631,16177177084054003672,16100384653168533616,17296529564748417440,17481249119118236061,7813533]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_66 : List (List Nat) := [[w159,w0,w76,w1,w2,w13],[w159,w0,w1,w2,w74,w13],[w38,w388,w0,w1,w2,w13],[w159,w36,w0,w1,w2,w13],[w159,w0,w1,w2,w13,w19],[w159,w0,w1,w18,w2,w13],[w159,w0,w1,w2,w13,w22],[w14,w159,w0,w1,w2,w13],[w14,w388,w0,w1,w2,w13],[w15,w0,w1,w417,w2,w13],[w370,w0,w71,w1,w2,w13],[w15,w0,w1,w2,w13,w279],[w15,w0,w280,w1,w2,w13],[w16,w0,w71,w1,w2,w81],[w38,w16,w0,w71,w1,w2],[w16,w0,w1,w2,w575,w13],[w147,w16,w0,w1,w2,w13],[w16,w0,w71,w2,w19],[w16,w0,w71,w1,w2,w22],[w14,w16,w0,w71,w1,w2],[w16,w0,w131,w71,w1,w2],[w16,w370,w0,w71,w1,w2],[w16,w0,w71,w1,w2,w154],[w15,w0,w1,w13,w279]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_66 : LevelN true s2_T 5 s2_d_5_66 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 187 [17727744692349148656,17298329394284134174,17294951768331942301,11087586232672452654,17346069107746664970,17302852976110455197,11087595762132581150,1124175047693366030,17222334273499597279,765031944033351377,17222233225321999856,3694144665347592177,15717276319146876405,11465865655240224530,70247725029793524,3575282321369592303,436286415589043696,10017065440082133743,10049406395383193072,9988411857541796896,1166134752735063904,11381054980902296080,11381800324975948602,12240609487385227690,6995217500498206203,17433357870155079153,11384723685495664579,17276092874060132346,1166142851313029378,2161464140178140919,2319056813705785341,577478128]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_67 : List (List Nat) := [[w576,w15,w0,w1,w13],[w16,w0,w166,w71,w1,w2],[w16,w15,w0,w71,w1,w2],[w16,w0,w71,w1,w2,w65],[w21,w113,w15,w0,w1,w13],[w16,w113,w15,w0,w1,w13],[w16,w0,w816,w1,w2],[w16,w0,w71,w1,w2,w575],[w147,w16,w0,w71,w1,w2],[w147,w16,w0,w1,w2],[w16,w0,w131,w1,w2,w13],[w16,w370,w0,w1,w2,w13],[w16,w0,w2,w13,w19],[w592,w0,w1,w2,w13],[w16,w0,w1,w2,w154,w13],[w0,w1,w2,w154,w13],[w576,w0,w1,w2,w13],[w16,w0,w166,w1,w2,w13],[w0,w280,w1,w2,w13],[w16,w0,w71,w1,w2],[w16,w15,w0,w1,w2,w13],[w16,w0,w1,w2,w65,w13],[w16,w113,w0,w1,w2,w13],[w16,w0,w1,w2,w13,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_67 : LevelN true s2_T 5 s2_d_5_67 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 239 [3618565193818677042,2319057000588687839,1522268324151403570,13519227608853356016,17227618353872666098,16977997448431567362,13767542524954388447,1166138155860948088,17797364689688126585,14600106831928496174,11381099694042767153,16443208417767186362,15753019513728835057,3603705622462314975,18102464705560426975,17303186637239335837,17370859860189600829,6275132216969354301,1949901618422095895,2566482752249720625,2319056120709251590,17253543567236566514,1575998058094040753,2473094303261344289,1445127854294636115,4698267023475892289,17358020931874649112,16071041398825939196,3382803279831315001,8415502666981178912,1530979879600727647,2231474100352283103,23527295]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_68 : List (List Nat) := [[w38,w16,w0,w1,w2,w13],[w16,w0,w76,w1,w2,w13],[w38,w113,w0,w1,w2,w13],[w16,w0,w1,w18,w2],[w16,w0,w1,w2,w13,w22],[w14,w16,w0,w1,w2,w13],[w14,w16,w0,w1,w2],[w826,w0,w1,w2,w13],[w257,w15,w1,w2,w13],[w15,w0,w1,w281,w2,w13],[w15,w0,w281,w2,w13],[w363,w0,w71,w1,w2,w13],[w363,w71,w1,w2,w13],[w266,w0,w71,w1,w2],[w147,w0,w71,w1,w2,w13],[w825,w0,w1,w2,w13,w221],[w825,w0,w1,w2,w221],[w147,w0,w816,w1,w13],[w825,w15,w0,w1,w13,w22],[w257,w825,w1,w2,w13],[w257,w0,w1,w2,w13],[w825,w0,w1,w281,w2,w13],[w825,w0,w281,w2,w13],[w0,w1,w362,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_68 : LevelN true s2_T 5 s2_d_5_68 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 291 [14546499931416898015,4924395457061101049,8895580145430233839,5725877529121779575,8393757480196179198,11383412120251901812,16121371529465263434,2375321584231793849,288527276220283535,14546360748957799155,1009651092003226382,3382747582772846071,868923965273292816,11380649236550844686,17294677706200346637,11380661421642816925,17499264068571381857,10228871441671011741,5033299583018591476,11381800529729019700,5151289248036714365,17602175533532715231,17290166620154361852,15204978272861631490,17600118952896496367,15699341814088941614,11381800284915883843,3382836840478924796,1011058614610130496,8084208642292570591,3400219918762827831,11382570010650542601,211388659347599357,4624898770703746244,4859391707600854780,4624900159126474226,2522618477947070253,2107168]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_69 : List (List Nat) := [[w0,w281,w2,w13],[w363,w0,w816,w1,w2,w13],[w363,w816,w1,w2,w13],[w363,w0,w1,w2,w13],[w363,w1,w2,w13],[w266,w0,w816,w1,w2],[w266,w0,w1,w2,w13],[w147,w0,w1,w2,w13],[w825,w0,w1,w2,w65,w13],[w825,w0,w1,w65,w13],[w825,w0,w1,w2,w13,w81],[w825,w0,w1,w2,w74,w13],[w38,w0,w816,w1,w2,w13],[w825,w0,w1,w2,w13,w19],[w21,w825,w0,w1,w2,w13],[w825,w0,w1,w2,w13,w22],[w825,w0,w1,w13,w22],[w14,w825,w0,w1,w13],[w826,w0,w1,w2,w221],[w147,w0,w1,w2,w575,w13],[w15,w0,w1,w65,w13,w221],[w15,w1,w2,w65,w13,w221],[w15,w0,w1,w2,w13,w81],[w36,w0,w71,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_69 : LevelN true s2_T 5 s2_d_5_69 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 236 [354059243497648144,4624899085980786435,7970794178074318622,17571320895352275571,17514017824831708829,4620939728478563741,4625827870145523744,8110593633872158192,3494404016080829936,3791641609478512112,8340277228896951796,4621259664866428999,153178592403395601,4255746849476854036,18228258878065603055,17676680166859829475,17892852940221665326,16082393791344496686,3383867839287787497,16082246501365904464,3819878303118783481,3382309074882593519,282001859142414688,11381546438045478641,10228851909720661919,3383980332656746319,3383021346571630176,17293433309240424288,4609961408432674306,8789301823733953395,4937355913874829536,17239040703435506415,2590115031885492738,8083667808218778335,3737829489777778417,9092520241155469865]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_70 : List (List Nat) := [[w15,w0,w71,w1,w2,w221],[w21,w15,w0,w1,w2,w221],[w15,w0,w578,w1,w2,w13],[w160,w15,w0,w1,w2,w13],[w15,w0,w1,w13,w221,w22],[w14,w15,w0,w1,w13,w221],[w14,w15,w0,w1,w221],[w15,w0,w1,w2,w13,w22],[w15,w0,w1,w13,w22],[w576,w15,w0,w1,w13,w221],[w14,w0,w71,w1,w2,w13],[w15,w0,w1,w2,w575,w13],[w15,w0,w1,w575,w13],[w21,w0,w1,w2,w221],[w16,w0,w1,w2,w13,w221],[w156,w0,w1,w2,w575,w13],[w156,w0,w1,w2,w13],[w160,w0,w1,w2,w13,w221],[w160,w0,w1,w2,w13],[w84,w0,w1,w2,w575,w13],[w0,w1,w2,w575,w13,w81],[w38,w0,w1,w2,w575,w13],[w36,w0,w1,w2,w13,w221],[w84,w0,w1,w2,w13,w221]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_70 : LevelN true s2_T 5 s2_d_5_70 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 208 [16172617522421298944,5732506704990543344,4661680744680306655,4525941901018853871,4170060365626056176,17799034138761564210,12534138369354465453,17646073155987606288,9236304539315158814,17873344304298088671,1166141441381957678,18432969593723039479,3796376903291164190,11383058794491719155,8083673795971444619,211518561997557350,2773406995256932231,231828861141137586,6604492922881951057,211521787530007825,4616717822342264215,7457150576020693088,6087162381525364208,14200185392237518929,8083663470079197445,17445501373598993947,17320957656846774701,6349779640164249646,1936378630394457596,3382309430240895527,6341894352618325120,17276280919794053713,123798186592258]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_71 : List (List Nat) := [[w84,w0,w1,w2,w221],[w38,w0,w1,w2,w221],[w36,w0,w1,w2,w575,w13],[w172,w0,w1,w2,w13,w221],[w172,w0,w1,w2,w13],[w15,w0,w1,w2,w13,w221],[w0,w1,w2,w65,w13,w221],[w0,w1,w18,w2,w575,w13],[w0,w1,w18,w2,w221],[w14,w0,w1,w2,w575,w13],[w14,w0,w1,w2,w221],[w0,w1,w402,w2,w13,w221],[w0,w1,w402,w2,w13],[w0,w1,w2,w13,w22],[w14,w0,w1,w2,w13],[w825,w0,w1,w2,w13],[w15,w285,w1,w2,w13],[w15,w0,w1,w882,w2,w13],[w15,w0,w1281,w1,w2,w13],[w15,w0,w1,w199,w13],[w826,w126,w0,w1,w2,w13],[w826,w126,w0,w1,w2],[w826,w15,w0,w1,w13,w22],[w826,w285,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_71 : LevelN true s2_T 5 s2_d_5_71 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 275 [828713984863433440,9236586933025697539,4922681254786305549,2306243644550752991,2328396605114409040,12930081166041947888,3089292873547785768,17510104641673569573,3538386290945986606,447676274853474062,5994347492704989235,16366553790028050232,1445127852867846992,145957099301708308,3678987291517540306,6251947236886053408,17582118852031352378,9224339637203109662,17356961131177565952,266466574322733102,18032819356041486,13902745103211299567,355536915511767520,10389505294658963504,3479560603894296312,17236404900040662784,10389506315481483522,8719794672039374587,17816005790734151472,16137151694308881069,5778120773797413178]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_72 : List (List Nat) := [[w285,w0,w1,w2,w13],[w826,w0,w1,w882,w2,w13],[w0,w883,w1,w2,w13],[w826,w0,w1281,w1,w2,w13],[w871,w0,w1,w2,w13],[w826,w0,w1,w199,w13],[w0,w1,w199,w2,w13],[w0,w1,w199,w13],[w0,w1,w2,w575,w13],[w826,w0,w1,w2,w65,w13],[w826,w200,w0,w1,w2,w13],[w826,w0,w1,w2,w74,w13],[w826,w1277,w0,w1,w2,w13],[w826,w0,w71,w1,w2,w13],[w826,w16,w0,w1,w2,w13],[w826,w88,w0,w1,w2,w13],[w15,w0,w1,w58,w2,w13],[w364,w15,w0,w1,w2,w13],[w147,w0,w71,w1,w2,w22],[w147,w0,w71,w1,w393,w2],[w15,w39,w0,w1,w13],[w147,w15,w0,w71,w1,w13],[w21,w126,w15,w0,w1,w2],[w147,w0,w71,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_72 : LevelN true s2_T 5 s2_d_5_72 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 238 [16077938837342392544,4612313697919961123,2605158816801161967,3382204557762633760,288808768126254992,1010777070982267398,9443925474903917295,1454754686163755088,227997958328414996,17310151344165102896,4242115791206523453,12534443564362695429,6241741639363260323,17555082970104897013,8377048311378609900,8791852565260220022,4242190750476403439,16071552868808318781,5953810365642899258,11465875961551080159,14546539582660222710,17227289123103977209,2231990045564231409,2643032690683481534,17244029943864593904,14546531151498439649,3603705975321849713,11381550574046685043,3533882284658586370,2230937539277169207,17817489918391173806,11381914916601061280,13249567692408086290,17241096540890787603,2818]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_73 : List (List Nat) := [[w147,w0,w71,w2,w13,w19],[w14,w126,w15,w0,w1,w13],[w14,w126,w15,w0,w1],[w147,w0,w283,w1,w2,w13],[w0,w283,w1,w2,w13],[w147,w827,w0,w1,w2,w13],[w364,w0,w1,w2,w13],[w147,w0,w1,w2,w74,w13],[w147,w0,w171,w1,w2,w13],[w208,w0,w1,w2,w13],[w147,w0,w1,w2,w13,w22],[w147,w0,w1,w2,w22],[w147,w0,w1,w393,w2,w13],[w147,w0,w1,w393,w2],[w39,w0,w1,w2,w13],[w39,w0,w1,w13],[w147,w15,w0,w1,w13],[w147,w0,w1,w2,w65,w13],[w21,w126,w0,w1,w2,w13],[w21,w126,w0,w1,w2],[w147,w84,w0,w1,w2,w13],[w147,w0,w1,w2,w13,w81],[w38,w147,w0,w1,w2,w13],[w36,w126,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_73 : LevelN true s2_T 5 s2_d_5_73 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 309 [7206585569440803295,3383083676572818935,5395085900887503536,16084393996338830834,158849604621565049,16354243631524807407,3612208105424915952,17963415414383845981,17612173994090672174,3774267185518567198,17384303902700041232,16478095155704874157,18063989727688786671,5750839086047539246,144169021200142560,8133606885517362946,12695351742762535647,12695352129346270078,17238389500731657786,16478092419342208002,17228233414574299871,4252224018620607234,13475595892256943859,4324281436689411827,211443920829766367,2468276070138721116,16083027110043808608,3868015075754179418,6548012027950015347,8301732749933473597,3412285026844222655,4782034994774584823,17722208853039460899,9015919283346137924,3382831939606457849,18401460669069063520,6548084174144888878,13848273544546790901,6173856133761429519,9078451866776240053,12533776826631905226,5184187939083977574,211425326057584499,3383213418934820669,14316366020843865552,211437644553760243,61216218116509]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_74 : List (List Nat) := [[w147,w0,w76,w1,w13],[w38,w126,w0,w1,w2,w13],[w38,w126,w0,w1,w2],[w147,w0,w1,w2,w13,w19],[w147,w0,w1,w2,w19],[w147,w0,w1,w18,w13],[w14,w126,w0,w1,w2,w13],[w14,w126,w0,w1,w13],[w14,w126,w0,w1,w2],[w397,w0,w71,w1,w2,w13],[w397,w0,w1,w2,w13,w19],[w397,w0,w1,w2,w13],[w15,w84,w1,w2,w65,w13],[w15,w1,w2,w65,w13,w81],[w38,w15,w1,w2,w65,w13],[w36,w0,w71,w2,w13,w19],[w15,w0,w76,w1,w65,w13],[w15,w0,w1,w65,w74,w13],[w38,w0,w71,w1,w2,w19],[w36,w15,w0,w1,w65,w13],[w15,w0,w251,w1,w2,w13],[w253,w15,w0,w1,w2,w13],[w15,w0,w1,w18,w65,w13],[w15,w0,w1,w65,w13,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_74 : LevelN true s2_T 5 s2_d_5_74 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 252 [12534717540145055811,17241031597456487431,9872716988356216066,8853907190180064759,15001192257657433858,12533528277839711759,17371251621213429605,3925695880374575150,16107033846740812527,17248226850940780106,4670284427998227970,16125048278631841012,18005442956675186250,4864137825273700398,16083537381129511795,17525588637728863866,9656543821975995821,5020942636786909935,8249151353341534071,17510239455400848095,6476075856199344174,3980934619867753979,1675713201377706735,1532633585844293191,16077360155295172375,2232722049761934545,12535077829457345149,12535922253956837224,1678587978102009752,18269660891386942789,17307041649560381613,3383275356592647667,7161738115716871408,17234021091419663859,17226304790643932674,7542953232070344450,10006850685114179330,4949208549056110343,22802702405857072,13212832038290911,135159631242523144,85279153430255839,8751079203]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_75 : List (List Nat) := [[w14,w15,w0,w1,w65,w13],[w14,w0,w71,w1,w2,w19],[w15,w0,w1,w2,w178,w13],[w15,w0,w1,w2,w13,w815],[w179,w15,w0,w1,w2,w13],[w796,w0,w71,w1,w2,w13],[w397,w0,w71,w1,w2,w19],[w397,w0,w71,w1,w2],[w397,w0,w1,w2,w19],[w397,w0,w1,w2],[w15,w0,w251,w1,w65,w13],[w253,w15,w0,w1,w65,w13],[w15,w0,w71,w1,w2,w19],[w15,w0,w1,w65,w13,w19],[w21,w15,w0,w1,w65,w13],[w16,w15,w0,w1,w65,w13],[w15,w0,w1,w178,w65,w13],[w15,w0,w1,w13,w815],[w179,w15,w0,w1,w65,w13],[w179,w15,w0,w1,w13],[w397,w0,w71,w2,w13,w19],[w397,w0,w71,w2,w13],[w397,w0,w2,w13,w19],[w397,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_75 : LevelN true s2_T 5 s2_d_5_75 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 219 [16766325345793994754,4032976693715185136,16121107614566379312,17655008107914267802,17985934025808639917,1680210100275904814,8083672164654674148,17430311123406151488,16087215505222676653,769539710034835578,1345132706053418769,12312642017405513457,17586916819076820469,17658947263744936621,12537083338538924717,1486490172149395418,16091646172045963028,17395962462291825066,1238191384732617389,16069410521554333180,5453280815673638570,16154113189976451807,10229891571013201651,17991932188020385420,17429530972593922350,4228300228139322509,3795963542435166943,2376175816023964383,16129063652315754270,12535007460578947321,16081138150146760663,1364581469893432762,16087594504245114178,7254726569371333001,8435563837976665975,17807566032940490510,16092929453500783533,12534022297288048570,1364393522119761708,8984108778111295235,3544038448865790687,31498655093]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_76 : List (List Nat) := [[w15,w251,w1,w2,w65,w13],[w15,w251,w1,w2,w13],[w253,w15,w1,w2,w65,w13],[w15,w0,w71,w2,w13,w19],[w15,w1,w2,w65,w13,w19],[w21,w15,w1,w2,w65,w13],[w16,w15,w1,w2,w65,w13],[w15,w1,w2,w178,w65,w13],[w179,w15,w1,w2,w65,w13],[w15,w0,w1,w80,w2,w13],[w15,w0,w80,w2,w13],[w73,w0,w71,w1,w2,w13],[w73,w71,w1,w2,w13],[w15,w0,w1,w2,w659,w13],[w15,w0,w1,w659,w13],[w15,w84,w1,w2,w13,w81],[w15,w84,w0,w1,w13,w22],[w14,w15,w84,w0,w1,w13],[w834,w0,w71,w1,w2,w13],[w834,w0,w1,w2,w74,w13],[w834,w0,w1,w2,w13],[w36,w0,w71,w2,w74,w13],[w15,w0,w117,w1,w2,w13],[w15,w0,w117,w2,w13,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_76 : LevelN true s2_T 5 s2_d_5_76 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 213 [3384647667442971119,17740012041988433441,12606119780050556702,12618795537449429471,211597653818367481,17250476412250484561,15776654018331243282,18211114280646144223,17855329742848781485,8055496293959574429,12536677618565569247,18071501773343176348,18355228981058329773,1152924730144800542,1084943231804845808,2229531486007135756,16280238926539457034,17643659681432727783,266839657393708461,12534896409960466911,4902127370736689137,12537206483257189855,16093318700994872322,15771399297158105306,217933301913038585,8107626048827617038,17254759875964968688,18436293851660366866,12536967132667645613,16128536984369164109,15771455484942315754,16074492148123020789,4621257354634982634,7975299955961508881,3384431888780538103,786686572692980561,16072205705142487519,14033761367390963301,1364577574276819679,9281199957]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_77 : List (List Nat) := [[w15,w0,w117,w2,w13],[w83,w15,w0,w1,w2,w13],[w83,w15,w0,w2,w13,w81],[w83,w15,w0,w2,w13],[w15,w0,w1,w13,w81,w22],[w14,w15,w0,w1,w13,w81],[w186,w0,w71,w1,w2,w13],[w15,w0,w1,w777,w2,w13],[w15,w0,w794,w1,w2,w13],[w15,w0,w1,w2,w198,w13],[w15,w0,w1,w198,w13],[w38,w200,w15,w1,w2,w13],[w38,w15,w0,w1,w13,w22],[w38,w14,w15,w0,w1,w13],[w15,w0,w1,w407,w2,w13],[w268,w15,w0,w1,w2,w13],[w36,w0,w1,w2,w913,w13],[w15,w0,w1,w2,w835,w13],[w0,w1,w2,w835,w13],[w36,w0,w71,w1,w2,w150],[w15,w0,w1,w2,w56,w13],[w15,w0,w1,w56,w13],[w36,w0,w71,w1,w393,w2],[w36,w0,w71,w1,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_77 : LevelN true s2_T 5 s2_d_5_77 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 220 [3383390182552367599,3431164729276364625,3384948661019668309,2972128306417051729,17198672281027467999,142671596652325599,3435666510148180447,16275762775313197811,17375455891233447411,2158625959969898413,17433275475521363774,6051112913209520035,2230296523729546997,17262207177311857215,2371953645822354706,12534611225909197535,1243432949382832014,868913622790635781,3386003434003757791,3384226623158026192,17224097997240076129,17223181563440676866,1364463753394965250,16140810861318895508,17751746603258117962,16073555977208529085,18400264634941515976,6918354840244396221,981255806432243728,17295129467256738287,13687636271188710557,10227712214296620848,3549188358712386108,1020776832739389174,17295359737344758511,459973289569104061,7340784508211355494,16718188040312336120,11393813358248278751,13761557484000142895,16132722828122451768,17253499072169309451,42514]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_78 : List (List Nat) := [[w14,w200,w15,w0,w1,w13],[w15,w0,w1,w229,w2,w13],[w15,w1,w229,w2,w13],[w15,w0,w1,w2,w13,w265],[w266,w15,w0,w1,w2,w13],[w15,w0,w76,w1,w74,w13],[w15,w0,w76,w1,w13,w22],[w579,w0,w71,w1,w2,w13],[w579,w0,w1,w2,w13,w81],[w579,w0,w1,w2,w13],[w15,w75,w1,w2,w74,w13],[w83,w0,w71,w1,w2,w13],[w83,w0,w71,w2,w13,w81],[w83,w0,w71,w2,w13],[w38,w0,w71,w1,w2,w81],[w15,w0,w1,w74,w13,w22],[w14,w15,w0,w1,w74,w13],[w15,w0,w1,w2,w185,w13],[w15,w0,w1,w2,w13,w793],[w186,w15,w0,w1,w2,w13],[w576,w0,w71,w1,w2,w13],[w38,w0,w580,w1,w2,w13],[w15,w0,w839,w1,w2,w13],[w0,w839,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_78 : LevelN true s2_T 5 s2_d_5_78 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 192 [10515730023872467695,7718875103936770026,3383085365021586483,7273558782619106928,363101753543614211,8794367925831537391,3383995657052436656,8155731539254965873,6071764841404603896,2373605902442787842,3806933601316111618,17861223542960558950,11033530401618745202,2008588657464792159,3071700486216565680,125532393043364319,12250617070491138527,1364328719608015583,17222255309587935191,13689941413872006930,18112035060258168657,2008361058669916605,8178588561815822088,324592278416867023,7700882803631067887,17734013864677552216,17433231302738739502,1364458827022682073,13770845478323619224,6782132383177383981,3987218668638520942,3]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_79 : List (List Nat) := [[w15,w0,w187,w1,w2,w13],[w38,w0,w71,w1,w198,w13],[w15,w0,w1,w2,w13,w55],[w15,w0,w1,w2,w55],[w646,w0,w71,w1,w2,w13],[w38,w0,w71,w1,w199,w13],[w15,w0,w1,w2,w37,w13],[w15,w0,w1,w2,w37],[w38,w200,w0,w71,w1,w2],[w38,w0,w71,w1,w2,w22],[w38,w88,w0,w71,w1,w2],[w15,w0,w267,w1,w2,w13],[w15,w267,w1,w2,w13],[w15,w0,w1,w2,w13,w150],[w15,w0,w1,w2,w150],[w15,w0,w1,w393,w2,w13],[w15,w0,w1,w393,w2],[w36,w15,w0,w1,w13,w22],[w15,w0,w1,w157,w2,w13],[w0,w1,w157,w2,w13],[w15,w0,w71,w1,w2,w22],[w15,w0,w71,w1,w22],[w14,w15,w0,w71,w1,w13],[w921,w0,w1,w2,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_79 : LevelN true s2_T 5 s2_d_5_79 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 250 [2230786502293463270,6160816531412285087,490943969060782831,2503422138627134191,17628881138130830947,9195773402432016430,2233507100893572949,2378726775806882670,3584285384805460959,17450286865083411423,9308647543589277998,656081910973265241,16100732465404112759,7650453798831196459,3383529734893330246,7571377205866853136,7935043557322214111,16082638971554344439,13690428157566254123,17300880263224684450,9308647957499933373,7052359656024252156,12535084768863268600,3471370547733651397,2454957272662086383,6475950021908087024,12466789730467389168,12917377057283829840,1557666250286559032,16424612377794834225,17231104160815838032,1364342431991932897,117426674491711401,13687437020023156535,17433171629539521395,3311050845934515135,1024457725366628145,17231825496513657823,16101421949453855985,17587364962401974587,16074897310313476844,2357583754404164882,1442825266909081376,2622043372017868548,17731480260868771927,6854191917470670622,3384350867966598897,9362944015524100257,15127328906074578725,18175366234246799303,18391539236560950205,17229241109443997869,21356475535302769]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_80 : List (List Nat) := [[w921,w0,w1,w2,w13],[w842,w0,w71,w1,w2,w13],[w842,w0,w1,w2,w65,w13],[w842,w0,w1,w2,w13],[w15,w128,w1,w2,w13,w19],[w15,w128,w1,w2,w13],[w253,w0,w71,w1,w2,w13],[w253,w0,w71,w2,w65,w13],[w253,w0,w71,w2,w13],[w21,w15,w0,w1,w2,w19],[w16,w15,w0,w2,w13,w19],[w15,w0,w1,w18,w2,w19],[w15,w0,w1,w13,w19,w22],[w14,w15,w0,w1,w2,w19],[w14,w15,w0,w1,w13,w19],[w14,w15,w0,w1,w19],[w179,w0,w71,w1,w2,w13],[w21,w350,w0,w1,w2,w13],[w15,w350,w0,w1,w2,w13],[w350,w0,w1,w2,w13],[w21,w346,w0,w1,w2,w13],[w346,w0,w1,w2,w13],[w15,w0,w433,w1,w2,w13],[w15,w0,w71,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_80 : LevelN true s2_T 5 s2_d_5_80 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 254 [8093021581883675104,17884884020606263040,17594877485989743517,4621273352588140846,841600637283480594,14672148945965814511,3103806309174430687,63414414455018223,5467152871113646575,1010550000250568186,1089314312174898689,18035755202919794188,1547583495203701949,17598830474502743085,7359539003041772733,4687597602338496273,3872528434067717617,6620191112944795121,211493200213679605,2229476630858424306,16081249188846631101,17564371637316284747,14633021767560051998,11383457047593743535,9077088471650787125,12535800208282480389,9076806996110991110,6620051475186573300,11942976638449729013,18256431554865355743,17536769499470987709,17544299506767654686,16079185473236305085,4465902731973751883,6331905486501699331,16116410868374486513,11465871398454359387,17652104017107510773,5040072582127155837,7151738207632229103,18239291599374061604,6854180505743240690,7772938894846209780,5732507566127156721,5031531605039071,25983671874297588,7772931691224624903,176698046776733491,16102513947978701279,123892424047634]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_81 : List (List Nat) := [[w15,w0,w1,w2,w272,w13],[w15,w0,w1,w2,w13,w19],[w21,w16,w15,w0,w1,w2],[w21,w16,w15,w0,w2,w13],[w21,w15,w0,w1,w2,w22],[w21,w15,w0,w1,w13,w22],[w21,w15,w0,w1,w22],[w21,w14,w15,w0,w1,w13],[w21,w88,w15,w0,w1,w2],[w16,w0,w169,w1,w2,w13],[w15,w0,w169,w1,w2,w13],[w0,w169,w1,w2,w13],[w16,w1282,w0,w1,w2,w13],[w1282,w0,w1,w2,w13],[w16,w15,w131,w1,w2,w13],[w15,w0,w131,w1,w2,w13],[w15,w131,w1,w2,w13],[w16,w370,w15,w1,w2,w13],[w370,w15,w1,w2,w13],[w16,w15,w0,w1,w154,w13],[w15,w0,w1,w2,w154,w13],[w15,w0,w1,w154,w13],[w16,w15,w0,w166,w1,w13],[w15,w0,w166,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_81 : LevelN true s2_T 5 s2_d_5_81 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 242 [17228234582812652015,2231990045564248177,17752027798860400582,1615630174439590573,7773062787059461620,18197321396901853016,16117976198602004157,13687946557205114987,6620131533249830822,8119417183255576063,11497121301831859699,18116819562152864223,16127722307050260157,9077435919723524659,7773202777742499691,12534837026439814961,13687214625001037606,18269379059659353863,17535854802634788749,17663925913132539950,16077885956055770013,2405838163483163105,17535855117426704471,16080029864914015933,3476797466917860219,8925929668550422608,17250965802179870196,4463675032515610529,4472900361097519763,18077179394521506321,13687666181465620724,562852912820903814,18401457920819052017,1084812471019034557,13688415360558040588,16089037037117366247,10331871028549991291,1782844972238712570,17226662967008988127,1359937545612291602,6601699149438918399,10078928297044372447,16125065852866203954,2230312019873960505,8291445318133954159,13784989526153700146,56]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_82 : List (List Nat) := [[w16,w15,w0,w1,w18,w2],[w16,w15,w0,w1,w13,w22],[w14,w16,w15,w0,w1,w2],[w14,w16,w15,w0,w1,w13],[w14,w16,w15,w0,w1],[w15,w0,w1,w2,w508,w13],[w15,w1,w2,w508,w13],[w15,w0,w1,w2,w259,w13],[w257,w0,w71,w1,w2,w13],[w14,w15,w0,w1,w13],[w15,w0,w1,w18,w13,w22],[w8,w0,w71,w1,w2,w13],[w8,w0,w1,w2,w13,w22],[w8,w0,w1,w2,w13],[w170,w0,w71,w1,w2,w13],[w15,w0,w414,w1,w2,w13],[w170,w15,w0,w1,w2,w13],[w14,w15,w0,w1,w13,w22],[w14,w15,w0,w1,w22],[w14,w0,w71,w1,w2,w22],[w8,w0,w71,w1,w2,w22],[w8,w0,w71,w1,w2],[w8,w0,w1,w2,w22],[w8,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_82 : LevelN true s2_T 5 s2_d_5_82 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 282 [1782857184769637343,13689411806625778143,4314290860645408663,16116405194716659199,13689634307570531131,13688514179066158888,16104726993022351267,13688281908771683106,13688559942011445112,4170077884688097176,6178372972293111283,8007109175424736223,13992104749394959863,8003722676909905887,3383085368178831874,2081208217000949745,1364310354580926723,788463018846580639,17250350027910353647,17895298367792048625,3637205563892265645,13794775712583070243,17822899826398803710,7105519113182441774,4025811228942096340,15897134865874637949,12240574206765695520,16086235405431267099,16110939368929053865,16127599124792932923,16089693436503782427,17666932998960708777,18017458938288519837,2230504468501224605,8231999841068211759,14916816919678021440,17319082680938585870,3665842148350305181,11231822829817806321,11231772609105538551,17538014449160367668,2008505988077795773,16102018613701623288,16073945406024178186,2229996357506953753,13689633208250792415,10231589974760943555,211546784455581485,3723072743307599817,6403928652041202143,11231833515971821052,157339683895492089,157342982433521143,1364589668901502458,12384664495583911919,16842888299969953267,17422702283005668319,18219839100917070749,16132806417796029981,16075829697909227320,3384556137125641019,17361709684686255569,18113810827451506349,28861]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_83 : List (List Nat) := [[w15,w172,w0,w1,w13,w22],[w15,w0,w1,w13,w22,w815],[w646,w15,w0,w1,w13,w22],[w170,w0,w71,w1,w2,w22],[w170,w0,w71,w1,w2],[w15,w0,w414,w1,w13,w22],[w15,w0,w1,w13,w22,w793],[w646,w0,w71,w1,w2,w22],[w170,w15,w0,w1,w13,w22],[w15,w0,w258,w1,w2,w13],[w15,w258,w1,w2,w13],[w15,w0,w1,w358,w2,w13],[w15,w0,w171,w1,w2,w13],[w14,w88,w15,w0,w1,w13],[w14,w39,w0,w1,w13],[w14,w15,w0,w258,w1,w13],[w14,w15,w258,w1,w13],[w15,w0,w258,w1,w13],[w14,w15,w285,w0,w1,w13],[w14,w15,w285,w1,w13],[w14,w15,w0,w1,w358,w13],[w14,w15,w0,w171,w1,w13],[w15,w0,w1,w296,w2,w13],[w15,w0,w702,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_83 : LevelN true s2_T 5 s2_d_5_83 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 211 [17942955484464213862,12303264273624404526,3438744557481204447,12384711760832076767,14857127717784186640,2225304959840088339,8479714022551443679,3311274026850135793,3386262576274530163,17283335388847338754,17249276921122885922,18130330775314211106,16087911139834268605,13688747004136388362,2232960983160840182,2233242458077208655,2230614282798775247,2008324298652204494,3382220994878627639,3540443868131356706,10389508863809433328,16131016382197280500,16107614424409258802,10069470564937200283,16083799229274504691,17968200814269576026,13528236035371337917,13689742059617696735,4520452080927716315,11942970518128016883,2517266240917572575,17293714800356815538,13687144595444616194,16080309038336569888,4304279121023941563,13690717326095887071,13537724538818387756,4376918582888218105,17878129186165803999,3312568909389033384,3161267651043975155,13835883914610059506,706536269376581648,17583728459291763439,190086382472990]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_84 : List (List Nat) := [[w14,w0,w1,w164,w2,w13],[w15,w0,w351,w1,w2,w13],[w0,w351,w1,w2,w13],[w15,w0,w207,w1,w2,w13],[w0,w433,w1,w2,w13,w19],[w138,w0,w1,w2,w13,w19],[w0,w1,w2,w272,w13,w19],[w0,w1,w226,w2,w13,w19],[w21,w84,w0,w1,w2,w19],[w21,w200,w0,w1,w2,w19],[w21,w128,w0,w1,w2,w13],[w21,w620,w0,w1,w2,w13],[w21,w16,w0,w2,w19],[w21,w0,w1,w18,w2,w19],[w21,w88,w0,w1,w2,w19],[w21,w0,w1,w332,w2,w13],[w21,w227,w0,w1,w2,w13],[w21,w0,w433,w1,w2,w19],[w21,w138,w0,w1,w2,w19],[w621,w0,w1,w2,w19],[w21,w0,w1,w2,w272,w19],[w21,w0,w1,w226,w2,w19],[w0,w1,w226,w2,w19],[w21,w0,w1,w2,w65,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_84 : LevelN true s2_T 5 s2_d_5_84 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 191 [2229846966863831924,293092879589375400,13689431240347054694,17738587049023648519,2318783020214152381,8007101208277163761,8008282972380536569,1227757666375089658,2229584283147427681,4774102793083641199,17933066310984187377,18399208820610822189,10876737496933155954,4890706069982999072,15906134964356206929,7580172744195519553,12986353685034474996,3616098463788429135,1171290293096370101,18299496738044376292,10232121038477743165,16074279116873790991,2231045290964415241,16493064671020840589,17848972363145448945,10602299273828584893,5601904935718875631,2517288041369051887,16080907171425673028,3183343427]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_85 : List (List Nat) := [[w21,w219,w0,w1,w2,w19],[w21,w113,w0,w1,w2,w19],[w21,w128,w0,w1,w2,w19],[w21,w620,w0,w1,w2,w19],[w21,w0,w1,w332,w2,w19],[w21,w0,w1,w2,w793],[w21,w227,w0,w1,w2,w19],[w21,w227,w0,w1,w2],[w0,w131,w1,w2,w13,w19],[w370,w0,w1,w2,w13,w19],[w0,w1,w2,w154,w13,w19],[w0,w280,w1,w2,w65,w13],[w16,w128,w0,w1,w2,w13],[w253,w113,w0,w1,w2,w13],[w16,w0,w76,w2,w13,w19],[w38,w113,w1,w2,w65,w13],[w16,w0,w1,w18,w2,w19],[w14,w16,w0,w1,w2,w19],[w16,w0,w1,w332,w2,w13],[w179,w113,w0,w1,w2,w13],[w16,w0,w131,w2,w13,w19],[w0,w131,w2,w13,w19],[w16,w370,w0,w2,w13,w19],[w16,w0,w2,w154,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_85 : LevelN true s2_T 5 s2_d_5_85 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 197 [17258987790445370335,15095500646797992738,8881402073209297887,16091734172421774303,2170198317315740891,3383490998311254239,11827278563515654978,10232107760750162415,13690885551739236109,3382839039502311181,17401338605130880066,13686687678789835743,14690495851619357198,17331929370117938973,4521036695824253486,4691283922827357942,3471978583615719647,2643717151257443830,12294247616061816304,17590706041050497234,17222720965727710909,17591886078496999938,12534734024483155703,16126438039936169353,4732330970340785131,17491626860322483167,17542368199629484078,8440571841838681229,13686687666977627937,18441078803894824773,17270299557139255229,2256853662501950754,16086785275961568753,4466950566044366075,393895624871882844]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_86 : List (List Nat) := [[w16,w0,w166,w2,w13,w19],[w16,w0,w2,w65,w13,w19],[w21,w113,w1,w2,w65,w13],[w16,w113,w0,w2,w13,w19],[w16,w128,w0,w2,w13,w19],[w16,w128,w0,w2,w13],[w253,w113,w1,w2,w65,w13],[w16,w0,w18,w2,w19],[w14,w16,w0,w2,w19],[w16,w0,w332,w2,w13,w19],[w179,w113,w1,w2,w65,w13],[w38,w84,w1,w2,w65,w13],[w38,w0,w1,w2,w65,w13],[w84,w0,w80,w2,w65,w13],[w0,w1,w229,w2,w13,w19],[w0,w80,w2,w65,w13],[w73,w76,w1,w2,w13,w19],[w73,w0,w1,w2,w13,w19],[w73,w1,w2,w13,w19],[w266,w0,w1,w2,w13,w19],[w862,w0,w76,w1,w2,w13],[w862,w0,w1,w2,w13,w19],[w862,w0,w1,w2,w13],[w84,w1,w2,w65,w13,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_86 : LevelN true s2_T 5 s2_d_5_86 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 223 [18149321160766158195,18149299112420503319,16118310434860314361,18149248249699892219,17226815594073616640,18356106845734248865,6898936398203714527,17676944471448267231,16122312016472810685,16097679189581167583,16103533560461202171,7925767857923553019,927559426002868156,12016693764336998256,18149302139184594421,14840035006175448670,3383675426135924496,22643269998343472,12402625593251078895,17226933151931092470,2229847380297320226,17296547092089402809,5921936685321507374,927496117186342641,2229757689157791481,8227790701463605309,2231516907906588536,13195248948294730697,8227777592823050069,14839458963471482365,2080453905808088881,14839458963466079733,8034067641376044145,10506326308617633269,1460998267295878643,2080435213992806212,1243030884380132368,17644923144138613012,14843051692128276045,16116169677362884577,502826659884]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_87 : List (List Nat) := [[w84,w0,w251,w1,w2,w13],[w253,w84,w0,w1,w2,w13],[w84,w0,w1,w18,w65,w13],[w14,w0,w76,w1,w2,w19],[w84,w0,w1,w2,w13,w815],[w179,w84,w0,w1,w2,w13],[w128,w0,w1,w2,w74,w13],[w253,w0,w1,w2,w13,w81],[w75,w0,w1,w2,w13,w19],[w75,w1,w2,w13,w19],[w83,w0,w1,w2,w65,w13],[w83,w0,w2,w65,w13],[w0,w1,w18,w2,w74,w19],[w14,w0,w1,w2,w74,w19],[w0,w1,w402,w2,w65,w13],[w0,w1,w402,w65,w13],[w186,w0,w1,w2,w19],[w0,w1,w332,w2,w74,w13],[w0,w1,w332,w74,w13],[w179,w0,w1,w2,w81],[w0,w1,w2,w508,w13],[w0,w1,w2,w13,w815],[w796,w0,w1,w2,w13],[w84,w0,w1,w2,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_87 : LevelN true s2_T 5 s2_d_5_87 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 257 [17651334200497851888,17298920862992556009,927714185487786701,613104107661700860,14839893154017127647,927708323025575888,3384172124397776638,10745386793566082,17364155793061907679,10533620530331398702,10533622802972602114,17222057578597633524,3382221706137397538,3382221706137376146,14839890595105675154,17731220174480924626,17490049038334079321,4386244525843002733,17447274083520859633,14839890984521839565,17599186800207655426,8344596425889325614,17281101161651107106,17959475464719300898,17756042890995671598,17231632427225440973,17231335203695415586,5939891813550815778,9075176910223656212,2517497683055337762,2517250001712648986,3382507071553335753,2675231659163457954,2899437598262902312,2468659662743872098,2229918303972762161,2766619049093898663,16085821239435862053,3471976267134203987,6]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_88 : List (List Nat) := [[w0,w187,w1,w2,w13,w19],[w139,w0,w1,w2,w13,w19],[w38,w0,w1,w198,w65,w13],[w0,w1,w2,w55,w19],[w38,w0,w1,w199,w65,w13],[w0,w1,w199,w2,w65,w13],[w0,w1,w199,w65,w13],[w38,w0,w1,w2,w944,w13],[w0,w1,w2,w861,w13,w19],[w0,w1,w2,w861,w13],[w38,w200,w1,w2,w65,w13],[w38,w0,w251,w1,w2,w13],[w38,w253,w0,w1,w2,w13],[w38,w0,w1,w18,w65,w13],[w38,w88,w0,w1,w65,w13],[w38,w0,w1,w2,w178,w13],[w796,w1277,w0,w1,w2,w13],[w0,w267,w1,w2,w13,w19],[w268,w0,w1,w2,w65,w13],[w0,w1,w2,w150,w19],[w39,w0,w1,w2,w65,w13],[w39,w0,w1,w65,w13],[w0,w258,w1,w2,w13],[w36,w128,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_88 : LevelN true s2_T 5 s2_d_5_88 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 238 [14839694185664139759,17303006179560129028,2517246715995947054,4466904727987871690,17677557487195254756,13100019092869325358,927535250543533911,10515623874619301729,14839610374296690603,16085488904700096272,41884736844395972,7719995862382671595,1153526566175253231,4688812364895224559,16124239001236554049,10858723448166743372,3108310198258699845,4664078774120533493,3386322292386177775,17370570258578076594,17695995284990923981,17848379929815676109,17627703501366748365,5539158311356117550,12839472963136193066,2724108361137971036,12896940368700764690,11321751656030216768,6065261208345628145,17225726794512928276,1261382563628399650,7201800229676315461,2590114054129512192,2865923177884475170,5828276513873419487,5909288030261354788,14839550038239464946,13992391971026501894,278]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_89 : List (List Nat) := [[w36,w620,w0,w1,w2,w13],[w36,w0,w1,w18,w2,w19],[w14,w36,w0,w1,w2,w19],[w36,w0,w1,w332,w13],[w179,w200,w0,w1,w2,w13],[w179,w200,w0,w1,w2],[w84,w0,w80,w2,w13,w19],[w73,w76,w1,w2,w65,w13],[w73,w0,w1,w2,w65,w13],[w73,w1,w2,w65,w13],[w0,w1,w2,w659,w13,w19],[w621,w0,w1,w2,w65,w13],[w266,w0,w1,w2,w65,w13],[w36,w0,w76,w1,w65,w13],[w36,w0,w1,w2,w65,w13],[w631,w0,w76,w1,w2,w13],[w631,w0,w1,w2,w65,w13],[w631,w0,w1,w2,w13],[w84,w0,w1,w2,w81,w19],[w253,w0,w76,w1,w2,w13],[w84,w0,w1,w18,w2,w19],[w14,w84,w0,w1,w2,w19],[w84,w0,w1,w332,w2,w13],[w84,w0,w1,w2,w13,w793]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_89 : LevelN true s2_T 5 s2_d_5_89 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 194 [3180367212445093362,3383963607661028079,17992495128718014914,8975110841896452654,6692180189085355508,9448010357876903423,17880116477568307521,6692214690867719927,14840154821250309933,2624718521643303558,16327182481122250226,16079489143900872433,802485368095898476,13172463129169113136,16069097242696961524,16075543876369055596,16140095050394497660,5972387691685082492,16111572632836013279,3382809588648571384,17498681341264131810,17433191950621205038,4777123137843945350,172252544489909471,9889140932665140,12195175312379745298,17929444702277089247,17609119267032916526,8952577090857728573,8997961308094407407,3385829711230938869,14841827935497616866,2517402506724237063,3926258374690074829,3386093593906416863,133730074866]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_90 : List (List Nat) := [[w796,w84,w0,w1,w2,w13],[w179,w0,w76,w1,w2,w13],[w75,w0,w1,w2,w65,w13],[w75,w1,w2,w65,w13],[w83,w0,w2,w13,w19],[w128,w0,w1,w2,w13,w81],[w128,w1,w2,w13,w81],[w253,w0,w2,w74,w13],[w0,w1,w18,w2,w81,w19],[w0,w1,w332,w2,w13,w81],[w179,w0,w1,w2,w74,w13],[w0,w1,w402,w2,w13,w19],[w186,w0,w1,w2,w65,w13],[w84,w0,w1,w2,w13,w19],[w0,w777,w2,w13,w19],[w139,w0,w1,w2,w65,w13],[w139,w1,w2,w65,w13],[w0,w1,w2,w198,w13,w19],[w0,w1,w2,w65,w55],[w0,w1,w199,w2,w13,w19],[w0,w1,w199,w13,w19],[w38,w200,w0,w1,w2,w19],[w38,w128,w1,w2,w13],[w38,w620,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_90 : LevelN true s2_T 5 s2_d_5_90 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 264 [5174057116791966943,18366293857334865652,971897169275497533,2230239623063253487,2159000082830276618,14841235224494432512,1301946980015929016,1358061725991958542,17374760778410549010,2229538267800007214,17337400543051379708,17410036313049753374,2188171277422406942,23534908296000785,17393220722643513569,14337532002126285,4579280520829955061,17222141235946516258,16576006383797739570,1403996234363555312,17231439261442715376,17433433478662602802,9358885814465065366,6277718905106259728,17250478922855920132,16099415249538831729,16093532277837790620,4026130801444859804,7147264220827594239,9237709007237280868,17486597079869632246,17308159243886396206,17371279810308189407,1382312318384151101,4698080168383476994,1031325615859642101,17533451975253412319,3385548236211491630,16146669088215605779,16080891862504759424,801347538501568684,145262180483411709]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_91 : List (List Nat) := [[w38,w620,w1,w2,w13],[w38,w0,w1,w18,w2,w19],[w38,w0,w1,w332,w2,w13],[w38,w227,w0,w1,w2,w13],[w268,w0,w1,w2,w13,w19],[w36,w0,w797,w1,w2,w13],[w0,w633,w1,w2,w13,w19],[w0,w633,w1,w2,w13],[w592,w0,w1,w2,w65,w13],[w36,w0,w1,w2,w65,w150],[w0,w1,w2,w56,w13,w19],[w0,w1,w2,w65,w150],[w796,w0,w1,w2,w65,w13],[w36,w0,w1,w393,w2,w65],[w39,w0,w1,w2,w13,w19],[w39,w0,w1,w13,w19],[w36,w0,w251,w1,w2,w13],[w36,w0,w1,w18,w65,w13],[w14,w200,w0,w1,w2,w19],[w36,w0,w1,w2,w178,w13],[w36,w0,w1,w2,w13,w815],[w179,w36,w0,w1,w2,w13],[w796,w200,w0,w1,w2,w13],[w128,w0,w80,w2,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_91 : LevelN true s2_T 5 s2_d_5_91 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 207 [3670167962789293813,11303761433695809504,12456914572965785338,1129522860685983989,6967406100663094771,2537575286675025654,1458342946856447734,12474681586343768647,3634630383944811869,18380086144537789286,3385602112245973038,17779330689354628032,6854186763220843469,16186481736068947804,3616095186040604639,17736071411960581686,2229795089626374958,17283634452251998831,2535233427500634674,17856209284261989875,3384985286428385075,17226609089143840019,17552143968968338690,5534358944173206733,10790051642024866543,4463686457418894835,14843438723287347018,17231835261014171594,15920479549301137426,7468057962989013983,4914327895199133430,14762731627559751155,13609715612299505401,3670182788068654582,14762543539194655042,16105772698012151644,14762541977890266828,3383948446767308634,17549346851758471731,1882205652804300705,2]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_92 : List (List Nat) := [[w0,w1,w2,w250,w13,w19],[w247,w0,w1,w2,w65,w13],[w432,w0,w1,w2,w65,w13],[w253,w0,w251,w1,w2,w13],[w253,w0,w1,w2,w65,w13],[w16,w0,w251,w2,w65,w13],[w128,w0,w1,w2,w13,w648],[w128,w1,w2,w13,w648],[w128,w0,w1,w18,w2,w19],[w14,w128,w0,w1,w2,w19],[w128,w0,w1,w332,w2,w13],[w128,w0,w1,w2,w13,w793],[w796,w128,w0,w1,w2,w13],[w179,w0,w251,w1,w2,w13],[w128,w0,w1,w80,w2,w13],[w128,w0,w80,w2,w13],[w128,w0,w1,w2,w250,w13],[w0,w1,w2,w250,w13],[w247,w0,w1,w2,w13],[w432,w0,w251,w1,w2,w13],[w432,w0,w1,w2,w13],[w128,w0,w1,w2,w65,w13],[w16,w0,w251,w1,w2,w13],[w16,w0,w251,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_92 : LevelN true s2_T 5 s2_d_5_92 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 243 [3300560032870671327,2383491479535496950,1653365457026427122,3382802888160609247,17612960180030275104,7655556020888042045,7074869412932886706,15915595523916881686,16072170521041760025,7220095986674113676,16129868500788522737,14276120289444437468,11808161364795313657,3670398228236545788,18320516006869262228,18276697948424176829,17337800830826296509,11808212672206355917,17227186868513000958,3372629061450904626,6692154217714674911,3670224660297892118,17702592399138550789,15429033298568900045,17306596622683144482,1287750574744301261,16083817646537115398,14839952442579157404,2231963657284288622,16095971034367131321,3382204562577303089,7718873168678970451,4647259546260341804,14840858187925419331,64315717761050030,17806744082371911714,3251299899565653709,4466213066526629628,2442187390112227193,4928773296021753330,12535285636353810203,17068453834225020892,16698878]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_93 : List (List Nat) := [[w128,w0,w1,w2,w13,w19],[w128,w0,w1,w18,w2,w13],[w128,w0,w1,w2,w13,w22],[w14,w128,w0,w1,w2,w13],[w14,w0,w251,w1,w2,w13],[w0,w1,w18,w2,w19,w648],[w0,w1,w332,w2,w13,w648],[w179,w0,w1,w2,w647,w13],[w0,w1,w691,w2,w13,w19],[w685,w0,w1,w2,w65,w13],[w0,w1,w2,w194,w13,w19],[w0,w1,w2,w65,w327],[w0,w1,w195,w2,w13,w19],[w0,w1,w195,w13,w19],[w593,w620,w0,w1,w2,w13],[w593,w620,w1,w2,w13],[w593,w0,w1,w18,w2,w19],[w593,w0,w1,w332,w2,w13],[w593,w227,w0,w1,w2,w13],[w532,w253,w1,w2,w65,w13],[w1283,w0,w1,w2,w65,w13],[w0,w1,w2,w252,w13,w19],[w629,w0,w1,w2,w65,w13],[w426,w0,w1,w2,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_93 : LevelN true s2_T 5 s2_d_5_93 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 214 [2229411278765597169,17779987385756549783,16122316376721330125,17223460511081677791,15362604115005785394,5750516383036472543,17321740221278015491,18251927472409867164,3383357356912209853,18360608250637009251,7146916166487674079,17731030392522722803,3283668428718957358,8901278832297636390,7431606471182647605,6997745957278113570,2749245121274983803,3670194964005004318,13177291885807335014,16096449285668941552,17229473852700188668,3382222797279345617,17429302013319912547,1564493922925150157,3670299774652003055,3670405327763673286,7146923863068303732,14840501926370342173,999724822931759039,3670219278112509429,6475084429301577286,11808431891965271819,2229575651409538807,17757937379586282935,17726474866462056222,17368200080546297805,16112175150980007710,305797216269]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_94 : List (List Nat) := [[w253,w16,w0,w2,w65,w13],[w253,w0,w1,w18,w65,w13],[w14,w620,w0,w1,w2,w19],[w253,w0,w1,w2,w178,w13],[w253,w0,w1,w2,w13,w815],[w179,w253,w0,w1,w2,w13],[w796,w620,w0,w1,w2,w13],[w253,w0,w267,w1,w2,w13],[w1283,w0,w1,w2,w13],[w253,w0,w1,w2,w13,w233],[w0,w1,w2,w252,w13],[w629,w0,w1,w2,w13],[w253,w0,w1,w945,w2,w13],[w426,w0,w1,w2,w13],[w21,w253,w0,w1,w2,w13],[w253,w16,w0,w2,w13],[w253,w0,w1,w18,w2,w13],[w253,w0,w1,w2,w13,w22],[w14,w253,w0,w1,w2,w13],[w14,w620,w0,w1,w2,w13],[w0,w1,w18,w2,w65,w19],[w0,w1,w18,w65,w19],[w14,w0,w1,w2,w65,w19],[w0,w1,w332,w2,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_94 : LevelN true s2_T 5 s2_d_5_94 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 223 [16114123498831463410,12961132883520387853,11686556319101279729,16096109120140076031,15996306348341852173,8299839519006323168,3385314800369004914,5632278073142279747,15993765302980435729,3384863240580095888,16285599827745708867,8149002967476871680,10228177363473219057,12821574426493593190,7070934293733896119,2166268805610872287,9075123995086823158,2311053860855420261,17519692288433917954,8304060683444204078,1301564340068430815,9456979869911044379,1971997545776553439,17402805001660788545,17223487304982938077,1261533399338657842,15994848395488044511,15992935616533688913,17264335807680828193,7458857063928501794,12051057322558575583,2319069846852229087,18149309264569708287,17428365537256267254,3670319565864710895,16099387005563953064,9452760271993895795,13]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_95 : List (List Nat) := [[w0,w1,w332,w65,w13,w19],[w0,w1,w332,w65,w13],[w179,w0,w1,w2,w65,w19],[w179,w0,w1,w2,w19],[w0,w1,w2,w244,w65,w13],[w0,w1,w2,w244,w13],[w21,w433,w1,w2,w65,w13],[w0,w345,w2,w13,w19],[w21,w138,w1,w2,w65,w13],[w138,w0,w1,w2,w65,w13],[w138,w1,w2,w65,w13],[w21,w0,w1,w272,w65,w13],[w0,w1,w2,w182,w19],[w21,w0,w1,w226,w65,w13],[w0,w1,w226,w2,w65,w13],[w0,w1,w226,w65,w13],[w21,w0,w1,w2,w1284,w13],[w0,w1,w2,w1284,w13],[w21,w0,w1,w2,w622,w13],[w0,w1,w2,w248,w13,w19],[w0,w1,w2,w248,w13],[w0,w1,w2,w65,w13,w19],[w21,w16,w0,w1,w2,w65],[w21,w16,w0,w2,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_95 : LevelN true s2_T 5 s2_d_5_95 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 274 [17226644619983090655,17371280978615426193,6156068310812099374,8349430589013634527,16520703314799767293,6043695519951374256,4769015939855646203,16662744016208917030,4463356938602029807,9079102777507049413,3386648504147504981,3544035081930801762,10314464710061178362,17456395460478709490,8142686184672195692,17883194955445170657,5701260375259976413,7850982710811221495,2229287343691148767,67802414601599943,3528327243148121055,4943038070396219184,15992298966489559535,662855246903701251,9502388641091694047,15127353919979183944,8890080235342790700,1815776660188124773,4463871932649647583,2584489158193504152,17956677670326467807,16357927445051904495,15993757680430609472,17283634488844083043,4765212059490515250,2476732346191208738,6589311304412617695,17223108517867806193,17257386925801581713,6499520314210210850,3670188930685476896,14428952962392776554,16298235095917014495,18278667371065171794,14618425540784444381,24668496683261432]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_96 : List (List Nat) := [[w21,w0,w1,w18,w65,w13],[w21,w0,w1,w2,w65,w22],[w21,w88,w0,w1,w2,w65],[w21,w88,w0,w1,w65,w13],[w21,w88,w0,w1,w65],[w21,w0,w1,w2,w178,w13],[w796,w219,w0,w1,w2,w13],[w370,w0,w1,w2,w65,w13],[w0,w280,w1,w2,w13,w19],[w16,w0,w1,w2,w337,w13],[w0,w1,w2,w337,w13],[w16,w0,w338,w1,w2,w13],[w0,w423,w1,w2,w13,w19],[w0,w423,w1,w2,w13],[w16,w0,w1,w18,w2,w65],[w16,w0,w1,w18,w65,w13],[w16,w0,w1,w18,w65],[w14,w16,w0,w1,w2,w65],[w14,w113,w0,w1,w2,w19],[w16,w0,w1,w2,w178,w65],[w16,w0,w1,w2,w178],[w16,w0,w1,w2,w13,w815],[w179,w16,w0,w1,w2,w65],[w179,w16,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_96 : LevelN true s2_T 5 s2_d_5_96 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 215 [1359506811064496879,18247986495961968095,18103871625712598925,16113754060462487501,18416114941840783352,17479560294688599757,5274541344414474173,16780193674885149423,3385197492151639896,10231102891207031427,3383572070868905870,16091728563826193315,4464338124536672845,17933240798755151689,2517409056375684604,18045676306073319214,17864146875405341805,7637357162171395992,11924953908101045745,98500921201386082,14276119611579756326,4713578138379112996,16118310440154297951,15127407795948883419,17231993963936814188,18292460340424732946,7387273343027621821,17207681752319875039,806970705910701535,8051856037724762863,17797064320395922911,4962392849442079453,17911905833062911455,16075174442705060477,17277178125073971145,16114123523363932978,13686542484046216781,7484725148751880069,8007106696172195314,13687336670915997431,15993240911427269989,17932453310136115749,17807907978609668317,2649839478946062894,8594918849462414836,7345711694712221434,14840882355122784735,13689045311934029725,13032842658372851089,14365423]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_97 : List (List Nat) := [[w179,w16,w0,w1,w2],[w257,w0,w1,w2,w65,w13],[w0,w1,w2,w508,w13,w19],[w257,w0,w1,w2,w13,w19],[w14,w0,w1,w18,w65,w13],[w14,w0,w1,w2,w65,w13],[w9,w0,w1,w18,w2,w13],[w9,w0,w1,w2,w65,w13],[w9,w0,w1,w2,w13],[w0,w1,w18,w2,w19,w22],[w14,w0,w1,w18,w2,w19],[w14,w0,w1,w18,w19],[w0,w1,w18,w2,w13,w815],[w179,w0,w1,w18,w2,w13],[w825,w0,w1,w18,w2,w19],[w0,w1,w18,w2,w508,w19],[w257,w0,w1,w18,w2,w19],[w592,w0,w1,w18,w65,w13],[w825,w0,w1,w18,w65,w13],[w0,w1,w18,w2,w259,w19],[w257,w0,w1,w18,w65,w13],[w257,w0,w1,w65,w13],[w592,w0,w1,w18,w2,w19],[w14,w0,w1,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_97 : LevelN true s2_T 5 s2_d_5_97 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 219 [18033896517973335519,7373837877871863261,17706710773951709919,13686497794545238574,17231050213259342734,17226833901673983522,17222341527699008562,17734576102302532033,17433411345334830557,17744356202788318406,17581980325595366190,16087161343310720798,16641345082378630153,2107112132299841008,17059058477969074143,10150895770352939503,14762677751493807601,11951983098971938297,3670262214900964854,15994185733239594876,13561165267235911397,7917148228185153014,4464571027174120946,6764300666143235885,18429625732446418808,3670212034888160989,17829152636670006988,15217372741753885486,15267023735159234036,15994203325330566899,16108587447589139714,15993641132954087469,3670406062359306196,15992420676781928365,17288530550334877463,3670230595321994754,8637327287797167630,17433162781446500576,17334000854543622069,17624799726071129805,16370296307945783854,7240473551149674225,18320481922187583317,6225481183223834045]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_98 : List (List Nat) := [[w9,w0,w1,w18,w65,w13],[w9,w0,w1,w18,w13],[w9,w0,w1,w65,w13],[w9,w0,w1,w13],[w0,w1,w18,w332,w2,w19],[w0,w1,w18,w2,w19,w793],[w0,w1,w18,w2,w793],[w796,w0,w1,w18,w2,w19],[w179,w0,w1,w18,w65,w13],[w179,w0,w1,w18,w13],[w172,w0,w1,w2,w65,w13],[w172,w1,w2,w65,w13],[w170,w0,w2,w13,w19],[w172,w0,w1,w2,w13,w19],[w170,w0,w1,w2,w65,w13],[w0,w1,w332,w2,w13,w22],[w0,w1,w332,w13,w22],[w179,w0,w1,w2,w22],[w0,w1,w2,w659,w13],[w285,w0,w1,w2,w65,w13],[w0,w207,w1,w2,w13,w19],[w208,w0,w1,w2,w13,w19],[w0,w1,w18,w2,w65,w13],[w0,w1,w18,w2,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_98 : LevelN true s2_T 5 s2_d_5_98 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 265 [6827118244824670051,5178568271560785397,18049828587488771551,18001783792945047261,17286185348952426461,6764125698764262450,17929920514033127098,16140828470620952189,16070869799517683420,15996590025405758733,3670431213756997559,9070223115073478542,1791852718890409471,18316965661990096351,17715999840099139039,16113103149041951789,14841727881779739431,7844995458127421234,17428363338226974195,4638109090453470687,3383766685682183925,17257286827796984307,3385106232462683954,17523214051669046243,18401109283282546532,7750096652009344909,14841317005057842143,17677490332061619173,6083482772127551389,17221868067953003999,13149939110828340754,7949749403738369827,2168234862180259328,6995732745400798712,3382221664815092049,4049561836308069363,18226963734371985375,17379335979594151885,17523210603162708445,17244287572864917311,3823629679631392562,7287727321874886483,11375923481697431032,8070803758982760035,12525055028936980086,17374938085408046303,17662025855323538478,11381520066891472158,16112861247262553632,17678726745457356845,9160032686049706798,1632]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_99 : List (List Nat) := [[w14,w0,w1,w2,w339,w13],[w0,w1,w242,w2,w13,w19],[w0,w1,w242,w2,w13],[w14,w88,w0,w1,w2,w19],[w14,w0,w1,w2,w178,w13],[w796,w88,w0,w1,w2,w13],[w0,w258,w1,w2,w13,w19],[w285,w0,w1,w2,w13,w19],[w0,w358,w2,w13,w19],[w208,w0,w1,w2,w65,w13],[w208,w1,w2,w65,w13],[w0,w1,w2,w198,w13],[w14,w0,w1,w332,w13],[w14,w227,w0,w1,w2,w13],[w14,w227,w0,w1,w13],[w14,w0,w258,w1,w2,w19],[w14,w285,w0,w1,w2,w19],[w14,w0,w1,w358,w2,w19],[w14,w0,w358,w2,w19],[w14,w0,w171,w1,w2,w19],[w14,w0,w171,w2,w19],[w208,w0,w1,w65,w13],[w14,w0,w1,w2,w793],[w14,w0,w1,w2,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_99 : LevelN true s2_T 5 s2_d_5_99 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 277 [17862366169742623586,17227075556131790110,1374833149344009010,8315393403476989284,4464197730540138231,481320960858870461,16084287150965251573,9242212267451153309,6688935682266562821,8148398071030673168,1014259197867557345,5921934872643854357,17249692011980926709,10150950850339689762,6948454992906608482,17438508610659311719,1446971380895506990,17749308827841523456,5994714291741374941,8134555075032571379,17681815892949545711,7354755341952615470,15993817941801251567,18224905902457049894,16135621165331723997,13687978442362845787,16073702139980017557,11383320708774754221,13690894347614154655,7008427050112316853,6871894162941080998,14248822619771911669,5855505531841164015,3383868934049579759,14064448415688773908,13687978446332753227,1031533083535536085,594808285994873056,17223416574407602671,15771026255642645794,7306388094961499615,15992535721705338079,12528826893632333371,1647742717020794695,6511540058274389862,1382]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_100 : List (List Nat) := [[w0,w1,w2,w55],[w14,w0,w1,w332,w2,w19],[w14,w0,w1,w332,w19],[w14,w227,w0,w1,w2,w19],[w14,w227,w0,w1,w2],[w14,w227,w0,w1,w19],[w0,w1,w2,w638,w13,w19],[w439,w0,w1,w2,w65,w13],[w621,w0,w1,w332,w2,w19],[w179,w0,w1,w2,w178,w13],[w179,w0,w1,w2,w65,w13],[w179,w0,w1,w2,w13],[w0,w1,w332,w2,w13,w793],[w0,w1,w332,w13,w793],[w796,w0,w1,w332,w13],[w0,w1,w332,w2,w638,w13],[w0,w1,w2,w638,w13],[w439,w0,w1,w2,w178,w13],[w439,w0,w1,w2,w13],[w0,w1,w332,w2,w259,w13],[w0,w1,w332,w2,w13,w19],[w0,w1,w18,w2,w13],[w0,w1,w332,w2,w13,w265],[w202,w0,w1,w2,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_100 : LevelN true s2_T 5 s2_d_5_100 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 270 [7649890915002564084,17245773764725059318,17605809878052635202,17849002692305734813,16086390292509775053,15992365699678729699,17246180590079434619,7403319033721728818,14690565181875469791,14841092356921634559,8560769109199021813,3688154960415174389,16419938139917508095,16996550762630184438,3383045331194470236,2950456044282663650,2409178351003471350,2607301669339915231,13687931164965074866,3616097077389619196,17433292003279646458,7292472663765821141,2231754476039242511,15993802172828626271,9386327727956750267,11692170473867505941,6639483366263680785,3617824478172339697,16302020058722848240,8080074704666807792,2339416794922422866,17254487824965624834,14757720128801950817,4396690768670978276,2314869270736081937,8313895015340393451,2310524665656131811,13200876245432999665]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_101 : List (List Nat) := [[w202,w1,w2,w13,w19],[w333,w0,w1,w2,w65,w13],[w333,w0,w2,w65,w13],[w179,w0,w1,w2,w815],[w170,w0,w1,w2,w13],[w170,w0,w2,w13,w793],[w202,w0,w1,w2,w13,w793],[w202,w0,w1,w2,w13],[w202,w1,w2,w13,w793],[w202,w1,w2,w13],[w333,w0,w1,w2,w13,w815],[w333,w0,w1,w2,w13],[w333,w0,w2,w13,w815],[w333,w0,w2,w13],[w186,w0,w1,w2,w13],[w186,w0,w1,w2,w793],[w0,w334,w1,w2,w13,w19],[w41,w0,w1,w2,w13,w19],[w179,w0,w1,w198,w65,w13],[w0,w1,w332,w2,w13],[w796,w227,w0,w1,w2,w13],[w796,w227,w0,w1,w13],[w179,w0,w258,w1,w2,w13],[w179,w0,w1,w583,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_101 : LevelN true s2_T 5 s2_d_5_101 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 334 [13200876245432999665,13537245816975122769,9075388909154817553,18356072925203586983,14839960188422667485,2767706004113220126,15993728116832648671,4385929766303523404,6980863234505760242,6997889313484902721,16229809741761564897,6996005429193858945,16078768688926380302,360857525820458445,3382309396484653314,4823235572904824499,14834608800960278819,8778059936317902438,3670157782024122464,85270842034024339,15993519658713945366,1306081291671642748,17443220008406946838,17388857473424779469,7286298248794504413,4818607599058363686,2008347145427424796,5936533699750899194,1243030907767938546,1541939052709889588,17068482960695893528,513112527908495141,17086368498104410138,18355192000119238407,2309900422656078382,5993750231139540768,4333289134231598436,3383105121313938933,3383643767162469412,14834578289827206338,17433387763094638074,17462201981443842773,101]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_102 : List (List Nat) := [[w0,w334,w1,w2,w13],[w179,w0,w795,w1,w2,w13],[w41,w0,w1,w2,w13],[w179,w0,w1,w2,w198,w13],[w179,w0,w1,w198,w13],[w0,w990,w1,w2,w13,w19],[w992,w0,w1,w2,w13,w19],[w796,w0,w990,w1,w2,w13],[w0,w990,w1,w2,w13],[w796,w992,w0,w1,w2,w13],[w992,w0,w1,w2,w13],[w796,w0,w358,w2,w13],[w0,w207,w1,w2,w13],[w796,w0,w1,w2,w150],[w0,w1,w2,w56,w13],[w0,w1,w2,w150],[w21,w0,w794,w2,w13],[w21,w0,w1,w2,w141,w13],[w21,w0,w1,w141,w13],[w21,w0,w1,w143,w2,w13],[w21,w0,w1,w143,w13],[w504,w0,w433,w1,w2,w13],[w504,w433,w1,w2,w13],[w504,w0,w1,w2,w272,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_102 : LevelN true s2_T 5 s2_d_5_102 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 336 [149258851840028450,8305463807188300386,17248790975405712885,15127317391450586209,5394740186082992265,16070574530387701509,3383719834172807885,13681767220188763956,16094014449931923186,2351425540434843229,2239472290956697377,3233004132064428298,1298481661652880863,14834593437172498994,3467806969941515774,17068063167386558544,2686149728102717457,2316862452742236002,3522374413756194289,17438503328077969489,1446796558545973806,4540586552637482786,18409834841783595293,3383699608901938974,17433184234191797300,4629774012093911522,17686168541403300868,5206688811390545373,15987588626017804102,4913135676301572949,16088562426628211778,17677160844098880733,3786926902609075677,5394713162129825717,5617470090453651008,15987670778817668145,17600149660560645627,4823089453534793181,15994060067444027363,249421709]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_103 : List (List Nat) := [[w504,w0,w1,w226,w2,w13],[w504,w21,w88,w0,w1,w2],[w138,w0,w433,w1,w2,w13],[w621,w0,w433,w1,w2,w13],[w0,w433,w1,w2,w272,w13],[w646,w0,w1,w345,w2,w13],[w0,w433,w1,w226,w2,w13],[w21,w219,w0,w345,w2,w13],[w21,w709,w0,w433,w2,w13],[w21,w213,w0,w1,w2,w13],[w21,w999,w0,w1,w2,w13],[w21,w804,w0,w1,w2,w13],[w21,w16,w0,w433,w1,w2],[w21,w16,w0,w433,w2,w13],[w21,w0,w433,w1,w2,w22],[w21,w88,w0,w433,w1,w2],[w21,w0,w1,w345,w2,w13],[w21,w0,w345,w2,w13],[w84,w0,w433,w1,w2,w13],[w0,w345,w2,w74,w13],[w38,w0,w433,w1,w2,w13],[w38,w433,w1,w2,w13],[w268,w0,w433,w1,w2,w13],[w213,w0,w433,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_103 : LevelN true s2_T 5 s2_d_5_103 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 163 [8002319628669803999,6763829250124340725,5215695167137897951,17303078186279313140,4530043903670143774,17140459310863168239,4823073863979556709,17533690866802290453,17235996563713659694,16194625379873277250,16127935412356632384,10228966511879172591,6063520985785500735,5615390092017596639,14935417335124130015,10328283499360804682,1143351277545684473,16101210752557120111,3385185056889633773,16059260564650915668,13366118906624667103,1602189614816636383,1612398819440189184,6340469521965872273,1153730547320610293,15992588011923648784,18293533579212611487,4823166415590608939,2625636333745532806,3983490394562080]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_104 : List (List Nat) := [[w213,w0,w1,w2,w13],[w441,w0,w1,w345,w2,w13],[w441,w0,w1,w2,w13],[w586,w0,w1,w2,w13],[w84,w0,w1,w345,w2,w13],[w0,w433,w1,w2,w74,w13],[w38,w0,w1,w345,w2,w13],[w36,w0,w433,w1,w2,w13],[w16,w0,w433,w1,w2,w13],[w0,w433,w1,w18,w2,w13],[w0,w433,w1,w2,w13,w22],[w14,w0,w433,w1,w2,w13],[w14,w0,w1,w345,w2,w13],[w21,w0,w117,w2,w13],[w21,w0,w1,w2,w1005,w13],[w21,w0,w1,w716,w2,w13],[w645,w138,w0,w1,w2,w13],[w645,w138,w1,w2,w13],[w645,w0,w1,w2,w272,w13],[w645,w0,w1,w226,w2,w13],[w645,w21,w88,w0,w1,w2],[w621,w138,w0,w1,w2,w13],[w138,w0,w1,w2,w272,w13],[w646,w0,w348,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_104 : LevelN true s2_T 5 s2_d_5_104 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 239 [4617319007272235568,3179243725208637474,66977849746273063,90109379725012211,5841466543976965700,2231003720047529695,8147665795496879065,17745008269608627953,5323096420736372447,17398582869049221162,4823111608336274478,18081353892522762295,17145984722136298542,16078157605757919408,10321672018171198478,6197214724344786674,2585327810389020383,3383089814020615666,2229586067859643748,4901519411981973401,5581137500034757666,17243847768207009806,6277531986061227842,7056563630702403295,4914659725950345444,5509079903475031989,15987205964202185951,6072575094293720900,16088238043542525151,4966870053295161309,2224639599967507935,11668253711105388021,17793671478374575856,17246237831895417902,9818672964619432161,17222015951203484399,43074]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_105 : List (List Nat) := [[w138,w0,w1,w226,w2,w13],[w21,w425,w138,w0,w2,w13],[w21,w0,w1,w2,w1007,w13],[w1008,w219,w0,w1,w2,w13],[w21,w347,w0,w1,w2,w13],[w21,w219,w138,w1,w2,w13],[w21,w16,w138,w0,w1,w2],[w21,w16,w138,w0,w2,w13],[w21,w138,w0,w1,w2,w22],[w21,w88,w138,w0,w1,w2],[w73,w0,w348,w1,w2,w13],[w73,w348,w1,w2,w13],[w138,w0,w1,w2,w1007,w13],[w0,w1,w2,w1007,w13],[w1008,w0,w1,w2,w13],[w69,w0,w348,w1,w2,w13],[w69,w0,w1,w2,w13],[w36,w0,w348,w1,w2,w13],[w21,w0,w348,w2,w13],[w16,w0,w348,w1,w2,w13],[w138,w0,w1,w2,w13,w81],[w138,w1,w2,w13,w81],[w38,w138,w1,w2,w13],[w84,w0,w348,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_105 : LevelN true s2_T 5 s2_d_5_105 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 254 [17438341410838270447,12888721672696431341,18239295689248091871,17240412893588263949,17262171972337342193,8007105755808331425,17982684434531283525,7646817520420125053,3377520449806081791,9434474665364090358,17433331825519029749,17696858954148011924,17341075147581236925,11885544126981038829,17146099743412057183,1009583524982284114,16086928561427991391,9718556934933508965,18243764658821350215,10677740330007454445,2603117831263367175,168452505417482260,3630152168934228516,13195253355468112980,8071048727997898565,4915223591214073617,17831004473208091103,7404284970155316205,307345673292432111,4928078216485421124,18291615139018535407,17146680285675668461,6266115800316370787,17475970896256692036,8371893605982249293,10677746734100606460,17245424621213119097,2162752767659398978,11812371446087560712,11830657520939061472,307697218566]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_106 : List (List Nat) := [[w138,w0,w1,w2,w74,w13],[w38,w0,w348,w1,w2,w13],[w36,w138,w0,w1,w2,w13],[w16,w138,w0,w1,w2,w13],[w16,w138,w0,w2,w13],[w138,w0,w1,w18,w2,w13],[w138,w0,w1,w2,w13,w22],[w14,w138,w0,w1,w2,w13],[w14,w0,w348,w1,w2,w13],[w21,w0,w270,w1,w2,w13],[w21,w270,w1,w2,w13],[w21,w271,w0,w1,w2,w13],[w21,w271,w1,w2,w13],[w21,w0,w171,w2,w13],[w21,w0,w1,w2,w265],[w621,w0,w1,w2,w272,w13],[w621,w0,w1,w272,w13],[w621,w0,w1,w226,w13],[w621,w21,w88,w0,w1,w2],[w621,w0,w270,w1,w2,w13],[w621,w270,w1,w2,w13],[w0,w270,w1,w2,w13],[w0,w437,w2,w13],[w621,w271,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_106 : LevelN true s2_T 5 s2_d_5_106 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 303 [17916496826450604527,3382372932424232222,3385163407052507812,17145241288796146596,17283200114838335508,5683264000824971377,18210550916228149507,17280133603415508205,16101756209897371809,16102798518031087694,16531432131919739470,8457641554795683600,4221050367687597808,513111556092546783,12983579072309673463,17964611456098119415,4489771126785827309,4823080245445062128,17273911441053769576,3383353465671785026,16095407660881628340,11668248446352879934,16084023269453136420,16474710536144634180,3765224994619272945,2180099420603564783,17140418990386896725,17140423260768604226,17673048935038337090,17624254354680980557,16092543325554770990,3335864262330305118,6133425452347625027,17147559897299349499,14136502769649145285,6117557341326880320,3667087070393134580,6836453161708045640,5250629125480508919,17597232734184272451,3383063424414975725,10228310422680060356,7989153485091386001,2675173513893258530,4823080342571118608,15871511302312423660,17147016974554984801,15289426095568332374,1]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_107 : List (List Nat) := [[w621,w271,w1,w2,w13],[w271,w0,w1,w2,w13],[w271,w1,w2,w13],[w621,w0,w171,w2,w13],[w621,w0,w1,w2,w265],[w621,w219,w0,w1,w2,w13],[w621,w84,w0,w1,w2,w13],[w621,w200,w0,w1,w2,w13],[w621,w0,w1,w2,w74,w13],[w621,w16,w0,w1,w2,w13],[w621,w16,w0,w1,w2],[w621,w0,w1,w2,w22],[w621,w88,w0,w1,w2,w13],[w621,w88,w0,w1,w2],[w646,w0,w1,w2,w182],[w0,w1,w226,w2,w272,w13],[w21,w113,w0,w1,w272,w13],[w21,w349,w0,w1,w2,w13],[w21,w805,w0,w1,w2,w13],[w21,w16,w0,w1,w2,w272],[w21,w16,w0,w2,w272,w13],[w21,w0,w1,w2,w272,w22],[w21,w0,w1,w272,w22],[w21,w88,w0,w1,w2,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_107 : LevelN true s2_T 5 s2_d_5_107 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 224 [17241123741002821108,2368949772560379202,3404140914936913984,3382291489790750784,8997914991237465044,17146397038993539849,17533541315220092054,17230001343893525550,4842571654607678786,17455353142043820846,15487312246715761710,4823159964031938271,17512227307546145453,14790647557755225134,15289427405533511391,12028537837302164991,17502357791086403397,15289428809741569165,4346223964040662591,4823165444792184307,3849806850958749502,17357821030391759599,4823275958553129006,432484390170277373,18338340256633275525,16094314710459174333,5682962342101323000,12096474595264308720,2451487750889139702,17845477896526250735,16075860488316979437,4503282227389338254,6498446829147750111,12096462225760222943,17430610899184905720,356508718]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_108 : List (List Nat) := [[w21,w0,w1,w2,w272,w793],[w16,w0,w1,w2,w13,w182],[w16,w0,w1,w2,w182],[w349,w0,w1,w2,w272,w13],[w349,w0,w1,w2,w13],[w344,w0,w1,w2,w13,w182],[w344,w0,w1,w2,w13],[w84,w0,w1,w2,w272,w13],[w0,w1,w2,w272,w13,w81],[w38,w0,w1,w2,w272,w13],[w36,w0,w1,w2,w13,w182],[w84,w0,w1,w2,w13,w182],[w84,w0,w1,w2,w182],[w38,w0,w1,w2,w182],[w36,w0,w1,w2,w272,w13],[w285,w0,w1,w2,w13,w182],[w16,w0,w1,w2,w272,w13],[w0,w1,w18,w2,w272,w13],[w0,w1,w2,w182,w22],[w14,w0,w1,w2,w272,w13],[w14,w0,w1,w272,w13],[w186,w0,w1,w2,w272,w13],[w21,w0,w414,w2,w13],[w21,w0,w1019,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_108 : LevelN true s2_T 5 s2_d_5_108 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 231 [12744025689078160351,16097647377972801279,16088315761058051470,7108353597459678087,9106823117182934534,6989254496270746112,16107385695025164512,2451388941065910670,6137830169808080400,17273818007598591473,17223462570266390481,8371899186436673346,7075030629509295614,17661409030369308150,16086016669912003630,18443417997866375054,1176265296223143214,3482108246800965343,5971878676276376032,5976232647549324808,373506320487159376,7300747795255727638,4823179693244604214,5829405306452403519,17146160976382341254,16097747788331501049,1599999681024162190,16456404295309254470,12600886069868552016,12601010107155890754,18755]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_109 : List (List Nat) := [[w21,w1028,w0,w1,w2,w13],[w21,w0,w1,w2,w55],[w646,w0,w1,w2,w183,w13],[w646,w0,w1,w2,w183],[w646,w14,w219,w0,w1,w13],[w646,w172,w1,w2,w13],[w646,w0,w1,w1285,w2,w13],[w0,w1019,w1,w2,w13],[w646,w0,w1027,w1,w2,w13],[w1028,w0,w1,w2,w13],[w646,w0,w1,w198,w13],[w646,w113,w0,w1,w2,w13],[w646,w200,w0,w1,w2,w13],[w646,w0,w76,w1,w2,w13],[w646,w36,w0,w1,w2,w13],[w646,w16,w0,w1,w2,w13],[w646,w0,w1,w18,w2,w13],[w21,w0,w1,w2,w651,w13],[w21,w286,w0,w1,w2,w13],[w21,w113,w0,w1,w226,w13],[w21,w16,w0,w1,w226,w2],[w21,w16,w0,w226,w2,w13],[w21,w0,w1,w226,w2,w150],[w21,w0,w1,w2,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_109 : LevelN true s2_T 5 s2_d_5_109 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 198 [5183043998624777248,5399240110280482527,351145824476311263,373502969826844225,17295703693504818943,17294195232141608238,12600906573728060718,16127481454167793398,12600799080292939950,17244655635703072265,2316066689841790530,7229147841570336,2332935116925522671,5976028237472473168,17244430333884952657,23344225339799058,5976218353929102063,16072976396928085889,16072201334623698862,17149681952884651115,2311171185858244585,10227785039684247282,4948594202120225423,17433227569321690335,17989592792235700133,1422820010058829709,17999725921643577055,17681049518517508077,3395420699453927133,5786546161716223806,276342782134239]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_110 : List (List Nat) := [[w21,w88,w0,w1,w226,w2],[w21,w0,w1,w226,w2,w22],[w21,w0,w1,w226,w22],[w0,w1,w226,w2,w651,w13],[w0,w1,w2,w651,w13],[w53,w0,w1,w2,w183,w13],[w53,w0,w1,w2,w13],[w21,w0,w1,w2,w183,w13],[w16,w0,w1,w2,w183],[w84,w0,w1,w226,w2,w13],[w0,w1,w226,w2,w13,w81],[w38,w0,w1,w226,w2,w13],[w36,w0,w1,w2,w183,w13],[w0,w1,w226,w2,w74,w13],[w257,w0,w1,w2,w183,w13],[w84,w0,w1,w2,w183],[w38,w0,w1,w2,w183,w13],[w38,w0,w1,w2,w183],[w16,w0,w1,w226,w2,w13],[w16,w0,w1,w226,w2],[w0,w1,w226,w2,w13,w150],[w0,w1,w226,w2,w150],[w14,w0,w1,w2,w183,w13],[w14,w0,w1,w183,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_110 : LevelN true s2_T 5 s2_d_5_110 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 275 [3841875248513557231,17721087623998373599,16095635403257408991,18061650589929258622,7777141862982166205,4753795130055471669,2527121984058723826,8393688392011163394,3774267185523584503,17572920822303310144,5932067112191729223,10229729050020707551,16674151418369081599,16101826568877645552,8386356643603805831,18239293437620391540,4449238880250687247,17000525042862820575,16069782051052528181,17145576640092504270,994723644144841004,1392438417219178207,2545359856596161585,1009425697786425839,3382450001498005255,8133607445389767989,18376145494826495496,6692075370653627694,3382218502324415985,17356874419600886069,17145448831262537006,3665612548774687196,13687528742264290807,16059640480571907996,16059593635337727477,12532948073670634999,6043263209646019311,4630526232818859743,2679351227492619094,4851202614550650675,17146571435139067697,7148677176092582861,17147418120401313590,2231421319009722349,16101968697214499463,993276067278]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_111 : List (List Nat) := [[w0,w1,w226,w2,w13,w22],[w0,w1,w226,w2,w22],[w0,w1,w226,w13,w22],[w14,w0,w1,w226,w13],[w21,w379,w0,w1,w2,w13],[w379,w0,w1,w2,w13],[w21,w219,w16,w0,w1,w2],[w21,w219,w16,w0,w2,w13],[w21,w219,w0,w1,w2,w22],[w21,w219,w0,w1,w22],[w21,w14,w219,w0,w1,w13],[w21,w806,w0,w1,w2,w13],[w16,w112,w0,w1,w2,w13],[w112,w0,w1,w2,w13],[w652,w113,w0,w1,w2,w13],[w652,w0,w1,w2,w13],[w21,w0,w1,w417,w2,w13],[w21,w983,w0,w1,w2,w13],[w21,w113,w0,w1,w2,w279],[w21,w0,w1,w2,w279],[w21,w113,w0,w280,w1,w2],[w21,w0,w280,w1,w2,w13],[w21,w0,w280,w1,w2],[w21,w16,w113,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_111 : LevelN true s2_T 5 s2_d_5_111 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 261 [17889756717055668051,3383228077595374557,1025939865796998965,3383151386666750703,17672779075124328517,17433350950870787374,17251114440631535090,3693847718896452690,17702504389638652724,14973833176460508653,4900268384394862410,3384246414477427554,17146592326303219525,17147155272894181214,17241167915652411262,17595896865807634706,6840395671015494702,18293523769442364917,12577983408515575286,7993324486746435295,6066066691303157471,17433247180166196727,10229175788933930758,1820280871177203630,13780446338682274543,13510229630894121455,6138120345521152495,17212703822268673783,3382876423060729591,16128478723860001188,1612041219377854968,16109303230826936719,1225016489688387560,16106330168447164948,9078333120104496196,13688784727675821868,2230811369264832399,306282174294735455,5567820592296707172,16098840275728854868,10366440419120716548,9077444216316113449,15704596511838494540,16451069443533059411,3842396677591644127,9076215762742300949,17448998629354823516,5616894182869167853,1364585537942839284,298989781966753]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_112 : List (List Nat) := [[w21,w16,w113,w0,w2,w13],[w21,w113,w0,w1,w18,w13],[w21,w113,w0,w1,w2,w22],[w21,w88,w113,w0,w1,w2],[w21,w88,w113,w0,w1,w13],[w21,w88,w113,w0,w1],[w21,w0,w633,w1,w2,w13],[w84,w0,w633,w1,w2,w13],[w21,w84,w0,w80,w2,w13],[w21,w0,w1,w80,w2,w13],[w21,w0,w80,w2,w13],[w21,w425,w84,w0,w2,w13],[w21,w0,w1,w2,w659,w13],[w21,w1034,w0,w1,w2,w13],[w21,w200,w84,w0,w1,w2],[w21,w84,w0,w1,w2,w81],[w21,w16,w84,w0,w1,w2],[w21,w84,w0,w1,w2,w22],[w21,w88,w84,w0,w1,w2],[w21,w16,w0,w1,w2,w81],[w21,w83,w0,w1,w2,w13],[w21,w83,w0,w2,w13],[w21,w88,w0,w1,w2,w81],[w21,w0,w1,w402,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_112 : LevelN true s2_T 5 s2_d_5_112 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 157 [18365501085970535151,17680886048260042481,16089940061933497469,3385854658625794171,16108388477407540659,17701044244102183419,17235255969464687741,18224061887261173074,17725850717765050414,16104746897312306877,9079177542296795730,4991240692396711864,14839362306276834527,16069988575309853755,16640228262309394685,14694675028557663967,1693333638598314257,5976188667180277617,17241553705621729046,17595269470138352178,16111897287586673480,180124185276665086,17461827876804951775,11524140305432725677,18441668539845023711,16118363247497585391,12537175699643823767,1460078818954789208,17701237747173359093,7268548028606572781,3198099994543343479,13057079902498791135,95]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_113 : List (List Nat) := [[w21,w666,w0,w1,w2,w13],[w21,w0,w1,w777,w2,w13],[w21,w0,w777,w2,w13],[w21,w0,w1,w2,w198,w13],[w21,w0,w1,w198,w13],[w21,w0,w1,w199,w2,w13],[w21,w0,w1,w199,w13],[w38,w21,w200,w0,w1,w2],[w38,w21,w16,w0,w1,w2],[w38,w21,w88,w0,w1,w2],[w21,w1286,w0,w1,w2,w13],[w36,w631,w0,w1,w2,w13],[w21,w0,w1,w407,w2,w13],[w21,w200,w0,w1,w56,w13],[w21,w0,w1,w2,w56,w13],[w21,w0,w1,w56,w13],[w21,w200,w39,w0,w1,w13],[w21,w39,w0,w1,w2,w13],[w21,w39,w0,w1,w13],[w21,w16,w200,w0,w1,w2],[w21,w200,w0,w1,w2,w22],[w21,w88,w200,w0,w1,w2],[w21,w0,w1,w229,w2,w13],[w21,w1,w229,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_113 : LevelN true s2_T 5 s2_d_5_113 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 259 [17610252078320791280,4732652017283212334,1291441271116592384,7218975601730208913,7213902345662623224,5835298277910707698,16070349132161285599,18299925572852079166,17707166327558329696,15993786476870856957,715495322918187556,13825471005344118069,6561708607792936197,17680225999440966995,18365444053099987197,6115836608071663102,12536912915308868631,15987568661684871016,16919454321176010226,16132173099100828786,10904040710511804175,6953241027570159479,17594699478139203062,17659174868087669245,17147299720593544733,18143841639694558727,18286830575593120302,16082915007651635181,17821304458380801055,12056962040173932269,3695321001467312351,2296619297150246623,16084641113126597959,2477506714881947935,12537119623330655730,2296750039363477254,17041050707962473976,211524183850270199,17276368874813461551,17610727878648918610,17596459812288179949,17145806391046786957,7633030194364818627,2370183097816370911,18371360406691458802,17610010155276174638,17437362679276882206,18298459395857445348,34]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_114 : List (List Nat) := [[w21,w73,w0,w1,w2,w13],[w21,w73,w1,w2,w13],[w21,w266,w0,w1,w2,w13],[w21,w266,w0,w1,w2],[w21,w0,w76,w2,w74,w13],[w21,w16,w0,w76,w2,w13],[w21,w0,w76,w1,w2,w22],[w21,w88,w0,w76,w1,w2],[w21,w0,w1,w2,w913,w13],[w0,w1,w2,w835,w13,w81],[w21,w75,w0,w1,w2,w13],[w21,w75,w1,w2,w74,w13],[w21,w75,w1,w2,w13],[w21,w401,w0,w1,w2,w13],[w21,w401,w1,w2,w74,w13],[w21,w401,w1,w2,w13],[w21,w36,w0,w2,w74,w13],[w21,w16,w0,w2,w74,w13],[w21,w0,w1,w2,w74,w22],[w21,w88,w0,w1,w2,w74],[w21,w0,w1,w2,w185,w13],[w576,w219,w0,w1,w2,w13],[w576,w219,w0,w1,w13],[w21,w0,w187,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_114 : LevelN true s2_T 5 s2_d_5_114 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 206 [302002790152207856,4630878951885233993,18055176386135383822,3449567090227597117,16088121112792333814,13061618579095287855,16136958161657478655,12536666625274673455,16381051854504458120,14050657097932275185,16128232426624787183,4691396073589961263,16353412445327258133,1071575417965448704,4602489866129530357,12704089605453413872,16073283157012377617,7361113741596753608,9790653644932501215,17045547620319362556,4602489694385594129,17449125427749777190,17572891805602128942,18299708210479588095,17472828169608368515,7169413168189406349,4602506131711274742,10591899249911528954,4602417120607223775,5755405984560578045,4602495797186264560,18298495537819942388,6495016456537759571,16096988704162648815,3382612414498209599,4442008270108818706,3327071809956032242,17146469178144977391,17987059449175614588,9759981]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_115 : List (List Nat) := [[w21,w139,w0,w1,w2,w13],[w21,w0,w1,w2,w37,w13],[w21,w0,w1,w2,w37],[w38,w219,w113,w1,w2,w13],[w38,w219,w200,w1,w2,w13],[w38,w219,w0,w1,w13,w22],[w38,w14,w219,w0,w1,w13],[w21,w834,w0,w1,w2,w13],[w36,w834,w0,w1,w2,w13],[w21,w0,w267,w1,w2,w13],[w21,w643,w0,w1,w2,w13],[w21,w592,w0,w1,w2,w13],[w21,w36,w0,w1,w2,w150],[w21,w36,w0,w1,w393,w2],[w21,w0,w1,w393,w2,w13],[w21,w0,w1,w393,w2],[w21,w36,w16,w0,w2,w13],[w21,w36,w0,w1,w2,w22],[w21,w88,w36,w0,w1,w2],[w21,w397,w0,w1,w2,w13],[w16,w397,w0,w1,w2,w13],[w21,w0,w131,w1,w2,w13],[w21,w370,w0,w1,w2,w13],[w21,w0,w1,w2,w154,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_115 : LevelN true s2_T 5 s2_d_5_115 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 168 [14100194602809359856,17613839776065651439,17621721075847267565,17740202909435540782,5755412948029253805,2229967747050438135,18298508877268645951,14841431096040746900,5755561763467681541,5755394425428721944,2311734132678241787,17145276370090315250,17630730761385476752,16121916877602500685,18300072382528617295,3383999782421861636,8636288830193661300,3969130276485788433,16100676430139360479,10006993229686173775,17281153933828290395,18171988440507214882,4991429052688741678,17447003153006806039,14690535650040446813,5814408734562180877,2156648507684812356,1491280812936693]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_116 : List (List Nat) := [[w21,w0,w166,w1,w2,w13],[w21,w16,w0,w1,w18,w2],[w21,w16,w0,w1,w2,w22],[w21,w14,w16,w0,w1,w2],[w21,w88,w16,w0,w1,w2],[w21,w16,w397,w0,w1,w2],[w21,w397,w0,w1,w2],[w16,w397,w0,w1,w2],[w21,w16,w0,w131,w1,w2],[w21,w16,w370,w0,w1,w2],[w21,w16,w0,w1,w2,w154],[w21,w0,w1,w2,w154],[w21,w16,w0,w166,w1,w2],[w21,w16,w397,w0,w2,w13],[w21,w397,w0,w2,w13],[w16,w397,w0,w2,w13],[w21,w16,w0,w131,w2,w13],[w21,w0,w131,w2,w13],[w21,w16,w370,w0,w2,w13],[w21,w16,w0,w2,w154,w13],[w21,w16,w0,w166,w2,w13],[w21,w0,w1,w242,w2,w13],[w0,w1,w18,w242,w2,w13],[w21,w0,w1,w2,w508,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_116 : LevelN true s2_T 5 s2_d_5_116 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 182 [3892569075335114484,15613400554731861077,17572728986489930772,17307039051843644813,4702907534541788186,16072862386772504031,17145454825440231566,16500609886452903720,17367566749049093617,17145872143927743997,5755561557376360317,16059634918288129535,17145802117351005972,16059638281558482791,2949284355776572921,17788901001146908383,6908308630217385661,14474496557155540801,16091640604281541661,6178621288771180590,8378230636907847157,16102162931061350261,10808066777135675231,16093048082674372319,18041947272855377742,16106259826167717853,17146045868359416142,14690688512045342610,17147574188737576445,5683356224532309791,8502223684166282742,5743276473434888415,2229880726960093109,2253254925]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_117 : List (List Nat) := [[w21,w257,w0,w1,w2,w13],[w21,w0,w1,w2,w259,w13],[w21,w88,w0,w1,w18,w2],[w21,w0,w1,w18,w2,w22],[w21,w172,w0,w1,w2,w13],[w21,w356,w0,w1,w2,w13],[w21,w170,w0,w1,w2,w13],[w21,w170,w0,w2,w13],[w21,w88,w0,w1,w2,w22],[w21,w88,w0,w1,w22],[w0,w1,w2,w150,w22],[w21,w172,w0,w1,w2,w22],[w21,w356,w0,w1,w2,w22],[w21,w0,w414,w1,w2,w22],[w21,w0,w414,w2,w22],[w21,w170,w0,w1,w2,w22],[w21,w170,w0,w1,w2],[w21,w170,w0,w2,w22],[w21,w0,w258,w1,w2,w13],[w21,w285,w0,w1,w2,w13],[w21,w0,w1,w358,w2,w13],[w21,w0,w358,w2,w13],[w21,w14,w88,w0,w1,w2],[w21,w249,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_117 : LevelN true s2_T 5 s2_d_5_117 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 229 [16072237521161895408,17384307524063546207,17349552361349432110,17676171000200615421,17461100916025462141,7268611084112102702,8061194284851760635,17659697017559559664,16073741609773373181,4888902963324383855,3670212685701578463,4630526391848203628,14208563490938072799,6268438747062556543,16092161774652880379,6148239515542966383,6328354824070262751,3383669180971438831,10880123235143472132,16104101438069305311,3385422551670716375,17149255341045576405,8454082841510457262,5853926279202500575,9078535428463423455,18299907796191928125,12649131364108334534,16077410723804733206,16059672380578854842,1284983785494802716,5860862060695081711,6660788554147332063,6588730859715521503,17448340159150125023,16082053001524484093,18298368226927443812,4863851374055457831,17672432806140081375,17371298372546528749,15994031898290493261,17828447865068712901,26714693623689774]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_118 : List (List Nat) := [[w14,w9,w0,w1,w2,w13],[w21,w0,w207,w1,w2,w13],[w21,w208,w0,w1,w2,w13],[w21,w0,w1,w296,w2,w13],[w21,w88,w249,w0,w1,w2],[w21,w249,w0,w1,w2],[w14,w9,w0,w1,w13],[w621,w14,w219,w0,w1,w13],[w21,w88,w0,w207,w1,w2],[w796,w14,w219,w0,w1,w13],[w21,w88,w208,w0,w1,w2],[w826,w14,w219,w0,w1,w13],[w21,w88,w0,w1,w296,w2],[w21,w0,w1,w296,w2],[w576,w14,w219,w0,w1,w13],[w21,w88,w0,w702,w1,w2],[w16,w0,w80,w2,w13],[w16,w0,w1,w2,w753,w13],[w16,w0,w1,w757,w2,w13],[w591,w0,w131,w1,w2,w13],[w591,w131,w1,w2,w13],[w591,w0,w1,w2,w154,w13],[w591,w0,w166,w1,w2,w13],[w14,w591,w16,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_118 : LevelN true s2_T 5 s2_d_5_118 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 202 [5115512168349294064,16121037227837222386,16069619991696702167,5732507583854346270,15627340447510943711,17433429034926661397,17149236991677554678,2233478511463690129,17293333214636408639,10227922161640616274,4458508096959209263,16133848725715938814,18302485811278247807,9214268071877795719,13104899252050984443,15960181437273421231,18266564079306882527,7291040709001995566,16514414436742069750,17933140536613240309,9214302521634913788,10367100516015877883,14955876353837694449,17247363894405556191,17237806813204665329,10228218268707429938,9142220320882422109,1013758375592537851,13537591291585188591,3382472902365753084,3739446686676547509,1259035331267596311,18298557385243025664,10367135838327763352,8021737388770725402,16103307744406488799,17371389675934973071,8718389567224273149,17381974776078479089,15127502444093868285,1268042505020995412,761072233496027103]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_119 : List (List Nat) := [[w370,w0,w131,w1,w2,w13],[w592,w0,w131,w1,w2,w13],[w0,w131,w1,w2,w154,w13],[w576,w0,w1,w417,w2,w13],[w0,w280,w1,w417,w2,w13],[w16,w113,w0,w417,w2,w13],[w16,w83,w0,w131,w2,w13],[w16,w0,w453,w1,w2,w13],[w72,w113,w0,w1,w2,w13],[w1062,w113,w0,w1,w2,w13],[w16,w0,w131,w1,w18,w2],[w14,w16,w0,w131,w1,w2],[w16,w0,w417,w2,w13],[w84,w0,w131,w1,w2,w13],[w84,w131,w1,w2,w13],[w38,w0,w131,w1,w2,w13],[w36,w0,w417,w2,w13],[w83,w0,w131,w1,w2,w13],[w83,w0,w131,w2,w13],[w0,w453,w131,w1,w2,w13],[w0,w453,w1,w2,w13],[w72,w0,w1,w417,w2,w13],[w72,w0,w1,w2,w13],[w1062,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_119 : LevelN true s2_T 5 s2_d_5_119 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 269 [16125013059942871569,17627052906718041976,11520005252955768366,11382419239927865126,4639533942095086099,17232467822928867057,445558734256578273,1014136022816985415,16136043361505770999,12424866909581015921,1413550956724412193,17235170080029925121,17670540674457687793,16071937493911460349,18149254701369992905,445557883812838899,17241149341320602873,16091288843648483426,18120478761710121352,1302140283721349629,8832103209420316430,14218690782230012187,16089951841804046561,16129010874500119716,8086861786675803282,17830165431809585119,12672928338128475694,12424862245247152247,2454552622556295135,1598479767751942433,1373056037939457781,17504662862141657602,5741511365506320237,3382989462152347122,2868552324037421078,63615553099521890,1435238668656845841,63572654073483759,7153159960968642594,1515335885000741172,8871794470710801745,17803135258851344684,3069]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_120 : List (List Nat) := [[w84,w0,w1,w417,w2,w13],[w0,w131,w1,w2,w74,w13],[w38,w0,w1,w417,w2,w13],[w36,w0,w131,w1,w2,w13],[w0,w131,w1,w18,w2,w13],[w0,w131,w1,w2,w13,w22],[w14,w0,w131,w1,w2,w13],[w14,w0,w1,w417,w2,w13],[w16,w0,w407,w2,w13],[w16,w0,w1,w2,w189,w13],[w16,w0,w1,w189,w13],[w16,w0,w1,w190,w2,w13],[w16,w0,w1,w190,w13],[w532,w418,w0,w1,w2,w13],[w532,w418,w0,w2,w13],[w532,w0,w1,w2,w13,w279],[w532,w0,w280,w1,w2,w13],[w14,w549,w16,w0,w1,w2],[w592,w370,w0,w1,w2,w13],[w370,w0,w1,w2,w154,w13],[w576,w418,w0,w1,w2,w13],[w370,w0,w166,w1,w2,w13],[w593,w16,w370,w0,w2,w13],[w16,w0,w1,w2,w361,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_120 : LevelN true s2_T 5 s2_d_5_120 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 235 [9962788113473744625,13825928474951999983,7128936604675993890,2751401405459730673,2387466689203023600,7129053065753538290,423303605519847680,3509200153917387323,18149298016015220215,18299579664468262387,13825806774116939498,3866267699560522251,17244210389053432559,9395334679405477986,16122989990655225875,16222284788099142831,18157941341107745152,16101219806454149473,1014101423368597967,1626608094851297046,17837384773054461726,3552493418445815037,10024715976961816487,1015508799508574504,16247067669916078047,17257603485117839217,17225741991886705250,16298776225372910434,5616611260744740592,4320411090924008903,11312469474197606367,2089107001720398575,837633711703183327,17303055159495818737,9467392199288122525,17245109793027182559,2369459579549606639,13686489836318581487,16095792439108362183,3382521918194150086,18298523245739900448,6682429]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_121 : List (List Nat) := [[w16,w457,w0,w1,w2,w13],[w16,w113,w370,w1,w2,w13],[w16,w370,w0,w1,w18,w2],[w14,w16,w370,w0,w1,w2],[w370,w0,w1,w777,w2,w13],[w370,w0,w1,w2,w361,w13],[w0,w1,w2,w361,w13],[w457,w370,w0,w1,w2,w13],[w457,w0,w1,w2,w13],[w370,w0,w1,w2,w13,w81],[w16,w418,w0,w1,w2,w13],[w16,w418,w0,w2,w13],[w370,w84,w1,w2,w13],[w36,w418,w0,w1,w2,w13],[w36,w418,w0,w2,w13],[w370,w0,w76,w1,w2,w13],[w370,w0,w1,w2,w74,w13],[w38,w418,w0,w1,w2,w13],[w36,w370,w0,w1,w2,w13],[w370,w0,w1,w18,w2,w13],[w370,w0,w1,w2,w13,w22],[w14,w370,w0,w1,w2,w13],[w14,w418,w0,w1,w2,w13],[w16,w0,w1075,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_121 : LevelN true s2_T 5 s2_d_5_121 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 218 [17382997218988695025,1509023723684869917,18361140483498303455,16131680551324540900,7925761261114527220,2309638383104554349,16870190905111404560,3593696994716249587,1302774245792030759,17322623684365709056,5980851850749010003,7128974211190816882,8614818601174593620,5057257470037608159,16131705924791513640,1010792068907138558,5106924422517689857,3768745630793871098,3382453201937916655,2517234085423677254,7997815850884079802,6210164979554779392,4996232462287757059,18299712306208400111,17284551494825013405,17235538548379942397,2347610086290175074,3382458123268136688,1152341136713386582,3602843484515404016,16117817871435181812,311231081750495]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_122 : List (List Nat) := [[w16,w1073,w0,w1,w2,w13],[w16,w0,w2,w259,w13],[w16,w0,w1,w393,w2],[w592,w0,w1,w2,w154,w13],[w592,w0,w1,w154,w13],[w592,w0,w166,w1,w13],[w14,w592,w16,w0,w1,w2],[w592,w0,w1075,w1,w2,w13],[w0,w1075,w1,w2,w13],[w592,w1073,w0,w1,w2,w13],[w1073,w0,w1,w2,w13],[w592,w0,w2,w259,w13],[w592,w0,w1,w393,w2],[w592,w0,w1,w2,w13,w81],[w38,w592,w0,w1,w2,w13],[w38,w983,w0,w1,w2,w13],[w592,w0,w1,w2,w13,w22],[w576,w0,w1,w2,w279],[w0,w280,w1,w2,w13,w279],[w16,w191,w0,w1,w2,w13],[w16,w209,w0,w1,w2,w13],[w16,w0,w1,w18,w2,w154],[w16,w0,w1,w18,w154],[w14,w16,w0,w1,w2,w154]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_122 : LevelN true s2_T 5 s2_d_5_122 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 225 [5764031378388680992,2167108919625715995,1657288865930409752,13618305832200378126,2766035979400147425,4694771658546111215,3383441572108388161,1441115698611745382,8175830953892179726,18298600266292159215,18437733537501688143,17303304748639706989,2526768595207188477,153165406312407079,1215971907699998193,8083962912218030112,17228265361646747615,9731733437499418210,17277605800902324017,8711431145988097,3382333264329629492,18352220155810886006,17237354878194578990,11382058782007904098,8719127727449578,477345285536608299,7128954147702777423,17269384762311438723,7129032253379100673,17864933062660452183,3311683045092175549,139405833586401209,4295868896053880768,1795153783]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_123 : List (List Nat) := [[w16,w0,w1,w2,w37,w154],[w16,w0,w1,w2,w37],[w16,w0,w1,w2,w13,w279],[w191,w0,w1,w2,w154,w13],[w191,w0,w1,w2,w13],[w33,w0,w1,w2,w13,w279],[w33,w0,w1,w2,w13],[w84,w0,w1,w2,w154,w13],[w0,w1,w2,w154,w13,w81],[w38,w0,w1,w2,w154,w13],[w36,w0,w1,w2,w13,w279],[w84,w0,w1,w2,w13,w279],[w0,w1,w2,w279,w81],[w36,w0,w1,w2,w154,w13],[w36,w0,w1,w154,w13],[w170,w0,w1,w2,w154,w13],[w0,w1,w18,w2,w154,w13],[w0,w1,w18,w2,w154],[w0,w1,w18,w2,w279],[w14,w0,w1,w2,w154,w13],[w14,w0,w1,w2,w154],[w14,w0,w1,w2,w279],[w0,w1,w199,w2,w13,w279],[w0,w1,w199,w13,w279]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_123 : LevelN true s2_T 5 s2_d_5_123 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 289 [12062718908004757351,3384451812702158327,16088097443495178400,17268899340467695986,14546434828866148849,8708570734632441,505812758009286159,5593223299947880943,1013347299824170261,7124484743354192662,1161630805449317911,6946775362353823218,17331591856512184048,11542433791501895565,8143052823208242673,17946878565842612320,17223196016005968813,9668942596179978338,369891392239607288,2992130614553281056,2670110477637935855,17374921428032221224,2229880082800993838,2271554677154640672,7129040846978215694,139437873917150262,2319055978402943282,17563439802566533394,16084440180856463390,6440973823191769483,2231689605925576438,2314558502912092448,3383115099550131820,17676029614489548950,16400248296921174046,7575088621398929136,10821857979389197023,17251103103858515706,2314558161628927665,17236157815873986403,5976057160519629154,7076577997664220539,18350443596948112691,17316368479952707614,7129015215243564590,17245218661924296103,53819906]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_124 : List (List Nat) := [[w16,w0,w296,w2,w13],[w16,w0,w192,w1,w2,w13],[w16,w192,w1,w2,w13],[w16,w193,w0,w1,w2,w13],[w16,w193,w1,w2,w13],[w16,w0,w1,w2,w185],[w576,w0,w280,w1,w2,w13],[w576,w0,w280,w1,w2],[w576,w88,w113,w0,w1,w13],[w576,w258,w1,w2,w13],[w576,w0,w1,w214,w2,w13],[w576,w0,w214,w2,w13],[w0,w192,w1,w2,w13],[w0,w214,w2,w13],[w576,w0,w421,w1,w2,w13],[w576,w0,w421,w2,w13],[w193,w0,w1,w2,w13],[w193,w1,w2,w13],[w576,w0,w1,w402,w13],[w576,w84,w0,w1,w2,w13],[w576,w0,w1,w2,w74,w13],[w576,w1277,w0,w1,w2,w13],[w576,w16,w0,w1,w2,w13],[w576,w0,w1,w18,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_124 : LevelN true s2_T 5 s2_d_5_124 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 312 [17802190670150606815,2522560561188778014,10583179990335877665,1013556065600609053,2131011254039539478,17294139516246783774,139470859264961021,11519928472846801747,17372917170536583194,3312141546399608862,1015614625530634729,1449423366099766806,17523540209187137396,3467473617467581998,17340599027368984057,3384585063988635182,17556771872621657494,17700887004526770877,17668225120619671582,2470125641197266478,2231434860955894255,2229885662803468967,2820990714813424856,8242152544421478895,11902717162066211330,3382540126709215020,3832934334024587430,17472386483538780911,16103292196490540590,3613142745111273749,504968333045599749,11974772758172266241,2229299889106448139,2229486749628108366,1663537178966688064,2752827399968280543,144659803389723438,139570231938056687,17386126515829337924,4620396032503359022,6091790225605062439,139348306409292271,16421758062588718852,17247449699620983537,5481473]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_125 : List (List Nat) := [[w576,w88,w0,w1,w2,w13],[w576,w88,w0,w1,w13],[w16,w0,w1,w371,w2,w13],[w369,w16,w0,w1,w2,w13],[w16,w0,w816,w166,w1,w2],[w14,w16,w0,w166,w1,w2],[w16,w0,w166,w1,w18,w2],[w16,w0,w166,w1,w18],[w0,w280,w207,w1,w2,w13],[w38,w0,w280,w1,w2,w13],[w0,w280,w1,w2,w13,w81],[w0,w280,w1,w2,w81],[w36,w0,w166,w1,w13],[w0,w280,w1,w490,w2,w13],[w0,w1,w371,w2,w13],[w369,w0,w166,w1,w2,w13],[w369,w0,w1,w2,w13],[w0,w280,w1,w2,w13,w22],[w266,w0,w166,w1,w2,w13],[w84,w0,w166,w1,w2,w13],[w0,w280,w1,w2,w74,w13],[w38,w0,w166,w1,w2,w13],[w36,w0,w280,w1,w2,w13],[w0,w280,w1,w18,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_125 : LevelN true s2_T 5 s2_d_5_125 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 223 [7129104077047816943,8746816739526792170,17617764113784647413,2450767296704888862,1254806138443137775,12650031790429267447,16072396952450948896,12182288628116813960,17755247192747653599,17844516774003242542,17255528928176862766,10228307799237977089,5773316625824671640,7128960097862033136,10416703559364359,3437986986410045218,14280616601635807983,1676205969949950737,3522438941357176692,17519321715130167522,139370963444864573,7417972923125919621,361134611340591920,743127967557176823,139333637247300455,4018951366870249653,17227656291465305847,17255810454720568418,3383055313605289217,139330616015403718,17452335956466036998,4050833684871466685,912346330555250]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_126 : List (List Nat) := [[w14,w0,w280,w1,w2,w13],[w14,w0,w280,w1,w2],[w16,w389,w0,w1,w2,w13],[w389,w0,w1,w2,w13],[w16,w113,w0,w1,w18,w2],[w16,w113,w0,w1,w18],[w14,w16,w113,w0,w1,w2],[w73,w113,w0,w1,w2,w13],[w73,w113,w1,w2,w13],[w16,w0,w1,w2,w659,w13],[w16,w1034,w0,w1,w2,w13],[w16,w84,w0,w1,w2,w81],[w14,w16,w84,w0,w1,w2],[w16,w0,w580,w1,w2,w13],[w0,w839,w1,w2,w74,w13],[w38,w16,w0,w1,w2,w81],[w16,w0,w117,w1,w2,w13],[w16,w0,w117,w2,w13,w81],[w16,w0,w117,w2,w13],[w16,w83,w0,w2,w13,w81],[w16,w0,w1,w18,w2,w81],[w14,w16,w0,w1,w2,w81],[w16,w0,w1,w402,w2,w13],[w186,w113,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_126 : LevelN true s2_T 5 s2_d_5_126 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 205 [139385241313739247,5773319227569009462,1882556262014254585,2315419068816650719,18130916116494955537,18365575938935444207,2229798787715440368,17570282640531978080,7128990415037292574,11736360828921700187,3383716381154488048,17229362563370643670,17717125270326984802,5576283111348490173,14546475213846700783,139334936450170356,15573149817130577814,17392372856752396534,6926249667197261358,11380861442377264890,18298336252753211260,2230565671465377610,7189435981257182983,4841191427846926831,14195890503041348352,2230028902933131873,5057244509162905184,4192287616452798379,16123727843368042991,2008346045420042895,2810790641772408575,1364324903031938801,2500744585423024552,3382766403074121695,5243930436093014150,3963711960439001524,6269555244530619476,17410967795374948847,12073574938442851886,18342585257903260143,8079171278110917103,17517061771124285175,17232865777455337502,17245309856649678658,267947861249]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_127 : List (List Nat) := [[w38,w579,w0,w1,w2,w13],[w16,w579,w0,w1,w2,w13],[w16,w0,w794,w1,w2,w13],[w38,w16,w0,w1,w198,w13],[w16,w0,w1,w2,w198,w13],[w16,w0,w1,w198,w13],[w38,w16,w0,w1,w199,w13],[w16,w0,w1,w199,w2,w13],[w16,w0,w1,w199,w13],[w38,w16,w200,w0,w1,w2],[w38,w16,w0,w1,w18,w2],[w38,w14,w16,w0,w1,w2],[w16,w268,w0,w1,w2,w13],[w16,w268,w0,w2,w13],[w16,w0,w1,w2,w56,w13],[w16,w0,w1,w56,w13],[w16,w39,w0,w1,w2,w13],[w16,w39,w0,w1,w13],[w14,w16,w200,w0,w1,w2],[w16,w0,w1,w2,w861,w13],[w84,w0,w1,w2,w944,w13],[w16,w0,w1,w229,w2,w13],[w16,w76,w1,w229,w2,w13],[w16,w1,w229,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_127 : LevelN true s2_T 5 s2_d_5_127 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 256 [12034163111162238321,139404941802688517,7205793461975340439,7936168371597750006,6880497608921907695,6128320604965691142,16108921697503019503,16094226751321733033,18406245755214821879,8079164715914590877,16092952470231571964,9295973968338942153,3798274974395855665,17263988349658869489,8336707834203871233,5432167055672423760,11736215641777675763,7128959624423636470,16073174374953381870,10809183759348226217,7129187223322755567,17844070380116844782,10809184218675919981,17682813359574432479,5716720509181329438,4765201891468636020,7384073934539395508,17723404993530979055,8210025984896499742,8644148170620543727,18300227590349794807,9232080959253215057,17236665417779245853,17237681365705007361,8267199283816032257,481312722558054367,10230668584481059047,13978600911050569712,18428693429780295415,9853308087450566686,17739396907999195460,16078647188309286923,1792355835920385775,7128944231253633524,10515745417059463087,4464807698261008188,17601187071525413615,5110423685750034125,10385005591082840031,1847312503545588]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_128 : List (List Nat) := [[w73,w16,w0,w1,w2,w13],[w73,w16,w76,w1,w2,w13],[w73,w16,w1,w2,w13],[w38,w113,w84,w1,w2,w13],[w16,w0,w1,w2,w13,w265],[w16,w0,w76,w2,w74,w13],[w16,w0,w76,w1,w18,w2],[w14,w16,w0,w76,w1,w2],[w16,w75,w0,w1,w2,w13],[w16,w75,w1,w2,w13],[w16,w401,w0,w1,w2,w13],[w16,w401,w1,w2,w13],[w16,w0,w1,w18,w2,w74],[w14,w16,w0,w1,w2,w74],[w186,w16,w0,w1,w2,w13],[w186,w16,w0,w1,w2],[w38,w1287,w0,w1,w2,w13],[w16,w862,w0,w1,w2,w13],[w16,w0,w187,w1,w2,w13],[w16,w139,w0,w1,w2,w13],[w38,w113,w0,w1,w198,w13],[w16,w0,w1,w2,w13,w55],[w16,w0,w1,w2,w55],[w38,w113,w0,w1,w199,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_128 : LevelN true s2_T 5 s2_d_5_128 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 221 [8615420108146470384,5111621525658402288,649063125327668703,689084760272696047,16564046409060364783,13689975430043410165,17280595372188688254,3386020957473934178,17667585363190694663,8281890535799427102,17538166232988118960,11537924965386784798,2230624104289935090,16924261655269799312,17766734603241852481,139334099721490462,139331401927360842,17301896400107335649,1161636362887471134,1535761494713495839,1874041826439557615,17251603449745633761,2455045737163160065,17493720318650704623,7128940984839444270,2045442460609343963,2232272620273786638,139446670011034528,2232090929412566954,139464262196030880,17400390393840922554,1703565426985705502,8656744362634244449,14546367586584589039,11456579249289163340,11087582693603369695,18028436044428210214,6144100693678981678,3107190997377117681,7376898317080264181,10227801057014801135,6055936250106474290,8287449741012215636]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_129 : List (List Nat) := [[w38,w113,w200,w1,w2,w13],[w38,w113,w0,w1,w18,w13],[w38,w88,w113,w0,w1,w13],[w16,w0,w267,w1,w2,w13],[w16,w643,w0,w1,w2,w13],[w16,w0,w1,w2,w13,w150],[w16,w0,w1,w2,w150],[w36,w16,w0,w1,w18,w2],[w14,w36,w16,w0,w1,w2],[w16,w0,w1,w2,w508,w13],[w257,w16,w0,w1,w2,w13],[w257,w113,w0,w1,w2,w13],[w257,w113,w1,w2,w13],[w16,w0,w1,w18,w2,w22],[w14,w16,w0,w1,w18,w2],[w14,w16,w0,w1,w18],[w0,w1,w18,w199,w13],[w16,w0,w1,w18,w2,w508],[w257,w16,w0,w1,w18,w2],[w16,w0,w1,w18,w2,w259],[w16,w0,w18,w2,w259],[w257,w113,w0,w1,w18,w13],[w257,w113,w0,w1,w13],[w257,w113,w1,w18,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_129 : LevelN true s2_T 5 s2_d_5_129 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 221 [17254892654547727087,9327781146218404609,13689115680594931440,12690847023977590528,17222111329532320530,2229593099258034274,13825794772917222959,1297581011570253591,904647720699883825,12534657466745019892,14916611287197806483,15994164773693153103,8941667206918239803,18124982039402717714,1196552252124868638,17253424080394953439,18197039648724734465,16069695936355020830,8183585037545830635,16083243687801418479,3703931346473728447,18352202511475176175,10520953435457526205,139570914830319095,12267839404321470459,9045725979740697975,126134807715054063,2823460923374780083,1024956076290531134,15164445899028562671,2823464316667336927,11382496347430067967,10232075959822053196,2231920776410947353,17272995547800531904,17255115097398815489,2232745136489767794,17805418701300628064,15217366509756575741,558480372954951438,17357036803722539759,2314551754378391326,17221950027946008314,1810152020341906177,231865145045233402,17281681707149422387,8964384470529]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_130 : List (List Nat) := [[w16,w0,w1,w164,w2,w13],[w0,w351,w1,w2,w13,w22],[w16,w172,w0,w1,w2,w13],[w16,w356,w0,w1,w2,w13],[w16,w0,w414,w1,w2,w13],[w14,w16,w0,w1,w2,w22],[w14,w8,w0,w1,w2,w13],[w16,w8,w0,w1,w2,w13],[w16,w0,w258,w1,w2,w13],[w16,w285,w0,w1,w2,w13],[w16,w0,w171,w1,w2,w13],[w14,w88,w16,w0,w1,w2],[w14,w16,w8,w0,w1,w2],[w14,w8,w0,w1,w2],[w16,w8,w0,w1,w2],[w826,w14,w16,w0,w1,w2],[w14,w16,w0,w258,w1,w2],[w576,w14,w16,w0,w1,w2],[w14,w16,w285,w0,w1,w2],[w621,w14,w16,w0,w1,w2],[w14,w16,w0,w1,w358,w2],[w796,w14,w16,w0,w1,w2],[w14,w16,w0,w171,w1,w2],[w16,w0,w171,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_130 : LevelN true s2_T 5 s2_d_5_130 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 175 [2596007439850251365,2229857057441054192,2229745134862469384,16072860337327537344,17245314361806887434,14840676517688900353,10511157442994185984,6877520006839111160,17306496497914748662,6167925974079945725,2230599846468378437,3467476425235168944,17006137252721088354,139344415444173295,2230073596891094813,16139495817411949520,3111413825830609307,17677454720525375711,3097898887170268666,57973811610608367,17562314375039589087,18227280728690922030,8700383390613581300,139414784172249839,17292698799164223256,17264758051234057217,17909654002445802753,14996696282435120926,2231375418727866104,8201088981608100048,12159150103461294575,14996699580970479071,139406717958876667,13744409634624918573,12384842908484567535,5533199176806035270,10821855985966904543,1028642465293676282,459593961423]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_131 : List (List Nat) := [[w16,w0,w702,w1,w2,w13],[w16,w0,w702,w2,w13],[w16,w0,w207,w1,w2,w13],[w16,w208,w0,w1,w2,w13],[w84,w0,w1,w777,w2,w13],[w139,w0,w76,w1,w2,w13],[w84,w0,w1,w2,w198,w13],[w84,w0,w1,w198,w13],[w84,w0,w1,w199,w2,w13],[w84,w0,w1,w199,w13],[w84,w0,w1,w2,w13,w81],[w84,w0,w1,w2,w81],[w38,w0,w1,w80,w2,w13],[w38,w0,w80,w2,w13],[w38,w425,w0,w1,w2,w13],[w38,w425,w0,w2,w13],[w38,w0,w1,w2,w659,w13],[w38,w1034,w0,w1,w2,w13],[w38,w200,w0,w1,w2,w13],[w38,w200,w0,w1,w2],[w38,w84,w1,w2,w81],[w38,w200,w84,w1,w2],[w38,w84,w1,w777,w2,w13],[w38,w84,w794,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_131 : LevelN true s2_T 5 s2_d_5_131 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 247 [8607050616735021791,17704458570017567471,2455306080769462302,16149616561919689199,15852090222979248144,3311377312019128048,17228435572735734107,17294902422398882930,139334374598647846,6282222825427365710,12714487906550350337,639545173280223968,433848798290587376,5616501309352452847,17221853693837508824,3471976749979385345,14839414502259098117,16149619466642251792,889231108463325199,17314654942950477023,17295230016160828958,15380618737492158781,3315675028752822048,17222047420944690930,3382720223498003570,1288144913546801751,17243722149265100272,139539028985810433,927575432176201982,17302897259188788738,3383425079236708142,13808580778132441943,6282222787468845120,889231091283456005,2229297779392410095,2368332581781244048,445907971523751664,18255111223724420850,1571180813841715758,1033346256456342239,1031571098659062302,139347737609101424,1731130447]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_132 : List (List Nat) := [[w38,w84,w1,w2,w198,w13],[w38,w84,w1,w198,w13],[w38,w84,w1,w199,w2,w13],[w38,w84,w1,w199,w13],[w84,w1,w2,w13,w81],[w38,w84,w1,w80,w2,w13],[w38,w84,w80,w2,w13],[w38,w425,w84,w1,w2,w13],[w38,w425,w84,w2,w13],[w38,w84,w1,w2,w659,w13],[w38,w1034,w84,w1,w2,w13],[w38,w200,w1,w2,w13],[w38,w84,w76,w1,w2,w13],[w38,w84,w1,w2,w74,w13],[w38,w1277,w84,w1,w2,w13],[w38,w36,w84,w1,w2,w13],[w38,w84,w1,w2,w13],[w38,w0,w1,w777,w2,w13],[w38,w0,w794,w1,w2,w13],[w38,w0,w1,w2,w198,w13],[w38,w0,w1,w198,w13],[w38,w0,w1,w199,w2,w13],[w38,w0,w1,w199,w13],[w38,w0,w1,w2,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_132 : LevelN true s2_T 5 s2_d_5_132 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 157 [139383920938458870,5827746355521454159,3382364879761448691,5827746355521454183,23967648103998071,508357895582129905,5116264007355793903,17802171045680972271,7425010951340486686,17823822490999128559,17239787560408082222,17222060675492265729,5869684482565529345,17582177054523162631,17221795105048520494,1292252539129939570,3382386332722398000,362873128485850215,17230212527715017998,1292266354898941554,9380440631631089456,3616]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_133 : List (List Nat) := [[w38,w0,w76,w1,w2,w13],[w38,w0,w1,w2,w74,w13],[w38,w1277,w0,w1,w2,w13],[w38,w36,w0,w1,w2,w13],[w38,w0,w1,w18,w2,w13],[w38,w88,w0,w1,w2,w13],[w73,w0,w76,w1,w2,w13],[w73,w76,w1,w2,w13],[w84,w0,w1,w2,w520,w13],[w509,w84,w0,w1,w2,w13],[w515,w0,w1,w229,w2,w13],[w515,w1,w229,w2,w13],[w515,w0,w1,w2,w13,w265],[w266,w515,w0,w1,w2,w13],[w73,w76,w1,w229,w2,w13],[w73,w0,w1,w229,w2,w13],[w73,w1,w229,w2,w13],[w825,w0,w1,w80,w2,w13],[w0,w1,w229,w2,w13,w265],[w621,w0,w1,w229,w2,w13],[w266,w0,w1,w229,w2,w13],[w36,w0,w76,w1,w229,w13],[w36,w0,w1,w229,w2,w13],[w84,w0,w1,w80,w2,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_133 : LevelN true s2_T 5 s2_d_5_133 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 169 [4531235800853458672,3382221340461631535,6922576953251659895,520974252882458176,17670661346367115759,14714086265908610477,160443963931045619,17242595355806142959,5404635061962411105,14993027710714909167,243247572524687855,17222010586794037743,3382454727994220561,8281912235453774711,18086771635291878535,1233702036277165854,8281848264144264947,4656477803952336694,1233691536742359822,3384192469591076597,17947160007453655943,1233690972441415966,2232396864916176692,17980391701748841489,17273682741620052254,1233689576089831538,2603396101112524583,10893914071257719840,17231424261750320625,17257625748435399185,17231392372411236881,2231655794063985010,1325517301963749921,133534547735279]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_134 : List (List Nat) := [[w84,w1,w80,w2,w13,w81],[w84,w0,w76,w80,w2,w13],[w84,w0,w80,w2,w74,w13],[w38,w76,w1,w229,w2,w13],[w36,w84,w0,w80,w2,w13],[w84,w0,w1,w635,w2,w13],[w84,w0,w1,w2,w1131,w13],[w636,w0,w76,w1,w2,w13],[w1121,w84,w0,w1,w2,w13],[w825,w0,w80,w2,w13],[w84,w0,w80,w2,w659,w13],[w0,w80,w2,w659,w13],[w621,w1,w229,w2,w13],[w266,w76,w1,w229,w2,w13],[w266,w1,w229,w2,w13],[w36,w76,w1,w229,w13],[w36,w1,w229,w2,w13],[w84,w0,w80,w2,w13,w81],[w84,w0,w80,w2,w81],[w84,w80,w2,w13,w81],[w84,w0,w635,w80,w2,w13],[w84,w0,w80,w2,w1131,w13],[w636,w76,w1,w229,w2,w13],[w1121,w84,w0,w80,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_134 : LevelN true s2_T 5 s2_d_5_134 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 232 [2229432942283223791,2386613169678126625,10893908500173418255,15668849115112075019,17617676481401327,8444564792458547695,9740999862728552943,3607927835765894918,3384322280673831411,8281913628008841639,14717187361430520054,2231570032218935791,16218006617496352561,17629110876891115264,16172543303756392238,465892737466431345,600068426704563952,139464747528528367,17265238495842135967,16645324594578842129,3382454531984735728,3832267839191841447,17236135883199147846,2599122068183173746,17616179534697001188,17239101176530931998,2230482016811320225,4692456427164201793,14276116210671230708,17600368537174750256,17447948406540615966,17417441705968145198,3383249157361940270,17520782587642201271,13199755869290870574,955078664752396038,1055864247184191246,17253478682590933743,9740994713916212497,15812964155786735349,1292327561420567279,8281853775173443669,17281175915097943816,9740987966522653298,17638755786590465783,8281916378617583406,18316455231755318249,3539534848969752862,3776049013]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_135 : List (List Nat) := [[w84,w0,w80,w2,w13,w22],[w14,w84,w0,w80,w2,w13],[w84,w0,w1,w229,w2,w13],[w84,w1,w229,w2,w13],[w0,w80,w2,w74,w13],[w38,w0,w1,w229,w2,w13],[w38,w1,w229,w2,w13],[w36,w0,w80,w2,w13],[w84,w0,w1,w80,w2,w13],[w0,w1,w229,w2,w74,w13],[w0,w1,w635,w80,w2,w13],[w0,w1,w635,w2,w13],[w0,w1,w2,w1131,w13],[w636,w0,w1,w229,w2,w13],[w636,w0,w1,w2,w13],[w1121,w0,w1,w2,w13],[w0,w1,w229,w18,w2,w13],[w0,w1,w229,w2,w13,w22],[w14,w0,w1,w229,w2,w13],[w14,w0,w1,w80,w2,w13],[w593,w0,w80,w2,w13],[w84,w0,w80,w2,w13],[w0,w80,w2,w13,w81],[w0,w635,w80,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_135 : LevelN true s2_T 5 s2_d_5_135 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 357 [17229772647239283183,4692459980440171793,5508728649038136058,17289901638741115375,18250520440029002866,8281975072840140590,18070463653684113292,17222064407873967150,2167107487507004530,1665409504764761023,8917672525222515183,17240419366369366511,7354922749441019250,3384561905525682927,17287891759748019415,536535110769686033,423107536281276911,16578294561962585873,17295526911211344367,7291031035398420270,7098730670451662579,17566060488546913777,10515650838301300526,14276115187867128011,4319818685660209920,2231328216624336948,17374929358033007217,2895573866507015703,8151219974044117490,372790649823436323,5918662506516267028,8151221863342626082,1241956808249057796,8151218676794203895,17758008835322277669,16944636500731660078,17145915242451456751,16095257239998821098,4139123557850425748,14075528873428315938,1472240499319827958,10367159064981085937,17294119462969208634,2229296595050721566,17957785821601791601,6847455910640526189,17312951284779769873,8102092771508175134,3386001166220189440,17358851030488380274,17330166895875185229,17427907947885855006,9304141616089563422,14841191592013930228,16154256760364986336,2231675585377148656,6877822705457891921,17739389815944364527,8149045955417026302,2229702305193988591,15569488268711885953,15208943]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_136 : List (List Nat) := [[w0,w80,w2,w1131,w13],[w636,w1,w229,w2,w13],[w1121,w0,w80,w2,w13],[w532,w1,w229,w2,w13],[w0,w80,w18,w2,w13],[w0,w80,w2,w13,w22],[w14,w0,w80,w2,w13],[w14,w1,w229,w2,w13],[w84,w0,w1,w2,w753,w13],[w84,w0,w1,w757,w2,w13],[w591,w425,w0,w1,w2,w13],[w591,w425,w0,w2,w13],[w591,w0,w1,w2,w659,w13],[w591,w1034,w0,w1,w2,w13],[w1117,w0,w76,w1,w2,w13],[w84,w0,w1,w2,w1118,w13],[w1119,w0,w76,w1,w2,w13],[w84,w0,w931,w1,w2,w13],[w73,w84,w76,w1,w2,w13],[w73,w76,w1,w2,w13,w81],[w38,w73,w76,w1,w2,w13],[w73,w200,w76,w1,w2,w13],[w73,w36,w0,w76,w1,w13],[w73,w36,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_136 : LevelN true s2_T 5 s2_d_5_136 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 277 [13579178618211397392,16269273372553588465,2743236530498313969,17241405409763454785,10457062994045024273,17146847752959241968,3312167672586825706,1292331890742709746,5265252467765879480,1161191064440738287,18329965979276402446,16242533251181142302,17230581886581419760,2342697686314135378,17239923337156657903,17236153354478899330,9434896707095650434,13893032567821529216,17399454927230628591,11310640672309577774,5597394790998208375,3382450495267820271,18444262465247050504,1270330628966956877,17257671859194909423,3031467481532672529,16070039872045391600,2231380375743045230,3383851350046405281,18032728422750289285,10105497056828096798,2230021919879008751,2464648876015252897,17886642890006954735,7291032479089021133,17746116579284684341,8389628888191539246,1292251825851957999,17660917548527579120,17307758806205272350,3382556396381018158,17442756870960774775,2386616050461132334,17316641761631215348,9434867527088214302,12821468481705742433,4531235849570807952,1185310845130838511,1292304883986272751,17359675037272966090,4777001023141945630,17243897177575592431,17239791545226689041,3103524687178832657,17308372539425714927,17298905580739760414,2230883936869069086,3066951345]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_137 : List (List Nat) := [[w73,w0,w816,w1,w2,w13],[w73,w0,w1,w2,w13,w265],[w621,w73,w0,w1,w2,w13],[w73,w266,w0,w1,w2,w13],[w73,w0,w76,w1,w74,w13],[w73,w0,w76,w2,w74,w13],[w1117,w73,w76,w1,w2,w13],[w73,w76,w1,w2,w13,w518],[w1119,w73,w76,w1,w2,w13],[w73,w76,w1,w519,w2,w13],[w73,w36,w76,w1,w13],[w73,w36,w1,w2,w13],[w73,w816,w1,w2,w13],[w73,w76,w1,w2,w13,w265],[w73,w1,w2,w13,w265],[w621,w73,w1,w2,w13],[w73,w266,w76,w1,w2,w13],[w73,w266,w1,w2,w13],[w73,w76,w1,w2,w74,w13],[w73,w76,w1,w74,w13],[w73,w76,w2,w74,w13],[w73,w76,w1,w2,w13,w22],[w14,w425,w84,w0,w2,w13],[w1117,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_137 : LevelN true s2_T 5 s2_d_5_137 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 233 [17584218016526725871,17222335725466617773,1292264885751655026,5310059452090675083,2333728750282284784,17274420514034160111,12762912245943408754,2233135736848195324,5841713298438815137,1292510080336949999,16866525189463012603,2229476562244280052,4067576682380210609,9194225011218521844,17236314945340120818,4914345431501390097,17513492756040520175,2230183709275043533,13915827306525291457,13915827368896831221,5451377501812158263,4323771150970516238,13915837693598839012,18352484024210879554,3103524453340868647,17358047319338783215,17534748533397432589,17270198389493466910,17596896429258089233,12903357410223784222,17313057919166583279,1292419237483028766,8045977551368220667,17601052995529208645,17524708359477707038,4048452120942807582,5265023469736763129,17358213830916510191,13915827978114355486,15068749276344431689,7859325668956843764,17603657382162665967,2230187543066327582,16174569159721416913,436012568448912657,30467]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_138 : List (List Nat) := [[w73,w0,w1,w2,w13,w518],[w0,w1,w2,w1118,w13],[w1119,w0,w1,w2,w13],[w73,w0,w1,w519,w2,w13],[w0,w931,w1,w2,w13],[w73,w84,w1,w2,w13],[w73,w0,w1,w2,w13,w81],[w73,w1,w2,w13,w81],[w38,w73,w1,w2,w13],[w73,w200,w0,w1,w2,w13],[w73,w200,w1,w2,w13],[w73,w0,w1,w2,w74,w13],[w73,w0,w1,w18,w2,w13],[w73,w0,w1,w2,w13,w22],[w14,w73,w0,w1,w2,w13],[w14,w425,w0,w1,w2,w13],[w504,w425,w0,w2,w13],[w503,w73,w1,w2,w13],[w1117,w73,w1,w2,w13],[w73,w1,w2,w13,w518],[w1119,w73,w1,w2,w13],[w73,w1,w519,w2,w13],[w73,w1,w2,w74,w13],[w73,w1,w18,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_138 : LevelN true s2_T 5 s2_d_5_138 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 407 [2232007548612773632,2738759421680483025,8209891028058502688,8994003973893587408,220500477078275665,17356966444005383984,17283990663122841762,3472588532321676561,14209776842619962129,287405670292288275,17230214850817351438,17222891721381090577,2409970724353609233,17832089715142007536,1292337690010902814,17241350435534663502,10237226752735669777,3315872184322739699,4660682383073321183,58003566586097408,17300330540008353539,17356329735836266402,17241286083249889566,1292308933107453713,17239517617582108447,17374591933370858786,16079752751847923717,17305448739939152276,16947087741592989982,8029037635346493187,9926477845742759669,8997910641158785503,4247209942396825346,14920969839824727808,4687718292988301807,17899608345586287087,14048201481517287373,10845493764856773855,17273137383845823215,300327091930449538,1011779528855450638,17221818235309394399,2445173329413218337,3474067449280851776,1292284617925193472,152827721520639893,17348411328793014023,17329888676737974814,16088972160067205166,11538766828119455004,1292328123788960239,17261754143175995246,2868216369767239713,12543069418123964147,14848913046040936512,1012341310874383104,322059035622842863,17239799297663795951,7047555121482567441,2229583214673461743,18433847850038129393,17221818996881494558,17407783687343259937,17325750176691774189,2976306585962680862,2230557450767048432,17261644196897572716,2445350289805728001,2232128312659013553,16222510119100808466,5697650512962051888,17357973583338524147,14357568582846238]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_139 : List (List Nat) := [[w73,w1,w2,w13,w22],[w14,w73,w1,w2,w13],[w14,w425,w0,w2,w13],[w257,w84,w1,w2,w13],[w84,w0,w1,w281,w2,w13],[w84,w0,w281,w2,w13],[w363,w0,w76,w1,w2,w13],[w363,w76,w1,w2,w13],[w266,w0,w76,w1,w2,w13],[w825,w0,w1,w2,w659,w13],[w825,w0,w1,w659,w13],[w266,w0,w1,w2,w13,w265],[w36,w0,w76,w1,w13,w265],[w36,w0,w1,w2,w13,w265],[w84,w0,w1,w2,w659,w81],[w84,w1,w2,w659,w13,w81],[w84,w0,w1288,w1,w2,w13],[w1289,w84,w0,w1,w2,w13],[w84,w0,w1,w2,w13,w22],[w14,w84,w0,w1,w2,w13],[w172,w0,w1,w2,w659,w13],[w84,w0,w1,w2,w659,w13],[w0,w1,w2,w659,w13,w81],[w84,w0,w1,w2,w13,w265]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_139 : LevelN true s2_T 5 s2_d_5_139 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 222 [2445174093069165039,17305026524963008464,13915834854356886046,2080458724297518583,3468368692627238730,9434900971209130735,17528067070878561256,17240683318680560158,1017518124861471761,2231846835433119473,3383454710132260752,5297058913404711832,17519599548514959855,1305760227046917918,12514925188296986101,3383085261476418287,17225713519022863000,8084771134629736721,288514222737854478,4896019926966128926,1010784351004270320,2229352193183384578,4764597352708128801,4914681401790382878,17603446276059373301,10965973276177343006,11061667008661630471,3175582342978142320,13367509522203553525,3385748347309010673,4760849122774153127,17222022212877479744,3382617341564121873,7453582658304340776,18000609679917023983,1292258223745915149,9434851005565169428,2766091907911249913,17290746064200346335,6241710486658]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_140 : List (List Nat) := [[w36,w0,w1,w2,w659,w13],[w1123,w0,w1,w2,w13,w265],[w1123,w0,w1,w2,w13],[w1289,w0,w1,w2,w659,w13],[w1289,w0,w1,w2,w13],[w0,w1,w18,w2,w659,w13],[w0,w1,w18,w2,w265],[w14,w0,w1,w2,w659,w13],[w14,w0,w1,w2,w265],[w84,w0,w1,w437,w2,w13],[w84,w0,w437,w2,w13],[w84,w0,w438,w1,w2,w13],[w84,w0,w438,w2,w13],[w208,w84,w1,w2,w13],[w621,w266,w0,w1,w2,w13],[w621,w266,w0,w1,w2],[w84,w0,w1,w1290,w2,w13],[w1125,w0,w76,w1,w2,w13],[w36,w266,w0,w76,w1,w13],[w36,w266,w0,w1,w2,w13],[w266,w0,w76,w1,w74,w13],[w266,w0,w76,w2,w74,w13],[w266,w0,w1137,w1,w2,w13],[w0,w1137,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_140 : LevelN true s2_T 5 s2_d_5_140 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 217 [9434886333954605807,5369117541625979194,217866033461125202,9434886333949563397,1243100016673841498,17539408246672004037,17225766627303285294,6982606227204172418,3383194200302695235,9434760865589646949,17221990451725209666,8827881028719690370,10893908706607526000,57712759468327936,506839877633983476,9434810352736411143,1040578218513592146,2445387673209283055,5630096561277957331,1180650015655478062,17334550605832072944,17239465114878306094,2229602949975274001,2229703143769641778,18212872385313305409,17231935384648237598,15344083072947729441,8630985266]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_141 : List (List Nat) := [[w266,w1125,w0,w1,w2,w13],[w1125,w0,w1,w2,w13],[w266,w0,w702,w1,w2,w13],[w266,w0,w1,w2,w13,w22],[w266,w0,w1,w2,w13,w81],[w38,w266,w0,w1,w2,w13],[w266,w0,w1,w2,w74,w13],[w266,w0,w1,w18,w2],[w14,w266,w0,w1,w2,w13],[w14,w266,w0,w1,w2],[w84,w0,w1,w407,w2,w13],[w268,w84,w0,w1,w2,w13],[w84,w0,w1,w2,w56,w13],[w84,w0,w1,w56,w13],[w39,w84,w0,w1,w2,w13],[w39,w84,w0,w1,w13],[w36,w0,w76,w74,w13],[w36,w0,w76,w1,w13,w22],[w14,w200,w84,w0,w1,w2],[w36,w0,w267,w76,w1,w13],[w36,w643,w0,w76,w1,w13],[w36,w0,w76,w1,w13,w150],[w36,w0,w76,w1,w150],[w36,w0,w76,w1,w393,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_141 : LevelN true s2_T 5 s2_d_5_141 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 206 [378899353082722050,2319357172666073358,8319052371636351088,2231043366074724082,17240942585197753154,373500900581340193,17254618584236302071,1024361672174445601,18005125452627999967,5618767974877836155,17399185397081854772,42487255323842606,17623168010054138079,17250614133740945694,2233389792591129218,8281969175291169858,180970231375720281,2934146793072657135,2445311656309454606,1292251825077940420,9160918621109809028,8355340520104533747,17834072965246099951,3384306965591826718,17471448815246438696,3536224095510718413,17544917969132515169,9434806203545567774,15817468022784716987,17225727353460109041,988591756882992002]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_142 : List (List Nat) := [[w36,w0,w76,w1,w393],[w36,w84,w0,w76,w1,w13],[w36,w0,w76,w1,w13,w81],[w38,w36,w0,w76,w1,w13],[w36,w200,w84,w0,w1,w2],[w36,w0,w267,w1,w2,w13],[w36,w643,w0,w1,w2,w13],[w36,w0,w2,w74,w13],[w36,w0,w76,w1,w13],[w36,w0,w1,w2,w13,w150],[w36,w0,w1,w2,w150],[w36,w0,w1,w393,w2,w13],[w36,w0,w1,w393,w2],[w36,w84,w0,w1,w2,w13],[w36,w0,w1,w2,w13,w81],[w36,w200,w0,w1,w2,w13],[w36,w0,w1,w2,w13,w22],[w14,w200,w0,w1,w2,w13],[w35,w0,w76,w1,w2,w13],[w35,w0,w1,w2,w74,w13],[w35,w0,w1,w2,w13],[w75,w0,w76,w1,w2,w13],[w75,w76,w1,w2,w74,w13],[w75,w76,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_142 : LevelN true s2_T 5 s2_d_5_142 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 246 [17357348996883645167,17384528984393234478,17222966887018877470,148902221972657441,17366509646154899951,9300801604975642670,1289174366421070305,1680439633391398641,14424731848754889455,7819074777362051318,1569556083775827729,3522150519168757518,1695831690769932016,2456361954689708527,5917433112009933551,3520934728929571357,3385466872507936501,18284929993708273304,11277839493099992878,1292449607207125743,8281945038132614908,3382311205185270238,7982681958077365448,8152059602622411825,6984646443472006898,17253822465272000868,2445269201623279137,5749739878890796934,855496883101076980,7129082018092600828,18364235833787102381,17483007813346128333,7070364863863349790,3606768532938305276,17779119445211475716,16658528969019579934,2233234692827651836,8282091273175786082,18284929978333261691,6025243164325384734,15433554383051547119,3611602472024479339,1612715422856506868,2445201718303265519,119664630]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_143 : List (List Nat) := [[w83,w84,w0,w1,w2,w13],[w83,w84,w0,w2,w13,w81],[w83,w84,w0,w2,w13],[w84,w0,w1,w18,w2,w81],[w84,w0,w1,w2,w81,w22],[w14,w84,w0,w1,w2,w81],[w14,w0,w76,w1,w74,w13],[w84,w0,w1,w402,w2,w13],[w186,w0,w76,w1,w2,w13],[w35,w0,w76,w1,w74,w13],[w35,w0,w76,w1,w13],[w35,w0,w1,w74,w13],[w35,w0,w1,w13],[w84,w0,w76,w1,w2,w81],[w84,w0,w1,w2,w74,w81],[w38,w0,w76,w1,w74,w13],[w36,w84,w0,w1,w2,w81],[w75,w0,w76,w1,w74,w13],[w75,w76,w1,w74,w13],[w83,w84,w0,w1,w2,w81],[w83,w84,w0,w2,w81],[w84,w0,w1,w402,w2,w81],[w186,w0,w76,w1,w74,w13],[w35,w0,w76,w2,w74,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_143 : LevelN true s2_T 5 s2_d_5_143 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 231 [1918778662442720752,855643444593831665,2229986735529533179,2445193272023249271,17229916616499785495,18059679937667781649,16111467128336382717,5990332035891550987,16078576493146227439,2229938381111881772,2630417688301597298,2445193798395724527,16099668207413161767,2229317745146536170,17768159570667959681,2232397964445446686,17555065416816980082,3089196150884303134,3383337149412602629,2231394110331442949,941797285320154386,17293122107530244847,3247640569143299714,17237015763704291823,4831871255675111201,2230609071837749743,14632740495855406113,1378645874217918196,3385706497081220852,18334751052946237672,2445191273737318942,16730575603709710616,6350619820930560286,2231395209881722609,17723967963187312770,18195139478141239838,9376211309051085342,1243435633713749759,2230286902094864116,3382556538419737746,4686328559876111864,2230568377062600433,10529121299118295186,3382346389626892021,1515794361422379959,1261604867783388950,17233061287620112142,1518257457534576929,2842368340941939183,17494551538452406767,10529130683354310702,3383559150960254715,661738913596182727,2231200596253286137,4514164703122]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_144 : List (List Nat) := [[w35,w0,w76,w2,w13],[w35,w0,w2,w74,w13],[w35,w0,w2,w13],[w84,w0,w76,w2,w74,w13],[w84,w1,w2,w74,w13,w81],[w38,w0,w76,w2,w74,w13],[w36,w84,w1,w2,w13,w81],[w75,w0,w76,w2,w74,w13],[w75,w76,w2,w74,w13],[w83,w84,w1,w2,w13,w81],[w83,w84,w2,w13,w81],[w84,w1,w402,w2,w13,w81],[w186,w0,w76,w2,w74,w13],[w84,w0,w1,w1107,w2,w13],[w0,w1,w1107,w2,w13],[w1171,w0,w1,w2,w74,w13],[w1171,w0,w1,w2,w13],[w1126,w0,w76,w1,w2,w13],[w1126,w0,w1,w2,w13,w81],[w1126,w0,w1,w2,w13],[w75,w84,w1,w2,w74,w13],[w75,w84,w1,w2,w13],[w83,w0,w76,w1,w2,w13],[w83,w0,w76,w2,w13,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_144 : LevelN true s2_T 5 s2_d_5_144 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 250 [1024235294768636399,17530861810849279812,1292309969223098654,2445206347765969883,17699743507064746787,11682039342822398254,17251498101523488503,3383999453725108769,2445293665757062937,17343959198242633450,1814665984480490014,12834963608348794622,2231447986443001589,4229477057838381234,18208650309786334054,17741430631117468190,2232423321968816670,8255924685891402674,2233136836277707247,17987973938632654514,2967578383489152814,11682046033322250606,13412264381318624874,1292353949688144367,11682040725182213973,5780703229899829072,2233549221906689781,18226101770958861762,1053640106532806942,55766102720836110,2232141846927909359,17243401307129203952,7435161175323579282,32069534121788983,2162353644850803439,8084067176102771697,221221642032129031,3039813693893906927,17265712382677806914,17447491319523945505,17457985354285332782,6284246945965457950,17236281754275409728,801343412194188321,4120494664702947097,2163168207976730116,24821459028209665,17971366854647803654,7931383228125932621,17861591622960263663,3028187934605854]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_145 : List (List Nat) := [[w83,w0,w76,w2,w13],[w38,w0,w76,w1,w2,w81],[w36,w84,w0,w2,w74,w13],[w186,w84,w0,w1,w2,w13],[w84,w0,w76,w1,w2,w13],[w38,w0,w1106,w1,w2,w13],[w84,w0,w1110,w1,w2,w13],[w0,w1110,w1,w2,w13],[w38,w0,w1210,w1,w2,w13],[w1153,w0,w1,w2,w13],[w84,w0,w187,w1,w2,w13],[w38,w0,w76,w1,w198,w13],[w84,w0,w1,w2,w13,w55],[w84,w0,w1,w2,w55],[w38,w0,w76,w1,w199,w13],[w84,w0,w1,w2,w37],[w84,w0,w1,w2,w74,w13],[w38,w200,w0,w76,w1,w2],[w38,w200,w76,w1,w2,w13],[w36,w0,w1127,w1,w2,w13],[w84,w0,w1127,w1,w2,w13],[w0,w1127,w1,w2,w13],[w36,w1291,w0,w1,w2,w13],[w1155,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_145 : LevelN true s2_T 5 s2_d_5_145 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 240 [12638951663560565231,5698762096998739754,1236485620967218936,163046712247974367,17924923487357247983,1292293476549975245,13339367444890710174,3383539235088670536,17582196965057166137,13271821233192841502,2445208445092945679,1310863004082040681,17813443299968479437,10587766963085300254,17641196734005572323,589743167088060206,6971697495555232046,6998302204985634864,12939667471884365557,17331559934986890992,3688156003468665118,3539534699637845749,7924753280063188723,17823047154072219636,10587956689240489885,4120494738523746068,819970687223395084,18430751639623884656,13271816075348828446,8585871125084311154,12046830004780265234,17284677860307627777,15140809423757206162,18001484744375595128,17226568131197356334,2054468063158289169,10529119069285174768,1278215179653885688,17816349269399012079,2830845454413582878,1292309423774769647,1184991061262659443,4764531519603536448,18375574286]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_146 : List (List Nat) := [[w84,w0,w267,w1,w2,w13],[w36,w84,w0,w1,w2,w150],[w84,w0,w1,w2,w13,w150],[w84,w0,w1,w2,w150],[w36,w84,w0,w1,w393,w2],[w39,w0,w76,w1,w13],[w84,w0,w1,w2,w508,w13],[w84,w1,w2,w508,w13],[w84,w0,w1,w2,w259,w13],[w257,w0,w76,w1,w2,w13],[w84,w0,w1,w18,w2,w22],[w906,w0,w76,w1,w2,w13],[w906,w0,w1,w2,w13,w22],[w906,w0,w1,w2,w13],[w170,w0,w76,w1,w2,w13],[w84,w0,w414,w1,w2,w13],[w170,w84,w0,w1,w2,w13],[w14,w84,w0,w1,w2,w22],[w14,w0,w907,w1,w2,w13],[w84,w0,w907,w1,w2,w13],[w0,w907,w1,w2,w13],[w84,w0,w258,w1,w2,w13],[w84,w0,w1,w358,w2,w13],[w208,w0,w76,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_146 : LevelN true s2_T 5 s2_d_5_146 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 231 [6354294717839168735,5273417870878904875,18329966027534692728,3688161342113273902,5985828375396027994,17285240808359927537,3611592118267511938,17263584827816554231,17804217167842026642,17357751852421187789,17235894872847914557,3383089462622019089,1292378625125857216,146194294376689609,3996953667011292919,3382492640771764083,3382419455509332840,2229377550087621961,16293728145044864913,10165169051323544675,4689375449337652022,3547813145029854817,7150642943964870244,17735775593088282420,291360617417142173,21992359703555828,3382635213210068703,17483289248863745128,17236743858297184798,2306097290654217489,4996907815460855584,533570174907773969,17555346861549827586,7945176573780727854,2229299985456762994,2369720260680942748,14839562059853472495,40]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_147 : List (List Nat) := [[w14,w88,w84,w0,w1,w2],[w84,w0,w1,w296,w2,w13],[w84,w0,w702,w1,w2,w13],[w84,w0,w207,w1,w2,w13],[w84,w207,w1,w2,w13],[w83,w0,w117,w1,w2,w13],[w83,w0,w1,w2,w13,w81],[w0,w1,w2,w909,w13,w81],[w1150,w0,w1,w2,w74,w13],[w536,w0,w1,w2,w13,w81],[w75,w0,w1,w2,w647,w13],[w75,w1,w2,w647,w13],[w83,w0,w117,w2,w13,w81],[w83,w0,w117,w2,w13],[w75,w1,w2,w74,w13,w81],[w38,w75,w1,w2,w74,w13],[w36,w0,w117,w2,w13,w81],[w38,w0,w117,w1,w2,w81],[w36,w75,w0,w2,w74,w13],[w36,w75,w0,w1,w2,w13],[w38,w0,w117,w1,w2,w13],[w75,w0,w1,w2,w185,w13],[w75,w0,w1,w2,w13,w793],[w186,w75,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_147 : LevelN true s2_T 5 s2_d_5_147 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 189 [3383787849340821999,17222053494575424152,17239820686579930514,7643153735596920434,8710558675527893743,7357055431283502862,2494468555079288610,16293741320238933791,2507979354682826490,17221896018648031073,17447345191270932001,17159259182637500462,3385397603202576115,15389625781712778329,17446647259934430737,6588522090357518100,7579267842184455202,7418951611552706291,17269371557066495061,473704171417058337,10587872709746369007,1536910409706106757,17424182794169491186,1215727736423313950,3383888106958757616,7579261476290886249,6855022920945562651,17298611075117389296,16280264615075644190,10587756082319257797,1698682825281062390,2363864164854669040,17325402669185340143,17222050269055052078,5917431531234609042,11466709666293022764,4263636816]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_148 : List (List Nat) := [[w576,w0,w117,w1,w2,w13],[w75,w0,w1,w2,w13,w535],[w0,w1,w2,w909,w13],[w1150,w0,w1,w2,w13],[w536,w0,w117,w1,w2,w13],[w536,w0,w1,w2,w13],[w75,w0,w1,w2,w13,w81],[w75,w1,w2,w13,w81],[w38,w75,w1,w2,w13],[w36,w0,w117,w1,w2,w13],[w36,w0,w117,w2,w13],[w75,w0,w1,w2,w74,w13],[w75,w0,w1,w18,w2,w13],[w75,w0,w1,w2,w13,w22],[w14,w75,w0,w1,w2,w13],[w14,w0,w117,w1,w2,w13],[w83,w0,w2,w13,w81],[w1171,w75,w1,w2,w74,w13],[w75,w1,w2,w74,w13,w535],[w1150,w75,w1,w2,w74,w13],[w536,w0,w117,w2,w13,w81],[w38,w0,w117,w2,w81],[w36,w75,w2,w74,w13],[w36,w75,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_148 : LevelN true s2_T 5 s2_d_5_148 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 302 [17593445186866221807,17325894088214021678,224896320773121822,5053089041730153983,5049117541712414278,1215995433318952692,3400226403608035392,286091958951413001,2183534637055815412,3058488693291614752,5976060168087351620,2233355707778086073,16154956767790304060,17224178332074062319,7391233372752648338,2229840770937991663,7643487047694350355,518440820894073327,17295511868104704286,513143258318902046,17259607897220708110,7376320971423062162,17222382830413344546,3598129819973634194,4769856669669586210,1325775259173491439,2229850464996372208,3598102329006440343,13823287772136271986,6947294154194880008,2232135181175172848,3598094786505935363,1377808124475469746,11038023655005072371,17268284803400025143,10817350115978598145,17231583828365944101,3386504811257375122,17679213430095934521,3598098140292182558,1869590819223236371,2233488680145788662,9160866615757069794,17288793332965895970,2370342464003187505,2481239230661616111,17226790917361578479,17299789751605354273,17226655731380453683,10587700435428008753,2044105302559878970,7225603598]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_149 : List (List Nat) := [[w38,w0,w117,w2,w13],[w75,w1,w18,w2,w74,w13],[w14,w75,w1,w2,w74,w13],[w75,w1,w2,w185,w74,w13],[w75,w1,w2,w185,w13],[w75,w1,w2,w13,w793],[w186,w75,w1,w2,w74,w13],[w186,w75,w1,w2,w13],[w576,w0,w117,w2,w13],[w503,w75,w1,w2,w13],[w504,w0,w117,w2,w13],[w1171,w75,w1,w2,w13],[w75,w1,w2,w13,w535],[w1150,w75,w1,w2,w13],[w536,w0,w117,w2,w13],[w75,w1,w2,w74,w13],[w75,w1,w18,w2,w13],[w75,w1,w2,w13,w22],[w14,w75,w1,w2,w13],[w14,w0,w117,w2,w13],[w0,w1,w402,w2,w13,w648],[w186,w0,w1,w2,w647,w13],[w0,w1,w691,w2,w13,w81],[w685,w0,w1,w2,w74,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_149 : LevelN true s2_T 5 s2_d_5_149 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 356 [5019282603509227253,6154893397469622101,2675853492299141871,16371129262110864722,17250742818484761071,7613668305011672113,2230745398561550070,3382431064805937475,18273688572217193065,8583567539726238238,7029951270023962386,12190947162408816910,17226521755262074398,2530729709259527217,14055061962960639,8209799723706425839,3598113829929717543,17273875156996058899,13343867601111087506,5911980491707457265,1216065517373645551,2229297989855960560,4836566972413966403,17352915881856016122,4823292816232930989,13343875120673973463,5384386479586735176,5989494286523440629,3382204776668274176,9434766342913719368,2680186038539710491,16974892738776330464,1364568228424544751,3384869837485367189,2289481275785805753,3598205892435456495,17771540509382274933,9885102195989757982,3598095268080214022,16158948383144406977,17231447678090682096,17758237817448671378,17705112413180915524,10587915659416946990,3386683688733568777,14496792759860416149,3385239273594887925,17227990504684065881,2229300795528008753,17366407749993168995,14496796186926634542,17423462614076239609,2752244085878149837,3598154215384310159,18199871853317322278,18301310772903813615,1613167134885670739,3905165565808801302,17255033924985876966,10587700112164680705,12391205151836335933,3598241076814254831,16112352172185874421,7089544287303433772,6742714522934648566,5148158994574552820,17244746069225168725,3383695988514707201,17859357466360217586,1954279814633937198,7071619388903337723,423143897165731106,280]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_150 : List (List Nat) := [[w0,w1,w2,w1005,w13,w81],[w0,w1,w716,w2,w13,w81],[w645,w83,w0,w1,w2,w13],[w645,w83,w0,w2,w13],[w645,w0,w1,w402,w2,w13],[w645,w666,w0,w1,w2,w13],[w1161,w0,w1,w2,w13,w81],[w0,w1,w2,w692,w13,w81],[w1162,w0,w1,w2,w74,w13],[w0,w1044,w1,w2,w74,w13],[w38,w83,w0,w1,w2,w81],[w36,w401,w0,w2,w74,w13],[w36,w401,w0,w1,w2,w13],[w83,w0,w2,w74,w13,w81],[w38,w401,w1,w2,w74,w13],[w36,w83,w0,w2,w13,w81],[w83,w0,w1,w402,w2,w13],[w83,w0,w1,w2,w13,w815],[w576,w83,w0,w1,w2,w13],[w186,w401,w0,w1,w2,w13],[w38,w83,w0,w1,w2,w13],[w1161,w0,w1,w2,w13],[w83,w0,w1,w2,w692,w13],[w0,w1,w2,w692,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_150 : LevelN true s2_T 5 s2_d_5_150 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 205 [2531839042677621231,2591313539570462562,11394651380496933474,1018642680436170482,17667448847773086191,3052874724589746478,10587758502271095535,17854572360031466954,6769870315219055134,5881752747831848848,9687787143204704751,17227006492751569391,513112766516539169,8295339256632512768,2734281950362726162,17288636100311649807,877622547304152466,17233044997870657266,17234874380817950513,17663186539344158241,4586689648639177502,1671380000526429968,17397003966172241651,16073958892991117614,3274995404581564988,119115535944380193,6550818750673854194,1517874281460478447,2229707459432488689,1013347300021305987,1238965947681493267,1890138497257173267,18077246808592495087,7008274338287722594,8530091674247894495,298073895407]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_151 : List (List Nat) := [[w1162,w0,w1,w2,w13],[w83,w0,w693,w1,w2,w13],[w0,w1044,w1,w2,w13],[w83,w0,w2,w74,w13],[w38,w401,w0,w1,w2,w13],[w38,w401,w1,w2,w13],[w36,w83,w0,w2,w13],[w83,w0,w1,w18,w2,w13],[w83,w0,w1,w2,w13,w22],[w14,w83,w0,w1,w2,w13],[w14,w401,w0,w1,w2,w13],[w1161,w83,w0,w2,w13,w81],[w83,w0,w2,w692,w13,w81],[w1162,w401,w1,w2,w74,w13],[w83,w0,w693,w2,w13,w81],[w38,w83,w0,w2,w81],[w36,w401,w2,w74,w13],[w36,w401,w1,w2,w13],[w83,w0,w18,w2,w13,w81],[w14,w401,w1,w2,w74,w13],[w83,w0,w402,w2,w13,w81],[w83,w0,w402,w2,w13],[w83,w0,w2,w13,w815],[w576,w83,w0,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_151 : LevelN true s2_T 5 s2_d_5_151 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 307 [7056931850981151202,2229587640073740889,2443569995559401091,8871800033073410543,4559632321131718412,17255330726218524164,16072803985175705649,10462406278857552149,9448254753637077522,10426377948359496984,2230107080349422319,17226686350341634691,7891185053636460434,3386569613815812847,1015405778480069625,10601176795906577887,3598113667395411730,7922079552500789049,18005236345977389384,16134372100036292373,17368746522870372984,17222136031012131261,3598331236756719921,10229269677497980313,17558956655207445175,2230757769796054818,17974744575947700099,7579267842184999710,2231544812284354291,10587719213025023859,17431515456227701125,1292292751768547870,12403457780145581950,16511780230493975023,17225748446082584352,17226576373893696049,17445311009431576353,16190984979085928734,1288208644309184273,3310429000415879919,8209925772419326220,8805081895133179719,13343873644820013807,1198835951256284912,2231465578542346735,17479382742354295955,17278378756001921566,2230789271208462897,3598140407868118907,12219091887598150260,18060312957628052050,17234047752370078494,5849247572529]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_152 : List (List Nat) := [[w186,w401,w1,w2,w74,w13],[w186,w401,w1,w2,w13],[w38,w83,w0,w2,w13],[w532,w401,w1,w2,w13],[w1161,w83,w0,w2,w13],[w83,w0,w2,w692,w13],[w1162,w401,w1,w2,w13],[w83,w0,w693,w2,w13],[w593,w83,w0,w2,w13],[w83,w0,w18,w2,w13],[w83,w0,w2,w13,w22],[w14,w83,w0,w2,w13],[w14,w401,w1,w2,w13],[w38,w0,w1,w2,w74,w81],[w36,w0,w2,w74,w13,w81],[w0,w1,w402,w2,w74,w13],[w0,w1,w2,w1148,w74,w13],[w0,w1,w2,w1148,w13],[w139,w0,w1,w2,w13,w81],[w38,w0,w1,w198,w74,w13],[w0,w1,w2,w55,w81],[w38,w0,w1,w199,w74,w13],[w0,w1,w199,w2,w74,w13],[w0,w1,w199,w74,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_152 : LevelN true s2_T 5 s2_d_5_152 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 377 [3598116831998087919,16293730127822590234,17629656237207772973,17226664063592218717,6638851179284519217,17347286760376906223,14569689418849711381,17287685023622377967,5919139200621541937,12821503008789115375,12800056021887348561,17280772393161302767,17375454568944689570,1338447539541746685,1246144625825678815,2229643769340834287,2229663560547308979,16099016198223427251,3207441404300031482,17848643768953893359,10601185120590441006,17702297664245407472,17374371279913333534,3386558687344011822,2229914665811846281,423297897506677883,17396052888596455161,18353046934064212526,17225197579583599390,8814370683656244753,17528606738737651473,16072816187145306910,4337510776065358988,17247715575779308015,17662584230046166065,16075813407564481310,17420801832810116601,2592348785035159437,8281912791575310831,6159290343606054737,3598226233400468207,1278447608807773628,17257703598223978833,2229935871185885778,1217510880377199555,11754098524737516015,5824032826959263019,12535126958190298591,16516707471643045775,18246948458534739696,11740621685491168173,7379062157414100963,10030060773331138271,11537928937160847855,2033989817599205115,6715412349075788320,17380509367112244977,10587908993623242286,2725556222180847390,11740638134393773808,17223070023092924180,7579263904018059922,7868332884943576823,968818178414559843,4242329490806616559,9448253108412941830,6144408744845398029,17287122073730359028,379857032344669489,780001179243507462,10587893669194904047,189202842608661439,14186287363648332271,17234874383190912773,17250091620976873362,7129011143664694434,75]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_153 : List (List Nat) := [[w38,w0,w1,w2,w1181,w13],[w0,w1,w2,w1181,w13],[w38,w0,w1,w2,w1108,w13],[w0,w1,w2,w1111,w13,w81],[w0,w1,w2,w1111,w13],[w0,w1,w2,w74,w13,w81],[w38,w200,w0,w1,w2,w74],[w38,w200,w1,w2,w74,w13],[w38,w1277,w0,w1,w2,w81],[w38,w36,w0,w2,w74,w13],[w38,w0,w1,w2,w185,w13],[w268,w0,w1,w2,w74,w13],[w36,w0,w1,w2,w150,w81],[w0,w1,w2,w150,w81],[w36,w0,w1,w393,w2,w81],[w39,w0,w1,w2,w74,w13],[w39,w0,w1,w74,w13],[w36,w0,w1,w2,w13,w1211],[w0,w1,w2,w1183,w13],[w36,w0,w1,w1174,w2,w13],[w1147,w0,w1,w2,w74,w13],[w1147,w0,w1,w2,w13],[w38,w36,w0,w1,w2,w81],[w36,w200,w0,w2,w74,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_153 : LevelN true s2_T 5 s2_d_5_153 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 223 [16068974514101493494,9156383685844471748,16069387819563752977,16069315375411798767,8295341793817530308,1068231569965068024,18362054154376901122,11740690521754461998,7193647678141579956,6443277739509346066,8209823660892893679,9434779728346018182,8811907252627894255,17456020539875144175,17236580821292208926,16088107343705791793,18300710233869055845,17290624017116872750,12912646209844355633,5902128868366036725,6180434411900851025,11740621832610467921,18331390946990747429,211456947465298718,5017835948490048636,3598375148503249391,5661850654824395362,17234376335653049071,9434783533908864561,17226834664536162172,3382292867570579377,2711993759615102778,2229927619163197503,17751552514948263939,3234462985787278110,7466748155819856192,3598223339484979951,17264867957657431885,2229863380727850402,3550179]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_154 : List (List Nat) := [[w186,w200,w0,w1,w2,w13],[w0,w187,w1,w2,w74,w13],[w139,w0,w1,w2,w74,w13],[w0,w1,w2,w198,w13,w81],[w0,w1,w2,w74,w55],[w0,w1,w199,w2,w13,w81],[w0,w1,w199,w13,w81],[w38,w200,w1,w2,w81],[w38,w0,w1,w18,w2,w81],[w38,w88,w0,w1,w2,w81],[w38,w0,w1,w402,w2,w13],[w38,w666,w0,w1,w2,w13],[w38,w0,w1,w777,w2,w81],[w38,w0,w794,w1,w2,w81],[w38,w0,w1,w2,w198,w81],[w38,w0,w1,w198,w81],[w38,w0,w1,w199,w2,w81],[w38,w0,w1,w199,w81],[w38,w0,w1,w402,w2,w81],[w38,w666,w0,w1,w2,w81],[w0,w267,w1,w2,w74,w13],[w268,w0,w1,w2,w13,w81],[w0,w1,w2,w56,w13,w81],[w0,w1,w2,w74,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_154 : LevelN true s2_T 5 s2_d_5_154 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 205 [17248278526064272111,1864228837679672881,17314636251235688484,11754102184470112558,7305105910062587644,7141547246797004530,17756342163912798703,7234049438265436462,17772790653015977183,17256266479119915566,17241876069807745585,364327777560941986,17469496993605758709,17245842711770134830,11740707907781863473,5931257589256115157,4603557269370626677,2231205561187840495,3598147953907142195,17250480332624364303,11740620801818289570,3382450057220387862,220483413993259370,11740602993880264933,661836177475567622,3683652068883509477,2450686010116480756,3977223070508053024,3598123845672364767,2057571233069920042,2319898847531175970,2294917098133200625,5849878915507593967,5850384762147106580,1]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_155 : List (List Nat) := [[w39,w0,w1,w2,w13,w81],[w39,w0,w1,w13,w81],[w36,w0,w1,w2,w185,w13],[w186,w36,w0,w1,w2,w13],[w36,w0,w267,w2,w74,w13],[w36,w643,w0,w2,w74,w13],[w36,w0,w2,w74,w13,w150],[w36,w0,w2,w74,w150],[w36,w0,w393,w2,w74,w13],[w36,w0,w393,w2,w74],[w36,w0,w2,w185,w74,w13],[w186,w36,w0,w2,w74,w13],[w0,w1,w2,w508,w74,w13],[w257,w0,w1,w2,w74,w13],[w257,w0,w1,w2,w13,w81],[w14,w0,w1,w18,w74,w13],[w14,w0,w1,w2,w74,w13],[w940,w0,w1,w18,w2,w13],[w940,w0,w1,w2,w74,w13],[w940,w0,w1,w2,w13],[w0,w1,w18,w2,w81,w22],[w186,w0,w1,w18,w2,w13],[w172,w0,w1,w2,w74,w13],[w170,w0,w1,w2,w13,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_155 : LevelN true s2_T 5 s2_d_5_155 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 182 [13426056853548114434,17447870959695639023,17447994246725659182,2172742849654772014,17449534439228977647,6548051553732096798,7651321218835869999,2230708220238696819,7651317452196751859,1274292124126474070,1374009803492540691,17394769758538837751,1374073910778620462,17229138228455612151,2679387147641975345,18357216348112346912,8094537666359919087,16112808469764108144,2752243747619010685,10319843443939750383,7153535012673969649,460328349633556975,17660376936105459746,16083364385240970014,14496795196955490620,7164931371591474942,17224696474660525667,17273172568778809506,102961]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_156 : List (List Nat) := [[w172,w0,w1,w2,w13,w81],[w172,w1,w2,w13,w81],[w170,w0,w2,w74,w13],[w0,w1,w402,w2,w13,w22],[w0,w1,w402,w13,w22],[w186,w0,w1,w2,w22],[w0,w258,w1,w2,w74,w13],[w285,w0,w1,w2,w74,w13],[w208,w0,w1,w2,w13,w81],[w0,w1,w18,w2,w74,w13],[w14,w0,w1,w2,w1098,w13],[w0,w1,w941,w2,w13,w81],[w0,w1,w941,w2,w13],[w14,w88,w0,w1,w2,w81],[w14,w0,w1,w2,w185,w13],[w0,w296,w2,w74,w13],[w285,w0,w1,w2,w13,w81],[w285,w1,w2,w13,w81],[w0,w207,w1,w2,w74,w13],[w208,w0,w1,w2,w74,w13],[w14,w0,w1,w402,w13],[w14,w666,w0,w1,w2,w13],[w14,w666,w0,w1,w13],[w0,w1,w2,w1292,w13,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_156 : LevelN true s2_T 5 s2_d_5_156 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 241 [17225585704957193968,3383829098138164273,28804033132058009,11543270178399793377,1015105835598290673,17231450243244158773,17248058897834772498,5851115138684516706,16072890868962156422,18112034227789690651,2370761401540170013,387488715534769904,17569420623466133255,2231375096741616349,7293041286819280507,6942478179058134775,1670548750661066837,220510695614138232,17793495556763427621,8315388544813422894,7035448458176557334,1663624185383084337,17715242220115914497,1035663189188002590,229915710918832623,1319627186329820912,11740604377863295074,7797194576991757136,7412352202153402101,2497490026878661987,2271786664440589414,3234181503505329959,18]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_157 : List (List Nat) := [[w1175,w0,w1,w2,w74,w13],[w186,w0,w1,w2,w185,w13],[w186,w0,w1,w2,w74,w13],[w0,w1,w402,w2,w13,w815],[w0,w1,w402,w13,w815],[w0,w1,w402,w2,w508,w13],[w0,w1,w402,w2,w13,w81],[w0,w1,w402,w2,w1292,w13],[w0,w1,w2,w1292,w13],[w1175,w0,w1,w2,w185,w13],[w1175,w0,w1,w2,w13],[w202,w0,w1,w2,w74,w13],[w202,w1,w2,w74,w13],[w333,w0,w1,w2,w13,w81],[w333,w0,w2,w13,w81],[w0,w1165,w1,w2,w74,w13],[w1293,w0,w1,w2,w74,w13],[w576,w666,w0,w1,w2,w13],[w576,w666,w0,w1,w13],[w186,w0,w1165,w1,w2,w13],[w0,w1165,w1,w2,w13],[w186,w1293,w0,w1,w2,w13],[w1293,w0,w1,w2,w13],[w186,w0,w1,w358,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_157 : LevelN true s2_T 5 s2_d_5_157 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 215 [33547131099000310,1455207422719635951,17237425246465831407,17749779422420897857,2532561907146455598,16299071359419359746,4069616864880161318,1373055904472830017,3598261353343948610,27026000341041885,1161946778965152499,3382235966334381808,17227990504684066793,224885458571722817,224883307830121001,2229812133839892265,17487532256273770756,17374936093613798829,17301267289353488158,8804244226678909230,17277957643540508410,17304295564776732578,4975964641088430878,2675180108174795282,711884245464708354,361139010430566686,3779154002]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_158 : List (List Nat) := [[w0,w192,w1,w2,w74,w13],[w0,w214,w2,w13,w81],[w193,w0,w1,w2,w74,w13],[w193,w1,w2,w74,w13],[w38,w0,w1,w2,w141,w13],[w38,w0,w1,w141,w13],[w38,w0,w1,w143,w2,w13],[w38,w0,w1,w143,w13],[w504,w0,w1,w777,w2,w13],[w504,w0,w777,w2,w13],[w504,w0,w1,w2,w198,w13],[w504,w0,w1,w198,w13],[w504,w0,w1,w199,w2,w13],[w504,w0,w1,w199,w13],[w139,w0,w187,w1,w2,w13],[w826,w0,w1,w777,w2,w13],[w38,w0,w1,w777,w198,w13],[w0,w187,w1,w2,w13,w55],[w0,w187,w1,w2,w55],[w646,w0,w1,w777,w2,w13],[w38,w0,w1,w777,w199,w13],[w0,w187,w1,w2,w37,w13],[w0,w187,w1,w2,w37],[w38,w200,w0,w1,w777,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_158 : LevelN true s2_T 5 s2_d_5_158 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 237 [2675720928726364655,2708386252915404574,6519575028090335762,1197556106138878210,6996326209515618779,6922054750400766433,17225708949111840496,17221818808189061282,433768353902838081,3382449818550005507,3528029481199731338,11740691677932876544,16152339211090063160,1010365625690369776,2229388004017127429,11812361328035558932,17276162140531011312,1449865862064427329,725606413329624846,18380349998944677646,5827852660040016926,9957160963602965518,17295212484867075837,2602794055255222062,694380442031353635,17250508691543691759,3980606105329820225,3471983298578694559,17337221346673958643,11110090164792153902,17294954168337247988,7651328138025985838,6922577025685384992,5166264218451898226,15150653927154738718,11381904737157324532,5345481674919470770,17248560002459381492,12223595919218569793]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_159 : List (List Nat) := [[w38,w200,w1,w777,w2,w13],[w38,w0,w1294,w1,w2,w13],[w38,w1295,w0,w1,w2,w13],[w38,w1152,w0,w1,w2,w13],[w38,w0,w187,w1,w2,w13],[w0,w1194,w187,w1,w2,w13],[w0,w1194,w1,w2,w13],[w1196,w0,w187,w1,w2,w13],[w1196,w0,w1,w2,w13],[w1152,w0,w1,w2,w13],[w36,w0,w187,w1,w2,w13],[w0,w187,w1,w18,w2,w13],[w0,w187,w1,w2,w13,w22],[w14,w0,w187,w1,w2,w13],[w14,w0,w1,w777,w2,w13],[w38,w0,w1,w2,w194,w13],[w38,w0,w1,w194,w13],[w38,w0,w1,w195,w2,w13],[w38,w0,w1,w195,w13],[w593,w0,w794,w1,w2,w13],[w593,w0,w794,w2,w13],[w593,w0,w1,w2,w198,w13],[w593,w0,w1,w198,w13],[w593,w0,w1,w199,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_159 : LevelN true s2_T 5 s2_d_5_159 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 223 [3382266692125696751,589759938934607719,7611909533086064368,4751139354233253365,17243278003918558034,2230726793976816449,16285581605998622049,8224529513767049024,2315469516702958063,2967649393009759234,573383429190721566,119959957292513042,17254207095871500066,3384793902460648098,10043923456215614723,3755705385004310262,4568109050811589131,4751150972112581103,435257801949975314,17298572667118633455,2229285180119099950,3485875035939470900,17222061856093642480,220399587993635490,9957165266725580592,1012371135002193651,5827755374649451247,2229356715220931840,7435144882792824340,5765242968617381642,3084386186392536799,220170739279544815]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_160 : List (List Nat) := [[w593,w0,w1,w199,w13],[w826,w0,w794,w1,w2,w13],[w38,w0,w794,w1,w198,w13],[w139,w0,w1,w2,w13,w55],[w139,w0,w1,w2,w55],[w646,w0,w794,w1,w2,w13],[w38,w0,w794,w1,w199,w13],[w139,w0,w1,w2,w37,w13],[w139,w0,w1,w2,w37],[w38,w200,w0,w794,w1,w2],[w38,w200,w794,w1,w2,w13],[w38,w0,w1,w2,w1200,w13],[w1182,w1277,w0,w1,w2,w13],[w38,w1199,w0,w1,w2,w13],[w139,w0,w1,w2,w13,w1296],[w0,w1,w2,w1200,w13],[w1182,w0,w1,w2,w13],[w1199,w0,w794,w1,w2,w13],[w1199,w0,w1,w2,w13],[w36,w0,w794,w1,w2,w13],[w36,w139,w0,w1,w2,w13],[w139,w0,w1,w18,w2,w13],[w139,w0,w1,w2,w13,w22],[w14,w139,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_160 : LevelN true s2_T 5 s2_d_5_160 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 220 [17345177385832341248,2163149576091223070,17282126992139022165,8281838954650523650,6151109976818642902,177662319169086191,11472706680578089711,17523557785976561473,7224541463103001118,2230612426351714038,17778574131418035955,7435157554935466542,893734659574673136,17850631711970300399,1027071686882444318,3017212055286026735,6098700127716701803,4908631554442674671,2230953206103678719,17706516552245768532,4751135678807325230,14186057863128944836,17665935715545980671,17226391797019526174,17253303756889740353,7062313578617849153,96392264574452095,16996179338592526,17350732148500370163,16433916661351959086,8209856172571972368,4907976842056757228,17331331235806993904,16069184087922398238,4751085083823311765,3382309473657680053,15366826961044203466,3523294778290167280,13845231]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_161 : List (List Nat) := [[w14,w0,w794,w1,w2,w13],[w38,w285,w1,w2,w13],[w38,w0,w1,w882,w2,w13],[w38,w0,w1281,w1,w2,w13],[w826,w0,w1,w2,w198,w13],[w826,w0,w1,w198,w13],[w38,w0,w1,w199,w198,w13],[w0,w1,w199,w2,w198,w13],[w0,w1,w199,w198,w13],[w38,w200,w0,w1,w2,w198],[w38,w200,w1,w2,w198,w13],[w38,w1277,w0,w1,w2,w55],[w38,w36,w0,w1,w198,w13],[w38,w0,w1092,w1,w2,w13],[w38,w673,w0,w1,w2,w13],[w38,w0,w1,w18,w198,w13],[w38,w88,w0,w1,w198,w13],[w38,w200,w0,w1,w198,w13],[w38,w200,w0,w1,w198],[w38,w200,w1,w198,w13],[w38,w0,w1092,w1,w198,w13],[w38,w0,w1,w198,w1181,w13],[w1182,w1277,w0,w1,w2,w55],[w38,w673,w0,w1,w198,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_161 : LevelN true s2_T 5 s2_d_5_161 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 182 [576560070113505010,1010217118817591024,3385521847910075911,18215423251247599248,7214470839234695214,14568846537568226818,5784383267067260684,7052776868909351407,17511467455672758000,15721775972765593630,3382283786130173680,17664277671140324058,13415935025136065070,6684237880449310456,15721771218505126757,3384413540136398582,3383968956547023322,8377239596217354714,1109045446747365104,17647534288322065135,16177762029396759598,7224318133689982704,12534936562988072415,11740882243998535621,17279646493644615613,3981726497461193218,65916820962340944,5826020677821591310,17246380974371249904,4153144927409094306,12052177226668633941,808729220186849775,11740630941163623151,17331559935479312187,3598097144931275550,18003754098058457048,2229409642080715806,17961515260672144676,270763048985630]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_162 : List (List Nat) := [[w208,w0,w1,w2,w198,w13],[w36,w0,w1,w2,w13,w55],[w38,w0,w1,w2,w55],[w36,w0,w1,w2,w198,w13],[w36,w0,w1,w198,w13],[w671,w0,w1,w2,w13,w55],[w671,w0,w1,w2,w13],[w673,w0,w1,w2,w198,w13],[w673,w0,w1,w2,w13],[w0,w1,w18,w2,w198,w13],[w0,w1,w18,w2,w55],[w0,w1,w2,w55,w22],[w14,w0,w1,w2,w198,w13],[w14,w0,w1,w198,w13],[w671,w0,w1,w2,w55],[w0,w1,w2,w55,w1205],[w1182,w0,w1,w2,w55],[w673,w0,w1,w198,w13],[w36,w0,w1,w2,w55],[w208,w0,w1,w198,w13],[w621,w0,w1,w2,w55],[w0,w1,w2,w55,w793],[w38,w172,w1,w2,w13],[w38,w0,w1,w1285,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_162 : LevelN true s2_T 5 s2_d_5_162 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 403 [2229387791501029120,17227702244153316864,8367392386303593986,6744755018400658717,4751270402273469780,5919283580187780343,4751158325111825135,2900862447518936840,17237600070225540319,6359627207013301922,17255614468474543861,1292326726905315234,17605570259331510166,923569979966960430,17438085044495212608,22639369332493133,17243968714478111967,2333259119637542977,1445721871711592706,2129673697197756753,16084154517813065230,18267760058418788345,16586467170209195566,17726202170547760967,6158599321886022190,4751122972958609638,12322675136790488824,4751123420701550147,17533754032502559529,15992342655140676398,11740707182200817068,2715097066511463935,8281953971665721143,3386503371183747052,7492264855360979467,3383341516547698422,13687891584116191268,6172537261698248514,17358466439421407983,4999192327362716718,2233366634214994415,17603407595218233555,14502135493595863598,16570785852565876566,17475126471815339761,3384899455649098573,6815106169441287956,3382383773037969903,17283493709529150458,805852521442515425,6773255642853138280,3382701257629233062,2230970798355934475,11826159559245779876,5617924077392703220,3383940407445549035,2231151118296433269,347391787370737840,223824216863141646,914282334032954095,1958767734429442543,2230481098727153137,11826158249167485348,17631274843710430971,6133427380784749293,11826160644195863519,11651638411256786797,17246556965029228278,2190265182099740993,6947825997765410917,17239797929726726368,831930716498]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_163 : List (List Nat) := [[w38,w0,w1027,w1,w2,w13],[w646,w0,w1,w199,w2,w13],[w646,w0,w1,w199,w13],[w38,w200,w0,w1,w199,w2],[w38,w200,w1,w199,w2,w13],[w38,w0,w1,w2,w676,w13],[w38,w1297,w0,w1,w2,w13],[w38,w1277,w0,w1,w199,w13],[w38,w36,w0,w1,w199,w13],[w38,w0,w1,w18,w199,w13],[w38,w88,w0,w1,w199,w13],[w38,w200,w0,w1,w199,w13],[w38,w200,w0,w1,w199],[w38,w200,w1,w199,w13],[w38,w0,w1210,w1,w199,w13],[w38,w0,w1,w199,w676,w13],[w38,w1297,w0,w1,w199,w13],[w38,w1152,w0,w1,w199,w13],[w257,w0,w1,w199,w2,w13],[w36,w0,w1,w2,w37,w13],[w0,w1,w199,w2,w676,w13],[w0,w1,w2,w821,w13],[w674,w0,w1,w2,w37,w13],[w674,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_163 : LevelN true s2_T 5 s2_d_5_163 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 216 [12893631267010002960,16154431582214680529,17352847579005267696,3383615523101324318,17305977605088804635,11740773877676104238,536754093356146477,4638727334403001840,3383287640288240367,2602782014297147040,7728721590533418766,5813247662718459632,3670322928824304111,18255955677717655500,12979077061161593646,9417852575752134395,47748418454598383,17292487689056920303,3111701654961196097,5898078295213403997,17295164106227326709,6998295068091889966,17270076346722283275,3598105429654121890,16303574975961297069,3384624646501052144,7728721578966318010,2230779633576133103,1369939071051245748,16069884636952649439,14131998164708981580,3547703111605034742,2495045803562627907,2482013989538113759,17808959423199120932,17526653991795344926,12533975361473755950,6918656087204235123,7056982295014732544,36062813223182222,1806]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_164 : List (List Nat) := [[w38,w0,w1,w2,w37,w13],[w38,w0,w1,w2,w37],[w36,w0,w1,w199,w13],[w14,w0,w1,w2,w37,w13],[w0,w1,w199,w2,w13,w22],[w0,w1,w199,w13,w22],[w14,w0,w1,w199,w13],[w14,w0,w1,w2,w37],[w825,w0,w1,w199,w13],[w257,w0,w1,w199,w13],[w36,w0,w1,w2,w37],[w1153,w0,w1,w2,w37],[w0,w1,w199,w676,w13],[w674,w0,w1,w2,w37],[w1152,w0,w1,w199,w13],[w576,w0,w1,w199,w13],[w38,w82,w0,w1,w2,w13],[w36,w35,w0,w1,w2,w13],[w38,w0,w1,w407,w2,w13],[w38,w268,w0,w1,w2,w13],[w38,w200,w0,w1,w56,w13],[w38,w0,w1,w2,w56,w13],[w38,w0,w1,w56,w13],[w38,w200,w39,w0,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_164 : LevelN true s2_T 5 s2_d_5_164 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 390 [4242183809809687279,11110085673642635006,4751038869262855678,7728721678019000038,4751205531092009455,14131996711495856060,292468126881099837,3384801667780513332,3383178820562668091,18275034691468734864,6573899700513992784,6718014905159786229,17560360943449223219,5417534603280724019,17679710815928192561,17227585751205642270,10178680051800702273,7454782079864876788,3598190641011670518,16174229071931240239,17297152023275974385,17222618518998436654,11393808647263848706,17225709930945708810,4242120692032640178,559817665228506373,11673874553635799838,16437852104912273903,4928860707195997681,17149508571082530551,17254948369056194413,16132612919050325378,14841126877772314540,17249351651822858100,8281966554824272961,6570457701641482236,4751147160663189105,8782564134231271294,5618772831797255920,17679776434541752412,12893579625396762926,9232088489085952869,2231070922672975604,17241878024231935443,17386954810789456290,2231117668976223262,18069601663003328228,11262928311455310878,6341613438724024543,17329820712871141111,2178118100048528414,17958999561103220469,17526421157073009454,3383117268508726302,6570456306549718107,139388448780529406,17808655928747029940,17223776167303895598,2828805302091996993,2230518013986816495,18011054864357849076,17556191281811909422,1169989150879114270,3385593316266155760,2230410472270617675,3333208164004742708,17285012110064152325,15253114141773128882,3832264629594222438,8578218329069563388,3201481722876223967,8367403586997232367,18137155642002173794,5616588266308856622,4751279662485200860,15059473292894283743,7723387436896673503,14839461029591330547,10005]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_165 : List (List Nat) := [[w38,w39,w0,w1,w2,w13],[w38,w39,w0,w1,w13],[w38,w200,w0,w1,w18,w2],[w38,w200,w0,w1,w2,w22],[w38,w14,w200,w0,w1,w2],[w38,w88,w200,w0,w1,w2],[w38,w200,w82,w0,w1,w2],[w38,w82,w0,w1,w2],[w36,w35,w0,w1,w13],[w38,w200,w0,w1,w407,w2],[w38,w200,w268,w0,w1,w2],[w38,w200,w0,w1,w2,w56],[w38,w200,w0,w1,w56],[w38,w200,w39,w0,w1,w2],[w38,w200,w39,w0,w1],[w38,w1277,w36,w0,w1,w13],[w38,w36,w200,w0,w1,w2],[w38,w200,w82,w1,w2,w13],[w38,w82,w1,w2,w13],[w36,w35,w0,w2,w13],[w38,w200,w1,w407,w2,w13],[w38,w200,w268,w1,w2,w13],[w38,w200,w1,w2,w56,w13],[w38,w200,w1,w56,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_165 : LevelN true s2_T 5 s2_d_5_165 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 236 [18191198824693214704,4751144765906733805,18443400404963095535,4374155208698083245,2229952377913745903,2496474064213637172,17590769116971553263,256136468712762878,17834288594968080935,14839933524042438702,18371342806519312356,2229517256782577581,17257093312393640948,3384203340112991154,1175984139681071066,17235365860921594351,883250228708196433,11740615510418579488,1054668516922163419,401580060411358976,17248876661115580174,2229638608446255185,2229811369210747141,368997322138254085,3386431075474808573,2229586513215179643,17515940361114939925,8876300287144721198,17231059279815188214,4751129664782038962,5903977309638025979,17244654537394024273,8367399465164873809,5859727521385553655,5049976582724251426,3383489881654735599,10471413774713553803,17234197354700746482,1521918368472342865,2232224241759362812,17710866158459036868,3384413540212193838,3111688460821681386,18380631530807424349,3460296292950877470,3685385899674300214,3698108332076298014,5904063332740125167,5903993785849933698,17282760312592920482,15155158003791938129,5904186478052291311,18047083625524950945,17833169439321998366,125707550]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_166 : List (List Nat) := [[w38,w200,w39,w1,w2,w13],[w38,w200,w39,w1,w13],[w38,w1277,w36,w0,w2,w13],[w38,w36,w200,w1,w2,w13],[w38,w1112,w0,w1,w2,w13],[w1112,w0,w1,w2,w13],[w38,w1113,w0,w1,w2,w13],[w36,w1113,w0,w1,w2,w13],[w1113,w0,w1,w2,w13],[w1184,w36,w0,w1,w2,w13],[w1184,w0,w1,w2,w13],[w38,w0,w267,w1,w2,w13],[w38,w36,w0,w1,w2,w150],[w38,w0,w1,w2,w150],[w38,w36,w0,w1,w393,w2],[w38,w0,w1,w393,w2,w13],[w38,w0,w1,w393,w2],[w38,w0,w1,w941,w2,w13],[w0,w1,w18,w941,w2,w13],[w38,w0,w1,w2,w508,w13],[w38,w0,w1,w2,w259,w13],[w38,w698,w0,w1,w2,w13],[w38,w88,w0,w1,w18,w2],[w38,w0,w1,w18,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_166 : LevelN true s2_T 5 s2_d_5_166 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 217 [5904186478037676783,18119141228152813489,17861929160958854174,2233136836316570910,16303575517660925618,2451993252119589359,17249254633785000256,3397155529707217473,17264181863666822901,16474993276234972721,2231327040074764783,14244307342196668340,2229340222595931888,1153519727730880821,17222626336193835841,17244902350151492433,17288810925057839953,2932669318853245106,2230753842028351983,220500477078275125,17224665418103525168,2229601619919448129,12533858079519887413,14568846919381939653,6234141802545214770,17389001827284230453,4751038350284109086,4585491005959000952,17358962048588034799,5903969122627184157,18402868006816509779,859612459264961070,8226452742186156527,17244529930632402163,2232090169961598002,3384114472976282048,13974389280078755834,343644693635985504,17262195045267287796,17236968365711417970,33617]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_167 : List (List Nat) := [[w38,w356,w0,w1,w2,w13],[w38,w356,w1,w2,w13],[w38,w0,w414,w1,w2,w13],[w38,w170,w0,w1,w2,w13],[w38,w0,w258,w1,w2,w13],[w38,w258,w1,w2,w13],[w38,w0,w1,w358,w2,w13],[w38,w0,w171,w1,w2,w13],[w38,w14,w88,w0,w1,w2],[w38,w1298,w0,w1,w2,w13],[w14,w940,w0,w1,w2,w13],[w38,w0,w207,w1,w2,w13],[w38,w0,w1,w296,w2,w13],[w38,w0,w702,w1,w2,w13],[w36,w0,w1,w2,w13,w282],[w36,w0,w1,w2,w282],[w36,w0,w1,w297,w2,w13],[w36,w0,w1,w297,w2],[w503,w0,w267,w1,w2,w13],[w503,w267,w1,w2,w13],[w503,w0,w1,w2,w13,w150],[w503,w0,w1,w2,w150],[w503,w0,w1,w393,w2,w13],[w503,w0,w1,w393,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_167 : LevelN true s2_T 5 s2_d_5_167 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 233 [7129145033868452591,18298419813411512105,14568851545768546964,2229885919780861528,3382296808989261300,3385293149512664491,17227694311935511355,139423697620371777,13687516922030972674,17658432578477088544,3842511295521502494,16068933557983359727,12893525362232199759,17295145212596907914,18445106854792637230,7508941984435882798,4616007300918423287,18135396978894173750,1197010748625769502,3382225512151391984,363418214390952523,17231127244746403572,17227694586813428914,1244434890096753330,12893543208940932624,17228262139833814970,1161553971999005362,12751679822987718430,5904213282930090289,17346510006307188500,17307616024313576238,3386050712957945245,6475913809493955259,5454685138383213329,13974488992827126545,9434785151968014680,13487989217828069724,221574779581166359]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_168 : List (List Nat) := [[w268,w0,w1,w407,w2,w13],[w592,w0,w267,w1,w2,w13],[w36,w0,w267,w1,w2,w150],[w0,w267,w1,w2,w13,w150],[w0,w267,w1,w2,w150],[w796,w0,w267,w1,w2,w13],[w36,w0,w267,w1,w393,w2],[w39,w0,w1,w407,w2,w13],[w39,w0,w1,w407,w13],[w36,w0,w1223,w1,w2,w13],[w1225,w36,w0,w1,w2,w13],[w1154,w200,w0,w1,w2,w13],[w0,w1223,w267,w1,w2,w13],[w0,w1223,w1,w2,w13],[w1225,w0,w267,w1,w2,w13],[w1225,w0,w1,w2,w13],[w1154,w0,w1,w2,w13],[w0,w267,w1,w18,w2,w13],[w0,w267,w1,w2,w13,w22],[w14,w0,w267,w1,w2,w13],[w14,w0,w1,w407,w2,w13],[w36,w0,w1,w2,w13,w275],[w36,w0,w1,w2,w275],[w36,w0,w1,w276,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_168 : LevelN true s2_T 5 s2_d_5_168 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 228 [18322084732161945826,2230627819393894446,3406162725560056563,17279101136330379759,5903993840750195473,2229595450899623717,4210618259275202502,17279101136340328943,4995036767702724401,3382510436605975775,1997398074508375496,3636426837083337455,2230157795325260271,7940390623762118485,1653467516700929779,8224440567133773554,1292277855772401422,8209805957336596851,12451873557135159568,17281756457184915283,2230743432093479730,16285581587711457621,2463578139686672128,156030728503828215,3819913836279955490,4346258474324328930,17231670602928944913,3386219969253651793,17497982014756616139,17231390111890798298,5389452993516266833,5863616207928815377,17231360434981514993,17371444865323355314,8165079870317775662,30564626161]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_169 : List (List Nat) := [[w36,w0,w1,w276,w2],[w532,w643,w0,w1,w2,w13],[w532,w643,w1,w2,w13],[w532,w0,w1,w2,w13,w150],[w532,w0,w1,w2,w150],[w532,w0,w1,w393,w2,w13],[w532,w0,w1,w393,w2],[w592,w643,w0,w1,w2,w13],[w36,w643,w0,w1,w2,w150],[w268,w0,w1,w2,w56,w13],[w268,w0,w1,w56,w13],[w796,w643,w0,w1,w2,w13],[w36,w643,w0,w1,w393,w2],[w268,w39,w0,w1,w2,w13],[w268,w39,w0,w1,w13],[w36,w0,w1,w2,w13,w1299],[w36,w1300,w0,w1,w2,w13],[w268,w0,w1,w2,w1229,w13],[w0,w1,w2,w1229,w13],[w1228,w268,w0,w1,w2,w13],[w1228,w0,w1,w2,w13],[w36,w268,w0,w1,w2,w13],[w268,w0,w1,w18,w2,w13],[w268,w0,w1,w2,w13,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_169 : LevelN true s2_T 5 s2_d_5_169 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 236 [12893557375791723041,3522151019709545692,12893749327087448815,1277666595450057196,5876438795432104718,17227881760076541681,17229317379522131233,3545196554651372978,3382532842651214575,17226616582723541963,13487983857708917090,17606012339032757012,5917437200541271598,17710457197591195927,4703839519469589022,2231644798993113583,2445210806962498359,16298236014586980061,17388995136632884730,7286536559349994782,17859920412589094779,3382506545634134062,14204897778398590570,4583308711637742356,17257285725584773615,8223976587649087922,18403149502231898847,2232645354529741614,17375324637031267621,15357819060670154798,4831744436745727777,6975428141480275764,1676484825049072347,5682186973739939429,4346871821440655876,2833308794815268657,5004940578178683375,18011899268353718195,7100100261533]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_170 : List (List Nat) := [[w14,w268,w0,w1,w2,w13],[w14,w643,w0,w1,w2,w13],[w36,w0,w1075,w1,w2,w13],[w36,w1073,w0,w1,w2,w13],[w36,w0,w2,w259,w13],[w592,w0,w1,w2,w13,w150],[w592,w0,w1,w2,w150],[w36,w0,w1,w393,w2,w150],[w39,w0,w1,w2,w56,w13],[w39,w0,w1,w56,w13],[w36,w200,w0,w1,w2,w150],[w36,w606,w0,w1,w2,w13],[w36,w1234,w0,w1,w2,w13],[w36,w0,w1,w2,w150,w22],[w14,w200,w0,w1,w56,w13],[w36,w606,w0,w1,w2,w150],[w36,w0,w1,w2,w150,w1211],[w1184,w36,w0,w1,w2,w150],[w36,w1234,w0,w1,w2,w150],[w170,w0,w1,w2,w13,w150],[w36,w0,w1,w2,w56,w13],[w36,w0,w1,w56,w13],[w606,w0,w1,w2,w13,w150],[w606,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_170 : LevelN true s2_T 5 s2_d_5_170 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 219 [6086423509454036468,9750837492317089935,7804371945955454723,3385146845660582419,18119422696232192614,16226784214613229598,7819074768244629889,17229212100220334831,17936481554375227217,13271817187334155054,2445281028518907437,17227766040664076253,2556247846343065266,2229935058370949615,18313077497742163187,11182146380144674078,1671779802430119679,17256873682472948207,17222454445879801937,14894229760504820817,959863695599935217,17276726190823108386,12695349591770390194,17237730085762182910,10587709639224312865,17248138888091922308,6498408768017125042,17226870140684611313,3827764293700354897,18211201133346680596,16946753869088471854,16353114579116826365,17451153827602699540,16096422722305072882,2231091453561546853,4058288020651964293,13609764076607484655,4931356858616454904,10151066843461734895,3314901299449753944,6651819974002163713,413451379817775616,80]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_171 : List (List Nat) := [[w605,w0,w1,w2,w56,w13],[w605,w0,w1,w2,w13],[w0,w1,w18,w2,w56,w13],[w0,w1,w18,w2,w150],[w14,w0,w1,w2,w56,w13],[w14,w0,w1,w56,w13],[w14,w0,w1,w2,w150],[w606,w0,w1,w2,w150],[w0,w1,w2,w150,w1211],[w1184,w0,w1,w2,w150],[w605,w0,w1,w56,w13],[w0,w1,w2,w150,w793],[w170,w0,w1,w2,w150],[w621,w0,w1,w2,w150],[w36,w0,w990,w1,w2,w13],[w36,w992,w0,w1,w2,w13],[w36,w0,w358,w2,w13],[w796,w0,w1,w393,w2,w13],[w796,w0,w1,w393,w2],[w36,w0,w1,w1236,w2,w13],[w608,w36,w0,w1,w2,w13],[w36,w200,w39,w0,w1,w13],[w36,w0,w1,w393,w2,w22],[w14,w200,w39,w0,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_171 : LevelN true s2_T 5 s2_d_5_171 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 328 [17240890081953242335,2333258849323014225,1446286127335072002,7053178173601692753,5322684791068425713,4577098674795901750,4075158846674497299,17538836862984187662,9142053608280478637,12893677975030673136,18177125091209803759,13259142024251831326,5903995451580053095,3382498190917972825,3383194200568967692,17358295954161101941,5903964665254450974,17890601149735563673,4823200315522045998,18173202030648030141,18067561030051892525,3383712490578670894,4823089516738704908,16758720331231720899,3383139937933021521,17226638963529109594,4751025211180264610,17230313218928498024,12893562218682382673,12917150260474635997,2229557994572816119,17805634166047242629,17728665249562561582,14841226381146952990,17291256236286664635,3382507494553238097,17429301169627271196,2517252441455807933,5903963634462168396,17227131829278007690,7723375474136572657,17525388298954280472,2230184635641996574,1207790693836061605,7061067319520314095,16069442847386069749,17365899989182512589,15793826551577967837,3383098413134913047,9350298657501411307,11656141629418122993,710212983990432495,17270938362668314402,8075498394698615810,384247364632502048,5903988604329808367,15915569329835483915,17270041161700142928,41303392706]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_172 : List (List Nat) := [[w36,w1291,w0,w1,w393,w2],[w36,w0,w1,w393,w1236,w2],[w608,w36,w0,w1,w393,w2],[w1154,w200,w39,w0,w1,w13],[w39,w0,w258,w1,w2,w13],[w39,w0,w1,w607,w2,w13],[w0,w1,w607,w2,w13],[w608,w0,w1,w393,w2,w13],[w608,w0,w1,w2,w13],[w39,w0,w1,w2,w13,w22],[w36,w39,w0,w1,w13],[w39,w0,w1,w18,w13],[w39,w0,w1,w13,w22],[w14,w0,w1,w393,w2,w13],[w14,w0,w1,w393,w2],[w39,w0,w258,w1,w13],[w576,w39,w0,w1,w13],[w1155,w39,w0,w1,w13],[w39,w0,w1,w607,w13],[w1154,w39,w0,w1,w13],[w608,w0,w1,w393,w2],[w825,w39,w0,w1,w13],[w36,w1146,w0,w1,w2,w13],[w1146,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_172 : LevelN true s2_T 5 s2_d_5_172 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 376 [3382630561747342063,18076093149707435864,3382508584672357166,3827761802102370906,17543844843513782001,9592368642167166238,17254973726365392624,7201800209257665873,15114906435712926002,17472843882859196643,3594189358233632045,1829551277101412577,17239677046537417281,14244312501724504514,1107889910909560583,15808179431396093955,3971612801311477232,17447846718386434871,2230191501957126958,4842622198803789445,16389482192863911135,6580303540221047584,17519779833978154802,1041302832440351949,5904200702982627823,17483306848750531211,17495604510615110141,3383112294668637486,14046502382006628982,211406636171850594,17712080332103021499,16079608921695850038,639245223115816953,17504174463649967915,3615648189353276702,2433385193111744994,16078911831355498226,11381479314647021567,5903974895981879179,6850520245269901900,8323533847660605171,6652360968913624819,3384947902793920243,2232669270971380028,2748074247139029523,3383113917424452079,8799997717871014972,2369872944822406367,17527265239691374322,17254200040322663710,17833063886184754257,5903969122627184157,18213998299344727916,859612459264961070,3312745173265175023,17252254361586294653,7517333909906351042,3870033491154366691,17523740479215443699,11382633911897832494,17232862130961069055,12809063719093865602,3751815294998338783,17233735491137680111,1424710135786519889,2230779483275903727,327407009600043285]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_173 : List (List Nat) := [[w36,w0,w1,w2,w508,w13],[w257,w36,w0,w1,w2,w13],[w257,w200,w0,w1,w2,w13],[w257,w200,w1,w2,w13],[w36,w0,w1,w18,w13,w22],[w36,w0,w1,w1042,w2,w13],[w0,w907,w1,w2,w13,w22],[w36,w172,w0,w1,w2,w13],[w36,w356,w0,w1,w2,w13],[w36,w0,w414,w1,w2,w13],[w14,w200,w0,w1,w2,w22],[w36,w0,w258,w1,w2,w13],[w36,w285,w0,w1,w2,w13],[w36,w0,w171,w1,w2,w13],[w36,w0,w171,w2,w13],[w14,w88,w36,w0,w1,w13],[w14,w1301,w0,w1,w2,w13],[w36,w906,w0,w1,w2,w13],[w36,w0,w702,w1,w2,w13],[w36,w0,w207,w1,w2,w13],[w36,w208,w0,w1,w2,w13],[w257,w0,w1,w18,w2,w13],[w0,w1,w362,w18,w2,w13],[w0,w281,w18,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_173 : LevelN true s2_T 5 s2_d_5_173 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 211 [9592384890296475939,1179188764399644414,4014148725669556995,17145285157872534255,2229964471798984604,2796162992565061040,4018708331350606319,17822837220157879159,3386684031740925214,17325970320627157688,18298359833885330797,2543459503299555174,17230405964504400351,6979699069068193106,2612980788975972086,2232049419226784566,5903941167710401685,14046543971231990189,17226482909888835442,6254924179866696450,17236660260738630127,3684158828339029186,3705057246233882417,4151720113692561903,4734724656334829155,4837480613830129249,17806936196705873700,2230445300488937204,5903940034942213333,16117184545351987445,17453048564588161740,2230175937262900510,4517675816824274645,3509644342452362992,17227167416308390367,3967169305429247170,823]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_174 : List (List Nat) := [[w363,w0,w1,w18,w2,w13],[w363,w1,w18,w2,w13],[w825,w0,w1,w2,w508,w13],[w825,w1,w2,w508,w13],[w825,w0,w1,w2,w259,w13],[w257,w0,w816,w1,w2,w13],[w257,w0,w1,w2,w508,w13],[w0,w1,w2,w508,w259,w13],[w257,w0,w1,w2,w259,w13],[w592,w0,w1,w2,w508,w13],[w452,w0,w1,w18,w2,w13],[w461,w0,w1,w18,w2,w13],[w14,w0,w1,w18,w508,w13],[w14,w0,w1,w2,w508,w13],[w14,w0,w1,w18,w259,w13],[w14,w0,w1,w2,w259,w13],[w576,w0,w1,w18,w508,w13],[w0,w1,w18,w2,w508,w22],[w0,w1,w18,w2,w259,w22],[w452,w0,w1,w2,w259,w13],[w452,w0,w1,w2,w13],[w461,w0,w1,w2,w508,w13],[w461,w0,w1,w2,w13],[w0,w1,w18,w2,w508,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_174 : LevelN true s2_T 5 s2_d_5_174 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 204 [3467298850126639136,17510528747235208671,16083531098688292573,5903994207414219389,280563412126330877,16407953676666335027,1670936818675887858,14046469689782354671,3497853311109755685,17309514931982041583,10255240688664526878,2316733530477702898,144889377210511089,13843768549069119983,2721000061412699908,17439821078914581231,10255241119793125150,9158281081369603824,6642511752063808526,16944332004806106869,17231349302479182579,14046471425603389169,8069873800532006021,12808271383699060307,2233474386449407742,6986524457102671845,1234239318468284911,5778224012534420192,2230169323041722480,17726132463944535539,437447444224164562,16080862159351252243,4307904831371]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_175 : List (List Nat) := [[w0,w1,w2,w508,w13,w22],[w0,w435,w1,w18,w2,w13],[w87,w0,w1,w18,w2,w13],[w257,w0,w1,w18,w199,w13],[w257,w983,w0,w1,w2,w13],[w257,w983,w1,w2,w13],[w257,w698,w0,w1,w2,w13],[w257,w592,w0,w1,w2,w13],[w14,w257,w0,w1,w18,w13],[w14,w257,w0,w1,w2,w13],[w14,w257,w0,w1,w13],[w14,w698,w0,w1,w18,w13],[w14,w698,w0,w1,w2,w13],[w257,w0,w1,w18,w2,w22],[w257,w0,w1,w18,w13,w22],[w257,w0,w1,w982,w2,w13],[w0,w435,w1,w2,w13],[w257,w0,w863,w1,w2,w13],[w87,w0,w1,w2,w13],[w257,w0,w1,w2,w13,w22],[w257,w0,w1,w13,w22],[w0,w1075,w1,w18,w2,w13],[w1073,w0,w1,w18,w2,w13],[w0,w258,w1,w18,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_175 : LevelN true s2_T 5 s2_d_5_175 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 238 [2678198558983672303,563846003675820576,17231027193143774706,7917057549612084065,1058838626714001149,17574385980679515955,5715612631494341918,2230240443396534003,17326292598885594613,3383581845460381261,4323999917528776231,17235336131641615839,11951976697092318721,2452736676174569203,5903994175588998896,711419061313593231,18011336330058931957,4620407297934030110,11383117571620675323,760533455107208189,8451761297776566135,9710586811433217863,17258829465769750260,17244827847012375297,17221872656243764981,4398129176138223713,2316095211830395424,5417531289482241571,13867127785845031898,6764196498034929760,6254094636009320199,1137686410890772998,8536449200771064303,441063033027977711,6769267782820048628,17727891031303184258,9250938375554172893,4104220675979370991,17289316718562255666,17452297289650407106,12907890335920157982,92024574]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_176 : List (List Nat) := [[w285,w0,w1,w18,w2,w13],[w0,w207,w1,w18,w2,w13],[w208,w0,w1,w18,w2,w13],[w0,w1,w18,w2,w13,w22],[w0,w1,w18,w2,w22],[w14,w88,w0,w1,w2,w13],[w14,w88,w0,w1,w2],[w14,w0,w1,w18,w22],[w14,w88,w0,w1,w18],[w14,w0,w258,w1,w18,w13],[w0,w258,w1,w18,w13],[w14,w285,w0,w1,w18,w13],[w14,w0,w1,w358,w18,w13],[w14,w0,w171,w1,w18,w13],[w14,w0,w258,w1,w2,w13],[w14,w285,w0,w1,w2,w13],[w14,w0,w1,w358,w2,w13],[w14,w0,w171,w1,w2,w13],[w14,w0,w1,w18,w13],[w14,w0,w1,w2,w22],[w172,w0,w1,w18,w2,w13],[w170,w0,w1,w18,w2,w13],[w465,w0,w1,w18,w2,w13],[w465,w0,w1,w2,w13,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_176 : LevelN true s2_T 5 s2_d_5_176 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 200 [5904006570939719408,12408243665790509262,2229338244027445024,2230193049482430465,17232370797350161893,16098750388385329249,17743063361979824269,4325178534956566046,3922455914180444911,441059809432647454,17225764432218895677,4176278255050399841,10229534160850258399,2231072022341476154,6626236472768789237,15996361327157157365,17237208669570588581,12403739483943406593,2086608047539379423,4493711728788719445,11985225634263606979,6692166916845269825,3978743006839180862,16097615906870067951,3707031124967830461,8363711032634331631,17281963225615626551,3992219325723758689,3630350]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_177 : List (List Nat) := [[w465,w0,w1,w2,w13],[w172,w0,w1,w18,w2,w22],[w170,w0,w1,w18,w13,w22],[w172,w0,w1,w18,w13,w22],[w170,w0,w1,w18,w2,w22],[w170,w0,w1,w18,w2],[w465,w0,w1,w18,w2,w22],[w465,w0,w1,w18,w2],[w465,w0,w1,w2,w22],[w465,w0,w1,w2],[w0,w1,w429,w2,w13,w22],[w450,w0,w1,w2,w13,w22],[w621,w0,w414,w1,w2,w22],[w170,w0,w414,w1,w2,w13],[w170,w0,w1,w2,w13,w22],[w172,w0,w1,w2,w13,w815],[w172,w1,w2,w13,w815],[w172,w0,w414,w1,w2,w13],[w172,w0,w1,w2,w13,w793],[w646,w0,w414,w1,w2,w13],[w170,w172,w0,w1,w2,w13],[w14,w172,w0,w1,w2,w22],[w14,w0,w414,w1,w2,w22],[w14,w0,w414,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_177 : LevelN true s2_T 5 s2_d_5_177 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 238 [3992270874086736416,14064445437601788390,2231858173017665273,17885235575521211362,7651332407222750254,3384407973906034425,2232764930507800049,441061827588603568,17256956077350985470,6945095155098529889,3383136126637269487,7056971365956412284,2231215719051292449,18145811481828913653,18439178329801050765,8948365951694437422,7150552912179951204,3899925893153484661,17662835048613885710,4353906552199902014,3888791138882219790,14046558876693630518,1252545395834417063,17249175728296161126,5243016255185561794,14046640796977382127,14005628398810325880,3703702852803602655,3248818218091869030,13164566427007909366,6656864859739540981,420293756711792672,17269267105017061871,7193707615613828434,7013368355690081009,17252036930898738655,16772230893232132705,17250235862290804470,640882265230303841,17352758519577456370,11254196581000277293,790996319804862195,8061173016860565951,18302579268439437078,5371720097484648630,17240061960666725855,171207106]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_178 : List (List Nat) := [[w14,w172,w0,w1,w2,w13],[w172,w0,w1,w1050,w2,w13],[w0,w1,w429,w2,w13],[w450,w0,w414,w1,w2,w13],[w450,w0,w1,w2,w13],[w172,w0,w1,w2,w13,w22],[w170,w0,w1,w2,w13,w815],[w202,w0,w1,w2,w13,w22],[w202,w1,w2,w13,w22],[w333,w0,w1,w2,w13,w22],[w333,w0,w2,w13,w22],[w0,w1019,w1,w2,w13,w22],[w1028,w0,w1,w2,w13,w22],[w646,w356,w0,w1,w2,w13],[w646,w356,w1,w2,w13],[w646,w170,w0,w1,w2,w13],[w0,w79,w1,w2,w13,w22],[w927,w0,w1,w2,w13,w22],[w170,w0,w1,w2,w150,w22],[w170,w356,w0,w1,w2,w13],[w14,w170,w0,w1,w2,w22],[w14,w356,w0,w1,w2,w22],[w14,w356,w0,w1,w2,w13],[w14,w170,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_178 : LevelN true s2_T 5 s2_d_5_178 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 250 [875421194251280112,17221835399730492275,17997843106569006689,2457401818601546270,2748069807072861984,2368968175875400999,10222960530280177728,460045255004057615,16077048159177289461,7902655301301089181,17337784310776655968,3382309344306486493,14466388097428813980,7844696700594433782,16086965059914425942,16091750156188212907,12384760857426796203,2190264967408775018,471512506627925605,7056930965566153222,17784612603990044642,10101286562948364989,16114705640630447983,1617462898437518934,13687949579390632431,13793874071871680267,18414939602509832225,3384415108841085885,2454337718253081557,2229613124757603055,12534048687350738998,2753430077547934624,18274533005431767791,5976051966490702638,3899819396802933228,894996272035]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_179 : List (List Nat) := [[w14,w170,w0,w1,w2],[w170,w0,w79,w1,w2,w13],[w0,w79,w1,w2,w13],[w170,w927,w0,w1,w2,w13],[w927,w0,w1,w2,w13],[w0,w258,w1,w2,w13,w22],[w285,w0,w1,w2,w13,w22],[w0,w207,w1,w2,w13,w22],[w208,w0,w1,w2,w13,w22],[w14,w88,w0,w1,w22],[w14,w0,w258,w1,w2,w22],[w14,w285,w0,w1,w2,w22],[w14,w0,w1,w358,w2,w22],[w14,w0,w171,w1,w2,w22],[w208,w0,w1,w13,w22],[w14,w0,w1,w882,w2,w13],[w14,w0,w1281,w1,w2,w13],[w826,w0,w258,w1,w2,w13],[w826,w258,w1,w2,w13],[w826,w0,w1,w358,w2,w13],[w826,w0,w171,w1,w2,w13],[w285,w0,w258,w1,w2,w13],[w621,w0,w258,w1,w2,w13],[w0,w258,w1,w358,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_179 : LevelN true s2_T 5 s2_d_5_179 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 231 [17634371053176080863,7056933229020510826,17254242278178942803,16347818606783877217,14208565023734402546,15560352679862605419,1306081660771577377,16079301089347769823,11898212257105837709,3485821368435595256,13688470267150561360,7364984023789203321,8845684235059798511,12875226839298089062,10028150909816286960,17302944882110406134,2233394190638579758,17755224664844949558,17537868190614828574,4874657734577532974,8603655818239057398,3382504788165779339,17248274196387001712,12528998091299717617,3385752745312792317,16093329538610557612,17630518284843414106,3542737799156540333,4751195772921992004,18101689782153240381,17225763538866026014,17227175662982525874,11151738430783720130,6145446392391462708,16121688143282429747,315797277491800251,5052740508765581023,16073987118958632737,10702506961584]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_180 : List (List Nat) := [[w796,w0,w258,w1,w2,w13],[w208,w0,w1,w296,w2,w13],[w14,w78,w0,w1,w2,w13],[w14,w462,w0,w1,w2,w13],[w14,w39,w0,w258,w1,w13],[w14,w88,w0,w258,w1,w2],[w14,w88,w0,w258,w1,w13],[w78,w0,w258,w1,w2,w13],[w78,w0,w1,w2,w13],[w462,w0,w258,w1,w2,w13],[w462,w0,w1,w2,w13],[w14,w0,w1,w296,w2,w13],[w14,w0,w1,w296,w2],[w14,w0,w1,w214,w2,w13],[w14,w0,w214,w2,w13],[w14,w0,w421,w1,w2,w13],[w14,w0,w421,w2,w13],[w576,w285,w0,w1,w2,w13],[w576,w285,w1,w2,w13],[w576,w0,w1,w358,w2,w13],[w576,w0,w171,w1,w2,w13],[w621,w285,w0,w1,w2,w13],[w285,w0,w1,w358,w2,w13],[w796,w285,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_180 : LevelN true s2_T 5 s2_d_5_180 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 236 [2232551622274314019,17303105483499058325,2242493633954833950,16089879185383943948,10327671239424875184,1004686454782934512,14996693490705958023,7798189321848069622,7056955635864461807,10692090290205816180,2598213179534350786,217934338300752367,7129000014336239429,1018985379360863433,3486104979100094959,3382508760498073936,139345519235384764,13253524182617371939,14046661687704314351,2232517539148263307,18211482602951343942,13992395996482953262,17239327168814800377,3382505846409747042,11929193115392491196,6205664703379599923,16988403601583251188,139435551411622115,14712965601539711885,17447962012999636017,16375964293612620846,11313586869921313616,4999540546359742691,9611226082697855727,2229939456440492527,17229860606520997206,16988404123649940162,17236509354515377908,17302931760661697889,14712961308680447518,402261770750009078]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_181 : List (List Nat) := [[w208,w0,w702,w1,w2,w13],[w14,w0,w1,w440,w2,w13],[w14,w411,w0,w1,w2,w13],[w14,w825,w285,w0,w1,w13],[w14,w88,w285,w0,w1,w2],[w14,w88,w285,w0,w1,w13],[w285,w0,w1,w440,w2,w13],[w0,w1,w1218,w2,w13],[w380,w0,w702,w1,w2,w13],[w380,w0,w1,w2,w13],[w14,w0,w702,w1,w2,w13],[w14,w0,w270,w1,w2,w13],[w14,w270,w1,w2,w13],[w14,w271,w0,w1,w2,w13],[w14,w271,w1,w2,w13],[w621,w0,w1,w358,w2,w13],[w621,w0,w358,w2,w13],[w208,w0,w207,w1,w2,w13],[w14,w422,w0,w1,w2,w13],[w14,w412,w0,w1,w2,w13],[w14,w0,w1,w358,w2,w793],[w14,w88,w0,w207,w1,w13],[w14,w88,w0,w207,w1,w2],[w422,w0,w1,w358,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_181 : LevelN true s2_T 5 s2_d_5_181 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 233 [17617170174666755568,17433167346112009262,2633694214238363410,2230278926370545393,14046482520765055067,14690674868075050076,18419151536809238002,17286330427334848364,7358591159862556001,9384921356202024688,5903989129656525376,17448395376066438387,4612281971987683614,16172514430600376815,17307405862966255424,373505117895238317,2464407213728265239,16514404074126664175,17242407339276069945,16514404412350000322,225268920158908249,17610797410080399088,785085333073155118,6224519166686355951,3662604023328301551,14996693938254853390,7358598994084564539,2229531702430805749,4450382398716048486,12528845185964950255,16069084117386256235,645423522275928752,17447066323336285151,16123719264174001198,17258148844728612043,7358594008482799938,16094383128255934202,1234271051649577562,0]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_d_5_182 : List (List Nat) := [[w422,w0,w1,w2,w13],[w431,w0,w207,w1,w2,w13],[w431,w0,w1,w2,w13],[w14,w0,w207,w1,w2,w13],[w14,w0,w990,w1,w2,w13],[w14,w992,w0,w1,w2,w13],[w796,w0,w171,w1,w2,w13],[w796,w0,w171,w2,w13],[w14,w0,w1,w85,w2,w13],[w14,w451,w0,w1,w2,w13],[w14,w0,w171,w1,w2,w55],[w14,w88,w208,w0,w1,w13],[w14,w88,w208,w0,w1,w2],[w208,w0,w1,w434,w2,w13],[w0,w1,w434,w2,w13],[w451,w0,w171,w1,w2,w13],[w451,w0,w1,w2,w13],[w14,w208,w0,w1,w2,w13],[w14,w208,w0,w1,w13],[w14,w465,w0,w1,w2,w13],[w14,w88,w465,w0,w1,w2],[w14,w465,w0,w1,w2],[w14,w465,w0,w1,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5_182 : LevelN true s2_T 5 s2_d_5_182 := levelStep_fast (nl := 5739) (nx := s2_x_4) (decHints s2_P 259 [103670960130887904,17470803186419183344,12821502951826999070,1658753023001760455,17225796815381459234,7056895887744785953,3617327052454240294,15993126916584583202,14046505976048316396,4382036475328524077,3384697214180639471,17244859318974428380,17231348688298888449,18076872546815264177,17305205671257120499,4823318173715809822,7056958652333118561,8627822619087007718,17582197401915384303,73717989471921182,4823093527667667201,7493410338864558000,4903046988006106643,3485856621535052271,12533527237120520272,17236736631406264919,10692090337917103170,4620406772875092463,2231610714058268413,18248619767552212294,17631021027556419102,8618638424886178679,17537921122574759542,3383299953873274398,7056915893786195420,17687621682709262324,3383880496014902814,7056953345901024988,56448862252839]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_d_5 : List (List Nat) := (((((((s2_d_5_0 ++ s2_d_5_1) ++ (s2_d_5_2 ++ (s2_d_5_3 ++ s2_d_5_4))) ++ ((s2_d_5_5 ++ (s2_d_5_6 ++ s2_d_5_7)) ++ (s2_d_5_8 ++ (s2_d_5_9 ++ s2_d_5_10)))) ++ (((s2_d_5_11 ++ s2_d_5_12) ++ (s2_d_5_13 ++ (s2_d_5_14 ++ s2_d_5_15))) ++ ((s2_d_5_16 ++ (s2_d_5_17 ++ s2_d_5_18)) ++ (s2_d_5_19 ++ (s2_d_5_20 ++ s2_d_5_21))))) ++ ((((s2_d_5_22 ++ s2_d_5_23) ++ (s2_d_5_24 ++ (s2_d_5_25 ++ s2_d_5_26))) ++ ((s2_d_5_27 ++ (s2_d_5_28 ++ s2_d_5_29)) ++ (s2_d_5_30 ++ (s2_d_5_31 ++ s2_d_5_32)))) ++ (((s2_d_5_33 ++ (s2_d_5_34 ++ s2_d_5_35)) ++ (s2_d_5_36 ++ (s2_d_5_37 ++ s2_d_5_38))) ++ ((s2_d_5_39 ++ (s2_d_5_40 ++ s2_d_5_41)) ++ (s2_d_5_42 ++ (s2_d_5_43 ++ s2_d_5_44)))))) ++ (((((s2_d_5_45 ++ s2_d_5_46) ++ (s2_d_5_47 ++ (s2_d_5_48 ++ s2_d_5_49))) ++ ((s2_d_5_50 ++ (s2_d_5_51 ++ s2_d_5_52)) ++ (s2_d_5_53 ++ (s2_d_5_54 ++ s2_d_5_55)))) ++ (((s2_d_5_56 ++ (s2_d_5_57 ++ s2_d_5_58)) ++ (s2_d_5_59 ++ (s2_d_5_60 ++ s2_d_5_61))) ++ ((s2_d_5_62 ++ (s2_d_5_63 ++ s2_d_5_64)) ++ (s2_d_5_65 ++ (s2_d_5_66 ++ s2_d_5_67))))) ++ ((((s2_d_5_68 ++ s2_d_5_69) ++ (s2_d_5_70 ++ (s2_d_5_71 ++ s2_d_5_72))) ++ ((s2_d_5_73 ++ (s2_d_5_74 ++ s2_d_5_75)) ++ (s2_d_5_76 ++ (s2_d_5_77 ++ s2_d_5_78)))) ++ (((s2_d_5_79 ++ (s2_d_5_80 ++ s2_d_5_81)) ++ (s2_d_5_82 ++ (s2_d_5_83 ++ s2_d_5_84))) ++ ((s2_d_5_85 ++ (s2_d_5_86 ++ s2_d_5_87)) ++ (s2_d_5_88 ++ (s2_d_5_89 ++ s2_d_5_90))))))) ++ ((((((s2_d_5_91 ++ s2_d_5_92) ++ (s2_d_5_93 ++ (s2_d_5_94 ++ s2_d_5_95))) ++ ((s2_d_5_96 ++ (s2_d_5_97 ++ s2_d_5_98)) ++ (s2_d_5_99 ++ (s2_d_5_100 ++ s2_d_5_101)))) ++ (((s2_d_5_102 ++ (s2_d_5_103 ++ s2_d_5_104)) ++ (s2_d_5_105 ++ (s2_d_5_106 ++ s2_d_5_107))) ++ ((s2_d_5_108 ++ (s2_d_5_109 ++ s2_d_5_110)) ++ (s2_d_5_111 ++ (s2_d_5_112 ++ s2_d_5_113))))) ++ ((((s2_d_5_114 ++ s2_d_5_115) ++ (s2_d_5_116 ++ (s2_d_5_117 ++ s2_d_5_118))) ++ ((s2_d_5_119 ++ (s2_d_5_120 ++ s2_d_5_121)) ++ (s2_d_5_122 ++ (s2_d_5_123 ++ s2_d_5_124)))) ++ (((s2_d_5_125 ++ (s2_d_5_126 ++ s2_d_5_127)) ++ (s2_d_5_128 ++ (s2_d_5_129 ++ s2_d_5_130))) ++ ((s2_d_5_131 ++ (s2_d_5_132 ++ s2_d_5_133)) ++ (s2_d_5_134 ++ (s2_d_5_135 ++ s2_d_5_136)))))) ++ (((((s2_d_5_137 ++ s2_d_5_138) ++ (s2_d_5_139 ++ (s2_d_5_140 ++ s2_d_5_141))) ++ ((s2_d_5_142 ++ (s2_d_5_143 ++ s2_d_5_144)) ++ (s2_d_5_145 ++ (s2_d_5_146 ++ s2_d_5_147)))) ++ (((s2_d_5_148 ++ (s2_d_5_149 ++ s2_d_5_150)) ++ (s2_d_5_151 ++ (s2_d_5_152 ++ s2_d_5_153))) ++ ((s2_d_5_154 ++ (s2_d_5_155 ++ s2_d_5_156)) ++ (s2_d_5_157 ++ (s2_d_5_158 ++ s2_d_5_159))))) ++ ((((s2_d_5_160 ++ s2_d_5_161) ++ (s2_d_5_162 ++ (s2_d_5_163 ++ s2_d_5_164))) ++ ((s2_d_5_165 ++ (s2_d_5_166 ++ s2_d_5_167)) ++ (s2_d_5_168 ++ (s2_d_5_169 ++ s2_d_5_170)))) ++ (((s2_d_5_171 ++ (s2_d_5_172 ++ s2_d_5_173)) ++ (s2_d_5_174 ++ (s2_d_5_175 ++ s2_d_5_176))) ++ ((s2_d_5_177 ++ (s2_d_5_178 ++ s2_d_5_179)) ++ (s2_d_5_180 ++ (s2_d_5_181 ++ s2_d_5_182))))))))
set_option maxRecDepth 16384 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_5_0 s2_l_5_1) (LevelN_append s2_l_5_2 (LevelN_append s2_l_5_3 s2_l_5_4))) (LevelN_append (LevelN_append s2_l_5_5 (LevelN_append s2_l_5_6 s2_l_5_7)) (LevelN_append s2_l_5_8 (LevelN_append s2_l_5_9 s2_l_5_10)))) (LevelN_append (LevelN_append (LevelN_append s2_l_5_11 s2_l_5_12) (LevelN_append s2_l_5_13 (LevelN_append s2_l_5_14 s2_l_5_15))) (LevelN_append (LevelN_append s2_l_5_16 (LevelN_append s2_l_5_17 s2_l_5_18)) (LevelN_append s2_l_5_19 (LevelN_append s2_l_5_20 s2_l_5_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_5_22 s2_l_5_23) (LevelN_append s2_l_5_24 (LevelN_append s2_l_5_25 s2_l_5_26))) (LevelN_append (LevelN_append s2_l_5_27 (LevelN_append s2_l_5_28 s2_l_5_29)) (LevelN_append s2_l_5_30 (LevelN_append s2_l_5_31 s2_l_5_32)))) (LevelN_append (LevelN_append (LevelN_append s2_l_5_33 (LevelN_append s2_l_5_34 s2_l_5_35)) (LevelN_append s2_l_5_36 (LevelN_append s2_l_5_37 s2_l_5_38))) (LevelN_append (LevelN_append s2_l_5_39 (LevelN_append s2_l_5_40 s2_l_5_41)) (LevelN_append s2_l_5_42 (LevelN_append s2_l_5_43 s2_l_5_44)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_5_45 s2_l_5_46) (LevelN_append s2_l_5_47 (LevelN_append s2_l_5_48 s2_l_5_49))) (LevelN_append (LevelN_append s2_l_5_50 (LevelN_append s2_l_5_51 s2_l_5_52)) (LevelN_append s2_l_5_53 (LevelN_append s2_l_5_54 s2_l_5_55)))) (LevelN_append (LevelN_append (LevelN_append s2_l_5_56 (LevelN_append s2_l_5_57 s2_l_5_58)) (LevelN_append s2_l_5_59 (LevelN_append s2_l_5_60 s2_l_5_61))) (LevelN_append (LevelN_append s2_l_5_62 (LevelN_append s2_l_5_63 s2_l_5_64)) (LevelN_append s2_l_5_65 (LevelN_append s2_l_5_66 s2_l_5_67))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_5_68 s2_l_5_69) (LevelN_append s2_l_5_70 (LevelN_append s2_l_5_71 s2_l_5_72))) (LevelN_append (LevelN_append s2_l_5_73 (LevelN_append s2_l_5_74 s2_l_5_75)) (LevelN_append s2_l_5_76 (LevelN_append s2_l_5_77 s2_l_5_78)))) (LevelN_append (LevelN_append (LevelN_append s2_l_5_79 (LevelN_append s2_l_5_80 s2_l_5_81)) (LevelN_append s2_l_5_82 (LevelN_append s2_l_5_83 s2_l_5_84))) (LevelN_append (LevelN_append s2_l_5_85 (LevelN_append s2_l_5_86 s2_l_5_87)) (LevelN_append s2_l_5_88 (LevelN_append s2_l_5_89 s2_l_5_90))))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_5_91 s2_l_5_92) (LevelN_append s2_l_5_93 (LevelN_append s2_l_5_94 s2_l_5_95))) (LevelN_append (LevelN_append s2_l_5_96 (LevelN_append s2_l_5_97 s2_l_5_98)) (LevelN_append s2_l_5_99 (LevelN_append s2_l_5_100 s2_l_5_101)))) (LevelN_append (LevelN_append (LevelN_append s2_l_5_102 (LevelN_append s2_l_5_103 s2_l_5_104)) (LevelN_append s2_l_5_105 (LevelN_append s2_l_5_106 s2_l_5_107))) (LevelN_append (LevelN_append s2_l_5_108 (LevelN_append s2_l_5_109 s2_l_5_110)) (LevelN_append s2_l_5_111 (LevelN_append s2_l_5_112 s2_l_5_113))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_5_114 s2_l_5_115) (LevelN_append s2_l_5_116 (LevelN_append s2_l_5_117 s2_l_5_118))) (LevelN_append (LevelN_append s2_l_5_119 (LevelN_append s2_l_5_120 s2_l_5_121)) (LevelN_append s2_l_5_122 (LevelN_append s2_l_5_123 s2_l_5_124)))) (LevelN_append (LevelN_append (LevelN_append s2_l_5_125 (LevelN_append s2_l_5_126 s2_l_5_127)) (LevelN_append s2_l_5_128 (LevelN_append s2_l_5_129 s2_l_5_130))) (LevelN_append (LevelN_append s2_l_5_131 (LevelN_append s2_l_5_132 s2_l_5_133)) (LevelN_append s2_l_5_134 (LevelN_append s2_l_5_135 s2_l_5_136)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_5_137 s2_l_5_138) (LevelN_append s2_l_5_139 (LevelN_append s2_l_5_140 s2_l_5_141))) (LevelN_append (LevelN_append s2_l_5_142 (LevelN_append s2_l_5_143 s2_l_5_144)) (LevelN_append s2_l_5_145 (LevelN_append s2_l_5_146 s2_l_5_147)))) (LevelN_append (LevelN_append (LevelN_append s2_l_5_148 (LevelN_append s2_l_5_149 s2_l_5_150)) (LevelN_append s2_l_5_151 (LevelN_append s2_l_5_152 s2_l_5_153))) (LevelN_append (LevelN_append s2_l_5_154 (LevelN_append s2_l_5_155 s2_l_5_156)) (LevelN_append s2_l_5_157 (LevelN_append s2_l_5_158 s2_l_5_159))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_5_160 s2_l_5_161) (LevelN_append s2_l_5_162 (LevelN_append s2_l_5_163 s2_l_5_164))) (LevelN_append (LevelN_append s2_l_5_165 (LevelN_append s2_l_5_166 s2_l_5_167)) (LevelN_append s2_l_5_168 (LevelN_append s2_l_5_169 s2_l_5_170)))) (LevelN_append (LevelN_append (LevelN_append s2_l_5_171 (LevelN_append s2_l_5_172 s2_l_5_173)) (LevelN_append s2_l_5_174 (LevelN_append s2_l_5_175 s2_l_5_176))) (LevelN_append (LevelN_append s2_l_5_177 (LevelN_append s2_l_5_178 s2_l_5_179)) (LevelN_append s2_l_5_180 (LevelN_append s2_l_5_181 s2_l_5_182))))))))
def s2_x_5 := toC16 s2_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_5 : 4391 = s2_d_5.length := by decide +kernel
def s2_d_6_0 : List (List Nat) := [[w20,w26,w0,w1,w2,w13],[w20,w26,w1,w2,w13],[w20,w0,w1,w2,w13],[w515,w26,w0,w1,w2,w13],[w515,w0,w1,w2,w13],[w26,w0,w1,w2,w109,w13],[w0,w1,w2,w109,w13],[w504,w26,w0,w1,w2,w13],[w504,w0,w1,w2,w13],[w146,w26,w0,w1,w2,w13],[w146,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_0 : LevelN true s2_T 6 s2_d_6_0 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 526 [157941478797785520,1946734947879555567,6849147115990532171,6849641388374552839,6909078520707735305,2233239051145513738,1292300047308750897,1292406978857005204,16015115768688013411,4737014131795704591,1292359310884196849,8356164221025775733,14667950754804659408,18100212832235757303,6998307188188078366,2230603115245149958,6998295307588929073,1378055238873823993,2144144365720048111,8151226220760063980,17583671458333126662,13191587567076208926,18252812273140702960,10740505140603846885,1292267028446519024,5638254929182381096,1005296752447197679,17241483613359337349,17287086888509818897,11965483943097071633,4868706691359567920,3535119683328762079,15115909426003784559,5695137212737330937,17442328184138819069,9153585960941915904,2229615899880444670,17996389685561655185,4681596277549363377,3031467263043503375,17588823672971989487,17295090167128911686,11609995757859152158,12762912725915930110,12762916024453959153,16721294980864922052,1292363807154208991,4587780366203481995,17780764146878358262,12762905023890976696,1292348329730575866,7380293609092935500,13915825571867922927,1292366239661891321,15857719181641310022,7611329154288951519,11592152268185997807,17252341153845550842,7859326007750118673,3102401460286721526,16068989636966424310,1004317908722255280,17992125706683936635,15280153545466227469,5715080781417492234,16159156316125847296,1004578754265812464,16221669818028883724,17708399252565290762,16120618296489765901,357462219665635776,12484098997122699759,3246515134066119664,1005513339138018804,10339435673229935965,5744356658010125663,152828886192751345,17584200424450236146,18217305684954781709,5774159702333325854,3539531687873708029,1292253883758670602,16076722224200019774,1004549969531501488,3318572473727843614,16088019098990272735,152830883052385504,2878857861488659774,1292305571977486559,16110488040226479894,17893046734278294752,2233751192575275955,17230506039638439698,17545812002353418529,10236106843457466654,1005377085520290287,1306588833327247231,17519599567583009779,16140634915022840350,16077883599497326593,13988725465942012673]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_1 : List (List Nat) := [[w26,w0,w1,w44,w2,w13],[w26,w0,w44,w2,w13],[w26,w15,w0,w1,w2,w13],[w26,w15,w1,w2,w13],[w26,w0,w1,w2,w65,w13],[w21,w26,w0,w1,w2,w13],[w16,w26,w0,w1,w2,w13],[w16,w26,w0,w2,w13],[w26,w84,w0,w1,w2,w13],[w26,w0,w1,w2,w74,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_1 : LevelN true s2_T 6 s2_d_6_1 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 492 [11488715591852696081,17721980078522309109,4256445945076465421,4819116626842418767,3611596008463733231,2158123754934378225,3611592435293089744,17284848304498077703,17307930334379074337,2229864416369343256,17258675508487256626,806741312578491169,6998018853115592207,17299153556027675103,973023290659442189,17893116821400317805,2157789379111366942,18091486512060232337,4764512435769098525,4764510583590089669,2229293012539928585,17731216051423676273,17510268090204610304,369892138406661901,17582125641654984478,2229398440805757214,33478841144904770,10876233859055489519,17295267258463022848,13987602452202955293,1090398747059102175,2229502749502816496,2229634891909106929,18095353353509728849,3318586612978288909,2445176974717739231,2229899599670014128,2232468333373885010,17316937598867799122,2445179933950451998,2445334879612821477,2158158939457445654,3593840745606406083,2602501424906771967,17672651896431788511,17449213394931245598,16107679186971698701,17246835968671873089,17232498540672969745,2445183495080579873,17228276211689582359,12978798124225296913,8223273897232310767,2159038548663213812,10396966691984760581,5693872591201165124,4951463626589205512,17638103777147555312,11609985673258624285,5233428286113373253,17600508107606196703,16072862971182669581,10745009150252416561,18181559139656421855,18397731205381346589,17699462037673554462,17978966684494399005,18316455180268896798,2231991970261786910,15050901273427441905,3539544667188042358,7052557997384605182,7052610773933497845,4796212785587543880,18041947418063884767,16129112085285025309,2157349428231274081,16092524681451663127,2230814394216739697,2159513264984030610,17064695752353247122,861842426778672941,18090391666728760607,18240105968903377119,8934985663102518301,18046451021986165215,18262623404734527261,16071128253235980061,37418621091115393,17357062082302025951,17356603106242945310,17253305084197859335,2160217225068290593,9358207832642814024,693869837392408325,17350154875061469663,8205546572184844317,18113793257650450713,9808272506722113037,2959409935495561695,1305749020406977007,16137261608293375487,18123011573623486769,17238409309106331456,11682043155694177057,18411242247694704462,2445248328065176094,2229723679487553403,2434]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_2 : List (List Nat) := [[w38,w26,w0,w1,w2,w13],[w36,w26,w0,w1,w2,w13],[w26,w0,w1,w18,w2,w13],[w26,w0,w1,w2,w13,w22],[w14,w26,w0,w1,w2,w13],[w20,w0,w1,w44,w2,w13],[w20,w0,w44,w2,w13],[w15,w0,w1,w44,w2,w13],[w0,w1,w44,w2,w65,w13],[w0,w44,w2,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_2 : LevelN true s2_T 6 s2_d_6_2 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 526 [8163728041183488,10511290625353975887,10511121004794691587,16098431259854905076,14191089309455419281,645422804731189232,17356946564358033152,3593741789353244189,12186170571653324282,2058672730598511071,16138682183089131999,18271630380584157568,17460983491334619678,11250536729291983389,17565747114868338449,14271330658733201933,18082198025932738783,3593595502736769309,2230680522999668219,17778067142438944690,3968215826622825485,17627615857209196336,17843788845480434205,11609985093169564941,1292301173137214972,16100933676012986367,10356605625338623360,4364588301353623295,17313264062492320239,1449586793320057373,2445183164038455791,5747190109311201098,15284645810674885087,18334681673015845343,2229512846120557085,16081547157913334226,2231572033074821537,16097614341580191057,2458672203036553985,9286380778988625674,11664243827114303336,17256088094004354558,2158720789748085793,2445230425908568034,16076476213239082776,18073542270818054833,5917444939804561950,2160146856450072309,17261490258494742437,4259829615069994273,18132019157207921119,15934280199956517406,18388158941392347631,16103497819675126557,16116146606475966641,207762551824315312,12817033596975755743,5899710142976499453,2159724643895483890,13970002345497583514,16086611479462109683,17397650757819235488,9083186340362020877,17375414372564992479,18384221345557717533,17474563542871917597,16133052708652263453,2157648491401050721,2445256814262083482,13969902372285690302,2225375190037163797,2157556338731655663,12402339639681162140,2445204741684142575,17436844782157427023,15122833501913681181,12802573687460060946,2157309012492383216,16071044552833495133,11249416492218710225,153177290079067936,2594951838467748354,1017236259799486943,17573573013230788338,15002035442498358813,1269997717210280431,2229584314122837745,16005214883203183123,1377819881601315311,1292356217427422983,17439927801806450678,2157227314724675357,4328837729132068655,17938364527849959903,3166557956232717086,15122995318348784111,3616934904826109482,17505243197037752815,2820131816964554525,17438746040537854447,17654918835005763629,1021792781345120301,6998297157915116255,3310747373451407908,4841914055299887808,3310817742190490095,17897620418645127681,17510803694628700958,11759443517518057773,7002522457042268655,10461298104479453919,15122825526411662047,3311345426233499384,17303638005019242977,17519810769412100653,2512758191703540269,2157532234543934966,16109989378538795405,3313561770000251426,17374644230021050322,2160496158164079390,223]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_3 : List (List Nat) := [[w21,w0,w1,w44,w2,w13],[w21,w0,w44,w2,w13],[w16,w0,w1,w44,w2,w13],[w84,w0,w1,w44,w2,w13],[w0,w1,w44,w2,w74,w13],[w38,w0,w1,w44,w2,w13],[w36,w0,w1,w44,w2,w13],[w0,w1,w151,w44,w2,w13],[w0,w1,w151,w2,w13],[w0,w1,w44,w2,w647,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_3 : LevelN true s2_T 6 s2_d_6_3 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 493 [17789745276558388815,13056479797817463582,8299560386676732399,5165937953867117039,13627317136287318495,18285004946662416196,17276703152436935709,17396875388191196721,18389005548212178717,16079027083851793453,17672933445064323906,7891482987062060077,18105279348221756127,16133070330919896109,3310518318912110402,2158441241953562405,13969978225148944335,207055613742532091,7290758468182552052,17965667626629157599,16124344598320358701,3314458972344155474,7124455114288586502,7362810770822147571,11974506739391750879,16073972906666823999,1536535690855972194,2229862577250376385,8277359461265379635,12201129838214508304,17587364799226769633,3665664146954679070,8149988236784512511,1617600669015110367,12046548871366439375,2512757297278161391,17242649026884661014,8805081985869371953,2895249282028941807,17303579849764712943,6998299092207063069,3598357539218136829,16068879064062882342,3311696997524567314,16102764365881667432,16276042002832685442,17281211098177019632,3207371193893980209,3598110109359599905,16730294011343069626,16247634984865596127,17378140894545466608,17381974752527249312,3310633024232727326,16019029627456844121,18353046960486682646,2031667742577232173,18199855030591283679,18343969986738176798,16070021056548757283,18383128263120977345,17295387320278397663,11736179393920201005,7651041421852028403,18172568896826171221,16221176335646715666,17226727011444200657,2229595945680579889,6715411379340047315,17225723293687689711,2896359373476578833,2176046867419165409,17261507849633869299,5417251163272748337,15122845801905200625,15212863540517084924,2233225896855281404,11466709111456855939,2229950533086491119,2847153441055110979,16073807898364031471,18307940702763217105,17091705794152351021,2232011761773261295,17455444111441916387,3302017031064247085,2030543726786063859,5489319374218248927,16083517481019622111,17266556806962738882,3312611793107640369,17290499772204052352,17237671742815581745,17726976618744976913,9448265471409865502,3311696998397243192,3598159305724170025,15866726110499888943,18339466050582557167,805568035425351725,301172739867226607,17555312491204080351,4031600175261674541,17518714423109341919,3311092603009818426,2230093336452132717,17443027066310240643,15793546465670930477,1022302954741215967,3013716467366427151,16078136675660542447,11218]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_4 : List (List Nat) := [[w0,w1,w2,w647,w13],[w224,w0,w1,w44,w2,w13],[w224,w0,w1,w2,w13],[w532,w0,w1,w44,w2,w13],[w532,w0,w1,w2,w13],[w0,w1,w44,w18,w2,w13],[w0,w1,w44,w2,w13,w22],[w14,w0,w1,w44,w2,w13],[w26,w0,w1,w2,w13],[w0,w1,w44,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_4 : LevelN true s2_T 6 s2_d_6_4 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 532 [17448680806676566495,296942923989320734,2229908734516669941,16348063546138300595,17731026733984063216,2174675614752035614,2232101096341253622,16099856251992615684,3058753319929325538,11519068077910732274,2231764371504291611,17284307324259662163,16122374275093958977,18235601707049286882,16131082360729870621,2233524692895789521,1216498827955152259,1396924309770019551,18366488096544047839,10173056679858404909,3399639319161286130,16091130516380840671,6309446518410533794,7580102839913595615,17721156487912223189,17689908399994510637,17703419211761553197,17515025630636248365,16077039177817881389,16111119622755711217,3311792750112666482,10583309788084625179,17428731743816589043,7434866631702142805,17500808875184222943,1368023289966833149,2793040115137274591,17231335390395506418,17429513927257981505,16073940270012571165,4751054594102210386,16078909359844880241,16074477227595673570,18425034479218128131,4465323287218662957,16080951151092166544,2232945249783511266,11475486268790338868,5921655381118886182,3310928792872432111,14059940285260886664,17515416901754412830,2230346366661624125,1292410162225346114,17234679699329904439,17587646862090801985,4841914021221191997,3598117931499991535,10087008595837317080,1431899756451410415,2232716822937083635,16109989381755837748,11181859322905623074,1431987717409615347,6859647397552799224,17812339191529529137,6878394931383632926,4464268030352039668,4908632563968503777,17573572910854928883,224885798103286558,3598135523697171962,16138704171144703958,4476006456212008723,7218701904934744559,17394100158013596383,5561370232676635422,2231130377783988959,17275300123227583268,3399643563979423537,2584911438167354869,17717969497053347312,3620316372241141293,6071397523358229471,4908638013387776991,17664207655155277556,16447690261223439901,11690774140192701938,16083009711163978463,16081267810607430578,18312726311567768867,16101766508425139230,2157844205714403635,16275813468863586066,13816795123689714165,2229725051851316990,16153836689403474579,3314209324296577759,3312066432099082119,17240414820986122030,1431957202657301057,17236188321955149041,5845377694756283713,13262532725732089592,499916562714526031,5697597971863930096,11211730993336676240,2230427437996568491,2229370830119176273,9948995867885106849,8016830508197551856,17607405414694121284,13969933076347746061,17270067745508029171,2977194855294370577,3215452563225973231,3598341132373144047,1344093532963336944,3598127282448174859,17677436787244331290,12550959053378658267,3446132219681112002,2383564178571852303,10028944292841730543,3737727372501393138,293163976178]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_5 : List (List Nat) := [[w503,w20,w0,w1,w2,w13],[w503,w0,w1,w2,w13],[w20,w0,w1,w2,w500,w13],[w0,w1,w2,w500,w13],[w645,w23,w0,w1,w2,w13],[w645,w0,w1,w2,w13],[w20,w0,w1,w107,w2,w13],[w0,w103,w1,w2,w13],[w591,w20,w0,w1,w2,w13],[w591,w0,w1,w2,w13],[w20,w0,w1,w2,w13,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_5 : LevelN true s2_T 6 s2_d_6_5 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 521 [16073421003384655616,4464813113463276851,41444957807902835,12915754407060115215,4463299493705347840,4890644435807822051,17370702548465217552,6998303340304999485,17673214846922338048,9529036768632726558,2828805529658803167,18347385541264622063,23608663171195965,16069498637713359343,6043579410503775059,17542996037752577813,16090549972034876446,6967981193293661633,17256694543639134703,18110063743750576193,14232534795780343101,9520327398001548795,17264621666301107975,9291317316240320577,13474278736463666928,4463601670400712465,17255047123425288022,16115636457923672129,6637728278912105315,16590685519314497759,2231415001089795039,7791062974726011028,17473835995504251375,17246321418163926845,10673239648608704833,4751200016519126895,3598217524278325225,4751294505833193295,8349646487599439674,593895176128925551,2231014912003031535,7828416118415882916,7531108709422236639,2500924886840197615,17450113677039190511,2229927512058868766,16081936313792474193,10655280683587612547,2491580488630222320,11736179684357149663,2232854261796167499,16102970071892045489,18056020574797244563,15353316028951411005,16081672431144787748,4464234016905571987,16108518609252119562,1292300315457311651,2230919948624064291,9158142338404318690,2229308487018279687,17247165861351847860,14971125110241483841,131764372339760626,11808165611630883359,838759196908994044,1377940140954829295,16072007799993143791,17560624748863422899,17251950923066854205,4465516802926439745,3683653347840352096,18065028185765235889,18209143962049952573,7944894405770468157,11186362873021218295,4340898636086124279,17617940666001966047,9304153036408284190,4465252920094433013,17230563196138676108,7214475504155307841,11309932978136751859,4751140187188183535,15267005090775687055,4465166008893390322,15267058966896828253,17368646392664096888,14789241446933245245,17344837641171940592,1068443677936867901,1026241332807720816,1005116213793013232,16137015318433100254,16419928794463143970,2231221216004402949,459682721088634373,16071627292314689281,14861305975832251107,2225867931065327345,17302672486118079991,17159259307191251230,18182122218995569119,15266936397793440798,2229831430986087933,1292411399178615061,17578639430303883110,15083099819381298462,1725969192164913376,4463289279989104113,16118169700371300223,16087510909336812531,2230605488603397875,1573]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_6 : List (List Nat) := [[w0,w1,w2,w215,w13],[w593,w20,w0,w1,w2,w13],[w593,w0,w1,w2,w13],[w20,w0,w1,w328,w2,w13],[w0,w329,w1,w2,w13],[w20,w23,w0,w1,w2,w13],[w20,w23,w0,w2,w13],[w20,w15,w0,w1,w2,w13],[w20,w0,w1,w2,w65,w13],[w20,w1,w2,w65,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_6 : LevelN true s2_T 6 s2_d_6_6 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 503 [2737891838307459003,2327783081365275871,2231166730386998495,18313077532370336805,8054178095154798669,17511155332311611727,11551158017322923294,4850921882875790559,17250584626247979503,17957293109995860817,8579901996136980766,16114813981082850527,17250498372063589396,7427807431959201297,11623220081365045743,17249706996975083254,17789585752462449217,17387817665309045790,16073995713228627728,298608882462229028,17333543461978845407,4464475130632918333,1010535707968401439,16069268216692755953,17267449619748354340,18096834961749338417,384247415804248653,17308705499674940383,17434524126648669005,5616143895068107038,16070308977794408243,9461490198627288628,3809943364939501041,16093001175368930587,11321473530089754164,1521929911432782319,4751265987114901241,8141454722931486552,2656852291490927583,5618752769258311157,15415894025522245619,17347876094546625759,7286527174738129997,16073686054540091131,5616749457326339396,17296150094445408116,16138353596213204045,5708121140732230468,4962839374608338745,5620005110468910845,17831192329597349876,17236768852031771981,9508599508036204369,9804881571833943027,16082742529921195763,17579609759371098051,1752444549037267005,5904031429775662835,17691580741434076984,17516273495584011597,17610445854754154061,15587503007980094750,5278764026323813791,16419876034951528943,5903994046457913080,17464942114658849095,5134648745299432734,771206016631923679,17826619086649501908,10745290284213437726,7268591347676106225,5616715645486178045,2233333375392935878,5618632921315147397,5903945668084686758,9588708470653312905,4557063354248936944,3809837811805344239,5709986469616148271,4464602281865924082,147409186034938374,17542891808419348994,21674437869782861,17296988066181810815,18330740102809015581,5616020887238145597,10813686967419400241,17759064423118270720,5616052441422264141,11804864949575831,18263468435994014943,17599489159828727629,2233632444249141094,17266306146044409765,15457795334521992017,2230035109774483246,17260698608833859461,9574576887882029649,7515933304181771763,6133605310251107551,16069028523310112538,16129727774538529668,16103554983698235012,16124911896294718145,2229673100041912115,16122396213910567604,17269987283714306452,16095651698069952801,5617278321077122852,5618122749346180953,5904123788870868873,15658440102618722092,17340230727131632863,17916760720060389965,4201288514991120670,17772575608458749151,11118824277141275934,4418576292878394591]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_7 : List (List Nat) := [[w21,w23,w0,w1,w2,w13],[w21,w23,w0,w2,w13],[w20,w113,w0,w1,w2,w13],[w20,w84,w0,w1,w2,w13],[w20,w0,w1,w2,w13,w81],[w38,w20,w0,w1,w2,w13],[w20,w200,w0,w1,w2,w13],[w20,w0,w76,w1,w2,w13],[w20,w0,w1,w2,w74,w13],[w38,w23,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_7 : LevelN true s2_T 6 s2_d_6_7 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 494 [10684087660953939748,12979077553037897508,5031962195552826401,5176077381887192846,5616240368681357807,521842804357198929,2158417457693581124,16089502055871149244,17598745679974232500,2904242887707609933,4934623523581414900,9304143072083883231,16138643580342545734,5904161172343442100,16139579403927417934,16106580836208210308,17572847420467706817,2755631428879572806,18031848462840194015,17421294502516413407,17637467980481637453,16103832089830317133,5619019949777221828,14186299578751705020,17662819585675251198,17771519660979920376,17260399542468583710,15227215346759081025,4057172089964475615,16073892779763233311,17641971094710649556,17231500011638840653,15356975903996385617,11334989430327692796,684266407119053295,7578978595028074960,16069085629039197680,13064369677475380740,13640822775670051296,15338994063773586655,5619195869251067662,1030743840524271688,9948996389401912543,4751094463283322658,17679975310688382844,11556781100965328158,2229888818430616047,17342607828494185365,5619752699947973965,16492021641571000142,10655263714175766007,16492110633377259292,1593981612774149627,40549640941936131,5615988893692321964,17645101475753541598,2234617604269273088,392902828481252868,17293845518456177631,7268543774020584781,16086662095238090237,2231239905622488308,1292432976061070870,18272263618581963418,5904069526881354782,4752675155211509635,1303075343492718322,4417460540125753839,18155381941857809631,661993196342457630,9574469541252211952,16070221016992128759,1179367278777201652,14708187466784989679,2233385325883503087,17380832408409945796,3485206150640534349,6943970428439496159,13969971452539937759,2230571402070925052,2189064970788863461,11555666022522445297,2746909924890707423,1004830886161932062,17226824111253217560,1246670875029110337,2099837347159806204,17373045813313491439,17172770020979230285,17433537443386351376,6769439931240612189,1303192988765057297,3899822702123488735,1292375166984331004,5616221152917405910,6770904613441036083,16074580649190748033,17241012955850341141,12046563587400029281,5904149077710593792,16092844975856082694,18258964039447022003,2481586680690110813,631875491110921695]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_8 : List (List Nat) := [[w20,w36,w0,w1,w2,w13],[w20,w0,w71,w1,w2,w13],[w20,w0,w71,w2,w13],[w20,w0,w1,w2,w13,w19],[w21,w20,w0,w1,w2,w13],[w20,w16,w0,w1,w2,w13],[w20,w16,w0,w2,w13],[w20,w0,w1,w18,w2,w13],[w20,w0,w1,w2,w13,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_8 : LevelN true s2_T 6 s2_d_6_8 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 487 [13326450170726010128,8349425307280346897,17378333176298421753,2728917789056290893,16231885583263358450,5935168327437595120,16073754292949212945,1221916922604363364,4906713435949100814,5989489906638464479,6043713266665659900,2230623352670920437,8805908990949028836,16281766229087247856,17647445230751710164,14710409491509139789,3899832666454777341,6772575870270987774,16075640511291059985,16069791188317503269,2280336466051461429,16087805632725318622,16070301411436328245,16112544588047970371,2231520279996002483,5619143094643325477,3881965843419356980,4751058333973306873,10727460298118455127,5618492456331190014,17644925553907916669,17281259532967689204,16069791246089934433,17385547146383507765,18115200581342536797,16073727578134570526,5639051118221661522,17246343385274184977,230227915152844625,16073824541315505424,713010199071234148,16075112744058179057,16135304684089841477,17373275339104319557,6772364764237690398,4467084704694263764,6771301732528812233,6769550288837009312,11519081680069726469,14132012454357843451,5617500443021884917,16089502056928113860,17373803103208206500,1167942973776663901,17370895090752360876,16072818689771123486,5786546214704979827,17365973481792341215,15266922452955907421,1681495322915704345,1901890258826059532,16167355198815184095,16069791185447034609,17894453977289920821,11915957213930296669,9237427213431657183,1613378384355785311,11474601151913112543,16092573112408147167,16124397374928787012,18326800000340663637,1611709251316741469,5618380256301823455,5903984150909870023,5618474592848965533,18059257819238293278,16088650018795234909,7775572437497673061,17510333861411865055,7340751247980748658,12961296359547592458,16102125635593432882,18069601658171486339,5904075024439143229,5618451003527716835,16129182403419828007,16070917084801793637,5619231054415917429,5616539723609988922,17409053514105479069,16106382963265963101,10444821562352595557,8493620748978053615,10817351042575326709,16086327851780875003,16087402567276818995,9317373474546639839,5904105114185256437,4465448633178648744,17983963342179268262,3053984918925186909,2230254742647206447,2230870471728822933,285168180251262421,2548470547345212639,17462108477486876127,8063517001015838301,16071198560550514456,6770728691902050693,17250776618719375144,44384075623009]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_9 : List (List Nat) := [[w14,w20,w0,w1,w2,w13],[w14,w23,w0,w1,w2,w13],[w21,w0,w71,w1,w2,w13],[w21,w0,w71,w2,w13],[w21,w0,w1,w2,w13],[w515,w15,w0,w1,w2,w13],[w15,w0,w1,w378,w2,w13],[w0,w1,w378,w2,w13],[w503,w15,w0,w1,w2,w13],[w159,w0,w71,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_9 : LevelN true s2_T 6 s2_d_6_9 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 506 [9646508495285247747,14114082486651215349,6769060176985611770,15339181569621745560,423294787979337205,6769464797288750586,8493552905705873161,17735037369104731635,2899741216883204082,16092785602234958319,5138032000852161892,17772576214049191135,17662825221729473822,10763032762978164214,17543173554247656927,2542666765400221789,15808179334154720223,9502531708162630127,6769128076158262777,16081336049657127537,17541836058883211412,17717687905388804189,16131680508227522373,16093140408100321556,9188818734593030724,4465235327321366352,17717688600752283517,16083302003079333709,16115957472109130821,5618140341213198181,8493697972725669770,5383524435191422452,17241123109730017775,7056936957849656417,16080768724388409212,5487037385062761381,6770135499421670900,16089292047179439978,11952400211134204325,15050833854515011067,7057134422560759285,6624287007364215933,6770365297348795892,16090057399173509034,13105337426956383669,13105209254464937463,13105276685178590586,16093572990132150140,14258278752612474549,17421576693255646704,17649098893022852247,2230509274063560630,16093830832063380966,13402078415119382981,13573280579734336732,6829110547539871199,6770050837037997557,16112856874417517597,6772769386070406821,16090620351542588717,17324606627018442197,6768997161268868638,15411051843167383693,540747463594434042,17311962239138651907,17576808206121719326,15429044002736559646,16073555281423228684,18371905771934773827,513120641020725022,16564008935620026103,2157435817089195507,17362891617558716179,2229503849014455901,17325663323481374561,18146725802893344349,16113419815842416414,3681445287640906469,18439390464210494943,17507144452286125854,1896612426965529117,7056900243670121969,17651260205519200006,2693697629748195784,17716886476793582063,7057107020577463797,16104997542233763740,2232366906115750133,2818956790103609895,17389086382880136947,1183867750908428125,14712680747994580703,17665122114943509215,18097467686955315998,495345870818780958,7921892350584974839,8209992224315203488,375803110238388291,16068875622365394399,17372317803745246982,17366028880393019757,294668229030192189,16070557467437096707,17601036485686135605,10030061459250085213,17965737379631153999,17948778867393864541,5124799813269931806,4646841662041091955,17628058642020170879,16092238829145765662,8450757298143316533,17396828829345603063,2480911954096432863,17665052064812836575,16083038125674160749,65617721126]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_10 : List (List Nat) := [[w159,w0,w1,w2,w13],[w16,w0,w71,w1,w2,w13],[w16,w0,w71,w1,w2],[w16,w0,w1,w2,w13],[w825,w15,w0,w1,w2,w13],[w825,w0,w1,w2,w13],[w15,w0,w1,w2,w13,w221],[w0,w1,w2,w575,w13],[w826,w15,w0,w1,w2,w13],[w826,w0,w1,w2,w13],[w147,w0,w71,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_10 : LevelN true s2_T 6 s2_d_6_10 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 520 [4584134426133252080,783941865587018503,875633135012423391,6277734373509132783,846992221983976454,15016709727407960895,2233104950364085749,17303795076062711445,6011725250008078110,8317574802353174239,1617337157686933215,18173959075840866015,16128355585935489629,17831565050015252022,7056984789835343646,8820052444343037820,2800990882184458735,7923805771511488372,16098783135411920724,1749331208663170485,16103647271745514999,2037561174336076358,13754871722379396831,16075816706232475413,6259853338295057990,16088039216648675137,2697080115882432801,8583574428853688031,7923092188524044108,7924179061332959077,16115407765363758229,18110908225052153347,18091504809356156429,17434962471581370097,10984823845746607902,8133481350288535031,16115588038747323135,16091187674193196134,7923971357243569766,3922062505431462294,8817474837745593841,14298360811225986527,16068986338380872639,177574527049400438,17513257735269326576,17357112047251003166,2230133143010029149,38120031474617719,3474071841698946807,16120474269736427264,8565801883715701878,8282128983116947198,8209950459860513263,18205554050822434730,8209792130185275166,1091593979551412458,8209834076957869791,13289545740627865815,7925639213511045615,17512649570253748200,14276114938986961261,5867614058161462779,8210035122254410223,17656493041259507942,15668568098228611437,3593848802738139631,10871488762096262902,1012877941012831989,10871666900069684959,17176160079764352504,14514525151824647903,10871476843217251827,12024383023379738111,16069015483613277681,2232982633948509473,17754499108689543061,8821986276748871454,8209892825423718111,16077131516319231813,2233124470349757350,7482483351419286999,8209828397045980918,2231115761172213677,15501101017162710502,5106882270012579580,16112597364928278375,7617521491187267510,8209831712597635567,18156744445296244286,16069079796864720630,200092432189030598,17356973491625946611,17654163395004354141,416265534933313901,246692957209376223,16079804005503977183,17889387344379705798,15883618914625633389,2985312592542484191,6769189644480246255,7921919912127098993,16083716423543550765,9038147565965891030,1107322520244655839,15501094796767822319,7925692262813363708,14348181263627641977,15483140695719878390,6772804569203339131,2160944002258886494,9362945614829444979,16083579528965119824,18151510857424435574,17890232333944809246,1039768387326350701,12496916693470983647,2542203884831215]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_11 : List (List Nat) := [[w147,w0,w1,w2,w13],[w15,w0,w1,w2,w65,w13],[w15,w0,w1,w65,w13],[w15,w1,w2,w65,w13],[w15,w84,w0,w1,w2,w13],[w15,w0,w1,w2,w13,w81],[w38,w15,w0,w1,w2,w13],[w36,w0,w71,w1,w2,w13],[w15,w0,w76,w1,w2,w13],[w15,w0,w1,w2,w74,w13],[w38,w0,w71,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_11 : LevelN true s2_T 6 s2_d_6_11 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 532 [5651441280339832307,585175373546810867,4555460835328880445,7922677827056332281,16117941047370530711,16636292573306944486,9362791768843513340,2728916520567693153,7922103182998970110,17555455688405282591,17253129600655904621,17863210779129667969,8565619064669480990,6511638773493624310,16099792066040055519,2891016010032932575,17755204169375424245,17290513000278500877,9362845644900939377,7924231839420641170,10876800163424690027,6946065680117658079,3677032892923208175,17728383994970769375,17944556983243647006,18160729971515013150,17297490398533513131,17222184984343732349,4719201497062015873,2229798718901813743,14155357921002586358,9362952297540452847,16111748544553152499,3639453171667895446,8583573398061457440,1720131659676910080,1720323921561526011,2873050442918624766,6769793319022263793,17223240467617017742,9736483838832661617,2232738813170949875,3861519189107735880,17881506270187389423,2873057220636349053,2873228933478227706,2232068111004237309,9076708721827394006,339704016612099587,17716894863787590128,42536741742178056,17253290957898149360,4025958023542403457,817437392936824834,17235282610986647024,7056875320773757297,8322072532395880515,7057021310357462784,6772112977712771068,17447058339045564319,9362948998997321837,16084185983343521558,17656326227929004577,2229408800286164510,17611360422175110248,16070107905472324477,9075113750876256241,5178933404242534180,6259760569397709877,17296108582850797296,16201400602217979501,16068989146897874416,4354403598822406471,17343183979165609456,7923239834237313901,17343201610383163419,9075562904139395421,6043782862523064244,9362877101347708661,2231665689638723431,4961684689338104184,9362903919018474999,2231363732042670023,7925198310737834760,6772043709149212595,7922708458932395906,4026008144427740971,16100507142552940365,4573439469274732965,3311055293896417775,3753207058783875246,17596481226178458095,17522786996718425886,6331842650673190942,17258671128363004682,8209813871718789217,14230798358388204337,7367422655952934879,2231347930791239903,17764482808700402791,13289551338958981150,1738094610405487087,567383604935728636,17467174924142442089,17269195634829624093,4420247611553855617,17516503295644434927,17899520944020228126,17273131935264118397,10961477165638957441,17247957490974858997,5419202144114145665,11061385043975198431,6304463849079276015,7484957849997115887,16073054458293460726,16101763809107899475,14442469336331187815,8029350749466896095,17679451944138458847,47144831522137197]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_12 : List (List Nat) := [[w36,w15,w0,w1,w2,w13],[w15,w0,w71,w1,w2,w13],[w15,w0,w1,w2,w13,w19],[w21,w15,w0,w1,w2,w13],[w16,w15,w0,w1,w2,w13],[w15,w0,w1,w18,w2,w13],[w15,w0,w1,w2,w13,w22],[w15,w0,w1,w13,w22],[w14,w15,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_12 : LevelN true s2_T 6 s2_d_6_12 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 512 [11597647760172731649,8637824361896296195,13717387579759723324,17527578603049316835,8025959002668005245,15380337200463737139,17575981377149825519,17736898246667632493,16086743652682150013,2261352290746052999,11133442711028186944,11704284883231934431,17240156639005536751,10912766453134357105,18070446082879355663,4648259474979276574,17221772530031271671,17533110367555667777,17484415193682264861,15429035833708202014,14258250588825788158,7922859650401300282,16086249700783681354,9075992257650094326,6259857650644148161,9790749182154800626,7057099392715095541,11411545995358629885,2230485913674214897,18047928087967889495,9362796538373113630,6771311433620516993,9529037425379045870,9362732395201790447,5903989442354470699,16094829255444262732,17293085826560687383,18268816465651083121,13267311723421925149,2873227834056777462,5074979089213390331,17624801104756905951,17544192321461901693,12420364513616045693,17985088995259946975,18092894068771105149,979496689157001837,8889526055337891807,10961463146862057439,13105222568897929019,495306202596269561,16243910271082458610,15879116515127291380,6516134275199174367,4570576338983677429,5616205200004887007,2873263018329038619,8889529893455093245,17557247045921773535,16098818312026147453,9076775257653508007,2229768340764090266,17350818985068656407,18421938999010581117,123812715296656253,3578073798268860383,17705865975359059935,8898536081754134558,2189294748717700831,6277719986174648815,12024459714308173307,18388724847069313270,18371624324569170973,17430653484723597693,16080522424296101229,9077207218352157351,13249514778498949019,17555152240608669500,13177308033002530590,2230193101098578700,10046966543624123031,17227427409081333555,16968987095038195297,2179187924866096944,10943527089625610207,17235777010380013043,8027159652019182705,7430648374815124979,7922842328630763253,12574594493068563960,4746739589740134895,2231235089237679858,1689394523889689558,18327363355363182784,17404124521219192445,16103884857311971453,17549540367498410599,18070657893068385405,17879002204320495646,17718883816554033970,17435087743011714590,18047858728990896493,17252285204179913069,4576201623578022017,9362807161996935663,17428706386369437551,7057023388981087738,5178933404325371798,15555166472752340732,17878994579681869297,9078034324925193978,12096486621161447256,7889732429741260278,11276442648064262639,4043955029784250335,15487938694889762291,17308368549489139504,14807259145051507821,4320674925719187683,17662607869544761055,35464708348947309,3465483923011944927,17525448020564206063,6448577536639075965,14402402198119692255,232251194]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_13 : List (List Nat) := [[w14,w15,w0,w1,w13],[w14,w0,w71,w1,w2,w13],[w21,w0,w1,w2,w13,w19],[w21,w0,w1,w2,w19],[w16,w0,w1,w2,w13,w19],[w16,w0,w2,w13,w19],[w84,w0,w1,w2,w65,w13],[w0,w1,w2,w65,w13,w81],[w38,w0,w1,w2,w65,w13],[w36,w0,w1,w2,w13,w19],[w84,w0,w1,w2,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_13 : LevelN true s2_T 6 s2_d_6_13 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 498 [16636241420840591155,16082801629649624895,16082890689523613655,16083453640013901910,16112892061935416551,17243546227571555015,3413152164643565153,10871435985523207667,16636049006122331645,6061281194467618290,17525159709520949727,16092625877839336541,9076591493098896711,13249443310190714729,657232898869132795,16708320059965472253,17240088469218860792,14402361271991083409,1006491977543786235,6043816878676565783,7529441633459510776,17265514488342020591,14698552590513467249,9076921958348691423,6694564936947986364,7056995901182437343,16140476609764128173,17676901074986728689,4575082533173010301,16091218485285609300,6151774144642897573,17861088653237221343,16089945157125267272,18156225926422002341,6843184309796654973,17385512703983534815,1836890875532271389,17368377156429674463,1243348677512208525,1443649213081036255,8110409021927000287,10228115168051629553,8962707594990776736,11898212327579476463,16087862749878586874,7923821188729478664,10304673505670549908,16114884347632389622,17589053637355574949,7029551958607352205,10695476825879022321,18091504270400381423,10515783693779853147,13947075567545802516,6093915365587097823,16100413607534235127,13105291611258032424,4795756535090216445,5268918169964712431,5268923371171778045,16069222934850903807,2963076113043945606,2230224229928345330,17230193991612298329,10515628086786295007,17461460636087218003,17309830509901116045,88066437468350509,10229827124796296688,17462793258873184067,17429760199356469373,10515750708424038686,11785342020914967285,2229984824111894002,17501988657767052137,17471312260753453965,16091969950016104734,4247497293962289992,2605578163704966946,2233010760075913439,16070974252375736169,7095736732570481110,18323141187965044959,9768852363571885197,9074867933367361314,10230602615525077088,16079414115707707376,16070622408233317208,17751183489827341400,10228228434892780941,10515639123411136917,10515643126401798630,17373883582511181624,10515642715748460830,1294096592770363736,17408543340543109343,7556783498655264893,13299674031810539826,17676942301911916273,8227497517046141214,2233654706411478769,2232211875933581465,17625152648285975193,11033527274614135070,5904026894392172279,331330086587916219,9362888594572280543,5156042023597111282,17832248360429779167,18358324692536756109,3965]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_14 : List (List Nat) := [[w0,w1,w2,w65,w74,w13],[w38,w0,w1,w2,w13,w19],[w36,w0,w1,w2,w65,w13],[w128,w0,w1,w2,w13,w19],[w128,w0,w1,w2,w13],[w0,w1,w2,w65,w647,w13],[w593,w0,w1,w2,w13,w19],[w253,w0,w1,w2,w65,w13],[w253,w0,w1,w2,w13],[w0,w1,w2,w65,w13,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_14 : LevelN true s2_T 6 s2_d_6_14 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 516 [10411747933309579759,7672127631031988454,17557598664831760607,17747157737531873566,16138523877777451294,17358696580947799656,2231018558974595604,7100170453156557921,16093130093021008367,2230713967546029448,10992712056689327785,10230921471289168367,14389245746632136,8155453025091408337,17655756018393978079,11015628255033419917,10229251388565650928,6023810058470421785,17452017269847875381,7556871655544279597,10515722121297600253,10230094641069420507,10230939062526668697,2230910325372805065,9076887261654415049,7556774333853397936,17368851001877065581,10515746121347650846,10230429163289370497,10515723220674993978,1704858036900663772,1292527947400815327,10229794472692150134,16077166700693417866,15645212193529877896,3311839106964201202,18425667473864782225,12168538509827623037,17262946019409714974,17618626088608411025,18161011519774656735,16072095813385306509,10228722447336468920,10228510244310478667,16096129078021451808,16137015319461754552,5904212866326333474,16107262537909792524,17431497851464972472,17838480948819323166,10515782324211100173,16068893982697058172,17289686137910983186,15599888619986221649,10515727635807320287,16072917022921322606,17823311049875455624,18399702188423078797,904643361438382110,18237572709145049055,17238809547559083149,17573717175249845905,10515665269390813470,3218067185749594733,14884941998215603750,3308209436230611494,10228517606447892703,7533942806052541084,17371220624173227793,1273662302911974541,16073550814492439023,2290325733829974308,10229097032108154389,2253191051720200477,5921655431250477298,10515736795343365391,2231508459665809354,16127269247621397185,18163825639979677400,9077875721049723181,10231642752216592290,2430411038468399056,10515665406829585119,10515779295950397295,2232053545355571105,10231290908948427018,18270523907664637917,1131562366208836575,4465669911127187222,17237402210360852407,17431427611341434673,5660448488175503902,206914077623099887,16133690397823201042,16114321400789859591,10229707609352305928,16074324396211302213,1709431578580418424,7966288338959108063,11425061508774530545,3471697081775352031,17964279552014430703,14014635894421344751,8209785670552687087,16081713112403800008,6133605062283306292,16083904508870127388,10229195239047692279,16096588474653732753,16131486990542503144,16140494198387179240,17782900691879981304,1882216684383181342,16093641988688715511,17566605854736601848,17376206439763103629,2587563275145141805,14258291562652865007,16743931]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_15 : List (List Nat) := [[w21,w0,w1,w2,w65,w13],[w16,w0,w1,w2,w65,w13],[w0,w1,w18,w2,w65,w13],[w0,w1,w18,w2,w19],[w0,w1,w2,w65,w13,w22],[w14,w0,w1,w2,w65,w13],[w14,w0,w1,w2,w13,w19],[w14,w0,w1,w2,w19],[w0,w1,w332,w2,w13,w19],[w0,w1,w332,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_15 : LevelN true s2_T 6 s2_d_6_15 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 536 [3322001701741657407,18084450180080924895,18115975295666195293,18300622702821439128,17989874246102282125,17456244484815694733,11718910628762534942,5809080534452838895,17515307234395161311,16132313821856336461,16114317034394680615,17587732973494336965,16140758096675827341,2232877078726702601,11383140388695832361,711499050901954464,2494499367061222749,17656889630328293855,10228083368078510477,11381178578367995725,17517278448625590561,3850010583029725726,16087189897580675567,9075497477230951044,2231578828451864561,16079137027021206089,17230693970926763704,17863773721029891409,16096038761411851629,17881857832901342985,16105327427070157213,17848220457902209305,16132349050604208541,17317219038419353369,2389686442451221069,10515836487461636063,13195251372722680691,10230571000417361652,17256265381020037001,17935901014248885137,17935831009118330413,16087594499242446477,11382612622611182889,13948192988765054594,2231043911518396150,11384764998084391258,3313808061174249426,2230043910120791970,11384864424572353477,10228686164964011779,2233550252796338126,16072095822533033530,17221943023161439688,17526284665138156961,7178170845095483934,8727690449090089455,13145426876977024508,18098242467093485791,477926873740833693,4170094256911196655,17554466447081840124,3598242657357701615,17358826237528956709,5323081353995196190,16798140093343082019,16121622157260093033,7250221920633682185,6942895820398260070,18332499278928408350,1038442412662286878,2472307123873794527,2438381873854908662,8799747149776854514,3017209036199792115,6476008734394195444,17755857279321251568,2230127880999067627,3327584843269553433,17189671230829384175,1810161134749686239,17250548669010550525,8799740464562415521,1537796613531623260,2229433681114061279,8021849196144316810,6149086108008247643,8812977272536998383,6308963884945807327,16092835423837544277,16093207913983507432,11382182432565096488,14239807205696992690,1035363780220542773,17861083062824032735,7628906908456754683,3017350873191194099,17861099418064952826,16102231194752114523,3314158804083276616,9574534464212754400,8754423283317362172,4188051034943187167,10229171983109692915,10515856261557837741,10231262910943387607,11382186830673338114,11384090367648200038,9074987578257760214,2231140123316707192,16079154617749732345,2229801744635654840,13011443712341766666,17750971978696552673,16078288211601735821,6314591775997628712,17861083131543505375,2231703073234493179,17709171859404028314,1475456259648231069,11668659087594584543,4746583510766575497,13051143948183023103,8781869318758981428,17235744298787020536,17435932241761104033,8709738074465384990,14492287389316713974,2232512039768682298,3815427387615542121,17232054141675584623,10629039613159925649,3609880840004991455,16129534258895550943,2232500298585144953,17819018823271906170,13232120812228805789]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_16 : List (List Nat) := [[w0,w1,w2,w65,w13,w815],[w0,w1,w2,w13,w815],[w179,w0,w1,w2,w65,w13],[w179,w0,w1,w2,w13],[w796,w0,w1,w2,w13,w19],[w796,w0,w1,w2,w13],[w504,w21,w0,w1,w2,w13],[w21,w0,w433,w1,w2,w13],[w0,w433,w1,w2,w13],[w645,w21,w0,w1,w2,w13],[w21,w138,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_16 : LevelN true s2_T 6 s2_d_6_16 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 515 [7646817370965167602,17279623416530935547,11381202819935791777,14020250062150300184,2839835066480632303,16092146115897041391,17449088972147794825,9077219351961142557,4867813689743335954,14601215051771617874,2230593392912994799,15754136655096009112,11668820732962054639,17349025690848981515,16125312169475549341,17750470234842398089,11668645910605040158,10228670770492339563,17265268214697239106,17922671712623623073,2851323245869617821,8799750315156217334,11668609626715692534,16121283510167085739,16128113671308964391,17447552845460927016,18012462234220845965,17285270511707741581,16326093811865350545,2230014223275018719,2560823406813377690,3744122561600659951,16096698384453638623,11087769433806533944,11381696729376759543,11087857837775384473,9952668589960568315,17386673932126539615,2158261304143763357,5035015922047442709,2854705091397647867,1792400293140468207,10229139912952876531,9862768344928149318,10943565185376919282,11384846829993123672,11382026302038597378,17692988121716553108,11087613354319256094,5892852298091983134,16076840351420864735,2222771681482374308,8781759098109500949,1249073655067565846,1200737038861091807,1344851269159281375,8781803537684474335,11668644794010803702,16073669355701395420,17573219454221758612,10228016327664437133,16083815869552914821,4907900999482754393,12240672315415243231,17675689415896069194,5668307736068364557,17608245460798070532,4818662535181171357,12240574578787950152,11381884744878431741,17978136194852445995,17562313672342104669,17778487078299847581,4818585849780215677,17796219854394816505,15850773890216155678,16105704097918602143,13519237332667791801,11952549416543372767,15825082540900711934,16119213178813856223,17489484989188666515,16824869538841683037,2231509559218413298,16117998164988864746,16203789409934767305,2229857840958750506,16080324431231974225,2448303367766601993,2229977783041237487,17233220646309064755,18287393226307390481,4351022583277550110,17355147883258374111,17239108615007051165,17600284906561519521,9051659577723215261,4941538562948718420,11380847623976573407,5351084862321063085,16072324510746891550,17348110976027587257,18003666784723676061,9034765438821595741,6967613902355814879,1030734837645702575,11384479320513397471,11384140944456414238,6770293286527692590,18105278985697973740,11383121698251207906,16118240128335304030,11383105204290189033,158]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_17 : List (List Nat) := [[w138,w0,w1,w2,w13],[w15,w0,w1,w2,w13],[w621,w21,w0,w1,w2,w13],[w621,w0,w1,w2,w13],[w21,w0,w1,w2,w272,w13],[w0,w1,w2,w272,w13],[w646,w219,w0,w1,w2,w13],[w646,w0,w1,w2,w13],[w21,w0,w1,w226,w2,w13],[w0,w1,w226,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_17 : LevelN true s2_T 6 s2_d_6_17 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 506 [1382033679010500080,1954263928976196319,2230831160342814449,16127001028160587393,7039670826713419241,17443812967235826159,17258270887602512158,17380199494145068049,16509902480171123757,10230481665308040948,728209820001169583,8042848803016210911,18005357989594247663,7057052233986940664,6772824361702387532,18005338112694804252,3107202241601183229,18104199264616967943,17249331161886318429,2880763478661403119,573961518196971248,1055846712152619039,18402023571941839327,17412568769916596510,8209844306244025181,4519114768999379112,10943521793930683871,5074988082874973695,14402283626634505715,5613208020122541809,12534716277338451444,17604762208016457520,13393500829333617757,17801285729663967043,16092646445286719661,12535015177905372151,13884029250365224096,10655311363607169759,1273938267832626678,1738093802951940831,12535079473093730096,16096760019544043329,3826616808563231237,12534768654838274783,1936349892768445569,16085480040566992377,11385005161776544794,13105454703445663563,12535500041873661681,18382250383921603712,16108353317446319197,5616642807016848631,17377947314764222443,1027430804955983836,1971998112734041567,4911983752361342943,12535033637140344308,10229225812257005426,6770271295523124560,5034869549666787165,2230982201537011455,1563293353413403434,1197384391953427167,2230507903974579958,12533582496495695195,17268403988788801299,4242326742022665649,4571126267106762486,10661773899067420520,5502834591554888175,12821711176356870879,16075231561766330196,16110411567390915386,18247142884189891961,3093979434218612893,462497404331093760,16194488989247299692,27300452548451824,5395071208102407669,4948882465783885299,18122208609039592944,11042246735000724653,5395136960529976031,12535198512250723834,17330746303329726433,17316539226394767709,16478097560886559917,6548221411202463711,16099134950202107232,14276114731761335257,6655756315204017654,2230673444965113652,16131750904756894059,5617205756987047911,6547976220231327739,3868026900328455666,16088016058237935092,12534743580452713141,17682730770421990485,17642252880535975341,6510761786187144541,17956660358386571999,15671949997890274653,5238231473915124447,16083192230132101615,17539464393137192696,17468019393210845982,16092473868109690541,8210018904458917226,12537611377697878842,17512724270234595158,18372399489009239582,17561415088024288349,12537310937351164077,11384477667511951302,12821565284906562426,16071005056068087657,17237437358638231930,453956819377]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_18 : List (List Nat) := [[w0,w1,w2,w65,w13],[w21,w219,w0,w1,w2,w13],[w21,w113,w0,w1,w2,w13],[w21,w84,w0,w1,w2,w13],[w21,w0,w1,w2,w13,w81],[w38,w21,w0,w1,w2,w13],[w21,w200,w0,w1,w2,w13],[w21,w0,w76,w1,w2,w13],[w21,w0,w1,w2,w74,w13],[w38,w219,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_18 : LevelN true s2_T 6 s2_d_6_18 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 531 [9291523921615463695,4277840915785735666,17453825627738480374,16079901118111543079,7556871719968777256,18170547985332117246,15195086378810547954,14258203584692231935,1108430406376910331,3017242950053546463,17238268575435845477,11381293207992314785,5165060870619329079,16852264724685500911,2229458501643443699,9124838123932419355,6817885321973113327,2229534836251107056,7544074073558348278,11195371387607845087,16140047542276244959,5479507412532523465,13573276607949502943,3314467766031069679,5617768703294828451,2232015062645731132,18346291581601904425,17760753273963341342,18418349153623963565,4731909894634969005,12330569334939794930,12537593511994400499,13776407833752494071,1129099460364661284,2229382003984883515,17525104799121338715,14443588334334216990,625425013142067423,12420352001307787999,4084189992160692959,7542954927715823093,17637467735065121247,16088386146188340045,18346291581601905176,16102811718410808157,12536485205683075210,10006955138818432952,18054657784325647870,3089295269208062269,17861019583561539327,16071568010163817968,12537708960262517146,12537606707319010361,12535095423707246409,14186203783851532137,16102227801712209398,16112100420573065463,16092116429073373850,5915230674794444025,10756093904010885855,17679776593891946277,17853640654617534750,17358557819173173677,16088368176857201069,18346221625170418842,10666019987318503853,12895021608484396885,12533987114128006645,12312653960098108714,12535113014041030131,6153593613743838570,12535152040800656880,18037725014654842131,16072880511534861389,18062495110959290538,3246524242936912670,17805789781132701474,10024719729722743582,5140113033030237691,16092537910782195759,16130396268309464418,16092383945599876778,12534286180330369210,14186256560392888169,16101910930298351097,16090145371081011703,1954267842462303674,4971536311127569486,17230285362406777327,2230201787643569585,7759127004157267595,13465561378311613940,4743943103708323657,16117166956134195028,13465532317948660666,4399453589096607229,17940615825689790943,7501554262941338205,16942243602335444470,16123781604454178552,12534585247778337716,12535140775031398220,12534780749490610012,12534034394063434955,4944017741958209420,2074716579823274719,17244197138637819381,14370405878715146161,2229528290568707840,3528007906537441019,17338772732865801984,16073006079982171678,4242197352802093561,3312796509177507845,12533764318488027347,120593921531725]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_19 : List (List Nat) := [[w21,w36,w0,w1,w2,w13],[w21,w16,w0,w1,w2,w13],[w21,w16,w0,w1,w2],[w21,w16,w0,w2,w13],[w21,w0,w1,w18,w2,w13],[w21,w0,w1,w2,w13,w22],[w21,w0,w1,w2,w22],[w21,w14,w0,w1,w2,w13],[w21,w88,w0,w1,w2,w13],[w21,w88,w0,w1,w2],[w591,w16,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_19 : LevelN true s2_T 6 s2_d_6_19 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 519 [18174240620879010527,16076229988665216269,16084490481288739577,6043568137761125946,12514926408077520374,15771399244276615903,12535054527869332987,3665927545449799645,2230562394211044862,17359932980350286843,16086486177848172205,11382514765235352810,1936398029665390349,7700917533007916537,3311811348496511258,16122233510293069652,4940077108968749034,17390051771702399455,16121107624411224909,12537382405611059370,17816498372323962780,11434064374404332125,18224624852163816159,16140529424916274861,5109860772857465111,11650236325687961055,13163445957003782879,9075069556062399985,12534356549042560847,1463579675910402367,8853901623930904385,17724724560805801462,17686337190656700333,17864054990585167117,6173860330930032541,18077304141844020725,18077262184716414456,16104022205334740858,11381625260259277733,8455377106174140272,11808189312423392599,12537452775365123571,2231879820635660271,17688484528225466235,16117342887068300445,12533530819667295878,13687733040443940632,16095722096238130192,5574878046560025066,855496122057479647,17248498360438611794,17681531392759262321,13183519704748066733,16024352165268156261,5618067773786812245,12537910444895494076,6143118750538225049,16959982021255695327,5036060077278014965,3512234914782514143,6771456568611037013,10276640317045335373,8967212127244559839,7110608951178276341,1706295102048415221,16092857414121008629,2159381324287047514,17462108948193796005,12096469029112569650,10929665077318557174,855496671813602015,18095176102068334076,16194378062523969020,2008588657485712885,6727806148232199664,9934753547256663007,17678303496931046734,3057370200269995421,17534135876248592211,2008419864902186925,16087348205034659666,15411129955069023515,15874624015275259218,16924340103348201439,17806071112667172443,17282562788870274078,8586991150582185889,16094090385164447223,18175154790107903735,5340107333469966781,16092844688825588703,5618912195776475659,11159859051214004204,6606210740718775802,8033858466902549983,9276836940261157599,2008418636545441269,11668638351469166076,15699543481820765990,18112912165217148412,15109007249505157615,9632631615514946271,3161356247545524719,13974426368063839984,13974479144552751012,13688457830799110100,5899501510698196864,16083864934956674555,11383032638631442356,12533987387514675104,14618679640169570232,17226601374494170875,3161264934368645937,17805592313962684184,2029962015844402509,2102018902637928193,8206110604606188511,15908343]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_20 : List (List Nat) := [[w16,w0,w131,w1,w2,w13],[w0,w131,w1,w2,w13],[w532,w113,w0,w1,w2,w13],[w16,w370,w0,w1,w2,w13],[w370,w0,w1,w2,w13],[w592,w16,w0,w1,w2,w13],[w592,w0,w1,w2,w13],[w16,w0,w1,w2,w154,w13],[w0,w1,w2,w154,w13],[w576,w113,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_20 : LevelN true s2_T 6 s2_d_6_20 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 498 [2229875740264021489,13689631008163232804,639301750215466755,2575479801377820152,5107000347015365103,17367883409311342332,18349881245522048349,8133227277341973534,11915945599782976255,1269442506515681775,7923809499405992431,4723708965508718454,18031251341299481311,2602782836531573693,3598131400264719868,6187899012538294073,2229857401289826085,18247423741496600491,7790931534075323325,17465224826333765111,17459293660610835230,3752042948961750317,2422358551653731295,2230080893941629423,1292298070486023788,5845375671512850364,13974551712508944123,10230039936334814999,18077271530522861440,15329686109443943929,2229887080039599071,8209824059768316257,13974426347555992088,12088205806693117831,1307489608576516591,7331285543363609567,16106488491415564850,16071308503370572401,17300019274965711446,14394048737055813181,10416252099872932335,4089813500484541407,1316986044523830239,17400500970545683953,16115588037956724157,16094371862540057767,2159363834209333355,16137908133268681015,18250520242541162935,16118292846189961613,12406922125372158571,473756420934689008,17308478988759461661,17322741878501661309,606824275897658142,17346759585448196175,17336626484581887795,18001977388411377197,17338281011981186334,16069578077127843568,17625997060291296363,17328690242080054302,17457886367332211742,16119911348512460941,2230825389343503227,8925878855578754460,17408591727819480855,4314196087376254573,18121322777320087313,16100887353653053373,3395287368790316145,17392638478872198647,17549365643728328893,9736498152889608478,2230715711662841721,12633141286147061272,16101365589612269043,12402615644107699595,9853298860718233374,13974427467657240435,1875994483059580903,13974495679267699679,2229676398954540811,17286062188236042684,458792606498530929,13312070586931066847,14464987693491231199,17373042309295693585,18077219853402367085,16134354537245700379,17409754459275231115,8989110087492552301,17750338728279237087,7329572433897977118,13689179383609892598,17249377970038759225,15835201423222467249,17986215319524842463,13974496797585951774,2233393850955462204,14308480699397501644,9934933897256312566,16114035591920164596,17252822739349010410,17342200031711557745,4232810377927137981,13974613302071045087,17248630373135544284,17558373705769709425,2479638343030098621,2229897319240838351,15861381164886323420,2656031909869264626,17452501823278051823,16091959976032126397,16139421116138465675,206567309715057]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_21 : List (List Nat) := [[w576,w0,w1,w2,w13],[w16,w0,w166,w1,w2,w13],[w0,w280,w1,w2,w13],[w16,w113,w0,w1,w2,w13],[w16,w84,w0,w1,w2,w13],[w16,w0,w1,w2,w13,w81],[w38,w16,w0,w1,w2,w13],[w36,w113,w0,w1,w2,w13],[w16,w0,w76,w1,w2,w13],[w16,w0,w1,w2,w74,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_21 : LevelN true s2_T 6 s2_d_6_21 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 516 [10655286202617019890,15861382925874085366,13537695332889771515,13974667178142318070,16094940240090624782,17448666750959679883,14618438472951815501,3626167074485480957,14302856116709407711,17536942041508601685,17285587166006545597,18256431769680065985,18399138637979575661,8925907015313621389,17248155380437753597,18115482048014544321,17238862324167592573,16075139237294311105,1267321272826525367,16101718726681391599,13543955616353875542,9335382958020852927,8560181599817497311,17838607889245653983,4583747379275992253,17398213734009704307,17602002378497682765,9831903278851403917,11294460293564644855,16090659909107719927,17819582048455556555,18261946938745617438,6805483835151556029,2231492323271754223,15843575261599429804,2231372803145998068,12535077828265115352,16077215117025965928,16075020628213496027,17419287776743848667,2336276354177143741,6638018757411652079,17228166272550825772,18093456873401293249,13974559425998653214,10515818253310161758,13686743965266009892,17909723841865576787,16092889770092373693,17864581196590052454,5618365740825571195,2230784710493204365,18422852779830604361,17837315227838609182,17513688597283178669,1516902729453133245,1383149831940700864,4314399780891021063,8469264824748935038,11461225489888680927,945464654981699449,16100909487833816822,17430302297966473963,16102490372884086461,6443489032197240043,17014309790603066869,8209873477075476211,2232955416871690017,13688379766671799960,6083783548701898558,16996460465242090997,13744407225457098233,18296963990166328799,17288120489350262461,18149364377728278993,16093456484370726384,16122026098372245200,5746016962702013179,17797064594468240351,16104518194598739901,5798998044437317478,17014310890115743221,14870312328902852084,9132727608079512031,12312654768651238367,1090363407480905560,1292290432520614714,2230169654527144726,16749431496541926189,3903810490372911587,16084655680172924659,13687301610560241256,4223214327859765206,8242132431544966111,3251300841670438707,17279816960680325936,18405050567852291777,17390895920210456781,14708461604655063181,14839659032749022962,927584078160256848,1521928657295166968,4404236786790178289,7308769629132234482,11650241704888110303,17587186698139000599,18306252719963562125,557867550008013005,13974407121403339233,17373883582094896927,17372502654568917278,7052596823874849310,17370696982118326038,15045947126325518797,17373042311498167521,15762025940917371341,406604388032273]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_22 : List (List Nat) := [[w38,w113,w0,w1,w2,w13],[w36,w16,w0,w1,w2,w13],[w16,w0,w1,w18,w2,w13],[w16,w0,w1,w18,w2],[w16,w0,w1,w2,w13,w22],[w14,w16,w0,w1,w2,w13],[w14,w16,w0,w1,w2],[w14,w113,w0,w1,w2,w13],[w38,w84,w0,w1,w2,w13],[w38,w84,w1,w2,w13],[w38,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_22 : LevelN true s2_T 6 s2_d_6_22 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 541 [6421834332699630815,17635825050763447797,2653164865286393118,15127385341822094835,2230392107465105236,17593558168589445308,16094226771399925309,14690554486576906619,639229834772749817,16078608018272083727,17370996049326239788,1249169542179918278,14839698107263381999,3233322395262574914,17413095353097571829,13686968303362356413,2074997455394168793,2229811256669738719,8272532982104725325,8925989651785198815,17833250882194632563,17543639440509237022,8776423792862786387,18262623670180638519,8803657193216222813,16996430018910820831,17977208016011771388,16100709318607920414,8619518047979270168,16342991107568139199,16103249248592776695,11384845729098756715,17824436923253356532,7923923848606971678,13690533710783182693,16099451636163737370,2089232482256680907,27566089524762079,13249434234513509879,13483487124399431160,6259860390374391280,6710069037108547062,16104411705204612860,16106228992915144204,14699517048855066412,8305182884847674335,17250625772135414751,17782215713975406529,491437183735416606,5070489620027904495,11803355984388798431,18103590844106611167,14109203338213303405,16104077179146149617,13822618162456067388,6664763660497571324,14843507988392440719,8585213225067011860,17362467031785225439,6149592659315909821,7922815540882226675,7340594842355294132,16996351561950789109,2363822438650658292,16069562505579153119,18387317111658601450,17603690729788396493,16139913661394146509,14841978569865688908,5539323835306532772,17640034921606335996,18115412785075465439,16110992128726790845,8331078944042840939,17630431425704393695,6682771115103214622,17902616763426300383,16117624362095318365,2231843539321223863,16135761898747392955,16110732592810950412,15740625176619005996,2229901720831926067,9015915620804538316,4214558857861656376,17526164697048882931,7475399188989301405,3867430253438164787,2890741258585488883,16083229613525263839,7862986861172357657,56244344866004746,6692068077262494943,6692249875219074552,17297583859966013451,30644554560431565,3949078997685595359,3642832039015613936,17799471333662313968,16070452671021078221,17900927841875199596,6587886262448854733,15478292230991801567,562386371554995423,14841374862472629744,8997989530388455254,8598910441741602293,16109508875746477909,8997942494584830332,13244514891376697082,17915864355975232735,16134090678683510000,17291515750698057414,17349256265358949393,9785742162945655437,3949078997701742069,17405531888788143327,6182982639048141005,399940024315804063]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_23 : List (List Nat) := [[w515,w0,w76,w1,w2,w13],[w84,w0,w1,w80,w2,w13],[w84,w0,w80,w2,w13],[w0,w1,w229,w2,w13],[w0,w80,w2,w13],[w591,w84,w0,w1,w2,w13],[w73,w0,w76,w1,w2,w13],[w73,w76,w1,w2,w13],[w73,w0,w1,w2,w13],[w73,w1,w2,w13],[w825,w84,w0,w1,w2,w13],[w84,w0,w1,w2,w659,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_23 : LevelN true s2_T 6 s2_d_6_23 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 515 [2230486385824419316,6625723413857321313,16072170520965881588,16484287391551408780,3808019936166409265,2229499304059133764,4485005797996032445,15127428222768894447,17252113625671397243,17995573709110204433,13627606312156839198,17224987502142365436,6998295205513310817,15478300846990151165,14842066528581177839,16103918849913647017,16130150001307154024,17801266937022316188,16631213426225404045,12474678210480397535,16070674290323562238,17222799474490732972,15911762621451189457,16073291128116158199,5948675331764194162,12456845303836647152,2231505912566828538,2233131067425816269,16097710014286656989,8195670663700639898,3598142602596286943,2229933129941245908,11552277397251236101,4836569842439509983,17233511190806339326,17454771223239062721,2791351454453718302,1292495236943958511,6770142925389296300,17995504492307483440,9620233516745985310,17657733892585957599,2232693784324312109,2220819565814020283,14840465914283872751,16100036543107620827,2230070024134848716,14841087965292002029,10228299137890250572,16132687643609788274,2233043104918533580,2231758875605729229,3312893266840383741,14840202031500287858,15127570042831298508,17349763453120610415,62169710881377229,1288228839889165535,4453482636987589599,8102078868720831984,18436926532453614592,3761066109591388205,14840310071355412975,2231776469721411437,14843737789529587726,17242590957692313576,5045685004101005265,14840393977831001587,15915665892728168365,14840923311195365117,17068377390681219053,5678462903866281457,17135623311904337119,14902955467335437535,423275890193215983,17558323214278325062,16109039381865524941,7553081356569233900,17068444593494609395,17068447892032638460,3444675358384705023,11321755136850918623,16089154608280952631,15123632038841628940,16102358711070082032,17270915278090534258,873564796988984849,17295531138705389903,12981903671918541,3666475178729864415,11808159839680329152,16069694625367334653,17224413559099619029,17297972125379853649,17365825183211839437,16078094697102246109,16093844093655709324,12536095976869199836,999588964393082763,16280480637979254261,18152285901528682482,18434674706266165469,16118627132403313725,15994407494539410445,9078109918175817696,927631219790241603,1287449079599652346,15992285227444855279,23043513656475697,2229532375079182831,16077304316032388926,8134045185736569244,2152599529309987311,8133624941828321290,17223680261990872832,17995573713673599953,17590531231582206669,2152444773833117214,17272344637572505081,2657669085871940833,16280289322963988975,10889405332416684100,1715307536873283056,16847385860871873007,1040332810465825263,7915053395423]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_24 : List (List Nat) := [[w0,w1,w2,w659,w13],[w621,w0,w76,w1,w2,w13],[w266,w0,w76,w1,w2,w13],[w266,w0,w1,w2,w13],[w36,w0,w76,w1,w2,w13],[w36,w0,w76,w1,w13],[w36,w0,w1,w2,w13],[w84,w0,w1,w2,w13,w81],[w84,w0,w1,w2,w81],[w84,w1,w2,w13,w81],[w84,w0,w76,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_24 : LevelN true s2_T 6 s2_d_6_24 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 527 [18290489350321177055,7365601265275909662,15993193905028538102,17460293162428194626,15993740088147393822,2230493610244890466,423883185298239054,2231194750866022895,2232709954070769966,13687735452848485000,3305558228316386846,17253059134981283581,12367429224279012833,17797098924978957814,10800176739711403144,4951111784760209220,2230210207608489279,4165254356828901003,17068434697883405812,16088013315367968335,17524038539008669245,8994233770172181965,14186883848406121951,7925887975883776495,11881040714704827542,14840659157321643075,18221351671692058458,15127538173927738864,15995165056842198937,17632118062731719859,16123975144881218525,4946040879935585597,15996290956597786419,16070213422974695411,18097960746564415821,17232142116407193886,7922761792986021489,17234640212858959835,2158701245428635761,7057053058676744040,12821684977273397072,16088227824230592459,17250156530458654029,17687570306956232913,8627680803546968717,17892202312768114143,2230152499627005149,4166374020174787198,3695170436831768371,14840319417196732911,16086819246655271785,15830697869967571948,17557795449271873331,6764179813926425053,3557244731851207488,15992622979126649327,17391546277540655941,6187366620700018141,9646137959444274655,17135624479068245492,17968763558884469983,4867862312194647517,15993593796324020719,17640903294268077249,15995113605198501341,4608833821127864293,8003726801999093560,14564344798670937596,17540921683894509053,7026160027026015965,7556825087579591791,15993810457143418622,15993257397368708966,17264780000077148422,1699791829843552465,2230274528302454239,11154840756193415326,13708384200561709551,16280410269238288879,12821575369677528915,1865034653621153779,9358262193242104303,3899835617093627383,16942259399227047411,8234495420915326707,16089252534282609135,2230385585530204792,17770675219919205534,16071057885062207533,15993265099122798973,15996115307294744391,16280437602488213367,1116012302876860665,1017515182222974175,17225738468523384571,1937092144765286113,2314914950523052527,9087973287856840736,12546745428480613879,16280383880950242806,16089353706908099226,11303891776520201613,2232675041436945912,5107626781655923486,2231126929061060343,17347336898164489902,14473991675815509534,17822290248190386671,15993786125751074334,4169760776382177049,16107069047616696149,17582207835864691820,15995869016692219891,2231530176935489641,11082783509024034301,16420033883595985391,17528821117384269564,16280298502099979806,17234094833109430024,18076568211504958673,18266001066605666253,640055713740275230,6764260207422460399,1936392662455606777,2232534030465757046,2514353053]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_25 : List (List Nat) := [[w84,w0,w1,w2,w74,w13],[w38,w0,w76,w1,w2,w13],[w36,w84,w0,w1,w2,w13],[w84,w0,w1,w18,w2,w13],[w84,w0,w1,w2,w13,w22],[w14,w84,w0,w1,w2,w13],[w14,w0,w76,w1,w2,w13],[w75,w0,w1,w2,w74,w13],[w75,w0,w1,w2,w13],[w75,w1,w2,w74,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_25 : LevelN true s2_T 6 s2_d_6_25 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 519 [2959409319972797663,16280253979397102815,16096676436179545888,11375823751354936198,13609630258051014135,17351840489302585612,10240889569783434782,15995833557843844849,17247909089644830681,18338058985182031073,17405883649544407261,10151658612346629662,17486878492333354463,8709813031035972894,12528811638309707255,14852578748236493828,14841855422583676669,17585960537784442799,12528790426921066014,12534887887400738555,16099772660584406996,17707273059798282669,18220683412465760717,16089054684137849053,2230053531444703661,14842560209973280157,16092731414390693688,16130154368469958525,15993335469126458205,14839550846328233803,17360780555309670395,17486878155797924829,17819298938736282589,16121723360099933149,17649078039337629816,16124590855538309069,4675280773419310236,15993288200806392303,16124538080436809602,14843457410925721453,12528897469022330743,16103146167245610738,14757724151761826956,3486878956129480567,3095955063340236143,16280463028745195319,16070952806725678933,3593299724693634749,9070060335672823287,8713936348603424371,16102394921607264479,16102921662261785293,16130994434348085436,18171495614672469987,679480073542647326,18045394782911395446,17158432616198209054,9078392765715193594,17677892835655937923,16280235820274187806,15994985835636322270,15993543549630603132,1043091148300476300,18072346744539262431,18288518907908046045,18360576866482437053,14834707019997349773,14839766351670861305,17573024640325705499,2440378212059958768,2231519175440260919,17464360345704264523,17792348808590366429,6308965138008725469,999229354958711775,4178811535686233911,6859994272527267572,17271271513480492085,1025798302172692449,14840254460182454767,17523820469597102076,5900782939795475230,5611349749529591263,16083354760017075705,16073769153417068300,13717396434589913472,17280278715757096806,17842662697069436897,68098861981171230,9078982103766106591,1935948613749270054,2232857560255028703,17586309099184651518,17293222230886435293,17291814798826107121,16086538954456662257,17874539509696099053,17257474874752851677,17345891815360884977,2230636778744045408,7205599988584218118,17352914133916254543,17266482081255326335,3598921180292059633,18123293320494051823,16168467711829002285,8709683631473385967,2232934526063447546,18275008058815872781,17365280997718879965,15482805006028513054,4530052842566974943,3219502231788618223,17725569242519051487,1982111472539365341,17250517745280622321,4679784481311097297,18293428455530951151,3395428236882075129,710991007355166195,16077566854317416182,17394733478286589949,17433279066003291309,16096444370744434498,16091623089027019534,1094127256804914702]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_26 : List (List Nat) := [[w75,w1,w2,w13],[w0,w1,w2,w74,w647,w13],[w645,w0,w1,w2,w13,w81],[w83,w0,w1,w2,w13,w81],[w83,w0,w1,w2,w13],[w83,w0,w2,w13,w81],[w83,w0,w2,w13],[w0,w1,w2,w74,w13,w81],[w38,w0,w1,w2,w74,w13],[w36,w0,w1,w2,w13,w81],[w38,w0,w1,w2,w13,w81],[w38,w0,w1,w2,w81]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_26 : LevelN true s2_T 6 s2_d_6_26 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 512 [2231831442610844687,4548347203757666326,1071769772336422641,7917138968516292092,18293466594840473087,14618565153418387199,1291952683507371508,12528444887423655647,17583212866163301873,16240527752675851806,8877139218677599731,2224526698861006609,2409968898518675221,17267348455834656498,10515327344836764657,2320232258435538770,2224538057978420773,16078626847530606378,9948995982252465438,17433418687047458594,17678711972460359540,11669371295928293150,16491950396282704367,3377446686615789354,2232465034759315186,2230740729936607823,17677868646739606863,16126789888742768317,3035109339945901533,17955534517804146399,18171706900552327917,278964507939775213,6988603516871896854,17145488769388719601,2229830394510761938,17408085943804360543,2095125037295394631,14419961833340495839,17572796718949237215,9076783080596184827,2232918033548500756,17147136581239175485,15996396510605602754,17272977955520114954,17539232894104487409,18202106892144170621,17815923077262989741,17397157941406041069,12965297636505726541,16424052174188461791,15987574708989848543,1292361508841184764,17500620842638761963,17665895055759448029,17433196040788571117,17677278209062858630,2688331514730147614,8007109105634660063,17148105252201766655,17433193080968962035,5683477781221072679,6187933715893526269,6232401749619002874,17199792006364350431,10366708539713638895,1580192200421691103,13254638193232469727,3453662701987753439,2232746509604766191,17148737473927314015,17282811990270668629,4314993091614332913,7412351449063485935,1089577673882492639,16073527248629473013,17260839347149468974,7835101611807459313,16086508152696599023,2420102056386689118,283148445990380255,14841435683625574129,13681750735071403800,16075864878987677168,7173986776387548118,1107568737013030623,1184129762905873887,7989272755294007007,17148457369358769906,15996748351381888853,17146398808865955599,6836279301466152802,17860703752787783157,10875629665334955487,17477590093248302303,13974482344199819038,17482726303782395726,17268452392418895341,17710104223550504417,7634146618483529453,3377666657625960943,17445149586855816701,18131244655971372589,18342562086526951198,17829152695709034477,17752872684628123422,2296271275682533150,1890932606454787551,12168504361843092977,17146203099928588084,17247780380737402215,17146700968863533809,18266282695815458743,17146651206304720877,9075734972684099575,17676309644359718246,5683362611149996269,17145642346231688698,17612697449114064168,6408042040838370765,10294955583407189488,13551875760177343992,3949078668065644635,17680814493589798623,16077531770519521005,18392383269341638141,12708256852205]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_27 : List (List Nat) := [[w36,w0,w1,w2,w74,w13],[w36,w0,w2,w74,w13],[w0,w1,w18,w2,w74,w13],[w0,w1,w2,w74,w13,w22],[w14,w0,w1,w2,w74,w13],[w14,w0,w1,w2,w13,w81],[w0,w1,w402,w2,w13,w81],[w0,w1,w402,w2,w13],[w0,w1,w2,w74,w13,w793],[w186,w0,w1,w2,w74,w13],[w186,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_27 : LevelN true s2_T 6 s2_d_6_27 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 526 [17227604614225391089,17433171549592950993,17852021468885344091,7056878898465259294,17374885021972553648,6764179131294892781,17425409881680049680,15127337767261015213,17371402868625432488,422761507612346861,1565070775151088111,9938865458662252255,16082035356848463583,17316023027119496957,12652561845553408733,7163804168934780774,16076617975890632547,2233115674248346502,17518192174584233132,16069386565027057629,18329403070802227682,13195257183106330398,4223847522515414801,16123887156664660463,17145396058393539612,17250540216342470426,14924637223057865425,17535362143027326459,17014308458349978525,17146998038187113974,9160030228304586257,17288459080086253049,2231118953196206561,17797365839157918568,16621359015952178974,3310690183750295280,16634869811884454383,7405767094568840688,16102745740616294895,16134970246546022574,17372665111871618235,17419606673247952670,13686984272923012077,15993912985553198950,16347822478230216559,5683441497291366130,17433212596819193331,17662237938352710538,18009323915947322654,17683030855359000422,13974527540164126365,17146662692114814350,17662820798898823051,6004861748410248990,17678369215648782367,3436791136830416414,17679282617005211103,5989470123463794365,16092828139621969397,17146150181189932478,2780655380071314907,16093857295070355951,17229912286046319517,16997129376270097393,16279940834403532511,17433331842567696879,3377631473298235314,2229885786185330168,17230481693315782879,17678240554517733112,13537577818215562477,10294992275741023994,13712885352057347578,17712340636236210671,14932053174510371981,12821734455328169788,16102583036421272383,17553889982092801742,17928512894270422558,3377473217356693278,17235732204271623997,16139122001143859585,11381549512328691435,2249538251338997719,16084015764517887736,17279166026674469806,1517395414043581937,16129345124548157169,18383395835005049806,17146858964620799764,17412765465241327274,11382034347079692062,3237515866861003256,211106021535243761,8209799394828017375,16076704937268928475,1434149082328134094,8137430645467962865,12893229928890572511,17766101935787101919,18131174529675774429,12618788306870548973,5844808058894491386,17433310951836191199,17146293258890900895,17146856205708031309,2231497192633136493,3598205119442672586,6655754253631223278,8781837776609222389,2160717503088156509,16491954640075808537,14636404707706699260,17146703162535493111,17433202083162349447,10229192620762914730,17147205851980625156,17649359505977111898,388894]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_28 : List (List Nat) := [[w576,w0,w1,w2,w13,w81],[w84,w0,w1,w2,w13],[w504,w38,w0,w1,w2,w13],[w38,w0,w1,w777,w2,w13],[w0,w187,w1,w2,w13],[w593,w38,w0,w1,w2,w13],[w38,w0,w794,w1,w2,w13],[w139,w0,w1,w2,w13],[w826,w38,w0,w1,w2,w13],[w38,w0,w1,w2,w198,w13],[w38,w0,w1,w198,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_28 : LevelN true s2_T 6 s2_d_6_28 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 502 [18442784882358873890,3382484996763279071,14537044719250121216,17140451851295239970,17483798327715618600,16080871986524681453,8997913135459279326,14841820240193532920,12396196319573700444,1292509805471781359,3305596979539734360,17573590188681371125,2231408404043821551,15425373010233593025,14839526931324767728,14839579360173547429,16089916674045572999,17822676631196463293,2512436291000293517,18005109959812132319,16126807455907503878,1143597568390860254,17212492715944577269,3381622789841567745,17212563084674330335,16097780352603260165,1161627372963693660,12091598751789622495,17212667692894388975,211388819630386679,211615229039009553,2230564805243236161,18180761709202768047,16140599749167245005,7989139370861920510,14870309820638948848,5904014679346880341,16080861265468186389,2339584222126089749,12821621360008270319,17460435906843243164,17815998311148784670,9075141509666005341,17276162144553889543,17146891390684429617,16104852444309025391,13245630770991540478,12677053152457490143,18207481860406542831,18230254357066685663,17296356196129693677,18365398457435351181,18298424211435224575,5616303196006731808,17294965920283619490,8141927610182488317,14839612758001455071,3384873895517613942,3174461621441330432,1143686697600418543,3471987308831505908,1143862619500719858,17147227084493434622,17340879399480848216,16093874915347726532,17919223684040356127,17663082223511745021,1292257500562050653,10583375494715142046,2229377605947126775,540193627539703937,15992326227681541007,16072837098387791770,90123601951258655,1593975721388585183,10229795570039791348,656715204622479496,6692107166314815199,2296583823953489397,15771487757671079676,16284450140980366832,2661635352023736287,16069459055255478016,5829854731259806511,16071076437075015391,23360173307267343,7845078000262213107,1166136461299666424,18298163781518294512,16115196638799060802,14841665208752928303,10295207230234943447,14839541701721714166,16115689195268075713,18300711197381359724,211587741244055458,7989336252278103845,16069093050926771952,6092489604164050735,6692233382540660213,211544860160614151,3385035522001727505,18302203234560635696,2231409230421090178,582616967616070575,7845002394043304159,4602419325696925529,6052262029420658162,1692780888671453935,16093036016012353365,63]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_29 : List (List Nat) := [[w0,w1,w2,w198,w13],[w0,w1,w2,w55],[w646,w38,w0,w1,w2,w13],[w38,w0,w1,w199,w2,w13],[w38,w0,w1,w199,w13],[w0,w1,w199,w2,w13],[w0,w1,w199,w13],[w0,w1,w2,w74,w13],[w38,w200,w0,w1,w2,w13],[w38,w200,w0,w1,w2],[w38,w200,w1,w2,w13],[w38,w1277,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_29 : LevelN true s2_T 6 s2_d_6_29 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 548 [18439108829514076639,7658335520227870238,4959007658278883823,11416053583667581423,9170685566381375990,13244518601498938866,16280299218554716911,1586093229669807693,5044858157667139551,3383917381311398639,2229369638838206256,13687471569822939544,1512640249344620111,18301045790595220207,16134323714623790916,11087645639463268687,2158885716559896059,7057036566171148121,12821651991775666033,18299901958314651580,2229405162585186164,16085399846888799869,16119665038669576783,18298776058944420943,17294889228381577172,1103345686291611777,14397440097509203935,859869830184623952,16071740543474667487,16091608103434187103,3383591863852071532,16096712720568415248,17513190392202132348,16101210851609926765,16079537257733621807,17312555983119972494,17423847260351932013,17536981253205159135,16093048087989143037,17149335605435299423,16068990796281405397,6440111564668621964,6692268566917807605,211615228938346249,3386161422445441105,18301640284607215408,16111889307612082050,870847356652686974,7845005692578318559,6908440455827873627,17725603396130831868,6158636305295110111,18299630929195286005,17434805403011637157,2293614229870364190,3638693505186332156,18323141187964487391,13974451919473146654,8998147997583597451,16072751062750080765,18266651750631928943,16280294944797524014,211658110033387373,17268769041468813304,16094367514206656897,11381583610258601979,3402055135582216151,16084015764328165110,16086136450944200764,17766752149312568943,17235079994890221853,16133175829224969313,16111009710179545471,17264833875910983294,18199097721856436482,18197040488390813693,16069914364649368237,16098401570546120619,13717396434589913472,11742007791604330342,18126741942350843615,2242496863502466590,7989117311904915199,15127548138251406837,17742443032115015448,17960108327012052254,963191820138837469,16098910643745320801,16064884544337043902,17148697062737342959,16102745739486682924,8331130379510413439,3809783613590670839,4602447294451691255,12533922584852442865,3385159009196564420,9214159495034448272,8700386581778411002,18338622326448095199,17334319746983622942,16093886573803739389,10230850001913639924,16100371751449059109,17904025099576878444,16113806863176292493,18299409374809813647,211520739668385624,17246198254725623802,1296457245456890081,6908242826766777840,8998183181861912051,16080823608117550895,16129921284623432591,2008027099314654863,720002752011726559,12322674494072266719,18299550175583789551,16092276123269723425,17291550934425269343,6484610935648905441,11520057900368788983,8998006023131889144,13848277959773511160,4644714752197131761,16085735197969873791,17258354472009010591,7479915138543563522,5619102753931055599,17736585934288057491,9236591876925120558,15127458029862137599,17295601507242995850,17938381611888123166,12897741946653609183,18302189282672246261,7989218398329364358,2229774598464876280,16138928538741833117,2719]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_30 : List (List Nat) := [[w38,w36,w0,w1,w2,w13],[w38,w0,w1,w18,w2,w13],[w38,w0,w1,w2,w13,w22],[w38,w14,w0,w1,w2,w13],[w38,w88,w0,w1,w2,w13],[w503,w36,w0,w1,w2,w13],[w36,w0,w267,w1,w2,w13],[w0,w267,w1,w2,w13],[w532,w36,w0,w1,w2,w13],[w36,w643,w0,w1,w2,w13],[w268,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_30 : LevelN true s2_T 6 s2_d_6_30 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 532 [11520183648838213392,12672877554400165375,8998086424813104626,18298429648315801079,18301291741031822257,18299117036875997123,18298238389515640742,14842015951127502650,10078784171857010456,18299632707678436854,8998063403896397674,13402132635563060727,18415183240672009695,17446996631591823869,17991844519568462669,18388161221210647293,17319401152393975037,17334037223228806653,10078787341067542302,10295071710731668983,12673068251067514352,1841398903280958972,10151090461580393439,16095495492023811573,4624903462502486573,8061257129030280533,17750972361178807804,17764201294182965306,4106708184324883581,5818614459995649285,3169959743740559327,17358556307392552789,16092911724170401997,16093102223754855289,3472239436821910317,16083855445760212469,13825852935160290927,6250960347602027861,9076253588054327263,6145440921713041364,18299686583749311455,8623533395810643867,17285745505685405055,17727291799164118018,10389516680067713566,17433180092897439474,17363507347187429500,5675080664882083614,10151090461580574687,10295072810244345332,12312744065716780529,17371945060520361465,2302992052433842592,18302276900466998771,17374040673210012155,4890628904951164157,14978775539212553745,3537524590836052245,4394935785998192147,16563676342864105249,11447887615257084655,9087968682592234996,13618316618955030001,18361140346059804639,3683407865583169582,7556825087579591791,17145731406168989438,15995361110993657623,3382397035874279221,3211593530997681072,3629323119216046575,12821515557513166322,17477306833950405181,18169227103138102013,4692455030979025119,18167291308793941491,17393217263111494430,11092910303139024381,17307037040977043423,211608631794081535,10229214203137089306,16131668250505961365,85282381915618809,13686753031567495443,15996206505512612100,17284813161985138655,18298670502388900112,18299233452281618734,1256220578816135502,16154127493042856243,3382559420209708543,16082070534939942880,17241430791706047902,17262013663080818657,18153973887378850066,5841994729422573309,16085838754582130449,17779612331079040616,1229480437775073021,211486586051616563,14546451925924245275,13327523156999155190,17633019636486369088,17595561484981599197,4971937979577253934,17652722883837687887,10957802156512488493,10326185098073484788,6404106017068818164,15995463296824909562,16280433479476240308,17609072295524824152,18229409402427793517,16104870029796827069,556726527]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_31 : List (List Nat) := [[w592,w36,w0,w1,w2,w13],[w36,w0,w1,w2,w13,w150],[w36,w0,w1,w2,w150],[w0,w1,w2,w56,w13],[w0,w1,w2,w150],[w796,w36,w0,w1,w2,w13],[w36,w0,w1,w393,w2,w13],[w36,w0,w1,w393,w2],[w39,w0,w1,w2,w13],[w39,w0,w1,w13],[w36,w200,w0,w1,w2,w13],[w36,w0,w1,w18,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_31 : LevelN true s2_T 6 s2_d_6_31 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 534 [18437485085739802385,2074997458370162971,11312463125698276831,16140321831809646065,1014589607857029087,4539060869682494963,13771715872752210671,18298468204505587189,16094349894474522591,17879623634586107903,5873238662290814685,17631557111667867103,1724301414197493790,6187369744433262559,12695351238120087263,7922339366481264125,5765151992236077433,17237648379331292915,14978793131395320289,17284620747461688826,17147348787137687288,16089076612126864376,17258377540932599807,2746897932046262657,17236642599936778032,10376838349505654785,17145597260325716463,17238375225184415609,2079219452156570370,16127974034162851571,2232365807322398353,17250290564167760710,5557158794975651985,8029713068047802108,2229898843322803119,18302223027412007850,17230457643276038103,211498342091730657,17280313899450757068,2877226642339484434,2229299540773580534,16116568823454167312,11668695753705782954,17772069372794367948,1161634103983946782,17238004692333817701,4684288813163806305,11736373060971753407,8637660414342225405,15127430284359339518,17258077374965215074,5179683915948855553,2800664611626389215,6548147005095903727,855638496970284791,17373815540372479738,17366424550515864006,1398613085878611729,15924149006686580191,11382022534892289521,1306077912912294234,16100090420221833998,17260588679390229999,17807566016065010673,6332605840574237214,1364590678311165809,17374921385013604210,3603424423437279262,13681846620113732079,4696962696630169084,15992596041089773052,3383522935848230773,3593219330013003696,17514833881503133151,18298657530956881950,16075581479556472700,17388700457433429743,18446708390885300717,4010982692906542813,729009736249794015,17258358848891252497,2671461008080343553,9075735877268377075,1755804835009917285,12695355567447318239,17249351649609133813,18167554979243746322,5715281161034655117,2232976307623157561,17749019252886552096,4381926304559616302,17571759253778005359,16134833887149944827,2233210232789397921,16124450157946158406,3894521815587814744,715507526230786543,13681718575053705183,13848270331924901373,17231618726328020734,16076634603827194497,1369638764052164620,1364570337324499439,2232895772109762501,17729579884358858544,3467483847706882078,2232993899736018683,16087282211425743920,5052749816412369569,1800861090682559998,11015657912062763503,1581345166141926911,139424752805806575,3384701269879681523,2545624500753345264,15628035424726888178,2231473013092049391,17595896841150329344,5849885387504183949,4751129235544809209,10525738294323384743,10515852361669280239,17451482586462416860,17277459591656883677,17274117055672478193,3384367360745879777,15065366735355851456,6769821113130937843,17429867286891540876,17254190741718642990,4620394425916564754,14987402398721957681,3682362499611890415,3233327856408462063,4620397491499503159,820]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_32 : List (List Nat) := [[w36,w0,w1,w2,w13,w22],[w14,w36,w0,w1,w2,w13],[w14,w200,w0,w1,w2,w13],[w825,w0,w1,w18,w2,w13],[w0,w1,w18,w2,w508,w13],[w0,w1,w2,w508,w13],[w257,w0,w1,w18,w2,w13],[w257,w0,w1,w2,w13],[w592,w0,w1,w18,w2,w13],[w14,w0,w1,w18,w2,w13],[w14,w0,w1,w18,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_32 : LevelN true s2_T 6 s2_d_6_32 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 522 [17299416532043387871,16280255221033996590,16092768976497270676,9588989760843504139,1364401579409871599,2229712683444334550,16089828711806729179,17732323166138596938,2210694948891303982,17515478748606235119,16280256548057661470,3845811174328430345,14335304437687938547,3730108518372482803,18248619719401676529,16084726873937821726,3507986599967144927,3467476176646108446,3732835307124432629,3233345448597652207,360833276449852984,15483321513704624879,17253762934290444834,8894942375963502354,17681006925778525943,16073696701359031613,4684288283070380287,139549611790500335,15992948443089597298,15994828878738087730,16080821504110884133,7427262223173513740,15497712271483858743,17291310112882098671,7935047035973208082,4201892486330644286,16085581195050811887,9308654900868231737,3573288766618066740,16599697803810387767,2232466134159131119,11668609670468283984,4277609252879724453,18397238509001701235,9308642874960085294,139375614077517305,139351888941932342,17245692475536961350,18266933225452463361,6493907305946317102,16106563244259942138,17969396572133195707,9308646173494579502,16101649459543404413,18259246156522399905,3366405380286641757,14925118414023475695,13681913531600740092,17235859542339739439,17568593808904388321,10461565689799917598,17237916728534753059,7962909387321759233,17954972103647308255,3399126095664995565,17726713031404822262,1364403778421719535,17486248026780594152,10314157643966169374,16107426361754121016,18325180941002013541,4872317847650394142,17734883386998016479,17253357101794729721,17659704255522508273,5773328260304734045,17534485801078890238,8591987608863589277,2229387501763567351,16069861581451622000,17973900165217448508,11614487263126908958,2233345743625658099,18119915353158908016,17291291422369902806,1729927367145585170,17377666386366173935,2809675860450169757,1136842162507448287,17346759586843849391,16073318615766196019,16075420681927259155,16074083676150760053,16096935971825583417,17359667867110280236,2080086059637686302,4620399442707455711,53466131759660529,9232086010621996255,2231938368592158451,6341612755340950128,3704512987109793523,3384242897564153151,8575398043290909265,17549365775382584819,4170272863128621358,9232081145841116022,3508637208192085815,2232518910708224751,10881241327382510720,17526087936346021683,17146114658583142430,16114616085248143353,16717907002800422444,649063102679215955,16083075681869635315,5260748844485771195,15536855486200553203,17559868096995325275,8493568298964720157,2230513401473720116,17543023831992432752,16093397146173595678,10385010412972628777,95497968]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_33 : List (List Nat) := [[w14,w0,w1,w2,w13],[w0,w1,w18,w2,w13,w22],[w0,w1,w18,w2,w22],[w172,w0,w1,w2,w13,w22],[w172,w0,w1,w2,w13],[w0,w1,w2,w13,w22,w815],[w646,w0,w1,w2,w13,w22],[w170,w0,w1,w2,w13,w22],[w170,w0,w1,w2,w13],[w14,w0,w1,w2,w13,w22],[w14,w0,w1,w2,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_33 : LevelN true s2_T 6 s2_d_6_33 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 527 [4492586270399103475,17549522757998278191,17563090697005952950,17510419692257406805,10385008097180160030,17946640002416602619,2230735228664411121,5993692132020255734,15127321690471063029,17686653837918467018,2230875016205746107,18338691756777733008,504948483517952302,14402505844203192815,2232145076708581106,18299443459466851421,14972500565233430522,8209864289922952702,16116715036236509035,18144755482489714827,16726074622335176750,15190064350511668729,12821525633766789871,139442632370810743,5983597185101590505,8604992332723913199,8493755078574989107,17263988348613435125,7034656648693274369,17256511669480271606,13408042210779178497,4170169157917304371,17535330226370899822,11537935891783712798,2231709670226009846,7715492015494883744,6769421714651733862,7922069098078596983,17743358926237655033,2512431997527411486,17243459370153537365,17415947226692148498,4332170429385254430,18014943134215171940,17245600145193574134,18089798410594897170,15073251841102950430,2229739345339752186,18289451194484978592,12690859874855080238,2663117076393107192,1364479644737871344,17234733643971031070,11381772598215982610,179922785406742692,17329695163453142927,17351263182665215873,5359827879584541469,5323013545337184751,17309253043726970627,18325110641475422957,7705094836175532334,9362829701990384367,4386295746690408430,2233134637378445050,17734469441039562928,17736876285385220126,9362814099437431326,12690851734318151135,7385361258366709502,7305612784758948335,5616533435307912990,17736572164563232101,3384083566365093918,12535042099192949729,17727907002173056675,139441989299360941,7366483742977154924,6770689139533414895,2230165683512143735,16280343907403196864,16094387457678040980,17782215686343318027,16226185371618625310,9646511519002205940,139387021512506864,17256670002128482123,855494640854809601,17734506962409480031,16226177872403847325,2230020820315414269,17721997638232898752,13843783505201656110,2231663216282312444,17592149841333383632,9934682187107651614,17995813735497277173,14834708128320149215,8713075917266678,11384477667489226491,5583890451315159418,6565671777067741679,9075780325912993553,2232708026761600908,18300287886007595629,16075262281735401275,1787980693950626478,4944373281050773471,1660666086191139807,139429077837218287,17225426279998812138,139424465832730386,18380016220304766317,9075792489427771125,17679388173953789852,2230786703889154078,18247705349525995200,17672054702022832158,2232043921724112926,14996691381675580800,17271777308302241594,157342107318865153,17710407664804163381,16098994234253041659,16083345887771620643,139383148247411399,17237074420383573595,13843773225180752641,17287069297294712572,40193]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_34 : List (List Nat) := [[w826,w14,w0,w1,w2,w13],[w14,w0,w258,w1,w2,w13],[w0,w258,w1,w2,w13],[w576,w14,w0,w1,w2,w13],[w14,w285,w0,w1,w2,w13],[w285,w0,w1,w2,w13],[w621,w14,w0,w1,w2,w13],[w14,w0,w1,w358,w2,w13],[w0,w207,w1,w2,w13],[w796,w14,w0,w1,w2,w13],[w14,w0,w171,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_34 : LevelN true s2_T 6 s2_d_6_34 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 536 [2230259289693761331,8061217993271492560,17428964589825815870,17237464759917535262,3823051270880706049,3823053936987941855,16078745680484368879,17838792165390479803,7926880205568073758,2517386855687520751,17255544098698424065,6701901246844840193,15555319167289909043,6141586212624260927,16149622544803955183,9075824181790727675,2232461736138104813,5993692132020255734,9569585544700550645,139520337289740783,13537647800413712350,6772925789324910065,9077523877449818024,17232111307186495262,15915157910354838721,13825852935325556466,17442162012099571493,3387251311214842429,2232694832529546994,2247268588533446448,10735539307542224636,4247590430039854322,13915826219308718559,211646015315255036,16127550724316983102,2229366336775911001,17712691361597028224,1310259497615659038,17525353462567662395,2230186645418012702,14694668585052076016,3583703270820667219,2230318663328530927,13537595969082702832,4128920519588132159,17717194978404267278,16149617747314337165,17271025224665657141,18375231764457053953,139392793946759919,3705620197575618440,8673353444502450655,7922729023059268079,2233306161068236569,5993692132020255734,14437968813378428405,5485089573391493087,17268153303697413438,4616734688091781377,585323288206512623,2517336346866885103,17289920331609141474,13977847094207054626,15740625603951301872,929464420292065520,919049855654883919,15590882064641631199,17344661722364838271,13753721120496254238,1364330093989326328,3386617720289226647,18305196229180454112,17227620918627366301,8719513605028939777,2230184923473584879,80769282381642497,3718005094420127485,2230130492314974943,80769982474958560,3682501124991033087,17722154863035282702,17239218550986749133,17222310053691751937,17379409786847698675,11025356709285542557,139331771052532463,17279469471485062985,17287170513854000914,17255645309785022737,3984593807527063825,16092040826412719902,4372184832321469516,7628908726299305695,2232870329381609302,18172639109751698576,18071290507680363054,13357098624680454941,2230054213721136882,3187456700665757562,13546249670450470367,3386199147127320306,10453399290841607986,9079158025652081135,18374439036659920830,16108458816410335774,18140463822919377510,13753817211008250419,2230214334516047610,14841924694866522633,17256951475712683813,4282698924100137233,17238953773280334319,2230755547126401281,17302534609647384080,16218006738310206271,1350502992028176879,5621036940633886197,2517458323935142639,17258676609205006194,3616094847565544609,17289620166422949688,15925272656919615745,12817051175505302255,6769228131676004090,16708083441643675529,17343044467234184949,2386611651076730142,13546349251305004882,5088492768925531327,139427978326363637,50703908454199261]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
def s2_d_6_35 : List (List Nat) := [[w208,w0,w1,w2,w13],[w0,w1,w18,w2,w13],[w0,w1,w2,w13,w22],[w14,w88,w0,w1,w2,w13],[w14,w88,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6_35 : LevelN true s2_T 6 s2_d_6_35 := levelStep_fast (nl := 4391) (nx := s2_x_5) (decHints s2_P 261 [13483196926794604272,6769018069106954735,17362540877140127641,6476093792066723830,7862988420812513019,16129343169903795961,2230195560195748030,17420450087672151816,13123199825291031101,6475990025675333385,17264217049265205002,53725796873824209,14834671436417143535,139590710339563007,13690179665217580869,2232237435735826337,17951663669437724880,3178961624500936990,3968216372016657375,17602565391265027827,17567684284334297118,11484723753148998813,16108797452896116467,17251340666734343308,4211410764863354513,13461803664422455027,6773213588185280371,18054964938214864685,17719165282589538299,12767419620847747102,17420256474873065267,5121137593792019485,7056971336094029535,17677241924147343279,5435279258182192670,17247962966225468150,7917159459572398753,17678817798069362424,17645436476606856541,2231188995498039070,17242204890321583590,4256728240123525121,17738573851816632053,18428539189893392158,5921946679711076382,2517368627865329394,12533854415138578337,3383709509957644225,2230208836833603666,17951663659404950289,17014304654890039070,15960180064939745015,15127542503263674863,13825870458557161382,2231531549322456824,18392734962239339743,17734013379077736734,17245981726978815181,15137143439372557569,2230295573579506415,15108999781402230240,3385090839347929839,2022942004608971090,17744765201700429558,13974499151228244526,18000921755767730062,17524596093042266142,244939743779830109]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_d_6 : List (List Nat) := (((((s2_d_6_0 ++ s2_d_6_1) ++ (s2_d_6_2 ++ s2_d_6_3)) ++ ((s2_d_6_4 ++ s2_d_6_5) ++ (s2_d_6_6 ++ (s2_d_6_7 ++ s2_d_6_8)))) ++ (((s2_d_6_9 ++ s2_d_6_10) ++ (s2_d_6_11 ++ s2_d_6_12)) ++ ((s2_d_6_13 ++ s2_d_6_14) ++ (s2_d_6_15 ++ (s2_d_6_16 ++ s2_d_6_17))))) ++ ((((s2_d_6_18 ++ s2_d_6_19) ++ (s2_d_6_20 ++ s2_d_6_21)) ++ ((s2_d_6_22 ++ s2_d_6_23) ++ (s2_d_6_24 ++ (s2_d_6_25 ++ s2_d_6_26)))) ++ (((s2_d_6_27 ++ s2_d_6_28) ++ (s2_d_6_29 ++ s2_d_6_30)) ++ ((s2_d_6_31 ++ s2_d_6_32) ++ (s2_d_6_33 ++ (s2_d_6_34 ++ s2_d_6_35))))))
set_option maxRecDepth 16384 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_6_0 s2_l_6_1) (LevelN_append s2_l_6_2 s2_l_6_3)) (LevelN_append (LevelN_append s2_l_6_4 s2_l_6_5) (LevelN_append s2_l_6_6 (LevelN_append s2_l_6_7 s2_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append s2_l_6_9 s2_l_6_10) (LevelN_append s2_l_6_11 s2_l_6_12)) (LevelN_append (LevelN_append s2_l_6_13 s2_l_6_14) (LevelN_append s2_l_6_15 (LevelN_append s2_l_6_16 s2_l_6_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s2_l_6_18 s2_l_6_19) (LevelN_append s2_l_6_20 s2_l_6_21)) (LevelN_append (LevelN_append s2_l_6_22 s2_l_6_23) (LevelN_append s2_l_6_24 (LevelN_append s2_l_6_25 s2_l_6_26)))) (LevelN_append (LevelN_append (LevelN_append s2_l_6_27 s2_l_6_28) (LevelN_append s2_l_6_29 s2_l_6_30)) (LevelN_append (LevelN_append s2_l_6_31 s2_l_6_32) (LevelN_append s2_l_6_33 (LevelN_append s2_l_6_34 s2_l_6_35))))))
def s2_x_6 := toC16 s2_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_6 : 376 = s2_d_6.length := by decide +kernel
def s2_d_7_0 : List (List Nat) := [[w26,w0,w1,w2,w13],[w0,w1,w44,w2,w13],[w20,w0,w1,w2,w13],[w15,w0,w1,w2,w13],[w0,w1,w2,w65,w13],[w21,w0,w1,w2,w13],[w16,w0,w1,w2,w13],[w84,w0,w1,w2,w13],[w0,w1,w2,w74,w13],[w38,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_7_0 : LevelN true s2_T 7 s2_d_7_0 := levelStep_fast (nl := 376) (nx := s2_x_6) (decHints s2_P 530 [1737809471820508059,2157700154297319903,2160900129274584952,9358295436378627896,18050954625908065462,16117146975274405749,17969342228482355329,6857044831019927837,16098431285668158970,9358298989011710865,9299369738862337533,2158011261649025615,17639616639055388569,10511323593715080961,7493087707412307450,17339386301396193759,16127939617161419293,15177657418675176865,2160762309994749435,7057755500748578265,5600822068432207503,17843788845480751327,17816082868365920797,14641052844831001117,17638980896823123447,2144573220066405377,9293373404480404303,16129066057615454687,3178970136552210097,14127227707243408283,13970150621136077279,14826676872042782200,2098106027661983055,4547224122057424303,2161515645453191166,15123066786801639373,11965485453341494783,17645630843860508895,18131452478214856221,18222090899881400077,15056061311793348562,5556865597969321688,18289645539034865564,17897265297591627037,1006466002238902080,9286202589357137688,8650841492611927540,18050673150663360735,6868039994257160205,18383571626993084409,16120368763414273309,18430984633696777730,18113349057544945709,18199011107350437731,1359842093748388141,13969973826887309299,10367037842108517872,6930462174344777200,17555277020391264735,18379998954671554861,16078464133361500717,1008138774628924320,12745048604413190122,12966902224676319681,1654704386457072159,1006748992604598895,3665854290417737627,18090395313831620084,17884603326721327327,16094899353376620813,3174467636659353216,1005922157073398399,17384703492832157548,1008385062496989130,7918719370555994104,4399439389924261183,1005939749090021599,18415177223712726893,3665676169364168663,16126561215875842808,1006364161169292752,3310444011484012302,14411025384059064306,17483219460175872479,16086310255819989805,9083195655359034592,18077694190618730719,17406657789768568649,1007646190382047210,16203931728163692494,16082088127142793727,1005571414913053680,17757682533022097247,8277377718452985613,17316063437952331251,3665655150084620045,14352404058296757745,71418087047262943,17522935157919564255,8571932769658032863,18190847238093271263,16089160210640262957,16116124323984309505,80488854823236576,16106295017550217951,14064174902862019777,17515025759150559967,2261121426320736541,5753903441793002993,2159391989738057205,8277450286370512833,8731900796931157503,17447471700315247327,16078446562096648733,10236114053918225905,2159637508134507231,10583267937947344690,16109971736419574782,3313279195242427426,17356625633753620298,2157732341371510258,16072242189624860658,16076714598151877169,3312170886464664881,3593831880726798091,15212592407464058362,15129296951204880188,1006061183776645069,17356625633796480924,296673740144112578,2602514412898173407,6633235037451141599,2158704023570346175,565092]) s2_cfg s2_l_6 s2_n_6 rfl (by decide +kernel)
def s2_d_7_1 : List (List Nat) := [[w36,w0,w1,w2,w13],[w0,w1,w18,w2,w13],[w0,w1,w2,w13,w22],[w14,w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_7_1 : LevelN true s2_T 7 s2_d_7_1 := levelStep_fast (nl := 376) (nx := s2_x_6) (decHints s2_P 212 [17960882817776239071,18045733551411945256,16078446541158702125,3311555159365910065,4746720400069746522,2674568369088568831,17605097656939663839,6628223323796886813,17546270353443893099,134947520222781255,16106312572979866109,2157542939492742145,12889173688103132962,16203893160197688825,13050862524739952122,16139484343511077599,16509616034678700497,17393428453247635935,16107139406009183533,3311908104763732896,10583424068602748726,6714288507470487035,17857581132493283807,16079572478394862893,3311027394456714192,1359805809945599947,16203878951612810235,16093083268357168636,2161115254869588946,7052633915351228262,13604580608954039283,10956689247759170351,3312189578982097119,18199854522835328900,16106594046094300189,2160778803656128865,16347871131814911926,15793547894578490869,17438745967715832287,16131346296629743917,3310958123982647522,7052446998315851586,8511229771027717628,18402235731851334367,16099856260582567469,2161272483706961362,17419649709112418134,16084357521306752797,2158756800178814928,17500837647611912039,12042045621114707440,2159404785499108063,8205547654774644679,1005535131797537485,18033221783418625976,16069157866105189421,5979744425140418081,18109501846534300127,13801859365237413901,3899554193667395060,2161553960427452351,139835535908839]) s2_cfg s2_l_6 s2_n_6 rfl (by decide +kernel)
def s2_d_7 : List (List Nat) := (s2_d_7_0 ++ s2_d_7_1)
theorem s2_l_7 : LevelN true s2_T 7 s2_d_7 := (LevelN_append s2_l_7_0 s2_l_7_1)
def s2_x_7 := toC16 s2_d_7
theorem s2_n_7 : 14 = s2_d_7.length := rfl
def s2_d_8 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_8 : LevelN true s2_T 8 s2_d_8 := levelStep_fast (nl := 14) (nx := s2_x_7) (decHints s2_P 24 [18139575781744683931,6988394198555364261,1000355812968697628,34694225157915]) s2_cfg s2_l_7 s2_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 9 := lowSearch s2_B s2_l_8 (by decide +kernel)

def s3_T : Nat := 111426192011943304
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (1085102592571150095,9,[0,1,3,4],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(1085102592571150095,9,[0,1,3,4],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,7,8,10,11,12,14,15,16,17,19,23,24],[0,1,2,4,5,6,9,13,18,20,21,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,128,256,1024,2048,4096,16384,32768,65536,131072,524288,8388608,16777216]
def s3_QM : List Nat := [1,2,4,16,32,64,512,8192,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_9 : List (List Nat) := [[w0,w1,w2,w13,w1302]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_9 : LevelN true s3_T 9 s3_d_9 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [110560]) s3_cfg (LevelN_nil true s3_T 8) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 10 := lowSearch s3_B s3_l_9 (by decide +kernel)

def stop_T : Nat := 14766402540864670242
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,9,13),(3,3,11),(4,3,19),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,10,[2,3,4,5,1],true) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,10,[2,3,4,5,1],true)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,5,9,11,17,19,21,23,25,27,37,38,39,42,50,53],[0,3,7,10,13,15,18,22,26,29,31,33,34,35,36,49])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,32,512,2048,131072,524288,2097152,8388608,33554432,134217728,137438953472,274877906944,549755813888,4398046511104,1125899906842624,9007199254740992]
def stop_QM : List Nat := [1,8,128,1024,8192,32768,262144,4194304,67108864,536870912,2147483648,8589934592,17179869184,34359738368,68719476736,562949953421312]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w13,w1302,w1303]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [212960]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14766402540864670242
def wit : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [5, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [12]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [16, 13]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 3) (p2 := 11) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129096__k13

theorem PEqualNP.Outside.V_meta_129096__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766402540864670242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766402540864670242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129096__k13.upper, PEqualNP.Outside.V_meta_129096__k13.lower⟩
