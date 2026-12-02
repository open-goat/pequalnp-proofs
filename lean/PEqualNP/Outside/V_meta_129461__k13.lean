import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129461__k13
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
def w17 : Nat := 16204198715729174752
def w18 : Nat := 15914838024376868060
def w19 : Nat := 16927600444109941482
def w20 : Nat := 4919131752989213764
def w21 : Nat := 13889313184910721216
def w22 : Nat := 17438203843052630528
def w23 : Nat := 12898506148373639936
def w24 : Nat := 13402917003337972224
def w25 : Nat := 18374966859414961920
def w26 : Nat := 1157442765409226768
def w27 : Nat := 2314885530818453536
def w28 : Nat := 15046755950319947984
def w29 : Nat := 5497853135693827148
def w30 : Nat := 13455272147882261178
def w31 : Nat := 9982943851654580874
def w32 : Nat := 17294086455919964160
def w33 : Nat := 18062524867779689130
def w34 : Nat := 768438411859724970
def w35 : Nat := 18216212550151634124
def w36 : Nat := 17063273453090303180
def w37 : Nat := 3612504973555937826
def w38 : Nat := 5764695485306654720
def w39 : Nat := 11529390970613309440
def w40 : Nat := 3458817291183992832
def w41 : Nat := 18014673391583296000
def w42 : Nat := 70369817935872250
def w43 : Nat := 17721934948970067440
def w44 : Nat := 11596945995831746800
def w45 : Nat := 12295014589755599520
def w46 : Nat := 6147507294877799760
def w47 : Nat := 67555025218437360
def w48 : Nat := 1080880403494997760
def w49 : Nat := 12249977906276641280
def w50 : Nat := 18422818335611355050
def w51 : Nat := 47851476196393130
def w52 : Nat := 6124988953138320640
def w53 : Nat := 18442521884633399280
def w54 : Nat := 220397148788687370
def w55 : Nat := 18374686483949813760
def w56 : Nat := 18432332555757604044
def w57 : Nat := 57646071807790284
def w58 : Nat := 1085097073538173450
def w59 : Nat := 18158790778715962368
def w60 : Nat := 287951830409740970
def w61 : Nat := 17581950325399462570
def w62 : Nat := 864704322795998208
def w63 : Nat := 865830239882972164
def w64 : Nat := 18378064183671128064
def w65 : Nat := 868082074056920076
def w66 : Nat := 17364456273855836410
def w67 : Nat := 18378064218030866440
def w68 : Nat := 3746751529407685290
def w69 : Nat := 18226345803934399728
def w70 : Nat := 14699973487531969536
def w71 : Nat := 13889326430589865164
def w72 : Nat := 18446650250148948650
def w73 : Nat := 14757320200119158920
def w74 : Nat := 14920295869529950730
def w75 : Nat := 3526372316402430192
def w76 : Nat := 13892620275369672840
def w77 : Nat := 13892690936171643084
def w78 : Nat := 17365775344212091050
def w79 : Nat := 18442505391958978800
def w80 : Nat := 220405944881711626
def w81 : Nat := 71776849222369450
def w82 : Nat := 18226332609794863344
def w83 : Nat := 1084254856221035532
def w84 : Nat := 3674937296789962752
def w85 : Nat := 17365863648739717370
def w86 : Nat := 18229445395933298688
def w87 : Nat := 18229723555195321596
def w88 : Nat := 18446462603027742720
def w89 : Nat := 17513640287879885580
def w90 : Nat := 18378344610675883788
def w91 : Nat := 18446463333172183210
def w92 : Nat := 17510275730758500096
def w93 : Nat := 18229710309516177648
def w94 : Nat := 18378344559136276224
def w95 : Nat := 18378077429350272012
def w96 : Nat := 18162171828511768332
def w97 : Nat := 1085086035472220160
def w98 : Nat := 3742548397101429744
def w99 : Nat := 3746713415867891712
def w100 : Nat := 3732415143318664140
def w101 : Nat := 219553831959921420
def w102 : Nat := 18432107379212156928
def w103 : Nat := 14973571339666640844
def w104 : Nat := 14974412466062085324
def w105 : Nat := 14757170082422194176
def w106 : Nat := 220394906815758336
def w107 : Nat := 14919527319491890956
def w108 : Nat := 14771749606609898496
def w109 : Nat := 14699749187159851008
def w110 : Nat := 3512861311358742720
def w111 : Nat := 14920368394347727872
def w112 : Nat := 1084258154755919628
def w113 : Nat := 17294102948594384640
def w114 : Nat := 1138285682256249036
def w115 : Nat := 3732638567517454080
def w116 : Nat := 18226349102469283824
def w117 : Nat := 14754017507706719424
def w118 : Nat := 14916146269696084992
def w119 : Nat := 14970190289870834880
def w120 : Nat := 14108867016870642636
def w121 : Nat := 11577242446809702570
def w122 : Nat := 14973342864586309632
def w123 : Nat := 187647121205930
def w124 : Nat := 2315600806082161322
def w125 : Nat := 14106343637684309196
def w126 : Nat := 18442518586098515184
def w127 : Nat := 17298325073246027520
def w128 : Nat := 14758239683897969868
def w129 : Nat := 3746901062989097642
def w130 : Nat := 3732583368597753036
def w131 : Nat := 217017207094444032
def w132 : Nat := 18158513701785698304
def w133 : Nat := 287948901242044416
def w134 : Nat := 71776119077928960
def w135 : Nat := 18230289820863627264
def w136 : Nat := 216453157629263616
def w137 : Nat := 18158794077250846464
def w138 : Nat := 71209853409623292
def w139 : Nat := 18158791861047721212
def w140 : Nat := 17510262536618963712
def w141 : Nat := 864691128656461824
def w142 : Nat := 17581771474371280896
def w143 : Nat := 17365019232399323388
def w144 : Nat := 3377751260921868
def w145 : Nat := 57421771435671756
def w146 : Nat := 17509995355293351936
def w147 : Nat := 936467247734390784
def w148 : Nat := 868068828377776128
def w149 : Nat := 17578393774649966592
def w150 : Nat := 864971504121609984
def w151 : Nat := 1080863910820577280
def w152 : Nat := 17365598692207165440
def w153 : Nat := 3390945400458252
def w154 : Nat := 936480493413534732
def w155 : Nat := 864704374335605772
def w156 : Nat := 17365863605790044400
def w157 : Nat := 3674993371882992384
def w158 : Nat := 18432388630850633676
def w159 : Nat := 216176080698999552
def w160 : Nat := 18226067696211984384
def w161 : Nat := 3689292520605548544
def w162 : Nat := 17577817561837401072
def w163 : Nat := 14771525306237779968
def w164 : Nat := 3675217672255110912
def w165 : Nat := 3526583422635012336
def w166 : Nat := 17582036387954159856
def w167 : Nat := 18442240478376099840
def w168 : Nat := 13835282358875507712
def w169 : Nat := 1084241610541891584
def w170 : Nat := 17362220992485851136
def w171 : Nat := 17348147020308742092
def w172 : Nat := 18445883091680293104
def w173 : Nat := 17364754267276836864
def w174 : Nat := 1081708335750905856
def w175 : Nat := 18389041707765399552
def w176 : Nat := 18443349816889307376
def w177 : Nat := 1139130107186577612
def w178 : Nat := 17577549349719638016
def w179 : Nat := 868913253308104704
def w180 : Nat := 17577814263302516976
def w181 : Nat := 18230554734446506224
def w182 : Nat := 4543906625191097088
def w183 : Nat := 18158777584576425984
def w184 : Nat := 216189274838535936
def w185 : Nat := 18432387754677305088
def w186 : Nat := 57420895262343168
def w187 : Nat := 17577830755976937456
def w188 : Nat := 17578658688232845552
def w189 : Nat := 14700029562624999168
def w190 : Nat := 14753792382700879872
def w191 : Nat := 3688729501932519408
def w192 : Nat := 14973359357260730112
def w193 : Nat := 13892478953765732352
def w194 : Nat := 17510259238084079616
def w195 : Nat := 864707621330882304
def w196 : Nat := 3526319539844284656
def w197 : Nat := 14754073788958179312
def w198 : Nat := 4554000141936430848
def w199 : Nat := 3692670220326862848
def w200 : Nat := 14758014507352522752
def w201 : Nat := 3602876266761420
def w202 : Nat := 4553983649262010368
def w203 : Nat := 13892704130311179468
def w204 : Nat := 864916305201908940
def w205 : Nat := 14699974363705298124
def w206 : Nat := 58266196366000332
def w207 : Nat := 4539684500539454208
def w208 : Nat := 18379188984066604800
def w209 : Nat := 14754017559246326988
def w210 : Nat := 4222124651642880
def w211 : Nat := 922112900092133580
def w212 : Nat := 17365032426538859772
def w213 : Nat := 14754004313567183040
def w214 : Nat := 868926498987248652
def w215 : Nat := 18226345855474007292
def w216 : Nat := 13892690884632035520
def w217 : Nat := 70932776479359228
def w218 : Nat := 18389322083230547712
def w219 : Nat := 3688504376926679856
def w220 : Nat := 14771750482783227084
def w221 : Nat := 2497847057451721386
def w222 : Nat := 12288259087233755784
def w223 : Nat := 17940362863843014904
def w224 : Nat := 144680345676153346
def w225 : Nat := 146932179850101258
def w226 : Nat := 3689348595698578176
def w227 : Nat := 17361641479251984544
def w228 : Nat := 18446462601023455232
def w229 : Nat := 18442521882629540000
def w230 : Nat := 18446463631822946544
def w231 : Nat := 18446744071705233578
def w232 : Nat := 14757395465126071548
def w233 : Nat := 18446744071705233576
def w234 : Nat := 17365598692206706688
def w235 : Nat := 18446727516492722416
def w236 : Nat := 264915469267184
def w237 : Nat := 1085086035354320896
def w238 : Nat := 14757395476865648810
def w239 : Nat := 18378908608601456640
def w240 : Nat := 18446744069414584320
def w241 : Nat := 67553994426286080
def w242 : Nat := 18446687778714209484
def w243 : Nat := 18446744072277895850
def w244 : Nat := 14757395463980746920
def w245 : Nat := 17361376567555522560
def w246 : Nat := 18442520853841248000
def w247 : Nat := 18446744071705242282
def w248 : Nat := 1085102592453249034
def w249 : Nat := 4222189075693578
def w250 : Nat := 67555025211097248
def w251 : Nat := 18379189046494136330
def w252 : Nat := 18379189046494136328
def w253 : Nat := 18442521884626059168
def w254 : Nat := 71777214286790826
def w255 : Nat := 18379189048490655498
def w256 : Nat := 17365863670214095098
def w257 : Nat := 17294086455927304272
def w258 : Nat := 71776119070130176
def w259 : Nat := 17361376565669134336
def w260 : Nat := 4294901760
def w261 : Nat := 1085366410937368320
def w262 : Nat := 4502500116791040
def w263 : Nat := 17361640450346250240
def w264 : Nat := 18378909639393607920
def w265 : Nat := 18446462598732840960
def w266 : Nat := 1085087066264371440
def w267 : Nat := 17361377598347673840
def w268 : Nat := 18446744072850558156
def w269 : Nat := 3689348813882916864
def w270 : Nat := 2863311530
def w271 : Nat := 1085350949055099120
def w272 : Nat := 4223155443794160
def w273 : Nat := 18446727515178967200
def w274 : Nat := 1148435428713435120
def w275 : Nat := 17298044697780879360
def w276 : Nat := 18379172491392184320
def w277 : Nat := 18446462598748569600
def w278 : Nat := 18442256971050520320
def w279 : Nat := 18446462598985482240
def w280 : Nat := 18442334280461866320
def w281 : Nat := 18446744069414628010
def w282 : Nat := 18442465603381939392
def w283 : Nat := 9838301035402668714
def w284 : Nat := 18442241509168251120
def w285 : Nat := 18442521884633333760
def w286 : Nat := 18446462598733824000
def w287 : Nat := 1085367506153963520
def w288 : Nat := 18446744073456844800
def w289 : Nat := 18446742974450630400
def w290 : Nat := 4042260480
def w291 : Nat := 14757394382794312704
def w292 : Nat := 18446744073708503040
def w293 : Nat := 4293918720
def w294 : Nat := 18446742974198972160
def w295 : Nat := 4503595333386240
def w296 : Nat := 71777214293606640
def w297 : Nat := 18378925101275877120
def w298 : Nat := 18446744069666246400
def w299 : Nat := 12658122850304700330
def w300 : Nat := 17365863666171248640
def w301 : Nat := 18082139425079339520
def w302 : Nat := 14738254668489084040
def w303 : Nat := 17721757996317431040
def w304 : Nat := 12254013113951518720
def w305 : Nat := 14767528512750406896
def w306 : Nat := 18226291996584102912
def w307 : Nat := 3679159421441605632
def w308 : Nat := 13522827173100698538
def w309 : Nat := 17577605424812667648
def w310 : Nat := 18422818334185269930
def w311 : Nat := 47851479048563370
def w312 : Nat := 18442520853589524480
def w313 : Nat := 4222128929832960
def w314 : Nat := 17361376567807246080
def w315 : Nat := 18378908604323266560
def w316 : Nat := 12321755120565660330
def w317 : Nat := 12249977906287782570
def w318 : Nat := 14771750701823216844
def w319 : Nat := 14699973487545339084
def w320 : Nat := 17293822573144965120
def w321 : Nat := 18446463698228674560
def w322 : Nat := 4487038234521840
def w323 : Nat := 13527612247705893802
def w324 : Nat := 9838263652007315626
def w325 : Nat := 17361376567807180800
def w326 : Nat := 17361376567555584000
def w327 : Nat := 67818908009165040
def w328 : Nat := 13902824189954408688
def w329 : Nat := 17361464872083148880
def w330 : Nat := 67835465108029440
def w331 : Nat := 3674993371886334720
def w332 : Nat := 280375480876800
def w333 : Nat := 1085102528146640640
def w334 : Nat := 17361376563528990720
def w335 : Nat := 67741985144875770
def w336 : Nat := 1085086035220561920
def w337 : Nat := 1085086039498752000
def w338 : Nat := 17361376567555587840
def w339 : Nat := 18378908608601521920
def w340 : Nat := 1085086035472224000
def w341 : Nat := 18446463629540720880
def w342 : Nat := 18446463633804165120
def w343 : Nat := 18446463629777633520
def w344 : Nat := 9838263643417381032
def w345 : Nat := 4919131821708690516
def w346 : Nat := 18446462603012014080
def w347 : Nat := 14757394434333920268
def w348 : Nat := 15728880
def w349 : Nat := 18379189044211875840
def w350 : Nat := 18446727512315658240
def w351 : Nat := 1085273682593426090
def w352 : Nat := 17361601744100969676
def w353 : Nat := 17361658038237265920
def w354 : Nat := 14770906264011328764
def w355 : Nat := 14468034567615334600
def w356 : Nat := 67829946075118330
def w357 : Nat := 17361588498421825728
def w358 : Nat := 4543850550098067456
def w359 : Nat := 18085043208171727530
def w360 : Nat := 723401731075648170
def w361 : Nat := 1152657617536942320
def w362 : Nat := 12659530246579202730
def w363 : Nat := 11574427654260697770
def w364 : Nat := 14974415777431342284
def w365 : Nat := 13889313185112837324
def w366 : Nat := 18378925165700382720
def w367 : Nat := 18446556422293422080
def w368 : Nat := 15987159432502824140
def w369 : Nat := 9838338564826909900
def w370 : Nat := 67779377130163452
def w371 : Nat := 67554200584716336
def w372 : Nat := 13527593556008217258
def w373 : Nat := 1030807879920
def w374 : Nat := 18446650248717314730
def w375 : Nat := 187649984473770
def w376 : Nat := 225179981368524
def w377 : Nat := 12297923206033615530
def w378 : Nat := 12297641735351872170
def w379 : Nat := 14761898927315537116
def w380 : Nat := 14739380585576057996
def w381 : Nat := 17361376911152906320
def w382 : Nat := 22518341739479120
def w383 : Nat := 12252792698994076170
def w384 : Nat := 17361377392189243584
def w385 : Nat := 54044020174749888
def w386 : Nat := 13889101254044418048
def w387 : Nat := 54268372086475980
def w388 : Nat := 17361376773713952816
def w389 : Nat := 12320347724207270570
def w390 : Nat := 12252792699004562090
def w391 : Nat := 14770906264008182988
def w392 : Nat := 14703351238805474508
def w393 : Nat := 17361377598347673600
def w394 : Nat := 18424225730543659690
def w395 : Nat := 45036686331783850
def w396 : Nat := 9869789184413698296
def w397 : Nat := 31525678435270768
def w398 : Nat := 18446744071705233544
def w399 : Nat := 8608480565726806016
def w400 : Nat := 11596770073971261680
def w401 : Nat := 5832162549594849520
def w402 : Nat := 15914820363471342796
def w403 : Nat := 10127694840952835276
def w404 : Nat := 15982655832874405068
def w405 : Nat := 9856352963340586188
def w406 : Nat := 12320347721359687920
def w407 : Nat := 22518341749965040
def w408 : Nat := 17216961134889585868
def w409 : Nat := 4919131755279862988
def w410 : Nat := 13902613083721826544
def w411 : Nat := 13455254486976735914
def w412 : Nat := 9982979173465631402
def w413 : Nat := 3675781721720291328
def w414 : Nat := 13523089956379798186
def w415 : Nat := 9847308234659506858
def w416 : Nat := 14770906260587938032
def w417 : Nat := 13511005056270576
def w418 : Nat := 17216961134316923562
def w419 : Nat := 2459565878785256106
def w420 : Nat := 18229670572276580352
def w421 : Nat := 3472275316744912896
def w422 : Nat := 13527612320434006698
def w423 : Nat := 9838263506551089834
def w424 : Nat := 17361377594321142000
def w425 : Nat := 18084954903644121770
def w426 : Nat := 723578340130859690
def w427 : Nat := 18229670571670293708
def w428 : Nat := 868294008157031628
def w429 : Nat := 67555029244969200
def w430 : Nat := 12659618551106808490
def w431 : Nat := 11574251045205486250
def w432 : Nat := 18424132250580462250
def w433 : Nat := 45223646258178730
def w434 : Nat := 18433176979832097996
def w435 : Nat := 54268375509814476
def w436 : Nat := 12320441204170468010
def w437 : Nat := 12252605739078167210
def w438 : Nat := 14770906264008183036
def w439 : Nat := 18446463633804165360
def w440 : Nat := 18446479155847495680
def w441 : Nat := 17361641477096079360
def w442 : Nat := 17361658034195005440
def w443 : Nat := 1085367506153963760
def w444 : Nat := 4409771772848810
def w445 : Nat := 18442465654921546956
def w446 : Nat := 18442521949057843200
def w447 : Nat := 4042322160
def w448 : Nat := 4293984000
def w449 : Nat := 264917625139440
def w450 : Nat := 1081144290327985920
def w451 : Nat := 17361376567555584240
def w452 : Nat := 1085367505901322240
def w453 : Nat := 17365598688164904960
def w454 : Nat := 280379759066880
def w455 : Nat := 1081144286285725440
def w456 : Nat := 9847833801217706154
def w457 : Nat := 5787213829741015280
def w458 : Nat := 9847270851264153770
def w459 : Nat := 13889313185719185648
def w460 : Nat := 1085366414963900160
def w461 : Nat := 45036729281456810
def w462 : Nat := 18446744069667290880
def w463 : Nat := 18446742978477162240
def w464 : Nat := 18374966859430690800
def w465 : Nat := 1085366410685644800
def w466 : Nat := 264917862055920
def w467 : Nat := 280379744321280
def w468 : Nat := 71776119062200320
def w469 : Nat := 18446742978492890880
def w470 : Nat := 18446463633819894000
def w471 : Nat := 1030792151280
def w472 : Nat := 264913582878960
def w473 : Nat := 3689345503322124336
def w474 : Nat := 18446727516610621680
def w475 : Nat := 71777149870080240
def w476 : Nat := 3689345297163694080
def w477 : Nat := 18446726485818470400
def w478 : Nat := 18442504361166827520
def w479 : Nat := 1085349918262947840
def w480 : Nat := 1152640029898506240
def w481 : Nat := 17365862574997893120
def w482 : Nat := 18446687779573189836
def w483 : Nat := 4279234560
def w484 : Nat := 18446726485802741760
def w485 : Nat := 281406257299440
def w486 : Nat := 12297641735351828480
def w487 : Nat := 18446744073709486080
def w488 : Nat := 17361641481138339840
def w489 : Nat := 18446744069430313200
def w490 : Nat := 4293984240
def w491 : Nat := 12294826985584066560
def w492 : Nat := 3002396888967850
def w493 : Nat := 18379189048491048960
def w494 : Nat := 18374966859430690560
def w495 : Nat := 17361656943020670720
def w496 : Nat := 18374966859431673600
def w497 : Nat := 18446744073456906480
def w498 : Nat := 18446462602775101440
def w499 : Nat := 18446742978240245760
def w500 : Nat := 18446742978491907840
def w501 : Nat := 4042321920
def w502 : Nat := 17294086455935692800
def w503 : Nat := 280375465148160
def w504 : Nat := 67834369891434240
def w505 : Nat := 67553998704541440
def w506 : Nat := 18446462603027808000
def w507 : Nat := 18446462598749552640
def w508 : Nat := 18446479095702163200
def w509 : Nat := 17293822573129236480
def w510 : Nat := 18374966855136706560
def w511 : Nat := 18446744073692839680
def w512 : Nat := 4278255360
def w513 : Nat := 71777214277877760
def w514 : Nat := 17361657973812822000
def w515 : Nat := 17294087486712115440
def w516 : Nat := 17361641481390063600
def w517 : Nat := 18374966859415944960
def w518 : Nat := 18374686483965542400
def w519 : Nat := 11574251045037015040
def w520 : Nat := 723578337436019370
def w521 : Nat := 1148699311504162800
def w522 : Nat := 71777214293606400
def w523 : Nat := 67835400683585520
def w524 : Nat := 67555029496692720
def w525 : Nat := 71777214294589440
def w526 : Nat := 1085086039498817280
def w527 : Nat := 71776119076945920
def w528 : Nat := 18446742974450568960
def w529 : Nat := 67553998704476160
def w530 : Nat := 18442521884633399040
def w531 : Nat := 14770906057852898508
def w532 : Nat := 281470681743360
def w533 : Nat := 18446462603027804400
def w534 : Nat := 281470681743600
def w535 : Nat := 4294963440
def w536 : Nat := 13511005043687472
def w537 : Nat := 18229670572478745804
def w538 : Nat := 3472275313511104512
def w539 : Nat := 1085102592318504960
def w540 : Nat := 6148820867675914240
def w541 : Nat := 225176545447116
def w542 : Nat := 45036683478958240
def w543 : Nat := 12320347724212513530
def w544 : Nat := 14703351238792891404
def w545 : Nat := 67555025202708480
def w546 : Nat := 18084954904991541930
def w547 : Nat := 5787125522518507520
def w548 : Nat := 12252605739067637760
def w549 : Nat := 18424132252006853290
def w550 : Nat := 45223643405396650
def w551 : Nat := 6126302869533818880
def w552 : Nat := 12297829379609722880
def w553 : Nat := 6148914689804861440
def w554 : Nat := 868294004923223244
def w555 : Nat := 14703126886881165312
def w556 : Nat := 18433176980687932620
def w557 : Nat := 14757395255531667456
def w558 : Nat := 3435973836
def w559 : Nat := 17361376563513262080
def w560 : Nat := 18378908604322283520
def w561 : Nat := 18446744073693757440
def w562 : Nat := 4279173120
def w563 : Nat := 67835465092300800
def w564 : Nat := 14757448241684217084
def w565 : Nat := 52982716575792
def w566 : Nat := 281470681805040
def w567 : Nat := 1085102592571146240
def w568 : Nat := 67555025202708720
def w569 : Nat := 17361641477096141040
def w570 : Nat := 18446462603027742960
def w571 : Nat := 17361376567555522800
def w572 : Nat := 1152641060690657520
def w573 : Nat := 67555029497610480
def w574 : Nat := 67555025218437120
def w575 : Nat := 18378908608601518080
def w576 : Nat := 4222189076152320
def w577 : Nat := 1148698280712011520
def w578 : Nat := 1152920405363654400
def w579 : Nat := 17361641477111808240
def w580 : Nat := 18442520853841248240
def w581 : Nat := 3688504170768249600
def w582 : Nat := 18442520849562992640
def w583 : Nat := 18446462603026759680
def w584 : Nat := 18442520853841182720
def w585 : Nat := 18379190079283200000
def w586 : Nat := 17365599722999316720
def w587 : Nat := 12252792656044403200
def w588 : Nat := 3675837796813320960
def w589 : Nat := 18379188979787366400
def w590 : Nat := 4279238400
def w591 : Nat := 18374966855388430080
def w592 : Nat := 18374686483950796800
def w593 : Nat := 280379491680000
def w594 : Nat := 18446727512568361200
def w595 : Nat := 1081127793611304960
def w596 : Nat := 18446744069667287280
def w597 : Nat := 252702960
def w598 : Nat := 18446463698244403440
def w599 : Nat := 17365599787422843120
def w600 : Nat := 1085086035472281840
def w601 : Nat := 72056494543077120
def w602 : Nat := 252706560
def w603 : Nat := 1085086035472285440
def w604 : Nat := 1081144286286708480
def w605 : Nat := 18379188979788349440
def w606 : Nat := 18379188980040011520
def w607 : Nat := 18379188984066539520
def w608 : Nat := 14757395478010973436
def w609 : Nat := 67817877217013760
def w610 : Nat := 17361640446319656960
def w611 : Nat := 17361640450597912320
def w612 : Nat := 18379189048491114240
def w613 : Nat := 3689348801857008432
def w614 : Nat := 18446744073708568560
def w615 : Nat := 4294967280
def w616 : Nat := 18446744069430312960
def w617 : Nat := 18374967890207113200
def w618 : Nat := 18446744069667225600
def w619 : Nat := 18446744073708568320
def w620 : Nat := 18374950366740541440
def w621 : Nat := 18374966859163299840
def w622 : Nat := 12297818344407081120
def w623 : Nat := 6148909172203540560
def w624 : Nat := 18446744073693822720
def w625 : Nat := 18446463697991762160
def w626 : Nat := 1095216660720
def w627 : Nat := 280375716806400
def w628 : Nat := 18446744073456906240
def w629 : Nat := 18446744073456845040
def w630 : Nat := 4042260720
def w631 : Nat := 3473172721158008880
def w632 : Nat := 3472328296278208560
def w633 : Nat := 67555025219420400
def w634 : Nat := 263882790727680
def w635 : Nat := 18446744009285042160
def w636 : Nat := 17361641481391042800
def w637 : Nat := 18374966855136771840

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
def s1_d_1 : List (List Nat) := [[w4,w17],[w18,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w4,w1,w2],[w13,w4,w2],[w14,w4,w2],[w12,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w3,w4,w2]]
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
def s2_d_1 : List (List Nat) := [[w3,w6],[w19,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w3,w1,w2],[w20,w3,w2],[w3,w21,w2],[w16,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 1777260121788389546
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false),(3689348814741910323,4,[2,0,3],false),(17361641481138401520,4,[0,1,3],false)]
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
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(1,0,1)]),(2,[(1,0,1)]),(0,[(2,0,1),(3,3,2)]),(0,[(2,0,1)]),(0,[(0,0,2),(1,3,1)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(1,[(1,0,1),(0,3,2)]),(1,[(1,0,1)]),(0,[(3,1,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,7,11,12],[0,2,4,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,32,128,2048,4096]
def s3_QM : List Nat := [1,4,16,64,256,512,1024,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 14 14 1023 6 10 1024 1127000493261825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,2,0,4,5,14,16,3,6,9,10,8,17,27,13,7],[15,18,22,28,11,12,19,20,21,23,24,25,26,29,30,31]]
def s3_d_3 : List (List Nat) := [[w13,w3,w4,w22],[w14,w3,w23,w2],[w3,w24,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 3 [635059]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 3 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w13,w3,w1,w2,w25],[w3,w4,w17,w2,w25],[w26,w3,w4,w2,w25],[w27,w3,w4,w2,w25],[w13,w3,w4,w5,w25],[w13,w3,w4,w28,w25],[w3,w4,w28,w2,w25],[w3,w4,w28,w25],[w13,w16,w3,w2,w25],[w14,w3,w7,w2,w25],[w3,w4,w7,w2,w25],[w3,w7,w2,w25],[w29,w14,w3,w2,w25],[w12,w14,w3,w4,w25],[w16,w14,w3,w4,w25],[w3,w4,w18,w2,w25],[w3,w30,w4,w2,w25],[w31,w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 3) (nx := s3_x_3) (decHints s3_P 29 [12686954891213807154,1441164115873837284,701024]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 18 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w3,w4,w1,w2,w25],[w13,w3,w4,w2,w25],[w14,w3,w4,w2,w25],[w12,w3,w4,w2,w25],[w16,w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 18) (nx := s3_x_4) (decHints s3_P 107 [6995698807708976384,16243106189331558951,1010222635914410928,12740611534264107131,12745629125540053441,12709932265038777106,16866175085648685586,2571801767058348816,4259843403685757874,315]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 5 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 5) (nx := s3_x_5) (decHints s3_P 16 [72587674898160464,647787]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 2893606913523066920
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,32]
def s4_QM : List Nat := [1,2,4,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,3,2]]
def s4_d_1 : List (List Nat) := [[w0,w14],[w11,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w3,w2],[w11,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [4896]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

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
def s5_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 1776697163244902568
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false),(3689348814741910323,4,[2,0,3],false),(17361641481138401520,4,[0,1,3],false),(12297829382473034410,3,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_3
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1),(3,3,2)]),(0,[(2,0,1)]),(1,[(0,0,1)]),(1,[(0,0,1),(0,0,2)]),(0,[(0,0,2),(1,3,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(1,[(2,0,1)]),(0,[(3,1,2)]),(1,[(0,0,2)]),(0,[(0,1,2)]),(2,[(3,1,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,5,7,11,12],[0,1,2,4,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,32,128,2048,4096]
def s6_QM : List Nat := [1,2,4,16,64,256,512,1024,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 18 18 2047 5 11 2048 17600780175361 36028797018963967 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,1,0,3,4,19,15,20,9,18,8,22,23,21,28,11],[7,24,25,26,27,29,31,14,12,30,5,32,6,10,16,17],[13,33,34,35,36,37,38]]
def s6_d_2 : List (List Nat) := [[w7,w32,w33],[w34,w7,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [8]) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w3,w4,w17,w32],[w27,w3,w4,w32],[w13,w16,w3,w32],[w14,w3,w7,w32],[w3,w4,w7,w32],[w3,w7,w32],[w29,w14,w3,w32],[w14,w4,w32,w33],[w34,w14,w4,w32],[w31,w3,w4,w32],[w16,w3,w32,w35],[w3,w36,w32,w2],[w37,w3,w32,w2],[w34,w38,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 12 [97394180229188]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 14 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w3,w4,w17,w2,w25],[w3,w4,w1,w32,w2],[w27,w3,w4,w2,w25],[w3,w4,w28,w2,w25],[w13,w16,w3,w2,w25],[w13,w3,w4,w32,w2],[w14,w3,w7,w2,w25],[w3,w4,w7,w2,w25],[w3,w7,w2,w25],[w29,w14,w3,w2,w25],[w16,w14,w3,w4,w25],[w14,w3,w4,w32],[w3,w4,w18,w2,w25],[w31,w3,w4,w2,w25],[w16,w3,w4,w32],[w39,w3,w4,w32,w2],[w3,w4,w32,w2,w33],[w34,w3,w4,w32,w2],[w38,w3,w4,w32,w2],[w3,w4,w32,w2,w35],[w40,w3,w4,w32,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 14) (nx := s6_x_3) (decHints s6_P 72 [12785815007220765844,12746342722403610786,2480165839151565334,2450129006805875592,3366013953824406390,13980224053155967008,1219]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 21 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w3,w4,w1,w2,w25],[w13,w3,w4,w2,w25],[w14,w3,w4,w2,w25],[w12,w3,w4,w2,w25],[w16,w3,w4,w2,w25],[w3,w4,w32,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 21) (nx := s6_x_4) (decHints s6_P 127 [3437091564510122769,6569344967605466418,1971187613783120674,1268740450474328155,12695894371567028995,221779268687579907,12913841047830639139,4254525824561111307,1969761941966622736,7052825074973787846,248541940008620]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
theorem s6_n_5 : 6 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 6) (nx := s6_x_5) (decHints s6_P 19 [12754508754020930961,8088399392]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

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
def s7_d_1 : List (List Nat) := [[w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 2 := lowSearch s7_B s7_l_1 (by decide +kernel)

def s8_T : Nat := 770127287490185904
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (12297829382473034410,2,[2,3],false) := mkSlice (w := 1) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(12297829382473034410,2,[2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(0,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(1,[(2,0,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,5,7,9,11],[0,1,2,3,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,32,128,512,2048]
def s8_QM : List Nat := [1,2,4,8,64,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 9 9 2047 5 11 2048 17600780175361 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,17,9,10,11,12,13,14,15,16,3,4,5,6],[7,8,18,19,20]]
def s8_d_3 : List (List Nat) := [[w3,w4,w2,w41],[w42,w3,w4,w2],[w3,w4,w43,w25],[w44,w3,w4,w25],[w4,w2,w33,w25],[w34,w4,w2,w25],[w45,w4,w2,w25],[w46,w4,w2,w25],[w47,w48,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [34]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 9 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w14,w3,w4,w2,w25],[w3,w4,w2,w15,w25],[w11,w3,w4,w2,w25],[w12,w3,w4,w2,w25],[w49,w3,w4,w2,w25],[w3,w4,w2,w25,w50],[w51,w3,w4,w2,w25],[w52,w3,w4,w2,w25],[w3,w4,w32,w2,w25],[w3,w4,w2,w25,w53],[w47,w3,w4,w2,w25],[w48,w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 9) (nx := s8_x_3) (decHints s8_P 42 [266468933299739393,6923915060258844689,85850970529044519,3]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 12 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 12) (nx := s8_x_4) (decHints s8_P 25 [52521979651948800,11208187547489403182]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 9852337469565601978
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,32,128,2048,32768]
def s9_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 270441119890853060
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,3,11),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (1085102592571150095,6,[3,0,1,4],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (18446462603027742720,5,[1,2,3],false) := mkSlice (w := 16) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (6148820867675914240,5,[1,2,3],false) := mkSlice (w := 16) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (12297641735351828480,5,[1,2,3],false) := mkSlice (w := 17) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (18374966859414961920,4,[1,2,4],false) := mkSlice (w := 8) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (723401728380766730,4,[3,1,4],false) := mkSlice (w := 1) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_9 : SliceProp true s10_R s10_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_10 : SliceProp true s10_R s10_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_11 : SliceProp true s10_R s10_T (14757395258967641292,4,[4,3,0,2],true) := mkSlice (w := 2) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_12 : SliceProp true s10_R s10_T (9838263505978427528,3,[2,3,4],false) := mkSlice (w := 3) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false),(12297829382473034410,7,[1,2,3,4],false),(1085102592571150095,6,[3,0,1,4],false),(18446462603027742720,5,[1,2,3],false),(6148820867675914240,5,[1,2,3],false),(12297641735351828480,5,[1,2,3],false),(18374966859414961920,4,[1,2,4],false),(361700864190383365,4,[3,1,4],false),(723401728380766730,4,[3,1,4],false),(6124988953138320640,4,[1,2,4],false),(12249977906276641280,4,[1,2,4],false),(14757395258967641292,4,[4,3,0,2],true),(9838263505978427528,3,[2,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_12
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(1,0,1),(2,0,1)]),(9,[(1,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(1,[(0,0,2),(1,4,1)]),(2,[(3,0,2)]),(2,[(0,0,2)]),(2,[(2,2,3)]),(4,[(1,0,1)]),(1,[(1,0,1),(1,1,2)]),(10,[(1,0,1)]),(4,[(0,0,2),(1,3,1)]),(0,[(1,0,1),(0,4,2)]),(1,[(1,0,1),(0,4,2)]),(1,[(0,2,3)]),(2,[(0,0,3)]),(0,[(3,0,2),(1,4,1)]),(0,[(3,1,2),(2,4,0)]),(1,[(1,0,1),(0,4,3)]),(2,[(0,2,3)]),(2,[(0,2,3),(3,4,0)]),(0,[(3,0,3),(1,4,1)]),(2,[(3,2,3)]),(1,[(1,0,1),(0,2,3)]),(0,[(3,1,2),(0,4,0)]),(1,[(3,1,2),(0,4,0)]),(0,[(2,0,1),(3,4,2)]),(4,[(2,0,1),(3,3,2)]),(2,[(1,0,2)]),(1,[(2,0,1),(3,1,2)]),(2,[(1,0,2),(0,4,3)]),(0,[(2,0,1),(3,1,2)]),(4,[(2,0,1)]),(1,[(2,0,1),(3,4,2)]),(2,[(2,0,2)]),(5,[(2,0,1),(3,3,2)]),(1,[(3,1,3),(0,4,0)]),(1,[(2,0,1),(3,4,3)]),(2,[(3,2,3),(2,2,3)]),(0,[(3,1,3),(3,4,0)]),(1,[(3,1,3),(3,4,0)]),(4,[(0,0,1)]),(4,[(0,0,1),(1,0,1)]),(1,[(0,0,3),(1,4,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(0,[(3,1,2)]),(1,[(3,1,2)]),(4,[(3,1,2)]),(5,[(3,1,2)]),(1,[(3,1,2),(0,2,3)]),(1,[(3,1,2),(0,2,3),(2,0,1)]),(1,[(3,1,3),(2,0,1)]),(9,[(3,1,2)]),(4,[(2,0,1),(1,3,2)]),(1,[(2,0,1),(0,2,3)]),(0,[(0,0,2),(1,4,1)]),(4,[(0,0,2),(3,3,1)]),(0,[(3,0,2),(3,4,2)]),(4,[(0,0,2)]),(5,[(0,0,2)]),(5,[(0,0,2),(1,3,1)]),(1,[(0,0,2),(0,2,3)]),(3,[(1,0,2)]),(4,[(1,0,2)]),(6,[(0,1,2),(1,3,0)]),(3,[(2,0,2)]),(4,[(2,0,2)]),(5,[(2,0,2)]),(8,[(0,0,2),(0,0,1)]),(0,[(0,0,2),(3,4,1)]),(9,[(3,0,1)]),(7,[(2,0,1)]),(1,[(0,0,2),(3,4,1)]),(0,[(3,0,2)]),(1,[(3,0,2)]),(1,[(0,2,3),(3,4,0)]),(4,[(2,0,2),(3,0,2)]),(0,[(0,0,3),(3,4,2)]),(4,[(1,1,2)]),(5,[(1,1,2)]),(0,[(3,1,2),(1,4,0)]),(1,[(3,1,2),(0,0,2)]),(0,[(3,1,2),(0,0,2)]),(0,[(3,1,3),(1,4,0)]),(4,[(3,0,1)]),(1,[(0,2,3),(1,4,0)]),(4,[(3,0,2)]),(5,[(3,0,2)]),(4,[(1,0,2),(2,3,1)]),(0,[(3,1,3),(3,4,2)]),(1,[(3,1,3),(3,4,2)]),(4,[(0,1,2)]),(5,[(0,1,2)]),(2,[(2,0,3)]),(1,[(3,0,2),(1,4,1)]),(2,[(0,2,3),(1,4,0)]),(1,[(3,0,3),(1,4,1)]),(4,[(1,1,2),(0,3,0)]),(5,[(1,1,2),(0,3,0)]),(4,[(1,1,2),(2,3,0)]),(4,[(2,1,2)]),(9,[(0,1,2)]),(10,[(3,1,2)]),(1,[(0,2,3),(2,4,1)]),(4,[(3,1,2),(2,1,2)]),(9,[(3,0,1),(3,3,2)]),(8,[(2,0,2)]),(1,[(3,1,2),(3,4,0)]),(0,[(3,1,2),(3,4,0)]),(2,[(3,0,3)]),(2,[(1,0,3)]),(2,[(3,0,3),(3,4,2)]),(2,[(1,2,3)]),(4,[(3,0,1),(3,3,2)]),(2,[(1,2,3),(0,4,0)]),(2,[(0,0,3),(1,1,3)]),(8,[(0,0,2)]),(1,[(0,2,3),(2,4,0)]),(2,[(3,0,3),(1,4,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,6,7,10,11,14,15,22,23,24,25],[0,1,3,4,5,8,9,12,13,16,17,18,19,20,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,64,128,1024,2048,16384,32768,4194304,8388608,16777216,33554432]
def s10_QM : List Nat := [1,2,8,16,32,256,512,4096,8192,65536,131072,262144,524288,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 135 135 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[9,4,2,11,0,1,10,16,5,74,8,7,21,26,68,19],[30,6,12,47,63,23,102,25,34,82,75,41,76,94,20,35],[42,37,71,135,3,49,64,136,162,79,104,43,147,159,161,175],[103,137,160,164,138,139,143,144,146,148,165,168,177,181,182,187],[95,31,93,105,142,145,86,156,176,22,36,140,151,153,154,157],[50,72,180,188,189,56,191,45,204,207,212,39,40,222,125,59],[89,141,149,150,166,170,185,190,192,193,194,195,117,197,199,200],[202,203,129,206,107,210,213,48,51,246,249,250,54,106,152,155],[158,163,167,171,172,173,174,92,178,186,196,201,208,211,214,215],[27,28,33,46,44,225,237,255,256,257,258,97,98,292,110,123],[124,99,55,83,60,90,169,183,184,113,198,216,217,32,52,67],[223,226,236,88,85,238,73,244,245,248,261,263,264,271,273,278],[315,58,356,112,109,395,397,398,13,14,17,18,62,61,121,57],[179,127,205,209,15,24,218,220,221,224,227,228,229,230,232,233],[234,235,239,240,241,242,243,251,259,262,266,267,268,269,270,274],[275,281,284,293,305,307,314,318,320,323,327,336,347,348,349,351],[352,355,357,366,382,96,394,401,84,114,131]]
def s10_d_2 : List (List Nat) := [[w54,w55,w56],[w57,w54,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [20703]) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3_0 : List (List Nat) := [[w58,w4,w59,w55],[w60,w4,w2,w55],[w4,w2,w61,w55],[w62,w58,w4,w55],[w63,w4,w2,w64],[w65,w4,w66,w64],[w65,w4,w2,w67],[w68,w4,w69,w55],[w54,w70,w4,w55],[w3,w71,w69,w55],[w58,w4,w69,w55],[w54,w4,w2,w55],[w69,w55,w56,w72],[w57,w69,w55,w72],[w73,w4,w69,w55],[w54,w4,w69,w55],[w54,w4,w55],[w70,w4,w74,w55],[w75,w68,w4,w55],[w68,w2,w55,w56],[w58,w70,w55,w56],[w57,w68,w2,w55],[w57,w58,w70,w55],[w76,w4,w2,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_0 : LevelN true s10_T 3 s10_d_3_0 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 21 [14739274203512905419,10145426664978111735,54975647628]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3_1 : List (List Nat) := [[w58,w77,w4,w55],[w4,w78,w55,w79],[w80,w4,w55,w25],[w81,w4,w82,w55],[w81,w83,w4,w55],[w57,w58,w84,w25],[w57,w81,w84,w2],[w4,w85,w55,w79]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3_1 : LevelN true s10_T 3 s10_d_3_1 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 0 []) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
def s10_d_3 : List (List Nat) := (s10_d_3_0 ++ s10_d_3_1)
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := (LevelN_append s10_l_3_0 s10_l_3_1)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 32 = s10_d_3.length := rfl
def s10_d_4_0 : List (List Nat) := [[w3,w4,w86,w55,w53],[w57,w3,w87,w53,w88],[w4,w2,w59,w55,w72],[w3,w4,w2,w89,w88],[w62,w3,w4,w2,w64],[w62,w4,w2,w55,w72],[w63,w4,w2,w90,w88],[w65,w4,w66,w90,w88],[w65,w4,w2,w90,w91],[w51,w65,w4,w2,w64],[w65,w48,w3,w4,w64],[w3,w71,w2,w92,w88],[w3,w4,w93,w94,w88],[w48,w3,w4,w95,w88],[w57,w65,w48,w3,w88],[w3,w4,w96,w25,w88],[w57,w65,w97,w3,w25],[w98,w3,w4,w69,w88],[w57,w3,w69,w25,w88],[w99,w3,w4,w69,w55],[w100,w3,w4,w69,w88],[w101,w3,w70,w4,w88],[w3,w70,w4,w69,w102],[w70,w4,w69,w55,w72]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 32) (nx := s10_x_3) (decHints s10_P 23 [14383773505429474507,12496190377340041936,3334886610632735]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w3,w103,w69,w25,w88],[w3,w104,w69,w25,w88],[w3,w71,w69,w25,w88],[w97,w3,w4,w69,w55],[w4,w2,w69,w55,w72],[w3,w105,w4,w69,w55],[w106,w3,w4,w69,w55],[w3,w69,w25,w56,w88],[w4,w69,w55,w72],[w3,w69,w55,w56,w88],[w57,w3,w69,w55,w88],[w3,w70,w4,w107,w88],[w75,w100,w3,w4,w88],[w75,w3,w70,w4,w102],[w75,w70,w4,w55,w72],[w75,w3,w4,w108,w88],[w57,w99,w3,w2,w25],[w57,w3,w82,w25,w88],[w97,w3,w109,w4,w53],[w110,w100,w3,w4,w88],[w101,w100,w3,w4,w88],[w3,w4,w111,w53,w88],[w3,w70,w104,w53,w88],[w3,w71,w70,w2,w55]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 32) (nx := s10_x_3) (decHints s10_P 31 [14690074566727683021,1066072175570761675,1147605877289433135,14781414255882907899]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_2 : List (List Nat) := [[w70,w2,w55,w56,w72],[w57,w70,w2,w55,w72],[w112,w3,w4,w113,w88],[w114,w3,w4,w2,w88],[w3,w4,w113,w2,w102],[w3,w4,w93,w55,w53],[w115,w3,w4,w2,w88],[w3,w105,w4,w116,w25],[w3,w117,w104,w25,w88],[w97,w3,w117,w4,w55],[w3,w4,w118,w53,w88],[w3,w4,w119,w25,w88],[w57,w97,w3,w4,w53],[w3,w120,w2,w25,w88],[w121,w4,w122,w2,w25],[w123,w4,w122,w2,w25],[w124,w4,w122,w2,w25],[w51,w4,w122,w2,w25],[w77,w4,w2,w55,w72],[w48,w4,w55,w79,w72],[w3,w104,w2,w92,w88],[w3,w125,w2,w25,w88],[w3,w4,w118,w126,w88],[w3,w4,w127,w2,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_2 : LevelN true s10_T 4 s10_d_4_2 := levelStep_fast (nl := 32) (nx := s10_x_3) (decHints s10_P 14 [4754692818334850845,15370567801037122801,2002]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_3 : List (List Nat) := [[w3,w128,w113,w2,w88],[w4,w82,w55,w25,w72],[w129,w4,w2,w55,w25],[w58,w109,w4,w55,w25],[w81,w109,w4,w2,w55],[w3,w82,w25,w56,w88],[w130,w3,w2,w25,w88],[w83,w4,w55,w25,w72],[w57,w84,w2,w25,w72],[w58,w4,w55,w25,w79],[w81,w4,w2,w55,w79]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_3 : LevelN true s10_T 4 s10_d_4_3 := levelStep_fast (nl := 32) (nx := s10_x_3) (decHints s10_P 19 [13525400188696255549,15624763073239055819,7395014057071]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := ((s10_d_4_0 ++ s10_d_4_1) ++ (s10_d_4_2 ++ s10_d_4_3))
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append (LevelN_append s10_l_4_0 s10_l_4_1) (LevelN_append s10_l_4_2 s10_l_4_3))
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 83 = s10_d_4.length := by decide +kernel
def s10_d_5_0 : List (List Nat) := [[w65,w3,w4,w59,w25,w88],[w65,w3,w4,w86,w25,w88],[w3,w4,w69,w87,w25,w88],[w3,w70,w4,w87,w53,w88],[w3,w117,w4,w87,w25,w88],[w3,w4,w59,w87,w53,w88],[w3,w4,w86,w25,w53,w88],[w131,w3,w4,w25,w53,w88],[w3,w4,w87,w55,w53,w88],[w3,w4,w59,w69,w25,w88],[w3,w4,w2,w132,w25,w88],[w133,w3,w4,w2,w25,w88],[w3,w4,w2,w59,w55,w88],[w134,w3,w4,w2,w59,w88],[w3,w4,w2,w135,w25,w88],[w136,w3,w4,w2,w25,w88],[w3,w4,w2,w86,w55,w25],[w3,w4,w2,w137,w25,w88],[w57,w3,w2,w87,w25,w88],[w3,w4,w87,w25,w79,w88],[w138,w3,w4,w2,w25,w88],[w3,w4,w2,w139,w25,w88],[w65,w3,w4,w69,w25,w88],[w62,w3,w4,w2,w90,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_0 : LevelN true s10_T 5 s10_d_5_0 := levelStep_fast (nl := 83) (nx := s10_x_4) (decHints s10_P 55 [12878258418422691698,5958901624582880460,5486602978971053332,4808932581826116280,48868277283943749]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_1 : List (List Nat) := [[w62,w3,w4,w2,w140,w88],[w62,w3,w77,w2,w25,w88],[w62,w3,w4,w69,w25,w88],[w141,w3,w4,w2,w25,w88],[w3,w4,w2,w142,w25,w88],[w62,w3,w4,w2,w55,w88],[w134,w62,w3,w4,w2,w88],[w51,w65,w4,w2,w90,w88],[w65,w48,w3,w4,w90,w88],[w65,w112,w3,w4,w25,w88],[w65,w3,w4,w2,w25,w64],[w65,w3,w4,w143,w25,w88],[w144,w3,w4,w2,w140,w88],[w65,w48,w3,w4,w140,w88],[w3,w70,w4,w2,w140,w88],[w145,w3,w4,w2,w140,w88],[w3,w4,w2,w146,w25,w88],[w147,w3,w4,w2,w25,w88],[w65,w3,w4,w93,w25,w88],[w65,w3,w4,w2,w94,w88],[w65,w3,w4,w2,w92,w88],[w148,w3,w4,w2,w149,w25],[w148,w3,w71,w2,w25,w88],[w148,w3,w4,w93,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_1 : LevelN true s10_T 5 s10_d_5_1 := levelStep_fast (nl := 83) (nx := s10_x_4) (decHints s10_P 65 [4993413663395890188,7131088364033217201,724812155873765647,11316501395400218118,6650766778229113868,17601528454358353412,131811606536379721]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_2 : List (List Nat) := [[w148,w3,w4,w2,w94,w88],[w148,w3,w4,w2,w92,w88],[w3,w4,w2,w92,w25,w88],[w3,w4,w2,w92,w88],[w148,w3,w4,w2,w55,w25],[w65,w97,w3,w4,w149,w25],[w3,w105,w4,w2,w149,w25],[w150,w3,w4,w2,w25,w88],[w65,w48,w3,w70,w4,w88],[w65,w3,w4,w2,w25,w102],[w145,w65,w48,w3,w4,w88],[w65,w97,w3,w105,w4,w25],[w65,w48,w3,w103,w25,w88],[w65,w48,w3,w77,w25,w88],[w65,w151,w3,w4,w25,w88],[w65,w3,w4,w152,w25,w88],[w65,w48,w3,w4,w55,w88],[w134,w65,w48,w3,w4,w88],[w65,w97,w3,w104,w25,w88],[w65,w97,w3,w71,w25,w88],[w65,w3,w4,w113,w25,w88],[w65,w97,w3,w4,w55,w25],[w3,w4,w2,w25,w95,w88],[w153,w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_2 : LevelN true s10_T 5 s10_d_5_2 := levelStep_fast (nl := 83) (nx := s10_x_4) (decHints s10_P 55 [4975868205924621574,2255261428305216799,3117978275096356293,4674715737523618306,2272975392819081970,378324278742093297]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_3 : List (List Nat) := [[w65,w3,w2,w25,w56,w88],[w57,w65,w3,w2,w25,w88],[w154,w3,w4,w2,w25,w88],[w155,w3,w4,w2,w25,w88],[w65,w3,w4,w156,w25,w88],[w3,w70,w4,w69,w53,w88],[w48,w3,w70,w4,w69,w88],[w157,w3,w70,w4,w69,w88],[w157,w3,w4,w69,w25,w88],[w3,w109,w4,w69,w25,w88],[w99,w3,w4,w69,w25,w88],[w3,w70,w4,w69,w158,w88],[w159,w3,w70,w4,w69,w88],[w3,w70,w4,w69,w55,w88],[w134,w3,w70,w4,w69,w88],[w48,w3,w4,w69,w25,w88],[w97,w3,w4,w69,w25,w88],[w3,w4,w2,w160,w25,w88],[w106,w3,w4,w2,w25,w88],[w3,w4,w2,w69,w55,w88],[w134,w3,w4,w2,w69,w88],[w3,w117,w4,w69,w25,w88],[w3,w105,w4,w69,w25,w88],[w161,w3,w4,w69,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_3 : LevelN true s10_T 5 s10_d_5_3 := levelStep_fast (nl := 83) (nx := s10_x_4) (decHints s10_P 73 [379922310405500706,2447507887159457010,13903825025623176735,3110673368970540063,15513566833859670815,311509591705850839,14689663797118573611,525669314040646423]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_4 : List (List Nat) := [[w159,w3,w4,w69,w25,w88],[w3,w4,w160,w69,w25,w88],[w106,w3,w4,w69,w25,w88],[w3,w4,w69,w55,w25,w88],[w3,w4,w69,w55,w88],[w134,w3,w4,w69,w88],[w3,w77,w70,w2,w25,w88],[w75,w157,w3,w70,w4,w88],[w75,w3,w109,w4,w25,w88],[w75,w99,w3,w4,w25,w88],[w75,w3,w70,w4,w158,w88],[w75,w3,w70,w4,w55,w88],[w134,w75,w3,w70,w4,w88],[w3,w70,w4,w2,w162,w88],[w3,w70,w4,w163,w2,w88],[w57,w3,w70,w2,w25,w88],[w3,w70,w4,w82,w25,w88],[w164,w3,w70,w4,w2,w88],[w99,w3,w109,w4,w2,w25],[w57,w3,w109,w2,w25,w88],[w3,w109,w4,w82,w25,w88],[w3,w4,w2,w82,w25,w88],[w3,w4,w82,w25,w88],[w165,w3,w109,w4,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_4 : LevelN true s10_T 5 s10_d_5_4 := levelStep_fast (nl := 83) (nx := s10_x_4) (decHints s10_P 100 [8635453460519769931,10591536900291165483,12808995735948718623,17298268081259461810,8264923340715298230,13209303054881901515,18090857382971968418,7060042647959326596,12809594271910820687,14194518388835631730,4984108392469175373,13411204140338256939,1216]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_5 : List (List Nat) := [[w164,w3,w109,w4,w2,w88],[w3,w109,w4,w2,w53,w88],[w48,w3,w109,w4,w2,w88],[w97,w3,w109,w4,w2,w25],[w99,w3,w70,w4,w2,w55],[w3,w4,w2,w166,w25,w88],[w99,w3,w105,w4,w2,w25],[w99,w3,w4,w2,w53,w88],[w48,w99,w3,w4,w2,w88],[w99,w3,w4,w2,w55,w25],[w100,w3,w70,w4,w2,w88],[w100,w3,w4,w2,w88],[w112,w3,w70,w4,w2,w88],[w112,w3,w70,w4,w88],[w3,w70,w4,w2,w102,w88],[w3,w70,w4,w2,w102],[w3,w70,w105,w4,w2,w55],[w98,w3,w70,w4,w2,w88],[w97,w3,w70,w4,w53,w88],[w3,w70,w4,w2,w167,w88],[w3,w70,w103,w2,w25,w88],[w48,w3,w70,w103,w2,w88],[w48,w3,w77,w70,w2,w88],[w151,w3,w70,w4,w2,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_5 : LevelN true s10_T 5 s10_d_5_5 := levelStep_fast (nl := 83) (nx := s10_x_4) (decHints s10_P 75 [10439925529616106740,15656803984163299599,5719717711593259252,3413735140493384189,434049834631479546,7031513332448626272,1090142823227851149,208225]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_6 : List (List Nat) := [[w3,w70,w4,w2,w152,w88],[w3,w4,w111,w2,w25,w88],[w3,w168,w4,w2,w25,w88],[w3,w70,w104,w2,w25,w88],[w3,w71,w70,w2,w25,w88],[w97,w3,w70,w4,w2,w55],[w3,w70,w2,w25,w56,w88],[w3,w70,w2,w55,w56,w88],[w57,w3,w70,w2,w55,w88],[w3,w70,w4,w2,w79,w88],[w3,w70,w4,w108,w2,w88],[w3,w70,w4,w2,w156,w88],[w112,w3,w105,w4,w25,w88],[w3,w105,w4,w2,w25,w102],[w169,w3,w4,w2,w25,w88],[w3,w4,w2,w170,w25,w88],[w112,w97,w3,w4,w25,w88],[w169,w112,w3,w4,w25,w88],[w112,w3,w4,w170,w25,w88],[w3,w4,w113,w2,w158,w88],[w3,w4,w171,w2,w25,w88],[w97,w3,w4,w2,w25,w102],[w3,w4,w2,w25,w172,w88],[w3,w4,w2,w25,w102,w172]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_6 : LevelN true s10_T 5 s10_d_5_6 := levelStep_fast (nl := 83) (nx := s10_x_4) (decHints s10_P 74 [15137820038744383301,1373425328470494983,18261816098214313417,14100846325481664694,17295708162926642271,1131246071796480946,4261547641703478596,24645]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_7 : List (List Nat) := [[w169,w3,w4,w2,w25,w102],[w3,w4,w2,w173,w25,w88],[w174,w3,w4,w2,w25,w88],[w3,w4,w2,w143,w55,w88],[w3,w105,w4,w2,w25,w175],[w48,w3,w4,w2,w175,w88],[w3,w4,w2,w25,w176,w88],[w97,w3,w4,w2,w25,w175],[w145,w3,w4,w2,w162,w88],[w145,w3,w4,w163,w2,w88],[w145,w164,w3,w4,w2,w88],[w145,w3,w105,w4,w2,w55],[w145,w151,w3,w4,w2,w88],[w145,w3,w4,w2,w152,w88],[w177,w3,w4,w2,w25,w88],[w145,w97,w3,w4,w2,w55],[w145,w3,w4,w2,w79,w88],[w48,w3,w4,w162,w25,w88],[w97,w3,w4,w162,w25,w88],[w3,w4,w2,w178,w25,w88],[w179,w3,w4,w2,w25,w88],[w3,w4,w2,w180,w25,w88],[w3,w4,w2,w181,w25,w88],[w97,w3,w4,w163,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_7 : LevelN true s10_T 5 s10_d_5_7 := levelStep_fast (nl := 83) (nx := s10_x_4) (decHints s10_P 51 [5071410819045060614,5694256625438049574,5842359915963831358,52674601067218004]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_8 : List (List Nat) := [[w3,w4,w163,w2,w55,w25],[w157,w3,w77,w2,w25,w88],[w182,w3,w4,w2,w25,w88],[w157,w3,w71,w2,w25,w88],[w157,w3,w4,w113,w2,w88],[w57,w157,w3,w2,w25,w88],[w97,w3,w105,w4,w93,w25],[w3,w4,w93,w25,w53,w88],[w3,w4,w2,w183,w25,w88],[w184,w3,w4,w2,w25,w88],[w3,w4,w2,w93,w55,w25],[w3,w105,w4,w2,w94,w88],[w3,w105,w4,w2,w92,w88],[w3,w105,w4,w82,w25,w88],[w3,w109,w4,w2,w185,w88],[w3,w105,w4,w2,w55,w185],[w186,w164,w3,w4,w2,w88],[w164,w3,w105,w4,w2,w55],[w3,w4,w2,w187,w25,w88],[w97,w164,w3,w4,w2,w25],[w3,w105,w4,w2,w188,w25],[w3,w189,w105,w4,w2,w25],[w3,w190,w4,w2,w25,w88],[w191,w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_8 : LevelN true s10_T 5 s10_d_5_8 := levelStep_fast (nl := 83) (nx := s10_x_4) (decHints s10_P 44 [2245919966081928120,15017287778986800216,17487976278491794929,4998178782807324173,163584540092904012]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_9 : List (List Nat) := [[w97,w3,w105,w4,w25,w53],[w3,w105,w4,w2,w55,w53],[w3,w105,w4,w2,w25,w167],[w3,w4,w192,w2,w25,w88],[w3,w193,w4,w2,w25,w88],[w151,w3,w105,w4,w2,w25],[w48,w3,w105,w4,w2,w55],[w97,w3,w105,w104,w2,w25],[w97,w3,w71,w105,w2,w25],[w3,w105,w4,w113,w2,w25],[w3,w105,w2,w55,w25,w56],[w57,w3,w105,w2,w55,w25],[w3,w105,w4,w2,w25,w79],[w48,w3,w4,w188,w25,w88],[w3,w4,w2,w194,w25,w88],[w195,w3,w4,w2,w25,w88],[w161,w3,w4,w116,w25,w88],[w3,w189,w4,w116,w25,w88],[w3,w4,w2,w116,w25,w88],[w3,w4,w116,w25,w88],[w196,w3,w189,w4,w25,w88],[w3,w189,w4,w2,w53,w88],[w48,w3,w189,w4,w2,w88],[w3,w197,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_9 : LevelN true s10_T 5 s10_d_5_9 := levelStep_fast (nl := 83) (nx := s10_x_4) (decHints s10_P 59 [2616705866225742098,2253504021108307027,14029933040825527322,5958757272409797297,17357631363603350196,194870984398744514]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_10 : List (List Nat) := [[w198,w3,w4,w2,w25,w88],[w199,w3,w4,w2,w25,w88],[w97,w3,w117,w4,w25,w88],[w3,w117,w4,w2,w55,w88],[w3,w4,w200,w2,w25,w88],[w3,w4,w104,w25,w53,w88],[w97,w3,w4,w113,w53,w88],[w97,w3,w4,w55,w53],[w57,w3,w4,w2,w53,w88],[w151,w3,w4,w55,w53,w88],[w201,w3,w4,w2,w25,w88],[w62,w3,w103,w2,w25,w88],[w48,w3,w4,w122,w2,w25],[w3,w4,w122,w2,w25,w88],[w3,w4,w122,w2,w25],[w159,w3,w77,w2,w25,w88],[w202,w3,w4,w2,w25,w88],[w3,w77,w4,w2,w55,w88],[w134,w3,w77,w4,w2,w88],[w48,w3,w4,w25,w79,w88],[w151,w3,w4,w2,w152,w25],[w3,w203,w4,w2,w25,w88],[w151,w3,w4,w25,w79,w88],[w151,w3,w4,w113,w2,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_10 : LevelN true s10_T 5 s10_d_5_10 := levelStep_fast (nl := 83) (nx := s10_x_4) (decHints s10_P 86 [18334133130865165637,314460217946825170,1090701233312887311,13046735653093647285,3387816391769930515,1170878983106851773,17674500842424496447,8882569552668077556,13555688866537750383,17653018973117301751,1201827429609797]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_11 : List (List Nat) := [[w48,w3,w4,w2,w152,w55],[w204,w3,w4,w2,w25,w88],[w3,w4,w2,w152,w55,w25],[w57,w48,w3,w4,w2,w88],[w48,w3,w4,w55,w79,w88],[w48,w3,w205,w4,w2,w88],[w97,w3,w4,w2,w94,w88],[w97,w3,w4,w2,w92,w88],[w148,w3,w104,w2,w25,w88],[w97,w3,w4,w118,w2,w88],[w206,w97,w3,w4,w2,w88],[w3,w4,w118,w2,w25,w88],[w3,w4,w118,w2,w88],[w131,w3,w71,w2,w25,w88],[w207,w3,w4,w2,w25,w88],[w3,w71,w4,w2,w55,w25],[w151,w3,w4,w2,w208,w88],[w97,w3,w4,w2,w55,w208],[w97,w3,w128,w2,w25,w88],[w97,w3,w209,w2,w25,w88],[w210,w3,w4,w113,w2,w88],[w97,w3,w4,w113,w2,w55],[w211,w3,w4,w2,w25,w88],[w57,w97,w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_11 : LevelN true s10_T 5 s10_d_5_11 := levelStep_fast (nl := 83) (nx := s10_x_4) (decHints s10_P 81 [2599695980007866267,2250399490908616495,7204949462574429637,8882570738959597435,8877483331041568575,2177278744316065599,4992799972174722975,1241651560175346168,18311419507872231430,5500048803775963011,66133995]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_d_5_12 : List (List Nat) := [[w97,w3,w4,w55,w25,w79],[w109,w4,w2,w55,w25,w72],[w3,w4,w82,w55,w25,w88],[w3,w109,w2,w25,w56,w88],[w83,w3,w4,w55,w25,w88],[w83,w3,w4,w2,w25,w88],[w83,w3,w4,w25,w88],[w57,w84,w3,w2,w25,w88],[w3,w4,w2,w212,w25,w88],[w4,w2,w55,w25,w79,w72],[w3,w213,w4,w2,w25,w88],[w214,w3,w4,w2,w25,w88],[w3,w4,w2,w215,w25,w88],[w3,w216,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5_12 : LevelN true s10_T 5 s10_d_5_12 := levelStep_fast (nl := 83) (nx := s10_x_4) (decHints s10_P 59 [9942751498498060588,17392667750083983935,14972141369533730801,3709836879400809983,5743199911323368571,17996392860883371516,380278477587258391,69]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_d_5 : List (List Nat) := (((s10_d_5_0 ++ (s10_d_5_1 ++ s10_d_5_2)) ++ (s10_d_5_3 ++ (s10_d_5_4 ++ s10_d_5_5))) ++ ((s10_d_5_6 ++ (s10_d_5_7 ++ s10_d_5_8)) ++ ((s10_d_5_9 ++ s10_d_5_10) ++ (s10_d_5_11 ++ s10_d_5_12))))
set_option maxRecDepth 16384 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := (LevelN_append (LevelN_append (LevelN_append s10_l_5_0 (LevelN_append s10_l_5_1 s10_l_5_2)) (LevelN_append s10_l_5_3 (LevelN_append s10_l_5_4 s10_l_5_5))) (LevelN_append (LevelN_append s10_l_5_6 (LevelN_append s10_l_5_7 s10_l_5_8)) (LevelN_append (LevelN_append s10_l_5_9 s10_l_5_10) (LevelN_append s10_l_5_11 s10_l_5_12))))
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 302 = s10_d_5.length := by decide +kernel
def s10_d_6_0 : List (List Nat) := [[w65,w3,w4,w87,w25,w88],[w3,w70,w4,w2,w87,w25,w88],[w145,w3,w4,w2,w87,w25,w88],[w3,w105,w4,w2,w87,w25,w88],[w3,w4,w87,w25,w53,w88],[w3,w4,w2,w59,w87,w25,w88],[w3,w4,w2,w59,w25,w88],[w217,w3,w4,w2,w87,w25,w88],[w159,w3,w4,w2,w25,w88],[w3,w4,w2,w86,w87,w25,w88],[w3,w4,w2,w86,w25,w88],[w131,w3,w4,w2,w25,w88],[w3,w4,w2,w87,w55,w25,w88],[w134,w3,w4,w2,w87,w25,w88],[w62,w65,w3,w4,w2,w25,w88],[w62,w3,w4,w2,w25,w88],[w65,w3,w4,w2,w25,w90,w88],[w144,w65,w3,w4,w2,w25,w88],[w65,w3,w4,w2,w140,w25,w88],[w3,w4,w2,w140,w25,w88],[w148,w65,w3,w4,w2,w25,w88],[w148,w3,w4,w2,w25,w88],[w65,w3,w4,w2,w149,w25,w88],[w3,w4,w2,w149,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_0 : LevelN true s10_T 6 s10_d_6_0 := levelStep_fast (nl := 302) (nx := s10_x_5) (decHints s10_P 466 [8871589287828109727,4378497342974179743,806317214974476474,17874991638334519082,17431087763934360032,139866320707659689,10445588575146135783,7882976511348161826,13141316740661246146,17673637064353333681,630984844145680229,1977726531470045698,15983585205098870555,4829934796381667025,1960771241447198291,17848468440343572755,12734621867923438375,6878679653419873786,6869303646466951863,2536109455082318519,1142695889215533739,6001804200990928906,5692619262891672334,8911352264119266099,12734633199631721387,13628771128030924282,11606321722932804111,1069512010299879435,17379112734565338016,4900744211188690260,15856098189472775293,17415896049489694481,1141891406138191634,5737789536986287990,13405839002682003239,14119005073558250225,10732958349089108688,6647123988826570508,4543583109761024196,1093054904389345484,17371740228779950886,1224432691317595344,8212522001128619343,1090139702866334708,8002347262467059966,4578872683005981437,12974605045197553085,2358350676376418488,17674032330622861811,2371342563271198007,7796558829446099233,61768347833879916]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_1 : List (List Nat) := [[w65,w3,w70,w4,w2,w25,w88],[w65,w3,w4,w2,w25,w158,w88],[w145,w65,w3,w4,w2,w25,w88],[w65,w157,w3,w4,w2,w25,w88],[w65,w3,w105,w4,w2,w25,w88],[w65,w161,w3,w4,w2,w25,w88],[w65,w48,w3,w4,w25,w88],[w65,w97,w3,w4,w25,w88],[w65,w3,w4,w2,w55,w25,w88],[w134,w65,w3,w4,w2,w25,w88],[w3,w70,w4,w2,w69,w25,w88],[w3,w70,w4,w69,w25,w88],[w3,w4,w2,w69,w25,w88],[w3,w4,w69,w25,w88],[w62,w3,w70,w4,w2,w25,w88],[w75,w3,w70,w4,w25,w88],[w157,w3,w70,w4,w2,w25,w88],[w157,w3,w70,w4,w2,w88],[w3,w109,w70,w4,w2,w25,w88],[w3,w109,w4,w2,w25,w88],[w99,w3,w70,w4,w2,w25,w88],[w99,w3,w4,w2,w25,w88],[w3,w70,w4,w2,w158,w88],[w3,w70,w105,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_1 : LevelN true s10_T 6 s10_d_6_1 := levelStep_fast (nl := 302) (nx := s10_x_5) (decHints s10_P 522 [2237068896232414048,68293668410957604,11743711189485010223,13429749357348849154,13443791487480894240,839950055026856176,2981248757300989746,17897188342198465778,18405969725169283843,6887684294554771333,1780117245258609144,12948448471514919694,430292224147790003,17920427919888695091,2273177553448763207,15337078324191566013,7209692016409841416,15128504996885560863,1307715951226030576,14175014630611161048,12970119681461563495,8956389157868189488,8609839584840010571,3100715558232005403,17434383550306680619,8410416915309908191,6103860425990278731,15111763368223262660,1962754837394964982,1970309111785598839,11486424660861121314,5425558495616007295,5437951915809093575,12805823959274080075,3094732370176505716,3110644803933534157,8644425798509065391,3392048687842980358,12817724702644614096,9196554394398130080,10950642784637257721,7059304097013549839,18090872814609036831,17847870905292337063,288286454134993079,3726719609927354352,17536736264139276155,9155253164486362791,5710449630538268443,18131421427525771189,17356814633583046889,17451150450381229564,11412075250296754117,12616827737585250143,5264250244815254520,3649591361929220356,11509507380760279313,10488611947130355470,18131226043984797702,17356942984888835994,9224426657217769483,17866302105498783841,42985456]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_2 : List (List Nat) := [[w161,w3,w70,w4,w2,w25,w88],[w3,w70,w4,w2,w53,w88],[w48,w3,w70,w4,w2,w25,w88],[w48,w3,w70,w4,w2,w88],[w97,w3,w70,w4,w2,w25,w88],[w3,w70,w4,w2,w55,w25,w88],[w3,w70,w4,w2,w55,w88],[w134,w3,w70,w4,w2,w88],[w3,w105,w4,w2,w25,w158,w88],[w112,w3,w4,w2,w25,w88],[w112,w3,w4,w25,w88],[w97,w3,w4,w2,w25,w158,w88],[w3,w4,w2,w25,w102,w88],[w3,w4,w2,w25,w102],[w3,w4,w2,w143,w25,w88],[w3,w4,w2,w25,w175,w88],[w145,w157,w3,w4,w2,w88],[w145,w3,w105,w4,w2,w25,w88],[w145,w161,w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_2 : LevelN true s10_T 6 s10_d_6_2 := levelStep_fast (nl := 302) (nx := s10_x_5) (decHints s10_P 490 [28924504902462214,13771762333690277990,16046279224131973665,5472875318340682169,13453929663116193888,8002335936986679024,3752025306558502640,8150939795633282547,1953162497415901295,17445735433514709103,16130775326668132325,16114193887322830865,6856026270640700177,7636704295365349151,2157663008549352879,13337726616739921873,7625735433921208255,12319832829524221696,1287815840574672409,152551916687138302,3540356170881406095,6922056923900681712,15528404907887298054,16130692653184563967,2618110101137322785,16073782416562455091,7740313397295973921,15195158281068940550,17321372422576857024,18195138369213510400,481891954920120316,17428961283589333099,16068951086228255261,1421767349036120609,7350369500801392424,6919007069320689328,3634177510880517638,13977131644107039724,11385383266207670252,6980697098939293702,269938707233108192,18167272424032333598,7124960821098045981,462581405261759494,152561752965001020,3593762487326072608,312530044482641922,13456507959580713044,13773469869837246222,17527447905242054329,3593606447409884154,17511691212663157559,17295700472972214724,16934386177576768285]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_3 : List (List Nat) := [[w145,w48,w3,w4,w2,w88],[w145,w97,w3,w4,w2,w25,w88],[w145,w3,w4,w2,w55,w88],[w157,w3,w4,w2,w162,w25,w88],[w3,w4,w2,w162,w25,w88],[w84,w3,w4,w2,w25,w88],[w157,w3,w4,w163,w2,w25,w88],[w3,w4,w163,w2,w25,w88],[w157,w3,w105,w4,w2,w25,w88],[w48,w157,w3,w4,w2,w25,w88],[w97,w157,w3,w4,w2,w25,w88],[w157,w3,w4,w2,w55,w25,w88],[w3,w105,w4,w2,w93,w25,w88],[w3,w4,w2,w93,w25,w88],[w148,w3,w105,w4,w2,w25,w88],[w3,w109,w105,w4,w2,w25,w88],[w3,w105,w4,w2,w25,w185,w88],[w186,w3,w105,w4,w2,w25,w88],[w164,w3,w105,w4,w2,w25,w88],[w164,w3,w4,w2,w25,w88],[w161,w3,w105,w4,w2,w25],[w3,w105,w4,w2,w25,w53,w88],[w48,w3,w105,w4,w2,w25,w88],[w97,w3,w105,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_3 : LevelN true s10_T 6 s10_d_6_3 := levelStep_fast (nl := 302) (nx := s10_x_5) (decHints s10_P 470 [17302865068806287568,2158788827412841245,16072836054977503427,2157570739903860017,13600654524364555875,13835675841500459286,28710861652689166,13082942752687898419,17452399579646446590,5048443059362006727,1096333240564004597,14407050543561127670,16117499036515643871,1235145121719173441,16078752557250596543,13509448386439427137,1996732785841912699,6184926473122692479,1219268079386971060,16078756881502826512,12913807024661984577,4522049156522712571,9520032394991775841,17960882193477398714,4746523810305434603,13133023257128989067,13476735950026518923,15787556961144397622,7564555462362735375,17675137971433810907,12831337048129317736,18066961479996748029,16082964158169019421,2674568765341610321,3528778388774015455,12993412600518351067,1731288764201826301,8026854857803911647,5899434495359653906,16124565686228025735,1084898931497629521,934868416429298759,15408801946193741298,9183116403863810293,5899639973255257598,3589106398397184954,13406679634252672243,4391244875872203136,2158859525985263360,17352129799535034646,9002948477190639468,17525302610954662424,1767132852883912221,4746548685173784961,3448531487939308989,14372095]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_4 : List (List Nat) := [[w3,w105,w4,w2,w55,w25],[w161,w3,w4,w2,w188,w25,w88],[w3,w4,w2,w188,w25,w88],[w161,w3,w4,w2,w25,w218,w88],[w161,w3,w189,w4,w2,w25,w88],[w3,w189,w4,w2,w25,w88],[w161,w3,w4,w2,w25,w53,w88],[w48,w161,w3,w4,w2,w25,w88],[w3,w117,w4,w2,w25,w88],[w219,w3,w4,w2,w25,w88],[w97,w3,w4,w25,w53,w88],[w3,w4,w2,w55,w53,w88],[w3,w4,w2,w25,w167,w88],[w62,w48,w3,w4,w2,w25,w88],[w48,w3,w4,w103,w2,w25,w88],[w3,w4,w103,w2,w25,w88],[w159,w48,w3,w4,w2,w25,w88],[w48,w3,w77,w4,w2,w25,w88],[w3,w77,w4,w2,w25,w88],[w151,w48,w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_4 : LevelN true s10_T 6 s10_d_6_4 := levelStep_fast (nl := 302) (nx := s10_x_5) (decHints s10_P 509 [3321423973216819329,17513938677744619999,7052417465770337565,2160530628861631993,9867694437930864566,10372055481662521103,17362599836048750280,2539765808577941332,7052474510118547745,14469785047390533324,719195573062578726,6083507805137063731,11509507380681983483,8205284871287934990,2465472275473178097,8205438464713365811,652776456800640500,3568664957332779487,16072117281579561439,312529957289995361,16169812379392073812,2315327073128853280,1994398772663406338,16076444286940282894,4615721503782992241,220148625656717316,12686183718610399507,1005162550770296502,13335095953124036407,4256248251040002995,1418980483545674273,8205342161885118779,14928371882784519097,1180055257843033017,17706975085737718123,6697036393181470677,6558842504176054828,1288107618779212814,312530044482641921,17527148058759290964,2716281998761203741,17346231753469136475,15168650223689903138,1097807942556383159,144749734869835963,3838548213413151199,4237741757199079349,13546959754431790,16089142598835380786,11651053094301799809,2158112591233007371,9358336219152840552,5845108606197997750,17685447098840143604,17613392275507526726,14924931501603388758,18113262456718356758,11644089789734421533,11185705333827555083,2703]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_5 : List (List Nat) := [[w151,w3,w4,w2,w25,w88],[w48,w3,w4,w2,w152,w25,w88],[w3,w4,w2,w152,w25,w88],[w48,w3,w4,w2,w55,w25,w88],[w48,w3,w4,w2,w55,w88],[w134,w48,w3,w4,w2,w88],[w148,w97,w3,w4,w2,w25,w88],[w97,w3,w4,w104,w2,w25,w88],[w3,w4,w104,w2,w25,w88],[w131,w97,w3,w4,w2,w25,w88],[w97,w3,w71,w4,w2,w25,w88],[w3,w71,w4,w2,w25,w88],[w151,w97,w3,w4,w2,w25,w88],[w97,w3,w4,w2,w25,w208,w88],[w210,w97,w3,w4,w2,w25,w88],[w97,w3,w4,w113,w2,w25,w88],[w3,w4,w113,w2,w25,w88],[w97,w3,w4,w2,w55,w25],[w3,w109,w4,w2,w55,w25,w88],[w3,w4,w2,w55,w25,w56,w88],[w3,w4,w2,w25,w56,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_5 : LevelN true s10_T 6 s10_d_6_5 := levelStep_fast (nl := 302) (nx := s10_x_5) (decHints s10_P 526 [16083440881487469508,10340542437092031617,16842272615812413882,13226888438007199152,12173533231077241785,13590729107987020443,13570642300988857276,16084271778749157019,199035755528401041,1234883065930661634,2716103494306867442,14945683274847809825,16108550802746957867,16073799111653984385,7618900578957639553,17527828784252772251,2157958132411785189,1004549399879463481,1562786768127844583,76571647078633734,12328661425968930918,13636737395431150047,7419601986019466744,6874454689215648223,2159636408596569584,8886539210361868953,3329971550286231151,6980354714532610271,12186163490113850932,1374199525417914847,12794076183986118130,18067476193052442040,9352039026685726582,5143637801054576975,8004292329014116687,8570718938349953271,486143649648800079,16212412343304920560,11671676174022152671,3671209404478165471,476195185607285692,1419060184148316639,11664068339336617458,2157231212025486833,16125402902411819834,8205296981198865313,5716234474867006973,5728845148549346386,16084253679742320882,18023932804195104161,10660745962942608413,17442764323568201953,9889786006788062104,149156577537888641,1486714543271703042,17703898079764027416,14697426371437617105,11309582881245502962,11664210863632505691,16075875617653530104,16105414242873965217,16132208272586175840,1153462164182645089,6076539987525663539,16086329271250811731,17452066704601267473,72393881889786397,19988531]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6_6 : List (List Nat) := [[w57,w3,w4,w2,w55,w25,w88],[w57,w3,w4,w2,w25,w88],[w84,w3,w4,w2,w55,w25,w88],[w3,w4,w2,w55,w25,w79,w88],[w3,w4,w2,w25,w79,w88],[w151,w3,w4,w2,w55,w25,w88],[w3,w4,w220,w2,w25,w88],[w3,w205,w4,w2,w25,w88],[w3,w4,w2,w156,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6_6 : LevelN true s10_T 6 s10_d_6_6 := levelStep_fast (nl := 302) (nx := s10_x_5) (decHints s10_P 247 [16135249054786392961,17374322908650077008,4996866194456338911,83386936583163983,16971525405360066576,17388643442799589487,13743932592685670177,2161361210781933054,18139293958345922666,14034641311969269773,2160478067445592450,1093249978440212281,6129210167188108725,16094512612058153668,4553616273662930977,6610428501338218296,9232944462710553487,16112643327043125025,5044174378971494256,16169812380851979584,3619682302015573488,1995113330970374623,7711957335816799281,3044216872926840427,29826037749186832,6054633265461850265,17523231733553824854,2440733566199521061,2493623182483467778,91]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_d_6 : List (List Nat) := ((s10_d_6_0 ++ (s10_d_6_1 ++ s10_d_6_2)) ++ ((s10_d_6_3 ++ s10_d_6_4) ++ (s10_d_6_5 ++ s10_d_6_6)))
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := (LevelN_append (LevelN_append s10_l_6_0 (LevelN_append s10_l_6_1 s10_l_6_2)) (LevelN_append (LevelN_append s10_l_6_3 s10_l_6_4) (LevelN_append s10_l_6_5 s10_l_6_6)))
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 141 = s10_d_6.length := by decide +kernel
def s10_d_7_0 : List (List Nat) := [[w3,w4,w2,w87,w25,w88],[w65,w3,w4,w2,w25,w88],[w3,w70,w4,w2,w25,w88],[w3,w4,w2,w25,w158,w88],[w145,w3,w4,w2,w25,w88],[w157,w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_0 : LevelN true s10_T 7 s10_d_7_0 := levelStep_fast (nl := 141) (nx := s10_x_6) (decHints s10_P 459 [12962178838161100555,16786503554760019776,11581807920237486261,16324455918688321167,13989213132391529666,244021347077509672,12327373612923422991,10307593493733563697,16303230008961639503,5692866051326290113,10070317387777974019,12650342337807849649,12727067766424205835,17938031515459582192,14111979751984598570,3446065762451285245,4375555729862446,388509083693938020,17336314335993029679,17726241734422169154,13182628806315405462,13272008017572067887,1104223100819649777,1977631775062086897,17640846172482121164,15487909659931774928,17586305382682178288,445306809310846849,289356735732441184,3517558011982054405,2235244733428335485,148058046135004219,17505736671531830575,76562358927095520,289733066296158990,16150154708707721968,432454282582691859,4327402949261159214,4895469913188875629,12953829370008431595,17744992674079044558,3521890031613924774,17641352619056134642,6850849961541906384,6964524380796783089,3389643717037984367,14099755786103119877,4540542178900790589,13523225493989735226,12853561991084]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_1 : List (List Nat) := [[w3,w105,w4,w2,w25,w88],[w161,w3,w4,w2,w25,w88],[w3,w4,w2,w25,w53,w88],[w48,w3,w4,w2,w25,w88],[w97,w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_1 : LevelN true s10_T 7 s10_d_7_1 := levelStep_fast (nl := 141) (nx := s10_x_6) (decHints s10_P 356 [9430908435401560385,1855936243241457681,1083102925170072350,16072115432135273916,12764030212469885904,4589716744698132957,13078412786074231796,16242216276181772797,3522171224750129474,2247978861271710194,1720620433166834430,16249798350079922735,14335957305166404034,12640528909756204531,11581570172905518787,839552679403011622,818044021419455908,7998642171448134506,6338446137769274893,16285614653783878700,9164274794410178546,6132207523379347722,17883647834819857242,14410304661854203786,11176173131711767042,13414517666073218545,799945335028948896,11718096961638474399,4539880191869047266,16306119977010669045,17337451533888184832,16088002809898811850,17225703360749960432,6854811096981560415,9152442400242656255,2390892630497225471,16292266003521868065,2261932016288305905,4478688138953907999,2066029284897]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7_2 : List (List Nat) := [[w3,w4,w2,w55,w25,w88],[w134,w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_7_2 : LevelN true s10_T 7 s10_d_7_2 := levelStep_fast (nl := 141) (nx := s10_x_6) (decHints s10_P 136 [1550667766184379105,16112857024233280532,13208808509075627280,18424103059074259189,2270375097006145291,2168060025637040137,1287789467288728155,5761213012549297136,1174894274103160336,10308181274670749716,1010423706805014019,9503018629848899090,1147629493336786145,16149364970838045424,3165439249138]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
def s10_d_7 : List (List Nat) := (s10_d_7_0 ++ (s10_d_7_1 ++ s10_d_7_2))
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := (LevelN_append s10_l_7_0 (LevelN_append s10_l_7_1 s10_l_7_2))
def s10_x_7 := toC16 s10_d_7
theorem s10_n_7 : 13 = s10_d_7.length := rfl
def s10_d_8 : List (List Nat) := [[w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_8 : LevelN true s10_T 8 s10_d_8 := levelStep_fast (nl := 13) (nx := s10_x_7) (decHints s10_P 38 [4984997902578635492,2282653678375059982,3229851866822173424,1997660622625]) s10_cfg s10_l_7 s10_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 9 := lowSearch s10_B s10_l_8 (by decide +kernel)

def s11_T : Nat := 162917713122086092
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,17,21),(3,22,30),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (71777214294589695,7,[1,2,0,4],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(71777214294589695,7,[1,2,0,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,6,7,10,11,14,15,17,22,25],[0,1,4,5,8,9,12,13,16,18,19,20,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,64,128,1024,2048,16384,32768,131072,4194304,33554432]
def s11_QM : List Nat := [1,2,16,32,256,512,4096,8192,65536,262144,524288,1048576,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_7 : List (List Nat) := [[w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [143328]) s11_cfg (LevelN_nil true s11_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 7668058320836127338
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64]
def s12_QM : List Nat := [1,4,16,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 4 4 16 4369 65535 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,3,1,2,5]]
def s12_d_1 : List (List Nat) := [[w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 1 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w3,w21,w4],[w3,w21],[w65,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 1) (nx := s12_x_1) (decHints s12_P 1 [0]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 3 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 3) (nx := s12_x_2) (decHints s12_P 5 [274960]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 2939769514088999116
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,6,7,11,13],[0,1,4,5,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,64,128,2048,8192]
def s13_QM : List Nat := [1,2,16,32,256,512,1024,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 3 3 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2]]
def s13_d_5 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 13 [1302070386063583456,30]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 200413241481364168
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,64,128,512]
def s14_QM : List Nat := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s14_d_3 : List (List Nat) := [[w221,w4,w2,w25],[w3,w4,w69,w25],[w222,w4,w2,w25],[w112,w3,w4,w25],[w145,w157,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 5 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w3,w70,w4,w2,w25],[w3,w4,w2,w25,w158],[w145,w3,w4,w2,w25],[w157,w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 5) (nx := s14_x_3) (decHints s14_P 10 [439445885728]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 4 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 4) (nx := s14_x_4) (decHints s14_P 13 [16236657661324563936,1]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 1921377508921055914
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s12_B s12_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,7,9,11,12],[0,2,4,6,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,32,128,512,2048,4096]
def s15_QM : List Nat := [1,4,16,64,256,1024,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [2272]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 201539158568338124
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,8,64,128,512]
def s16_QM : List Nat := [1,2,16,32,256,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2784]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 200635360010095820
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,18,22),(3,17,25),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s17_B s1_B s1_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,6,[0,1,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(12297829382473034410,5,[1,2,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(723401728380766730,4,[1,3,4],false),(12249977906276641280,4,[1,2,4],false),(12297641735351828480,4,[1,2,3],false),(1080880403494997760,4,[0,1,4],false)]
set_option maxRecDepth 16384 in
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_7
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(5,[(1,0,1)]),(1,[(0,0,1),(1,4,2)]),(0,[(0,1,2),(3,4,0)]),(1,[(0,1,3),(3,4,0)]),(1,[(0,1,3)]),(1,[(0,1,3),(1,4,2)]),(1,[(3,1,3)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,6,7,10,11,14,15,19,22,23,25],[0,1,4,5,8,9,12,13,16,17,18,20,21,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,64,128,1024,2048,16384,32768,524288,4194304,8388608,33554432]
def s17_QM : List Nat := [1,2,16,32,256,512,4096,8192,65536,131072,262144,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 15 15 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,2,1,3,5,4,7,6,15,8,12,14,9,17,10,11],[13,22,16,18,19,20,21]]
def s17_d_4 : List (List Nat) := [[w13,w4,w223,w25,w88],[w224,w4,w223,w25,w88],[w221,w4,w69,w25,w88],[w225,w4,w69,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 4 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w13,w0,w4,w2,w25,w88],[w0,w3,w4,w223,w25,w88],[w3,w4,w223,w25,w88],[w221,w70,w4,w2,w25,w88],[w221,w4,w2,w25,w88],[w3,w70,w4,w69,w25,w88],[w3,w4,w69,w25,w88],[w157,w3,w70,w4,w2,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 4) (nx := s17_x_4) (decHints s17_P 36 [1968554175327701120,4272591195985352974,13356422571220028235,24805]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 8 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w0,w3,w4,w2,w25,w88],[w13,w3,w4,w2,w25,w88],[w3,w70,w4,w2,w25,w88],[w157,w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 8) (nx := s17_x_5) (decHints s17_P 126 [3747088534615363096,1663043326220314435,4842501340722120565,8597780797675041319,11765163212864045380,3940656733645112116,4875821931663958570,2453114553286997009,12733380624548324363,48]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
theorem s17_n_6 : 4 = s17_d_6.length := rfl
def s17_d_7 : List (List Nat) := [[w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 4) (nx := s17_x_6) (decHints s17_P 24 [279807104510950168,16315980572519508766,4]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 2938066868793384
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (281470681808895,7,[2,3,0,1],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
def s18_Z : List SliceD := [(281470681808895,7,[2,3,0,1],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,5,12,13,14,17,19],[0,1,2,4,6,7,8,9,10,11,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,4096,8192,16384,131072,524288]
def s18_QM : List Nat := [1,2,4,16,64,128,256,512,1024,2048,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_7 : List (List Nat) := [[w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [110560]) s18_cfg (LevelN_nil true s18_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 13416790641060480
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,6,[0,2,4,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[7,9,11,13,15,16,17,18,19,21],[0,1,2,3,4,5,6,8,10,12,14,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [128,512,2048,8192,32768,65536,131072,262144,524288,2097152]
def s19_QM : List Nat := [1,2,4,8,16,32,64,256,1024,4096,16384,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_6 : List (List Nat) := [[w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [126944]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 162695019067736642
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (71777214294589695,5,[1,2,0],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(71777214294589695,5,[1,2,0],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,6,9],[0,2,3,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,64,512]
def s20_QM : List Nat := [1,4,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 8191 3 13 8192 67117057 549755813887 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_5 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [53216]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 12948046500200494
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,32]
def s21_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 4095 4 12 4096 68736258049 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 16918030148870662856
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s22_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 16918030363619027706
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s23_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,4,[0,3,2,4],false),(17361641481138401520,4,[4,3,0,1],true),(18446462603027742720,4,[0,1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4,5,6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,2,8,10,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16,32,64,128,512,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s23_QM : List Nat := [1,4,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,3,2,4]]
def s23_d_4 : List (List Nat) := [[w12,w3,w4,w25,w88],[w134,w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 2 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 2) (nx := s23_x_4) (decHints s23_P 6 [70377505]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 168324604502606422
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,16,64,512]
def s24_QM : List Nat := [1,8,32,128,256,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1248]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 2867766844076088
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,5,[2,1,4,3],false) := mkSlice (w := 1) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,5,[2,1,4,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,4,5,12,13,17,19],[0,1,2,6,7,8,9,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,16,32,4096,8192,131072,524288]
def s25_QM : List Nat := [1,2,4,64,128,256,512,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [3040]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 4345785350058104
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,5,[2,1,4,3],false) := mkSlice (w := 1) s26_B s24_B s24_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,5,[2,1,4,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4,5,6,12,13,14,16,17,18,19],[0,1,2,7,8,9,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,16,32,64,4096,8192,16384,65536,131072,262144,524288]
def s26_QM : List Nat := [1,2,4,128,256,512,1024,2048,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [2272]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 2170205185142300190
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,16]
def s27_QM : List Nat := [1,32,64,128]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 15 4 4 16 4369 65535 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,3,1,2,5]]
def s27_d_1 : List (List Nat) := [[w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_1 : LevelN true s27_T 1 s27_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 0) rfl rfl (by decide +kernel)
def s27_x_1 := toC16 s27_d_1
theorem s27_n_1 : 1 = s27_d_1.length := rfl
def s27_d_2 : List (List Nat) := [[w3,w1,w2],[w1,w2],[w13,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 1) (nx := s27_x_1) (decHints s27_P 1 [0]) s27_cfg s27_l_1 s27_n_1 rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 3 = s27_d_2.length := rfl
def s27_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 3) (nx := s27_x_2) (decHints s27_P 5 [274960]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 574217714356717560
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,16,32,64,128,256,512,1024]
def s28_QM : List Nat := [1,2,4,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [1760]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 263464598351905704
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s29_B s27_B s27_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,32,128,256,512]
def s29_QM : List Nat := [1,2,4,16,64,1024,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [1248]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 191405904785572520
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s30_B s27_B s27_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[3,5,7,9],[0,1,2,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [8,32,128,512]
def s30_QM : List Nat := [1,2,4,16,64,256,1024,2048,4096,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 4095 4 12 4096 68736258049 281474976710655 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w3,w4,w2,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [2272]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 2852863307555498
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,17,21),(3,3,11),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,7,9,13,17,19],[0,2,4,6,8,10,11,12,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [2,8,32,128,512,8192,131072,524288]
def s31_QM : List Nat := [1,4,16,64,256,1024,2048,4096,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_4 : List (List Nat) := [[w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def stop_T : Nat := 4274903095734352
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,5,13),(4,3,19),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[0,2,3,4,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,8,[4,2,3,1,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4294967295,8,[4,2,3,1,0],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (12297829382473034410,8,[4,5,2,3,1],false) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1229782938247303441,7,[2,3,4,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (2459565876494606882,7,[2,3,4,5],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (71777214294589695,7,[4,1,0,5,2],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (2863311530,6,[4,2,3,1],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (16711935,6,[4,2,1,0],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (14355442858917939,6,[4,0,2,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (12297829379609722880,6,[4,2,3,1],false) := mkSlice (w := 33) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (6148914689804861440,6,[4,2,3,1],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (3689348813882916864,5,[2,3,4],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1229782937960972288,5,[2,3,4],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (2459565875921944576,5,[2,3,4],false) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (17361641481138401520,6,[5,1,0,4,3],true) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14757395258967641292,6,[4,0,2,3,5],false) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (18446462603027742720,6,[0,1,2,3,5],false) := mkSlice (w := 16) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4294901760,5,[2,3,0,1],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (71776119077928960,5,[0,1,5,2],false) := mkSlice (w := 16) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (3435973836,5,[4,2,3,0],false) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (14757170082422194176,5,[2,0,5,3],false) := mkSlice (w := 18) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (4919131752989213764,5,[4,2,3,5],false) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (57421771435671756,5,[4,0,5,2],false) := mkSlice (w := 2) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (12297641735351828480,5,[2,1,5,3],false) := mkSlice (w := 17) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (47851476196393130,5,[4,1,5,2],false) := mkSlice (w := 1) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (11141290,4,[4,1,2],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (4919056694140731392,4,[2,3,5],false) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (2459528347070365696,4,[2,3,5],false) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (47850746051952640,4,[1,5,2],false) := mkSlice (w := 17) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (2863267840,4,[2,3,1],false) := mkSlice (w := 17) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (16711680,4,[2,0,1],false) := mkSlice (w := 16) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (57420895262343168,4,[0,5,2],false) := mkSlice (w := 18) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (13369548,4,[4,2,0],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3435921408,4,[2,3,0],false) := mkSlice (w := 18) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (1229764173535182848,4,[2,3,5],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (19140590478557252,4,[4,2,5],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (9570295239278626,4,[4,2,5],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (4785147619639313,4,[4,2,5],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (18374966859414961920,5,[2,0,4,1,5],false) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,5,4,0],true) := mkSlice (w := 12) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (3472328296227680304,4,[5,4,0,3],true) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (11574427654092267680,4,[3,4,5,1],false) := mkSlice (w := 5) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (2314885530818453536,3,[3,4,5],false) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[0,2,3,4,5],false),(6148914691236517205,8,[4,2,3,1,5],false),(4294967295,8,[4,2,3,1,0],false),(12297829382473034410,8,[4,5,2,3,1],false),(1229782938247303441,7,[2,3,4,5],false),(2459565876494606882,7,[2,3,4,5],false),(71777214294589695,7,[4,1,0,5,2],false),(2863311530,6,[4,2,3,1],false),(16711935,6,[4,2,1,0],false),(14355442858917939,6,[4,0,2,5],false),(12297829379609722880,6,[4,2,3,1],false),(6148914689804861440,6,[4,2,3,1],false),(3689348813882916864,5,[2,3,4],false),(1229782937960972288,5,[2,3,4],false),(2459565875921944576,5,[2,3,4],false),(17361641481138401520,6,[5,1,0,4,3],true),(14757395258967641292,6,[4,0,2,3,5],false),(18446462603027742720,6,[0,1,2,3,5],false),(4294901760,5,[2,3,0,1],false),(71776119077928960,5,[0,1,5,2],false),(3435973836,5,[4,2,3,0],false),(14757170082422194176,5,[2,0,5,3],false),(4919131752989213764,5,[4,2,3,5],false),(57421771435671756,5,[4,0,5,2],false),(12297641735351828480,5,[2,1,5,3],false),(47851476196393130,5,[4,1,5,2],false),(11141290,4,[4,1,2],false),(4919056694140731392,4,[2,3,5],false),(2459528347070365696,4,[2,3,5],false),(47850746051952640,4,[1,5,2],false),(2863267840,4,[2,3,1],false),(16711680,4,[2,0,1],false),(57420895262343168,4,[0,5,2],false),(13369548,4,[4,2,0],false),(3435921408,4,[2,3,0],false),(1229764173535182848,4,[2,3,5],false),(19140590478557252,4,[4,2,5],false),(9570295239278626,4,[4,2,5],false),(4785147619639313,4,[4,2,5],false),(18374966859414961920,5,[2,0,4,1,5],false),(17294086455919964160,4,[1,5,4,0],true),(3472328296227680304,4,[5,4,0,3],true),(11574427654092267680,4,[3,4,5,1],false),(2314885530818453536,3,[3,4,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(0,[(0,1,2),(1,0,4)]),(3,[(0,2,3)]),(0,[(1,0,4),(2,1,2)]),(5,[(0,0,1),(0,0,2)]),(0,[(0,1,3),(1,0,4)]),(0,[(0,1,3),(1,0,4),(2,1,2)]),(0,[(3,1,3),(1,0,4)]),(0,[(3,1,3),(1,0,4),(2,1,2)]),(4,[(2,2,3),(0,0,1)]),(0,[(2,3,4),(1,0,4),(2,1,2)]),(0,[(1,1,2),(1,0,4)]),(3,[(1,2,3)]),(2,[(2,1,2)]),(3,[(2,2,3)]),(5,[(2,0,1)]),(39,[(1,1,4)]),(3,[(1,2,3),(2,2,3)]),(5,[(2,0,1),(1,0,1)]),(5,[(1,0,1),(0,4,2)]),(20,[(1,1,2),(0,4,0)]),(32,[(1,0,1)]),(5,[(1,0,1)]),(5,[(0,0,2),(1,0,1)]),(0,[(1,1,2)]),(0,[(2,1,2),(1,5,2)]),(1,[(1,1,2)]),(28,[(1,0,1)]),(2,[(1,0,2)]),(2,[(0,0,1),(1,5,2)]),(2,[(2,0,1),(1,5,2)]),(5,[(2,2,3),(1,0,1)]),(5,[(3,1,2),(0,4,0)]),(5,[(2,0,1),(3,4,2)]),(12,[(2,0,1),(3,3,2)]),(2,[(0,0,1)]),(3,[(0,0,2)]),(5,[(0,0,2)]),(2,[(2,1,2),(0,0,1)]),(3,[(2,2,3),(0,0,2)]),(5,[(2,0,1),(0,0,2)]),(0,[(2,1,2)]),(1,[(2,1,2)]),(28,[(2,0,1)]),(10,[(2,1,2)]),(34,[(2,0,1)]),(4,[(2,0,1)]),(7,[(2,1,2)]),(11,[(2,1,2)]),(13,[(2,0,1)]),(0,[(3,2,3),(0,5,1)]),(0,[(0,1,3),(2,5,2)]),(0,[(2,1,2),(0,5,3)]),(15,[(3,0,2)]),(2,[(2,1,2),(2,0,1)]),(3,[(2,0,2),(2,2,3)]),(3,[(0,0,2),(1,5,3)]),(5,[(0,0,2),(1,4,1)]),(1,[(0,0,1)]),(2,[(2,0,1),(3,5,0)]),(3,[(2,0,2),(3,5,0)]),(10,[(0,0,1)]),(11,[(0,0,1)]),(13,[(0,0,2)]),(9,[(0,0,2),(1,1,3)]),(2,[(2,0,1)]),(3,[(2,0,2)]),(5,[(3,0,2)]),(0,[(0,1,3)]),(0,[(3,1,3),(3,5,3)]),(0,[(2,1,3),(3,5,1)]),(5,[(3,0,2),(1,4,1)]),(1,[(0,1,2),(0,0,1)]),(4,[(0,0,1),(0,0,2)]),(1,[(2,0,1),(0,1,2)]),(4,[(3,0,2),(0,0,1)]),(0,[(2,0,4),(1,1,2)]),(39,[(2,1,4)]),(1,[(2,0,2),(2,5,1)]),(1,[(1,1,2),(3,5,0)]),(4,[(3,1,2),(2,4,0)]),(4,[(1,0,1),(3,4,2)]),(20,[(1,1,2),(3,4,0)]),(33,[(2,0,1)]),(1,[(0,0,1),(1,1,2)]),(4,[(0,0,2),(1,0,1)]),(1,[(0,0,1),(1,5,2)]),(4,[(0,0,2),(1,4,1)]),(7,[(0,0,1),(1,4,2)]),(20,[(0,0,1),(1,4,2)]),(4,[(3,0,2),(1,0,1)]),(1,[(1,1,2),(0,5,0)]),(4,[(1,0,1),(0,4,2)]),(1,[(2,0,2),(0,5,1)]),(1,[(2,1,2),(3,5,0)]),(1,[(2,1,2),(0,0,1)]),(4,[(2,0,1),(0,0,2)]),(1,[(2,1,2),(2,0,1)]),(4,[(2,0,1),(3,0,2)]),(1,[(1,1,2),(2,5,2)]),(27,[(2,0,1)]),(7,[(2,1,2),(0,4,0)]),(1,[(2,0,1),(3,5,0)]),(26,[(0,0,2)]),(36,[(0,0,1)]),(9,[(2,1,3),(0,0,2)]),(0,[(2,0,4),(3,1,3)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(7,[(2,0,1),(1,4,2)]),(1,[(2,0,1),(1,5,2)]),(4,[(3,0,2),(1,4,1)]),(26,[(2,0,2)]),(1,[(0,1,2)]),(0,[(1,1,2),(0,1,3)]),(15,[(3,3,4)]),(0,[(1,2,3),(0,5,1)]),(0,[(0,1,2)]),(0,[(1,1,2),(0,5,3)]),(0,[(2,1,2),(3,5,3)]),(0,[(0,1,2),(0,1,3)]),(0,[(2,1,2),(0,1,3)]),(0,[(3,2,3),(0,1,3)]),(0,[(3,2,3),(0,1,3),(2,1,2)]),(0,[(3,1,3)]),(0,[(3,1,3),(2,1,2)]),(0,[(1,2,3)]),(0,[(1,2,3),(2,1,2)]),(0,[(3,2,3)]),(0,[(3,2,3),(2,1,2)]),(0,[(2,2,3),(3,5,1)]),(10,[(0,1,2)]),(10,[(0,1,2),(0,0,1)]),(2,[(0,0,1),(2,0,1),(2,1,2)]),(0,[(2,1,3)]),(0,[(2,1,3),(2,1,2)]),(0,[(3,1,3),(0,1,2)]),(0,[(2,1,4),(0,1,2)]),(0,[(2,1,2),(1,5,3)]),(10,[(2,1,2),(1,1,2)]),(10,[(2,1,2),(0,0,1)]),(9,[(0,0,2)]),(9,[(2,0,2)]),(39,[(0,2,4)]),(27,[(1,0,1)]),(0,[(0,1,3),(1,5,2)]),(10,[(0,0,1),(1,4,2)]),(10,[(1,1,2)]),(13,[(1,0,1)]),(0,[(0,1,3),(1,2,3)]),(10,[(0,0,1),(1,0,2)]),(0,[(0,1,3),(1,1,2),(1,2,3)]),(10,[(0,0,1),(1,1,2)]),(0,[(1,2,3),(1,1,2)]),(13,[(0,0,2),(1,0,1)]),(0,[(3,1,3),(1,1,2)]),(10,[(2,0,1)]),(13,[(1,0,1),(0,3,2)]),(10,[(1,0,2)]),(13,[(1,1,2)]),(10,[(1,1,2),(3,0,2)]),(10,[(1,1,2),(1,0,2)]),(13,[(1,1,2),(1,0,1)]),(13,[(3,1,2),(2,3,0)]),(10,[(1,0,2),(0,4,1)]),(0,[(2,2,3)]),(0,[(3,2,3),(2,5,1)]),(0,[(1,1,2),(3,5,3)]),(0,[(1,1,3),(2,5,2)]),(0,[(3,1,3),(1,5,2)]),(39,[(0,1,3),(1,5,4)]),(39,[(3,2,4)]),(10,[(2,1,2),(3,4,0)]),(10,[(2,1,2),(0,4,0)]),(10,[(2,0,1),(1,4,2)]),(36,[(2,0,1)]),(2,[(2,1,2),(0,5,0)]),(2,[(2,1,2),(3,5,0)]),(4,[(2,0,1),(3,4,2)]),(10,[(2,1,2),(2,0,2)]),(10,[(2,0,1),(0,0,1)]),(1,[(2,0,2),(0,0,1),(2,1,2)]),(13,[(2,0,1),(0,0,2)]),(10,[(2,1,2),(2,0,1)]),(10,[(2,1,2),(0,0,2)]),(1,[(2,0,2),(2,1,2)]),(10,[(2,1,2),(1,4,0)]),(13,[(2,0,1),(2,3,2)]),(0,[(2,1,2),(2,5,3)]),(1,[(2,1,2),(0,0,1),(2,0,1)]),(13,[(2,0,1),(3,3,2)]),(10,[(3,0,1),(2,1,2)]),(0,[(2,1,2),(1,1,3)]),(13,[(2,0,1),(3,0,2)]),(13,[(3,0,2)]),(0,[(3,1,3),(0,1,3),(2,1,2)]),(10,[(3,0,2),(3,4,1)]),(11,[(3,0,2),(3,4,1)]),(13,[(2,1,2),(3,3,0)]),(1,[(3,0,1),(2,1,2)]),(0,[(2,1,2),(3,1,3),(2,1,3)]),(0,[(2,1,3),(3,1,3)]),(13,[(0,0,2),(1,3,1)]),(10,[(2,0,1),(3,0,2)]),(1,[(0,0,1),(3,5,2)]),(10,[(0,0,1),(3,4,2)]),(9,[(0,0,2),(1,4,3)]),(9,[(2,2,3),(0,4,0)]),(0,[(0,1,3),(3,5,2)]),(9,[(2,0,3)]),(10,[(0,0,1),(3,0,2)]),(10,[(2,0,2),(0,0,1)]),(0,[(1,1,3)]),(1,[(2,0,2),(0,0,1)]),(0,[(1,1,3),(0,5,4)]),(10,[(3,0,1)]),(10,[(1,0,1)]),(13,[(3,0,2),(1,3,1)]),(1,[(0,0,1),(2,5,2)]),(1,[(2,1,2),(0,5,0)]),(3,[(2,2,3),(0,5,0)]),(5,[(2,0,1),(0,4,2)]),(10,[(3,0,2)]),(10,[(0,0,2)]),(13,[(0,1,2)]),(10,[(2,0,2)]),(10,[(2,0,2),(3,0,2)]),(28,[(3,1,2)]),(0,[(1,2,3),(2,5,1)]),(20,[(0,1,3)]),(28,[(0,0,2)]),(20,[(0,0,3),(0,1,3)]),(12,[(1,0,2),(2,1,2)]),(28,[(3,0,2)]),(20,[(3,1,3)]),(28,[(1,0,2)]),(12,[(2,0,2),(1,1,2)]),(28,[(2,0,2)]),(28,[(2,0,2),(3,0,2)]),(12,[(3,0,2),(2,1,2)]),(1,[(3,0,2),(3,5,1)]),(1,[(3,0,2)]),(1,[(2,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,6,13,14,19,20,21,22,29,30,44,45,48,49,50,51],[0,3,5,15,16,17,18,23,31,36,46,52,53,54,60,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,64,8192,16384,524288,1048576,2097152,4194304,536870912,1073741824,17592186044416,35184372088832,281474976710656,562949953421312,1125899906842624,2251799813685248]
def stop_QM : List Nat := [1,8,32,32768,65536,131072,262144,8388608,2147483648,68719476736,70368744177664,4503599627370496,9007199254740992,18014398509481984,1152921504606846976,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 286 286 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[19,8,31,18,15,17,29,6,9,21,32,24,40,10,39,27],[23,2,25,33,20,13,28,16,36,26,30,87,34,72,42,1],[3,22,0,41,81,158,7,88,104,189,11,96,49,78,56,64],[70,57,37,73,43,4,202,92,138,129,76,100,215,143,183,85],[97,86,137,46,99,38,77,114,190,108,201,140,219,339,245,217],[199,188,82,126,51,53,162,131,106,48,164,168,12,187,220,182],[55,95,184,226,207,212,84,47,102,101,79,62,248,193,134,176],[501,174,93,196,67,287,293,295,377,109,229,289,294,311,401,502],[578,50,286,298,430,612,192,153,288,290,309,83,120,350,487,492],[526,191,45,68,111,167,292,320,376,447,60,98,912,239,69,291],[296,304,310,322,323,59,349,491,503,263,58,35,194,200,297,299],[303,312,321,327,335,186,359,402,419,435,436,441,480,488,500,508],[130,152,172,161,169,301,305,306,307,314,319,351,380,398,418,448],[497,529,569,231,94,300,302,308,313,316,318,324,326,328,333,336],[337,338,340,342,361,362,374,384,403,407,428,429,432,438,443,444],[458,461,464,466,482,485,505,519,531,580,584,640,166,726,727,736],[769,911,265,159,157,5,317,331,341,363,365]]
def stop_d_3 : List (List Nat) := [[w226,w227,w53,w228],[w226,w2,w229,w228],[w226,w229,w53,w228],[w226,w2,w230,w231],[w232,w2,w230,w233],[w226,w2,w234,w231],[w226,w227,w228,w235],[w236,w226,w227,w228],[w236,w237,w226,w231]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 5 [10456781167911615325]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 9 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w47,w238,w2,w239,w240],[w241,w47,w97,w242,w243],[w47,w244,w2,w239,w240],[w47,w245,w239,w242,w243],[w97,w2,w246,w242,w243],[w210,w2,w246,w242,w243],[w245,w2,w208,w242,w243],[w241,w2,w208,w242,w243],[w47,w4,w239,w53,w247],[w226,w227,w53,w88,w231],[w248,w226,w53,w88,w231],[w226,w2,w229,w88,w231],[w249,w226,w2,w88,w231],[w226,w2,w53,w228,w231],[w226,w229,w53,w88,w231],[w226,w53,w228,w231],[w47,w226,w2,w239,w231],[w4,w2,w239,w208,w247],[w250,w226,w2,w88,w231],[w226,w2,w251,w88,w231],[w47,w226,w2,w228,w231],[w47,w232,w2,w239,w233],[w250,w232,w2,w88,w233],[w232,w2,w252,w88,w233]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 9) (nx := stop_x_3) (decHints stop_P 60 [6740566260902310155,13527049495270250319,15338627972516783096,18284860180558230709,15408183558082903459,13898061127408018645,13022638623712928989,13021267782630945977,79279289]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w47,w232,w2,w228,w233],[w47,w97,w4,w239,w247],[w47,w4,w245,w239,w247],[w210,w47,w4,w239,w247],[w4,w245,w2,w208,w247],[w226,w2,w253,w88,w231],[w254,w226,w227,w2,w88],[w226,w227,w2,w25,w228],[w226,w2,w255,w88,w231],[w226,w2,w256,w88,w231],[w226,w257,w2,w88,w231],[w258,w226,w2,w228,w231],[w248,w226,w227,w2,w88],[w226,w227,w2,w228],[w226,w259,w2,w228,w231],[w226,w2,w228,w235,w231],[w236,w226,w2,w228,w231],[w237,w226,w2,w228,w231]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 9) (nx := stop_x_3) (decHints stop_P 75 [5569630358908849995,13527041636220407566,13022641347767285944,3439513762993208249,16122213627933807825,16121498111577928209,15137125825697935889,13527475956464532443,4692171445849103860,6872807473249718751,2160554348910466235,13527475265031233393,4692181341453753844,335]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 42 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w47,w4,w239,w167,w240,w243],[w260,w47,w4,w239,w53,w243],[w261,w4,w245,w53,w240,w243],[w238,w2,w53,w88,w240],[w262,w4,w2,w167,w240,w243],[w238,w53,w88,w240],[w262,w4,w167,w53,w240,w243],[w47,w226,w2,w239,w240,w243],[w47,w4,w263,w239,w240,w243],[w47,w4,w245,w239,w240,w243],[w260,w4,w2,w239,w208,w243],[w47,w238,w2,w88,w240],[w47,w4,w2,w264,w240,w243],[w241,w47,w97,w4,w265,w243],[w47,w266,w4,w245,w240,w243],[w47,w232,w2,w239,w240,w243],[w47,w244,w2,w88,w240],[w260,w47,w97,w4,w239,w243],[w47,w4,w245,w239,w265,w243],[w260,w47,w4,w245,w239,w243],[w4,w245,w267,w239,w240,w243],[w47,w4,w245,w239,w243,w268],[w47,w269,w4,w245,w239,w243],[w270,w47,w4,w245,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 86 [13102620265025758678,11196142969886031464,12818966775858957195,2200886244470544568,13118810873782023142,10059747781897821803,4197098016719477643,16625989059310507251,13310592893601243313,15087145823136080121,4]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w270,w47,w4,w245,w239,w243],[w260,w47,w97,w4,w245,w243],[w260,w210,w47,w4,w239,w243],[w261,w4,w2,w246,w240,w243],[w97,w4,w2,w246,w265,w243],[w271,w4,w2,w246,w240,w243],[w272,w4,w245,w2,w240,w243],[w4,w245,w2,w246,w273,w240],[w210,w4,w2,w246,w265,w243],[w4,w245,w2,w208,w265,w243],[w260,w4,w245,w2,w208,w243],[w272,w271,w4,w2,w240,w243],[w241,w4,w2,w208,w265,w243],[w270,w47,w4,w239,w167,w240],[w270,w261,w4,w245,w53,w240],[w270,w262,w4,w2,w167,w240],[w270,w262,w4,w167,w53,w240],[w270,w47,w226,w2,w239,w240],[w270,w47,w4,w263,w239,w240],[w270,w47,w4,w2,w264,w240],[w270,w47,w266,w4,w245,w240],[w270,w47,w232,w2,w239,w240],[w270,w4,w245,w267,w239,w240],[w270,w261,w4,w2,w246,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 16 [1972373164563306083,4533731091]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w270,w271,w4,w2,w246,w240],[w270,w272,w4,w245,w2,w240],[w270,w272,w271,w4,w2,w240],[w274,w3,w4,w275,w245,w240],[w274,w3,w4,w275,w167,w240],[w47,w3,w4,w245,w239,w240],[w3,w4,w2,w276,w277,w240],[w47,w3,w4,w239,w278,w240],[w47,w3,w4,w167,w279,w240],[w47,w3,w4,w239,w280,w240],[w47,w3,w4,w239,w53,w281],[w47,w3,w4,w239,w282,w240],[w47,w283,w4,w239,w53,w240],[w3,w4,w239,w167,w284,w240],[w47,w3,w4,w239,w285,w240],[w47,w3,w4,w167,w286,w240],[w3,w4,w246,w53,w279,w240],[w287,w3,w4,w246,w53,w240],[w261,w3,w4,w53,w240,w288],[w3,w4,w245,w53,w289,w240],[w290,w261,w3,w4,w53,w240],[w261,w226,w3,w245,w53,w240],[w261,w226,w3,w53,w240],[w261,w3,w291,w245,w53,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 11 [679916698823168]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w226,w3,w2,w53,w279,w240],[w3,w4,w263,w53,w279,w240],[w226,w3,w53,w279,w240],[w262,w226,w3,w2,w167,w240],[w262,w226,w3,w2,w240],[w226,w2,w53,w88,w231],[w226,w3,w2,w53,w286,w240],[w3,w4,w263,w53,w286,w240],[w262,w3,w291,w2,w167,w240],[w262,w3,w4,w2,w240,w292],[w293,w262,w3,w4,w2,w240],[w3,w4,w2,w167,w294,w240],[w295,w3,w4,w2,w246,w240],[w226,w53,w88,w231],[w226,w3,w53,w286,w240],[w262,w3,w4,w53,w240,w292],[w293,w262,w3,w4,w53,w240],[w3,w4,w167,w53,w294,w240],[w47,w3,w4,w246,w279,w240],[w241,w3,w4,w267,w239,w240],[w47,w3,w4,w245,w264,w240],[w3,w4,w245,w2,w264,w240],[w296,w3,w4,w245,w239,w240],[w274,w3,w4,w245,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 69 [16767581323782125599,13383494920702383571,13309782561583248859,1008173958898509016,4032081438996525020,16767267859181059517,15408477563545761234,15856608867869389284,16077373107816747231,124394450845040]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w47,w3,w103,w245,w239,w240],[w47,w3,w4,w245,w297,w240],[w47,w3,w4,w275,w245,w240],[w47,w3,w4,w245,w239,w298],[w47,w299,w4,w245,w239,w240],[w47,w121,w4,w245,w239,w240],[w47,w3,w77,w245,w239,w240],[w47,w3,w4,w245,w300,w239],[w3,w4,w245,w239,w284,w240],[w3,w4,w267,w239,w246,w240],[w47,w3,w4,w301,w239,w240],[w47,w3,w302,w245,w239,w240],[w47,w3,w4,w303,w239,w240],[w47,w304,w3,w4,w245,w240],[w3,w4,w305,w245,w239,w240],[w47,w3,w4,w306,w239,w240],[w47,w307,w3,w4,w245,w240],[w47,w308,w4,w245,w239,w240],[w47,w3,w4,w309,w239,w240],[w3,w4,w245,w267,w239,w240],[w47,w4,w245,w239,w310,w240],[w311,w47,w4,w245,w239,w240],[w47,w3,w4,w239,w312,w240],[w313,w47,w3,w4,w245,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 2 [119]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w47,w3,w4,w314,w239,w240],[w47,w3,w4,w245,w315,w240],[w47,w316,w4,w245,w239,w240],[w47,w317,w4,w245,w239,w240],[w47,w3,w318,w245,w239,w240],[w47,w3,w319,w245,w239,w240],[w47,w3,w4,w320,w239,w240],[w47,w3,w4,w245,w321,w240],[w322,w47,w3,w4,w239,w240],[w47,w226,w323,w2,w239,w240],[w47,w226,w324,w2,w239,w240],[w47,w3,w4,w325,w239,w240],[w47,w3,w4,w326,w239,w240],[w327,w3,w4,w245,w208,w240],[w226,w3,w245,w2,w239,w240],[w3,w328,w4,w245,w239,w240],[w3,w4,w329,w239,w208,w240],[w3,w4,w2,w239,w208,w281],[w283,w4,w2,w239,w208,w240],[w330,w3,w4,w2,w208,w240],[w331,w3,w2,w239,w240],[w332,w3,w4,w2,w239,w240],[w47,w333,w3,w4,w277,w240],[w47,w97,w3,w4,w314,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 10 [2171274158925281705]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w47,w97,w3,w4,w334,w240],[w335,w3,w4,w245,w246,w240],[w47,w287,w3,w4,w246,w240],[w47,w336,w3,w4,w314,w240],[w47,w337,w3,w4,w245,w240],[w47,w97,w3,w4,w326,w240],[w47,w97,w3,w4,w338,w240],[w47,w226,w3,w2,w279,w240],[w47,w3,w4,w263,w279,w240],[w47,w226,w2,w88,w231],[w47,w3,w4,w326,w339,w240],[w47,w340,w3,w4,w326,w240],[w47,w3,w4,w334,w315,w240],[w47,w336,w3,w4,w334,w240],[w47,w3,w4,w267,w264,w240],[w241,w97,w3,w4,w341,w240],[w241,w47,w97,w3,w242,w240],[w47,w330,w97,w3,w4,w240],[w266,w3,w4,w245,w239,w240],[w47,w3,w4,w245,w342,w240],[w47,w3,w4,w245,w343,w240],[w47,w3,w232,w245,w239,w240],[w47,w344,w232,w2,w239,w240],[w47,w345,w232,w2,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 37 [11212709335687821744,15825383332185475979,6987541047903348468,17387774695495666509,10827505612195]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w3,w232,w245,w2,w239,w240],[w3,w232,w245,w239,w240],[w3,w232,w2,w346,w240],[w47,w232,w2,w88,w233],[w47,w3,w232,w2,w279,w240],[w47,w3,w347,w245,w239,w240],[w3,w4,w245,w239,w264,w240],[w348,w3,w4,w245,w239,w349],[w47,w271,w3,w4,w239,w240],[w47,w3,w4,w245,w239,w350],[w47,w351,w3,w4,w239,w240],[w47,w97,w3,w4,w239,w281],[w47,w3,w4,w352,w239,w240],[w47,w97,w283,w4,w239,w240],[w47,w3,w4,w353,w239,w240],[w3,w21,w354,w245,w239,w240],[w47,w3,w355,w245,w239,w240],[w47,w356,w3,w4,w245,w240],[w47,w3,w4,w357,w239,w240],[w47,w358,w3,w4,w245,w240],[w47,w9,w4,w245,w239,w240],[w47,w4,w245,w359,w239,w240],[w47,w360,w4,w245,w239,w240],[w361,w3,w4,w245,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 45 [13524921888942482891,5587713400658520504,16125689173201800013,10043307885650114272,5786411906819378571,43570013776]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w47,w362,w4,w245,w239,w240],[w47,w363,w4,w245,w239,w240],[w47,w3,w364,w245,w239,w240],[w47,w3,w365,w245,w239,w240],[w47,w3,w4,w245,w366,w240],[w47,w3,w4,w245,w239,w281],[w47,w3,w4,w245,w239,w367],[w47,w3,w368,w245,w239,w240],[w47,w369,w3,w245,w239,w240],[w370,w3,w4,w245,w239,w240],[w371,w3,w4,w245,w239,w240],[w47,w372,w4,w245,w239,w240],[w47,w283,w4,w245,w239,w240],[w3,w4,w245,w239,w341,w240],[w373,w3,w4,w245,w239,w240],[w47,w4,w245,w239,w374,w240],[w375,w47,w4,w245,w239,w240],[w47,w3,w245,w239,w242,w240],[w376,w47,w3,w245,w239,w240],[w47,w377,w4,w245,w239,w240],[w47,w378,w4,w245,w239,w240],[w47,w3,w379,w245,w239,w240],[w47,w3,w380,w245,w239,w240],[w47,w3,w4,w381,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 7 [1412805322865312]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w382,w383,w4,w245,w239,w240],[w47,w3,w4,w384,w239,w240],[w385,w3,w354,w245,w239,w240],[w3,w386,w354,w245,w239,w240],[w387,w3,w354,w245,w239,w240],[w3,w4,w245,w388,w239,w240],[w3,w4,w267,w239,w240,w288],[w290,w3,w4,w267,w239,w240],[w47,w389,w4,w245,w239,w240],[w47,w390,w4,w245,w239,w240],[w47,w3,w391,w245,w239,w240],[w47,w3,w392,w245,w239,w240],[w47,w3,w4,w393,w239,w240],[w47,w4,w245,w239,w394,w240],[w395,w47,w4,w245,w239,w240],[w396,w3,w4,w245,w239,w240],[w397,w3,w4,w245,w239,w240],[w47,w3,w4,w245,w239,w398],[w47,w399,w3,w4,w245,w239],[w400,w3,w4,w245,w239,w240],[w401,w3,w4,w245,w239,w240],[w47,w3,w402,w245,w239,w240],[w47,w403,w3,w245,w239,w240],[w47,w3,w404,w245,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 6 [552700570]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w47,w405,w3,w245,w239,w240],[w3,w406,w4,w245,w239,w240],[w407,w3,w4,w245,w239,w240],[w47,w3,w408,w245,w239,w240],[w47,w409,w3,w245,w239,w240],[w3,w410,w4,w245,w239,w240],[w196,w3,w4,w245,w239,w240],[w47,w411,w4,w245,w239,w240],[w47,w412,w4,w245,w239,w240],[w387,w47,w413,w3,w245,w240],[w47,w414,w4,w245,w239,w240],[w47,w415,w4,w245,w239,w240],[w3,w4,w416,w245,w239,w240],[w417,w3,w4,w245,w239,w240],[w47,w4,w418,w245,w239,w240],[w47,w419,w4,w245,w239,w240],[w47,w3,w4,w420,w239,w240],[w47,w421,w3,w4,w239,w240],[w47,w422,w4,w245,w239,w240],[w47,w423,w4,w245,w239,w240],[w3,w4,w245,w424,w239,w240],[w47,w4,w245,w425,w239,w240],[w47,w426,w4,w245,w239,w240],[w47,w3,w245,w427,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 4 [202370193612714]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w47,w428,w3,w245,w239,w240],[w429,w3,w4,w245,w239,w240],[w47,w430,w4,w245,w239,w240],[w47,w431,w4,w245,w239,w240],[w47,w4,w245,w239,w432,w240],[w433,w47,w4,w245,w239,w240],[w47,w3,w245,w239,w434,w240],[w435,w47,w3,w245,w239,w240],[w47,w436,w4,w245,w239,w240],[w47,w437,w4,w245,w239,w240],[w3,w438,w2,w239,w240],[w3,w4,w2,w239,w439,w240],[w47,w97,w3,w4,w440,w240],[w47,w97,w3,w4,w441,w277],[w97,w3,w4,w277,w341,w240],[w47,w97,w3,w4,w442,w277],[w47,w97,w443,w3,w4,w240],[w3,w4,w245,w267,w346,w240],[w373,w3,w4,w245,w346,w240],[w47,w327,w271,w3,w4,w240],[w444,w47,w3,w4,w239,w240],[w210,w47,w3,w4,w239,w281],[w47,w3,w4,w239,w445,w240],[w210,w47,w283,w4,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 12 [781927203385844394]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w47,w3,w4,w239,w446,w240],[w327,w261,w3,w4,w245,w240],[w447,w261,w3,w4,w246,w240],[w261,w3,w4,w267,w246,w240],[w448,w261,w3,w4,w2,w240],[w97,w3,w2,w427,w246,w240],[w449,w97,w3,w4,w246,w240],[w450,w97,w3,w4,w2,w240],[w97,w3,w4,w451,w246,w240],[w447,w97,w452,w3,w4,w246],[w447,w97,w3,w4,w246,w265],[w97,w3,w2,w246,w242,w240],[w452,w3,w4,w2,w246,w279],[w449,w3,w4,w246,w279,w240],[w210,w3,w232,w245,w240],[w210,w3,w4,w451,w246,w240],[w447,w210,w452,w3,w4,w246],[w3,w4,w2,w453,w246,w240],[w210,w3,w2,w427,w246,w240],[w449,w210,w3,w4,w246,w240],[w210,w450,w3,w4,w2,w240],[w452,w3,w4,w2,w246,w286],[w287,w3,w4,w2,w246,w265],[w447,w210,w3,w4,w246,w265]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 11 [4972154804564449]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w210,w3,w2,w246,w242,w240],[w454,w210,w3,w4,w2,w240],[w449,w3,w4,w246,w286,w240],[w447,w455,w97,w3,w4,w288],[w3,w4,w245,w2,w208,w281],[w3,w4,w245,w2,w208,w367],[w283,w4,w245,w2,w208,w240],[w375,w4,w245,w2,w208,w240],[w3,w245,w2,w208,w242,w240],[w449,w3,w4,w245,w208,w240],[w378,w4,w245,w2,w208,w240],[w456,w4,w245,w2,w208,w240],[w311,w4,w245,w2,w208,w240],[w3,w4,w314,w2,w208,w240],[w3,w4,w334,w2,w208,w240],[w3,w408,w245,w2,w208,w240],[w457,w3,w4,w245,w208,w240],[w412,w4,w245,w2,w208,w240],[w458,w4,w245,w2,w208,w240],[w423,w4,w245,w2,w208,w240],[w3,w459,w4,w245,w208,w240],[w426,w4,w245,w2,w208,w240],[w3,w245,w2,w427,w208,w240],[w460,w3,w4,w245,w2,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 12 [11652494139015120625,25]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w431,w4,w245,w2,w208,w240],[w461,w4,w245,w2,w208,w240],[w447,w261,w3,w4,w25,w288],[w290,w261,w3,w4,w2,w288],[w261,w3,w4,w2,w462,w288],[w447,w261,w3,w4,w2,w288],[w449,w3,w4,w245,w463,w240],[w261,w3,w4,w245,w464,w240],[w261,w3,w4,w314,w2,w240],[w465,w3,w4,w314,w2,w240],[w460,w3,w4,w334,w2,w240],[w466,w3,w4,w2,w208,w240],[w3,w4,w338,w2,w208,w240],[w3,w4,w2,w442,w208,w277],[w3,w4,w326,w2,w208,w240],[w241,w3,w2,w208,w242,w240],[w467,w241,w3,w4,w2,w240],[w3,w4,w441,w2,w208,w277],[w468,w226,w3,w2,w279,w240],[w226,w227,w2,w25,w88,w231],[w248,w226,w2,w25,w88,w231],[w254,w226,w2,w88,w231],[w226,w2,w25,w228,w231],[w226,w227,w2,w88,w231]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 108 [16107989364582858515,16860311795471416113,13281108672802175951,13480111219808342776,17939648292966182843,10037761931278153807,18147457785447702286,3408023475137134057,16481962076953842417,18054734402597665713,15840527526491147720,5425638317683996660,18138735380408688539,1233405832528072989,1233407868079824829,2215074961681238859,15841816022079109231,11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w248,w226,w2,w88,w231],[w226,w2,w228,w231]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 42) (nx := stop_x_4) (decHints stop_P 44 [5845092786525822875,13021052075293645723,5845104798394818036,13672155640801530335,13023199442812786799,16071935003887713204,13661383426938959169,936734]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ stop_d_5_7))) ++ (((stop_d_5_8 ++ stop_d_5_9) ++ (stop_d_5_10 ++ stop_d_5_11)) ++ ((stop_d_5_12 ++ stop_d_5_13) ++ (stop_d_5_14 ++ stop_d_5_15))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 stop_l_5_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_8 stop_l_5_9) (LevelN_append stop_l_5_10 stop_l_5_11)) (LevelN_append (LevelN_append stop_l_5_12 stop_l_5_13) (LevelN_append stop_l_5_14 stop_l_5_15))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 362 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w4,w2,w276,w88,w240,w243],[w47,w4,w245,w53,w88,w240,w243],[w47,w4,w2,w167,w88,w240,w243],[w260,w47,w4,w2,w53,w88,w243],[w47,w4,w239,w53,w88,w240,w243],[w47,w4,w167,w53,w88,w240,w243],[w47,w4,w167,w88,w240,w243],[w210,w47,w4,w88,w240,w243],[w260,w47,w4,w53,w88,w243],[w4,w2,w246,w53,w88,w240,w243],[w4,w245,w2,w53,w469,w240,w243],[w4,w245,w246,w53,w88,w240,w243],[w4,w246,w53,w88,w240,w243],[w4,w245,w53,w469,w240,w243],[w4,w208,w53,w88,w240,w243],[w226,w2,w53,w88,w240,w243],[w4,w263,w2,w53,w88,w240,w243],[w4,w263,w53,w88,w240,w243],[w4,w2,w167,w53,w469,w240,w243],[w4,w2,w167,w469,w240,w243],[w4,w2,w167,w246,w88,w240,w243],[w226,w53,w88,w240,w243],[w4,w167,w53,w469,w240,w243],[w4,w167,w246,w53,w88,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 266 [4328353046814170011,7139267955874750742,4572550097760500758,17513935111282517530,4333825475980910945,16617611251830628582,10019988147983210960,11813476260599522833,8037671218924894182,2458509176094381274,16583615473148896230,10055238613091144945,7189541475853130198,13518604981389451822,16302573595303241906,795838757750386273,15327078535230005990,12732277812993582628,15448671302921100896,16578152990576436772,16293568153987966499,2189997814294390961,5577298619321442786,1595371655509515874,230]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w47,w4,w2,w246,w88,w240,w243],[w241,w4,w2,w25,w239,w240,w243],[w241,w4,w2,w246,w88,w240,w243],[w47,w4,w245,w25,w239,w240,w243],[w47,w4,w2,w208,w88,w240,w243],[w47,w4,w2,w239,w469,w240,w243],[w47,w134,w4,w2,w239,w240,w243],[w260,w47,w4,w2,w25,w239,w243],[w4,w245,w2,w25,w239,w240,w243],[w4,w2,w239,w208,w88,w240,w243],[w260,w4,w2,w25,w239,w243],[w47,w97,w4,w245,w25,w240,w243],[w47,w4,w245,w2,w469,w240,w243],[w47,w134,w4,w245,w2,w240,w243],[w47,w4,w245,w246,w88,w240,w243],[w47,w4,w246,w88,w240,w243],[w241,w47,w4,w245,w88,w240,w243],[w47,w134,w4,w245,w240,w243],[w47,w97,w4,w208,w88,w240,w243],[w47,w226,w2,w88,w240,w243],[w47,w4,w263,w2,w88,w240,w243],[w47,w4,w263,w88,w240,w243],[w47,w333,w4,w88,w240,w243],[w241,w47,w4,w2,w239,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 181 [13954109627971298499,16243093063830812179,8003965535008323120,5577263297476054309,8011458500086140749,1386155666678296165,7357315318776129084,16583615444992069217,5421264567914280485,15616426580791996747,13527576426179858724,3612849244646532763,9180788401180291254,3680765476685880931,2652814459630728033,14295327592870716902,100805314090751587]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w241,w47,w4,w2,w470,w240,w243],[w241,w47,w97,w4,w88,w240,w243],[w260,w241,w47,w4,w2,w88,w243],[w47,w4,w245,w2,w470,w240,w243],[w47,w4,w245,w470,w240,w243],[w260,w47,w4,w2,w470,w243],[w47,w232,w2,w88,w240,w243],[w471,w47,w4,w2,w239,w240,w243],[w47,w97,w4,w239,w88,w240,w243],[w47,w4,w245,w2,w239,w240,w243],[w47,w4,w245,w239,w88,w240,w243],[w47,w4,w245,w239,w240,w243],[w472,w47,w4,w2,w239,w240,w243],[w260,w47,w4,w2,w239,w88,w243],[w260,w47,w4,w2,w239,w243],[w47,w97,w4,w245,w88,w240,w243],[w47,w97,w4,w245,w240,w243],[w260,w47,w4,w245,w2,w88,w243],[w47,w4,w245,w267,w88,w240,w243],[w260,w47,w4,w245,w88,w243],[w47,w4,w2,w276,w88,w240,w243],[w47,w473,w2,w88,w240,w243],[w47,w4,w2,w88,w273,w240],[w472,w47,w97,w4,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 229 [12751437116642709347,12245935464085929014,1036475677557530854,13144616871314279355,16626053542533030064,12733420124129660465,7088221195928243040,1397154889940138639,7018356700953967679,1039363723786516079,17829738777632439695,9203376413791162307,2211532515568579109,12751237978501624294,13142153815860144911,15259253172529738932,14479938539882746816,5425445991461630918,17753466323555397937,7149017704841668132,3919456270098533158,6801493843546803811,3014232739673881698,98]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w260,w47,w97,w4,w2,w88,w243],[w260,w47,w97,w4,w88,w243],[w210,w47,w4,w239,w88,w240,w243],[w47,w134,w4,w239,w240,w243],[w260,w47,w4,w25,w239,w243],[w4,w245,w2,w246,w469,w240,w243],[w134,w4,w245,w2,w246,w240,w243],[w97,w4,w245,w2,w246,w240,w243],[w97,w4,w2,w246,w88,w240,w243],[w4,w245,w2,w246,w474,w240,w243],[w210,w4,w245,w2,w246,w240,w243],[w260,w4,w245,w2,w246,w88,w243],[w4,w263,w2,w246,w88,w240,w243],[w210,w4,w2,w246,w88,w240,w243],[w260,w4,w2,w246,w88,w243],[w241,w4,w245,w2,w469,w240,w243],[w455,w97,w4,w245,w2,w240,w243],[w4,w245,w2,w208,w88,w240,w243],[w260,w97,w4,w245,w2,w25,w243],[w4,w245,w2,w25,w208,w240,w243],[w4,w245,w2,w208,w240,w243],[w271,w4,w245,w2,w25,w240,w243],[w271,w4,w2,w25,w240,w243],[w475,w4,w245,w2,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 189 [12891031468618436406,17753839920170099892,15449175653425931872,1318863695298078452,5577164211192473185,69355541501722445,1600526324046077718,18100493981055514163,3919030038609776617,7066467005227820566,7161680650960719118,7363687978761589038,5720633615203694835,14066540178561422274,7724201031826985443,12732536286977161206,11484375909811865184,795783517936072302,3003845427]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w4,w245,w2,w25,w273,w240],[w261,w4,w245,w2,w25,w240,w243],[w261,w4,w245,w2,w240,w243],[w472,w4,w2,w208,w240,w243],[w260,w97,w4,w2,w208,w88,w243],[w241,w4,w2,w208,w88,w240,w243],[w260,w4,w2,w208,w88,w243],[w238,w2,w25,w88,w240],[w241,w4,w263,w2,w88,w240,w243],[w238,w2,w88,w240],[w270,w4,w2,w276,w88,w240],[w270,w47,w4,w245,w53,w88,w240],[w270,w47,w4,w2,w167,w88,w240],[w270,w47,w4,w239,w53,w88,w240],[w270,w47,w4,w167,w53,w88,w240],[w270,w47,w4,w167,w88,w240],[w270,w210,w47,w4,w88,w240],[w270,w4,w2,w246,w53,w88,w240],[w270,w4,w245,w2,w53,w469,w240],[w270,w4,w245,w246,w53,w88,w240],[w270,w4,w246,w53,w88,w240],[w270,w4,w245,w53,w469,w240],[w270,w4,w208,w53,w88,w240],[w270,w226,w2,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 260 [13614631584988339787,3678046043836035254,12732587984674865931,12732207258125001904,3013442772781566768,8004645226777289190,17769967240797572392,1591300554587465312,13382923346458161638,7237109018867591611,801248337055343487,2214470960325499742,796745414162980363,11212668513365695262,1212137769750568130,15159563787202007587,1305816155374351968,945300782301209110,2891071685456760306,7404464653291578934,1253768770990607243,2489236493213311590,17477216049431621478,2223524270704812417,11177524599601298284,3692430948562607035,205362]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w270,w4,w263,w2,w53,w88,w240],[w270,w4,w263,w53,w88,w240],[w270,w4,w2,w167,w53,w469,w240],[w270,w4,w2,w167,w469,w240],[w270,w4,w2,w167,w246,w88,w240],[w270,w226,w53,w88,w240],[w270,w4,w167,w53,w469,w240],[w270,w4,w167,w246,w53,w88,w240],[w270,w47,w4,w2,w246,w88,w240],[w270,w241,w4,w2,w25,w239,w240],[w270,w241,w4,w2,w246,w88,w240],[w270,w47,w4,w245,w25,w239,w240],[w270,w47,w4,w2,w208,w88,w240],[w270,w47,w4,w2,w239,w469,w240],[w270,w47,w134,w4,w2,w239,w240],[w270,w4,w245,w2,w25,w239,w240],[w270,w4,w2,w239,w208,w88,w240],[w270,w47,w97,w4,w245,w25,w240],[w270,w47,w4,w245,w2,w469,w240],[w270,w47,w134,w4,w245,w2,w240],[w270,w47,w4,w245,w246,w88,w240],[w270,w47,w4,w246,w88,w240],[w270,w241,w47,w4,w245,w88,w240],[w270,w47,w134,w4,w245,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 161 [5425583606942399334,7980012818440327526,6061271368960619702,2223439608319189266,16313763983480202850,13145654051875989091,7353835148554676408,1251803217052978226,13898428062337540365,428071818651104500,18167253948053656333,1594579882944194069,12895196829617354338,3552015251176582846,308656500187411]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w270,w47,w97,w4,w208,w88,w240],[w270,w47,w226,w2,w88,w240],[w270,w47,w4,w263,w2,w88,w240],[w270,w47,w4,w263,w88,w240],[w270,w47,w333,w4,w88,w240],[w270,w241,w47,w4,w2,w239,w240],[w270,w241,w47,w4,w2,w470,w240],[w270,w241,w47,w97,w4,w88,w240],[w270,w47,w4,w245,w2,w470,w240],[w270,w47,w4,w245,w470,w240],[w270,w47,w232,w2,w88,w240],[w270,w471,w47,w4,w2,w239,w240],[w270,w47,w97,w4,w239,w88,w240],[w270,w47,w4,w245,w2,w239,w240],[w270,w47,w4,w245,w239,w88,w240],[w270,w47,w4,w245,w239,w240],[w270,w472,w47,w4,w2,w239,w240],[w270,w47,w97,w4,w245,w88,w240],[w270,w47,w97,w4,w245,w240],[w270,w47,w4,w245,w267,w88,w240],[w270,w47,w4,w2,w276,w88,w240],[w270,w47,w473,w2,w88,w240],[w270,w472,w47,w97,w4,w240],[w270,w210,w47,w4,w239,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 177 [7389153525612899350,17357755212910803867,7420800999752872583,16297105597989473099,2453654975688679009,15231518369827197644,2158056496891412400,7545991967549080228,1022922309485837238,3097578389501062351,942366063884583391,14757385546475053618,7079464057009095135,2536851167313641955,15187296773236116674,2766114423850820112,10876585302393277453,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w270,w47,w134,w4,w239,w240],[w270,w4,w245,w2,w246,w469,w240],[w270,w134,w4,w245,w2,w246,w240],[w270,w97,w4,w245,w2,w246,w240],[w270,w97,w4,w2,w246,w88,w240],[w270,w4,w245,w2,w246,w474,w240],[w270,w210,w4,w245,w2,w246,w240],[w270,w4,w263,w2,w246,w88,w240],[w270,w210,w4,w2,w246,w88,w240],[w270,w241,w4,w245,w2,w469,w240],[w270,w455,w97,w4,w245,w2,w240],[w270,w4,w245,w2,w208,w88,w240],[w270,w4,w245,w2,w25,w208,w240],[w270,w4,w245,w2,w208,w240],[w270,w271,w4,w245,w2,w25,w240],[w270,w271,w4,w2,w25,w240],[w270,w475,w4,w245,w2,w240],[w270,w261,w4,w245,w2,w25,w240],[w270,w261,w4,w245,w2,w240],[w270,w472,w4,w2,w208,w240],[w270,w241,w4,w2,w208,w88,w240],[w270,w241,w4,w263,w2,w88,w240],[w476,w3,w2,w53,w88,w240],[w476,w3,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 164 [12760506220883143659,3612923835121211576,71725760942060086,3630502910760328694,15213776449704437270,10949150287063139264,12619942998834037215,813826762007164084,17353271739876474659,5408313755202268986,1252231786157695819,2190364282526623158,2441100695016573804,16752927934758866974,7070196080228558257,8055038432]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w47,w476,w3,w2,w88,w240],[w3,w4,w245,w53,w477,w240],[w3,w4,w263,w53,w88,w240],[w3,w4,w2,w167,w477,w240],[w3,w4,w2,w478,w88,w240],[w3,w4,w167,w53,w477,w240],[w3,w4,w478,w53,w88,w240],[w47,w3,w4,w263,w88,w240],[w479,w3,w4,w245,w2,w25,w240],[w47,w480,w3,w4,w245,w240],[w47,w480,w3,w4,w239,w240],[w274,w3,w4,w275,w2,w88,w240],[w274,w3,w4,w245,w88,w240],[w3,w4,w245,w263,w53,w88,w240],[w47,w3,w4,w167,w88,w240],[w3,w4,w2,w167,w478,w88,w240],[w274,w3,w4,w275,w53,w88,w240],[w274,w3,w4,w167,w88,w240],[w3,w4,w167,w478,w53,w88,w240],[w47,w3,w4,w32,w245,w239,w240],[w3,w4,w2,w239,w276,w88,w240],[w3,w4,w32,w245,w2,w239,w240],[w47,w3,w4,w245,w263,w88,w240],[w241,w47,w3,w4,w245,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 234 [7785328942736169931,6571353296456712328,775147293860308571,43166118475139857,361696002842973559,6682421152299684012,411431098340401232,11940645761870507038,8759695554323640330,12746354773831518037,4933412443545160385,8073441208534676071,10785918046157779559,4910712453357138041,4255346424686448135,12010896798439719974,4910730026484265082,16533877478674599431,35616064]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w47,w97,w3,w4,w239,w88,w240],[w47,w3,w4,w245,w246,w88,w240],[w261,w3,w4,w32,w245,w2,w240],[w3,w4,w245,w2,w481,w240],[w479,w3,w4,w32,w245,w2,w240],[w479,w3,w4,w245,w2,w240],[w3,w4,w32,w245,w2,w279,w240],[w287,w3,w4,w32,w245,w2,w240],[w3,w4,w2,w276,w482,w240],[w161,w3,w4,w2,w276,w240],[w483,w3,w4,w2,w276,w88,w240],[w3,w4,w2,w279,w88,w484,w240],[w3,w4,w2,w88,w484,w240],[w3,w4,w245,w25,w239,w53,w240],[w3,w4,w2,w25,w239,w167,w240],[w47,w3,w4,w245,w53,w470,w240],[w47,w3,w4,w2,w167,w470,w240],[w3,w4,w245,w53,w470,w240],[w3,w4,w2,w167,w470,w240],[w3,w232,w2,w53,w88,w240],[w47,w3,w4,w245,w239,w53,w240],[w472,w47,w3,w4,w239,w53,w240],[w47,w3,w4,w2,w239,w167,w240],[w485,w47,w3,w4,w2,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 158 [6568029761898149712,796666616262811739,1964678721648014091,765766014479689303,12162688554111634592,13599952511367084784,8954196331445293345,766281198696924480,2759382098155536816,13092562504729822617,6567949665242455653,5773091220726991662,4629943359349334789,18557661727]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w3,w4,w245,w267,w53,w88,w240],[w47,w486,w3,w4,w245,w53,w240],[w123,w47,w3,w4,w245,w53,w240],[w47,w3,w4,w245,w167,w88,w240],[w47,w3,w4,w245,w53,w240,w487],[w260,w47,w3,w4,w245,w53,w240],[w47,w3,w4,w278,w88,w240],[w47,w3,w4,w53,w279,w88,w240],[w447,w47,w3,w4,w167,w88,w240],[w3,w4,w2,w167,w284,w88,w240],[w47,w14,w3,w4,w167,w88,w240],[w47,w486,w3,w4,w2,w167,w240],[w123,w47,w3,w4,w2,w167,w240],[w47,w3,w4,w2,w167,w240,w487],[w260,w47,w3,w4,w2,w167,w240],[w47,w3,w4,w488,w53,w88,w240],[w47,w3,w4,w2,w285,w88,w240],[w47,w3,w4,w167,w470,w240],[w3,w4,w167,w53,w470,w240],[w3,w232,w53,w88,w240],[w47,w486,w3,w4,w239,w53,w240],[w123,w47,w3,w4,w239,w53,w240],[w47,w3,w4,w239,w53,w482,w240],[w47,w161,w3,w4,w239,w53,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 120 [4922962452425654496,17356996592281915969,17404992132529530588,554042536733184394,1009107861961684540,3341735957965571687,4493185199322958498,136715620415570406,12889335272967133982,16072793267866246647,185427125381457]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w47,w3,w4,w239,w167,w88,w240],[w47,w3,w4,w239,w167,w240],[w47,w3,w4,w239,w53,w240,w487],[w260,w47,w3,w4,w239,w53,w240],[w47,w3,w4,w167,w88,w240,w489],[w47,w3,w4,w53,w277,w88,w240],[w3,w4,w167,w284,w53,w88,w240],[w47,w45,w3,w4,w167,w88,w240],[w47,w486,w3,w4,w167,w53,w240],[w123,w47,w3,w4,w167,w53,w240],[w490,w47,w3,w4,w167,w88,w240],[w47,w3,w4,w167,w53,w240,w487],[w260,w47,w3,w4,w167,w53,w240],[w47,w383,w3,w4,w167,w88,w240],[w47,w3,w4,w167,w284,w88,w240],[w3,w4,w167,w284,w88,w240],[w47,w491,w3,w4,w167,w88,w240],[w492,w47,w3,w4,w167,w88,w240],[w270,w47,w3,w4,w167,w88,w240],[w47,w3,w4,w167,w88,w240,w292],[w293,w47,w3,w4,w167,w88,w240],[w270,w210,w47,w3,w4,w88,w240],[w210,w47,w3,w4,w482,w240],[w210,w47,w161,w3,w4,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 118 [17344802456695239136,84532511304675188,8879706528534305343,1016528256561275840,815678228696600868,11941395027616758628,265958746482782218,7073869823584124006,2351457761098763264,12289266377862725634,136289536]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w47,w3,w4,w53,w286,w88,w240],[w47,w3,w4,w493,w53,w88,w240],[w47,w3,w4,w285,w53,w88,w240],[w47,w3,w4,w285,w88,w240],[w3,w4,w245,w246,w53,w88,w240],[w447,w3,w4,w246,w53,w88,w240],[w3,w4,w2,w167,w246,w88,w240],[w3,w4,w245,w25,w53,w279,w240],[w447,w3,w4,w245,w53,w469,w240],[w226,w3,w245,w2,w53,w88,w240],[w3,w4,w245,w2,w167,w469,w240],[w3,w4,w245,w2,w284,w88,w240],[w486,w3,w4,w245,w246,w53,w240],[w123,w3,w4,w245,w246,w53,w240],[w3,w4,w246,w53,w88,w240,w288],[w290,w3,w4,w246,w53,w88,w240],[w3,w4,w245,w246,w53,w240,w487],[w260,w3,w4,w245,w246,w53,w240],[w3,w4,w245,w53,w469,w240,w288],[w3,w4,w245,w494,w53,w88,w240],[w290,w3,w4,w245,w53,w469,w240],[w261,w3,w4,w245,w25,w53,w240],[w226,w3,w245,w53,w88,w240],[w261,w3,w4,w245,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 123 [16174583522951905808,362258587734842864,8241313599857567216,1968548988492821567,2190346253563660992,1323813111903296256,8075061742299908592,12981095898508370179,7641407593248045665,2313442996895025950,5766140251398819870]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w261,w3,w4,w53,w88,w240],[w3,w4,w245,w167,w53,w469,w240],[w226,w3,w245,w53,w469,w240],[w261,w3,w4,w245,w53,w469,w240],[w261,w3,w4,w245,w53,w240],[w261,w3,w4,w53,w469,w240],[w490,w3,w4,w245,w53,w469,w240],[w3,w4,w245,w495,w53,w88,w240],[w3,w4,w495,w53,w88,w240],[w3,w4,w245,w284,w53,w88,w240],[w3,w4,w245,w284,w88,w240],[w3,w4,w245,w25,w53,w286,w240],[w287,w3,w4,w245,w25,w53,w240],[w3,w4,w245,w496,w53,w240],[w3,w4,w2,w278,w246,w88,w240],[w3,w4,w2,w278,w469,w240],[w3,w4,w278,w246,w53,w88,w240],[w3,w4,w278,w53,w469,w240],[w270,w3,w4,w208,w53,w88,w240],[w3,w4,w208,w53,w482,w240],[w161,w3,w4,w208,w53,w240],[w97,w226,w3,w53,w88,w240],[w97,w3,w4,w284,w88,w240],[w226,w3,w53,w88,w240,w497]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 308 [841178104328575835,2667728160051037707,11940654954788422146,2157283723719106656,16093083243702657606,18252846238322787169,2746615650909727242,171243510080953179,1013872983252267168,11050526329635802631,8893132483077699328,13837755949114353590,17845507773837746442,12402397299645291312,689719276357095426,2746640592518795344,2442658585795124059,10135491744528867850,13296238588171132829,16285500608924360293,12853467609357335137,13287791217906700369,2380934658349565365,361885150837343762,12837710542746990770,2898121005319248749,116503094056]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w3,w4,w53,w498,w469,w240],[w3,w4,w53,w88,w499,w240],[w296,w3,w4,w167,w88,w240],[w3,w4,w167,w246,w88,w240,w497],[w3,w4,w53,w498,w88,w500,w240],[w3,w4,w2,w53,w279,w469,w240],[w3,w4,w2,w25,w167,w279,w240],[w447,w226,w3,w2,w53,w88,w240],[w447,w3,w4,w263,w53,w88,w240],[w447,w3,w4,w2,w167,w469,w240],[w3,w4,w53,w279,w88,w463,w240],[w3,w4,w53,w279,w469,w240],[w3,w4,w25,w167,w53,w279,w240],[w447,w226,w3,w53,w88,w240],[w447,w3,w4,w167,w53,w469,w240],[w447,w3,w4,w167,w246,w88,w240],[w262,w3,w4,w2,w25,w167,w240],[w226,w3,w263,w53,w88,w240],[w333,w226,w3,w53,w88,w240],[w226,w3,w2,w167,w469,w240],[w226,w3,w2,w246,w88,w240],[w210,w226,w3,w2,w88,w240],[w226,w323,w2,w53,w88,w240],[w226,w324,w2,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 351 [3080939333744286498,12065620591304712721,16079836543440650794,12627742691333052001,13142030387993886408,8133837083367381793,2157930048478621922,1237294587230228870,13310588497276105311,1004549137124191669,2934290988515848924,13835305592285147934,13284358561442542638,9286464260511001531,7329755393722278408,1949636462777489438,795741560584412704,12221186152690170662,697806155427242080,14667292607152077487,599648038427215464,3612740672500564056,30411441182574795,2370584360054304827,2187453850844192795,13971955548062178251,6583008174200504502,13310870943559102950,14653971284936210872,13167220584382974811,13172385429161817525,6583008713424551357,10059820672064661098,39819]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w226,w3,w2,w167,w53,w88,w240],[w226,w3,w2,w167,w88,w240],[w490,w226,w3,w2,w53,w88,w240],[w3,w4,w263,w2,w167,w88,w240],[w3,w291,w263,w53,w88,w240],[w501,w3,w4,w263,w53,w88,w240],[w3,w4,w263,w167,w53,w88,w240],[w490,w3,w4,w263,w53,w88,w240],[w490,w3,w4,w2,w167,w469,w240],[w262,w3,w4,w2,w167,w88,w240],[w262,w3,w4,w2,w88,w240],[w3,w291,w2,w167,w469,w240],[w3,w4,w167,w79,w469,w240],[w262,w3,w4,w2,w167,w469,w240],[w262,w3,w4,w2,w167,w240],[w262,w3,w4,w2,w469,w240],[w3,w4,w2,w167,w469,w240,w292],[w293,w3,w4,w2,w167,w469,w240],[w3,w4,w2,w167,w469,w240],[w3,w4,w2,w53,w286,w469,w240],[w3,w4,w267,w2,w167,w88,w240],[w3,w4,w267,w167,w53,w88,w240],[w3,w4,w267,w167,w88,w240],[w210,w3,w4,w267,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 297 [12748111304161525888,13168726273730071436,12745328061043597408,2918930908197401121,8071078498281840387,11572381470470223104,1019309211169331968,13821271280872583200,8988254533835427875,11700367683683907328,11035543267554544138,3523536675546662154,17370573007712793187,2518126947711575581,48603543549902415,12427569952599269855,1993670355090170128,8205296845725757952,361696002841189873,3444991782565253292,552945999722769425,12260499452502715472,12397854544140540056,9561336299019964588,2739897356425103513,145503330474]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w3,w4,w2,w25,w167,w286,w240],[w3,w4,w167,w79,w246,w88,w240],[w3,w4,w79,w246,w88,w240],[w486,w3,w4,w2,w167,w246,w240],[w123,w3,w4,w2,w167,w246,w240],[w3,w4,w2,w167,w246,w240,w487],[w260,w3,w4,w2,w167,w246,w240],[w3,w4,w2,w494,w167,w88,w240],[w295,w3,w4,w2,w25,w167,w240],[w3,w4,w2,w496,w167,w240],[w331,w3,w2,w53,w88,w240],[w3,w4,w502,w53,w88,w240],[w226,w323,w53,w88,w240],[w226,w324,w53,w88,w240],[w226,w3,w167,w53,w88,w240],[w490,w226,w3,w53,w88,w240],[w262,w3,w4,w167,w53,w88,w240],[w262,w3,w4,w53,w88,w240],[w262,w3,w4,w167,w53,w240],[w3,w4,w167,w53,w469,w240,w292],[w293,w3,w4,w167,w53,w469,w240],[w3,w4,w53,w286,w469,w240],[w210,w3,w4,w284,w88,w240],[w486,w3,w4,w167,w246,w53,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 288 [1035835644225440623,16606779800731105954,2460968642389587201,11664928994384421392,4493204483901239866,16117009618960079787,6582893626034667008,6566875780203362018,13251197982100365915,16767717850522641848,13101786837353700961,7646790608951666101,12930361796934208422,7396777458934391272,6939600669831300538,2466580622165127170,15809564728160377632,8205327352491540962,3324697636003062708,8576947192250179079,16157684740764263995,13110593292330992160,18135810010537173423,3147865635054245661,2158023626360993202,1237294587366543687,4251545063767127990,268538820299923984,1991198]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w123,w3,w4,w167,w246,w53,w240],[w3,w4,w246,w53,w88,w240,w292],[w293,w3,w4,w246,w53,w88,w240],[w490,w3,w4,w167,w246,w88,w240],[w3,w4,w167,w246,w53,w240,w487],[w260,w3,w4,w167,w246,w53,w240],[w3,w4,w25,w167,w53,w286,w240],[w295,w3,w4,w25,w167,w53,w240],[w3,w4,w53,w286,w88,w463,w240],[w331,w3,w53,w88,w240],[w3,w4,w2,w246,w470,w240],[w3,w4,w2,w239,w246,w88,w240],[w47,w14,w3,w4,w246,w88,w240],[w447,w47,w3,w4,w246,w88,w240],[w3,w4,w2,w25,w264,w240],[w503,w241,w3,w4,w2,w239,w240],[w241,w157,w3,w4,w2,w239,w240],[w241,w327,w3,w4,w25,w239,w240],[w447,w241,w3,w4,w25,w239,w240],[w47,w3,w4,w245,w25,w239,w240],[w241,w47,w3,w4,w25,w279,w240],[w241,w3,w4,w2,w284,w88,w240],[w47,w504,w3,w4,w2,w88,w240],[w241,w47,w3,w4,w267,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 91 [13838012584808939579,12101192156666855726,16551422220014173039,5433035490006511631,16150521812807657035,3372456153903923312,14399116570062889190,362493540916334455,14564319758197]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w505,w47,w3,w4,w2,w88,w240],[w241,w47,w3,w4,w2,w506,w240],[w241,w47,w3,w4,w2,w507,w240],[w447,w241,w3,w4,w246,w88,w240],[w241,w3,w4,w2,w25,w279,w240],[w241,w226,w3,w2,w88,w240],[w241,w504,w3,w4,w2,w88,w240],[w504,w3,w4,w2,w88,w240],[w241,w3,w4,w267,w2,w88,w240],[w241,w3,w4,w267,w88,w240],[w3,w4,w245,w2,w25,w239,w240],[w47,w3,w4,w245,w246,w470,w240],[w241,w47,w3,w4,w245,w470,w240],[w47,w475,w3,w4,w245,w240],[w47,w226,w3,w2,w470,w240],[w47,w3,w4,w263,w470,w240],[w3,w4,w245,w2,w246,w470,w240],[w241,w3,w4,w245,w2,w470,w240],[w47,w3,w4,w245,w2,w470,w240],[w47,w3,w4,w245,w470,w240],[w3,w232,w2,w25,w239,w240],[w3,w4,w2,w25,w239,w264,w240],[w3,w4,w245,w25,w239,w240,w489],[w3,w4,w2,w25,w239,w277,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 154 [9134122607904622453,30411441182574795,14627817390954655803,12732995570855174347,2454694824806810800,5887627498769334881,1947051133776851423,795812891402545702,12856197084771713099,1968600966013210800,2257722931238346224,65902418962621954,12691147813520685838,136622659017203]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w348,w3,w4,w245,w25,w239,w240],[w274,w3,w4,w2,w239,w88,w240],[w47,w3,w103,w2,w239,w88,w240],[w47,w3,w4,w2,w297,w88,w240],[w47,w3,w4,w275,w2,w88,w240],[w47,w3,w4,w2,w239,w508,w240],[w47,w3,w4,w2,w152,w239,w240],[w47,w3,w4,w2,w239,w88,w298],[w47,w48,w3,w4,w245,w239,w240],[w210,w47,w327,w3,w4,w88,w240],[w47,w327,w134,w3,w4,w239,w240],[w47,w3,w4,w245,w208,w88,w240],[w47,w3,w4,w245,w55,w239,w240],[w47,w3,w4,w245,w239,w469,w240],[w503,w47,w3,w4,w245,w239,w240],[w47,w134,w3,w4,w245,w239,w240],[w3,w4,w245,w267,w25,w239,w240],[w47,w49,w3,w4,w245,w239,w240],[w47,w3,w4,w245,w239,w50,w240],[w51,w47,w3,w4,w245,w239,w240],[w47,w52,w3,w4,w245,w239,w240],[w47,w3,w70,w4,w245,w239,w240],[w47,w3,w4,w245,w239,w158,w240],[w145,w47,w3,w4,w245,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 85 [8205355169162938229,14624437582652458846,5118137712618108021,17474494144187564511,14936221142843602973,16075631841020157437,16078396512278676865,5899745220218828417,2447657982488442692,16111660599796162476,9358383397336054480,12261610194739928571,2008591]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w47,w157,w3,w4,w245,w239,w240],[w47,w3,w4,w509,w245,w239,w240],[w47,w3,w4,w245,w239,w246,w240],[w241,w47,w3,w4,w245,w239,w240],[w47,w455,w3,w4,w245,w239,w240],[w47,w3,w4,w245,w239,w208,w240],[w210,w47,w3,w4,w245,w239,w240],[w47,w3,w4,w245,w510,w239,w240],[w47,w3,w4,w245,w239,w240,w511],[w512,w47,w3,w4,w245,w239,w240],[w47,w513,w3,w4,w245,w239,w240],[w472,w210,w47,w3,w4,w239,w240],[w47,w3,w4,w25,w239,w498,w240],[w447,w47,w134,w3,w4,w239,w240],[w3,w4,w2,w239,w284,w88,w240],[w47,w3,w4,w239,w79,w88,w240],[w47,w333,w3,w4,w239,w88,w240],[w3,w4,w2,w239,w208,w88,w240],[w47,w3,w4,w2,w208,w482,w240],[w47,w161,w3,w4,w2,w208,w240],[w47,w3,w4,w514,w239,w88,w240],[w47,w3,w4,w267,w239,w88,w240],[w47,w226,w3,w2,w239,w88,w240],[w47,w3,w4,w263,w239,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 80 [4850249294487192031,4311057566348615159,2161076669535620271,18352002583953006409,10511288409309437721,15644938384008879610,31648511272325599,4973016808639857119,2253869682073739767,5781304840949677906,2225264]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w47,w226,w3,w4,w2,w239,w240],[w47,w226,w3,w2,w239,w240],[w47,w3,w4,w263,w239,w240],[w47,w504,w3,w4,w2,w239,w240],[w47,w3,w4,w220,w2,w239,w240],[w47,w3,w4,w515,w239,w240],[w47,w134,w14,w3,w4,w239,w240],[w47,w3,w4,w516,w239,w88,w240],[w47,w3,w4,w2,w339,w88,w240],[w47,w3,w4,w2,w315,w88,w240],[w47,w3,w4,w2,w239,w506,w240],[w47,w3,w4,w2,w239,w507,w240],[w47,w3,w4,w488,w25,w239,w240],[w327,w3,w4,w245,w25,w239,w240],[w327,w3,w4,w2,w208,w88,w240],[w47,w3,w4,w245,w239,w88,w240],[w3,w4,w245,w2,w239,w469,w240],[w503,w3,w4,w245,w2,w239,w240],[w3,w4,w245,w2,w239,w158,w240],[w157,w3,w4,w245,w2,w239,w240],[w3,w4,w245,w2,w239,w246,w240],[w455,w3,w4,w245,w2,w239,w240],[w47,w3,w4,w245,w2,w239,w240],[w47,w3,w4,w245,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 92 [16078503645040145834,12288066356474937233,6920521555414961920,12629065811472893698,17807782369025454174,17613583698177062871,12090603920343648797,17658059747856867259,17356931214991520820,72306627]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w3,w4,w245,w25,w239,w240,w497],[w447,w3,w4,w245,w25,w239,w240],[w3,w4,w245,w2,w239,w208,w240],[w472,w47,w3,w4,w2,w239,w240],[w472,w3,w4,w2,w239,w208,w240],[w3,w4,w2,w25,w239,w498,w240],[w486,w3,w4,w2,w239,w208,w240],[w123,w3,w4,w2,w239,w208,w240],[w3,w4,w2,w239,w208,w482,w240],[w161,w3,w4,w2,w239,w208,w240],[w3,w4,w2,w239,w208,w240,w487],[w260,w3,w4,w2,w239,w208,w240],[w3,w4,w267,w2,w239,w88,w240],[w3,w4,w267,w239,w88,w240],[w226,w3,w2,w25,w239,w240],[w504,w3,w4,w2,w25,w239,w240],[w226,w3,w2,w239,w88,w240],[w3,w4,w263,w2,w239,w88,w240],[w504,w3,w4,w2,w239,w88,w240],[w3,w4,w2,w517,w239,w88,w240],[w3,w4,w488,w2,w25,w239,w240],[w330,w3,w4,w2,w25,w239,w240],[w3,w4,w2,w496,w239,w240],[w47,w134,w3,w4,w245,w240,w489]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 144 [2446052559988781471,17771731167125507909,17413796373575596573,6293627739192859165,2739889840241443663,4540560085870483608,16618298731662549261,2306883288414486560,823044431414011451,333793417931131756,8133589369587118139,2173446274617393423,2454780357503999786,16265345924624085531,512]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w47,w97,w3,w4,w25,w277,w240],[w47,w226,w3,w2,w88,w240,w489],[w47,w3,w4,w263,w88,w240,w489],[w47,w333,w3,w4,w88,w240,w489],[w47,w3,w4,w2,w277,w469,w240],[w47,w134,w3,w4,w2,w277,w240],[w47,w3,w4,w245,w464,w88,w240],[w47,w3,w4,w2,w518,w88,w240],[w47,w3,w4,w245,w25,w346,w240],[w47,w274,w3,w4,w245,w88,w240],[w47,w3,w103,w245,w88,w240],[w47,w3,w4,w245,w508,w240],[w47,w3,w4,w2,w297,w508,w240],[w47,w3,w4,w245,w152,w240],[w47,w3,w4,w275,w2,w152,w240],[w47,w3,w4,w245,w88,w298],[w47,w3,w4,w245,w278,w88,w240],[w3,w4,w267,w2,w246,w88,w240],[w47,w3,w4,w245,w267,w88,w240],[w97,w3,w4,w245,w267,w25,w240],[w134,w3,w4,w245,w267,w2,w240],[w47,w327,w3,w4,w245,w88,w240],[w47,w97,w3,w4,w509,w245,w240],[w47,w455,w97,w3,w4,w245,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 145 [1130187124709816959,551674666491396593,4259123369165791520,12612187209500946871,16653731843835722140,16092776915191546918,12642131126455005041,4910835579600531578,1010784370879558768,1028243501380370911,17687050924236165237,8479160177319690292,78211172136816]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w47,w271,w3,w4,w245,w25,w240],[w47,w271,w3,w4,w25,w240],[w47,w97,w3,w4,w245,w55,w240],[w503,w47,w97,w3,w4,w245,w240],[w512,w47,w97,w3,w4,w245,w240],[w47,w3,w4,w245,w25,w279,w240],[w447,w47,w134,w3,w4,w245,w240],[w47,w226,w3,w245,w2,w88,w240],[w47,w261,w3,w4,w2,w88,w240],[w47,w261,w3,w4,w245,w2,w240],[w47,w3,w4,w314,w2,w88,w240],[w47,w3,w4,w245,w2,w506,w240],[w47,w3,w4,w245,w2,w507,w240],[w3,w4,w245,w2,w25,w493,w240],[w47,w3,w4,w267,w246,w88,w240],[w47,w134,w3,w4,w245,w267,w240],[w3,w4,w245,w267,w246,w88,w240],[w3,w4,w267,w246,w88,w240],[w241,w3,w4,w245,w267,w88,w240],[w134,w3,w4,w245,w267,w240],[w47,w519,w3,w4,w246,w88,w240],[w47,w520,w3,w4,w246,w88,w240],[w47,w486,w3,w4,w245,w246,w240],[w123,w47,w3,w4,w245,w246,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 146 [7039201031800074677,10732287979983698626,6365839040110624095,8071862650727080415,8462338961419209719,537525192092032496,5407498681938196228,8433721033661744651,13218067250057080912,8102907046591078657,16803786776702355372,2157477110896342353,7162]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w47,w3,w4,w246,w88,w240,w288],[w290,w47,w3,w4,w246,w88,w240],[w47,w3,w4,w245,w246,w240,w487],[w260,w47,w3,w4,w245,w246,w240],[w270,w47,w3,w4,w246,w88,w240],[w47,w521,w3,w4,w245,w88,w240],[w47,w134,w3,w4,w245,w240,w288],[w47,w522,w3,w4,w245,w88,w240],[w47,w3,w4,w245,w494,w88,w240],[w290,w47,w134,w3,w4,w245,w240],[w47,w3,w4,w245,w284,w88,w240],[w47,w261,w3,w4,w245,w25,w240],[w47,w261,w3,w4,w245,w88,w240],[w47,w261,w3,w4,w88,w240],[w47,w523,w3,w4,w245,w88,w240],[w47,w3,w4,w245,w495,w88,w240],[w47,w3,w4,w495,w88,w240],[w47,w524,w3,w4,w245,w88,w240],[w47,w3,w4,w245,w314,w88,w240],[w47,w3,w4,w314,w88,w240],[w47,w3,w4,w334,w245,w88,w240],[w47,w3,w4,w245,w507,w240],[w47,w3,w4,w245,w25,w493,w240],[w47,w287,w3,w4,w245,w25,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 146 [2457588742856248834,4372844635389934623,1946454096527520321,12412035050830327857,6453852536050700724,16510749771244519973,13065071538092051264,5768741070229889569,17356996142111801535,4733809891786254621,3709463400583917648,4901523547428434695,7501201680]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w47,w525,w3,w4,w245,w240],[w47,w327,w97,w3,w4,w88,w240],[w47,w97,w3,w4,w267,w88,w240],[w47,w526,w3,w4,w2,w88,w240],[w47,w97,w3,w4,w2,w506,w240],[w47,w97,w3,w4,w2,w507,w240],[w47,w97,w3,w4,w208,w482,w240],[w47,w97,w161,w3,w4,w208,w240],[w47,w97,w3,w4,w284,w88,w240],[w47,w523,w97,w3,w4,w88,w240],[w47,w97,w261,w3,w4,w88,w240],[w47,w524,w97,w3,w4,w88,w240],[w47,w97,w526,w3,w4,w88,w240],[w47,w97,w3,w4,w506,w240],[w47,w97,w3,w4,w507,w240],[w47,w134,w3,w4,w498,w240],[w47,w527,w3,w4,w498,w88,w240],[w47,w3,w4,w2,w279,w469,w240],[w47,w134,w3,w4,w2,w279,w240],[w47,w3,w4,w2,w88,w528,w240],[w447,w47,w226,w3,w2,w88,w240],[w447,w47,w3,w4,w263,w88,w240],[w47,w3,w4,w518,w88,w240],[w47,w468,w3,w4,w279,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 136 [11700662998351845700,1044561628558786842,20055135275798384,795730398842979332,12249967071776953753,2742983882958396211,1250693525110080672,3167633485070208503,2157286353595888131,3399074308750562139,17454582418259781433,15885]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w47,w134,w3,w4,w279,w240],[w226,w3,w2,w208,w88,w240],[w47,w226,w3,w263,w88,w240],[w47,w226,w323,w2,w88,w240],[w47,w226,w324,w2,w88,w240],[w47,w3,w291,w263,w88,w240],[w501,w47,w3,w4,w263,w88,w240],[w47,w333,w3,w4,w482,w240],[w47,w333,w161,w3,w4,w240],[w529,w47,w3,w4,w2,w88,w240],[w47,w3,w4,w325,w88,w240],[w47,w3,w4,w326,w2,w88,w240],[w47,w3,w4,w326,w88,w240],[w47,w3,w4,w2,w339,w506,w240],[w47,w3,w4,w326,w2,w506,w240],[w47,w3,w4,w326,w506,w240],[w47,w340,w3,w4,w2,w506,w240],[w47,w340,w3,w4,w506,w240],[w47,w3,w4,w2,w315,w507,w240],[w47,w3,w4,w334,w2,w507,w240],[w47,w3,w4,w334,w507,w240],[w47,w336,w3,w4,w2,w507,w240],[w47,w336,w3,w4,w507,w240],[w47,w3,w4,w488,w530,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 315 [6995697372961227264,13168726249013218490,9259465712400171616,9273118047544222256,12856195991787832709,13168719609596327356,11200331185502184885,1037438382539246475,14752860980007390091,1052335662819032502,6601023110569304543,13670876460936656310,11027920806515252728,13403383346513347928,6167961353374073345,12682735381026737152,12162719323850910651,8104966905871847434,6144077685253529712,5797636410136324087,8452833205947873781,795739608989769200,7544056407110670233,796574798272065698,8331701094482024715,552319807218458096,13092644378903447303,12253735755818482677,11539929802976484096]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w47,w331,w3,w2,w88,w240],[w47,w3,w4,w502,w88,w240],[w241,w3,w232,w2,w88,w240],[w241,w3,w4,w2,w239,w470,w240],[w47,w3,w4,w531,w2,w239,w240],[w241,w3,w4,w354,w2,w239,w240],[w241,w47,w3,w4,w509,w239,w240],[w47,w3,w4,w2,w264,w88,w240],[w47,w3,w4,w2,w264,w470,w240],[w47,w3,w4,w2,w264,w240],[w241,w3,w4,w2,w470,w240,w489],[w241,w47,w3,w4,w267,w470,w240],[w241,w3,w4,w2,w264,w88,w240],[w3,w4,w2,w264,w88,w240],[w241,w47,w97,w3,w4,w482,w240],[w241,w47,w97,w161,w3,w4,w240],[w241,w47,w97,w3,w4,w265,w240],[w532,w241,w47,w97,w3,w4,w240],[w241,w47,w3,w4,w2,w533,w240],[w241,w47,w3,w4,w2,w279,w240],[w241,w47,w3,w4,w488,w88,w240],[w47,w3,w232,w2,w470,w240],[w47,w3,w4,w245,w239,w470,w240],[w3,w4,w245,w2,w239,w470,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 154 [18302874814040988587,12746069146163994637,13092997293607608099,7790703654741679653,52859896528112395,17658053828813140027,6128624427308477139,1966929896088395584,3580524560200433834,13597036125254631173,16505142268061944332,16105700924685321600,5901402926647606705,13020204580693283056,265725269824024752,17655547601634341411,52]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w3,w4,w245,w239,w470,w240],[w47,w3,w4,w245,w470,w240,w489],[w47,w3,w4,w2,w277,w470,w240],[w3,w4,w245,w2,w470,w240,w489],[w348,w47,w3,w4,w245,w470,w240],[w348,w3,w4,w245,w2,w470,w240],[w47,w3,w4,w329,w2,w470,w240],[w47,w3,w4,w329,w470,w240],[w47,w3,w4,w2,w470,w281],[w47,w97,w3,w4,w245,w470,w240],[w47,w3,w4,w245,w267,w470,w240],[w47,w3,w4,w245,w470,w240,w497],[w447,w47,w3,w4,w245,w470,w240],[w47,w266,w3,w4,w245,w88,w240],[w47,w266,w3,w4,w88,w240],[w47,w266,w3,w4,w245,w470,w240],[w47,w266,w3,w4,w245,w240],[w47,w266,w3,w4,w470,w240],[w47,w3,w4,w245,w470,w240,w288],[w290,w47,w3,w4,w245,w470,w240],[w47,w3,w4,w2,w498,w470,w240],[w47,w3,w4,w488,w2,w470,w240],[w47,w3,w4,w488,w470,w240],[w266,w3,w4,w245,w2,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 186 [2235086505190492939,383300606883984642,5817412373376076619,5404361549622480645,1081070179515566859,144156971299382023,311667511277080405,13060443662169624661,5767907826180599988,172292390581895605,12733158651697451050,4746699384288072112,1946030787003558570,3657449624432149088,2450256530198189061,11039179253996445734,13141]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w47,w3,w232,w263,w88,w240],[w47,w3,w232,w2,w239,w88,w240],[w47,w3,w232,w2,w239,w240],[w3,w232,w2,w239,w88,w240],[w47,w3,w232,w2,w88,w240,w489],[w3,w232,w2,w88,w240,w489],[w348,w3,w232,w2,w88,w240],[w47,w344,w232,w2,w88,w240],[w47,w345,w232,w2,w88,w240],[w47,w3,w232,w245,w2,w88,w240],[w47,w3,w232,w245,w88,w240],[w47,w97,w3,w232,w88,w240],[w447,w47,w3,w232,w2,w88,w240],[w47,w3,w347,w263,w88,w240],[w471,w47,w3,w4,w245,w239,w240],[w47,w3,w4,w232,w2,w239,w240],[w47,w3,w4,w2,w239,w264,w240],[w3,w4,w2,w239,w264,w88,w240],[w471,w3,w4,w245,w2,w239,w240],[w471,w3,w4,w245,w239,w240],[w471,w3,w4,w2,w346,w240],[w471,w47,w3,w4,w2,w279,w240],[w47,w3,w4,w245,w239,w240,w489],[w47,w3,w4,w2,w239,w277,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 328 [52804850341841739,3612735403378891957,2157470766875027050,13969922304183507772,11651037612526542324,13599659628228032198,13969972874997009595,3612735380660543238,823070814633177602,17357659921276668780,14101423896199720461,3151601353663492278,2574020351162901790,13172393077763115915,12253832382916638133,13310592908485587177,13310883339538488169,13886208119423066360,6982194315995952838,10055301454381387414,5803833050091861659,12732997444978036741,16144929725458658480,2556951606077551953,12731874818343511602,3466380075148614580,3472841149511742242,10426030422624525296,10733687340029321,752628611796943327,2157752103174363813,386027397475857868,2157282430673493498,16324455720740529868,17491800573463175600,126021875]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w534,w47,w3,w4,w2,w239,w240],[w348,w47,w3,w4,w245,w239,w240],[w47,w473,w3,w2,w239,w88,w240],[w47,w3,w4,w245,w239,w474,w240],[w535,w47,w3,w4,w2,w239,w88],[w47,w327,w3,w4,w245,w239,w240],[w47,w97,w3,w4,w245,w239,w240],[w472,w47,w97,w3,w4,w239,w240],[w47,w97,w486,w3,w4,w239,w240],[w123,w47,w97,w3,w4,w239,w240],[w47,w97,w3,w4,w239,w482,w240],[w47,w97,w161,w3,w4,w239,w240],[w47,w97,w3,w4,w239,w240,w487],[w260,w47,w97,w3,w4,w239,w240],[w472,w47,w3,w4,w245,w239,w240],[w3,w4,w354,w245,w2,w239,w240],[w536,w3,w4,w245,w2,w239,w240],[w3,w4,w245,w267,w2,w239,w240],[w47,w14,w3,w4,w245,w239,w240],[w47,w3,w4,w245,w15,w239,w240],[w47,w11,w3,w4,w245,w239,w240],[w47,w12,w3,w4,w245,w239,w240],[w47,w3,w4,w2,w537,w239,w240],[w47,w538,w3,w4,w2,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 75 [18357199119805600671,1063376474487192605,5787157535718860037,5810122708261406911,24757715770593759,10113428874355145285,16072006032860691352,16100633334423353041,9732167369637206240,10]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w47,w3,w21,w4,w245,w239,w240],[w47,w3,w4,w245,w87,w239,w240],[w47,w65,w3,w4,w245,w239,w240],[w47,w16,w3,w4,w245,w239,w240],[w47,w3,w4,w245,w441,w239,w240],[w47,w3,w4,w245,w239,w240,w497],[w447,w47,w3,w4,w245,w239,w240],[w47,w539,w3,w4,w245,w239,w240],[w3,w4,w245,w267,w239,w88,w240],[w47,w486,w3,w4,w245,w239,w240],[w47,w3,w4,w245,w239,w72,w240],[w123,w47,w3,w4,w245,w239,w240],[w47,w540,w3,w4,w245,w239,w240],[w47,w3,w105,w4,w245,w239,w240],[w47,w3,w4,w245,w239,w482,w240],[w541,w47,w3,w4,w245,w239,w240],[w47,w161,w3,w4,w245,w239,w240],[w47,w3,w4,w245,w239,w265,w240],[w47,w3,w4,w245,w239,w240,w487],[w260,w47,w3,w4,w245,w239,w240],[w532,w47,w3,w4,w245,w239,w240],[w542,w47,w3,w4,w245,w239,w240],[w47,w3,w543,w4,w245,w239,w240],[w382,w47,w3,w4,w245,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 81 [10168553815421592031,1055865058220429791,17370327816453873548,15123049194454985501,13771477633885609470,17852077496208806009,2373976467221462557,16149536452221316085,6986788965656245745,2098024445194133418,16275971798575597306,1085119020062959358,3395139760458686979,4103889625735811551,812039981975336255]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w47,w383,w3,w4,w245,w239,w240],[w385,w47,w3,w4,w245,w239,w240],[w47,w3,w4,w354,w245,w239,w240],[w3,w4,w354,w245,w239,w240],[w536,w47,w3,w4,w245,w239,w240],[w536,w3,w4,w245,w239,w240],[w47,w3,w544,w4,w245,w239,w240],[w47,w3,w4,w245,w267,w239,w240],[w3,w4,w245,w267,w239,w240],[w545,w47,w3,w4,w245,w239,w240],[w47,w3,w4,w245,w239,w349,w240],[w47,w0,w3,w4,w245,w239,w240],[w47,w3,w4,w1,w245,w239,w240],[w47,w13,w3,w4,w245,w239,w240],[w47,w20,w3,w4,w245,w239,w240],[w47,w519,w3,w4,w245,w239,w240],[w47,w3,w4,w245,w546,w239,w240],[w47,w520,w3,w4,w245,w239,w240],[w47,w547,w3,w4,w245,w239,w240],[w47,w548,w3,w4,w245,w239,w240],[w47,w3,w4,w245,w239,w549,w240],[w550,w47,w3,w4,w245,w239,w240],[w47,w551,w3,w4,w245,w239,w240],[w47,w552,w3,w4,w245,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 110 [16109127354616357967,13811076386549377265,436757675399576235,13771428125008827231,954668136941359008,2160759292893806709,10330482871868975812,17428739376143080948,1165851773697465854,17420450888529609439,206954673977089899,207108348382817781,17442348451826765304,1097860227497385760,16118433584026496498,1004503438139972610,18231379480439930797,18396924299895299925,861127824301929]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w47,w3,w4,w245,w239,w240,w243],[w270,w47,w3,w4,w245,w239,w240],[w47,w553,w3,w4,w245,w239,w240],[w47,w3,w386,w4,w245,w239,w240],[w47,w3,w4,w245,w537,w239,w240],[w47,w554,w3,w4,w245,w239,w240],[w47,w538,w3,w4,w245,w239,w240],[w47,w3,w555,w4,w245,w239,w240],[w47,w3,w4,w245,w239,w556,w240],[w387,w47,w3,w4,w245,w239,w240],[w47,w413,w3,w4,w245,w239,w240],[w47,w3,w557,w4,w245,w239,w240],[w47,w3,w4,w245,w239,w240,w268],[w558,w47,w3,w4,w245,w239,w240],[w47,w269,w3,w4,w245,w239,w240],[w47,w3,w4,w559,w245,w239,w240],[w47,w3,w4,w245,w239,w240,w288],[w290,w47,w3,w4,w245,w239,w240],[w47,w452,w3,w4,w245,w239,w240],[w47,w3,w4,w245,w560,w239,w240],[w47,w3,w4,w245,w239,w240,w561],[w562,w47,w3,w4,w245,w239,w240],[w47,w563,w3,w4,w245,w239,w240],[w47,w3,w4,w564,w2,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 82 [13545380705713190767,16080378037490490874,3311573852846355474,18029591565089643873,6987074098813598347,17803538091583476447,16123218697339773229,10353514821112954130,17375695512802487501,2512949157793046029,16087471341206193650,3106906565352748322,2158419538594362511,18189918146106941407,16123500172584919597,16137010984351903010,11652799443440104657]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w565,w47,w3,w4,w2,w239,w240],[w47,w3,w4,w2,w239,w498,w240],[w566,w47,w3,w4,w2,w239,w240],[w47,w567,w3,w4,w239,w88,w240],[w47,w3,w4,w488,w239,w88,w240],[w47,w3,w4,w488,w2,w239,w240],[w47,w3,w4,w488,w239,w240],[w47,w330,w3,w4,w2,w239,w240],[w568,w3,w4,w2,w239,w240],[w47,w3,w4,w569,w2,w239,w240],[w47,w97,w3,w4,w245,w240,w489],[w3,w4,w245,w267,w88,w240,w489],[w47,w3,w4,w245,w277,w88,w240],[w3,w4,w2,w276,w88,w240,w489],[w47,w473,w3,w2,w88,w240,w489],[w47,w3,w4,w2,w277,w474,w240],[w472,w47,w97,w3,w4,w240,w489],[w47,w97,w3,w4,w2,w277,w240],[w534,w47,w97,w3,w4,w2,w240],[w47,w97,w3,w4,w277,w88,w240],[w47,w97,w3,w4,w277,w240],[w534,w47,w97,w3,w4,w240],[w47,w3,w4,w245,w2,w570,w240],[w47,w3,w4,w245,w570,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 113 [2447462255166018015,2446703995586367557,17343638206858023183,17445553113005007589,3967716691812684589,17847492296898990624,913683134007850253,16071463660121435632,1019257071208559410,3428629254598806732,17341817317600996856,2781266386986099501,12853870394157872213,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w47,w97,w3,w4,w346,w88,w240],[w47,w3,w4,w245,w2,w346,w240],[w47,w3,w4,w245,w346,w88,w240],[w47,w3,w4,w245,w346,w240],[w472,w47,w3,w4,w2,w346,w240],[w47,w3,w4,w245,w571,w88,w240],[w348,w3,w4,w245,w267,w88,w240],[w47,w97,w3,w4,w245,w267,w240],[w97,w3,w4,w245,w267,w240],[w47,w97,w3,w4,w245,w240,w288],[w47,w3,w4,w245,w2,w279,w240],[w290,w47,w97,w3,w4,w245,w240],[w47,w3,w4,w245,w276,w88,w240],[w47,w271,w3,w4,w245,w88,w240],[w47,w271,w3,w4,w88,w240],[w47,w97,w3,w4,w245,w240,w487],[w260,w47,w97,w3,w4,w245,w240],[w47,w572,w3,w4,w245,w240],[w47,w3,w4,w245,w2,w533,w240],[w47,w3,w4,w245,w279,w88,w240],[w47,w3,w4,w245,w279,w240],[w47,w3,w4,w245,w2,w493,w240],[w47,w287,w3,w4,w245,w2,w240],[w47,w573,w3,w4,w245,w2,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 136 [1216625315618550053,3310711369786772676,1091070742255247235,3311576269133780051,3508503496414941299,3617312999143186067,5766089726215784192,5936277486617055385,12745299388322366003,2608464020601741921,14754324814016748572,76159420265548]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w47,w3,w4,w267,w88,w240,w288],[w290,w47,w3,w4,w267,w88,w240],[w574,w47,w3,w4,w245,w88,w240],[w47,w429,w3,w4,w245,w88,w240],[w47,w3,w4,w245,w493,w88,w240],[w47,w287,w3,w4,w245,w88,w240],[w47,w3,w4,w2,w276,w482,w240],[w47,w161,w3,w4,w2,w276,w240],[w472,w47,w327,w97,w3,w4,w240],[w472,w47,w271,w3,w4,w240],[w472,w47,w3,w4,w2,w279,w240],[w472,w47,w3,w4,w2,w493,w240],[w47,w97,w3,w4,w488,w88,w240],[w47,w97,w3,w4,w493,w88,w240],[w47,w97,w3,w4,w353,w88,w240],[w47,w3,w4,w2,w575,w88,w240],[w47,w3,w438,w2,w88,w240],[w241,w3,w4,w284,w88,w240],[w47,w3,w4,w25,w239,w277,w240],[w47,w3,w4,w239,w284,w88,w240],[w3,w4,w239,w284,w88,w240],[w210,w47,w548,w3,w4,w88,w240],[w210,w550,w47,w3,w4,w88,w240],[w210,w47,w486,w3,w4,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 150 [16083329673946220787,3311121002041642481,6134448531353569138,549158203456801284,306319486264868932,18157225570097696837,16366659783241718636,13092846132103422896,9634809733432352293,551675978373413632,6946721591312281659,267683226933812098,555666837017137697,96]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w123,w210,w47,w3,w4,w239,w240],[w210,w47,w3,w4,w239,w482,w240],[w210,w47,w161,w3,w4,w239,w240],[w210,w47,w3,w4,w88,w240,w561],[w562,w210,w47,w3,w4,w88,w240],[w210,w47,w3,w4,w239,w240,w487],[w260,w210,w47,w3,w4,w239,w240],[w47,w134,w548,w3,w4,w239,w240],[w550,w47,w134,w3,w4,w239,w240],[w270,w47,w134,w3,w4,w239,w240],[w47,w134,w3,w4,w239,w240,w561],[w562,w47,w134,w3,w4,w239,w240],[w47,w330,w3,w4,w25,w239,w240],[w47,w134,w3,w4,w277,w240],[w576,w47,w3,w4,w493,w88,w240],[w3,w103,w245,w2,w246,w88,w240],[w3,w103,w2,w246,w88,w240],[w3,w4,w245,w2,w246,w508,w240],[w3,w4,w2,w246,w508,w240],[w3,w4,w245,w2,w152,w246,w240],[w3,w4,w2,w152,w246,w240],[w226,w3,w2,w152,w240],[w3,w4,w263,w2,w152,w240],[w3,w4,w245,w2,w246,w88,w298]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 139 [3310392786292454111,2423989050643448003,2796980620673092223,4256489800341028608,12837353621459226847,11677376467116823989,6156551679569083578,2453904368574537958,6583042338611818615,6565834727447733216,2163453943227737630,12275505406186226146,481606792960]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w3,w4,w2,w246,w88,w298],[w3,w4,w245,w2,w469,w298],[w226,w3,w2,w88,w298],[w3,w4,w263,w2,w88,w298],[w3,w4,w245,w2,w278,w469,w240],[w472,w97,w3,w4,w245,w246,w240],[w472,w97,w3,w4,w246,w240],[w472,w3,w4,w245,w208,w240],[w472,w210,w3,w4,w245,w246,w240],[w472,w210,w3,w4,w246,w240],[w327,w3,w4,w2,w246,w88,w240],[w327,w97,w3,w4,w245,w25,w240],[w327,w3,w4,w245,w2,w469,w240],[w327,w3,w4,w245,w246,w88,w240],[w327,w3,w4,w246,w88,w240],[w327,w3,w4,w245,w469,w240],[w577,w3,w4,w245,w2,w88,w240],[w577,w3,w4,w2,w246,w88,w240],[w577,w3,w4,w2,w88,w240],[w3,w4,w509,w245,w2,w208,w240],[w578,w3,w4,w245,w2,w240],[w261,w3,w4,w509,w245,w2,w240],[w3,w4,w2,w25,w246,w279,w240],[w296,w3,w4,w245,w246,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 169 [8224664027493179622,12758886989285405287,2162262314166683621,16581692948702700006,2450089042031368992,6963040358058232512,7226468027317901990,767407034077283666,6737231132571623968,5936344507642938624,362259339474371173,15560613401318902542,3665719014970253541,4613556086271]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w3,w4,w245,w464,w246,w88,w240],[w447,w3,w4,w245,w246,w469,w240],[w447,w134,w3,w4,w245,w246,w240],[w3,w4,w245,w79,w246,w88,w240],[w504,w3,w4,w245,w2,w88,w240],[w226,w3,w245,w2,w246,w88,w240],[w261,w3,w4,w2,w246,w88,w240],[w261,w3,w4,w245,w2,w246,w240],[w261,w3,w4,w2,w246,w240],[w3,w4,w245,w514,w246,w88,w240],[w3,w4,w334,w2,w246,w88,w240],[w3,w4,w245,w516,w246,w88,w240],[w3,w4,w245,w579,w246,w88,w240],[w3,w4,w245,w2,w246,w506,w240],[w3,w4,w245,w2,w246,w507,w240],[w287,w3,w4,w2,w25,w246,w240],[w97,w12,w3,w4,w245,w246,w240],[w97,w3,w4,w2,w537,w246,w240],[w97,w538,w3,w4,w2,w246,w240],[w97,w16,w3,w4,w245,w246,w240],[w97,w3,w4,w559,w2,w246,w240],[w97,w452,w3,w4,w2,w246,w240],[w447,w97,w3,w4,w245,w246,w240],[w97,w3,w4,w2,w246,w482,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 115 [8080022898429919744,8574883723077514501,4818581947497054288,11794885594133718353,12700959206281009562,391820521998669041,2013284212271416590,6742058585691321883,4818603977715914201,16135305397541006323,16079613047067244098,1343194946]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w97,w161,w3,w4,w2,w246,w240],[w447,w97,w3,w4,w246,w88,w240],[w97,w3,w4,w2,w246,w265,w240],[w532,w97,w3,w4,w2,w246,w240],[w3,w4,w245,w2,w246,w279,w240],[w3,w4,w2,w246,w279,w88,w240],[w3,w4,w2,w246,w279,w240],[w3,w232,w245,w2,w246,w88,w240],[w3,w232,w245,w246,w88,w240],[w471,w210,w3,w4,w245,w240],[w473,w3,w245,w2,w246,w88,w240],[w271,w3,w4,w2,w246,w88,w240],[w3,w4,w245,w2,w478,w88,w240],[w272,w3,w4,w245,w2,w88,w240],[w535,w3,w4,w245,w2,w246,w88],[w271,w3,w4,w245,w2,w246,w240],[w271,w3,w4,w2,w246,w240],[w272,w3,w4,w245,w2,w240],[w271,w3,w4,w245,w246,w88,w240],[w271,w3,w4,w246,w88,w240],[w272,w3,w4,w245,w246,w88,w240],[w272,w3,w4,w245,w88,w240],[w535,w3,w4,w245,w246,w88],[w3,w4,w245,w2,w246,w533,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 228 [17416035646981037405,17961164455707329019,4818830088030109675,8134069624772690454,2025548852678814771,17072218396883625459,16618763227626799155,13483392870625883314,8479549873101753,12696249625002122069,6920555849004743169,5886298201531615906,13042454209105319685,16097583612158810961,16163900210171214641,2308844125831979441,122407162354535938,123093183526609422,2190162407317904142,16312849297197114976,5765082553160179297,971189]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w3,w4,w245,w246,w580,w88,w240],[w447,w210,w3,w4,w245,w246,w240],[w210,w12,w3,w4,w245,w246,w240],[w210,w3,w4,w2,w537,w246,w240],[w210,w538,w3,w4,w2,w246,w240],[w210,w16,w3,w4,w245,w246,w240],[w210,w581,w3,w4,w245,w2,w240],[w210,w3,w4,w559,w2,w246,w240],[w210,w452,w3,w4,w2,w246,w240],[w3,w4,w245,w2,w246,w286,w240],[w287,w3,w4,w2,w246,w88,w240],[w287,w3,w4,w245,w2,w246,w240],[w287,w3,w4,w2,w246,w240],[w504,w3,w4,w2,w246,w88,w240],[w3,w4,w514,w246,w88,w240],[w3,w4,w516,w246,w88,w240],[w3,w4,w579,w2,w246,w88,w240],[w3,w4,w579,w246,w88,w240],[w3,w4,w2,w582,w246,w88,w240],[w3,w4,w2,w246,w506,w240],[w3,w4,w2,w246,w507,w240],[w3,w4,w2,w25,w246,w286,w240],[w447,w3,w4,w263,w246,w88,w240],[w3,w232,w2,w246,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 186 [2009781854679199745,10894102678054306038,6727000961232972381,16070301362548502762,3314299595771474258,5923691394467291092,14899702267441906944,1036356026147379886,7454056481044404898,8584492033966252558,6918129226405176837,16163517583316923062,13094957049175306784,9198592833477423157,14044091824926428682,14680361093100388534,16306976858527091643,13458494721]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w3,w232,w246,w88,w240],[w473,w3,w2,w246,w88,w240],[w272,w3,w4,w2,w88,w240],[w535,w3,w4,w2,w246,w88],[w272,w3,w4,w88,w240],[w535,w3,w4,w246,w88],[w3,w4,w2,w246,w533,w240],[w447,w210,w3,w4,w246,w88,w240],[w210,w3,w4,w2,w246,w482,w240],[w210,w161,w3,w4,w2,w246,w240],[w210,w3,w4,w2,w246,w265,w240],[w532,w210,w3,w4,w2,w246,w240],[w3,w4,w2,w246,w583,w88,w240],[w3,w4,w2,w246,w286,w88,w240],[w3,w4,w2,w246,w286,w240],[w3,w4,w2,w584,w246,w88,w240],[w241,w455,w3,w4,w2,w239,w240],[w241,w577,w3,w4,w2,w88,w240],[w241,w296,w3,w4,w245,w88,w240],[w241,w226,w3,w245,w2,w88,w240],[w241,w261,w3,w4,w2,w88,w240],[w241,w261,w3,w4,w245,w2,w240],[w3,w4,w245,w2,w25,w585,w240],[w241,w287,w3,w4,w2,w25,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 208 [2208489939501704870,11664356174322344416,2368981717356428474,6126318282958746962,3315135318107285051,16870029014409020130,2190249016670837137,7052670422216475114,7089193708479865374,16869927740080775710,361863733567708673,6137827614015889934,1199602771267973880,5971602879153171692,2818680877110078961,16285705560498455263,16082903059305079408,16332296557549190512,13550753953222045168,583764810148049120,259570114273759]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w261,w3,w4,w245,w2,w25,w240],[w455,w3,w4,w245,w2,w208,w240],[w455,w261,w3,w4,w245,w2,w240],[w3,w4,w245,w267,w2,w152,w240],[w455,w97,w3,w4,w245,w267,w240],[w3,w4,w245,w267,w152,w240],[w261,w3,w4,w245,w2,w240],[w455,w97,w3,w4,w2,w240,w288],[w290,w455,w97,w3,w4,w2,w240],[w447,w455,w97,w3,w4,w245,w240],[w455,w3,w4,w245,w2,w279,w240],[w3,w4,w245,w2,w586,w240],[w455,w271,w3,w4,w245,w2,w240],[w455,w271,w3,w4,w2,w240],[w455,w287,w3,w4,w245,w2,w240],[w3,w4,w245,w2,w55,w208,w240],[w503,w3,w4,w245,w2,w208,w240],[w486,w3,w4,w245,w2,w208,w240],[w123,w3,w4,w245,w2,w208,w240],[w3,w4,w245,w2,w208,w482,w240],[w161,w3,w4,w245,w2,w208,w240],[w261,w3,w4,w2,w208,w88,w240],[w447,w3,w4,w245,w208,w88,w240],[w3,w4,w245,w2,w208,w265,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 138 [13898243422487757236,13269429037466499786,81646074177674117,6168017287188425742,4818734150860403171,16605685285444858645,12803736077529557538,2478756627471863297,8407332048471859430,13055366128657042276,13118786450293507461,4333312786573077435,1787457224021201631,3924015734664692]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w3,w4,w245,w2,w208,w240,w487],[w260,w3,w4,w245,w2,w208,w240],[w532,w3,w4,w245,w2,w208,w240],[w97,w226,w3,w245,w2,w240],[w49,w3,w4,w245,w2,w208,w240],[w157,w3,w4,w245,w2,w208,w240],[w447,w3,w4,w245,w25,w208,w240],[w3,w4,w245,w2,w510,w208,w240],[w512,w3,w4,w245,w2,w208,w240],[w519,w3,w4,w245,w2,w208,w240],[w520,w3,w4,w245,w2,w208,w240],[w587,w3,w4,w245,w2,w208,w240],[w552,w3,w4,w245,w2,w208,w240],[w270,w3,w4,w245,w2,w208,w240],[w3,w4,w245,w2,w537,w208,w240],[w3,w4,w2,w537,w208,w240],[w538,w3,w4,w245,w2,w208,w240],[w538,w3,w4,w2,w208,w240],[w588,w3,w4,w245,w2,w208,w240],[w3,w4,w245,w2,w208,w240,w268],[w269,w3,w4,w245,w2,w208,w240],[w261,w3,w4,w245,w2,w208,w240],[w3,w4,w559,w245,w2,w208,w240],[w3,w4,w245,w2,w208,w240,w288]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 103 [4639516016485806661,16803868665722222993,17565197661029576883,17592799519319529005,17352897912770606637,15860382860277732909,16901108479128345148,6987162057813051585,13527560037779291067,15746323672246045853,15736385554270338217,10143845768417459289,14027766676542175]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w290,w3,w4,w245,w2,w208,w240],[w452,w3,w4,w245,w2,w208,w240],[w3,w4,w245,w2,w589,w208,w240],[w590,w3,w4,w245,w2,w208,w240],[w97,w3,w4,w245,w2,w591,w240],[w526,w3,w4,w245,w2,w25,w240],[w97,w3,w4,w314,w2,w25,w240],[w97,w3,w4,w334,w2,w25,w240],[w97,w3,w4,w245,w579,w25,w240],[w271,w3,w4,w2,w25,w240,w288],[w475,w3,w4,w245,w2,w240,w288],[w261,w3,w4,w2,w25,w240,w288],[w261,w3,w4,w245,w2,w240,w288],[w261,w3,w4,w2,w240,w288],[w3,w4,w245,w2,w592,w25,w240],[w3,w4,w245,w2,w88,w463,w240],[w3,w4,w245,w2,w279,w463,w240],[w3,w4,w245,w2,w463,w240],[w593,w3,w4,w245,w2,w279,w240],[w3,w4,w245,w2,w25,w594,w240],[w290,w271,w3,w4,w2,w25,w240],[w290,w475,w3,w4,w245,w2,w240],[w3,w4,w245,w2,w25,w289,w240],[w290,w261,w3,w4,w2,w25,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 82 [16085765379061452338,3312194337375203170,17458086283320540982,8277389274041484829,10715386455030967793,12786527712184557369,4559663670059226950,3842182690044322804,1945584842916869183,7052385304289861411,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w3,w4,w245,w2,w289,w240],[w290,w261,w3,w4,w245,w2,w240],[w290,w261,w3,w4,w2,w240],[w272,w271,w3,w4,w2,w88,w240],[w595,w271,w3,w4,w245,w2,w240],[w272,w271,w3,w4,w245,w2,w240],[w595,w271,w3,w4,w2,w240],[w272,w271,w3,w4,w2,w240],[w271,w3,w4,w2,w25,w240,w596],[w597,w271,w3,w4,w2,w25,w240],[w272,w271,w3,w4,w245,w88,w240],[w272,w271,w3,w4,w88,w240],[w296,w3,w4,w245,w2,w598,w240],[w296,w3,w4,w245,w2,w592,w240],[w261,w3,w4,w245,w25,w240,w497],[w134,w296,w3,w4,w245,w240],[w296,w3,w4,w245,w599,w88,w240],[w527,w296,w3,w4,w245,w88,w240],[w296,w3,w4,w245,w592,w88,w240],[w600,w3,w4,w245,w2,w25,w240],[w3,w4,w245,w2,w25,w528,w240],[w447,w261,w3,w4,w245,w2,w240],[w3,w4,w245,w464,w469,w240],[w447,w261,w3,w4,w245,w25,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 131 [2175871205135621171,3718085753187693279,12889335492783469279,5766024909514866913,12273884585299157606,12692462579606495664,2190255272555642913,4625871925537538538,1234605981222378261,3976101584300606803,17447246597052170722,2020834774308653]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_48 : List (List Nat) := [[w3,w4,w245,w79,w469,w240],[w261,w3,w4,w245,w2,w55,w240],[w601,w3,w4,w245,w2,w240],[w134,w226,w3,w245,w2,w240],[w134,w261,w3,w4,w245,w2,w240],[w261,w226,w3,w245,w2,w25,w240],[w261,w226,w3,w2,w25,w240],[w261,w3,w291,w245,w2,w25,w240],[w261,w3,w4,w245,w267,w25,w240],[w261,w3,w4,w245,w2,w240,w511],[w512,w261,w3,w4,w245,w2,w240],[w3,w4,w245,w314,w2,w469,w240],[w3,w4,w314,w2,w469,w240],[w3,w4,w334,w245,w2,w469,w240],[w3,w4,w334,w2,w469,w240],[w3,w4,w245,w516,w469,w240],[w3,w4,w245,w579,w2,w469,w240],[w261,w226,w3,w245,w2,w240],[w261,w226,w3,w2,w240],[w333,w226,w3,w245,w2,w240],[w261,w3,w291,w245,w2,w240],[w261,w3,w4,w245,w263,w2,w240],[w261,w3,w4,w245,w267,w2,w240],[w261,w3,w4,w245,w2,w240,w462]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 220 [14128085333847005990,6454567291340058858,1945697666432284933,16381055342156354352,122072295384878593,2202290020651590111,3675131566080330128,4481083503481389488,16117386229667535621,8277570132947681602,11034072002429127366,17298615833661015296,9740707516016678445,1201368210473115920,16803807966560621825,12819811028664705203,12818228129472336352,6365005792805794272,16381055342156354357,6168017287184800145,3830080530042803507]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_49 : List (List Nat) := [[w602,w261,w3,w4,w245,w2,w240],[w261,w3,w4,w263,w2,w240],[w3,w291,w245,w263,w2,w240],[w336,w3,w4,w314,w2,w25,w240],[w337,w3,w4,w245,w2,w25,w240],[w337,w3,w4,w334,w2,w25,w240],[w337,w3,w4,w245,w579,w25,w240],[w603,w3,w4,w245,w2,w25,w240],[w604,w3,w4,w245,w2,w25,w240],[w604,w3,w4,w245,w2,w240],[w3,w4,w2,w297,w208,w88,w240],[w472,w272,w271,w3,w4,w2,w240],[w472,w272,w3,w4,w2,w240],[w3,w4,w564,w2,w208,w240],[w565,w3,w4,w2,w208,w240],[w472,w3,w4,w2,w297,w208,w240],[w590,w472,w3,w4,w2,w208,w240],[w271,w3,w4,w208,w88,w240],[w272,w97,w271,w3,w4,w88,w240],[w272,w97,w3,w4,w88,w240],[w472,w296,w3,w4,w2,w592,w240],[w472,w3,w4,w2,w279,w463,w240],[w472,w3,w4,w2,w463,w240],[w327,w97,w3,w4,w208,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_49 : LevelN true stop_T 6 stop_d_6_49 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 144 [3842108362880392787,3687977405911862046,5170609419442845525,3106911605858939359,14069174537434543175,121598174679675329,3072033701333413898,14595226035202677410,16289072078785330088,3339861562513370608,13065110765844824496,171666757724544609,9183967883861738330,13]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_50 : List (List Nat) := [[w97,w3,w4,w267,w208,w88,w240],[w97,w3,w4,w579,w208,w88,w240],[w97,w3,w4,w2,w208,w506,w240],[w97,w3,w4,w2,w208,w507,w240],[w97,w3,w4,w2,w208,w277,w240],[w3,w4,w2,w353,w208,w88,w240],[w262,w3,w4,w2,w208,w88,w240],[w3,w4,w267,w2,w208,w88,w240],[w3,w4,w267,w208,w88,w240],[w3,w4,w579,w2,w208,w88,w240],[w3,w4,w2,w605,w208,w88,w240],[w3,w4,w2,w208,w506,w240],[w3,w4,w2,w208,w507,w240],[w3,w4,w2,w25,w208,w277,w240],[w3,w4,w2,w606,w208,w88,w240],[w241,w3,w4,w2,w208,w482,w240],[w241,w161,w3,w4,w2,w208,w240],[w241,w3,w4,w2,w208,w265,w240],[w532,w241,w3,w4,w2,w208,w240],[w3,w4,w2,w208,w346,w88,w240],[w3,w4,w2,w208,w277,w88,w240],[w3,w4,w2,w208,w277,w240],[w3,w4,w488,w2,w208,w88,w240],[w3,w4,w2,w607,w208,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_50 : LevelN true stop_T 6 stop_d_6_50 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 126 [5694531742324782407,3438267367046836234,5003745752565170680,2741367310067455831,1306333545997244568,11572322684359451895,12260506238570389367,9184821301471107931,2240550480650453498,16133914756655318772,4752457739592145313,17456514499498102698,310285]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_51 : List (List Nat) := [[w296,w97,w3,w4,w592,w88,w240],[w526,w3,w4,w334,w2,w25,w240],[w97,w3,w4,w334,w579,w25,w240],[w97,w3,w4,w338,w2,w25,w240],[w97,w3,w4,w326,w2,w25,w240],[w296,w226,w3,w2,w88,w240],[w296,w3,w4,w263,w88,w240],[w296,w3,w608,w2,w88,w240],[w226,w3,w2,w464,w88,w240],[w3,w4,w263,w464,w88,w240],[w134,w3,w4,w2,w279,w463,w240],[w468,w3,w4,w2,w279,w469,w240],[w226,w3,w2,w25,w279,w240],[w3,w4,w263,w2,w25,w279,w240],[w226,w3,w2,w279,w240],[w3,w4,w263,w2,w279,w240],[w447,w241,w3,w4,w263,w88,w240],[w226,w3,w2,w79,w88,w240],[w3,w4,w263,w79,w88,w240],[w226,w3,w79,w88,w240],[w3,w4,w478,w79,w88,w240],[w609,w327,w3,w4,w2,w88,w240],[w609,w3,w4,w2,w88,w240],[w327,w226,w3,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_51 : LevelN true stop_T 6 stop_d_6_51 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 281 [18046732368944451445,13527896836725929975,2896807147485973691,2934297615585185362,16308998358000409358,13599664438490088513,3619502471412648892,10055160478100402978,823045393537022923,9391463347880362786,2688659500758513698,18145035818780816142,17452327044942774812,2716197817402156573,13258247533944290574,18094960696087261887,16267916371517498206,13597464259388796465,823045390896315573,2523511256558635046,43166118475139890,16551265734955783543,2441058880665427553,767219087886639134,8074035697446553456,12733590077246845543,13092846132676560576,613]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_52 : List (List Nat) := [[w327,w3,w4,w263,w2,w88,w240],[w327,w3,w4,w263,w88,w240],[w241,w327,w3,w4,w246,w88,w240],[w609,w3,w4,w263,w2,w88,w240],[w226,w2,w25,w88,w231],[w226,w3,w2,w516,w88,w240],[w226,w3,w516,w88,w240],[w226,w3,w579,w2,w88,w240],[w226,w3,w2,w507,w240],[w3,w4,w610,w263,w2,w88,w240],[w3,w4,w263,w516,w88,w240],[w3,w4,w263,w579,w2,w88,w240],[w3,w4,w263,w579,w88,w240],[w3,w4,w263,w2,w507,w240],[w3,w4,w325,w2,w469,w240],[w3,w4,w325,w516,w469,w240],[w3,w4,w611,w516,w88,w240],[w3,w4,w334,w579,w2,w469,w240],[w226,w2,w88,w231],[w3,w4,w325,w2,w246,w88,w240],[w3,w4,w325,w516,w246,w88,w240],[w337,w3,w4,w2,w208,w88,w240],[w3,w4,w334,w579,w246,w88,w240],[w337,w3,w4,w334,w579,w25,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_52 : LevelN true stop_T 6 stop_d_6_52 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 263 [171737005792365392,12514830032695106311,6817125592659213979,3971603944811957179,17430250971391451019,16479377883974670381,4048156522450053301,12962962698294976331,7785435258651719100,382839099176265227,7054240003456184867,2171263207390437406,14248463143200469472,3482699242902306998,7053515010415403810,12708650037672009758,6300546417294467248,2442526761591460389,536837263979656802,776026854549250864,1228007017761416721,33496253905707238,5448119402477847842,15385104598263619227,13223376970876582875,11886970226269487588,1904]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_53 : List (List Nat) := [[w3,w4,w326,w2,w246,w88,w240],[w3,w4,w326,w2,w246,w506,w240],[w340,w3,w4,w326,w2,w25,w240],[w340,w3,w4,w2,w208,w506,w240],[w3,w4,w334,w2,w246,w507,w240],[w336,w3,w4,w334,w2,w25,w240],[w336,w3,w4,w2,w208,w507,w240],[w3,w4,w2,w239,w612,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_53 : LevelN true stop_T 6 stop_d_6_53 := levelStep_fast (nl := 362) (nx := stop_x_5) (decHints stop_P 25 [10360300008102712576,11886970222712905584,4467946431]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12)))) ++ (((stop_d_6_13 ++ (stop_d_6_14 ++ stop_d_6_15)) ++ ((stop_d_6_16 ++ stop_d_6_17) ++ (stop_d_6_18 ++ stop_d_6_19))) ++ ((stop_d_6_20 ++ (stop_d_6_21 ++ stop_d_6_22)) ++ ((stop_d_6_23 ++ stop_d_6_24) ++ (stop_d_6_25 ++ stop_d_6_26))))) ++ ((((stop_d_6_27 ++ (stop_d_6_28 ++ stop_d_6_29)) ++ (stop_d_6_30 ++ (stop_d_6_31 ++ stop_d_6_32))) ++ ((stop_d_6_33 ++ (stop_d_6_34 ++ stop_d_6_35)) ++ ((stop_d_6_36 ++ stop_d_6_37) ++ (stop_d_6_38 ++ stop_d_6_39)))) ++ (((stop_d_6_40 ++ (stop_d_6_41 ++ stop_d_6_42)) ++ ((stop_d_6_43 ++ stop_d_6_44) ++ (stop_d_6_45 ++ stop_d_6_46))) ++ ((stop_d_6_47 ++ (stop_d_6_48 ++ stop_d_6_49)) ++ ((stop_d_6_50 ++ stop_d_6_51) ++ (stop_d_6_52 ++ stop_d_6_53))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_13 (LevelN_append stop_l_6_14 stop_l_6_15)) (LevelN_append (LevelN_append stop_l_6_16 stop_l_6_17) (LevelN_append stop_l_6_18 stop_l_6_19))) (LevelN_append (LevelN_append stop_l_6_20 (LevelN_append stop_l_6_21 stop_l_6_22)) (LevelN_append (LevelN_append stop_l_6_23 stop_l_6_24) (LevelN_append stop_l_6_25 stop_l_6_26))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_27 (LevelN_append stop_l_6_28 stop_l_6_29)) (LevelN_append stop_l_6_30 (LevelN_append stop_l_6_31 stop_l_6_32))) (LevelN_append (LevelN_append stop_l_6_33 (LevelN_append stop_l_6_34 stop_l_6_35)) (LevelN_append (LevelN_append stop_l_6_36 stop_l_6_37) (LevelN_append stop_l_6_38 stop_l_6_39)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_40 (LevelN_append stop_l_6_41 stop_l_6_42)) (LevelN_append (LevelN_append stop_l_6_43 stop_l_6_44) (LevelN_append stop_l_6_45 stop_l_6_46))) (LevelN_append (LevelN_append stop_l_6_47 (LevelN_append stop_l_6_48 stop_l_6_49)) (LevelN_append (LevelN_append stop_l_6_50 stop_l_6_51) (LevelN_append stop_l_6_52 stop_l_6_53))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1280 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w4,w32,w245,w2,w88,w240,w243],[w97,w4,w32,w2,w88,w240,w243],[w260,w4,w32,w2,w88,w243],[w47,w4,w2,w53,w88,w240,w243],[w47,w4,w53,w88,w240,w243],[w4,w245,w2,w25,w53,w88,w240,w243],[w4,w245,w25,w53,w88,w240,w243],[w97,w4,w25,w53,w88,w240,w243],[w4,w2,w53,w88,w469,w240,w243],[w4,w2,w25,w167,w53,w88,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 465 [18171896392790657867,1384318548896554434,14043928113580959251,4332013930308313443,10055268454608594466,2456217057523809405,7625654874503084897,7149780226227215773,2172463341573661638,6980894023966855819,16072812368508141238,12963201697546023984,6778781251354914494,7416279658615714790,15259258098529962891,15616188517057026231,1424943151213984793,14298171513159498782,356132346585161235,1716408809234185276,8006870512672861966,9076441409593800186,16073781817371229579,13238260046519737648,4556629854668191224,17429278533946711579,2260639576850653460,14313554940473570801,13247540424053551571,5578223486090087928,6995893761347622498,17755362048547578822,4337861875256925603,9034896093943106338,1615278667162553227,6999181218129797902,15696816338516736891,3729515480973633065,13246812625868366390,10044359453861001176,17372179598803372902,6338457978467251798,7381232353015632614,7146205728233372559,7125082397562770995,7017856603510937185,7162690773597502561,60]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w4,w2,w25,w167,w88,w240,w243],[w210,w4,w2,w25,w88,w240,w243],[w260,w4,w2,w25,w53,w88,w243],[w4,w53,w88,w469,w240,w243],[w4,w25,w167,w53,w88,w240,w243],[w210,w4,w25,w53,w88,w240,w243],[w260,w4,w25,w53,w88,w243],[w241,w47,w4,w2,w25,w88,w240,w243],[w241,w4,w2,w25,w88,w240,w243],[w47,w4,w2,w25,w239,w88,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 417 [11356861769485180991,4278258357604844534,1612890927952965985,7750429295132854518,6658205579753176094,11212746335400879708,3128704080377833133,11357300243105737515,12967618278261103974,2932514602323338812,13102766900838052142,11174259312370955736,5697140450547839279,356187610863242769,13599857345693837855,10029068559024902374,1014665740955464678,17502899038318197606,16242152573951403652,7053031171976204646,6935368700031120993,11314150844598684541,1751888117845066742,7827087609069266454,16608003707972762686,13246817557083726785,7189551087949961400,15260057456180859425,7727961518072765801,16312669391469034526,1013839941195606193,1891757109329783654,13741580374281772302,16599729539155826286,7162671652171333299,13383249414610446191,13124882148026116825,15336547132986536630,1293067613927378420,7360275295382937830,2202003868199820879,3324828592496444]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w4,w2,w25,w239,w88,w240,w243],[w47,w4,w245,w2,w25,w88,w240,w243],[w47,w4,w245,w25,w88,w240,w243],[w47,w97,w4,w2,w25,w88,w240,w243],[w47,w97,w4,w25,w88,w240,w243],[w47,w4,w2,w88,w469,w240,w243],[w47,w134,w4,w2,w88,w240,w243],[w260,w47,w4,w2,w25,w88,w243],[w241,w47,w4,w2,w88,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 441 [7618641116144684365,7017477920765660669,10331651316621745969,13165751194915051743,6855013392196219570,17397298919186507372,17834085903804473206,1396451668060106630,795768078644701759,2117204019234311037,2158925101857645014,1306439162448162644,7089343659420137398,1427235434666549838,4344648790767002566,15616433814852739894,1255166618911830375,17755362048547579775,5648237381835726225,13495963976527143522,1294418884092454417,7053073997427336038,7386174407957678859,9725067431178532491,4352391449587609830,2168027347947888118,1294246662522342422,3895977939156820790,1294337075912829427,13131952146506563814,15615822129281198007,16226021403901519380,7018321319066041185,1306358527051346731,1230320224162506254,14264796612535914575,10061596520797162438,356032199203463665,7020758544690517233,15616433825551311201,12752803399199559271,7839868029553600241,8063400117524504054,18334126531338575358,8063401215611469594,25801200126]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w47,w4,w2,w88,w470,w240,w243],[w471,w47,w4,w2,w88,w240,w243],[w47,w4,w2,w239,w88,w240,w243],[w47,w4,w245,w2,w88,w240,w243],[w47,w4,w245,w88,w240,w243],[w47,w4,w2,w88,w474,w240,w243],[w472,w47,w4,w2,w88,w240,w243],[w47,w97,w4,w2,w88,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 448 [7944876849980197819,795838757763638070,7360245968967962470,4329672377231173039,1229027634187768310,17753866719779144294,9293132096917431825,875411834166058486,5425636230236082534,7143332281563866811,16129120785864723211,16129322065583087215,1590878807468324831,17821271018517249046,12656555284452312349,15109852791958354680,2160337157969393599,1152356102730092469,3702294321864949719,2266750907894658657,2170043966789874167,14107076265863126429,8897830771670847251,2476899478198798111,14539624446847786140,2277820817743809017,1941566774616117719,7038869164107260383,10745017316496783023,2121747822233110978,2097869155689391662,11252559391954509158,2782141685624337052,13195437627825807839,8427965662746797236,7545332641081970918,13899863709411664351,1207639874604703587,2769005031240884070,15459556931939677750,1612502390179437927,16361125223602027361,16583615699405315568,2765788949755421633,15259254600846586342,1085881834272241847,4367713714665427915,2736903305487621436,2670419235307480006,4352199028259972668,3935548]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w47,w97,w4,w88,w240,w243],[w260,w47,w4,w2,w88,w243],[w241,w47,w4,w25,w88,w240,w243],[w47,w4,w25,w239,w88,w240,w243],[w47,w134,w4,w88,w240,w243],[w260,w47,w4,w25,w88,w243],[w4,w245,w2,w25,w246,w88,w240,w243],[w4,w245,w2,w246,w88,w240,w243],[w4,w2,w25,w246,w88,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 434 [15328317216164270310,17658377396936939513,14543179206395097680,14199605337555139027,17767253160136948771,17482289827677806481,9162099494884908433,17658340295664137835,17522115485606375248,12750448048713364129,4679915392067374610,11671564554225187359,16084099340159348961,893414825065839441,7353993321136135948,17753578816643582495,891930845252642333,17859227422052892902,1306442393299318438,16620246830804350902,7088210948093290225,1038764771833236813,16129232486801434146,17897832003485656612,1306442394487613107,7090542620210345910,3343879536216063806,16226020546194577839,1500007311836150628,7354769486231614990,1336265232039181179,13310986175552120398,7687414083442811384,7980013390675766251,16639652072074391062,14931133655518963697,6701626535398743550,3174475838346289167,2161674026245749007,10445651899461059302,14944903021973420019,2157474828395922127,8205325616014757639,5589234082930291393,13463997990846920269,8035818956556477657,7017476916932370279,7089279781187772966,6658205579753165102,102950492]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w4,w2,w246,w88,w240,w243],[w241,w4,w245,w2,w25,w88,w240,w243],[w455,w4,w245,w2,w88,w240,w243],[w97,w4,w245,w2,w25,w88,w240,w243],[w97,w4,w245,w2,w25,w240,w243],[w4,w245,w2,w25,w474,w240,w243],[w4,w245,w2,w25,w469,w240,w243],[w4,w245,w2,w469,w240,w243],[w134,w4,w245,w2,w25,w240,w243],[w260,w4,w245,w2,w25,w88,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 413 [67570886532665181,6744985922836631389,15186803152100941158,2818682786190627061,2189530499109602291,16614045236773937631,3971595847146115313,1109733757568598722,7369892242091315449,10444624654622419215,17415250981584579681,7364162497626724125,13247540420341020211,16583615805291549912,16608003707972795121,17537692199010089713,4282763137288402717,5490938786118184734,4340527888122985523,14544889438126984495,17502056533615391683,4326564867680132983,14047777401484348732,17734598298103401267,7352983022703418870,13650937368796186172,1026382967866273968,13496086642282089227,7147406892744295155,8205296173492202737,5185427635710923071,795786092190525551,12912015720690953782,13525634299184069552,16190690573239499700,797386805806571059,16360256047483839294,14294772757902897331,16269456747349992291,7809768502446935392,12837650828632154337,3128641968169967792,1367318778122330987,1382799371587701659,17372183052870054367,717867550305727445,795964989739769334,13120528867]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w473,w2,w25,w88,w240,w243],[w475,w4,w2,w88,w240,w243],[w4,w2,w25,w88,w273,w240],[w472,w97,w4,w2,w25,w240,w243],[w97,w4,w2,w25,w208,w88,w240,w243],[w97,w4,w2,w208,w88,w240,w243],[w4,w2,w25,w208,w88,w240,w243],[w4,w2,w208,w88,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 349 [805752055512923803,16192098063414588134,4481280517325159985,7402681161543826284,5457023592572198497,1023640084305628091,16192661498293861899,13023197034126724657,3797866770580878523,6981506530810772270,4499622927425199918,3329251629950962462,4337894477101982475,13477917109690020255,3703674260523070395,14294619500896258827,806672868575403875,7145791821628980326,16085751651238714684,4333528073532995441,2206002180614012006,4364536348345252924,4340400656427541446,15260680175080300429,13463997991933994196,11485235569418309481,15272575045917403386,2748011868263162086,14297568907502883558,11329997409212065221,17770531007793712285,15857048033370896064,13905381084089912617,16102371925454026262,15258824561764231793,17393305896865905704,13906006417524013085,2157902425854054246,15626381361685685832,49400]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w97,w4,w113,w2,w88,w240,w243],[w260,w97,w4,w2,w25,w88,w243],[w226,w2,w25,w88,w240,w243],[w4,w263,w2,w25,w88,w240,w243],[w333,w4,w2,w25,w88,w240,w243],[w226,w2,w88,w240,w243],[w4,w263,w2,w88,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 303 [14296912572380318589,5425544214829212003,17564854564121124156,4495191551297074065,4482404802011802466,1382938905947599627,17372183121589600735,3595192723172275157,9180132502558935995,12818195276441572859,11185171138774511840,7678371718823349070,13106335185817791887,3509680002694001120,5425601346041375806,3508501245696101307,9358247352028041571,7722313725441676902,6338457991974247435,12732207678028923359,807001072404749872,10188199209742343085,3128651269643899238,2182850935700286251,17743168829551590323,12912014414034289693,3596600061094736048,8655338718681602910,14115138087581431267,13527041674151508918,16378252865954362548,805635470644207792,16360256056074036030,179]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w4,w267,w2,w88,w240,w243],[w4,w267,w88,w240,w243],[w270,w4,w32,w245,w2,w88,w240],[w270,w97,w4,w32,w2,w88,w240],[w270,w47,w4,w2,w53,w88,w240],[w270,w47,w4,w53,w88,w240],[w270,w4,w245,w2,w25,w53,w88,w240],[w270,w4,w245,w25,w53,w88,w240],[w270,w97,w4,w25,w53,w88,w240],[w270,w4,w2,w53,w88,w469,w240],[w270,w4,w2,w25,w167,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 442 [13527576655309786043,1288956707002338123,4481329285823337649,16192095829994025441,12759228856524811797,5409137839284992944,16190969655175721185,13668619559451696657,13142082292241317310,5120021819888751796,1374497367439732959,2366186467347962914,16995210745197236769,13246886889409866715,15449741317023193272,8133234069087592736,15219087064922382118,15847001519873483360,3321607796556553195,1120165922465587788,2990916894000740538,1212077986998522066,10082393996852452126,12892640164331641835,11597306401271013150,16264782978965958881,2495267671571669233,3279148054291276171,2270341315833753810,10511291635650912038,18157365652461653296,10051343314062373087,2468218110274994399,965478011198649585,17449699790855152146,16995210745143681754,10055268474302491611,1013913075044110717,1004621652804317795,1084567199491076696,15847000653750653477,1087072763810368491,5457038642363037882,17371951525298055346,2157829119787796765,16077307674830238313,16078750317484648593,17464416415832092545,17878710880834865181,59171944282988017]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w270,w4,w2,w25,w167,w88,w240],[w270,w210,w4,w2,w25,w88,w240],[w270,w4,w53,w88,w469,w240],[w270,w4,w25,w167,w53,w88,w240],[w270,w210,w4,w25,w53,w88,w240],[w270,w241,w47,w4,w2,w25,w88,w240],[w270,w241,w4,w2,w25,w88,w240],[w270,w47,w4,w2,w25,w239,w88,w240],[w270,w4,w2,w25,w239,w88,w240],[w270,w47,w4,w245,w2,w25,w88,w240],[w270,w47,w4,w245,w25,w88,w240],[w270,w47,w97,w4,w2,w25,w88,w240],[w270,w47,w97,w4,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 488 [4592630091627098943,11217658425521432099,3062974473352223661,15447934072101110239,2387238382346572320,3128630453151588110,989750389729553195,7699389250078863583,12876555160453456086,17450165287328280790,2741893867717703437,16995436605002685990,12892657219156503515,13407088139066010478,10026743550192264744,7823279364333182450,15847624095001677350,16097590078484503531,9286294327988660096,10511156477693529591,16125171391575214077,965497417303731585,13668954891222065682,9036093380683021758,7370455190614150027,1004533708585308685,2461763459408065223,17503554369992664589,13568426812332243229,11217734981385748703,16081264249043070363,1066345044936175505,2158101796643533026,2157811478862701305,2161023090348200474,13568426813859237706,15689083212899166991,7138892544693184954,2387578941106762017,2158035738817896927,3534805306476770041,2299402007378779953,17843788538292597265,13672857797725751837,7362772816161062334,10961182282640149323,15616181274821997346,1306148484588251319,3436169678495030769,17573628629561237266,15136831027821142539,16995454674932981536,12818968706905467867,10055268178874913972,1308843305069384317,16126300795929501169,6470400880000]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w270,w47,w4,w2,w88,w469,w240],[w270,w47,w134,w4,w2,w88,w240],[w270,w241,w47,w4,w2,w88,w240],[w270,w47,w4,w2,w88,w470,w240],[w270,w471,w47,w4,w2,w88,w240],[w270,w47,w4,w2,w239,w88,w240],[w270,w47,w4,w245,w2,w88,w240],[w270,w47,w4,w245,w88,w240],[w270,w47,w4,w2,w88,w474,w240],[w270,w472,w47,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 497 [12892639215401823051,3612198839068111214,17524124217890406158,17483247197345075769,11664316566443074294,15141578994098310696,12892639555365232416,1292921146533920190,3607747562216563506,2243508577145331187,17573365027946963553,11664194566949407648,13669516831795232553,3612202873808403902,16713107398167411215,3228167998788278031,12817239035481356274,13669024101644088501,7402593201152256814,3612774272049753983,16078624223968427202,5832738838661965745,5470707975291277794,10025595453287648251,13776352522197840351,5456975307004911089,2531180440365480779,18090937557957943858,9165356085916073392,10061315045547085614,15069363061464617183,17635880589522050544,9199479643577506589,18090707982377619966,2251480868808547248,3684279923355464151,13407000521494753825,14701434461787758840,12749986370119135327,5331803518863743759,6854159347609094594,15934349958413339840,14721084132894908316,1374092529056636747,3618556397751308850,6857233746385302719,3225175878967622848,14001960209089731740,12892469770081675721,3919456271279906606,18213269505238113779,4331885096001270432,1228960495224021517,2377546280027078882,10025328404203714146,12763784264609341682,14765928723704603828,603365044179170]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w270,w47,w97,w4,w2,w88,w240],[w270,w47,w97,w4,w88,w240],[w270,w241,w47,w4,w25,w88,w240],[w270,w47,w4,w25,w239,w88,w240],[w270,w47,w134,w4,w88,w240],[w270,w4,w245,w2,w25,w246,w88,w240],[w270,w4,w245,w2,w246,w88,w240],[w270,w4,w2,w25,w246,w88,w240],[w270,w4,w2,w246,w88,w240],[w270,w241,w4,w245,w2,w25,w88,w240],[w270,w455,w4,w245,w2,w88,w240],[w270,w97,w4,w245,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 461 [17352598199778143195,3613211472860822529,13894214046645461235,14760563110414323481,997562699902602253,2648643387930574431,139842348973887245,17302773469958688799,10516027523326747137,5461823791263772898,16082972586220028127,14754023624416373425,17481929210423938556,14712557253706255696,13669237188249616607,2189135386372914622,11664078253924780925,1584366298799937019,8139991473578796578,14728506978743348187,7089052180879105996,2414477556167965986,17429539643373592865,15790203177017502749,16995436479493430251,7055992102084340619,10055307556947371553,2168133434787375631,16252125625565930082,2158155585338339943,15243591788689044138,6408638953833230032,17298127479488704527,14005062077305250304,13555257785992815298,8943571353450176290,17144407927384043747,7402876259105955538,12474987842513728911,14407850965419666843,1302432691474305503,7935520522813989219,17077921034351850001,17496152675628093421,69118981441531024,1124590320031954319,14004209260823271664,14411380128305062594,16339723492493369906,17014020092026019617,11664090355810353858,18166957599514287973,1005024958266207195,14000366768666763049,13245665062819082946,17550773184003356632,2387491076083697933,3611075406241185638,129895441855]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w270,w97,w4,w245,w2,w25,w240],[w270,w4,w245,w2,w25,w474,w240],[w270,w4,w245,w2,w25,w469,w240],[w270,w4,w245,w2,w469,w240],[w270,w134,w4,w245,w2,w25,w240],[w270,w473,w2,w25,w88,w240],[w270,w475,w4,w2,w88,w240],[w270,w472,w97,w4,w2,w25,w240],[w270,w97,w4,w2,w25,w208,w88,w240],[w270,w97,w4,w2,w208,w88,w240],[w270,w4,w2,w25,w208,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 356 [17329636123768212299,2159686084740264711,3739308054647999805,2157471438747737587,17514019370246119290,5827432400678499298,3806068539133992496,2369752263542821343,16482821357456662003,3481527938815560500,1368001336760537630,2346902213990620657,3517561046461971887,13021242102480429859,4027540827377099966,16361827117934174142,17757622681709360313,16384326758646813191,2936873705590272544,2453321165774659809,11184341006418714267,7078565639042229118,12901456383717691363,2743295503041672372,3797347155081834850,801161064054120238,3518213689421270323,3013434957762966707,13969920656010425138,5696362971447583540,17352600327885476409,3174981439086935144,2581089377609371934,1005627339792616845,1122786992570032041,7562450703173361877,14683074131965978255,3174980755105672132,2365095633316846509,1303283165241315807,1648894767991786483,460285766433]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w270,w4,w2,w208,w88,w240],[w270,w97,w4,w113,w2,w88,w240],[w270,w226,w2,w25,w88,w240],[w270,w4,w263,w2,w25,w88,w240],[w270,w333,w4,w2,w25,w88,w240],[w270,w226,w2,w88,w240],[w270,w4,w263,w2,w88,w240],[w270,w4,w267,w2,w88,w240],[w270,w4,w267,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 319 [15047106626547665935,7562123667720595696,17932224915100017167,17995482579285691584,14026757850888129728,17443049218471693820,2581089377609371961,16080340868356972018,15623740401412810401,16072761974942543400,2943059169379773328,15327070191738513037,5832391188706132464,16628391200535481651,2764710897152437817,2157990709735005682,5529378052602225402,13463997976590306236,3181440267109786809,3128648324117942751,13829132139082443563,14683082662494723873,11212746121970760644,3679760360074720173,5434484840834584801,15182161150900220702,14043101513327005232,4315768062648163126,13021236608411831086,287721515644085433,16954903933469059915,16999764007892765515,11190120234195236019,5625527403697359691,16954854223380354019,1289132629660789579,2175767614798999819,1505]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w476,w3,w2,w25,w88,w240],[w3,w4,w2,w53,w88,w477,w240],[w3,w4,w53,w88,w477,w240],[w47,w3,w4,w2,w88,w477,w240],[w3,w4,w245,w2,w25,w477,w240],[w47,w480,w3,w4,w2,w88,w240],[w47,w480,w3,w4,w88,w240],[w480,w3,w4,w245,w2,w25,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 356 [12963835332509859531,9712131405989200364,10147136688877674072,16505286716409369055,3524155667137437233,13022077488604721384,14780234184380167344,122407517626047351,16275729441838989711,6126474323655217233,13149211186391621136,15933155963912150535,16275778172549530081,13022124299721448964,12746594831955177648,2167362083878877953,17086076849996935174,4629782601164447771,12685244873011618167,14048293599488586576,16275858427500495333,126050070325891414,5900648096680138048,16174546416662758323,4628295138126356912,13149211158031238208,1360146392831394071,137473827369312318,16653891271639863086,4504691571297885712,524603870064981985,6566501285583192132,78533404227856987,9183363504]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w274,w3,w4,w2,w88,w240],[w3,w4,w32,w245,w53,w88,w240],[w3,w4,w32,w2,w167,w88,w240],[w274,w3,w4,w53,w88,w240],[w3,w4,w32,w167,w53,w88,w240],[w241,w3,w4,w32,w2,w88,w240],[w47,w3,w4,w32,w2,w239,w88,w240],[w3,w4,w32,w2,w239,w88,w240],[w47,w3,w4,w32,w245,w2,w88,w240],[w47,w3,w4,w32,w245,w88,w240],[w47,w97,w3,w4,w32,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 449 [1972141130786765787,4749078903574712400,2167894149031790110,7473264062611987956,6594879583081096315,506400955576027812,16212147150415585088,2316046769481387584,11820301981269341796,17326578395057456568,2157470995194043933,4901120378945142814,13238258201899701314,16275760570952007309,1706870985797934622,16500659019046053950,2739987904485285393,16070825496321308682,16086865596924162289,1027067272435339233,13237803494771266081,1945643118161672295,4254389415891247632,12804987665359446496,13149119344027137137,412180016863010919,5118133108130446602,284253747654455776,504967354029646350,12804779494081683207,31648637610509313,8890217823836507655,13284352993532078006,34550198431674533,1459731442727519551,2307050987623416098,1171015367399865154,720762867563233602,131630]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w241,w47,w3,w4,w32,w88,w240],[w47,w3,w4,w32,w239,w88,w240],[w3,w4,w245,w263,w2,w25,w88,w240],[w3,w4,w32,w245,w2,w246,w88,w240],[w3,w4,w32,w2,w246,w88,w240],[w241,w3,w4,w32,w245,w2,w88,w240],[w3,w4,w32,w245,w2,w469,w240],[w134,w3,w4,w32,w245,w2,w240],[w3,w4,w2,w25,w276,w88,w240],[w3,w4,w32,w2,w208,w88,w240],[w226,w3,w32,w2,w88,w240],[w3,w4,w32,w263,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 462 [4289034023758968320,13449544136117693424,12278501597855292931,7473198075254726909,549539784417478267,4262922992827188999,5772237057606885904,12689828252029833924,19986586245479169,173307750315484676,4268011361231610026,8072428562292801968,17326775075519865344,792663581741760285,6560540702047887435,6291651877067090523,16068896397341688247,441390421823785201,306372818302340618,13234490901534926368,4765107480690361713,4784446532839564806,5335841748411263498,2594606031980412974,2315659510348138311,459484995147990896,11820436259126883940,2513024262803785144,8575487139251700768,13284227485516505616,16725906252687063180,16581692967667663024,16740135632012609057,2171262996026812416,16607982082319233760,767222014677848096,3468621982045679643,9570227075904512]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w3,w4,w2,w481,w88,w240],[w476,w3,w32,w2,w88,w240],[w3,w4,w32,w245,w2,w477,w240],[w476,w3,w2,w88,w240],[w3,w4,w245,w2,w477,w240],[w480,w3,w4,w32,w245,w2,w240],[w3,w4,w32,w245,w263,w2,w88,w240],[w3,w4,w245,w263,w2,w88,w240],[w3,w4,w32,w245,w2,w88,w240,w288],[w290,w3,w4,w32,w245,w2,w88,w240],[w3,w4,w32,w245,w88,w240,w497],[w447,w3,w4,w32,w245,w2,w88,w240],[w447,w3,w4,w32,w245,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 360 [9502980075947778536,5766016964846465166,16239542518030253824,13298206500943291831,9273166849831240165,9665259291869087852,16717617251002162680,12889335264378415136,12734930864218440880,8432709664525690293,17294669399242840949,12826854272214806301,2184781014825994732,12819811151338427363,3739534239236773344,1022657685347231006,1011627793590722129,2370617456490476661,1945680072675121930,4103259756260492127,10607470307581129141,5900649756990956910,13899044347881790286,16070244308156150329,11255420098270465952,3649078733452764147,2383611209522029070,13921909582585929796,1309041576778284857,2469373433474060304,4903895742460142108,2341075553777]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w3,w4,w32,w245,w2,w240,w487],[w260,w3,w4,w32,w245,w2,w240],[w473,w3,w32,w2,w88,w240],[w572,w3,w4,w2,w88,w240],[w535,w3,w4,w32,w2,w88],[w3,w4,w32,w2,w276,w88,w240],[w3,w4,w2,w276,w88,w240],[w447,w97,w3,w4,w32,w88,w240],[w3,w4,w32,w2,w498,w88,w240],[w3,w4,w32,w2,w279,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 410 [5859467794382725350,4674487859458120705,2531912230124777508,2478668800641471507,1155668175167285913,57141506304090335,2162261848246599883,18091509918073316,12739414534715737349,16163507054135673868,5053573273441541730,496526539939307550,2180270114646402590,10655549986640388576,360358621866770656,8891865321152185349,13284363536194234294,8377260653469239813,1306333545135989872,7357582233311815308,9808261711683528192,777893192607211078,10133942615751455199,8083712810975250242,2315413355750366064,4759812234226852896,4043988494628163906,2756057679580044835,4767277601171577870,4702336569497301799,15815475455821168193,13284354582867492731,17366688471894728485,1446234038907379757,153478708084230388]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w3,w4,w32,w488,w2,w88,w240],[w3,w4,w2,w25,w239,w53,w88,w240],[w47,w3,w4,w245,w25,w53,w88,w240],[w47,w3,w4,w2,w25,w167,w88,w240],[w47,w3,w4,w2,w53,w88,w470,w240],[w3,w4,w2,w53,w88,w470,w240],[w471,w3,w4,w2,w53,w88,w240],[w47,w3,w4,w2,w239,w53,w88,w240],[w47,w3,w4,w2,w53,w88,w240,w489],[w47,w3,w4,w245,w53,w88,w240],[w472,w47,w3,w4,w53,w88,w240],[w447,w47,w3,w4,w53,w88,w240],[w47,w3,w4,w2,w167,w88,w240],[w485,w47,w3,w4,w2,w88,w240],[w47,w3,w4,w2,w53,w88,w240,w487]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 497 [9635461439669626806,385561069705734747,1009404455723209024,18263225699765012283,17325470929024676935,4733758694325956653,8089595241042499332,17316356215746806896,8097522657960939565,435524300848391284,6560066508594211366,8102102039459310592,396367278911660144,225796212361556053,1949505596639871502,13020440886121267599,11221205686817961136,16155013319057351648,8863892895677314160,1016972250880800580,12256290251511788591,3311279382858168123,8924903205738639440,16136448000609057755,13284362716755259410,17369891785213755861,2370024005266845506,1012675640454033652,9249133627315025671,765895697694383936,45704958953070084,13238258199583392228,16068917073721121677,4823954540928779538,16231331578893779169,8155446334097867504,9236302706685464583,15808839837877808624,11614212873512541051,13304837469168860495,5124368450068437893,4759812518756773959,16073559005485994719,13219600948792261394,1041536603234794243,5782790216100355392,16429309975677034254,3310182207308108289,16225889676256609489,1028]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w260,w47,w3,w4,w2,w53,w88,w240],[w3,w4,w25,w239,w53,w88,w240],[w47,w3,w4,w25,w167,w88,w240],[w47,w3,w4,w53,w88,w470,w240],[w3,w4,w53,w88,w470,w240],[w471,w3,w4,w53,w88,w240],[w47,w3,w4,w239,w53,w88,w240],[w47,w3,w4,w53,w88,w240,w489],[w47,w3,w4,w167,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 385 [7715303930577825570,1359879216111224050,6921583710766678316,13004718580864614562,4901919720607254339,2368958353046222704,8072428572098585090,13149209528277119200,11941395020139094119,16157508585057710192,7061963161095766963,2322500626212317726,9262218227998918174,5118060537387694939,425047010888925255,11736414327809662470,16141514523770467040,2657156903053848692,266803171630103008,2208489939501704782,11664356174322344416,15815475325329681930,18324920581711126395,17591868678641072157,12949894274919453229,7074578532326977299,16105485742145741535,1306352548667373858,13293460050118841265,1673953376668179333,11795213499156848407,4643458039584617402,13239936048071307323,16297953401968129981,6596790350159749855,16431604011518588344,2370023982246407952,3665669709791178228,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w47,w3,w4,w167,w88,w240],[w485,w47,w3,w4,w53,w88,w240],[w210,w47,w3,w4,w88,w240],[w490,w47,w3,w4,w53,w88,w240],[w47,w3,w4,w53,w88,w240,w487],[w260,w47,w3,w4,w53,w88,w240],[w3,w4,w245,w2,w246,w53,w88,w240],[w3,w4,w2,w246,w53,w88,w240],[w455,w3,w4,w245,w2,w53,w88,w240],[w447,w3,w4,w245,w25,w53,w88,w240],[w3,w4,w245,w2,w53,w88,w469,w240],[w3,w4,w245,w2,w53,w469,w240],[w503,w3,w4,w245,w2,w53,w88,w240],[w3,w4,w245,w2,w25,w167,w88,w240],[w3,w4,w245,w2,w25,w53,w240,w487],[w260,w3,w4,w245,w2,w25,w53,w240],[w3,w4,w245,w25,w246,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 481 [3395331159131907643,527816121339737015,16072800693857269518,4297047513785824802,3311943625040360178,3665848690507015795,12282154505467338232,8787101501512886784,8576857009325486815,6863626962691665979,4259846741236520004,4630861631139227142,4268117475960577918,12948476878740763114,12967593960223968291,14064161807807492831,144722986836090784,13094457239985133425,1505097209357472133,10034267613872360331,12268633185163686623,16068908900760543249,13261025552940212018,17294998981584301557,135390649276175405,13239932965371306555,1235187168703789095,7575862722908236304,16294918422919189745,895942552016138000,7040853485414587163,6771195008984004333,1991640370355347898,2427446037053542203,17003187561612631835,6192514559672204032,72386076023325109,13925958204194636511,32701609945607673,13069374703777022124,12733002275210875585,15399408641427042484,122082880338402213,1945584726125030462,3581858905269858738,4818664616046509851,1062579881194160569,1175368389984952135,4905627001384263424,4254157543788528667,1131513896169584]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w3,w4,w245,w246,w53,w88,w240],[w3,w4,w246,w53,w88,w240],[w241,w3,w4,w245,w25,w53,w88,w240],[w455,w3,w4,w245,w53,w88,w240],[w3,w4,w245,w25,w53,w88,w240,w288],[w290,w3,w4,w245,w25,w53,w88,w240],[w3,w4,w245,w25,w53,w469,w240],[w3,w4,w245,w53,w88,w469,w240],[w3,w4,w245,w53,w469,w240],[w503,w3,w4,w245,w53,w88,w240],[w134,w3,w4,w245,w25,w53,w240],[w3,w4,w245,w25,w167,w53,w88,w240],[w490,w3,w4,w245,w25,w53,w88,w240],[w3,w4,w245,w25,w53,w240,w487]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 501 [18033221110814695983,11950967043185947693,1949503387208199982,12739902788465179,1945584841827221941,6770086709911612652,7185039889847793318,14407630406023512078,13448792723722838966,12745228564396248739,266340453156587267,144729544017984286,4539693502504981751,6151639693260792245,1037998880140132096,13898124554990748256,17438547715013353738,5971663241420653613,3310497827770092992,17497660983653376021,794428097078870594,11027802951801767435,122079935710945034,121615895911923831,8890670969455247886,6593944956232054710,3310321690938545592,3310239381907505221,6126310920618647909,2314852567753248539,3414343566249059792,3406962286204951394,15400724523952560882,5971667559213833125,16110833754563795496,17317148788635073106,17416012396263253293,5971492318650484013,7124682713187298813,795865444527894528,1011789684662609414,2315602639513063596,4978711827132647942,746290382212112388,14923522958570928025,7633694775459426849,7124414239939711711,14208279645512471473,10380410535525003492,1224997851593904297,4899952875763032799,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w260,w3,w4,w245,w25,w53,w240],[w473,w3,w25,w53,w88,w240],[w475,w3,w4,w53,w88,w240],[w535,w3,w4,w25,w53,w88],[w3,w4,w2,w25,w278,w88,w240],[w472,w3,w4,w2,w53,w469,w240],[w3,w4,w25,w278,w53,w88,w240],[w472,w3,w4,w53,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 332 [2455609766717649119,12731679738010231519,16076041268944871968,1313940520024747842,16430734391671249906,16149417744634945025,424602820598177377,7485107806639512478,2181468341737219102,2163667377934476000,16149417744631195174,16187027906258542177,4630791408454737472,4782934700073469486,1027010620454060202,308219997711314416,1010784529695142468,7729318752927703775,9158914658573953835,2189056686816172801,11219005595875740491,2463562462752803259,9269076975487974243,7362805332504328283,17294969219070756667,1459420327672051245,6574694714761822498,1184693475622122208,11971102301149860064,16149384759282491422,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w3,w4,w208,w53,w88,w240],[w97,w3,w4,w53,w88,w469,w240],[w503,w97,w3,w4,w53,w88,w240],[w3,w4,w53,w88,w469,w240,w497],[w296,w3,w4,w53,w88,w240],[w3,w4,w25,w167,w88,w240,w497],[w3,w4,w25,w53,w498,w88,w240],[w3,w4,w2,w25,w53,w279,w88,w240],[w447,w3,w4,w2,w53,w88,w469,w240],[w447,w3,w4,w2,w25,w167,w88,w240],[w3,w4,w25,w53,w279,w88,w240],[w447,w3,w4,w53,w88,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 481 [440867034418816652,10511267587342426720,11665549693483105124,14567564657294716400,4283046646228743208,8890141020132717490,8597377703137216123,2442408882188316699,720752520007977746,5787606352721044191,11984887488215777829,8897811095115246592,12427489681176484742,689719661338632720,8924745916277086922,7124457881175489499,13986788605674675085,4474070142664380962,1954597563951608242,12948325025849500383,13094415721473228478,1418669220388804371,15056066729592196126,12837723923858502379,2166763615228796440,17484137583895260692,3311311500000106285,4756999968037487623,6849461627802844123,17470626840703252518,7124428696848115501,16290119353418990126,2684953799227944432,16087211049194306316,8277395310570976370,1275195091537112565,1346877224799138527,3896421975267934507,7722397025260277313,6849461627802844123,3310851553988294694,16317231635955132241,8277406388139273712,8924764556952350506,16150490479681133435,2306572182769896944,3310861656550072603,2540838391758643127,9308869464498732]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w447,w3,w4,w25,w167,w53,w88,w240],[w447,w3,w4,w25,w167,w88,w240],[w447,w210,w3,w4,w25,w88,w240],[w226,w3,w2,w25,w53,w88,w240],[w3,w4,w263,w25,w53,w88,w240],[w3,w4,w2,w25,w167,w469,w240],[w226,w3,w2,w53,w88,w469,w240],[w226,w3,w2,w53,w88,w240],[w3,w4,w263,w2,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 447 [1387917544306774034,16434813472697881311,17294403180266432096,15505315322082247719,13164628601297297964,1026823097243930150,1004908223195202114,13276149074054030060,9360269804512708021,1045504401536895078,13267078799016835131,5775910537072872947,459502847360377605,765712566531263243,504468282916958361,774402536983787328,6946246493868261934,283913215317549664,361695599466361056,267690652955983876,7061944275787973134,9636500043089028538,27220268803024398,3316992243318424166,14916401219628822555,6126329453690428960,13065035988275758000,2317246191198461699,18281716736567128096,6582957652410325037,14653511678069267805,2718122179150199645,7843976270460672987,7088672459520323766,16072931837445257871,3310622777885456194,6281955656343429814,9430370691282858719,4265533567086691591,17302868439580467133,11460336188655777314,11653729632731602427,14334965808191224251,3310822123096906496,1005991719818648]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w3,w4,w263,w53,w88,w469,w240],[w3,w4,w263,w53,w88,w240],[w333,w3,w4,w53,w88,w469,w240],[w3,w4,w2,w167,w53,w88,w469,w240],[w3,w4,w2,w167,w53,w469,w240],[w3,w4,w2,w167,w88,w469,w240],[w3,w4,w2,w167,w469,w240],[w485,w3,w4,w2,w53,w469,w240],[w210,w3,w4,w2,w88,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 477 [2765216815712528310,9430267829621065144,17301423455101558794,4256500888957814551,2466658702224741637,2519383959956226560,6968822393480372662,15486456553820005888,11797643036242697125,14335204067098886313,17489779668991832176,10589003116698454061,8890140997296423647,8597377703137216123,10304712581447739136,723270159148589585,376988474769469600,506235902448640597,901528182492311031,13124317160307428037,10511233263050305377,4298076395883177432,12790070306944562106,3310623167570722305,16625971617596103,13021704121931248187,9910912488958899376,8464566011143258281,3310623880463713648,1117700864507764888,14997021948382319327,17736008880010259045,17451370448422987298,15683181089668897053,9430432073356650917,10583207747386726945,16076480334655390978,16089441667922208626,2851587156914283922,107834937997008929,5412870555580948283,13518594325701413643,12907932623659228681,265721833464049844,16578349651228922591,12935146313814682144,9009543771790849]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w3,w4,w2,w246,w88,w469,w240],[w490,w3,w4,w2,w53,w88,w469,w240],[w3,w4,w267,w2,w53,w88,w240],[w3,w4,w267,w53,w88,w240],[w3,w4,w2,w284,w53,w88,w240],[w3,w4,w2,w284,w88,w240],[w503,w3,w4,w2,w167,w53,w88,w240],[w503,w3,w4,w2,w167,w88,w240],[w503,w210,w3,w4,w2,w88,w240],[w134,w3,w4,w2,w25,w167,w240],[w3,w4,w2,w167,w246,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 398 [2765216816778922854,11529231584386914474,123573495336021488,16069883753209535262,5102849310001298,10583178849535787522,9430304879186292217,4264560199625415469,5407498772923800337,17583287171799819,3310675329950281959,8924760638340486569,5465975196925787099,4474253318657805179,16165091312948744168,14496519383802583745,15834125856536285264,15815475841451416443,1104190661649240539,8155438386906012352,8924968010672876544,15815475839847095163,16734839368825288315,16110552314063753231,6781403851718000738,17329317849663476447,505448874878155053,10583210680528514055,16068892862326582778,6944749296444401810,8094946898244897442,2310945888885457120,16117290194904677056,11062160857720950162,2738441538979414024,11556801934017732778,8955277214457283584,43066677011030132,521135664998363195,12738482054861508369,61119426993]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w490,w3,w4,w2,w25,w167,w88,w240],[w3,w4,w2,w25,w167,w53,w240,w487],[w260,w3,w4,w2,w25,w167,w53,w240],[w3,w4,w25,w167,w79,w88,w240],[w3,w4,w2,w25,w167,w246,w88,w240],[w3,w4,w2,w167,w246,w88,w240],[w241,w3,w4,w2,w25,w167,w88,w240],[w3,w4,w2,w25,w167,w88,w240,w292],[w293,w3,w4,w2,w25,w167,w88,w240],[w3,w4,w2,w25,w167,w240,w487],[w260,w3,w4,w2,w25,w167,w240],[w613,w3,w2,w25,w88,w240],[w3,w4,w2,w25,w53,w286,w88,w240],[w3,w4,w488,w2,w25,w53,w88,w240],[w3,w4,w488,w25,w53,w88,w240],[w3,w4,w2,w25,w285,w53,w88,w240],[w3,w4,w2,w25,w285,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 414 [3355989892205194050,3310686747060351711,1459167597269429224,17457099710356198111,8891725442374050605,13284352960749782966,11736373129653561925,16068920384803598448,306563705578848914,12745257330102370884,16100042033007194339,12186173858552607138,8284141779529915818,16143766389966969644,12682612502771019249,4282938032649612785,9884820894127145531,13764305440788575152,4252436003119357822,10583229052628182943,3310783453589089062,3040738891020021850,7065692804247057132,3310392745686732448,1414938511019102385,145983118399701008,3310394508382577471,7349992543287452282,16078584710267120162,2398780264724769810,2180283964041197233,4481615021253902027,2184777151136662500,2405730622340541938,17587800750433975052,7623770493430196525,13284354886276200059,1446007354179555493,13064953295391359266,17800196339415253682,6650792232920801581,57276633672903206,8102733580361143007,12974315303717597227,117833156216502]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w3,w4,w2,w496,w53,w88,w240],[w226,w3,w25,w53,w88,w240],[w226,w3,w53,w88,w469,w240],[w226,w3,w53,w88,w240],[w3,w4,w167,w53,w88,w469,w240],[w3,w4,w167,w53,w469,w240],[w485,w3,w4,w53,w469,w240],[w490,w3,w4,w53,w88,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 417 [13817817501192338703,2717274357874684178,1984726977578836703,16078326839358664178,1085844565669315426,8156637620227222301,1311430924158778225,16734913381356616478,12819529717788673456,16149460240781181413,16717617159188127329,2171262927307335680,6603889374623281632,16583857307822086922,4253125270107991553,1045365332329607904,17751782497410277408,13095239423851473453,6596466718983706035,15633724939630767538,12685693330861973467,13115047459885628195,9635493596532996967,11736110151751494235,11736115246639853580,2441016123395744287,7074990525138345986,7088672838810034735,13429009037658356895,268707148037072341,16085465897407495072,12889050542690775218,2466630245378404642,16172491330737725472,16581697363708481648,2585099325543458337,6597131028957093918,3224822584455534683,12830214043652567775,1018866447942201896,1235641316607443515,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w3,w4,w284,w53,w88,w240],[w3,w4,w284,w88,w240],[w503,w3,w4,w167,w53,w88,w240],[w503,w210,w3,w4,w53,w88,w240],[w3,w4,w167,w246,w53,w88,w240],[w3,w4,w25,w167,w53,w88,w240,w292],[w293,w3,w4,w25,w167,w53,w88,w240],[w3,w4,w25,w167,w88,w240,w614],[w490,w3,w4,w25,w167,w53,w88,w240],[w490,w3,w4,w25,w167,w88,w240],[w3,w4,w25,w167,w53,w240,w487],[w260,w3,w4,w25,w167,w53,w240],[w613,w3,w25,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 384 [13672286069226058216,61757058759636919,8205841089180040155,17429277033139199758,16085483501761053229,13670603765718062258,17429315953417191527,747057346668155693,5993723905800647600,2738441991136623360,1169543925327431096,17559570278509314338,21161147907111469,4251545063767127990,13405705774263509520,7074981494164426243,18397040847971606286,17811506341141666077,3310773800895185010,4252436949969854331,11181861402908537776,2860594708356969183,2878155244471973791,12889056958346329860,12889200076295712252,12872452900611310322,1244127291014783923,14640621915467809858,16434812870684700987,17294403180266432096,11181859679806571559,2454781201089946348,3310430405307801830,1233424665947472299,10097984068459016927,2612672810264539362,16073885978944759296,17365918843382406066,16430734391671198247,16149417744634945025,424602820598177377,30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w615,w3,w4,w25,w53,w88],[w490,w210,w3,w4,w25,w88,w240],[w3,w4,w25,w53,w583,w88,w240],[w3,w4,w25,w53,w286,w88,w240],[w3,w4,w25,w285,w53,w88,w240],[w3,w4,w496,w53,w88,w240],[w47,w3,w4,w2,w246,w88,w240],[w241,w3,w4,w2,w25,w470,w240],[w241,w3,w4,w2,w25,w239,w88,w240],[w241,w3,w4,w2,w25,w239,w240],[w241,w3,w4,w2,w25,w88,w240,w489],[w241,w47,w3,w4,w245,w25,w88,w240],[w447,w241,w47,w3,w4,w25,w88,w240],[w241,w47,w3,w4,w2,w55,w88,w240],[w503,w241,w47,w3,w4,w2,w88,w240],[w512,w241,w47,w3,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 441 [16149417744631195174,16187027906258542177,4630791408454737472,2370019452791439902,9363585823225746468,16343835441931072482,8368405382321152944,4765847317317399474,8924764547827253569,13269397866583915483,2874191506777987973,3310394707313341151,3399288490700120635,16607982082812297508,506560793164646944,1449597516780940784,13623107543849115969,4317610549051583406,2715919331735111403,3043206016953951666,1288657460085334048,2450023218286761742,4318220022617190881,5765653412985200042,12685564760204999687,14041981465371880947,8572529012582521698,9635629224924451295,8072486255465274203,4336387763487168240,10715384079510173506,16069882246399766537,12745365504535962818,12817275523122212355,12281584145823382275,7183539905886894848,3311195414276809974,1980508445190331244,2588545238263448287,18261943910820285938,2378219133878705197,881630182092243888,17583505197706784241,13601679132122463277,17417041397057072625,949696308876930093,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w241,w3,w4,w2,w246,w88,w240],[w241,w3,w4,w2,w25,w88,w240,w616],[w241,w3,w4,w25,w88,w240,w497],[w447,w241,w3,w4,w2,w25,w88,w240],[w447,w241,w3,w4,w25,w88,w240],[w241,w3,w4,w2,w88,w469,w240],[w503,w241,w3,w4,w2,w88,w240],[w47,w3,w4,w245,w2,w25,w470,w240],[w47,w3,w4,w245,w25,w470,w240],[w47,w3,w4,w2,w470,w469,w240],[w47,w134,w3,w4,w2,w470,w240],[w47,w475,w3,w4,w2,w88,w240],[w3,w4,w245,w2,w25,w470,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 445 [14042326623872443963,7359935956959228855,266189471741769343,1224627262756690718,13986775872577122994,2429236674105647538,7722295810338120362,7722314558612728619,12278619110546022834,3310738968708907234,1006187881899934237,5417316614158070413,12698744165266819851,17338869570712245251,17294400919468457261,3238616609868172589,11062160857720947663,6944869554043351048,12948004157310435842,49735188795809539,14042166396162274565,11577107599427921417,3311184340174506506,16077292126934335661,12731874823207259090,5781218601306004404,409869374143530320,17301430123562397856,12826558534453878061,265722912306450515,3342337243403519522,2337491834918411938,13495892851481121054,446457818791328665,65023900138897531,11838316782610940272,4773820328719615136,3822149467623000898,15194864653744802195,1945833412778712846,16070197845187887925,3770732544270860770,13598]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w47,w3,w232,w2,w25,w88,w240],[w47,w3,w4,w263,w25,w88,w240],[w47,w3,w4,w2,w617,w88,w240],[w471,w3,w4,w2,w25,w239,w240],[w3,w232,w2,w25,w88,w240],[w3,w4,w2,w25,w239,w88,w240,w489],[w348,w3,w4,w2,w25,w239,w88,w240],[w47,w48,w3,w4,w2,w239,w88,w240],[w47,w327,w3,w4,w25,w239,w88,w240],[w47,w97,w3,w4,w25,w239,w88,w240],[w47,w3,w4,w245,w2,w25,w239,w240],[w47,w3,w4,w245,w25,w239,w88,w240],[w47,w3,w4,w245,w25,w239,w240],[w472,w47,w3,w4,w2,w25,w239,w240],[w472,w47,w3,w4,w25,w239,w240],[w47,w3,w4,w25,w239,w88,w240,w497]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 444 [6614604071238830956,12746594939588066048,7328960928079339267,13091997493594841118,135739124337024517,8959640500721287726,2466658686098192208,9635493211589535670,4268009158257320027,157064282888406784,559980959920687506,16872180179372751701,505448824392145793,432629338160095790,16072785979318873594,16870737101672281058,2306883288414490112,7784121074772098763,16141744163324552448,9939464366125493744,6188894018735067360,76317437862220318,12877674983608893938,17443008374192135954,18232791064168787501,3312182011152430863,3313491401188964254,16347863456711630798,8087128178151317262,8087145582000333535,266189239711548127,18015207036928342789,8336409544496573997,17506300168036544576,7376665244726148909,11542145332655635370,16347871131585413855,17500846512380276982,18293017998117514744,16122655745486479321,15122791642092666098,17560572902737128945,17598783122837551964,278971591368445712,4464263765467016691,279065113343024976,13385506487045927160,1009339236843803571,2427686743395950651,7070898462261945952,2470510127976456718,278963971354268187,10]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w447,w47,w3,w4,w25,w239,w88,w240],[w47,w3,w4,w2,w55,w239,w88,w240],[w47,w3,w4,w2,w239,w208,w88,w240],[w47,w3,w4,w2,w208,w88,w240],[w503,w47,w3,w4,w2,w239,w88,w240],[w210,w47,w3,w4,w2,w239,w88,w240],[w47,w3,w4,w2,w239,w88,w469,w240],[w47,w3,w4,w2,w239,w469,w240],[w47,w134,w3,w4,w2,w239,w88,w240],[w47,w134,w3,w4,w2,w239,w240],[w47,w3,w4,w2,w239,w88,w240,w511],[w512,w47,w3,w4,w2,w239,w88,w240],[w47,w3,w4,w2,w25,w239,w240,w487],[w260,w47,w3,w4,w2,w25,w239,w240],[w327,w3,w4,w2,w25,w239,w88,w240],[w327,w3,w4,w25,w239,w88,w240],[w97,w3,w4,w2,w25,w239,w88,w240],[w3,w4,w245,w2,w25,w239,w88,w240],[w3,w4,w245,w2,w25,w239,w240],[w472,w3,w4,w2,w25,w239,w240],[w3,w4,w2,w25,w239,w88,w240,w497],[w3,w4,w25,w239,w88,w240,w497],[w447,w3,w4,w2,w25,w239,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 505 [14041943327119981314,872295210231598888,9008288895464239375,12947914075545661552,13200118669018858499,4651279686099689699,12979144344777800462,4178935266372475683,1242413040366486968,9211059649261750023,16078200250190992311,17325449118951883539,16086871075445559085,13083025035757572066,8364275214707453955,4464496454563474928,16408053848591228896,15563087772153606689,17561245646470208347,4464107032492339517,12759745664271465345,8337292864702648563,266187392587597575,4465054302142636091,1431892909179681697,4464106335578357115,16089705598167398081,8102105153011427760,12699572271521526495,12764894450797392146,4465267619572986179,4463106675456210913,17294866487712969490,4256185475931406893,13615810710932091406,14992783266356014578,17307964419057138511,14041975194254787133,2740013108669058567,16072791849468396984,17311256563215828930,17317471161425256304,16160362279654661165,8140014293828367680,11664316389312063247,13515933567655288485,4464109267701399739,17370120928947340466,16123517729874329373,4837955636526184898,233612076952462303,46740023549246964,5433032316228784863,16069049882306553419,2539454192846897459,17450925047883375620,16074106494172271632,2507491303408730931,2427738364981192735,4769823443741547,4692769447909330722,3128616498360165343,271]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w447,w3,w4,w25,w239,w88,w240],[w3,w4,w2,w25,w239,w208,w88,w240],[w3,w4,w2,w239,w208,w88,w240],[w503,w3,w4,w2,w239,w88,w240],[w210,w3,w4,w2,w25,w239,w88,w240],[w3,w4,w2,w25,w239,w469,w240],[w3,w4,w2,w239,w88,w469,w240],[w134,w3,w4,w2,w25,w239,w240],[w3,w4,w2,w25,w239,w88,w240,w561],[w562,w3,w4,w2,w25,w239,w88,w240],[w3,w4,w2,w25,w239,w240,w487],[w260,w3,w4,w2,w25,w239,w240],[w47,w3,w4,w245,w25,w88,w240,w489],[w47,w97,w3,w4,w25,w88,w240,w489],[w47,w3,w4,w2,w88,w469,w240,w489],[w47,w134,w3,w4,w2,w88,w240,w489],[w47,w3,w4,w2,w25,w277,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 460 [144413371064822374,2243579925440176399,13164629478189442088,304856030849470710,17735443271765963822,17939301724699096608,4463325120572072415,306875842916769635,13186578457870721021,12683176971943748531,17429116598182166003,5693639593134367549,10963456988453489408,16070853237444944024,17311256563215828418,64743660863892983,3737717213424052774,1009289032318038028,3737742364072195874,2741367310062194957,9093857306644355224,12750603072665679221,2456101027024461571,517355104599285761,10380412373793454972,8225550972051763209,3108119200511625019,91161618150395755,12844812659599794027,11212556702394148386,17447227535234367648,1159733937201751101,1081430450568391424,2613177598021181991,2370582714415523506,2493757435360455775,17442707580907495695,1222359106640015632,4259774463596373682,4655649944758069008,1207311162850347456,4890698364424492033,4890853204857659910,11834889465707642359,4261444157144568304,9138048913750487104,17468144643152408945,17442459714267012653,4464113121577034813,188997540]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w47,w3,w4,w2,w464,w88,w240],[w47,w3,w4,w2,w25,w346,w88,w240],[w348,w47,w3,w4,w245,w25,w88,w240],[w47,w274,w3,w4,w2,w88,w240],[w47,w3,w103,w2,w88,w240],[w47,w3,w4,w2,w88,w508,w240],[w47,w3,w4,w2,w508,w240],[w47,w3,w4,w2,w152,w88,w240],[w47,w3,w4,w2,w152,w240],[w47,w3,w4,w2,w88,w298]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 344 [13939047535211183356,16941392860292559399,1984905535762955227,1256909884218521739,16077307176703745815,96465727618288963,3333753620544561723,4890645390081881015,15883683449668886284,15815370698967956242,1721183199155876328,5652555036693879582,4890696005543985179,1041431968219913039,2198286093905944603,16239562310799090148,8684594976498376513,4304928825450758583,8863200489795552592,6043554028893745158,13105887431181221441,121851445790619581,16437718493941331205,4747179402741874785,13220463908067824607,17573076180908977667,1259600966115053101,3836486607772337640,15815370698548277988,4989409907025277928,16247580501108228577,2180678862925553283,16662911491518608865,16725838926343700912,1578579940851719745,26478320191140894]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w47,w48,w3,w4,w245,w88,w240],[w3,w4,w245,w267,w2,w25,w88,w240],[w47,w3,w4,w509,w245,w2,w88,w240],[w47,w3,w4,w245,w2,w246,w88,w240],[w241,w47,w3,w4,w245,w2,w88,w240],[w47,w455,w3,w4,w245,w2,w88,w240],[w47,w3,w4,w245,w25,w474,w240],[w47,w97,w3,w4,w245,w25,w88,w240],[w47,w97,w3,w4,w245,w25,w240],[w47,w3,w4,w245,w25,w88,w240,w497],[w447,w47,w3,w4,w245,w25,w88,w240],[w47,w3,w4,w245,w2,w55,w88,w240],[w47,w3,w4,w245,w2,w88,w469,w240],[w47,w3,w4,w245,w2,w469,w240],[w503,w47,w3,w4,w245,w2,w88,w240],[w47,w134,w3,w4,w245,w2,w88,w240],[w47,w134,w3,w4,w245,w2,w240],[w47,w3,w4,w245,w2,w88,w240,w511],[w512,w47,w3,w4,w245,w2,w88,w240],[w47,w3,w4,w245,w2,w25,w240,w487],[w260,w47,w3,w4,w245,w2,w25,w240],[w47,w3,w4,w245,w267,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 490 [8104978366497506271,8211826760320344176,11835552040729040452,307391425253602333,2613024426119222239,6144078243705476063,17313249233649090039,17696118433438228309,13498377952663283005,33000689321107201,10335939531967225669,2584792768729268291,8102006503850913020,9601098537340386800,4994686313956312091,4677593240189682100,4464445184815088669,148139206810551541,1953155146642833893,121988474797964784,17601638812060004532,5117247296708017421,13321893176871371188,14602818297934365105,13570436315726590392,4463546891954418097,12833884702537554726,17298346175838831617,17375841596764636221,1208023388432167485,6431948783414961119,16090046312035366000,4464564453488308323,7367314374741804386,12731874831834345904,16173962768112262068,1955674126732837296,13094393897993485779,4463069093428312261,17416575638274382710,8078196857756457776,6059098451591689589,16160133684429262423,11906945227501355441,5136227951340879989,17416280694928441783,11105306512941518349,1228930862113839963,4257084113669714354,1966318367180697915,14141322584750159643,16083333263641689593,17298620167283085923,4908293690092691757,8434607825859189531,14284845202305668447,15437763379615089375]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w3,w4,w245,w267,w25,w88,w240],[w47,w3,w4,w509,w245,w88,w240],[w47,w3,w4,w245,w25,w246,w88,w240],[w47,w3,w4,w245,w246,w88,w240],[w47,w3,w4,w246,w88,w240],[w241,w47,w3,w4,w245,w88,w240],[w47,w455,w3,w4,w245,w88,w240],[w47,w3,w4,w245,w25,w88,w240,w288],[w290,w47,w3,w4,w245,w25,w88,w240],[w47,w3,w4,w245,w55,w88,w240],[w47,w3,w4,w245,w25,w469,w240],[w47,w3,w4,w245,w88,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 510 [9454475090326470155,8575106099718449545,521853936253952991,3681012363822120176,5772779453680017153,16091394811387698958,600069097499013491,7354363756883150597,6593456781777075040,2314909513464874424,4994210589641036767,7206236270781020933,18330740950863952550,23912539421210173,17005660294117252869,15952721708343091180,12634635399736552918,2136728943316311536,1953155357168607706,13159280014822686194,17451715802419015681,4259951945703196477,8133566283073579579,14101398508074676283,13131206129933857726,4464547033291687523,766661125954723751,12683367158247301792,15352210387964768835,14947449201772844653,17514267107960962549,17326438328181629488,12636238583772938300,7353098218682186481,2451047873560119210,4881179660048008706,2739912746005820128,16079314257351794442,3526537577082136179,17299227781415517680,17452402790471034685,8113788049110628157,445275856369569909,6952264481949742416,8073441596960941574,16101500337070828023,144624262263668835,17301551540885041330,13092633041308046359,9502437001920630949,10426028858200297729,17578357548152878457,441949995685401683,4463096960723330656,565149920260136]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w503,w47,w3,w4,w245,w88,w240],[w47,w134,w3,w4,w245,w25,w240],[w47,w134,w3,w4,w245,w88,w240],[w47,w134,w3,w4,w245,w240],[w47,w3,w4,w245,w88,w240,w511],[w512,w47,w3,w4,w245,w88,w240],[w47,w3,w4,w245,w25,w240,w487],[w260,w47,w3,w4,w245,w25,w240],[w47,w473,w3,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 485 [17339034901169061360,12826830109849638973,3311641566413164720,100168851412886095,6271149278849466400,524395621245911479,12251398139057406478,144422433311127296,6271707048972407794,17500800158292210951,33001844202561637,13149209228130846532,46646074326515815,17301424601391235514,16097583887105965357,16076475153447497952,16079826498346777955,1948380809780114755,144801565513080688,16203776503239565775,6971306201359278688,14961621662604960207,1366629166415286817,278997945443396198,7914546559883292918,2428035731385441115,2315170231597732369,11574357009792627168,16069010862387748608,11989157819027688067,2769781885532074874,797421236988304219,9339188706121995,12252782080599819231,15581875135071903504,17451499699979551232,16290665621114180400,13768932436277768193,2165653808030617389,2455078558827494897,7785328942736169931,4925585743454146112,459477413898072155,4774449199364178982,2106080]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w535,w47,w3,w4,w2,w25,w88],[w47,w3,w4,w25,w276,w88,w240],[w47,w473,w3,w25,w88,w240],[w47,w475,w3,w4,w88,w240],[w535,w47,w3,w4,w25,w88],[w472,w47,w97,w3,w4,w25,w240],[w472,w47,w3,w4,w2,w469,w240],[w472,w47,w134,w3,w4,w2,w240],[w47,w3,w4,w617,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 340 [153162254864528171,4659987203394055164,5334056792454680590,4629751269417459876,13124052462931960288,549539784417508199,1306333548290918151,2171262847209053787,16599707362644729435,137956140089476641,2163713571047989822,3039373541186077158,2171269546757971998,7196767880801576416,16190251403743059998,11845630597912005443,11539918105679380548,409958781722566666,795812297548526000,312227083136383819,3102400298520617524,12684202885278613728,10688260248133808133,2307039556511227913,2207298309480653542,16581730129201334016,135774319206096385,1577520647]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w472,w47,w134,w3,w4,w240],[w447,w47,w97,w3,w4,w25,w88,w240],[w47,w97,w3,w4,w2,w55,w88,w240],[w503,w47,w97,w3,w4,w2,w88,w240],[w512,w47,w97,w3,w4,w2,w88,w240],[w47,w97,w3,w4,w208,w88,w240],[w47,w97,w3,w4,w113,w88,w240],[w47,w97,w3,w4,w25,w88,w240,w618],[w47,w97,w3,w4,w55,w88,w240],[w47,w97,w3,w4,w88,w469,w240],[w503,w47,w97,w3,w4,w88,w240],[w47,w134,w97,w3,w4,w88,w240],[w47,w97,w3,w4,w88,w240,w511],[w512,w47,w97,w3,w4,w88,w240],[w47,w3,w4,w2,w25,w498,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 485 [16145932822660974336,135704619476246544,12803772421729805982,774649102233575169,449784286594682839,16091386706903055856,17600145517503250787,4463130168949727056,2233860913822433318,6926289034154099124,18022183916423280155,1945630860562614589,309242472897376690,4632028875012653600,47853359092285968,1091032546055171594,7601680251819075,5889691122721349529,8396316883920860752,28111724955829327,765653743971602977,795729897139003552,4994584462148653209,28855441453751074,2315097190037062246,17911905366621224992,2369070014669011005,2667568698416103456,12829069101470465522,13065110745443747137,434112595495437313,7473642226385291786,1306357184493630904,1960097618134736934,1950651667791852578,1972825200036353042,2162293114971627302,4900102478068552671,13348089718154223712,12278501574887469280,2742976276017666867,1171555194234015904,12804779631467185168,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w47,w134,w3,w4,w88,w240,w497],[w47,w3,w4,w25,w498,w88,w240],[w47,w3,w4,w2,w25,w279,w88,w240],[w447,w47,w3,w4,w2,w88,w469,w240],[w447,w47,w134,w3,w4,w2,w88,w240],[w47,w3,w4,w464,w88,w240],[w47,w3,w4,w25,w279,w88,w240],[w447,w47,w134,w3,w4,w88,w240],[w47,w3,w4,w2,w284,w88,w240],[w47,w3,w4,w79,w88,w240],[w47,w327,w3,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 389 [1955091700927017540,2863646963424829472,4463544493320550539,1157499987259564249,899553875602718194,8272368720428187874,4463598197095428722,1183076788377756377,1447083604846652915,4464113121601404404,10655236854273794041,2590751873446183119,16231997660855139537,738009881306706112,1275158876361139252,4290676156525177659,4256248141054023441,13741536588720029921,12948941753837211315,4259869451074712504,16095323780777550815,15792649306378413330,13271194279058594683,11808199777065261957,2360491639960380341,16068880954535580705,13320376094767656656,17504662654862656949,18087545874717305405,1264143572016426253,16081916564315274203,13668954559835278274,13670603790766030263,2319934761632029,12961711588977841119,121851445790619581,2180278910657486622,17590521281774071814,1042725044940301381,1040869018266491648,17374251509163574331,4677678397]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w47,w226,w3,w2,w25,w88,w240],[w47,w333,w3,w4,w25,w88,w240],[w3,w4,w2,w208,w88,w469,w240],[w47,w226,w3,w2,w88,w469,w240],[w47,w226,w3,w2,w88,w240],[w47,w3,w4,w263,w2,w88,w240],[w47,w3,w4,w263,w88,w469,w240],[w47,w3,w4,w263,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 503 [7785328942736169931,265964168391703432,6594366836936815583,12747481103986485339,578745682966887299,6144204064352643112,321027002079884322,1450445015116902884,2513184559569700448,2765216816778922784,17338871824118749336,4630175523389536829,5102849309999163,813915388235612674,4252436970770811659,17310523074038017520,7054989585639766589,4463096977696122368,12691179108250091658,14653511677801200821,16748001956197723355,6182648373291381680,3737830726642687824,3656144157379785518,11808397934464988763,13294726571994756538,6919338509629503669,17796569853079969634,3043854670431802941,11219786844678922274,12684114937194462137,3404496876640031153,7066002522973614521,13284354185951573531,12774306414121869557,16076480334686785729,528987796066214819,2573051088176656613,13420147077609291874,1949497581232916992,6968822353212080192,4278694152993115915,15937658794412103451,16080124319388005637,7354141999358998595,17736864620991352682,13430004685145771980,15244445112267180705,2506884250872164353,32]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w47,w333,w3,w4,w88,w469,w240],[w47,w333,w3,w4,w88,w240],[w47,w523,w3,w4,w2,w88,w240],[w47,w3,w4,w514,w88,w240],[w47,w3,w4,w267,w2,w88,w240],[w47,w3,w4,w267,w88,w240],[w47,w3,w4,w515,w2,w88,w240],[w47,w3,w4,w515,w88,w240],[w47,w524,w3,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 361 [4268020811191487232,121626877327921236,11592452368129616575,7366552259655639264,361335571393786383,4772571223917870581,6919334875663441358,7111710619358846818,11739263522874580746,65170315212235404,13107478834506612144,16073870279211734083,8897946356895577219,16091449545731598555,12683858668951573011,2180256920305679895,16653894366476416481,15789086153700093170,15815475841451416443,2167357627592872411,13669516782632195039,6810777103184738228,17655522105463009511,12819599810237509949,9503011930399160253,7998425396317118814,506438698064535873,6593883796015160110,1162338028119779848,504436838964797920,2189280144755187824,8078936427198309856,8686807851921862880,16779140608585433102,17383314086684479089,1843062380053431265,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w47,w3,w4,w516,w88,w240],[w47,w3,w4,w2,w88,w506,w240],[w47,w3,w4,w2,w506,w240],[w47,w3,w4,w2,w507,w88,w240],[w47,w3,w4,w2,w507,w240],[w574,w3,w4,w2,w25,w88,w240],[w47,w3,w4,w2,w25,w493,w88,w240],[w3,w4,w2,w25,w493,w88,w240],[w47,w3,w4,w488,w2,w25,w88,w240],[w47,w3,w4,w488,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 403 [1949623132649913307,16437718496827011552,4747179402741874785,9417789749264954335,16092774688864728952,2167321401944682531,6809750156351307873,16069569006633837535,300401901608762259,8875323672770343940,1135715309217962795,15789202346992334085,16734839310145805179,25682344079728149,8684595375890674655,16136747063130129335,27342514281447634,80922411229251195,13276031873352729604,8150552011680767744,8352166832364019223,10033442786320244494,467208311366648289,12961111340625041328,4466361225838280185,13241926257576763851,1038939548040023228,7351676359417442363,9585558223326882,16088907303577725698,6650796742118149251,8992417424345553996,8102023489877221579,884713295517572907,7712052278982623348,4890723564428929835,12741015331564402434,16101125624546562738,3110617617133473042,9635493211589535670,12743847703520911451,16146004177409016003,8226]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w47,w567,w3,w4,w25,w88,w240],[w47,w525,w3,w4,w2,w88,w240],[w47,w3,w4,w2,w496,w88,w240],[w471,w241,w3,w4,w2,w88,w240],[w241,w47,w3,w4,w515,w88,w240],[w241,w47,w3,w4,w2,w239,w88,w240],[w241,w47,w3,w4,w2,w239,w240],[w241,w47,w3,w4,w2,w88,w240,w616],[w241,w47,w3,w4,w2,w88,w470,w240],[w241,w47,w3,w4,w2,w470,w240],[w241,w3,w4,w2,w88,w470,w240],[w241,w47,w3,w4,w2,w88,w240,w489],[w472,w241,w47,w3,w4,w2,w88,w240],[w241,w47,w97,w3,w4,w88,w240],[w447,w241,w47,w3,w4,w2,w88,w240],[w241,w47,w3,w4,w2,w88,w240,w487],[w260,w241,w47,w3,w4,w2,w88,w240],[w471,w47,w3,w4,w2,w470,w240],[w47,w3,w4,w2,w239,w88,w470,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 474 [3110673720745339712,16430385452374443956,6923194828475090801,2315660136399513094,11515638461217551419,9258000130069823769,8133575711063573936,1291247448032244449,3318734969248547306,13450774080038880225,12876973461095035162,16232167067532276258,9635495458304933297,16078335223279776347,1950355651515535283,1256811158951563457,1949496529968460720,13518041687511485184,16581693502823348992,12771628256369254049,172177886903181794,13100719543725317934,12948627243083555761,1222724256672903603,17560014006490750779,13025500734604385341,4463156545560048161,1994300726391537756,11677617573607621343,8952582955406659082,4251585106742067007,4746578005792506847,12732997457896536062,2035046539790628016,3612938300298116592,1013260299096040966,4463878867937854159,86658031826241420,141407876920902064,13271866549067360795,17415894755490979873,18213646900454326099,4322397906786049085,13993198472170172673,15266924762491802128,1220565800907420082,16113985273329557772,8074341562618610643,13518041687511485186,16072786744930482944,3548261272255332803,62108751]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w3,w4,w2,w239,w88,w470,w240],[w47,w3,w4,w2,w88,w470,w240,w489],[w3,w4,w2,w88,w470,w240,w489],[w348,w47,w3,w4,w2,w88,w470,w240],[w348,w3,w4,w2,w88,w470,w240],[w47,w486,w3,w4,w2,w470,w240],[w123,w47,w3,w4,w2,w470,w240],[w47,w3,w4,w245,w2,w88,w470,w240],[w47,w3,w4,w245,w2,w470,w240],[w47,w3,w4,w245,w88,w470,w240],[w47,w3,w4,w245,w470,w240],[w472,w47,w3,w4,w2,w470,w240],[w47,w97,w3,w4,w2,w88,w470,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 522 [13383332525062687563,4464480124651217051,735176357117292637,1139441758070584287,17477412363744518711,15267010259927823347,3111775208710652168,3225152700090622507,1020579747919936395,3324504313948148001,5841751536552795967,12911542720794665298,13020383355332411171,2572166413363228848,17578380517142844709,4465515620018074290,4256233842413724349,12733000717455199051,17541467822408578224,2189329574498615283,7065980379099886095,361954741363071963,18218150237759879941,17095085871673171261,13518041687511485184,553950051889642752,382822121176014886,7702345072586224,13021037392952284127,3311196556903100592,16123517720704910845,17563262265025574355,6556640544267046432,14468483381366268607,4467359672339378184,4463717952079791118,5418097598062124830,16501395303632145163,15267014723203100672,2463559422259224324,12249969545424797795,17311342122908908032,1081429068169104957,18061139989767785314,361711004437110624,2797825887602791391,11988849033943176159,17736864621084942582,18041691115890020202,4463736808240360032,4463768985277816670,361697553389182862,16347869766228130565,5407428194379777025,2522354299187206587,145245761077380658,4715004737541689168,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w47,w97,w3,w4,w88,w470,w240],[w47,w3,w4,w267,w2,w88,w470,w240],[w47,w3,w4,w267,w88,w470,w240],[w47,w3,w4,w2,w88,w470,w240,w497],[w447,w47,w3,w4,w2,w88,w470,w240],[w47,w3,w4,w2,w470,w240,w487],[w260,w47,w3,w4,w2,w470,w240],[w3,w4,w245,w2,w470,w240],[w471,w47,w3,w232,w2,w88,w240],[w47,w3,w232,w2,w88,w240],[w471,w47,w3,w4,w263,w88,w240],[w471,w47,w3,w4,w2,w239,w88,w240],[w471,w47,w3,w4,w2,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 479 [13518041687511485184,17519618573072662555,7422335836293758269,1011621796482777184,5546802925287776290,13020310524546768704,4463080122533327024,4463121372819030172,173300650597295027,16347786151083081866,1297354315179421697,1201966269035962147,1112407747900678468,17578696015446228789,13374482189378695361,361329354536448011,17298354798988517461,1157672280641289789,17519885712250437904,13019907497483969056,1220488390826569904,1779592700704793138,11388229691379753490,5900593299709637093,16374617531163598622,6944564085626248785,4463083602587617440,13495892851478765629,3612735403378916249,819855710828373610,14653529407423737051,55133065190290959,16140406237108098015,17506581582884761843,18280995942267830077,15811924945025064765,18282274049386507702,746220242542693149,17866869730981914032,1957363652625469245,433383511830492127,17572940256836034566,2315093397838699275,52804850341841739,2752300821110710357,16091711112753700608,13615471349755872707,18299215157327356849,13264190634832105277,4256174068512800243,12684667416564850858,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w471,w3,w4,w2,w239,w88,w240],[w471,w47,w3,w4,w2,w88,w240,w489],[w471,w3,w4,w2,w88,w240,w489],[w348,w471,w3,w4,w2,w88,w240],[w471,w47,w3,w4,w245,w2,w88,w240],[w471,w47,w3,w4,w245,w88,w240],[w471,w47,w97,w3,w4,w88,w240],[w447,w471,w47,w3,w4,w2,w88,w240],[w3,w232,w2,w88,w240],[w47,w3,w4,w2,w239,w88,w240,w489],[w348,w47,w3,w4,w2,w239,w88,w240],[w47,w3,w4,w509,w2,w239,w88,w240],[w47,w3,w4,w509,w239,w88,w240],[w47,w3,w4,w2,w239,w88,w474,w240],[w47,w327,w3,w4,w2,w239,w88,w240],[w47,w97,w3,w4,w2,w239,w88,w240],[w47,w97,w3,w4,w239,w88,w240],[w47,w3,w4,w245,w2,w239,w88,w240],[w47,w3,w4,w245,w2,w239,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 483 [1095464385636458400,813744966164542431,45207218284792651,1174858961912136965,3404140927050070784,3113027557692530637,10588211485198561835,13020505890264066351,16072830005879551152,1529857339853833952,11219786844679246354,351038538623364025,5709993346687771570,2383003585210331362,5544933285340372766,6048363987680428112,15708712996618395744,135916131886292737,13374482189378695682,933335104464703499,12682614164497171679,11530910514001419009,148065869183448031,13374482189378695170,6925183977946173451,17307388415523695106,4196788445103730765,7799895041213673740,3739569661360071966,4633629036711634206,5617401466319802636,1950954887650681440,8078121426482562271,17307682989613723120,13118428003883332413,11554976294907575143,343363363528787184,8138833418036187681,10398235429947047421,351055307496977487,7851765632146349578,17585470087623279839,11592494474210893676,5617974460580319242,6926485915466719168,12677718704446726175,1504106388461919736,3423564864987155952,3737760426584497960,4282928603017901322,16109461580512359428,5617419061451158548,21941540861459297,6718795390060983711,1504062972422484213,18293018144146542073,1504133341111088413,166069226403089917,16087225074859451615,1220773757518168371,12704083923203781343,2656880023385951732,1094644248164322803,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w47,w3,w4,w245,w239,w88,w240],[w47,w3,w4,w245,w239,w240],[w472,w47,w3,w4,w2,w239,w88,w240],[w472,w47,w3,w4,w2,w239,w240],[w47,w3,w4,w2,w239,w88,w240,w497],[w447,w47,w3,w4,w2,w239,w88,w240],[w47,w3,w4,w2,w239,w88,w240,w561],[w562,w47,w3,w4,w2,w239,w88,w240],[w47,w3,w4,w2,w239,w88,w240,w487],[w47,w3,w4,w2,w239,w240,w487],[w260,w47,w3,w4,w2,w239,w88,w240],[w260,w47,w3,w4,w2,w239,w240],[w47,w3,w4,w245,w2,w88,w240,w489],[w47,w3,w4,w245,w88,w240,w489],[w47,w3,w4,w2,w88,w474,w240,w489],[w472,w47,w3,w4,w2,w88,w240,w489],[w47,w97,w3,w4,w2,w88,w240,w489],[w47,w97,w3,w4,w88,w240,w489],[w47,w3,w4,w2,w277,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 493 [3737814302670970794,16070202326655507979,15929317578673878739,16105520941301198294,5474215368011413796,14001122952354060829,6050305596366595295,6698066233166939380,17459877622435489087,17452819729972475103,16092291604779316045,5618298669461534260,3809960957270351763,16132824040080366844,4467556395239996659,3809883922597338957,310175549655895551,17529380996652287199,16097076683946804301,5618597736909502276,4962901153592696740,17604000648505085437,17389769275060629983,16088350951347266893,5618052378622031188,6115788573306576773,5926174103290859003,15370210210064224029,17322216311442265311,16084128822670071373,16163449102673118308,265941411240927040,5617507021050285883,2584998282477756262,2164719656985801149,12817144612553433333,16090522400630294734,5617134644115667680,9677663186900500786,4697835988830974247,9435640517805483231,879039088926287071,5786546231837659377,5994023056429297442,5616574633350131728,765909981502693286,8141118004079605022,1160205627691804431,5616287485973894367,18258964053658505158,16079279695729921552,14057105610935245649,16595188148358680336,1085642254413002511,1086406767492353521,17370192322331676913,13308435626678411184,1229257242904039960,18001977472940437775,14055624517233045777,14761915781408047177,9024634352747540940,1018674612772593442,11662666542622809244,3529278253157086431,1124777369936387872,18217284040916422131,869290720418023245,2386750614238465089,1207574795391497439,1109941528318383105,17831122291796181749,14757260192217466701,13867954404368456482,17358297107480412921,16203896543659554305,17883679006483327180,8421593797706688333,2239329345216819643,5616596575730343953,13267055278382898000,16073365898379746181,5618087562759238260,13911069570349981591,202118064]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w534,w47,w3,w4,w2,w88,w240],[w47,w3,w4,w2,w88,w570,w240],[w47,w3,w4,w2,w346,w88,w240],[w348,w47,w3,w4,w245,w2,w88,w240],[w348,w47,w3,w4,w245,w88,w240],[w348,w472,w47,w3,w4,w2,w88,w240],[w348,w47,w97,w3,w4,w88,w240],[w47,w3,w4,w245,w267,w2,w88,w240],[w3,w4,w245,w267,w2,w88,w240],[w472,w47,w3,w4,w245,w2,w88,w240],[w472,w47,w3,w4,w245,w88,w240],[w47,w3,w4,w245,w2,w88,w240,w288],[w290,w47,w3,w4,w245,w2,w88,w240],[w47,w3,w4,w245,w88,w474,w240],[w47,w97,w3,w4,w245,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 476 [6594967157817545989,4463546476074696832,16184014199886774315,11700460915569659472,2357438625409265888,95988718029581099,7471478405519462741,16072349672840137218,1009936700653178228,1522236657674297362,351038544375780143,6593798477933166002,5617136703264052664,5616134832792663271,4268259393830969112,2378247001156403393,4463667526726612191,12258197194638760893,1301561753709252381,3526555237973291791,14538480619143333087,1302812286012673485,3527004938262205407,1418917220436263580,16292661986427461378,1985148568737309106,2243444563596599040,12833881310631870901,16126842661835438529,510278194455968992,6260203064331128590,3556371345176041523,5617585287866869011,16451743195023401832,6941155725747900496,10520976383631466592,7211634155891778825,14537869323969536608,332194321870937872,9821772526665871604,5807840655141028067,12127623170900688910,16474418823041180772,2612308021018643952,1653306567426196636,13069397598836969557,5354169061201540433,6926360438786552861,8015437627388387551,16203824640882959867,2895677065310107854,4899499541567239231]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w47,w97,w3,w4,w245,w240],[w47,w3,w4,w245,w88,w240,w497],[w447,w47,w3,w4,w245,w2,w88,w240],[w447,w47,w3,w4,w245,w88,w240],[w47,w3,w4,w245,w2,w88,w240,w487],[w47,w3,w4,w245,w2,w240,w487],[w260,w47,w3,w4,w245,w2,w88,w240],[w260,w47,w3,w4,w245,w2,w240],[w47,w3,w4,w245,w267,w88,w240],[w3,w4,w245,w267,w88,w240],[w47,w3,w4,w245,w88,w240,w288],[w290,w47,w3,w4,w245,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 464 [1004781836426563060,13315204142489082766,16091843625370537457,4917679036298280019,17927092650924842366,4896478088025378317,14106575365299396412,1006781981942222328,10155069572040941550,10974700017025283135,16419863739039335487,15968810186874680113,11835979652578981444,11261743744128520516,3569188400376258817,7913398257429056562,115996010792213974,10727346644821449761,3544645289445510641,3527484949192916465,1004831442603806364,1031572375620109342,11259080215472571663,17514217566415459087,12312240621009385805,16073629148712597007,4832156362573149332,4943848591827603356,9574407668403070226,3679218334101081902,4909276818597273053,17447315704882409714,1006757624810770224,1856344041958989598,13518041687511485218,6125967548165767903,5828747564944459527,3809871896878833422,13669348793600237374,440779769443237303,2135222686136254943,10727312007340355594,3310161385324367350,1094641084804231198,10656394514659404067,16509688145191112344,4490421092349398513,17420418023444350175,17526008497381271885,11250045713379222861,15716943452981091740,3527053544496881569,17996455150553252066,3616453812341116720,1090466676259776221,11254762190010928627,4463645812561222684,14756547546375467934,3009265641285242364,156]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w47,w3,w4,w245,w88,w240,w487],[w260,w47,w3,w4,w245,w88,w240],[w47,w3,w4,w2,w276,w88,w240],[w47,w473,w3,w2,w88,w240],[w535,w47,w3,w4,w2,w88],[w472,w47,w327,w3,w4,w2,w88,w240],[w472,w47,w97,w3,w4,w88,w240],[w472,w47,w97,w3,w4,w240],[w447,w472,w47,w3,w4,w2,w88,w240],[w472,w47,w3,w4,w2,w240,w487],[w260,w472,w47,w3,w4,w2,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 447 [17308704824078979481,7090366297854216525,17354706900219897344,17303357672735684941,2769101494001279792,11024827436285207069,1090210718610968913,5616776406934352483,17753666919714583272,7615494771841824,15790099083078857183,3178963414168623995,15658449195769759160,9211069072419997447,13316217970244654007,1963654883454006705,13003263387098894416,25647541990611745,2738296205954561466,16457210630541549046,6971785580530114597,2306439230710882502,327806859560642075,12001143363719201204,5332439961042296390,4674836828996202526,7851188024983499743,434048178908568325,124293201074080266,7349980475779141717,1050709804716785826,18016093977774519323,4756375422389731085,14531323458822216512,7550817083709513512,13969920807407673962,5616017052093162084,1519195426763051786,10454052172036047009,45144167791136265,12541947869516677188,1519120742048997619,153132906137659569]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w47,w572,w3,w4,w2,w88,w240],[w447,w47,w97,w3,w4,w88,w240],[w47,w97,w3,w4,w2,w88,w240,w487],[w260,w47,w97,w3,w4,w2,w88,w240],[w47,w97,w572,w3,w4,w88,w240],[w47,w572,w3,w4,w88,w240],[w97,w572,w3,w4,w88,w240],[w47,w97,w3,w4,w88,w240,w618],[w47,w97,w3,w4,w88,w240,w487],[w260,w47,w97,w3,w4,w88,w240],[w47,w3,w4,w2,w498,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 400 [2171263061365745220,16646118435557767942,5343068260034244608,4612899350430130340,140774893478953538,36865296270630758,9435940352560481551,1103647001675347215,14539041132002545141,3748167304120651257,11263542560500072771,7074738159671439628,5063807270446557726,442519312267233866,11539913303569074694,135739116718285028,2162262312756316014,4746827173758116326,1011442953535087620,2442672841400648965,13962321991217851910,5832636665642021681,5832797165139739852,14847794034793116943,3409500399953830111,689055418108891384,11880214458549530853,7620172268124524019,2162301769060057186,17456835625950059266,1020673080953009282,16082721441348948448,2750431799299485316,3547501819982774988,5616239072834048769,11244376095740124022,5244659161673548956,16438952949616549276,10762141342737]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w566,w47,w3,w4,w2,w88,w240],[w47,w3,w4,w2,w88,w533,w240],[w47,w3,w4,w2,w279,w88,w240],[w574,w47,w3,w4,w2,w88,w240],[w47,w3,w4,w2,w493,w88,w240],[w47,w3,w4,w488,w2,w88,w240],[w47,w3,w4,w488,w88,w240],[w47,w567,w3,w4,w88,w240],[w47,w573,w3,w4,w2,w88,w240],[w568,w47,w3,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 503 [13285754156529030405,2397073062619269125,7522382530184517904,17296516380710969952,6507122024643890493,2768877798466455046,1215982129829644448,4629984288572707856,5832445196311993364,3676308600942186737,14754321002728504755,4702352695732231052,16075966074652149007,13889704947291648660,13239931996819506201,4268020500918930871,14101116831533347041,14100985594040552096,12253181998575513792,14392862009488098272,8105596239839199424,12199674786342814836,4256461549699441887,17295800846492156097,8924927532435095101,13302679338799102939,1441334466899303301,11880215012474208577,14294637190059957282,8124711498096992496,418339917152515840,11284943578044190197,28724057413673202,11965965319927350822,17294343473954201610,2349791161610414669,11104482938895482892,2982754389260471450,7548565267115285260,15034719852375836266,865256452622440972,13961665448316481730,13239935438991593004,1153330830118336551,16310153273462100481,12866141710064492737,16076487835173670389,4255937799141859251,16342468055396056059,3612984548532096561,482]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w47,w3,w4,w569,w2,w88,w240],[w241,w3,w4,w25,w88,w240,w489],[w241,w47,w3,w4,w55,w88,w240],[w47,w134,w3,w4,w470,w240],[w47,w3,w232,w25,w88,w240],[w47,w3,w4,w25,w239,w88,w240,w489],[w3,w4,w25,w239,w88,w240,w489],[w348,w3,w4,w25,w239,w88,w240],[w47,w3,w4,w55,w239,w88,w240],[w210,w47,w3,w4,w239,w88,w240],[w47,w134,w3,w4,w239,w88,w240],[w47,w134,w3,w4,w239,w240],[w47,w3,w4,w25,w239,w88,w240,w561],[w562,w47,w3,w4,w25,w239,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 422 [1019844569097968668,2863646917341868259,2383602241689377666,2383033038229594640,16642216095802910,17310576608258013110,16069893096612051781,2189840298636347300,2192373538616967658,2172339072064709088,4251932075446296592,12817811560543170032,6583706447930852325,4268026727688298526,1220627566379929868,4277903597614031074,1090452751762132754,1018863164515819521,2242266013384056891,5618981748021599784,6980644296467542170,412179981425686139,1306329437201251082,3311872918148014112,5616053622369462898,16130290737732253370,12161339534555872932,12948047802760297100,5616599299052068643,47915746154831675,13114605742377459771,6594879704313264999,12691180180115005450,16878149338767498755,434073668781212593,144801538617575946,16097471314761724127,16103550627377997492,12745006254856824513,16073955859681663913,2450256244855666868,874736864994637023,17476867002045829361,36050695039821]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w47,w3,w4,w25,w239,w240,w487],[w260,w47,w3,w4,w25,w239,w240],[w47,w134,w3,w4,w88,w240,w489],[w47,w3,w4,w25,w277,w88,w240],[w47,w3,w4,w25,w346,w88,w240],[w47,w3,w4,w284,w88,w240],[w47,w226,w3,w25,w88,w240],[w47,w3,w4,w25,w493,w88,w240],[w47,w525,w3,w4,w88,w240],[w3,w103,w245,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 385 [4260983625553521254,16073375703028097248,771486701286458292,1308896510177590018,10533350695971666706,2425859835642912770,2572138201158995441,12758733078520336699,6594880137160669117,147410286667493905,2378185042526712066,2362065126438773983,16317230626246080526,12835577873900981746,13670603767098179875,8994352035689013447,4268038210551181938,12819423486768390674,8812967986955455933,6780913469233164768,8863198131194278376,6864380773934203873,2189283463209922564,12817872558342767544,2162264513194132453,18061230971902370278,7473296293090095917,17613701812030299010,81645408681773901,12889335835805836334,2168252422288317971,11736448875436404406,5425509026458159073,651215223091907424,66232316393813824,6043550204511208567,9254108372665408]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w3,w4,w245,w2,w25,w508,w240],[w3,w4,w245,w2,w152,w25,w240],[w3,w4,w2,w152,w469,w240],[w3,w4,w245,w2,w25,w88,w298],[w3,w4,w2,w88,w469,w298],[w3,w4,w245,w2,w25,w278,w88,w240],[w48,w3,w4,w245,w2,w246,w88,w240],[w48,w3,w4,w2,w246,w88,w240],[w48,w3,w4,w245,w2,w469,w240],[w48,w226,w3,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 386 [10995594911880060427,17364558512672803220,16434533635329100877,2185165372868779776,2739514892468577104,16429308168424359352,8071229944287780720,6043551303790043671,8890642367306334787,5616250985520170934,14186057694921744700,13819261433766026756,13284354876403531714,415702754944657989,3110602264684184799,2612162916776939073,13123069360975699712,16073039473484528487,17501124826144577732,9084014564741258317,3194289352480957680,5620168044604837365,13033229647191478235,505183557566352895,16113895779026925086,12698808445749431988,5616235078782869585,7116250826362978348,8584492033966252558,11024894673298328320,7124602586274708224,17438988821600344837,16166615506999082061,2201052618607889089,7790805901784959947,9606715133661251692,14186094632568221726,16551265734956883592,2441058880665427553,122910]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w48,w3,w4,w263,w2,w88,w240],[w472,w3,w4,w245,w2,w246,w88,w240],[w472,w3,w4,w2,w246,w88,w240],[w472,w97,w3,w4,w245,w25,w240],[w472,w3,w4,w245,w246,w88,w240],[w472,w3,w4,w246,w88,w240],[w327,w3,w4,w245,w2,w25,w88,w240],[w327,w3,w4,w245,w25,w88,w240],[w3,w4,w509,w245,w2,w246,w88,w240],[w3,w4,w509,w2,w246,w88,w240],[w97,w3,w4,w509,w245,w2,w25,w240],[w3,w4,w509,w245,w2,w469,w240],[w241,w3,w4,w245,w2,w246,w88,w240],[w455,w3,w4,w245,w2,w246,w88,w240],[w455,w3,w4,w2,w246,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 465 [11024894673298328320,10311838802711919360,2320696170060337153,13092542885889950943,123094862339771045,434040720407418139,5715159972664052234,2207432519694028298,17301490584753867417,5909198683712441421,4985736598283440308,3768884925308376075,13568765197726822580,13837879621175758320,16573809923705492162,5616235754233144834,17358282412371341500,3317514678818630733,16168026432430530619,16293471505216577121,2440984188550065665,5616143963842245632,17425798097948051213,559696056318373197,17672156872290812021,2740013108669067837,4417458432015828408,1161170002188783088,4260651938836644130,16172456418160661727,6605103486355244640,16070203424830779483,16149944412566058964,11334988022895047203,12731893016567076063,1010413462080202244,17295463998989135899,852551421380504909,17415666746470432785,12690103550699888468,45212332072898049,17743610046505302843,7062210210252587712,6596263139178085134,12745310120943068600,81645451638473249,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w3,w4,w2,w25,w246,w88,w240,w288],[w290,w3,w4,w2,w25,w246,w88,w240],[w3,w4,w245,w25,w246,w88,w240,w497],[w447,w3,w4,w245,w25,w246,w88,w240],[w3,w4,w245,w2,w55,w246,w88,w240],[w3,w4,w245,w2,w246,w88,w469,w240],[w3,w4,w245,w2,w246,w469,w240],[w503,w3,w4,w245,w2,w246,w88,w240],[w134,w3,w4,w245,w2,w246,w88,w240],[w134,w3,w4,w245,w2,w246,w240],[w3,w4,w245,w2,w246,w88,w240,w511],[w512,w3,w4,w245,w2,w246,w88,w240],[w3,w4,w245,w2,w25,w246,w240,w487],[w260,w3,w4,w245,w2,w25,w246,w240],[w97,w3,w4,w245,w2,w246,w88,w240],[w97,w3,w4,w245,w2,w246,w240],[w97,w3,w4,w2,w246,w88,w240],[w3,w4,w245,w2,w246,w88,w240,w288],[w3,w4,w2,w246,w88,w240,w288],[w290,w3,w4,w245,w2,w246,w88,w240],[w290,w3,w4,w2,w246,w88,w240],[w3,w4,w245,w263,w2,w246,w88,w240],[w471,w3,w4,w245,w2,w246,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 470 [13161597606052575,174359124433416251,15289154301198351163,13957132577990472671,15338979080324075006,17504403041252871886,14137589508138335565,2183672989801709629,1103860079751582943,361665518408453616,5407498679506419486,16896412882220870923,12686388366329748401,16076546983781597617,22939227512776420,12808189919962529819,16076702896380386097,5772330612534671332,6270225505199569605,16068860083074454784,1953154980102664644,16097584618537294672,3317343037094231137,1030745649514748706,1022579637298115184,5618492181619677979,16492109602585108382,3314056547512039180,1968549903226626020,18393509096607297970,16076531278581765949,1945820840888458180,1953244701680938028,16140055423538109420,17415689001923115457,5616476664547057485,4561569131125255372,13039292129572363035,368738656065607265,2012021348890268599,17985870305475556962,13043861956037926733,17644852429355752193,17644979430048354743,14052021125047829033,15186925330216628942,15114576363181763950,13898737657929424293,14033694514964513474,266502663862092290,3369466693470307010,15218453424177995534,13920105119264724590,17496146954478898686,14060011480393981889,14033465191629271489,13068442380932088626,16101844144000814577,7689644490624722]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w471,w3,w4,w245,w246,w88,w240],[w3,w4,w245,w2,w246,w88,w474,w240],[w3,w4,w245,w2,w246,w474,w240],[w3,w4,w245,w246,w88,w474,w240],[w3,w4,w245,w2,w246,w88,w240,w497],[w3,w4,w245,w246,w88,w240,w497],[w447,w3,w4,w245,w2,w246,w88,w240],[w447,w3,w4,w245,w246,w88,w240],[w3,w4,w245,w2,w167,w246,w88,w240],[w210,w3,w4,w245,w2,w246,w88,w240],[w210,w3,w4,w245,w2,w246,w240],[w3,w4,w245,w2,w246,w88,w240,w619],[w448,w3,w4,w245,w2,w246,w88,w240],[w3,w4,w245,w2,w246,w88,w240,w487],[w3,w4,w245,w2,w246,w240,w487],[w260,w3,w4,w245,w2,w246,w88,w240],[w260,w3,w4,w245,w2,w246,w240],[w3,w4,w25,w246,w88,w240,w497],[w447,w3,w4,w2,w25,w246,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 482 [7196486186961969158,16573809943496769022,2207432735829570737,2170764767514048955,3613012036287157504,1652570155117856,6770407432604638704,7367992287613542176,18402234859938192365,68029050436369437,16076531659266071323,16086324627761145349,27055058795476741,720744297232142086,10402735148418210574,722228506814382562,1351183182947091935,1953170526113477426,7362308702559018988,12804343564796551967,3581260768763194401,198948669398135532,14898236273533672946,11989476026444804914,13898211744031040202,17060196976102916110,2025527132284963871,14898610490093920034,4599546500106866370,16207377730464931315,18154490585020232112,13960812357405771008,14186087042110116282,12807891123383848433,14708176329925287409,1576008224726914527,17419576871869084083,6770341662807620685,6769402773350783841,1957969688411628272,16080635591471672347,17450582288828857316,14218110692537339939,2210949463877775042,16078434372963798937,16442067888015067413,2428052541970193157,2679291040281604878,67571508983911916,12907793385648210626,14708688156610468657,13984488940203274946,12804338421240898254,12874139531877944865,4916553252039523873,4251875237125385067,3230452028842094651,2427776908179751647,1797987099]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w447,w3,w4,w25,w246,w88,w240],[w3,w4,w2,w55,w246,w88,w240],[w503,w3,w4,w2,w246,w88,w240],[w134,w3,w4,w2,w246,w88,w240],[w3,w4,w2,w246,w88,w240,w511],[w512,w3,w4,w2,w246,w88,w240],[w448,w3,w4,w2,w25,w246,w88,w240],[w3,w4,w263,w2,w246,w88,w240],[w471,w3,w4,w2,w246,w88,w240],[w471,w3,w4,w246,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 457 [2572378076113709670,2243386264812323073,16078468539934977740,12980149156894876114,459479460008894902,16069319116789426726,5786366789651656866,3313265998418731088,11556342708589092957,4463080518801096864,148072051509550965,11700458161083561570,16172521950817126794,1306329453307240880,12745251859762382368,558573583731461635,6487886759020470304,2812281510034518096,12277857181122676320,2368948595327146907,12842923786888815026,7721056208503863075,7052672367033269099,942905004071624800,2728916485834628592,2728915297302941184,13383187826548826626,483775710794625081,12908969126746864386,1976748369581384627,2818673600653209830,13518593226015364799,3369169825286598153,17415666394612054811,1959546708935262813,5935174763468044591,16068908348891789824,5407498371453812930,5789865073340720651,14112254561494752,266803516033089030,2442672858578420270,2171825865344687782,480]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w3,w4,w2,w246,w88,w474,w240],[w3,w4,w246,w88,w474,w240],[w3,w4,w2,w246,w88,w240,w497],[w3,w4,w246,w88,w240,w497],[w447,w3,w4,w2,w246,w88,w240],[w447,w3,w4,w246,w88,w240],[w210,w3,w4,w2,w246,w88,w240],[w3,w4,w2,w246,w88,w240,w619]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 429 [11702901625158697702,17338858629979216158,3315124336326963805,13763480969755369499,9016158003113993,425037273094947522,138030621339354750,6768975652321364606,13885263898019488418,13181240255127335358,11212610611407167329,13989054767823960669,17018006968284066338,14065308654399197410,17060196971337227010,2516599535606615071,1973067852704132127,2247843434551274527,2012021353404822051,2428039926368879034,3522442846541065243,14033990639761408482,13989828223439367902,875350957083460542,1953382797241802732,2246219525866135532,16083521809923289571,2879171399658910530,12804035840492448795,14321999603078972097,2315889173051777262,17018237590317220396,2300426809769978924,3182953271505583820,3180419993518076446,3253251646577046060,17015210869957389356,3316297097444484018,16097593220303418295,16311459416691831665,12689751784076289503,4310611086232837889,1951006349858898864,4282592029607902239,4298073550485582262,17017992601558823354,13995795798123494171,13851667509306860466,946]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w448,w3,w4,w2,w246,w88,w240],[w3,w4,w2,w246,w88,w240,w487],[w260,w3,w4,w2,w246,w88,w240],[w241,w3,w4,w245,w2,w25,w239,w240],[w241,w455,w3,w4,w245,w2,w88,w240],[w241,w455,w3,w4,w2,w88,w240],[w241,w3,w4,w2,w25,w88,w240,w288],[w290,w241,w3,w4,w2,w25,w88,w240],[w241,w3,w4,w245,w25,w88,w240,w497],[w447,w241,w3,w4,w245,w25,w88,w240],[w241,w3,w4,w245,w2,w88,w469,w240],[w241,w3,w4,w245,w2,w469,w240],[w503,w241,w3,w4,w245,w2,w88,w240],[w241,w3,w4,w245,w2,w25,w240,w487],[w260,w241,w3,w4,w245,w2,w25,w240],[w455,w97,w3,w4,w245,w2,w25,w240],[w455,w3,w4,w245,w2,w469,w240],[w134,w455,w3,w4,w245,w2,w240],[w455,w3,w4,w245,w267,w2,w88,w240],[w455,w3,w4,w245,w267,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 461 [17072123273756370669,1067004437871320859,6769813900721464799,3110793256229354307,16301784843792886828,1036455989074903745,47861439345852514,16153323475761647706,3881840100785385907,7416586489255145477,1018289476212499922,16573284089758556652,3006639448985296672,13898673610858582815,9308554072681518,7160146921072615170,4463197887372418288,8313066227356351410,13094329955319107056,725678800517398661,171244401563193118,3099194584602833602,17492775757941992307,2428251904799877904,17455374640967333343,515891814019757020,11771839010790843359,13518041687511485184,17517634703273865952,122083928950396701,12890673371027824112,1667421508668440049,4410676604449977024,16077918576368005852,17536444744412188213,12685247429305179052,1725353997163497732,7473296296836596992,17297945430004490254,81645354188136562,7698022854715157518,2308868898171154592,4465974197739433993,16285203561919473175,5034831238544047601,49579581789441537,4467117690023088203,5034743273501356278,6921583710766826035,6769156593452342146,2469625221924130852,514]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w455,w3,w4,w245,w2,w152,w240],[w455,w97,w3,w4,w245,w2,w88,w240],[w455,w97,w3,w4,w245,w2,w240],[w455,w97,w3,w4,w2,w88,w240],[w455,w3,w4,w245,w2,w88,w240,w288],[w455,w3,w4,w2,w88,w240,w288],[w290,w455,w3,w4,w245,w2,w88,w240],[w290,w455,w3,w4,w2,w88,w240],[w455,w3,w4,w245,w2,w474,w240],[w455,w3,w4,w245,w2,w88,w240,w497],[w455,w3,w4,w245,w88,w240,w497],[w447,w455,w3,w4,w245,w2,w88,w240],[w447,w455,w3,w4,w245,w88,w240],[w455,w3,w4,w245,w2,w240,w487],[w260,w455,w3,w4,w245,w2,w240],[w3,w4,w245,w2,w25,w208,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 476 [1009585729016033290,8891513264227304927,11941395027488303030,13898128383188983822,17428946302021009962,11073318242879276125,16117297152509942555,1005306430243075716,13924849054080098230,13472072780663819770,6770394438903441343,8463759547916332132,13237773997283758224,2454650915160176743,1011843213320785505,4550119823466307618,2434969740412796689,17470150021346439715,1006481638599746067,2685798105896157855,2387258676118356287,16078180608866598689,2395743881459320901,6597131028957151788,2432528679171139675,17357457844800270883,41137428137946893,16615008218708444443,17297941752110440194,12996808688402554994,12403726029403761698,2504777793162712050,12441869217637216819,72375624018305298,16073697875276088799,1160422789041354565,2457876051438600720,2829913330124205100,372673496784966641,7065706597303050320,14149730732882284192,4111209367095913472,2426350725445848562,17519656496168708802,1004907923719056147,4544133032512977615,8087122427364065057,6768980891929625863,10173052932818148308,5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w3,w4,w245,w2,w208,w88,w240],[w3,w4,w113,w245,w2,w88,w240],[w447,w97,w3,w4,w245,w25,w88,w240],[w97,w3,w4,w245,w2,w55,w25,w240],[w97,w3,w4,w245,w2,w469,w240],[w503,w97,w3,w4,w245,w2,w25,w240],[w503,w97,w3,w4,w245,w2,w240],[w97,w3,w4,w245,w2,w25,w240,w487],[w260,w97,w3,w4,w245,w2,w25,w240],[w3,w4,w245,w2,w25,w208,w240],[w3,w4,w245,w2,w208,w240],[w97,w3,w4,w245,w2,w25,w240,w288],[w290,w97,w3,w4,w245,w2,w25,w240],[w447,w97,w3,w4,w245,w25,w240],[w512,w97,w3,w4,w245,w2,w25,w240],[w3,w4,w245,w2,w25,w474,w240,w288],[w3,w4,w245,w2,w25,w469,w240,w288],[w3,w4,w245,w2,w469,w240,w288],[w134,w3,w4,w245,w2,w25,w240,w288],[w522,w3,w4,w245,w2,w25,w88,w240],[w3,w4,w245,w2,w25,w494,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 491 [14935589361479016975,2159319749946072563,16108418899682954269,8093039059619332437,17590818549199140155,1027333031071728193,4464287548052360688,16076546949021768451,6770974982741554517,659221424093247109,6292943796608665016,16429147177898492935,16515265274673439248,17473770790700015089,16104820452235469649,2111612413028550866,8453794290799240159,16803786777028795221,6539479088631223633,17646051064063269683,12401696095723820349,6166630616748090335,795844443289740571,10606505657732912537,5793139809809814814,12746106361941085680,16079493330462137846,13426883488910278276,12159670566880788913,13525820348527331914,6769387126613033147,1027298886154057203,15374713311608128539,14469434146957942555,7340652942178437587,13957131771290993600,6771850193305755123,5070482275176668982,7340698471428875743,14440193087752642119,16089784629545295352,16076533153411321284,6772399949257505637,17718557717542854614,17487953947868727133,16092590667932161629,16076499734944937860,7232204747371098741,15202341105778132191,5500547998997918133,17644854974208618270,2004946056700517876,6770165741614653211,18326799911042806871,6769704058893575741,3251559682618548087,5990896168053863903,13020818867668844976,13518595732768076976,3726550517738763065,16380526701036057151,16073980604134413137,5146260131957046387,14804421744675643216,16102251247498371517,13050054259267989842,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w3,w4,w245,w2,w494,w88,w240],[w3,w4,w245,w2,w591,w88,w240],[w3,w4,w245,w2,w25,w279,w88,w240],[w3,w4,w245,w2,w25,w279,w240],[w290,w3,w4,w245,w2,w25,w474,w240],[w290,w3,w4,w245,w2,w25,w469,w240],[w290,w3,w4,w245,w2,w469,w240],[w290,w134,w3,w4,w245,w2,w25,w240],[w473,w3,w245,w2,w25,w88,w240],[w271,w3,w4,w245,w2,w25,w88,w240],[w271,w3,w4,w2,w25,w88,w240],[w3,w4,w245,w2,w620,w88,w240],[w475,w3,w4,w245,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 464 [3182952967623683068,2276867381630148523,156565147956204029,3311028301935090546,12881070855046767381,18170894388205129297,12275552235286488619,8574902080954567177,217037765727122911,64460116696436227,3653592937003278112,3519384922999592159,15200973377931038659,5616898837623983407,15195091601632583599,15871450083687161330,17672933392333613867,3758621071765375053,8493538015248862511,3765484852493114878,15130230934430674971,1946420929649729010,9646478539232243739,13495892851479096821,16082986549481028505,2175733129185326725,3620674773055931871,8349430854970317571,13171156481649384639,311651120768399040,4908368503116924383,2185165372847440355,17673304017729831760,6144519911499632733,8992504815692831820,686199741285215813,12876555176944084447,10606176480624132278,17312963182487181636,3761707516355201101,12978823628631303428,6415822527275421872,8575025146150909765,4991146176697020740,6769720099860505908,4630858477695524656,5814345318265794128,6437219760514216117,4831875663942004964,5460803]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w535,w3,w4,w245,w2,w25,w88],[w271,w3,w4,w245,w2,w25,w240],[w271,w3,w4,w2,w25,w240],[w475,w3,w4,w245,w2,w25,w240],[w475,w3,w4,w245,w2,w240],[w271,w3,w4,w245,w25,w88,w240],[w271,w3,w4,w25,w88,w240],[w475,w3,w4,w245,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 372 [18173489334541560627,13378799504907303979,4638127370565601690,4899932070682451440,5425432259396439616,13440393915341781947,14827826753941560817,8205289418629625021,4976085860304625147,17417115064696069616,8601298819343230045,5468845427341297119,136440157674605323,3519666401440466399,13372511072880068063,17344211746848190016,11025344282585156377,6043617685585236155,12685426612395781711,337963534451401729,1953159608185952550,12898930269866700352,6768939965602597636,13631819958120815508,13020110571039633892,2157421082112472240,13518041600652954583,16083572784733742233,795763033218349173,423057533687579801,3678123546199282763,10402735148418204393,2164825029935907296,2728901642415899113,5899749123788456970,2184492728419814190,6773947232364155363,5810309801978056201,16509645509911330384,4747671769332986034,508683022]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w535,w3,w4,w245,w25,w88],[w3,w4,w245,w2,w469,w240,w497],[w3,w4,w245,w2,w621,w88,w240],[w296,w3,w4,w245,w2,w25,w88,w240],[w296,w3,w4,w245,w2,w88,w240],[w3,w4,w245,w25,w469,w240,w497],[w134,w3,w4,w245,w25,w240,w497],[w296,w3,w4,w245,w25,w88,w240],[w296,w3,w4,w245,w88,w240],[w3,w4,w245,w2,w25,w464,w88,w240],[w3,w4,w245,w2,w25,w533,w240],[w447,w3,w4,w245,w2,w25,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 423 [135303603615174627,16505139580476974366,16191106898951270401,5418951832194321985,3682849980941028107,5634306239138347451,14033147939850937115,5023865999852978879,5148462112380592282,306755009279372052,4644073370389119556,11259583680882367989,1374646346681532996,6770076005003170610,18170894444875801897,12365930264491514923,14469155538355334027,16439336193471079464,13815295178208222241,1988676906361336639,2369776522610957810,2306744890930043662,3535919001949483186,800274684411842083,13898765151407085835,5616601299876195789,1244157344673411805,17432802910527157218,9466000304018934993,5942884478097987039,14826585117766836050,2205688229354392780,13991783323707167218,3011151192376777772,14140724515569744686,16194891215921683267,16541737456750178128,16069057179185864176,41903488370432405,12686997788021707845,2386098189862502833,54645326496479]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_70 : List (List Nat) := [[w447,w3,w4,w245,w2,w469,w240],[w447,w134,w3,w4,w245,w2,w25,w240],[w3,w4,w245,w25,w464,w88,w240],[w447,w3,w4,w245,w25,w469,w240],[w447,w134,w3,w4,w245,w25,w240],[w3,w4,w245,w25,w79,w88,w240],[w3,w4,w245,w2,w55,w469,w240],[w226,w3,w245,w2,w25,w88,w240],[w261,w3,w4,w245,w2,w25,w88,w240],[w261,w3,w4,w2,w25,w88,w240],[w134,w3,w4,w245,w2,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 465 [1421899137062472523,12905967778683622677,2175733162833035199,1022619635481810399,17443357117300990747,2453067462126290493,2466616712734780703,17450817509965958672,12732311343565293917,10799388085789727120,18157160964310774316,6769751701125710387,16366980520233341913,1842166581725954081,2171636766411461904,3382448588797637148,6944749067519271441,16100554762972846978,16431224913519378916,6768912250053927440,12731711486729388265,13763533765464371968,17968781978460413711,15339235445516730645,3505453419766013698,689219572662507806,12731691588796509333,16492049916906244864,3310307757827219203,4818572202149969981,16501283858777562887,3577511014483308976,5616082485965698334,4464565723510202190,3052865913312204072,8992504815692831820,4852029875880805463,5635656212334791364,12731688290246929259,671204610881686272,16070642131444560044,16515560056291263363,648711908523652354,12682612028100516617,16803786777028795905,11952365507798472017,3512832037202]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_71 : List (List Nat) := [[w226,w3,w245,w2,w25,w469,w240],[w261,w3,w4,w245,w2,w25,w469,w240],[w261,w3,w4,w245,w2,w25,w240],[w261,w3,w4,w2,w25,w469,w240],[w3,w4,w245,w2,w469,w240,w511],[w512,w3,w4,w245,w2,w469,w240],[w226,w3,w245,w2,w88,w240],[w261,w3,w4,w245,w2,w88,w240],[w261,w3,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 395 [795944119109747689,13260096165145260208,11952363907949527473,7746256719512372,16364495502906077413,6511624635455722321,5971493493595678175,13527488691942847833,17313489990431555813,15905955172200003165,5407498288394619868,12819915382080003851,16492108502980475803,17418575217530106293,16093716594414257245,18037724877069928689,5286657246650922557,9970397441855165919,122080358582024595,792827809040129527,6127587755679592459,13055354893649698649,2176649503440568347,6560419794073642549,11952328679993586523,12903131454456860983,14976508852116257,11952272739374772235,6772188841889127929,6768925246001709258,16382788345806205162,16846645216114531825,12818250477721918640,816805982962235072,3861095549054628325,2185340474870719838,12890898823451613523,6437137636480341216,1025346154490342414,6470437610478155061,6770446742567988823,5815622711297303364,5900721450080527134,5989316789917730271]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_72 : List (List Nat) := [[w226,w3,w245,w2,w469,w240],[w261,w3,w4,w245,w2,w469,w240],[w261,w3,w4,w245,w2,w240],[w261,w3,w4,w2,w469,w240],[w3,w4,w245,w263,w2,w469,w240],[w333,w3,w4,w245,w2,w469,w240],[w3,w4,w245,w2,w495,w25,w88,w240],[w3,w4,w2,w495,w25,w88,w240],[w3,w4,w245,w514,w25,w88,w240],[w503,w134,w3,w4,w245,w2,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 406 [816805962065731049,17724582576984568293,3582014468711975773,16509793678285464862,16803787095122058801,18040845704002658130,4234883065209303269,13374482189378696501,13105251396417760859,13020110571044560373,13020105193767088308,12938030241480117040,13346905248197491099,13212992265937544507,16117313827237234143,1033386900201356181,16794172682622328663,16806925719200456881,17662608346288045649,13056468712572681053,6392260810494924000,13105285481267877662,1949585725468267319,6157918127172302131,5902304909169931547,3700482134077470101,4619315561073075483,4984435320290618869,415674514461995445,13244162680575494923,121726207926507788,6126729336914334431,5116119052514193459,16365613421413446775,9908821926695002289,568825143700265289,4698121133332633055,5773143325272035342,1031805183675199571,8110995123346232287,2164880167146073200,129743579443]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_73 : List (List Nat) := [[w3,w4,w245,w2,w495,w88,w240],[w3,w4,w2,w495,w88,w240],[w3,w4,w245,w314,w2,w25,w88,w240],[w3,w4,w314,w2,w25,w88,w240],[w3,w4,w334,w245,w2,w25,w88,w240],[w3,w4,w334,w2,w25,w88,w240],[w3,w4,w245,w516,w25,w88,w240],[w3,w4,w245,w579,w2,w25,w88,w240],[w3,w4,w245,w579,w25,w88,w240],[w3,w4,w245,w2,w25,w506,w240],[w3,w4,w245,w2,w25,w507,w240],[w287,w3,w4,w245,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 430 [1978176924424687115,1954090761295568437,10656394506069469493,16509688147019942750,2184777258518265403,4984451553087728647,5502357070625145823,8992417583726650972,13042678529693641419,17358848146333762246,17295707899602180957,6769157184416679485,148067545277014599,16491912136704049266,11952456920129199880,14006210671378023627,12745362930346216631,17777590104958586358,17295707899601927005,16068881229091561489,4809777055905221797,762334866810734091,15086478889464578058,64196853377562368,983437285351834653,6088327793865064974,16097938681050609119,6967265160218005157,11576948936174362720,17342884938387453184,3103093796531925341,6770405700469522731,18170894336544219851,10995594911869176619,16072191343524679710,3104628714771579173,3770991277021069611,13817817452361293395,16887238253714126434,16072472818539870976,3103051505220977189,13276031873352466731,5094149544038514692,6599144579824309573,231550734]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_74 : List (List Nat) := [[w287,w3,w4,w245,w2,w25,w240],[w525,w3,w4,w245,w2,w25,w240],[w3,w4,w245,w2,w25,w496,w240],[w3,w4,w245,w2,w496,w240],[w473,w622,w2,w25,w88,w240],[w622,w4,w2,w620,w88,w240],[w475,w622,w4,w2,w88,w240],[w622,w4,w2,w25,w88,w350]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 270 [1953229998407764811,15203359641553292100,18294993401725408233,3441979357329858909,16079590088280888061,75347658578719892,12685245008916517297,1013339694511854180,18115169747639212800,2432438710560836382,1953173700648039355,1954865614869967122,3621795846426078706,12808738595657168174,143607083926929864,11088725274982856159,3595443743915893790,16446637749324342302,16797953696583967747,2180836363939618369,4486116923885357312,6773947232424398400,16437736095138178057,16398421111360134737,2162260116062436929,5827816255616070117,4492591333665290542,1987043]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_75 : List (List Nat) := [[w473,w623,w2,w25,w88,w240],[w623,w4,w2,w620,w88,w240],[w475,w623,w4,w2,w88,w240],[w473,w3,w2,w620,w88,w240],[w475,w473,w3,w2,w88,w240],[w473,w3,w2,w25,w88,w350],[w535,w473,w3,w2,w25,w88],[w447,w473,w3,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 266 [16365606683371520489,4486679373153312321,2184777151119905856,4891786957255754217,16437630549801631774,16509690344208942083,10512314485241896449,16509707926732137502,16437736104800674706,4747671764530678529,4629212109728768030,16198042568333976942,10512314485243251888,2180273414111093790,2205389805368259045,4747671763727286756,4629212109728768030,16464652147837101422,2162260116062412337,16437665712971048201,13383769989275010051,2451144298422783161,1027728609726649648,249740300399666]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_76 : List (List Nat) := [[w472,w475,w3,w4,w2,w240],[w475,w97,w3,w4,w88,w240],[w535,w97,w3,w4,w25,w88],[w447,w475,w3,w4,w2,w88,w240],[w535,w3,w4,w2,w620,w88],[w475,w3,w4,w2,w88,w350],[w535,w475,w3,w4,w2,w88],[w210,w475,w3,w4,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 250 [6773947400146229221,16365590565400732676,6774610581768052291,10512624067460457737,5900721450074105118,4651727920114557982,648551683342636350,13020469626856989966,6139597860380127408,3606874507513017411,5324114866551921678,16149417783289045790,2184492728386330193,6774510182669222884,2176334909953556635,5900909795780477417,3595401121299839278,4485750018674910398,5900874748830585829,16149416224787155246,7070196080229015717,128880648928]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_77 : List (List Nat) := [[w472,w3,w4,w2,w208,w88,w240],[w472,w271,w3,w4,w2,w25,w240],[w472,w3,w4,w2,w25,w208,w240],[w472,w3,w4,w2,w208,w240],[w447,w472,w97,w3,w4,w25,w240],[w97,w271,w3,w4,w25,w88,w240],[w472,w97,w3,w4,w208,w88,w240],[w472,w296,w3,w4,w2,w88,w240],[w472,w3,w4,w2,w25,w279,w240],[w3,w4,w113,w2,w208,w88,w240],[w3,w4,w2,w25,w208,w88,w240,w618],[w447,w97,w3,w4,w25,w208,w88,w240],[w97,w3,w4,w2,w55,w208,w88,w240],[w503,w97,w3,w4,w2,w208,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 489 [6032296001016979552,27586765007478608,17297833905359524454,382844717267999821,5815566950299869621,6003314040285452633,6768915798859755699,4841567731303968796,735486752303497369,7256618851838976064,4624717136850979394,6921505000269299726,11873141199929843808,6655739823159791092,7065899629158342688,2157803767720191515,10133839934123820701,1022999216109280834,3586048662063591604,6066948770260853806,6768985644867469492,795787158513271932,5315900163953197209,2186867687172682526,13045246401854047056,14186061766504763473,121849021212026381,3110857299863884370,1461915241721605116,6769162183953689387,16438855582183710636,2581392931702161955,5425477640588751331,742515783232527411,2507482428476433474,2772924028636520516,16474268066807810720,523668810369131522,4693331864998387271,12914920411318920258,2603954812977883954,369068333771544031,17641828955838234100,6770094817599872093,5522864338924]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_78 : List (List Nat) := [[w512,w97,w3,w4,w2,w208,w88,w240],[w3,w4,w2,w208,w88,w240,w618],[w447,w97,w3,w4,w208,w88,w240],[w97,w3,w4,w2,w239,w208,w88,w240],[w590,w97,w3,w4,w2,w208,w88,w240],[w97,w3,w4,w2,w208,w88,w240,w487],[w260,w97,w3,w4,w2,w208,w88,w240],[w3,w4,w25,w208,w88,w240,w497],[w447,w3,w4,w2,w25,w208,w88,w240],[w447,w3,w4,w25,w208,w88,w240],[w3,w4,w2,w55,w208,w88,w240],[w503,w3,w4,w2,w208,w88,w240],[w134,w3,w4,w2,w208,w88,w240],[w3,w4,w2,w208,w88,w240,w511],[w512,w3,w4,w2,w208,w88,w240],[w590,w3,w4,w2,w25,w208,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_78 : LevelN true stop_T 7 stop_d_7_78 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 472 [963207120646572244,10199824493047829983,17420429977476620815,5371854015344623645,15133142394096923518,7215963154907218424,4775166097351191206,13963649041624749535,17929731724137209329,17582965471255170369,16087993476914863197,16078648773644779461,17384448919743885685,2616661768719525213,2266821277977429023,4766288288858365732,4747432430547378614,4904705964784100388,4769653969401168448,7717792366045028161,2531650966871762475,5196910755152396338,4753187327567543844,12260493660019630699,2584855357450422944,1012542317194671108,1008967804304355362,11556342335385567746,6770552768590774432,5413362902574690413,11572166531606072075,4284909024930912087,12727348882770567696,14155859295536694275,692043675380752391,8336763106632953978,11978274160867279472,8584909996182583738,7721267884010971675,2788365571324144443,16429308051319808032,1011293270230556416,13982223147115075039,17832576367831706571,4899994145154721117,12979131940759078576,2274227]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_79 : List (List Nat) := [[w447,w3,w4,w2,w208,w88,w240],[w241,w3,w4,w2,w208,w88,w240],[w3,w4,w2,w208,w88,w240,w624],[w590,w3,w4,w2,w208,w88,w240],[w3,w4,w2,w208,w88,w240,w487],[w260,w3,w4,w2,w208,w88,w240],[w3,w4,w113,w2,w88,w240,w618],[w270,w97,w3,w4,w113,w2,w88,w240],[w97,w3,w4,w113,w2,w482,w240],[w97,w161,w3,w4,w113,w2,w240],[w447,w97,w3,w4,w113,w88,w240],[w296,w97,w3,w4,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_79 : LevelN true stop_T 7 stop_d_7_79 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 439 [4795395222067896847,10160193313523579680,2159961716703464772,6187739257466117952,10178690209666049092,10135978924109444127,12979144344781681376,16116884560649772835,12804212788069006805,12746840599637801731,4279464323662271154,13442189485186080716,2469015077537428131,4251932269392147003,12160298875167684816,4751904356356589770,6770070266948027423,15182394878218067758,134897011383912664,10190623348478643236,27692554251019295,6769220305069652406,9456983091879735397,145153152383914241,17483690799887483422,1302579473638638657,13381923482991198242,4751903806597483561,12745750037449487327,13295173801873356733,2821261295121357701,1027138534635737572,13239944710434642923,14449347569805483447,7072673454436912904,10092006151691473454,16756805757210810655,18053955143931255712,13524321401021857984,11027098448507440811,2273352409540103312,4759812234226852904,4043988494628163906,5300931036765560355,1459486117500953940,2243385367667519922,24104]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_80 : List (List Nat) := [[w296,w97,w3,w4,w88,w240],[w97,w3,w4,w25,w464,w88,w240],[w327,w97,w3,w4,w2,w25,w88,w240],[w327,w97,w3,w4,w25,w88,w240],[w97,w226,w3,w2,w25,w88,w240],[w97,w3,w4,w2,w495,w88,w240],[w97,w226,w3,w2,w88,w240],[w97,w3,w4,w263,w2,w88,w240],[w97,w261,w3,w4,w2,w25,w88,w240],[w97,w3,w4,w267,w2,w25,w88,w240],[w97,w3,w4,w267,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_80 : LevelN true stop_T 7 stop_d_7_80 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 403 [14707439106653271012,16564048467094966713,4488338286283394854,2576662754242673804,16000711734778466108,3326133462134291650,1234464732327686683,17481040477551636914,307692947944616577,16099507149551371333,14934104637069722068,7473642364867818566,8133743223173920184,11700458630835686903,13172105924576152064,4463097501743235248,5888597491564157818,795827656768524771,7124414991804969136,4490144965081432507,13199577619542790883,10745187598284743505,3523252189853233893,13168732815349107605,16382219536311960288,4470700254749367957,3667501702342128101,6133500136768484670,3678045745046031959,5886456617340850665,12408927635127722782,4466097761072406000,322787845677835657,13067568011059112964,14258245810123276768,978089306471390990,795750861834018679,11027507018620514480,4463142096109046096,5900648096679912853,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_81 : List (List Nat) := [[w97,w261,w3,w4,w2,w88,w240],[w97,w3,w4,w267,w2,w88,w240],[w97,w3,w4,w267,w88,w240],[w97,w526,w3,w4,w2,w25,w88,w240],[w526,w3,w4,w2,w25,w88,w240],[w97,w3,w4,w579,w2,w25,w88,w240],[w97,w3,w4,w579,w25,w88,w240],[w97,w3,w4,w2,w25,w506,w240],[w97,w3,w4,w2,w25,w507,w240],[w97,w3,w4,w2,w353,w25,w88,w240],[w97,w3,w4,w488,w2,w25,w88,w240],[w226,w3,w2,w25,w88,w240,w497]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_81 : LevelN true stop_T 7 stop_d_7_81 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 397 [6539478578401163093,13458415507266094559,3523412042007662816,12411455039411893075,6046420405771645717,7515933472475235673,16828084884875391461,3328500321704076674,16365606834734309009,9574461370676887187,10162182473872780886,17687288663508475376,14662678446380722493,5248584108552453323,569106181034258446,16872174043630611307,8493509156857225216,15411036599674342915,6770334130436437111,6583013346717450343,16102354453593550856,435453963906647669,17601491488884824358,13817657193472036445,15411165473279034034,11411549091400113920,16803775599694523157,10655238077506688256,14066240480638557691,8302486361869562559,535940269342840287,1347333875547704944,10655235861872517350,2368989465178005251,16092491585612894258,5786665879866725540,11226135333020782068,7785435347658972107,3612376608475820555,10075030115116587806,12921763832941097602,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_82 : List (List Nat) := [[w3,w4,w263,w25,w88,w240,w497],[w296,w3,w4,w2,w88,w469,w240],[w3,w4,w2,w25,w498,w469,w240],[w3,w4,w2,w25,w88,w499,w240],[w226,w3,w2,w88,w240,w497],[w3,w4,w263,w2,w88,w240,w497],[w3,w4,w263,w88,w240,w497],[w3,w4,w2,w498,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_82 : LevelN true stop_T 7 stop_d_7_82 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 323 [2432438626445106939,7729340360574481049,1955286755005948779,795812339392505311,12746632189463599179,3108246058018421539,12831085175424971031,16564002736818563768,2652160524985180603,14970510200801006628,12338378166322864959,2457811106670519211,1977768197594760277,18098606880469233202,13961778266313083934,16078328731731196961,1960954160310501218,1955251364480315875,12876555182429876707,1052658806082234806,14967681608798936011,9092978439550451638,18139711296622945213,11212568114208912158,16361915665142717980,1960531616714404279,13812750887290101499,14491488891860795583,10588865643629744577,2025656530340388603,3742762746558910009,531136645380047]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_83 : List (List Nat) := [[w3,w4,w2,w88,w499,w240],[w3,w4,w267,w2,w88,w240,w497],[w3,w4,w267,w88,w240,w497],[w3,w4,w2,w88,w625,w240],[w527,w3,w4,w2,w25,w88,w240],[w134,w296,w3,w4,w2,w88,w240],[w134,w3,w4,w2,w25,w498,w240],[w296,w3,w4,w2,w592,w25,w88,w240],[w3,w4,w2,w592,w25,w88,w240],[w527,w296,w3,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_83 : LevelN true stop_T 7 stop_d_7_83 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 388 [2035118987169455867,12808743879050388254,16424894899187707452,17004444282917434224,13380393163956491259,3538010202467512777,2806213219258142227,18152879439555671009,4472606507638979563,858863695553055739,2026076551352453916,10237213673053264056,13813225127260934371,18104118378057613246,2035097890505863651,14751736025756408971,1663820453520390321,5995754629117567345,13598553953574111201,4263822187836409804,1018853819992422066,5828420133350744635,13308888948377648210,8185642045896145706,2429887786046007063,18162473799443125727,13198767254351358972,12837952862326303602,8194047892979441441,12876137767313416466,16094823127614962450,14757025817411070465,3396355302431924002,17843294649607118627,7720215886735056925,3110857413430553387,12831102421321886716,4268229452543111923,6769225876878009266,924537]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_84 : List (List Nat) := [[w296,w3,w4,w2,w88,w598,w240],[w626,w296,w3,w4,w2,w88,w240],[w296,w3,w4,w2,w592,w88,w240],[w3,w4,w2,w25,w498,w88,w500,w240],[w3,w4,w2,w25,w88,w500,w240],[w3,w4,w2,w498,w88,w500,w240],[w3,w4,w2,w88,w500,w240],[w627,w3,w4,w2,w498,w88,w240],[w527,w3,w4,w2,w25,w498,w88,w240],[w3,w4,w2,w464,w88,w469,w240],[w3,w4,w2,w518,w25,w464,w88,w240],[w3,w4,w2,w518,w25,w88,w240],[w468,w3,w4,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_84 : LevelN true stop_T 7 stop_d_7_84 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 505 [3511569364162382667,2464087962516863747,2503934046691593715,2980812009134345230,2868551225032446178,12880228628888203550,12839170860978454466,14870307291689790138,5407428194652565794,4275360818356001211,3444352232141824562,14033148523167682083,3673250506049712831,12690572805846774575,16084990847021154783,3672375294999525525,17378030950758875615,1962199614319963954,6650730004414674715,14662633741485235276,1522844749192678268,8264635535006478869,2301610656949253931,14037456091233644796,12835736958231899090,2457588743339717041,3184523340914895911,1135469024218386220,13975284338408927679,2441728086261350159,13672122242083527613,2504778523080379195,13989627078247129644,4283751121797956018,2464062881762828914,8924763246477623859,9635466937402096603,3081042756549795675,17810648087604676559,5411958678647447581,10995558268483095307,1666021658796894386,1955346593563242775,5931868603987942898,8149022918751431461,5848798381195994081,2158847950082781755,2160804011115078304,8230089942681645744,1955868317118095138,2573651117252550135,14250730498135108459,12990272265164145861,12876555161225208758,12842896703885652518,926131]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_85 : List (List Nat) := [[w3,w4,w2,w25,w279,w88,w463,w240],[w3,w4,w2,w25,w88,w463,w240],[w3,w4,w2,w279,w88,w463,w240],[w3,w4,w2,w88,w463,w240],[w593,w3,w4,w2,w279,w88,w240],[w468,w3,w4,w2,w25,w279,w88,w240],[w3,w4,w2,w25,w279,w469,w240],[w3,w4,w2,w279,w469,w240],[w134,w3,w4,w2,w25,w279,w240],[w3,w4,w2,w25,w88,w528,w240],[w447,w226,w3,w2,w25,w88,w240],[w447,w3,w4,w263,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_85 : LevelN true stop_T 7 stop_d_7_85 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 444 [17717144388555535071,14250728680558080880,14420282169652815300,2572595779381742775,2171776130149851570,1111029198563227435,17365615631794137343,13672309159322553741,18335806767333776412,2460076175229369437,3620681959926893863,1110415264724258189,7562158467540169151,2443434146055569167,14712084384775347133,15189458725421956541,2519585859722750168,2427786687615387103,16317169764771466523,1103647862143112114,13239934253586550053,13284353234262947773,17440292842635796261,16102851507410615309,2260228924740860417,2432438802300280571,3310760756627911577,1310428605111464503,17809468175566200305,3103322981207777117,2059237703272037163,16379413668502059292,17790167810160276242,18229478587729261436,8266091249730974146,2493060986415789867,16100675035905172447,6650967805467455733,14662625488358562892,10799387419164724092,16073108696291633978,3130761774395089528,13382935260576265911,13657204588069041868,3713266076896615922,11182916118819623141,17462476598415391550,1949550813057627949,3128641912430601699,13924951879729655915,4196781401009730226,52113842]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_86 : List (List Nat) := [[w447,w3,w4,w263,w25,w88,w240],[w447,w333,w3,w4,w25,w88,w240],[w447,w226,w3,w2,w88,w240],[w447,w3,w4,w263,w2,w88,w240],[w447,w3,w4,w263,w88,w240],[w447,w3,w4,w267,w2,w88,w240],[w447,w3,w4,w267,w88,w240],[w3,w4,w2,w79,w88,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_86 : LevelN true stop_T 7 stop_d_7_86 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 357 [17468150916880861963,2967635965568217746,2536071617727100243,16081268114509143068,7740335045343323893,795805503374697187,12984691505583432345,3682873691985364662,18143646770462920242,16387749172969470828,15226492166595753300,18316684723977362235,13020100812953861377,3390738705797593499,3683657736160403257,16364692582227024795,863559929518043571,2058647627267509243,4120570686323635507,3594373756983392559,5407428196188106686,12408915736996710808,11173782238976196529,8012767451199249563,3594196797034193682,13812749723468349361,1015593158245581252,8003799464755140375,18152879714009348882,10024039824036586475,16223919766775927267,1203781290637556580,17301553782394498689,645667319986579805,5789538807488569646,2166324903344610053,4471]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_87 : List (List Nat) := [[w3,w4,w79,w88,w469,w240],[w241,w327,w3,w4,w2,w25,w88,w240],[w327,w3,w4,w2,w88,w469,w240],[w241,w327,w3,w4,w25,w88,w240],[w226,w3,w2,w55,w88,w240],[w3,w4,w263,w2,w55,w88,w240],[w601,w3,w4,w2,w88,w240],[w226,w3,w263,w2,w25,w88,w240],[w333,w226,w3,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_87 : LevelN true stop_T 7 stop_d_7_87 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 361 [9502980075947778536,10583179717896958190,8205873028469304834,12947863557085061390,9561336299029377027,17716885301598320414,9502882531443597067,16069640478401622062,18401128563369575892,13287791217893013248,17641970831525381557,3317647011625335853,2441129532882141919,2176339005825517545,16539588931497762315,6771302081201978929,16365607057021073567,12818705688191064193,10384899625315926192,1183876875830711561,6768939958709214704,6129387956252041103,16069943110966399027,12819529410140835061,5900136091714736608,10140300830110164447,13168726248748849355,9801331629850558688,4408443609694466075,16069318589228275840,3698872168868855666,823256620285702629,11808158639927421963,16741436738481619383,6415817605136994736,121653267996347147,5778978490854518991,5432126]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_88 : List (List Nat) := [[w134,w226,w3,w2,w88,w240],[w226,w323,w2,w25,w88,w240],[w226,w324,w2,w25,w88,w240],[w226,w3,w2,w88,w240,w511],[w512,w226,w3,w2,w88,w240],[w134,w3,w4,w263,w2,w88,w240],[w241,w3,w4,w263,w2,w88,w240],[w501,w3,w4,w263,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_88 : LevelN true stop_T 7 stop_d_7_88 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 303 [796581606306352304,4048156485965705440,16742509749545789440,17671616847969721904,12818710318182373981,13597123807427349692,16839497134362774706,11736199519517337011,12819793600879392186,7839583458440417769,14676577851478322891,14534783655140371774,16112591507426286054,6353999518612697606,6605159929116548955,18346361487807867150,16842540880136516356,9094732954797194416,16360283113562467579,16366851991703534549,14631783645163086676,7922368770318840040,9585594179061735216,4072950468687975710,18316674176853245595,512012916907576068,2162203772694065591,6436181747927031349,13046420030616859061,8073750835394293940,1986918611665662176,2210090799610066531,1946517590015849440,17522358414408110107,54686272960557]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_89 : List (List Nat) := [[w3,w4,w263,w2,w88,w240,w511],[w512,w3,w4,w263,w2,w88,w240],[w3,w4,w267,w2,w469,w240],[w3,w4,w2,w516,w88,w469,w240],[w3,w4,w516,w88,w469,w240],[w3,w4,w579,w2,w88,w469,w240],[w3,w4,w2,w507,w469,w240],[w226,w3,w263,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_89 : LevelN true stop_T 7 stop_d_7_89 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 322 [813756575283330236,8589380136345443227,1953173721283212979,17445582864223691538,14976665095642002,3178134765350203403,9254318547650666240,16515720652687597312,7402998804794700544,7740411448355691315,2184445234792792547,4490342944889275361,13237903840792957921,7922023613898993844,12889542230529505072,122126252735127297,5962795616275531487,13123068301899007312,16073039473484528487,17501217322560263174,9084014564741275757,16722194355276417867,17361497473100996358,5787145245087353437,7922079041747804421,16246472875151585424,2175766915622248065,135495489158022113,16406734333459342815,11291906893383409169,12818122310175804174,2185900269682865856,3739498648809919459,124222]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_90 : List (List Nat) := [[w333,w226,w3,w2,w88,w240],[w226,w323,w2,w88,w240],[w226,w324,w2,w88,w240],[w333,w3,w4,w263,w2,w88,w240],[w3,w4,w263,w2,w88,w240,w628],[w501,w3,w4,w263,w2,w88,w240],[w134,w3,w4,w267,w2,w88,w240],[w134,w3,w4,w267,w88,w240],[w3,w4,w267,w2,w514,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_90 : LevelN true stop_T 7 stop_d_7_90 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 295 [823045800959319225,3826755617509698606,16190971854861232478,4490570274254822995,14658314960431698915,14492140270793730942,13108203805774388886,11294108342688337084,13380732284774866635,16798034090580883145,6292969666209245617,16803786777028795230,2184721792299325777,5418951832836460771,11221205684564216587,3860415129211483363,13020385168164467982,16523209751236227248,12876665855994467056,1958557733665882034,202414043544204259,2162800038011513870,12817656916714119084,11906945075614143200,16507731084398424293,16717373971568279058,8074271193655660293,5815587526924427534,8349482263100252446,16722242414561009233,5900030319659400823,254238]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_91 : List (List Nat) := [[w3,w4,w267,w514,w88,w240],[w3,w4,w267,w2,w88,w240,w629],[w630,w3,w4,w267,w2,w88,w240],[w3,w4,w267,w2,w240,w487],[w260,w3,w4,w267,w2,w240],[w3,w4,w267,w88,w240,w629],[w630,w3,w4,w267,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_91 : LevelN true stop_T 7 stop_d_7_91 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 302 [4472607741870911976,16230499060661882856,13744901068484075089,813756574710349503,10995691444934314891,1288889390693692177,1015305608935665438,5415280942139709207,6139217223141231371,13816691481042298611,2056769040483958718,2175486177391612299,816243888952873953,16230579129516921317,4491180773807824465,5410248325218383121,813756574610426777,11212753476403284747,1854281949136927163,18152879714009349102,858863696394445803,10024039823195196411,13266646518839775715,16388056362502972312,13024324837480391504,10052532170850742462,6003547952958445753,13744914318278193459,12809329285189844671,16221457750779539912,98641648]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_92 : List (List Nat) := [[w631,w3,w2,w25,w88,w240],[w3,w4,w325,w2,w25,w88,w240],[w3,w4,w325,w516,w25,w88,w240],[w3,w4,w334,w579,w2,w25,w88,w240],[w337,w3,w4,w579,w2,w25,w88,w240],[w337,w3,w4,w2,w25,w88,w240],[w3,w4,w334,w579,w25,w88,w240],[w337,w3,w4,w579,w25,w88,w240],[w3,w4,w326,w2,w25,w88,w240],[w3,w4,w326,w2,w25,w506,w240],[w340,w3,w4,w2,w25,w506,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_92 : LevelN true stop_T 7 stop_d_7_92 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 426 [16149428793766059723,14690863206684158389,13241251846796133828,1041528472625526732,5147617398033872704,4463082927532717748,866625170016584715,6946312866639102478,8358857561574235010,5147628761671407327,810067452010113812,1012473046078079044,6768929996273479762,8498413412624040123,13105249479213053696,14251012928208498699,16646501005948401604,13105324286383582704,16870737552090032907,771768115930374144,16585627318563643918,1009063995337352704,8575119076278496759,17501008710645126879,3110857194348892525,16100376366674196732,12259051153684235542,9585564229501088,5814162560891247692,6413382929556929587,6084366121869113102,12876555171741429991,16513360560142544902,3833409791748627952,5814162560080686076,16100621075000891443,7923925219614328598,5421753414233822593,3711368449337540080,18170665483780686309,6769070141424896408,12876169664890601629,671052369807411986,1648171494597672432,220472741464]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_93 : List (List Nat) := [[w3,w4,w334,w2,w25,w507,w240],[w336,w3,w4,w2,w25,w507,w240],[w3,w4,w488,w2,w25,w530,w88,w240],[w3,w4,w2,w25,w530,w88,w240],[w574,w3,w4,w488,w2,w25,w88,w240],[w3,w4,w2,w25,w612,w88,w240],[w3,w4,w2,w612,w88,w240],[w632,w3,w2,w25,w88,w240],[w633,w3,w4,w2,w88,w240],[w331,w3,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_93 : LevelN true stop_T 7 stop_d_7_93 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 359 [13269294340674169852,7923817505509497733,1648166831101178017,699147558579253515,156243759343514591,3110857185769971184,13938068003396892924,799071686110305776,11529472473088307889,7925407214820646656,4465102555631902897,14178955330999988443,916426138766451301,505167349636858800,7728480566977954336,12692337772437646123,5502356435010587651,8992417466061956700,8103149406811103435,2315659741688292395,12001084940191727888,7088672838806937158,11798510234769952397,4795386707292523211,1157655374491579463,6821548268880900667,18064271261678927563,2209910919061089042,3220673996956283875,16380527765604483787,16365597136701747122,12818245383983346114,2218883372771310266,3388112830598962859,11736114940825762481,13741572474186626488,16912673696519172325,9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_94 : List (List Nat) := [[w3,w4,w502,w2,w25,w88,w240],[w331,w3,w2,w88,w240],[w3,w4,w502,w2,w88,w240],[w429,w3,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_94 : LevelN true stop_T 7 stop_d_7_94 := levelStep_fast (nl := 1280) (nx := stop_x_6) (decHints stop_P 116 [8949530949449440332,8228958060216548555,8590372960835121591,3310738529091499699,12348363282953935770,13109047137625235371,2178248188078783466,12808738595657178795,4012199163905294796,8352202016738242103,18095043157081535246,1722695104021134203,2115232542]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)) ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10)))) ++ (((stop_d_7_11 ++ (stop_d_7_12 ++ stop_d_7_13)) ++ (stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16))) ++ ((stop_d_7_17 ++ (stop_d_7_18 ++ stop_d_7_19)) ++ (stop_d_7_20 ++ (stop_d_7_21 ++ stop_d_7_22))))) ++ ((((stop_d_7_23 ++ (stop_d_7_24 ++ stop_d_7_25)) ++ (stop_d_7_26 ++ (stop_d_7_27 ++ stop_d_7_28))) ++ ((stop_d_7_29 ++ (stop_d_7_30 ++ stop_d_7_31)) ++ (stop_d_7_32 ++ (stop_d_7_33 ++ stop_d_7_34)))) ++ (((stop_d_7_35 ++ (stop_d_7_36 ++ stop_d_7_37)) ++ (stop_d_7_38 ++ (stop_d_7_39 ++ stop_d_7_40))) ++ ((stop_d_7_41 ++ (stop_d_7_42 ++ stop_d_7_43)) ++ (stop_d_7_44 ++ (stop_d_7_45 ++ stop_d_7_46)))))) ++ (((((stop_d_7_47 ++ (stop_d_7_48 ++ stop_d_7_49)) ++ (stop_d_7_50 ++ (stop_d_7_51 ++ stop_d_7_52))) ++ ((stop_d_7_53 ++ (stop_d_7_54 ++ stop_d_7_55)) ++ (stop_d_7_56 ++ (stop_d_7_57 ++ stop_d_7_58)))) ++ (((stop_d_7_59 ++ (stop_d_7_60 ++ stop_d_7_61)) ++ (stop_d_7_62 ++ (stop_d_7_63 ++ stop_d_7_64))) ++ ((stop_d_7_65 ++ (stop_d_7_66 ++ stop_d_7_67)) ++ (stop_d_7_68 ++ (stop_d_7_69 ++ stop_d_7_70))))) ++ ((((stop_d_7_71 ++ (stop_d_7_72 ++ stop_d_7_73)) ++ (stop_d_7_74 ++ (stop_d_7_75 ++ stop_d_7_76))) ++ ((stop_d_7_77 ++ (stop_d_7_78 ++ stop_d_7_79)) ++ (stop_d_7_80 ++ (stop_d_7_81 ++ stop_d_7_82)))) ++ (((stop_d_7_83 ++ (stop_d_7_84 ++ stop_d_7_85)) ++ (stop_d_7_86 ++ (stop_d_7_87 ++ stop_d_7_88))) ++ ((stop_d_7_89 ++ (stop_d_7_90 ++ stop_d_7_91)) ++ (stop_d_7_92 ++ (stop_d_7_93 ++ stop_d_7_94)))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)) (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_11 (LevelN_append stop_l_7_12 stop_l_7_13)) (LevelN_append stop_l_7_14 (LevelN_append stop_l_7_15 stop_l_7_16))) (LevelN_append (LevelN_append stop_l_7_17 (LevelN_append stop_l_7_18 stop_l_7_19)) (LevelN_append stop_l_7_20 (LevelN_append stop_l_7_21 stop_l_7_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_23 (LevelN_append stop_l_7_24 stop_l_7_25)) (LevelN_append stop_l_7_26 (LevelN_append stop_l_7_27 stop_l_7_28))) (LevelN_append (LevelN_append stop_l_7_29 (LevelN_append stop_l_7_30 stop_l_7_31)) (LevelN_append stop_l_7_32 (LevelN_append stop_l_7_33 stop_l_7_34)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_35 (LevelN_append stop_l_7_36 stop_l_7_37)) (LevelN_append stop_l_7_38 (LevelN_append stop_l_7_39 stop_l_7_40))) (LevelN_append (LevelN_append stop_l_7_41 (LevelN_append stop_l_7_42 stop_l_7_43)) (LevelN_append stop_l_7_44 (LevelN_append stop_l_7_45 stop_l_7_46)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_47 (LevelN_append stop_l_7_48 stop_l_7_49)) (LevelN_append stop_l_7_50 (LevelN_append stop_l_7_51 stop_l_7_52))) (LevelN_append (LevelN_append stop_l_7_53 (LevelN_append stop_l_7_54 stop_l_7_55)) (LevelN_append stop_l_7_56 (LevelN_append stop_l_7_57 stop_l_7_58)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_59 (LevelN_append stop_l_7_60 stop_l_7_61)) (LevelN_append stop_l_7_62 (LevelN_append stop_l_7_63 stop_l_7_64))) (LevelN_append (LevelN_append stop_l_7_65 (LevelN_append stop_l_7_66 stop_l_7_67)) (LevelN_append stop_l_7_68 (LevelN_append stop_l_7_69 stop_l_7_70))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_71 (LevelN_append stop_l_7_72 stop_l_7_73)) (LevelN_append stop_l_7_74 (LevelN_append stop_l_7_75 stop_l_7_76))) (LevelN_append (LevelN_append stop_l_7_77 (LevelN_append stop_l_7_78 stop_l_7_79)) (LevelN_append stop_l_7_80 (LevelN_append stop_l_7_81 stop_l_7_82)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_83 (LevelN_append stop_l_7_84 stop_l_7_85)) (LevelN_append stop_l_7_86 (LevelN_append stop_l_7_87 stop_l_7_88))) (LevelN_append (LevelN_append stop_l_7_89 (LevelN_append stop_l_7_90 stop_l_7_91)) (LevelN_append stop_l_7_92 (LevelN_append stop_l_7_93 stop_l_7_94)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1122 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w4,w32,w2,w88,w240,w243],[w4,w2,w25,w53,w88,w240,w243],[w4,w25,w53,w88,w240,w243],[w47,w4,w2,w25,w88,w240,w243],[w47,w4,w2,w88,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 373 [15616188516925545233,15051524794784200295,1684218148133408247,8428310360176558321,17849937267261063014,13238154503467950453,10051327888870301543,3521552724665400715,12501319164863778326,3521552724044651403,13238249950703062550,16277399956780831480,1963354063904917234,5977334331372158046,11389971869192965905,17564992258993026351,13055720275802763575,17429303239849260487,1526552837418344836,9011164303571636977,16073781817371229579,13237821891136067120,5183957971022051511,16260517392421157345,11465624995011187441,1248331056945493531,15688493505004950831,7418975669186337495,3321037252004361782,7880309085129502059,10051327981654998381,9012126104083816843,1116063779152563046,1175208703427065784,17430841498648059471,2196469559770705908,7489733729093512557,15704581234121693409,17785021513913298273,1733775359808638848,17575846971417988878,16721652579654947260,17785814504822017813,8036382713243996153,1025995973160942873,30748105711095983]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w47,w4,w25,w88,w240,w243],[w4,w245,w2,w25,w88,w240,w243],[w4,w2,w25,w88,w474,w240,w243],[w472,w4,w2,w25,w88,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 352 [2157757422331726717,8897825464713700948,9291234677946966381,7893538542271844577,7881628075594085089,14617478024708651899,13964459242856102321,7760196713540864945,14104081007983442716,13699875170615550449,2157612228637601968,18177055642508976020,10948565437384126266,12885558119062893743,818542370565876530,17613425271656886108,3961193636296495029,16344489908096611759,12625545726051430193,7161347583895543606,15216888188672982831,810418183094521650,13023212956827775731,3797866770580878523,4238137582511438638,16190690572523729819,4482681652398468707,1374973504430945871,12818217735924420835,3942536311541216224,17344266733085209387,2176863437114803485,17526550575846183691,12818109732255511521,7740336645193511734,13023197031864582371,3797866770580878523,16590710232921138107,16399046547173963762,4470700273952743602,48288020195]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w97,w4,w2,w25,w88,w240,w243],[w4,w2,w25,w88,w469,w240,w243],[w4,w2,w88,w469,w240,w243],[w503,w4,w2,w88,w240,w243]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 319 [12518770136370163131,18109501476898431203,2735435343903835421,1111050037199732497,13708742221848887998,2070499089841173952,13482682974396529436,3913552443140190662,7276610074367643420,17566923039260216075,17768661438215180211,14067364929526345623,7188273542936322291,795980405770772963,806319378465547254,18307127966738103871,1490939192040733667,4238922146201670075,12758805355714293006,17371774512874065428,3330041598957646151,2166901981899219423,832623945749437963,16360224030874185953,12766318519943344401,797475080153271094,4484374543275346875,12903740032080016283,3774543352215581664,17379919956150530334,1288886223722738701,11173724512215831011,3537122169196509153,2176570904844220641,16221459947968350993,16360224029800521905,45329]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w134,w4,w2,w25,w88,w240,w243],[w260,w4,w2,w25,w88,w243],[w270,w4,w32,w2,w88,w240],[w270,w4,w2,w25,w53,w88,w240],[w270,w4,w25,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 338 [17775069580469120443,16226805247487567462,818541766787339953,2022551345285523036,5553373451709559009,3321047431342960865,7364365013072418431,11390463370387481057,1598975095585783318,3104355293793561441,14683074750175162638,1014137977581126331,3151600732846559985,18275530289035145515,3101277265213959946,14029103248316284092,12876560768411286475,15847000636244147901,1015384826450795499,17922654759449321883,16226772733135626912,15807098550751508468,15847019043353234411,14894756031504313307,16946691062166244795,17922279293408334577,8578777953691373472,15712948649134715105,17789652983936039098,7052616069397803418,15685894702237556268,17734600158720422163,1665752226815046111,13744337219528562353,15847001519873203896,8133234936202048235,1120165922465582615,2157535036450583082,8205314666213466407,24084]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w270,w47,w4,w2,w25,w88,w240],[w270,w47,w4,w2,w88,w240],[w270,w47,w4,w25,w88,w240],[w270,w4,w245,w2,w25,w88,w240],[w270,w4,w2,w25,w88,w474,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 382 [13613058805308542171,16999922956036205531,17384159414766525403,17396594689412108608,15712948648831331744,13471799063371259418,1635323398456291890,1120142455838042926,10740505537847992570,7933286637324334833,2160952726017481135,10237139036820071079,11393669310122389983,8016675686124217359,17795990889409954047,8042185446856937695,2158291844916514335,8003973858042180376,8040348100479749631,15101992316196687359,16089142600474235859,2159337342871926145,15786194013797994888,16279259123184032747,13406959706554940849,10961182784590248120,12838090584619081506,3335863421234015768,5457513153572961100,5475053317623905275,18107816261121428475,17993211815913455407,17632912503175097607,5406558934604139271,5405742265866968846,18195069238462497971,10511392862814328861,15779626906278869744,12910462420256505359,15275191650515386150,2630629566216110559,4444991194657267187,2158166631608688173,3246587511227691881,5491228128540570323,3509355499517393859,4238922116136926795,2177650807765445902,10511179590026599974,1022653146105593396,7740471946850021937,117865490625203]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w270,w472,w4,w2,w25,w88,w240],[w270,w97,w4,w2,w25,w88,w240],[w270,w4,w2,w25,w88,w469,w240],[w270,w4,w2,w88,w469,w240],[w270,w503,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 333 [11406417416054125763,4157857315735614643,16366944382293880078,7724433309076415250,16077329905812209227,12554507298987714177,5497695557638651442,18107843783005289723,5418758319340473339,13022950518069018619,17375137694698026169,16129956511020464413,17950769870869159569,16210340918295559953,5425438932247186731,12717966658828021887,10439145154703995108,17354728775066864437,17410766754605555708,16072851945315010589,16366941830070352529,16954903930296476449,5410143536740559691,5493198902745293585,5408279876439055299,12482521637061727409,16215806340419473635,2157548706053103092,16081850220017672663,3536343939528143265,6794642308511829985,3595195263149716195,3683239956066814766,3792557750799687473,1382852695803769118,5470549646334708526,11172886078454805483,3537192538007795681,2175767614799000033,2017]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w270,w134,w4,w2,w25,w88,w240],[w3,w4,w2,w25,w88,w477,w240],[w480,w3,w4,w2,w25,w88,w240],[w3,w4,w32,w2,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 313 [13613058186833251403,16954903933469059915,1593920998090256865,17486749153080163026,3544656262445803194,17631732639466959329,3617710882358905607,2157759812369222475,1391069277488882104,13189651815948478638,14216832429576836976,9761684195761470997,17692527537974443086,8692474008934906397,17658186024623907295,4676220259767007773,6142475784173810145,1217960808834093799,414414757372717902,4541813053003710556,7959391123758384135,13149211187896784561,9759837220774092407,9200623630386364647,16653768128331804863,12978936418416322304,467017897638309453,3452025024938907568,2158481538633113104,2014373989918406650,4733810174568169700,2652127246]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w3,w4,w32,w53,w88,w240],[w47,w3,w4,w32,w2,w88,w240],[w47,w3,w4,w32,w88,w240],[w3,w4,w32,w245,w2,w25,w88,w240],[w97,w3,w4,w32,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 332 [12683960936199778792,2167893944497028631,16688684317793181559,8924968283674044404,16210691147341486878,8207913755495570929,13032251251964210446,4474238296703884103,16653776958291149031,1218218136812789232,327388347592806631,13238258235720922126,48165169875328653,12683858875110003647,3346703519257673239,6938651753594122431,171242777150469755,765799246715161529,529046464044140298,310502023293565343,160246124704292688,12816978122129214979,2455666247345432062,12816971525053476929,16161713583233696840,5166789994850557424,1027596828591545222,321759174744540279,459477133298766881,720762901391708198,16442680745258124020,157065511413255937,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w3,w4,w32,w2,w88,w469,w240],[w134,w3,w4,w32,w2,w88,w240],[w3,w4,w32,w2,w88,w477,w240],[w3,w4,w2,w88,w477,w240],[w634,w3,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 281 [8892204318779666920,8350090621724002230,2157227513728235534,5901872813655056716,76122550542205671,1009938546668995743,12745293314902138388,17324254813405216775,16743839048937783543,4472602725581201009,10337764557678606455,13969891060179499255,8120244246463716865,16168732432839112523,16751006326733019058,16102372080072196143,16650061841524751009,6637728472051347472,10079353323305099328,9303928161364392089,6398301743990802825,6626229028097226187,1040669140857975525,16682431523447723281,16669930675639029234,16221491646658453121,2217845175967363]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w480,w3,w4,w32,w2,w88,w240],[w3,w4,w32,w245,w2,w88,w240],[w3,w4,w32,w2,w88,w474,w240],[w472,w3,w4,w32,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 349 [6271084910114562144,6778171427456612336,1288165178795258344,8583324225257371454,16070223361427111855,479284780251089857,1006474094378348646,7233967434593917751,2753685021661388558,11098760587899794678,13442171058513967370,17297252008761541365,14708183549295078082,17822723737304547807,17920350112161169381,6626356486955016177,4674771738177695824,13969994514952032782,17592257376374907903,2157264404986584955,4746827406208004669,3336200712605523998,16181440203812369531,9287694036747951680,289389423842248116,2163647427783970896,4689445543412121668,554189132769653278,8597513389738558990,4873139989792182496,2162262256268611598,27617953442718790,2171263475924995593,16163512581295759104,595953088208453]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w97,w3,w4,w32,w2,w88,w240],[w3,w4,w32,w2,w88,w240,w497],[w447,w3,w4,w32,w2,w88,w240],[w3,w4,w32,w2,w88,w240,w487]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 311 [5022785560797229284,5319278432087197710,1028579114440777518,460180827983734977,7052451259030135392,16071837322788315240,4795386077763994544,144203492606558351,165175092567883330,2180272096405064706,16490849098139612735,2936879181233985458,1564016689561868466,5169925476903489857,5463393318497018142,13240228544958763054,6596513688036046782,16245294683578653579,16096973514023592944,2213728906804206801,12892508303875522334,4921042346060766750,4412991838268481419,2633464290827178769,7202910847829351924,16964697086831815521,12760864745934688736,9231845071059029529,1517171913203417312,275246248021071742,1009947411478602014,1309679124]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w260,w3,w4,w32,w2,w88,w240],[w47,w3,w4,w2,w25,w53,w88,w240],[w47,w3,w4,w2,w53,w88,w240],[w47,w3,w4,w25,w53,w88,w240],[w47,w3,w4,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 392 [2886288111271067058,2167096835605639771,135427131774857847,16077321507919039985,12684084073765712944,1016040973470359838,144858667846742239,2801609371526502578,1603033055562617311,16779140608585240606,2170402826150940273,4961686630193382619,16653897492159009147,8338166306431639030,12817596664790849339,6883181281055847363,16085587170555196344,2158316995334631905,5232404867823956302,4904225789447143647,16721289059747458350,11168505821274554684,9532018554149554305,6852331872367173448,17358119938720428424,17586883034942096437,1244310840679898653,12773893472013828324,4278012541921639869,9647236097028251707,15842387211433600798,1706871386202130356,2169020295627728702,16650062063220273383,4269659076148804368,10268452599027186145,12747307212897384543,6481718841607855603,17875829197374681567,17604149691072700405,18338903930282500085,12675396537148633589,9653613103714682906,4968688594439407089,13542632981591611124,1765855]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w3,w4,w245,w2,w25,w53,w88,w240],[w3,w4,w245,w25,w53,w88,w240],[w3,w4,w25,w53,w88,w474,w240],[w472,w3,w4,w2,w25,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 386 [7228120032110935003,17802165762308916299,4674555568125178991,14502922982920266818,10321053106468817096,1459237162856608692,2158380840127626511,4759812492398551037,17419676308380512735,1950109147515059997,15871545201538499295,2598000853234232820,1006474097599575718,17802149223072193527,17298168798455939252,18406457649675040525,16094642566145164829,14918909313270055488,4674641462558985721,2598007618963107842,17561226955123980034,8719777035607793611,1125950420504808967,18238999241759403517,3310162353783176991,17306753195162394560,6072716107880410608,5603061639084655696,136801317781618434,16444599800227292190,720683823065417650,1029151998290813966,4630230730204797768,16086935995618378720,5136142345780987410,4689445543407929102,9657881527763989022,17357003847901413467,2397182936035573277,2739889811252069904,18200511170389066,4774446999804272388,16181765444979449664,9080055024389696]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w472,w3,w4,w25,w53,w88,w240],[w97,w3,w4,w25,w53,w88,w240],[w3,w4,w25,w53,w88,w240,w497],[w447,w3,w4,w2,w25,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 358 [16166524109474738400,31624097074446464,1216007152721335007,7052743000251564518,11575458366406812190,16077291426318000608,4774383229039676178,5598225553992720864,16085525761253202760,5148991462857133074,10092818351036603636,6919230170778175142,11560686745581993826,10584703831355343071,11703744899135364874,3310145929057616524,4486150381615575249,16972943304425418309,3367864718971759499,17372550783605924331,16252121665494901093,17371528746423437377,1256752173461664045,1289175381911416308,1636696822686750385,2462892981308430094,10211832705483604708,17357278782697266011,4958728460385059024,5070791208834235627,16256775617216116916,2661378825206165824,4768735672818471956,12774095529893032161,14358456742162]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w447,w3,w4,w25,w53,w88,w240],[w3,w4,w2,w25,w53,w88,w469,w240],[w3,w4,w2,w53,w88,w469,w240],[w503,w3,w4,w2,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 388 [4825535222139171887,1106631358748569563,1099706110117507469,1447382674924642349,5552689982868471055,6871963835223310004,2478660623095762454,1667140076875014539,17592346770550218606,7740295864009204269,7383570755135533537,1259600936128525495,12839182676372517352,16069321651639267559,342887030904982530,1005348481646464516,17310454980397950890,5052761362808558125,4474169967075741765,3394419044431923816,7256337721615119970,17388223751352485387,12288259084882403106,18052748412499565192,17888201529568262275,1040764855233012269,18231379433413931487,12767125024996909141,16069738411670560539,4475998450129695026,17415722343230822896,1257117772570161453,17740487430512063199,4275467654586725165,7060011300439701407,1702144421469745232,1292809288979379121,4499412747523526887,8634295471807901304,8664776094416515807,13670597219465685022,13668626855974385597,16247820877396228020,206899990151495299,16225900743095234033,360642970781611489,51025083077]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w134,w3,w4,w2,w25,w53,w88,w240],[w3,w4,w2,w25,w167,w53,w88,w240],[w3,w4,w2,w25,w167,w88,w240],[w3,w4,w2,w25,w88,w635,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 395 [4900958388516584198,8355215814535545920,13122952137770533957,16722159308343311207,1041377403126147186,13195004711543894043,3759925402114947315,15808834530880521477,17527838514739927931,11835530147027238707,4629519571844921487,10320929278493756580,8071704498674463811,4759812286235755636,8399191262053802719,16275799661773603551,3311609035487048633,15059209308732406532,4990796811879845441,7665196334004454111,14068970772031226687,3744281728047340644,16083468553011019520,10349459179579596913,4596952288803221672,11546947986693793728,9868542498872246178,6052523299779244431,575325292321582580,4903861725815600133,2512817474368626498,4818677849506410569,4818694658340184570,7146646509918909435,4818571513030980319,14136226049989673475,16069524217359687467,2180279946379734594,5027226942284124640,8518893086032972,16464113247363337737,4747644127117264832,4630797309793157182,4908453364141117663,7728936397804170091]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w485,w3,w4,w2,w25,w53,w88,w240],[w485,w3,w4,w2,w25,w88,w240],[w210,w3,w4,w2,w25,w88,w240],[w490,w3,w4,w2,w25,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 376 [8592939009058408368,16072792300382848884,6990171873505997793,4945621309263754820,17311841411096359082,2603331277096543300,590779695153148932,14216828301442540558,14653786833159543893,16282015992249669573,7732931742314886997,4903046251956359861,5277710673131986955,2175772523345019028,4923912884170261504,5900566419019617349,5496014820845310750,3399733662509123524,4806584661696619258,6945364721034245163,10884623602861213190,15050925101172224479,130849623723864225,4268922668576476666,5342077497755192687,153157594503421696,9634810230638107394,1662233851144401377,17384267154371704497,1237359788500403408,12342872780284642911,17357311797626986891,14136258356832379181,2617767796011118064,229737283392532]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w3,w4,w2,w25,w53,w88,w240,w487],[w260,w3,w4,w2,w25,w53,w88,w240],[w3,w4,w25,w53,w88,w469,w240],[w3,w4,w53,w88,w469,w240],[w503,w3,w4,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 382 [1278174282893717174,13454990631900786694,17421877059222800905,16202808174115348923,4851184949704728082,89446307084689472,3310255874604364001,3312029286983337444,3099235981177253957,8924729152462128171,15059209395002638971,5971511906958320706,12989273926691942678,16992346380987214658,17396226459920416015,12268051307283026308,1779655964118160991,16072813746263973646,16222531024261686274,1428871511907881201,6864294141784690194,3106655908184269650,8536026026114875755,8876038710361488231,215758783640400865,6805985161628691952,265730962621925232,1040860657655757614,460411848238730209,16078682447597799008,18052748412736508529,17888201529568262275,3310579042463221037,4306899127655128997,17559881679559769915,63367127388771629,16133351761414186770,15789200174959001426,1710717006413290363,17293931279524685886,132191789]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w134,w3,w4,w25,w53,w88,w240],[w3,w4,w25,w167,w53,w88,w240],[w3,w4,w25,w53,w88,w635,w240],[w485,w3,w4,w25,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 339 [17800299956183031904,16217022470757265539,2163898787014581893,8205979088151081953,4252777939214070711,459484123606421984,8893961924361696063,4539685534137991999,7165753896464245347,13438811145459240864,16882376794016580597,2323754741881897968,8127856458986109808,18366206007613350623,16115337366268624696,2314915081313258322,15056486689449853152,2612334366852971087,8515733374941670900,6959800793804173348,8018168617415860254,441887482422439491,9548936193396236448,2173658481246372068,16168254663303234564,1244152399755740225,8867026139632050660,8072717749660442848,16467675950429974023,7052670418657870080,11530941168158639684,135703967245312224,5179356372598277360,2327941750814]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w210,w3,w4,w25,w53,w88,w240],[w3,w4,w25,w53,w88,w240,w614],[w490,w3,w4,w25,w53,w88,w240],[w3,w4,w25,w53,w88,w240,w487]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 311 [5022785560797229284,17502326454974957582,12000985681979774088,17736864621307913734,13404479534996185000,16071837321117167779,4795386017634452176,1598197578994218043,7124446396794667520,16279259121843307084,4891449256273976897,16433093741649257691,9287693596343019713,16088794362636473780,4747108765585588258,4688298121998845665,4825535222139171887,1106631358748569563,1099706110117507469,1449704843482505261,5552689982868471055,6871963835223310004,2478660623095762454,5971510937297084811,2627337968861277725,15057188597965139444,16964697086831815521,11607943241327841760,576990316941189345,1156892661724678158,604290495795828606,1009949133760487710,1309679124]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w260,w3,w4,w25,w53,w88,w240],[w241,w47,w3,w4,w2,w25,w88,w240],[w241,w3,w4,w2,w25,w88,w240],[w47,w3,w4,w2,w25,w88,w470,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 394 [2886288111271067058,8277354530528932443,2468609010940976656,2214341256647082465,12684084683395108638,16241655781994357022,2317845338182127088,2369367422154148640,2166829595404216033,13669832304352959759,4255347886382757815,12736656881392738107,18060481794329164563,2823176485341279245,16079102872648545200,17733880115926119794,16093611547120328733,12949590150213727601,1025601485227647731,17416012397540143131,8277400091907749677,12950789981551588281,5514673092961264835,14645952054078110779,2261364958706732551,12876341583837343222,17776318212322307574,1974415080202613773,17757520020302618726,13450916040400668685,47075635238668961,16410975216748853802,2427968625894449904,8277588824841969435,2306268378493288495,13495892851476791840,13384418687189040025,17343907887884459779,6944662783748350897,9944134902434134784,2157257335454587776,253009730964750590,211747277881411374,16072789080266375650,16068967114050925954,81084644665198210]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w3,w4,w2,w25,w88,w470,w240],[w471,w47,w3,w4,w2,w25,w88,w240],[w471,w3,w4,w2,w25,w88,w240],[w47,w3,w4,w2,w25,w239,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 383 [49551750690025961,6108389988714744656,40691688906416988,14652397389814797029,68080702340334051,16535016562416267487,16509691856423318900,5789191869755249926,7734146094811304159,522200981793624757,9225767732485054587,12118606095964904200,13495892851477717248,17484366175320985,16587359651510631253,2164718624338634241,157065108219211835,8959002559113415762,8959290631916604245,6247025969267168636,135303604907193643,10656394472246479630,2175771885584834590,9939543265975857376,6188894018735067360,18278700699248693022,13042685233783234304,17310434484146351603,3351487192293881901,8142463112462690063,8139991876133182461,18280070194680167311,2259546666363247391,2158278677620568571,8140306847935445838,3311395402140353648,17551336065773612825,7578978013747890477,9884828967328912095,18055739302617472882,10583256578729163053,16134477664845225805,17339666963201130386,11736145530792647213,16073559006240256755,1512961186]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w3,w4,w2,w25,w239,w88,w240],[w47,w3,w4,w2,w25,w88,w240,w489],[w348,w47,w3,w4,w2,w25,w88,w240],[w47,w48,w3,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 391 [461354419485058813,5508172576308916326,17736988358658188742,12671633838807912392,12092124450882976266,11579300741600050635,15122854384328387359,4643212225670946302,3312250388797337072,1011800147546207370,11736143833942696671,18027344858927738364,1958496492934002434,4264336187016546863,16070447517450235908,3310710903864754866,3312030787069730615,174271187254193019,3169420001126494943,13767974151680425003,16273807771536908058,14893622430708470704,13239932960155377328,14829536347370084285,16076371887067257729,12889058845882651633,1015305601721048604,12889053312642324247,13939049662654451230,1131211910534338368,8897946741697613836,16074385977672841435,13923753656571900098,1925491952921522879,4259986192402682801,12820371460573762225,12793349453730681779,3310448853015991219,16229587341161472556,13672824974812045169,2162203803347957687,8563262532064608991,14042084993391660830,16683009188765900404,16077418299102342641,14041961849351436226,27553892452605561,14042014599373644155,98639434]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w47,w3,w4,w245,w2,w25,w88,w240],[w47,w3,w4,w245,w25,w88,w240],[w47,w3,w4,w2,w25,w88,w474,w240],[w47,w3,w4,w25,w88,w474,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 441 [4304202898579589963,6127072723671972255,5945560310403303175,11109802568419082975,13239936240708133599,15956814054030170045,6596999230372304671,2157771615589488056,8989993057437998879,3310553504201584119,4933689191141686252,12816971525052743873,16070090445489823560,15194934093120817858,15194930935317212657,17568310088044830500,12478904826595085613,16112979164206915484,819856196464672210,13146815580488736221,8092976557544254963,3312907072764367327,4120218636880048231,3314028869922886367,13176368583779998764,7430778652376022487,7092553746029342941,13439258776301329567,15776665972212662741,15720409335625359105,17501796804615598113,7434867815103544877,16102306965177623263,3310462588087562706,16069160992606456958,17347353370249071074,18366488375716793901,16069110510750072365,16078680659301507570,11077530219254055922,2158379831049207995,5045826416305906476,11838316821293057039,16088467864446569120,4671040971339744498,8205631372353659904,469182779124409460,6858404181716500994,3311517977864183393,1082673714863939695,7070201510621102148,409972720961365728,319884079470736095,4691308867415498868,1417118949600]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w472,w47,w3,w4,w2,w25,w88,w240],[w472,w47,w3,w4,w25,w88,w240],[w47,w97,w3,w4,w2,w25,w88,w240],[w47,w97,w3,w4,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 405 [522200985019811077,17437690401518018683,621215995925628784,5407428194609480823,17358280630839515579,16587359660100573485,765645619403449857,4612812207691144714,17500722078245924336,144680392666844683,554189298181633822,16172567962975733262,80510029024669168,242915009944948226,16149452937197969230,16186746722744131682,2729444354864193057,11077530219254055936,4081069768970223803,5024006485344105759,5445660345139201096,139964265157392158,18396989089946662468,1953309500624582429,3311522353065812015,3094781103350931229,14923522056325639668,122164396663304629,11650846369735121678,17655519773436541353,17416862091434924333,12690997822894064209,8379107591201728589,15488921746316451611,3310659058314264048,14126754358126124845,8025448649399071008,17736864596624416608,3434310301912145782,11530042566796451744,433435191289716783,278950514639963103,278952713665187593,539299627]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w47,w3,w4,w2,w25,w88,w240,w497],[w47,w3,w4,w25,w88,w240,w497],[w447,w47,w3,w4,w2,w25,w88,w240],[w447,w47,w3,w4,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 381 [12365648364857769212,1638363443974837265,12804273893083584177,10035371799008185873,1445116411659792817,1445114676310307092,8174562305031463180,5477467025996608577,10023619603044450564,2510525833366588811,1015194316650812127,2170375199587885419,13032023407669209868,15051536904626101063,9537295852768899628,8422241742645975947,17348394892009726321,1207263908025655357,13164421345007069966,2168583669356672957,1427989679372831863,14970333514401057911,4691266169213012939,14321062944616951281,930851403479460624,14811157259832312299,1337309733918134667,1450144645203701233,1242414059860648204,1013522384131506401,13668637534762481515,10052260527440050110,17369283254915140443,144691385618997565,13740694720711221004,1337319331490222286,10583216094367412959,12745481712049991160,873169156578526902,3229329204988261099,909186250360887474,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w47,w3,w4,w2,w55,w88,w240],[w47,w3,w4,w2,w25,w88,w469,w240],[w47,w3,w4,w2,w88,w469,w240],[w503,w47,w3,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 398 [16077415163711159259,5802657218983589139,13668961560021884752,1042503864319195069,13668439946405410669,9761684195828579863,8508389811121414430,3311784956731528159,1586356685896802462,16217023615157106526,4284927125715203252,12889024716848792567,267208011376690100,8531923704443968047,16751287379089141766,8338198168429911813,17301473017764708791,1807033084550617133,8174446254835885854,1084066471375224343,4255471230563943602,3311558961531912399,3403414196528013289,17561039762012245238,16073807740020963629,11997905032582331826,4681034443223605496,17460281402796738256,16071280710273589024,11592134229835287200,1007267730630410490,1774912200110235562,3310158795153142479,15077472895852551103,9939515782478042079,1950379554350429211,2166795542826324959,8224663046988767424,16681587285885938958,16077414317665937280,8836308172474807331,12733845198225699086,3310400119257280695,14496512177424490391,13239934091107939039,9503012869270890429,928550270645952862,138641609284848]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w47,w134,w3,w4,w2,w25,w88,w240],[w47,w134,w3,w4,w2,w88,w240],[w47,w3,w4,w2,w88,w240,w511],[w512,w47,w3,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 405 [5422410169314439227,32571322178145035,440814771030439173,4612815988623048827,2168336576964321339,8207829521122682806,1041377403126450056,16653769229072199707,445639819835598592,6385826992264479455,11134271428864197557,385108277946382490,12889040049782009333,17324616386193265598,4289811662236584000,15489070144097234747,1218067834675126016,1006737589979450369,5624417275334418254,5624422536610578662,624461764353749471,15194890749569828751,18315575509954407929,2012878070749196512,16127458373881365471,12759262761267884307,11208193710476742323,16082972448520706955,1255112386280100514,16971453117450240363,3364416184449550475,10052337898307903979,14186773693949589643,2374205957190260752,5625210208897593778,16650102563577871636,1084935199852215794,4464226631618662004,18024495455552006034,2584998282441241149,15833666439389845373,17510851264631436264,12819614047564544557,9503011930399160253,140420610734023038,35495550507826672]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w47,w3,w4,w2,w25,w88,w240,w487],[w260,w47,w3,w4,w2,w25,w88,w240],[w241,w47,w3,w4,w2,w88,w240],[w47,w3,w4,w2,w88,w470,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 458 [12365648364857769212,5345193199098687249,17310547315292581360,16080994185044353597,2213215065318821667,12254833875060056422,17421877059222800897,212477382905237947,2539449730341134638,1156883267786649092,8174244529082077198,3099005413357772545,3617147801007500091,876050576112843739,2842068373739815436,78655815163264497,13382933100628791233,11736190766161457434,12738063307243708197,15704440079988469966,11672417270657326865,12618507013658348321,145226653383188241,16222494774702235938,17740768801923981600,15255625357176583561,17739542266610982390,4463551440877468514,3737831826188918643,3737727910150356472,16641839738676031690,13127820237678436155,9199479587815252723,15221599615308742143,3737850517887639355,7129514027180225465,16133848460666461982,2298795147731072513,8205382728033494769,7954185637457760767,3737736307053347551,4463543452474143167,4890667568804600596,17345063541976011251,6987802851800992544,18173114882301419707,4890721471932977981,16118934213195218421,17889387835194287683,11988849570913162301,811737987589480694,17324507805759323632,17442356823094384192,1004490050397861578,12744914978211864667,17465234394730964997,16137591527045059645,17461545462571991123,16087488938509284669,6043672646514505043,7295253065896288066,2613177992337642463,81228886587031024,16826892]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w3,w4,w2,w88,w470,w240],[w471,w47,w3,w4,w2,w88,w240],[w471,w3,w4,w2,w88,w240],[w47,w3,w4,w2,w239,w88,w240],[w47,w3,w4,w2,w88,w240,w489]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 385 [4482740840898277865,4374504547015348713,15712483942122517790,16509691933205597685,445684005865710900,12106818632536646671,11460627371308831711,15365703276494888872,4917351287076230111,12763412502294147295,4272544889709487283,4255351574485441211,4464567256088982495,16082924082639921125,2550127259159490915,459848889661808883,7026142226478490208,6987943954161051151,17415425685547531762,2315543166841939517,16558425640937410128,16509645509961813233,4490620022827859505,8142472766073754083,13788647668700618749,16094473040395447283,16110288428265854531,4467100099322705219,17970452348012847093,18262362501329954365,17789170215922161423,15496729048424648560,14987259379085963519,12826216358989492475,18280668475449614333,15789534531035312632,2305194296734626303,4465255525012356603,4465059407922590934,1674758721227322614,17614667995931636703,16097903517479458365,8592291047403290467,4465376064263713759,907261956089851795,16083182420383921119,4466853810379029363,14028926903663144935,4467064913505021136,7196495184975355764,16216403513584270834,4679452348456231106,17066057378451713292,14415473204396899605,4463212228673141968,9502375577487925016,8160773011785268500,14232464490386149601,3445033671717600]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w348,w47,w3,w4,w2,w88,w240],[w47,w3,w4,w245,w2,w88,w240],[w47,w3,w4,w245,w88,w240],[w47,w3,w4,w2,w88,w474,w240],[w472,w47,w3,w4,w2,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 511 [7871004673156821217,881523605713981196,9502326985446004748,882010901648032695,4254823281083562813,17559783221145357773,3908548032955651133,13924304056112276447,2178918551248810720,4412704018232622289,4463553781255650801,1242178881509596088,15985279976824978749,17018524485272859121,4464232574943622703,6385900028696780776,12817098433161342453,15293660022542306808,5061476794371032031,4465814308434427381,6877544023662518263,18291043465846182352,5124900516158447424,15501352385602068445,15995087266723790301,17437690924766560735,2252312044905822237,2241981114704928079,13969918782600237535,13899281688857373945,876299706749411097,1654737757864739228,11284992888914829124,9889332571255946740,18056021180321221060,8213960768071121213,15704608193157912351,5926171496238951921,6153007643548881887,17599493273593963231,8349486121604895711,4463212227147021811,15932897615643778216,18291123447549253407,9358442612066851953,17428683296420780484,11249413465374137841,17996436171310535647,4465822334734825789,2375193303946878746,360767376798161435,2158414159192407541,7667591787224887965,4904213351619387876,17442377542833302830,855929163750987805,9287690119232228858,10133743741496593908,16429963651651073090,4401213242637749746,11479697827986194916,8597496199595155288,492652610440868831,17305941362645988973,18383437453249358605,17375098520721220849,1124380798150993440,5860272796526906886,16079666922651514117,17772999575053660803,1004305950467048480,7502418702520165935,17294579993736929526,8029058734022601485,4794712887104839233,16080845597691192287,2979]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w47,w97,w3,w4,w2,w88,w240],[w47,w97,w3,w4,w88,w240],[w47,w3,w4,w2,w88,w240,w497],[w447,w47,w3,w4,w2,w88,w240],[w47,w3,w4,w2,w88,w240,w487]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 457 [4331175442075237876,10129080459228880667,5887653035835132148,1088525573640119263,17619279045548904005,14129183956486120450,2254273524942310976,13843849758586646080,9358200717228921075,17924378392776360903,17924378206744358658,16089459263097768962,9961390234008438163,1100244168554598644,16091642547896204789,140372309218029747,10389683325865750639,6043553889173606447,5832288920509079379,8017832064310346719,4465634866045656896,4268837341861502793,10515939244719952116,17658340292325470239,5834556112069291782,17307212353775008031,1103655820294954754,1968343190055108085,11176698205474396988,3581317445411987852,14466372460172768223,4326899364741564883,15196342459654460353,15117894338611064390,16090469218742704323,4412986955367597715,12961129133795918141,17348172605212081479,14127524218583977024,868658226752457856,11186361897688751886,13608115405676658916,8448173749824265433,14110207807675842035,3318101990029726672,4525357677434495953,9889332571250349009,4904941428814790132,14294637474796605761,1015015927260537072,17655615031422895071,13924352815311861565,16072234367550438896,7353358697900342195,15006264510800860672,11965965320136691462,621845988702735626,10655403734896115724,4466062158666022394,17348214572157493226,865832094554442557,13984752076202230796,3285331472]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w260,w47,w3,w4,w2,w88,w240],[w241,w47,w3,w4,w25,w88,w240],[w47,w3,w4,w25,w88,w470,w240],[w471,w47,w3,w4,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 336 [868138869951958028,7864427394327895858,14759010795684785420,17456167800640381120,2165172643158891581,16258550719017962015,5923804978164809200,1428716297914250207,2462919935886674463,4412695252188778764,11672426572163445713,17411465716817472722,2461848301333363005,1563839761502413791,1427935892207308349,12950019894764876000,16408930507132928957,12766331907970313712,4259951909998407875,12745251824759597627,2572596366492246963,7088672437938316847,7602603249890574815,17304570993733929632,2315415373297499197,16073313943034666592,2170930681389711601,8876038710335767014,580410242865963494,505744422294643291,10234697193026424327,16157508157392818178,4464668154115524528,1005110918222307420,137956140783894814,7053204033218670651,2172389107297542174,3040]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w47,w3,w4,w25,w239,w88,w240],[w47,w3,w4,w25,w88,w240,w489],[w348,w47,w3,w4,w25,w88,w240],[w47,w3,w4,w55,w88,w240],[w47,w3,w4,w25,w88,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 362 [13822086272395634235,4255353961674907123,16099310877595983931,7669580190211880899,13190897544744339040,7090652632887753581,765729042685030831,2236700946306148605,4465040843940690443,4464109254276790172,16617760491401132,2315074775057424187,4463293471868980795,16082288156943191276,10032626802301272275,4464106540297735563,16247929685703336492,16279259119698711473,13668640244150218945,14780277135070250942,890458736460663586,5625510365066803384,2509594661049798167,4255360349112418496,4313106471555165147,1419060174109653176,17559570284828300255,4317803306730732861,4268026723792816955,16229581181687905058,16936945415930949825,13177966966255525554,8208051644288163347,4340906347256402911,2193789709485072128,16221545738014273542,13237801216948893553,12889447231411841127,8207843390836980483,16662781728353607710,4499625293307240065,3343951873378160]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w47,w134,w3,w4,w25,w88,w240],[w47,w134,w3,w4,w88,w240],[w47,w3,w4,w25,w88,w240,w487],[w260,w47,w3,w4,w25,w88,w240],[w3,w103,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 327 [16746555732705280944,432874683495824241,16221526559540935438,1288160779319058053,2167331445767464766,4273371681095353063,7366717957622148592,14114003848872124639,4463573272289861380,1042759786969512733,9178723096765927937,10306517991848545784,1234001796850580103,16148710972535520950,17501053031234158066,2162257697405562173,3315178719890768865,5626597377038097946,16069150294719016464,16301658795847587795,8929366939114807488,16244908658888179938,17352016080666747250,151699477988616865,16979118019055579650,17393216977247280826,2945788601371582762,8882343243348509921,8207878592341131751,16081916531079964551,2167362325348578498,8074983799]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w3,w4,w2,w25,w88,w508,w240],[w3,w4,w2,w25,w508,w240],[w3,w4,w2,w152,w25,w88,w240],[w3,w4,w2,w152,w25,w240],[w3,w4,w2,w25,w88,w298]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 287 [5815587963228172776,6653159549882927918,14332721724663956449,16081916532858031751,4995699060994700738,16653770760062377812,7741154390370579793,16648475536930550497,9759837220754510001,14041993229807550695,8583320293462636406,555145750915403381,6926102745712017484,1047019741116871392,2167893944497047676,3310962956661219824,4899991905438300028,1635209590382424545,9114111225677441838,12683960936199783905,1042714561559469687,16081918882821829089,8922720989450041538,8206317081523773710,8680440358546320158,11253918118324594702,17830280066019614583,129199758653]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w48,w3,w4,w245,w2,w25,w88,w240],[w48,w3,w4,w2,w88,w469,w240],[w472,w3,w4,w245,w2,w25,w88,w240],[w472,w3,w4,w245,w25,w88,w240],[w3,w4,w509,w245,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 358 [4963798794575481668,16090833407810813433,17314598135534583507,17313135756952484365,15223518306360405309,6593938796829899618,15267048807853606328,2455666243200605967,2612163290170658369,801203188205346560,16688121905817970443,5901830938932263809,2157355876182138485,3539404706093852524,9502980075947778536,16419844833071198446,8205872998102543873,6438265880812445966,807610043503366158,16419848884304688494,2175489437618921220,6076833739473482208,6139815750555591647,16536340365147563275,2164857653551424768,137709647628554720,17294353763566411920,16091889845100641853,16509686465645729507,7473296285174007089,6594879589842051086,16070883725684637930,860432722844056035,856773546031158512,1215477082382722015,2174658954824515874,16419842916173607136,134670]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w3,w4,w245,w2,w25,w246,w88,w240],[w3,w4,w245,w2,w246,w88,w240],[w3,w4,w2,w25,w246,w88,w240],[w3,w4,w2,w246,w88,w240],[w241,w3,w4,w245,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 513 [18363726466403718893,16135813672697809808,11533613160361490753,13502337106691755790,4463313525356338105,17564007622145601726,140701208563136301,17572816214124338032,207094243413581603,3327594713109769717,16088194863261278943,1945585022284920066,4465775736924730335,16104658900866031614,18083042238551423219,16086291568388783933,1971256474202201900,4467276020538262340,17118446133282082815,17946824644689989613,17946824247004360080,17144518780707138960,17946612041357646095,68342902055347229,17298045750841831439,1108437596330401633,1123119246065230320,1108430930541371888,13839387875266724080,6790856371220659698,18154255354487694303,17367251255448510269,5616838516826447949,3183024924583583552,3313507892752483551,16093900100686110560,5619090318588510163,351138100524867520,5619653266591731184,16081229803935817696,5717587868184867092,1503957419282087419,14034646762875908803,9317374873118526962,7986753512191628511,1069201351760044470,14288860985754048783,7106660201572728933,2278837949786923023,13437616445248769958,1126638825022931900,17560818334534856736,5633426652372351947,4283970870211132912,12833884574768432391,13929065289596620273,1503933388568130482,16072807068313247501,5615991269129719572,506812824667996690,2471898624174474167,17946564071426273835,18363726071005253376,15640981237887733648,16109642812473839870,17298094137920117825,1108437596330401633,1138111014526214640,17734942656759292400,17622458842847587328,4464515147215724491,17808604439837548302,3179627068293865021,18024777428109894879,11758329367253267021,16081442009560206837,2656890876458827044,5407428195077279231,16419858189655972283,11736120379513463295,9286208910621552121,17654637267244867432,4674464962480918557,137816148963024811,16120403916115664670,16078327527933674036,207136936824796212,6786351186760707576,8308567594510254107,3809925772864708379,3435835111109050]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w455,w3,w4,w245,w2,w25,w88,w240],[w455,w3,w4,w245,w2,w88,w240],[w455,w3,w4,w2,w88,w240],[w97,w3,w4,w245,w2,w25,w88,w240],[w97,w3,w4,w245,w2,w25,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 420 [17734906710571286704,18141307459907880289,4463073505487093836,6946375160634024877,11577166421987558918,16069111611559643658,16083284388049973747,17356624405842693428,496204167751110701,3809779212289892126,144680402364075534,16073133741485721094,16077275651427660275,1463089632555631327,3809764811546199007,144753862682300254,13176264832751923954,9155245982252731895,572202405642428262,16133052708192980464,3412506354373687280,1055865046761323143,176478395644774191,4962760415970123534,5618034786419208485,739961434875944836,5616626786868977422,4962918745795518388,23889292155617838,11592223719403520999,13239934091114385021,9503012869270890429,4962686134958285150,5455148099581541909,4910416667623769172,12732999193068916208,1005359969795260596,11221206414129052697,1006766107736673940,5616463745275741447,3838437987559873312,17425235160601851167,16088797267118803261,7299760068781536340,15200132892015940831,3336375285975700703,8998742138509217327,4489056248377766884,1006776428160672988,16081865818024918041,3403625221583664992,4385082791722415053,16108257723647319948,508329394147553392,508328073072941964,3426121173111435487,17419329481845497677,4921868371309039693,15203682712382471471,3334233685882696676,454284932279129311,27]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w3,w4,w245,w2,w25,w88,w240,w288],[w290,w3,w4,w245,w2,w25,w88,w240],[w3,w4,w245,w2,w25,w88,w474,w240],[w3,w4,w245,w2,w25,w474,w240],[w3,w4,w245,w25,w88,w474,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 426 [15914872239413799932,2065757271019433261,13383521602741607595,17506581575078392731,17466170966104031309,15216908864447280205,13970002277850856898,9092188840145202686,6115662989883315167,3261412909183587037,7268583732423243053,6218891488225713971,15192099341689695533,795813168186448962,64012689648237387,15914725260438855644,5618632922761678320,18098836793363127462,12329918090364902651,5616608662272290332,3809869697700323152,6115769881494572533,3256897145671995902,17479560526534001119,3726251437632491053,17565813101920408799,805350375542740557,17585161629883647022,4821441994646308066,10686513366695479700,17338944259737669108,17584108981563974221,4463141998620251981,16502372327776142393,5617119318712991747,17529185352392328503,12732996357593515853,17583373115309572276,13091694955005670626,5304037064537873908,2255229504181604382,17415495916253818446,5617295289885634637,16075121627751117911,18150646889226451812,16442681303565104973,16509635348555976131,4552946487776334002,6070378273160948030,17347951457850317140,10902639714517414477,4994578100372590069,7949385193712059717,5254052777556]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w3,w4,w245,w2,w25,w88,w240,w497],[w3,w4,w245,w25,w88,w240,w497],[w447,w3,w4,w245,w2,w25,w88,w240],[w447,w3,w4,w245,w25,w88,w240],[w3,w4,w245,w2,w55,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 506 [15923396622352694524,11217071684843285980,14465810236337789867,2004187532796119992,4904899716044039391,8931274967868975979,3523056523315175236,1949581187876729316,16667246084117450227,16343709142373162820,18094614326300458560,13816427599479241692,14064173386255283007,2241897546462268237,2025543544048722381,14165188834249350195,5619934742158635665,8277443826673835937,15192527266971442989,16363914952674863922,14185251556093648672,5210099360127245389,15865386897963667939,3151281393972742987,12877246448859294509,15050001146530982710,7268770587753799106,13617967164931067385,3255500947335216092,15128098158953601963,5616327187295571484,8277513095938891760,3160518978608319998,13772519892985785614,5561373329361673720,17605942323028988895,16081567964666787149,14520976532389705604,12736106915868762845,15981336165249564863,14009349574910980818,15866976283216334333,13673735247664891189,18099894127365697999,12889218550047964124,13987285379164615391,3585764436584034753,94001595014126620,17813108383062693087,17605943014951417645,3304566165209085261,16408950949046301395,3662321234244591392,16191760850461930285,16828124833090571008,17829844426349590784,5133832681027543085,58913965186347239,17311856900644855671,5396402012090783821,6127678215517560576,11591984027382666463,2307505805617988149]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w3,w4,w245,w2,w25,w88,w469,w240],[w3,w4,w245,w2,w25,w469,w240],[w3,w4,w245,w2,w88,w469,w240],[w3,w4,w245,w2,w469,w240],[w503,w3,w4,w245,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 446 [816571005029858827,10380401970594403595,17696153799562189065,17329638024095856717,8575081324667183917,3537944697094665499,14974519274102452243,5472352818560163586,16566576943998447188,3842101890553607424,13020110571074565429,12732996319475446960,12731758932256312064,12613228774777283312,11221171141166888118,13518041406470986681,6188503682975895739,16517999689503579183,13327241031505403648,16102588916574670321,17381243498879906964,13015122807026034253,1969757501305925105,1954067392249066447,1751321582320543045,11591988055991878879,17327966743920463349,16815811934688610637,2184442516082516145,16543232813388305379,5900728496897123730,17701765526467174174,5617647979496454477,3595348274433488229,13020110571052544229,5814345789974033584,7574479194169225397,11077618929931754419,4303537529033153359,5620093074149339365,1429415639501444089,5616862082391647455,5815646110714486743,11880260856347727115,13559763728255108435,807610759508939983,9908821926517715006,16102339978659954921,17339788743973734899,3680977248169498669,3314371007585902337,6115622559211712653,2176827273932329783,53]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w503,w3,w4,w245,w2,w88,w240],[w134,w3,w4,w245,w2,w25,w88,w240],[w134,w3,w4,w245,w2,w25,w240],[w3,w4,w245,w2,w25,w88,w240,w511],[w512,w3,w4,w245,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 469 [11880331225046815717,16566840867602517591,13095916992364655856,6816214084504198736,9605599546607527317,4059114622910607669,842185245166003518,8376818964379594761,64473180077137776,6980778093463150640,11532031898381608448,67921165514831701,11325972525563779959,2457563520576663024,2712538410967233792,3435735268784562208,12483405328965110284,16159394850535391671,15853432629755465200,134943498567617986,13141505771567177568,134961711368504929,1005914987731282672,12257578114576923226,11698678309270380448,17572794446928781535,7268548661156446651,1953469255318392308,16347975585218171615,17475337761715006973,18167556272392476749,16347217804627082428,12229695765214180528,3718770130891514314,8584426373530992119,15857498311892578843,17447246408038755115,2428339664859610413,15865563296525200834,1022370044330242852,12745290034031251682,5616112411876543232,12271728925522321290,17315395946091881695,16091365036183771725,14970528888168406948,11205624788526288843,17572890923703904696,454291197861879565,14784737063285733040,2451732754029555184,144959820113698608]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w3,w4,w245,w2,w25,w88,w240,w487],[w3,w4,w245,w2,w25,w240,w487],[w260,w3,w4,w245,w2,w25,w88,w240],[w260,w3,w4,w245,w2,w25,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 420 [816574351015722236,11217230455828187955,17389969748151304425,16073629585751695693,13033253679789726036,4463235722023669585,6065560989488833818,3257515746693284910,12734372927297150005,13020100812833337524,5416998228841922736,12735668842176492333,11221171168557636507,3428289983821879561,17572781924844500316,4962697636100525566,18286500343601377567,206951306686638925,16116480901895937011,14214817495173497586,13033142290429780813,10645155690850299187,12982588233496056499,63968775517189810,14973289832529469667,14929643541321789627,2026225909622289213,5616693857045781555,15882852647046291971,13348091118683885099,11911444128667942386,3617854308005174323,17580713946169859125,3297465179782978786,3663312493539940019,17632963851789327427,15865579016019925837,15923563881800867067,13677347388679584763,2076708282007681855,2025724802769952667,3251348363135798559,17572784191916065564,6115655424593186303,12885693382515175696,1359876178614279974,4552572510388694516,3445422370098]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w622,w4,w2,w25,w88,w474,w240],[w623,w4,w2,w25,w88,w474,w240],[w473,w3,w2,w25,w88,w474,w240],[w473,w3,w2,w25,w88,w240],[w472,w3,w4,w2,w25,w474,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 351 [4662384851236569577,16505139580471862108,5281263193623811218,5828788096018592991,16463838573221533924,16088337689401488386,14167002760039258000,136267511070966863,16446640905810732318,5390607742259990529,13033216432283732687,17646318180192493114,13496711957361845475,4990520324428923620,3117664446588404197,656964674920367147,2180273817568535957,5094942573493899744,4486679978677898030,16086932522180873792,2179378140641381812,16499867367017174100,14751202704051461937,13597982168704109750,14108541556478036748,13066842939135669318,254767799689218864,5705485764352397791,17748110533606024159,136519883318113364,6056876741800177699,4749360644343742036,16463205254641606686,5278465672389869106,4629209910972870879,3739146794024517822,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w97,w3,w4,w25,w88,w474,w240],[w447,w3,w4,w2,w25,w88,w474,w240],[w3,w4,w2,w620,w88,w474,w240],[w3,w4,w2,w620,w88,w240],[w475,w3,w4,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 380 [2181924631376824548,17585217622735978985,5273241139116499939,17583148326497503550,4486118789458639949,13020100812893605363,17533973646894938523,14686173497644872928,12329784976542026703,16437098452974521012,3683456178645644320,4842034039254761793,7722313551590110259,4662384851236569577,13496711987157513439,10584881931023696867,15802555586167735428,16541234408888091107,6076515005126099011,5099446083462972446,5814682629488451201,9288541679772373173,5618091066767040798,16235042861183423527,8936479062075919361,1028914218479062192,12929867889206652992,835782129637927686,16162012447422235723,4952607514550273360,11551821970346151433,437657323155209107,16070049578325803743,5765773212597356404,6003547892964589598]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w475,w3,w4,w2,w88,w474,w240],[w475,w3,w4,w2,w88,w240],[w3,w4,w2,w25,w88,w350,w474],[w535,w3,w4,w2,w25,w88,w474],[w535,w3,w4,w2,w25,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 318 [4630796897395709408,811181326020976183,13033206983716195828,16089471607049043516,2179378140792374224,4984996350384817476,8957082707801851103,793957658957656548,17763005126052350896,8114446340191129389,12734372918426869328,16071993250502718532,10685832011080578897,10609651661658971993,5618369037199078331,3730351869233419447,16437739745693158900,16087056048185482753,16482132028112521652,10673031038002827265,13033216879312772596,3739551492844043855,5617119105830360094,9093528734207698300,16819611183641145828,18180965855219686977,136281454232224436,5383115785412599952,280362605759212302,4892400467912708324,14186127918740332352,17347490921329673544,17722473160851619101,17614949551253183037,2184329716970080077,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w3,w4,w2,w25,w617,w88,w240],[w472,w97,w3,w4,w2,w25,w88,w240],[w472,w97,w3,w4,w2,w25,w240],[w472,w97,w3,w4,w25,w88,w240],[w472,w3,w4,w2,w25,w88,w240,w497]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 423 [16144079801115449675,382907143803372738,43832835043975347,914367118298586633,12118609217212461141,8354300943178608112,2185127833847727872,384027538633006672,3834449130062637879,10739766475105367125,3838193765989041557,136397252292817973,12917244297480946911,4941346771456537664,4463141998745194649,3760756850991383674,13568769891049399556,16110795683256552948,7943774238284928240,5417341426882381140,5619582898153435876,10714314340107019484,12899629502844256441,16445617377528585712,16445942118934483090,16081871188056288755,18430101132079746756,280792064215852877,4662367265307378405,288464430471353355,2203178608195663118,16181437734822236640,5900566418398195280,11217337184451056414,4687739311587867315,4589964301635335860,13488775784655244046,3595054358222227780,3590740278623076894,1129571342]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w447,w472,w3,w4,w2,w25,w88,w240],[w472,w3,w4,w2,w25,w469,w240],[w472,w3,w4,w2,w469,w240],[w472,w134,w3,w4,w2,w25,w240],[w472,w3,w4,w2,w25,w240,w487]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 369 [12876683499061556523,11077530219254082390,2157476228752225211,13600022344500114208,1381810390817287164,3522575131841979169,2529934203017718635,17027533240390008306,6430668453417202755,6293567549625552686,12819796390380506708,815152288653771232,651067022502670821,136003341072161104,16071960444340985614,16380811481862507506,6435172307314102353,10452381044649447214,5902317170664016670,16149435350242157374,1004830850515226704,1392480281994679642,288306108155430064,12734372918438408677,5431538092051050676,10596416871466646322,17500720914250990523,6463761884581602062,6247919733582409006,7740296139961101102,816245675504218601,5900575368604979685,16357261029654142553,208606171887832657,1333]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w260,w472,w3,w4,w2,w25,w240],[w97,w3,w4,w2,w25,w208,w88,w240],[w97,w3,w4,w2,w208,w88,w240],[w3,w4,w2,w25,w208,w88,w240],[w3,w4,w2,w208,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 459 [4846968017054380515,11183903738059498723,5851674624746397237,13020110571099607915,13492274632513860784,2314349981035699129,17610304003909082910,17315848281325348036,5616363528253619533,13569174309369148597,2157422892549390769,17415904413009174437,16475005469257743266,212148450106405298,15339054023377682916,16076598444035010998,12906003209124952276,5696574206217769457,3336057978023251532,5616645003187311839,14470316967010034885,14194236817029059528,4378892796539181851,10511336638995446925,1986572089161565132,3426292611945372207,4488075391567438586,958691555838985183,1998839522897293796,5616473421140282869,17099602450921102285,7369661744209989517,13902828613771117808,7333632861056322639,2160689629260817920,12398140001429288665,8989459936204270127,733817134093941946,4331882488631829242,13343589260064668484,5132823401218458683,16068926298349981172,16492178871704358084,208536681981038064,16491904641983452127,7948273205204126980,13188522261737240786,9101197275663856627,5701206315861717547,18180962410620318796,10214441374346661824,10225737398427778063,14673567680015125519,3432583010780904463,18027783564509036794,13343590048979717568,17637589218867759119,5617270000392842317,16094198067316520078,12559968550537622500,16126913046845842655,581092]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w97,w3,w4,w113,w2,w25,w88,w240],[w97,w3,w4,w113,w2,w88,w240],[w3,w4,w113,w2,w88,w240],[w97,w3,w4,w2,w25,w88,w240,w618],[w97,w3,w4,w25,w88,w240,w497]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 360 [5345496249229789108,1161440335461906190,6946246348472254786,16474179121984551170,3468621980301980674,162162864056894180,5598225553992843822,17569913531592366920,5617136854411437218,4640403778436130030,16491942099583788590,3335208655702793727,2446826376113549482,212865717222254794,16430226692204987648,16653889347597061617,8350090425791696305,1102944171519436679,1442336389602957176,12978437325719338078,4944193679861423690,3107006339099807218,16212413280477725483,1004550949022927691,1029560267410825182,16442893182623351775,3696909802956710128,5908176369823521563,18252520723390094863,7730062504549864420,3436756383175193316,18425346701192272891,2026816525680245728,4458809035893906204,3333539056807108380,5617084064250061609,4989497881716978751,319732]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w447,w97,w3,w4,w2,w25,w88,w240],[w447,w97,w3,w4,w25,w88,w240],[w97,w3,w4,w2,w55,w25,w88,w240],[w97,w3,w4,w2,w25,w88,w469,w240],[w97,w3,w4,w2,w88,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 429 [13374482189378696003,1104879375278081083,5312769592455578702,10254116792381293739,12982588459252453700,18307127281135825586,1004550950123266016,4948644492075917278,6115682523126166239,4894372602274205172,16380152660555936574,17662849436436091376,17662877081090464849,6003846212080328525,14146357263929839443,5617630165747162945,16080703761758347181,4818663444226896628,5906105069756397236,18157196481335598331,4472069898783423283,3585360968616624578,2035029855497478367,17520444161107632924,813802565801145312,3312243961683790603,5616242739775664266,6115737661652988013,337963533529653509,720735075638519302,324063393248834564,6115712638128242160,216788512469569621,385226551239770197,8786553252342668151,11880304206958147440,12685244873011442451,11047498152343024976,1948076078951392501,12713729849535049200,230825236253843025,6004234353259119333,5616522560734322187,5617571267398137189,6044026314533573498,10657085606537192286,6220842528110759413,2185340169894551374,24147]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w503,w97,w3,w4,w2,w25,w88,w240],[w503,w97,w3,w4,w2,w88,w240],[w134,w97,w3,w4,w2,w25,w88,w240],[w97,w3,w4,w2,w25,w88,w240,w511],[w512,w97,w3,w4,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 415 [13045610445460688373,16090786485306480976,16191376406270112991,564321555611949441,16102344829727663327,12731688288770938708,671204610881686272,278948092314513580,136571500392406792,5620480100026097205,16068946789747910073,9433221931513827589,10461353090367746533,10656394475275684638,6364957716184753470,8103172355281642286,12685237960643441072,1031570666477521163,10973877060152460032,8071828078612403593,12731995097841729975,16069318502431756896,2667540692096628995,4079024929415876544,1979088349682604915,1471387492253021874,6994700636062396849,11580074832006463414,2493791033669853642,12836141964495548955,4980736770479300385,5116179689071718451,506426663153032967,4614976376951320644,231097412295192590,506055725685268304,4079024929415876546,8072391028685201267,7400173635430141431,4463078226085961742,3472386224599986208,805364514]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w97,w3,w4,w2,w25,w88,w240,w487],[w260,w97,w3,w4,w2,w25,w88,w240],[w3,w4,w2,w25,w88,w469,w240,w497],[w3,w4,w2,w88,w469,w240,w497],[w503,w3,w4,w2,w88,w240,w497]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 435 [12365648364857769212,58069542102757717,3110697810145894161,3678045810056355691,10761796615720883467,5617312405842550528,6076640530416133525,2185178570239050766,2246006721844882259,13488478020478350005,16357323497008133011,13820363974745711392,3374567303616772538,15250681410947507423,13165907434101929650,2432821841234964704,6115707140620041714,5931789717482984282,14970523692135953235,1203781290526756811,12338371678490926108,1274967950815523739,9574425969389671135,4846800112572281649,8174562400127752977,423086675995980209,3834199759681429020,6775066522423465653,12804106830241540907,13024323390614156783,3594365907222114495,2235438228983454766,4115306860276465971,16082378318174581983,9087999277009875221,5990172329432518963,18378964761847222499,1095310741257531741,16087242663167475231,8133907140226127125,18152879118653837073,2179658570795842539,13024322980501500897,16221465244062564542,4483768293572444609,1023740127760675297,8188181]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w134,w3,w4,w2,w25,w88,w240,w497],[w3,w4,w2,w621,w88,w240],[w296,w3,w4,w2,w25,w88,w240],[w296,w3,w4,w2,w88,w240],[w3,w4,w2,w25,w498,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 341 [12365648364857769212,3544970781713625522,8168951047722724113,12758733114119991984,9910366769346031796,16078339969014411545,8147889212177392260,12831179053842133361,16724979392900586993,9502909859271664305,16653768160435533598,16231059320915591410,3119916050060629873,12356939821231123292,1635113091174857774,5931928307534736151,3321037150576317919,1237103073547922283,12325808929897520683,16074558808851028657,16138453486671826978,3111446334998201220,9321871656112485089,9292003461155699169,17713042146704978196,1347334888758829405,12780840885830131243,17602404838994285234,16335630411943386445,3120060141881438480,12366369301669358428,3125123740752116878,16078464148834218526,3264551038002002947,3765808308417154591,2729025373108775748,3629323119200722416,6770359256477982578,3609036129591833201,16336444683705507619,65189554]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w566,w3,w4,w2,w25,w88,w240],[w3,w4,w2,w25,w464,w88,w240],[w3,w4,w2,w25,w88,w533,w240],[w3,w4,w2,w25,w279,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 284 [5488581912180771883,7733900451949280427,393877921390310507,7723158150054638309,8492484653415979,4991208022467276804,71541948403297108,3124419847628435937,16912108545399073612,1057075611666395409,17369308401225345916,1635212871653728573,1955310241017290609,2728918777169573087,5945417774156181014,12889701364264811346,5547392412456525334,6641503416519187499,8939270863445507627,10033442589244107691,7734568307445855488,424778911303775557,16336066762224231797,5525401532703140692,11397304623022431275,6821682463031201451,17519811572488347179,16112540257339007533,1111229072571310867,16083381548097003342,2729025373120557780,15158549160395955706,6773174006412861298,3545985679779377810,16336444683590164259,65189554]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w447,w3,w4,w2,w25,w88,w469,w240],[w447,w3,w4,w2,w88,w469,w240],[w447,w503,w3,w4,w2,w88,w240],[w447,w134,w3,w4,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 363 [8133933689194875723,1086000151865192695,6770019582296160031,17488932372886006531,18157125131197871088,2025509445023027137,17553812241217456945,8227497360816685917,5616965436413318111,5059195176050701240,1395572388373852995,1382063087020871187,5475087604746991281,14419483648543362043,6133393487628410001,5828523636993094483,6788595569451393875,16365005937733344817,16082691923392805299,3881884307359152260,16226805843332509242,16361033065374282033,858863697280463121,10058992199405341675,1384070795552195017,12924759053968480207,13744902367530989023,16427793059023929023,1289026873067322897,1400082712220656414,16080949849430368945,12731874853873724417,5787731426989873540,18163494716609135071,17486241071103786172,2512800026093152045,12763600926486500138,4463375858781984434,16080530038910218513,2657460098016881796,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w3,w4,w2,w25,w79,w88,w240],[w3,w4,w25,w79,w88,w240],[w327,w3,w4,w2,w25,w88,w240],[w327,w3,w4,w25,w88,w240],[w3,w4,w2,w55,w88,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 300 [14131864290962653672,1706871252133895236,16752406445809854526,16101580818773608384,64414124010796563,16102480780268527940,4922685669581421877,16653891277228480177,8350090425791696305,16090923731408447367,18155390961557403155,8889115334550623236,16680258280589417308,3881952799607569911,12823616068991874047,13672279655555405489,13123057995250251703,9760963120779341837,1431949457542250727,16189945853922709111,16671789211060227569,8924795350355828208,91724826723015547,7054640884481666544,16725933478383386843,16190977488760282641,16239513447963496049,6550617081877307011,15230594390269511135,5829633044291739127,2185167069062792415,16664547830028268001,138611061221136]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w226,w3,w2,w25,w88,w469,w240],[w226,w3,w2,w25,w88,w240],[w3,w4,w263,w2,w25,w88,w469,w240],[w3,w4,w263,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 398 [16742501639218300905,49548521029646275,16360221021525313547,599786952201273475,16517318823155274719,16385324642091687410,8385127474023389313,3338100706412858936,9538050944916459091,13599671003702586571,13526785556689439627,13886501780303087708,13289115395155591350,13862606367177922240,3311484791744503286,5971620471331020722,6718803381391015417,5617501134499233272,17884979254779573135,4067979650277909597,5828700658444033522,6127992476838792019,10739273178805711627,6148642700621565785,14916408168480356208,13076016477811472128,1382024659447518289,1981110706224623643,2178693145165713459,5407584326387979093,5430227673011718988,12732995607963831051,12901499063450776752,13488740339360865776,11077671561266510204,11028114518402177467,13969885553676073301,7058863766866343797,4485005184892002075,12916806792144440311,482777844887499190,2512730612959658463,3313826749768478204,5472968519355457432,6772012920473760229,16515929019757485907,1100531026390015745,5725429454303]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := [[w333,w3,w4,w2,w25,w88,w469,w240],[w333,w3,w4,w2,w25,w88,w240],[w503,w3,w4,w2,w469,w240],[w134,w3,w4,w2,w88,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 319 [123691027458956811,6158399394962609119,1787737442020864231,5814159260819435827,17697264828949934261,1947320714463146013,12682767602086522352,5778978502197583441,4986950665506082862,13005345434091504716,18027703089342713420,4932698463808906402,13165195176205569567,337963534119909780,5415048521592821003,11028112143137649567,13348389880354315765,4693841051552834619,2184324115977880910,9113102519108829744,12819517124123907551,6262323528436765152,12745199073928040929,58274704918085632,16361995528823086862,3557370781280862481,16539848230897811742,17660920314595743104,1289652776097622349,1535975228407968051]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := [[w3,w4,w2,w88,w469,w240,w511],[w512,w3,w4,w2,w88,w469,w240],[w226,w3,w2,w88,w469,w240],[w226,w3,w2,w88,w240],[w3,w4,w263,w2,w88,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 314 [16423497457093033656,1490985519176432579,1024721988725934721,9337336023513013048,17608497176895157009,2238040658572874211,16226848656025788175,13164328136069265075,16648469127003051286,16077419723298337968,4998417136786207317,8598882362303271399,4483252595110451059,6770016915063321532,16081853531437523380,13033714678857871445,6426171952417410582,12890828454615888355,6769725842650381872,2184777387478279525,17783788396906491475,13598994967913268573,13383776475723578555,816677703750741052,16086153546778407091,17320267676189546900,16190978679461393887,9889395376657215067,14941071294323065065,16509693026434100824,6301069919036001777,17659426761132597006,6044856947971525197,1498695873745694]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := [[w3,w4,w263,w2,w88,w240],[w333,w3,w4,w2,w88,w469,w240],[w3,w4,w2,w514,w25,w88,w240],[w3,w4,w514,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 249 [5407498289464187211,12901499076340288267,13489584764294143472,16842224263336017081,6250730560605623632,16119893742710552334,4320323263952534613,17957504354893174239,10994941134181213021,5715530681262430254,3328504062828470107,16806930118097968785,3987338619497557587,11915950553429832990,2199415995502572517,14149259738083116212,4472273788165643332,8680556873181021928,4465116613528643598,4922685400502531890,2253902146293364193,8553146492347813454,12989702835738568535,2198848481874615920,17502991539055261815,16232455906841276989,129199724401]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_62 : List (List Nat) := [[w3,w4,w267,w2,w25,w88,w240],[w3,w4,w267,w25,w88,w240],[w503,w134,w3,w4,w2,w88,w240],[w503,w3,w4,w2,w514,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_62 : LevelN true stop_T 8 stop_d_8_62 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 262 [13025735861533454824,13021226695627421120,12733774800926699696,1047025607281325405,2199859400027924604,4465174113497805281,2286753227791726402,3321036723611180638,15217091133616351083,17430991308855590391,18299496507278081069,1539656158806142797,1217960812130202087,1040530184961386574,13669935257526515467,9761684195761470992,17833466033058472222,17644915654008459837,16527632183333428766,6769041417112588519,16128900959819786052,12745199048262647381,17356899549471211520,16190977626081787988,2168457098888022865,9504704153916165621,17829862937328482535,9360546547594425693,9502910020725902110,6779576664279024382,12457445]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_63 : List (List Nat) := [[w503,w3,w4,w514,w88,w240],[w503,w3,w4,w267,w2,w88,w240],[w503,w3,w4,w267,w88,w240],[w3,w4,w267,w2,w88,w240],[w3,w4,w267,w88,w240],[w503,w3,w4,w2,w240,w487]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_63 : LevelN true stop_T 8 stop_d_8_63 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 275 [11591990966451930087,13050880995822622589,2184775090307145296,1040526020292016097,17575285854769254008,6770386267287844189,16190977294667409173,1166406181798087517,16239511732782950174,8650975839318118011,1041869758036146190,5815587526924111473,16221492936230297886,13020105193767344519,2157471288240681140,16071958090846524849,10140278260050998625,1839027311087226041,16077391640235241865,17376679503633256453,423090281552799805,6770060187652873712,5828154201208119121,9914697007425086943,12757383875379530571,10959124723667443184,6815035957756582040,7340680879113526773,6771128621920899350,6044145208014790966,16221492935157474571,85007953]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_64 : List (List Nat) := [[w260,w503,w3,w4,w2,w240],[w241,w134,w3,w4,w2,w25,w88,w240],[w3,w4,w2,w156,w25,w88,w240],[w210,w134,w3,w4,w2,w25,w88,w240],[w3,w4,w515,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_64 : LevelN true stop_T 8 stop_d_8_64 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 319 [5881196108743307569,2167469331239777505,16216137395153377611,5422399226698767283,17310430183694207755,1306443211962315085,17501053152165234182,65901316798545932,2458404317858300064,5495731730316796384,7340968847329740228,13899370997626462750,6776229097714797383,8711088558609538602,8594121794505416263,4806584810765308388,4540679421866193588,12684557145668105399,1387916842196328195,4900955023441158434,2370584461478327008,122635382329180394,342306969914188318,16599707365432148060,12443582164367050273,8354179380255784990,290208420418582272,481932450678376197,5622502100583046958,12452322]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_65 : List (List Nat) := [[w3,w4,w2,w516,w25,w88,w240],[w3,w4,w516,w25,w88,w240],[w3,w4,w579,w2,w25,w88,w240],[w3,w4,w579,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_65 : LevelN true stop_T 8 stop_d_8_65 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 229 [14030334295829295592,9502909859271918260,16683435869069671534,2584912797559234176,1459182001614440313,9292967718786135902,1460589358261159607,16655822114329387371,3107046011393547796,16721434919481631006,16102499787452390929,3845501725326723429,14030052808525223143,13219721551499543221,16752409716808420978,1290297203805292480,9292963488432580382,363565475409295031,16243107704912371189,15730493949431674546,6770042595684820191,1722421652378476880,2173864719619844142,8205873539322905569,16277801188775550782,31555185]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_66 : List (List Nat) := [[w3,w4,w2,w25,w88,w506,w240],[w3,w4,w2,w25,w506,w240],[w3,w4,w2,w25,w507,w88,w240],[w3,w4,w2,w25,w507,w240],[w3,w4,w488,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_66 : LevelN true stop_T 8 stop_d_8_66 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 305 [3102543325520114152,6641485824601574510,14332721724663956449,16081916532858031751,16081896481112947235,1445185299140269573,6158509000172365598,1636742966743561911,8266200859523181358,8680440358546320142,12843688786786379790,16219535891196403575,16335092608083122033,5488581911912324721,8583442943785524267,1722763259318636152,5616120411477698334,219354701133529274,8605096726088249347,6187721482063755091,9647109722497719925,4472605158670215966,8205873535034814952,11080841629523758,8454909578156668383,13097229415466787150,14605226242321069250,16334573349252426423,6770447216656905988,13106023396093976423,3128641958770076502,17461264846051896110,16126050996896871725,16077378776744194611,3326754832867571973,1977133]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_67 : List (List Nat) := [[w567,w3,w4,w2,w25,w88,w240],[w525,w3,w4,w2,w25,w88,w240],[w3,w4,w2,w636,w25,w88,w240],[w3,w4,w569,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_67 : LevelN true stop_T 8 stop_d_8_67 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 261 [5488581912180771883,8362669370432519339,8206833258629291844,16281716293561425479,503887947648166699,4464162473875930795,4479750456980266803,13097229432646540880,14045240469152249282,3102984558721883911,1662227482774935313,3106944856404189547,12326667375919358641,1455752768444346593,23990578947019743,14971309738436941025,14030334295759241908,13243599702026085045,13363832981344993514,4831872285426235882,2181840383694351150,16459367204914683378,7732165349922485329,14030334295896404963,13243591236510925492,8301509318465274090,12921745883622421047,16081833869136278198,12962272507950408131,1506]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_68 : List (List Nat) := [[w3,w4,w2,w25,w496,w88,w240],[w3,w4,w2,w496,w88,w240],[w3,w4,w2,w637,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_68 : LevelN true stop_T 8 stop_d_8_68 := levelStep_fast (nl := 1122) (nx := stop_x_7) (decHints stop_P 174 [3103308977511947819,3124419847633251148,12802341835845656862,13901125281127248154,1435165546201660087,16073473372563103566,16376151876372927795,3106940460850869056,9084655533248655585,1635205886533266283,2173864104654105390,1435167745224796849,16081859995363257131,1022614169060259252,12876038910174654741,16335091440207954194,2198011187074448913,2177349089089188321,33075129446881]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ stop_d_8_7))) ++ (((stop_d_8_8 ++ stop_d_8_9) ++ (stop_d_8_10 ++ stop_d_8_11)) ++ ((stop_d_8_12 ++ stop_d_8_13) ++ (stop_d_8_14 ++ (stop_d_8_15 ++ stop_d_8_16))))) ++ ((((stop_d_8_17 ++ stop_d_8_18) ++ (stop_d_8_19 ++ stop_d_8_20)) ++ ((stop_d_8_21 ++ stop_d_8_22) ++ (stop_d_8_23 ++ stop_d_8_24))) ++ (((stop_d_8_25 ++ stop_d_8_26) ++ (stop_d_8_27 ++ stop_d_8_28)) ++ ((stop_d_8_29 ++ stop_d_8_30) ++ (stop_d_8_31 ++ (stop_d_8_32 ++ stop_d_8_33)))))) ++ (((((stop_d_8_34 ++ stop_d_8_35) ++ (stop_d_8_36 ++ stop_d_8_37)) ++ ((stop_d_8_38 ++ stop_d_8_39) ++ (stop_d_8_40 ++ stop_d_8_41))) ++ (((stop_d_8_42 ++ stop_d_8_43) ++ (stop_d_8_44 ++ stop_d_8_45)) ++ ((stop_d_8_46 ++ stop_d_8_47) ++ (stop_d_8_48 ++ (stop_d_8_49 ++ stop_d_8_50))))) ++ ((((stop_d_8_51 ++ stop_d_8_52) ++ (stop_d_8_53 ++ stop_d_8_54)) ++ ((stop_d_8_55 ++ stop_d_8_56) ++ (stop_d_8_57 ++ (stop_d_8_58 ++ stop_d_8_59)))) ++ (((stop_d_8_60 ++ stop_d_8_61) ++ (stop_d_8_62 ++ stop_d_8_63)) ++ ((stop_d_8_64 ++ stop_d_8_65) ++ (stop_d_8_66 ++ (stop_d_8_67 ++ stop_d_8_68)))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 stop_l_8_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_8 stop_l_8_9) (LevelN_append stop_l_8_10 stop_l_8_11)) (LevelN_append (LevelN_append stop_l_8_12 stop_l_8_13) (LevelN_append stop_l_8_14 (LevelN_append stop_l_8_15 stop_l_8_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_17 stop_l_8_18) (LevelN_append stop_l_8_19 stop_l_8_20)) (LevelN_append (LevelN_append stop_l_8_21 stop_l_8_22) (LevelN_append stop_l_8_23 stop_l_8_24))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_25 stop_l_8_26) (LevelN_append stop_l_8_27 stop_l_8_28)) (LevelN_append (LevelN_append stop_l_8_29 stop_l_8_30) (LevelN_append stop_l_8_31 (LevelN_append stop_l_8_32 stop_l_8_33)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_34 stop_l_8_35) (LevelN_append stop_l_8_36 stop_l_8_37)) (LevelN_append (LevelN_append stop_l_8_38 stop_l_8_39) (LevelN_append stop_l_8_40 stop_l_8_41))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_42 stop_l_8_43) (LevelN_append stop_l_8_44 stop_l_8_45)) (LevelN_append (LevelN_append stop_l_8_46 stop_l_8_47) (LevelN_append stop_l_8_48 (LevelN_append stop_l_8_49 stop_l_8_50))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_51 stop_l_8_52) (LevelN_append stop_l_8_53 stop_l_8_54)) (LevelN_append (LevelN_append stop_l_8_55 stop_l_8_56) (LevelN_append stop_l_8_57 (LevelN_append stop_l_8_58 stop_l_8_59)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_60 stop_l_8_61) (LevelN_append stop_l_8_62 stop_l_8_63)) (LevelN_append (LevelN_append stop_l_8_64 stop_l_8_65) (LevelN_append stop_l_8_66 (LevelN_append stop_l_8_67 stop_l_8_68)))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 313 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w4,w2,w25,w88,w240,w243],[w270,w4,w2,w25,w88,w240],[w3,w4,w32,w2,w25,w88,w240],[w3,w4,w32,w2,w88,w240],[w3,w4,w2,w25,w53,w88,w240],[w3,w4,w25,w53,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 313) (nx := stop_x_8) (decHints stop_P 430 [18072854788115713965,15767011778901290412,13900002699948829946,359531110906926053,1511872150582525519,17685373940205534271,16555767368098574647,5493930212921042611,17374442879139382270,10356298301216366504,7743657327466483484,16788749904878301470,5509528850300165739,6849543739992290759,16247580525140696951,16653897420581076083,3420235504274605952,17359040229950337787,13616469708155303913,9185027633870010871,8750228483281973255,9430834973426888462,1006378014114445151,14487507567087843273,14487507567087843167,18199291787663578975,11592115950454337960,16105049149273071488,9268653295639953568,6061273021620943089,16075342868247441839,14131729174500342081,12652846790377159409,17541381189256017940,5977735993478018102,6648653833351156471,8021741545916134596,11472632250654348019,10662623448606738459,4559833685574631303,17911933457408162953,18012073004146880915,17503093657126499759,9592094712379518940,16087168282884919775,6553049099663178577,716740273386486575,17397811500676423159,17609601498493167133,7717902326695941661,12616466206616842932,8652556130800741113,3960123360464532783,1526499225388905775,17902186696839329071,9889774212707481747,2445886976738429247,8962690942301305647,7052380932897898447,2818674413179182591,2157528175795969521,1814359]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w47,w3,w4,w2,w25,w88,w240],[w47,w3,w4,w2,w88,w240],[w47,w3,w4,w25,w88,w240],[w48,w3,w4,w2,w25,w88,w240],[w3,w4,w245,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 313) (nx := stop_x_8) (decHints stop_P 484 [4680866009187664911,1042521872936716364,6878999912179758511,11508700334258115581,16098994767401524721,7892190198659989361,1111664808770375535,7885029954032582900,1111616111947871247,1616582192118175444,12896954222070411144,12895917863641579767,17805177877968761592,17446781084905109496,16080135416625100666,2158774392381633409,9358348212987092840,2160463243852509465,2157962479639060424,12666359999519383544,6421560537107217789,4679779832544826321,17432079013564607853,2157401104470478720,10511306001512259465,2158312265035095547,8029215495587749865,1111616111894298879,18324985519387244244,9294074486902722368,18099827243747441455,17339385495603064704,17627616535103085085,8799460422047324701,4438893336431902013,3437082423539979279,12258227811813302155,17964595855339790815,17786842962064439837,7860703362344351552,17904208875343639663,2015106515109869746,1722612228264407519,8414718282476024087,14360937387313710535,8609893057841563511,16648134300857006399,10312812902078946801,8340410833568472560,8625604612825246494,9759837220871603742,9358249617342234855,2159319758607269745,16137239824424036315,6697684762257125456,17509484477522693679,18316125387373084463,3450599746412883954,18387966325246911231,17856243854345121717,10806773770824015765,17969329499398340127,6909077492296720277,16283151351970502137,16005676519382187551,11464772662583827954,13969933076248256372,16129067853521100275,16108282915973887681,2159109722343209409,17776502387333082044,2159669384933662583,11664103261155221288,13970144182564506609,13806943535979240959,16108234375920612053,17713184331732800465,16108564392389340445,2160551204866619857,3309334277172178381,17429457331364683565,11675]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w3,w4,w2,w25,w88,w474,w240],[w472,w3,w4,w2,w25,w88,w240],[w97,w3,w4,w2,w25,w88,w240],[w3,w4,w2,w25,w88,w240,w497]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 313) (nx := stop_x_8) (decHints stop_P 467 [12731688534521125195,16275811188658735876,2158843479015048387,4368293399782186062,16094053878785983675,1006495139028885488,16111562791671069951,4303531262677352432,9358327322218077680,2159123376623270388,4796126205080362988,5785403545354828383,16090358362305658910,16131363850691232865,3887082426614300385,13000603488503419731,6247717481955319602,8958997445679516492,17854831944447757817,9797393617073990429,14492004842579369456,12928532643438785904,13020110571099597650,1004496553257252016,5695699718707828089,11027551440006870193,8133313009561473211,9592100747420078993,2161023481363911135,17536839240063512696,8017800778520411933,386112581806280765,13771432834998399455,6648947196140275955,11959976747770220767,1005023205289600500,16136148966413661439,207086366485250033,13969937543104310769,12971175528665930745,18320472820079864642,16425869249614964237,18320477317987558388,18320477317987526925,14122795717051246861,17610479785299316959,18041249658778809509,6873894219987439525,7276233314377115130,4746660958009883231,11664191222247972684,13969961130669907444,4103889626231757817,206972266194466111,17943149607017303030,16122937222094626861,1148468436878294274,13695281471686697214,2000367629554072514,7763127944867490748,13568267454656555838,3362800146942176092,3133395020672605803,9358397690955362731,17852017692532940282,7732731087347260701,13772339649364831006,2191934901456133917,13191802753592011633,16625058774154030578,1359856377143358129,45528762]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w447,w3,w4,w2,w25,w88,w240],[w3,w4,w2,w55,w25,w88,w240],[w3,w4,w2,w25,w88,w469,w240],[w3,w4,w2,w88,w469,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 313) (nx := stop_x_8) (decHints stop_P 382 [5488582534960532523,7745081039888546859,1347344928265171214,16072832228831322807,14032023153941069074,13559137930546234043,2209928674594765867,17374442260624632497,9358399745520821277,17924077485595172348,207120476607036701,17374442245111663606,17303638042864509229,3120549426044277293,5510081265970309227,988010659458086343,9762803334520487344,2166768044584368071,17812350015657341159,3023295590016959021,206884439097547767,16102353346213912088,17831634281196911520,5443049017076834861,13020100812939676427,14216750267001146228,5428791045385833557,13513485777557262927,17854688920232482967,17982758724929158296,8030350347335594541,18186062979041011193,17805858470816118813,6155609207310637853,17952156874991792607,16076150026374849069,16078182661057542946,16093461685581848082,18131737351601196322,3312382330088710701,7714124450629103875,12734372933744145077,5814346477101953204,12927570307158061237,11065227293660658587,3665816818419718543,9015630016018591217,18015207457803522527,14492008917927670573,6048666342393197279,8362608167136317663,91617894462773]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w503,w3,w4,w2,w25,w88,w240],[w503,w3,w4,w2,w88,w240],[w134,w3,w4,w2,w25,w88,w240],[w3,w4,w2,w25,w88,w240,w511]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 313) (nx := stop_x_8) (decHints stop_P 377 [8630951279618454727,16096760010146319992,16679635592318711602,16747495519793158386,13189651810915234993,4472283016637495156,16221551859315143144,5728525332623855217,12695072690749247091,16102570087514272225,825532083858209330,940679532631322807,8949461370201997176,18389006395329295071,8176724731344782381,17343560836043020673,797343918991982877,9622373269654255695,206978309902403865,17658898010288086812,7331944174279922733,18066768181682552924,963546217315875341,4818582767810772671,1043022675974479622,9973339102854710961,8531907942607032799,10363097153502535686,17837527631045109790,1007270989723646477,17393428474069819834,17488004959688451613,17297431027704002535,17659422404568395549,17833729915731644973,14416339127078724397,13581663212947620539,7763127944867508668,6682299603607667006,12358283832131816120,8940403356718250680,2159217163093546769,1635565219132416733,17450869599077739278,12745589828186714391,8157939182354]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w512,w3,w4,w2,w25,w88,w240],[w3,w4,w2,w25,w88,w240,w487],[w260,w3,w4,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 313) (nx := stop_x_8) (decHints stop_P 278 [8630951279618454727,13795702075536707192,7756375006830861951,8953964974123902734,13216908417622531870,8917896657195547782,7763127944856107975,7718748543257798718,15122937298371667742,16102372441626374158,13035307444024012850,2000367629554072514,7763127944867490748,13568267454656555838,5668643156155870044,3133395020672605803,16093364751661789611,15122840706371942033,85000984242493695,17501761395848060523,1454087709500966189,17489468236701492912,3120549424752432429,5488582534960532523,3133395021461158955,3831983714407210766,6137830503944498033,16624566194140162859,14032023175684338353,13559137999154561723,13447584846581578795,16911314203655713254,18135902192330204852,2157605880787492842,16624650210151874334,2688421461061186225,61927542379]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ (stop_d_9_3 ++ (stop_d_9_4 ++ stop_d_9_5)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append stop_l_9_3 (LevelN_append stop_l_9_4 stop_l_9_5)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 26 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w25,w88,w240]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 26) (nx := stop_x_9) (decHints stop_P 52 [6650792232755142268,6650792232755158092,71631445838579535,18113274284368788815,5708300913092939699,11487461068908480504,15635530030894766075,17829587561198952299,27428]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 4274903095734352
def wit : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [4, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [14, 2]⟩, ⟨.and, [13, 6]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 5) (p2 := 13) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129461__k13

theorem PEqualNP.Outside.V_meta_129461__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4274903095734352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4274903095734352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129461__k13.upper, PEqualNP.Outside.V_meta_129461__k13.lower⟩
