import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129673__k13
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
def w0 : Nat := 14757395258967641292
def w1 : Nat := 17506321826814554866
def w2 : Nat := 17216961135462248174
def w3 : Nat := 17361641481138401520
def w4 : Nat := 723401728380766730
def w5 : Nat := 12297829382473034410
def w6 : Nat := 13889313184910721216
def w7 : Nat := 868082074056920076
def w8 : Nat := 12731870419501494448
def w9 : Nat := 16927600444109941482
def w10 : Nat := 4919131752989213764
def w11 : Nat := 3472328296227680304
def w12 : Nat := 17438203843052630528
def w13 : Nat := 17072280789786094828
def w14 : Nat := 18374966859414961920
def w15 : Nat := 17207390840222969548
def w16 : Nat := 5832250510525092080
def w17 : Nat := 17294086455919964160
def w18 : Nat := 18082228416801733360
def w19 : Nat := 3029279922503428618
def w20 : Nat := 14973571339666640844
def w21 : Nat := 15046755950319947984
def w22 : Nat := 15924971278159633664
def w23 : Nat := 2459565876494606882
def w24 : Nat := 11574427654092267680
def w25 : Nat := 5497853135693827148
def w26 : Nat := 11529390970613309440
def w27 : Nat := 6845575888801652480
def w28 : Nat := 720586935663331840
def w29 : Nat := 17654379923751630080
def w30 : Nat := 12249977906276641280
def w31 : Nat := 4957412933946328268
def w32 : Nat := 12153149036796881064
def w33 : Nat := 18158790778715962368
def w34 : Nat := 9982943851654580874
def w35 : Nat := 14916149568230969088
def w36 : Nat := 9847833801217706154
def w37 : Nat := 17577817561837401072
def w38 : Nat := 13902824189954408688
def w39 : Nat := 3674993371882992384
def w40 : Nat := 768438411859724970
def w41 : Nat := 1080880403494997760
def w42 : Nat := 11577242446809702570
def w43 : Nat := 13892690936171643084
def w44 : Nat := 18229723555195321596
def w45 : Nat := 9838263505978427528
def w46 : Nat := 12295014589755599520
def w47 : Nat := 18442521884633399280
def w48 : Nat := 18377781652132396810
def w49 : Nat := 67555025218437360
def w50 : Nat := 14703351238792891404
def w51 : Nat := 47851476196393130
def w52 : Nat := 57421719896064192
def w53 : Nat := 18230009076031291562
def w54 : Nat := 12297265702375041536
def w55 : Nat := 18229445395933298688
def w56 : Nat := 57421771435671756
def w57 : Nat := 216454188421414896
def w58 : Nat := 12297828652328593920
def w59 : Nat := 18229445447472906252
def w60 : Nat := 56295819988959424
def w61 : Nat := 144391096808569584
def w62 : Nat := 264913582878960
def w63 : Nat := 12288258503118203392
def w64 : Nat := 18172288589620113456
def w65 : Nat := 18158514526419419328
def w66 : Nat := 18432387754677305088
def w67 : Nat := 17940354033390252272
def w68 : Nat := 18446462603027742720
def w69 : Nat := 18302049378547658992
def w70 : Nat := 18229710309516177648
def w71 : Nat := 18398611856975790080
def w72 : Nat := 14757382013288497344
def w73 : Nat := 1152641060690657520
def w74 : Nat := 38281473014890700
def w75 : Nat := 17938111029669066992
def w76 : Nat := 48037663028718080
def w77 : Nat := 11529216079544975600
def w78 : Nat := 6182596765377429248
def w79 : Nat := 12152963597288865792
def w80 : Nat := 12297641735351828480
def w81 : Nat := 18229458641612442636
def w82 : Nat := 2450145114836740608
def w83 : Nat := 3472540227093983472
def w84 : Nat := 18226345803934399728
def w85 : Nat := 18408182006186180608
def w86 : Nat := 13310653615375446256
def w87 : Nat := 17169034600417372672
def w88 : Nat := 12269118496755198532
def w89 : Nat := 12153228510871744752
def w90 : Nat := 144865785184168618
def w91 : Nat := 18446727516610621680
def w92 : Nat := 18374779942438196480
def w93 : Nat := 1081144286285725440
def w94 : Nat := 14757170082422194176
def w95 : Nat := 18158777584576425984
def w96 : Nat := 18229446220567019712
def w97 : Nat := 18445898553562562304
def w98 : Nat := 54044020174749888
def w99 : Nat := 18229446426725449968
def w100 : Nat := 18445899584354713584
def w101 : Nat := 1030792151280
def w102 : Nat := 3377751260921868
def w103 : Nat := 18084480216615942896
def w104 : Nat := 5787214514240901360
def w105 : Nat := 18388477864458649392
def w106 : Nat := 18229498378649874480
def w107 : Nat := 3529750016123744496
def w108 : Nat := 18216199304472490176
def w109 : Nat := 281251638476748
def w110 : Nat := 12288259379291531980
def w111 : Nat := 18229723503655714032
def w112 : Nat := 17940362829483276528
def w113 : Nat := 2488425711678302720
def w114 : Nat := 17361377392189243584
def w115 : Nat := 219553831959921420
def w116 : Nat := 18230554734446506224
def w117 : Nat := 18230567928586042608
def w118 : Nat := 17940925779436828912
def w119 : Nat := 18226332609794863344
def w120 : Nat := 3675217672255110912
def w121 : Nat := 216453157629263616
def w122 : Nat := 18432107379212156928
def w123 : Nat := 17361377598347673840
def w124 : Nat := 57608688412437196
def w125 : Nat := 17361465559277916400
def w126 : Nat := 876173328588
def w127 : Nat := 18374686483949813760
def w128 : Nat := 17063260207411159232
def w129 : Nat := 262559940800204
def w130 : Nat := 18229657326799601856
def w131 : Nat := 71776995251257548
def w132 : Nat := 57434965575208140
def w133 : Nat := 70932724939751664
def w134 : Nat := 18374687360123142348
def w135 : Nat := 18172025531463106800
def w136 : Nat := 57701270727491328
def w137 : Nat := 18393920240858977536
def w138 : Nat := 9838263798036203724
def w139 : Nat := 11578931597318070512
def w140 : Nat := 3472329120861401328
def w141 : Nat := 868082898690641100
def w142 : Nat := 14699750063333179596
def w143 : Nat := 17307334402806644976
def w144 : Nat := 15982393049595305420
def w145 : Nat := 17723060848877172208
def w146 : Nat := 14757170958595522764
def w147 : Nat := 2497996006917581346
def w148 : Nat := 17293823603921387760
def w149 : Nat := 18374967443530514312
def w150 : Nat := 8140380504461963504
def w151 : Nat := 8429736780587888880
def w152 : Nat := 17363893315312349432
def w153 : Nat := 18446463152783556736
def w154 : Nat := 17327863968529182840
def w155 : Nat := 17363893280952611056
def w156 : Nat := 18446463187143295112
def w157 : Nat := 18408182590301733000
def w158 : Nat := 12297828798357482018
def w159 : Nat := 8574984534393648896
def w160 : Nat := 8102240645108789488
def w161 : Nat := 9838113388281462784
def w162 : Nat := 15924821744578221312
def w163 : Nat := 18413247456256524032
def w164 : Nat := 2459715994191571626
def w165 : Nat := 8575134067975061248
def w166 : Nat := 9847684267636293802
def w167 : Nat := 16195191379033383104
def w168 : Nat := 3526372316402430192
def w169 : Nat := 17348130476094714048
def w170 : Nat := 17361376567555522560
def w171 : Nat := 922126094231669964
def w172 : Nat := 12249978490392193672
def w173 : Nat := 17831985136539267072
def w174 : Nat := 8608349214746279936
def w175 : Nat := 12288071586141437952
def w176 : Nat := 18446742978492890880
def w177 : Nat := 9838262921862875136
def w178 : Nat := 17726151576063570160
def w179 : Nat := 11529479962335703280
def w180 : Nat := 14974399220382941376
def w181 : Nat := 71777149870080240
def w182 : Nat := 17365863605790044400
def w183 : Nat := 17294087486712115440
def w184 : Nat := 12304021926451391168
def w185 : Nat := 12253355657537563148
def w186 : Nat := 12307398801538984448
def w187 : Nat := 17365019180859715824
def w188 : Nat := 17307598285597372656
def w189 : Nat := 12249978782449969868
def w190 : Nat := 3378575894642892
def w191 : Nat := 18082139425079339520
def w192 : Nat := 9838254675525664896
def w193 : Nat := 9838122218734225416
def w194 : Nat := 720763587668257450
def w195 : Nat := 12249978636421081770
def w196 : Nat := 12295013902560832000
def w197 : Nat := 17294087280553685184
def w198 : Nat := 225176545447116
def w199 : Nat := 723578337436019370
def w200 : Nat := 14754017507706719424
def w201 : Nat := 16195191516472336608
def w202 : Nat := 57421917464559854
def w203 : Nat := 18437172829282500352
def w204 : Nat := 2450238573325123328
def w205 : Nat := 2315115122590281968
def w206 : Nat := 15986934255957377024
def w207 : Nat := 48038393173158570
def w208 : Nat := 6148914326164296960
def w209 : Nat := 62486345332686592
def w210 : Nat := 18432388304433119104
def w211 : Nat := 2497855853544745642
def w212 : Nat := 633891319966337228
def w213 : Nat := 12297820002264457762
def w214 : Nat := 14718889485580632064
def w215 : Nat := 3727573117447110656
def w216 : Nat := 17364456230906163440
def w217 : Nat := 14719114662126079180
def w218 : Nat := 47850746051952640
def w219 : Nat := 38505773387009228
def w220 : Nat := 14699973487531969536
def w221 : Nat := 17207315197258934784
def w222 : Nat := 1085086035472220160
def w223 : Nat := 2497808943911927808
def w224 : Nat := 15948653659115814912
def w225 : Nat := 6148820867675914240
def w226 : Nat := 8502638799572922608
def w227 : Nat := 8646629811587842048
def w228 : Nat := 8646760653471577856
def w229 : Nat := 2507417352691000012
def w230 : Nat := 1012199461189586444
def w231 : Nat := 14757394382794312704
def w232 : Nat := 9847683537491853312
def w233 : Nat := 15996504405167767552
def w234 : Nat := 15996747397237562624
def w235 : Nat := 6196760605450260720
def w236 : Nat := 17063273453090303180
def w237 : Nat := 788141960881769200
def w238 : Nat := 720851849246210800
def w239 : Nat := 11577065794804776960
def w240 : Nat := 6869396808222965760
def w241 : Nat := 17725886662480691200
def w242 : Nat := 17726156042829559040
def w243 : Nat := 6196858530704632320
def w244 : Nat := 17726162571179850480
def w245 : Nat := 11529304040475218160
def w246 : Nat := 6196951989193015040
def w247 : Nat := 17726168068737990640
def w248 : Nat := 12249790989299875840
def w249 : Nat := 6144129251559101696
def w250 : Nat := 14757319616003606528
def w251 : Nat := 71963036054694400
def w252 : Nat := 17365874600906324720
def w253 : Nat := 280375465148160
def w254 : Nat := 48131121517100800
def w255 : Nat := 6196671613727866880
def w256 : Nat := 2497846473336168994
def w257 : Nat := 9800057967985347788
def w258 : Nat := 3602652035108778224
def w259 : Nat := 15996728705539886080
def w260 : Nat := 17726150545271418880
def w261 : Nat := 8502568430828728560
def w262 : Nat := 4919281870686178508
def w263 : Nat := 633882523873312972
def w264 : Nat := 14738254084373531648
def w265 : Nat := 18162168529976884236
def w266 : Nat := 18229722472863562752
def w267 : Nat := 17578393774649966592
def w268 : Nat := 18443365278771576576
def w269 : Nat := 71776119077928960
def w270 : Nat := 3746713415867891712
def w271 : Nat := 14771749606609898496
def w272 : Nat := 18446686903399861248
def w273 : Nat := 18226291996584102912
def w274 : Nat := 1084258154755919628
def w275 : Nat := 14771525306237779968
def w276 : Nat := 14699974363705298124
def w277 : Nat := 12269119080870750924
def w278 : Nat := 868294004923223244
def w279 : Nat := 14757183328101338124
def w280 : Nat := 6182409848400663808
def w281 : Nat := 6144316168535867136
def w282 : Nat := 18216198479838769152
def w283 : Nat := 17365862574997893120
def w284 : Nat := 614741349279203328
def w285 : Nat := 307384744952466636
def w286 : Nat := 922112023918804992
def w287 : Nat := 1081145317077876720
def w288 : Nat := 17365598692207165440
def w289 : Nat := 14754016683072998400
def w290 : Nat := 18373747501019474432
def w291 : Nat := 9944099712153979392
def w292 : Nat := 3530594441054073072
def w293 : Nat := 15948877959487933440
def w294 : Nat := 9838338564826909900
def w295 : Nat := 6182410724573992396
def w296 : Nat := 18422818335611355050
def w297 : Nat := 38281180957114504
def w298 : Nat := 4919056694140731392
def w299 : Nat := 19140590478557252
def w300 : Nat := 12297652773417781770
def w301 : Nat := 9838393763746610944
def w302 : Nat := 14757450457887342336
def w303 : Nat := 18216212550151634124
def w304 : Nat := 17831721253748539392
def w305 : Nat := 18408182736330621098
def w306 : Nat := 14766741253834801390
def w307 : Nat := 14766740961777025194
def w308 : Nat := 2450145844981181098
def w309 : Nat := 12288259087233755784
def w310 : Nat := 14757394674852088900
def w311 : Nat := 17362204439681888498
def w312 : Nat := 18436892453817352192
def w313 : Nat := 2497996591033133738
def w314 : Nat := 4374187882893819060
def w315 : Nat := 3727797709877005380
def w316 : Nat := 17364191317323284480
def w317 : Nat := 17316604797659443280
def w318 : Nat := 18398612587120230570
def w319 : Nat := 6124988953138320640
def w320 : Nat := 3529187066170192112
def w321 : Nat := 17316605484854210800
def w322 : Nat := 18446463333172183210
def w323 : Nat := 18432388630850633676
def w324 : Nat := 14771526036382220458
def w325 : Nat := 12252792656044403200
def w326 : Nat := 38560972306710272
def w327 : Nat := 18175679535020571708
def w328 : Nat := 563680097992874
def w329 : Nat := 17364192047467724970
def w330 : Nat := 3511172435728281786
def w331 : Nat := 18226068727004135664
def w332 : Nat := 14747600663356244138
def w333 : Nat := 48075776568511658
def w334 : Nat := 18226121503562281200
def w335 : Nat := 12259548201515919906
def w336 : Nat := 187647121205930
def w337 : Nat := 9570879354831018
def w338 : Nat := 17216886076613765802
def w339 : Nat := 12316969972951591662
def w340 : Nat := 57571305017084108
def w341 : Nat := 2373573956829487344
def w342 : Nat := 48131851661541290
def w343 : Nat := 11683088033193831082
def w344 : Nat := 2459715410076019234
def w345 : Nat := 14718889777638408260
def w346 : Nat := 11719116795861445282
def w347 : Nat := 12176608526130217200
def w348 : Nat := 11538487161592541424
def w349 : Nat := 18442520853841248000
def w350 : Nat := 6151915992908824320
def w351 : Nat := 14699823953950557184
def w352 : Nat := 3732564092784524100
def w353 : Nat := 14757245141270676548
def w354 : Nat := 3732414705231999846
def w355 : Nat := 57607812239108608
def w356 : Nat := 18229538115687306324
def w357 : Nat := 18374967890207113200
def w358 : Nat := 18158791809508113648
def w359 : Nat := 191968863329059498
def w360 : Nat := 2497847057451721386
def w361 : Nat := 2351143919617634544
def w362 : Nat := 18172302608393370864
def w363 : Nat := 18432201129758315844
def w364 : Nat := 57608542383549098
def w365 : Nat := 71963766199134890
def w366 : Nat := 18158778615368577264
def w367 : Nat := 18229533700460925008
def w368 : Nat := 18172289414253834480
def w369 : Nat := 18432200837700539648
def w370 : Nat := 1080880455034605324
def w371 : Nat := 18374780234495972676
def w372 : Nat := 14542870936791722
def w373 : Nat := 12288259233262643882
def w374 : Nat := 3675218496888831936
def w375 : Nat := 1081145110919446464
def w376 : Nat := 12153140206344118432
def w377 : Nat := 14970193588405718976
def w378 : Nat := 1084521986007039744
def w379 : Nat := 18446463427661463744
def w380 : Nat := 57420895262343168
def w381 : Nat := 18446463633819894000
def w382 : Nat := 57420946801950732
def w383 : Nat := 12153527277386858666
def w384 : Nat := 18422254655513362176
def w385 : Nat := 6148632851187520768
def w386 : Nat := 14757170907055915200
def w387 : Nat := 287948901242044416
def w388 : Nat := 18158791861047721212
def w389 : Nat := 70931694147600384
def w390 : Nat := 12175482626223112432
def w391 : Nat := 72056494543077120
def w392 : Nat := 18378344610675883788
def w393 : Nat := 18378064183671128064
def w394 : Nat := 17510262536618963712
def w395 : Nat := 11577066524949217450
def w396 : Nat := 2353729670319055018
def w397 : Nat := 18299586472500867312
def w398 : Nat := 9856278179370010824
def w399 : Nat := 205582904638202
def w400 : Nat := 15157658783386882650
def w401 : Nat := 15948691772655608490
def w402 : Nat := 18394107449893519172
def w403 : Nat := 18374967735588290508
def w404 : Nat := 18229499203283595504
def w405 : Nat := 12297829674530810606
def w406 : Nat := 71776849222369450
def w407 : Nat := 12150989905197071600
def w408 : Nat := 18398892232440938240
def w409 : Nat := 2497995860888693248
def w410 : Nat := 2488276762212442760
def w411 : Nat := 3512861311358742720
def w412 : Nat := 3732358192052305920
def w413 : Nat := 3732415143318664140
def w414 : Nat := 220448714166055152
def w415 : Nat := 3746767223218188528
def w416 : Nat := 14718964544429114436
def w417 : Nat := 187501092317832
def w418 : Nat := 38468097933879944
def w419 : Nat := 6158484475374687488
def w420 : Nat := 18432108255385485516
def w421 : Nat := 3675218548428439500
def w422 : Nat := 9757796331596458
def w423 : Nat := 3713498853212225416
def w424 : Nat := 17364754267276836864
def w425 : Nat := 17364755091910557888
def w426 : Nat := 3729261692429860800
def w427 : Nat := 17364754318816444428
def w428 : Nat := 18443084903306428416
def w429 : Nat := 3678595423516032780
def w430 : Nat := 18389042583938728140
def w431 : Nat := 38468243962768042
def w432 : Nat := 18389041707765399552
def w433 : Nat := 17307334196648214720
def w434 : Nat := 1081708387290513420
def w435 : Nat := 3732638567517454080
def w436 : Nat := 17365035673534136304
def w437 : Nat := 18446463479201071308
def w438 : Nat := 1080863962360184844
def w439 : Nat := 3459029428208726256
def w440 : Nat := 9847833071073265664
def w441 : Nat := 13474975696904305408
def w442 : Nat := 8594274658453618500
def w443 : Nat := 17197745778192984746
def w444 : Nat := 14699749187159851008
def w445 : Nat := 8594274366395842304
def w446 : Nat := 18429010054955990784
def w447 : Nat := 4539908800911572736
def w448 : Nat := 17564318926299528960
def w449 : Nat := 17149894301996591616
def w450 : Nat := 66991774617174186
def w451 : Nat := 4957338167155622092
def w452 : Nat := 18394107157835742976
def w453 : Nat := 13475050463695011584
def w454 : Nat := 12172280779642806496
def w455 : Nat := 12316782033772609536
def w456 : Nat := 187939178982126
def w457 : Nat := 12176784447990702320
def w458 : Nat := 18446556061516125440
def w459 : Nat := 12321567108377804800
def w460 : Nat := 18374873400926579200
def w461 : Nat := 6187102340690804940
def w462 : Nat := 12250071364765024000
def w463 : Nat := 868068828377776128
def w464 : Nat := 186916976765440
def w465 : Nat := 17650997757264326896
def w466 : Nat := 12731941063123595504
def w467 : Nat := 2488426295793855112
def w468 : Nat := 3694358262733668164
def w469 : Nat := 56295854348697800
def w470 : Nat := 14481888628876902650
def w471 : Nat := 18084767257870336000
def w472 : Nat := 275951648832250
def w473 : Nat := 8309422033495719760
def w474 : Nat := 8599059441001037568
def w475 : Nat := 17723336826295808240
def w476 : Nat := 11574515958619894000
def w477 : Nat := 17364755143450165452
def w478 : Nat := 17940090150599524592
def w479 : Nat := 2376951656550801648
def w480 : Nat := 12297642465496268970
def w481 : Nat := 15191303839204661850
def w482 : Nat := 15934392623933052330
def w483 : Nat := 17364755298068988144
def w484 : Nat := 4919132337104766156
def w485 : Nat := 18446687779573189836
def w486 : Nat := 14356099988914380
def w487 : Nat := 67178691593939626
def w488 : Nat := 15943962042999002368
def w489 : Nat := 3526583422635012336
def w490 : Nat := 1244212855839151360
def w491 : Nat := 14757245725386228940
def w492 : Nat := 2450220757800775372
def w493 : Nat := 3689517697150995660
def w494 : Nat := 17361588498421825728
def w495 : Nat := 38467513818327552
def w496 : Nat := 17348129651460993024
def w497 : Nat := 14757395207428033728
def w498 : Nat := 281406257299440
def w499 : Nat := 13511829677408496
def w500 : Nat := 17361657973812822000
def w501 : Nat := 8102099907620401392
def w502 : Nat := 5497853685449641164
def w503 : Nat := 14468034533255596224
def w504 : Nat := 69806825032646896
def w505 : Nat := 18084204307916783616
def w506 : Nat := 275908699159280
def w507 : Nat := 17325612684111048944
def w508 : Nat := 17361652476254681840
def w509 : Nat := 17723899776249360624
def w510 : Nat := 11565508759363055856
def w511 : Nat := 18408462381651328768
def w512 : Nat := 18442240478376099840
def w513 : Nat := 18374950366740541440
def w514 : Nat := 18384257363304644778
def w515 : Nat := 1097769932893720560
def w516 : Nat := 12288821496021428746
def w517 : Nat := 12302333325698837242
def w518 : Nat := 18388198313627222256
def w519 : Nat := 18393901841219077188
def w520 : Nat := 18397292786619535440
def w521 : Nat := 67272150082322346
def w522 : Nat := 12259361868654706858
def w523 : Nat := 14757451334060670924
def w524 : Nat := 217030452773587980
def w525 : Nat := 12288258649147091490
def w526 : Nat := 229701104515944432
def w527 : Nat := 14986871186938138608
def w528 : Nat := 14770681912099602672
def w529 : Nat := 14973359357260730112
def w530 : Nat := 17365599722999316720
def w531 : Nat := 17348077699536568512
def w532 : Nat := 18229726802190598128
def w533 : Nat := 17908828354954981504
def w534 : Nat := 14973360181894451136
def w535 : Nat := 12288259052874017408
def w536 : Nat := 18374687514741965040
def w537 : Nat := 6914433835299307760
def w538 : Nat := 14699960293392433152
def w539 : Nat := 14699973539071577100
def w540 : Nat := 18226278802444566528
def w541 : Nat := 18226292048123710476
def w542 : Nat := 922112900092133580
def w543 : Nat := 12321754755499010730
def w544 : Nat := 14728572223063746150
def w545 : Nat := 17319254663632673370
def w546 : Nat := 17365880098464464880
def w547 : Nat := 17364467226022443760
def w548 : Nat := 12249791719444316330
def w549 : Nat := 17365032374999252208
def w550 : Nat := 57645195634461696
def w551 : Nat := 7407408077114992230
def w552 : Nat := 6552836801943329370
def w553 : Nat := 9799982325021313024
def w554 : Nat := 18410996206198128512
def w555 : Nat := 9151454082924314368
def w556 : Nat := 9259542123273814144
def w557 : Nat := 18377218693588909832
def w558 : Nat := 17798497310884296448
def w559 : Nat := 150117696964744
def w560 : Nat := 17867750050775891968
def w561 : Nat := 578721382704613384
def w562 : Nat := 8138128704647753968
def w563 : Nat := 12297679264776069666
def w564 : Nat := 18446612136609155072
def w565 : Nat := 8632406305829320652
def w566 : Nat := 8642539559612086256
def w567 : Nat := 9867537350239750384
def w568 : Nat := 17937986853574576128
def w569 : Nat := 8646753987682332912
def w570 : Nat := 9871758444099241984
def w571 : Nat := 18412967080791375872
def w572 : Nat := 18413248040372076424
def w573 : Nat := 1119161584452112264
def w574 : Nat := 12252792698994076170
def w575 : Nat := 17332367636877078664
def w576 : Nat := 1083396670215487368
def w577 : Nat := 18413231513337917568
def w578 : Nat := 18374702976624234240
def w579 : Nat := 38561556422262664
def w580 : Nat := 18412967664906928264
def w581 : Nat := 14719114078010526788
def w582 : Nat := 12259548785631472298
def w583 : Nat := 18374817325833549568
def w584 : Nat := 38280596841562112
def w585 : Nat := 12261800035689867818
def w586 : Nat := 14721365912184474700
def w587 : Nat := 18410433806000390144
def w588 : Nat := 36029346783166592
def w589 : Nat := 12295577548299086498
def w590 : Nat := 14755143424793693380
def w591 : Nat := 2251834173947912
def w592 : Nat := 17325612134355234928
def w593 : Nat := 584115552392
def w594 : Nat := 17363628951485284488
def w595 : Nat := 2252383929761928
def w596 : Nat := 38281146597376128
def w597 : Nat := 18408446370013245552
def w598 : Nat := 9871608910517829632
def w599 : Nat := 17865910567822194432
def w600 : Nat := 9871750678798369008
def w601 : Nat := 18429010879589711808
def w602 : Nat := 17908827805199167488
def w603 : Nat := 9869639616472547568
def w604 : Nat := 12259548055487031808
def w605 : Nat := 18408368923162946048
def w606 : Nat := 8644379042565783792
def w607 : Nat := 18446649520004508160
def w608 : Nat := 14465782733441386688
def w609 : Nat := 16915778314696714944
def w610 : Nat := 12250053549240676044
def w611 : Nat := 13889326430589865164
def w612 : Nat := 18379188984066604800
def w613 : Nat := 18388250265551646768
def w614 : Nat := 3530593616420352048
def w615 : Nat := 57702146900819916
def w616 : Nat := 9838113972397015176
def w617 : Nat := 9799982909136865416
def w618 : Nat := 18374742559042843392
def w619 : Nat := 9802234159195260936
def w620 : Nat := 17365019232399323388
def w621 : Nat := 9836011671804479616
def w622 : Nat := 614750729487779976
def w623 : Nat := 1085086087011827724
def w624 : Nat := 578862669948815496
def w625 : Nat := 18389305796714557488
def w626 : Nat := 18442296759627559728
def w627 : Nat := 1081092385900908492
def w628 : Nat := 18374911660495260876
def w629 : Nat := 1148435428713435120
def w630 : Nat := 2401917511174280
def w631 : Nat := 3602876266761420
def w632 : Nat := 576610870134605960
def w633 : Nat := 864916305201908940
def w634 : Nat := 18377219243344723848
def w635 : Nat := 9836011122048665600
def w636 : Nat := 9261653219959373960
def w637 : Nat := 13892479829939060940
def w638 : Nat := 18413248006012338048
def w639 : Nat := 38289977050138760
def w640 : Nat := 9799982359381051400
def w641 : Nat := 12249977949226314250
def w642 : Nat := 18413247490616262408
def w643 : Nat := 9799982874777127040
def w644 : Nat := 12249978593471408800
def w645 : Nat := 14699974312165690560
def w646 : Nat := 38421918445502600
def w647 : Nat := 57632877668253900
def w648 : Nat := 9802234124835522560
def w649 : Nat := 614741933394755720
def w650 : Nat := 38430714538526856
def w651 : Nat := 2459566460610159274
def w652 : Nat := 9871759028214794376
def w653 : Nat := 4957412349830775876
def w654 : Nat := 14771750482783227084
def w655 : Nat := 17207390986251857646
def w656 : Nat := 18384537154654240546
def w657 : Nat := 2521734316937904128
def w658 : Nat := 18298404497500732912
def w659 : Nat := 18446705595097537792
def w660 : Nat := 2373433219341099248
def w661 : Nat := 12297791268933240832
def w662 : Nat := 2516949242332708864
def w663 : Nat := 2516986771756950050
def w664 : Nat := 2459566752667935470
def w665 : Nat := 15987177248027172096
def w666 : Nat := 2521771846362145314
def w667 : Nat := 18302063672198823408
def w668 : Nat := 2314886424171651312
def w669 : Nat := 18396358957649952512
def w670 : Nat := 5497769246392582144
def w671 : Nat := 57646071807790284
def w672 : Nat := 6913130914020089840
def w673 : Nat := 14736002834315136128
def w674 : Nat := 3684225558706716576
def w675 : Nat := 9280934547926319308
def w676 : Nat := 16126368823066255104
def w677 : Nat := 6845752841454288880
def w678 : Nat := 6868270839596384240
def w679 : Nat := 3746749287434756256
def w680 : Nat := 18446639212082995360
def w681 : Nat := 57421445018157184
def w682 : Nat := 14757311369666396288
def w683 : Nat := 71952728133181600
def w684 : Nat := 71776806272696480
def w685 : Nat := 14699973813949484108
def w686 : Nat := 6872211557990727680
def w687 : Nat := 17050888365133589664
def w688 : Nat := 17072196900484849824
def w689 : Nat := 66428781713948832
def w690 : Nat := 3688729501932519408
def w691 : Nat := 11601168120483389680
def w692 : Nat := 6845576232399036240
def w693 : Nat := 14735919271431405696
def w694 : Nat := 11601167776886005920
def w695 : Nat := 9280934221508804736
def w696 : Nat := 14178673876263027908
def w697 : Nat := 14702225321705917448
def w698 : Nat := 3675780665158336266
def w699 : Nat := 18377501233717575680
def w700 : Nat := 633881647699984384
def w701 : Nat := 9672266352844
def w702 : Nat := 18288261571451614464
def w703 : Nat := 18446473641093696010
def w704 : Nat := 14757178912874956808
def w705 : Nat := 18432387789037043464
def w706 : Nat := 14699974329345559748
def w707 : Nat := 2252675987538124
def w708 : Nat := 578937728797297868
def w709 : Nat := 18299756965522689024
def w710 : Nat := 18443928228725128960
def w711 : Nat := 17723071912712929280
def w712 : Nat := 14755142582980103168
def w713 : Nat := 768614333720210090
def w714 : Nat := 17316428875798958160
def w715 : Nat := 14178458371983933636
def w716 : Nat := 18446463290222510240
def w717 : Nat := 18401426606743552000
def w718 : Nat := 17364456273855836410
def w719 : Nat := 48076068626287854
def w720 : Nat := 47850892080840738
def w721 : Nat := 47851433246720160
def w722 : Nat := 18398876083363901520
def w723 : Nat := 48115702584504570
def w724 : Nat := 47850789001625610
def w725 : Nat := 7407408515201656524
def w726 : Nat := 15996653938749179904
def w727 : Nat := 17207128280282169344
def w728 : Nat := 2449995581255328256
def w729 : Nat := 4957337290982293504
def w730 : Nat := 10091594850547567628
def w731 : Nat := 17653249557078536432
def w732 : Nat := 12695912266096242928
def w733 : Nat := 291683718904169676
def w734 : Nat := 4957408484360208576
def w735 : Nat := 768426686599004160
def w736 : Nat := 5533882482476993740
def w737 : Nat := 6917247554274918400
def w738 : Nat := 6552837446188423920
def w739 : Nat := 17726062584341176320
def w740 : Nat := 6917336545997312240
def w741 : Nat := 18081952508102574080
def w742 : Nat := 18082041499824967920
def w743 : Nat := 18081953538894725360
def w744 : Nat := 12317346014518313200
def w745 : Nat := 14771674839819192320
def w746 : Nat := 18229719105609201904
def w747 : Nat := 14757356999398959616
def w748 : Nat := 9800019708416666112
def w749 : Nat := 18384537008625352448
def w750 : Nat := 15925008661554986752
def w751 : Nat := 2459528347070365696
def w752 : Nat := 17169110243381407436
def w753 : Nat := 18394108034009071564
def w754 : Nat := 720762857523816960
def w755 : Nat := 18420002855699152640
def w756 : Nat := 6845751810662137600
def w757 : Nat := 18377781609182723840
def w758 : Nat := 17654390918867910400
def w759 : Nat := 723390690314813440
def w760 : Nat := 18422817605466914560
def w761 : Nat := 70932776479359228
def w762 : Nat := 9982791526344425472
def w763 : Nat := 14974187289516638208
def w764 : Nat := 17197782431443897344
def w765 : Nat := 19141174594109644
def w766 : Nat := 3689292520605548544
def w767 : Nat := 13489312229022214656
def w768 : Nat := 18389322083230547712
def w769 : Nat := 14700029562624999168
def w770 : Nat := 1152640029898506240
def w771 : Nat := 12250066897999035120
def w772 : Nat := 9838301035402668714
def w773 : Nat := 12105860519143974912
def w774 : Nat := 18155041444064373248
def w775 : Nat := 13416428008381659696
def w776 : Nat := 12297818344407081120
def w777 : Nat := 18432294296188922368
def w778 : Nat := 18442241509168251120
def w779 : Nat := 14465711540063471616
def w780 : Nat := 9799986774607432716
def w781 : Nat := 9799973528928288768
def w782 : Nat := 9800053518399228096
def w783 : Nat := 14703351187253283840
def w784 : Nat := 868068879917383692
def w785 : Nat := 730144440490
def w786 : Nat := 14728684373249805414
def w787 : Nat := 14766965554206919918
def w788 : Nat := 18436893037932904584
def w789 : Nat := 14757170666537746568
def w790 : Nat := 14766740231632584704
def w791 : Nat := 14766964824062479428
def w792 : Nat := 14709543782771248162
def w793 : Nat := 14766964532004703232
def w794 : Nat := 9570295239278626
def w795 : Nat := 9850670704426786
def w796 : Nat := 13891565019084669128
def w797 : Nat := 904111420840086668
def w798 : Nat := 13853283838127554624
def w799 : Nat := 18227471721021373684
def w800 : Nat := 865830239882972164
def w801 : Nat := 3508357643010846896
def w802 : Nat := 18227458509701968112
def w803 : Nat := 3508569024121336048
def w804 : Nat := 18446687195457637444
def w805 : Nat := 224592429894724
def w806 : Nat := 3713274552840106888
def w807 : Nat := 18227418188548983876
def w808 : Nat := 866041620993461316
def w809 : Nat := 14719100866691121216
def w810 : Nat := 3727626649919500464
def w811 : Nat := 14771749898667674692
def w812 : Nat := 17319419590376878170
def w813 : Nat := 18443648540454748320
def w814 : Nat := 14745010171010927776
def w815 : Nat := 17364455543711395920
def w816 : Nat := 17364455200114012160
def w817 : Nat := 18443647853259980800
def w818 : Nat := 14702788280249404426
def w819 : Nat := 3095168182583050
def w820 : Nat := 2814792717434890
def w821 : Nat := 14747824233583922176
def w822 : Nat := 17341937201971916800
def w823 : Nat := 18432107963327709320
def w824 : Nat := 3689293250749989034
def w825 : Nat := 18374687214094254250
def w826 : Nat := 14699974217676410026
def w827 : Nat := 3674994102027432874
def w828 : Nat := 18436893329990680780
def w829 : Nat := 18443648884052132080
def w830 : Nat := 45036726428631210
def w831 : Nat := 12286007253059807872
def w832 : Nat := 18182435037542415444
def w833 : Nat := 18172301783759649840
def w834 : Nat := 18229446478265057532
def w835 : Nat := 913681716079365294
def w836 : Nat := 12252229740450589192
def w837 : Nat := 18400863656789999616
def w838 : Nat := 17580646304608616618
def w839 : Nat := 2252529958650026
def w840 : Nat := 864971504121609984
def w841 : Nat := 17307597460963651632
def w842 : Nat := 13883120640932364458
def w843 : Nat := 224300372118528
def w844 : Nat := 912555798992391338
def w845 : Nat := 864704322795998208
def w846 : Nat := 17361654675277937904
def w847 : Nat := 17361430374905819376
def w848 : Nat := 2815479912202410
def w849 : Nat := 864915429028580352
def w850 : Nat := 18441678258566987946
def w851 : Nat := 3727573847591551146
def w852 : Nat := 3746714292041220300
def w853 : Nat := 18384537738769792938
def w854 : Nat := 3723069148451504042
def w855 : Nat := 18226349102469283824
def w856 : Nat := 3526319539844284656
def w857 : Nat := 883844913274555460
def w858 : Nat := 13891353637974179976
def w859 : Nat := 14755142875037879364
def w860 : Nat := 14719114112370265164
def w861 : Nat := 38294392276520076
def w862 : Nat := 38492562067603656
def w863 : Nat := 14719114627766340804
def w864 : Nat := 18229710361055785212
def w865 : Nat := 57608834441325294
def w866 : Nat := 18206078574814362624
def w867 : Nat := 14954993115026083584
def w868 : Nat := 18228597603748609264
def w869 : Nat := 3490343519375077616
def w870 : Nat := 9857254562875572428
def w871 : Nat := 9277416059177009344
def w872 : Nat := 579838503698563084
def w873 : Nat := 6125175870115086080
def w874 : Nat := 12250540864820128258
def w875 : Nat := 18413810406210076416
def w876 : Nat := 12258985242972432928
def w877 : Nat := 18446649666033396258
def w878 : Nat := 6187101464517476352
def w879 : Nat := 12294826985584066560
def w880 : Nat := 14699974071647521928
def w881 : Nat := 14757432788391882478
def w882 : Nat := 14700010870927322624
def w883 : Nat := 18374967589559402410
def w884 : Nat := 2497809674056368298
def w885 : Nat := 18432388046735081284
def w886 : Nat := 3675142905464404736
def w887 : Nat := 18229714724742558964
def w888 : Nat := 18226337007841375472
def w889 : Nat := 57421187320119364
def w890 : Nat := 280667522924356
def w891 : Nat := 3675143489579957128
def w892 : Nat := 14753867424369493056
def w893 : Nat := 3688654460263906224
def w894 : Nat := 14973430018062700356
def w895 : Nat := 13892549614567702596
def w896 : Nat := 18158791500270468264
def w897 : Nat := 70932054924853332
def w898 : Nat := 18432388776879521774
def w899 : Nat := 1084258163345854222
def w900 : Nat := 3674993517911880482
def w901 : Nat := 18445898914339815252
def w902 : Nat := 18158793707883658922
def w903 : Nat := 18378157659339379972
def w904 : Nat := 17510272062856428458
def w905 : Nat := 936467247734390784
def w906 : Nat := 14700011601071763114
def w907 : Nat := 38113539793578
def w908 : Nat := 18446500716567536298
def w909 : Nat := 3746901062989097642
def w910 : Nat := 14700027294882266352
def w911 : Nat := 3746769490960921344
def w912 : Nat := 3675143635608845226
def w913 : Nat := 868256475498982058
def w914 : Nat := 14699936834281056938
def w915 : Nat := 18442334280461866320
def w916 : Nat := 14753792382700879872
def w917 : Nat := 1081057055499923370
def w918 : Nat := 13892478953765732352
def w919 : Nat := 3527834598148236
def w920 : Nat := 864845644399938696
def w921 : Nat := 4222124651642880
def w922 : Nat := 17362485906068730096
def w923 : Nat := 14355223815585792
def w924 : Nat := 4409771772848810
def w925 : Nat := 3038287259199220266
def w926 : Nat := 1134924423669747648
def w927 : Nat := 12009596145805994
def w928 : Nat := 3026606597418822314
def w929 : Nat := 18374967684048682944
def w930 : Nat := 1081092334361300928
def w931 : Nat := 144689176128915978
def w932 : Nat := 47473235606415528
def w933 : Nat := 12153148315242375168
def w934 : Nat := 12152964318843371688
def w935 : Nat := 12105861240698480808
def w936 : Nat := 18191442374238207092
def w937 : Nat := 182961526633267850
def w938 : Nat := 274438102356787200
def w939 : Nat := 18172302659932978428
def w940 : Nat := 18229722679021993008
def w941 : Nat := 192153581282568874
def w942 : Nat := 12105863448311671466
def w943 : Nat := 12250541586374634154
def w944 : Nat := 12297828660918528514
def w945 : Nat := 47475443219606186
def w946 : Nat := 18375530539512954794
def w947 : Nat := 18182250319588906068
def w948 : Nat := 144681067230659242
def w949 : Nat := 6123862314496840788
def w950 : Nat := 18401144032255147776
def w951 : Nat := 6727533419927764992
def w952 : Nat := 11719107999768421026
def w953 : Nat := 45786593358949034
def w954 : Nat := 18446650250148948650
def w955 : Nat := 624321024727058602
def w956 : Nat := 11673517883983440554
def w957 : Nat := 18377219389373611946
def w958 : Nat := 578900199373056682
def w959 : Nat := 12295576852514384384
def w960 : Nat := 11721181713058627754
def w961 : Nat := 759431075163933322
def w962 : Nat := 1139129231013249024
def w963 : Nat := 11719107303983718912
def w964 : Nat := 38995872105269898
def w965 : Nat := 9944100304859466378
def w966 : Nat := 18445898759720992560
def w967 : Nat := 3688728677298798384
def w968 : Nat := 39031193916320426
def w969 : Nat := 12258985835677919914
def w970 : Nat := 2353881402923723434
def w971 : Nat := 9944135626670516906
def w972 : Nat := 14916203375581265904
def w973 : Nat := 14916150392864690112
def w974 : Nat := 3511324168332950202
def w975 : Nat := 13416428601087146682
def w976 : Nat := 8426363478913086704
def w977 : Nat := 13326354641423743216
def w978 : Nat := 12150897202622933152
def w979 : Nat := 9946914504871414282
def w980 : Nat := 3673304496252531450
def w981 : Nat := 13473286821273844474
def w982 : Nat := 9800020438561106602
def w983 : Nat := 2350914877601620128
def w984 : Nat := 17508573660988502778
def w985 : Nat := 146932179850101258
def w986 : Nat := 15010726603536781392
def w987 : Nat := 18299797578733449456
def w988 : Nat := 17508344618972488362
def w989 : Nat := 146968051416965802
def w990 : Nat := 2497844815478792352
def w991 : Nat := 15948882701131829328
def w992 : Nat := 11574438692158220970
def w993 : Nat := 2449996311399768746
def w994 : Nat := 17197820544983690922
def w995 : Nat := 3074316605982386858
def w996 : Nat := 18446673709260324864
def w997 : Nat := 4391076639198428400
def w998 : Nat := 17581982580603863040
def w999 : Nat := 18446516410378039536
def w1000 : Nat := 18226067696211984384
def w1001 : Nat := 278107722415344
def w1002 : Nat := 12297679848891622058
def w1003 : Nat := 3472553421233519856
def w1004 : Nat := 11721359833942368938
def w1005 : Nat := 17581771474371280896
def w1006 : Nat := 14468034567615334600
def w1007 : Nat := 70369817935872250
def w1008 : Nat := 13473081238369206272
def w1009 : Nat := 14920144093975609344
def w1010 : Nat := 3722844848079385514
def w1011 : Nat := 3746751529407685290
def w1012 : Nat := 8499753681060966640
def w1013 : Nat := 3746937716240010240
def w1014 : Nat := 2351055615090008224
def w1015 : Nat := 15010585866048393296
def w1016 : Nat := 3732639443690782668
def w1017 : Nat := 14767304212378288368
def w1018 : Nat := 3746993791333039872
def w1019 : Nat := 48001009777805482
def w1020 : Nat := 56951266358220
def w1021 : Nat := 12150861331056068608
def w1022 : Nat := 11721219096453980842
def w1023 : Nat := 1085350949055099120
def w1024 : Nat := 9799984566994242058
def w1025 : Nat := 9800018196588177568
def w1026 : Nat := 2497987794940109482
def w1027 : Nat := 2497846327307280896
def w1028 : Nat := 9799983055165753514
def w1029 : Nat := 3458818321976144112
def w1030 : Nat := 12288072170256990344
def w1031 : Nat := 3674994248056320972
def w1032 : Nat := 3727573701562663048
def w1033 : Nat := 17725588626110017776
def w1034 : Nat := 18082702521061780002
def w1035 : Nat := 6187190318800916688
def w1036 : Nat := 14703126886881165312
def w1037 : Nat := 18392419407486713856
def w1038 : Nat := 17310975212224573500
def w1039 : Nat := 11576679488266215592
def w1040 : Nat := 18443085727940149440
def w1041 : Nat := 1139130055646970048
def w1042 : Nat := 17365018356225994800
def w1043 : Nat := 5495601301519879236
def w1044 : Nat := 264965122486524
def w1045 : Nat := 14757183276561730560
def w1046 : Nat := 18446462654567350284
def w1047 : Nat := 14757170133961801740
def w1048 : Nat := 18229709484882456624
def w1049 : Nat := 14757381188654776320
def w1050 : Nat := 12297642319467380872
def w1051 : Nat := 3732414267145335552
def w1052 : Nat := 17351507351182307328
def w1053 : Nat := 3689293396778877132
def w1054 : Nat := 13889101254044418048
def w1055 : Nat := 18378344559136276224
def w1056 : Nat := 17510275730758500096
def w1057 : Nat := 13522901939891404714
def w1058 : Nat := 17577830755976937456
def w1059 : Nat := 13902613083721826544
def w1060 : Nat := 18085043209519168250
def w1061 : Nat := 5787213827046133840
def w1062 : Nat := 18378908608601456640
def w1063 : Nat := 18446479095702163200
def w1064 : Nat := 2497809528027480200
def w1065 : Nat := 11576503428966776968
def w1066 : Nat := 12295576998543272482
def w1067 : Nat := 12259548235875658282
def w1068 : Nat := 38292184663329418
def w1069 : Nat := 38457240256553128
def w1070 : Nat := 12259548751271733922
def w1071 : Nat := 5497844305241064516
def w1072 : Nat := 3689348595698578176
def w1073 : Nat := 2459565730465718784
def w1074 : Nat := 2459529077214806186
def w1075 : Nat := 2315026818062655648
def w1076 : Nat := 17506330657267317498
def w1077 : Nat := 15046614663075745872
def w1078 : Nat := 18298395701407708656
def w1079 : Nat := 17447783518500485802
def w1080 : Nat := 153697062580521642
def w1081 : Nat := 2459153001288346272
def w1082 : Nat := 15983368883345053008
def w1083 : Nat := 2518263132958403322
def w1084 : Nat := 2450708107739965962
def w1085 : Nat := 3396470214460878762
def w1086 : Nat := 2315589810965881002
def w1087 : Nat := 3038428546443422378
def w1088 : Nat := 4340609055471759600
def w1089 : Nat := 4543286500632887040
def w1090 : Nat := 3529961122356326640
def w1091 : Nat := 3689572896070696704
def w1092 : Nat := 11719116830221183658
def w1093 : Nat := 868349203842924288
def w1094 : Nat := 3530805547286655216
def w1095 : Nat := 1084258103216312064
def w1096 : Nat := 11565419767640662016
def w1097 : Nat := 722838735477541376
def w1098 : Nat := 5796221713497739504
def w1099 : Nat := 6158391016886304768
def w1100 : Nat := 12297266389569809056
def w1101 : Nat := 18422724877122972330
def w1102 : Nat := 18441958634032136106
def w1103 : Nat := 14771526182411108556
def w1104 : Nat := 3675161597162081280
def w1105 : Nat := 12144132319892512768
def w1106 : Nat := 2461967794005781162
def w1107 : Nat := 3002396888967850
def w1108 : Nat := 9847121274733068448
def w1109 : Nat := 2495744791218924202
def w1110 : Nat := 3036176746629212842
def w1111 : Nat := 48027398056878250
def w1112 : Nat := 18432332555757604044
def w1113 : Nat := 9838300305258228224
def w1114 : Nat := 3472276344303255792
def w1115 : Nat := 2964876054661258
def w1116 : Nat := 720728257267272328
def w1117 : Nat := 720587665807772330
def w1118 : Nat := 864705198969326796
def w1119 : Nat := 1148699311504162800
def w1120 : Nat := 765623619142290080
def w1121 : Nat := 11532205763330744330
def w1122 : Nat := 918748342970748096
def w1123 : Nat := 13838646915996893196
def w1124 : Nat := 1148417905246863360
def w1125 : Nat := 17298044697780879360
def w1126 : Nat := 1080881434287149040
def w1127 : Nat := 11577241716665262080
def w1128 : Nat := 13892690059998314496
def w1129 : Nat := 6151635617443676160
def w1130 : Nat := 12294827672778834080
def w1131 : Nat := 14753793207334600896
def w1132 : Nat := 720763544718584480
def w1133 : Nat := 864916253662301376
def w1134 : Nat := 3001709694200330
def w1135 : Nat := 3602051633040396
def w1136 : Nat := 14754993341456467012
def w1137 : Nat := 18432388579311026112
def w1138 : Nat := 14180784388833035332
def w1139 : Nat := 4921384136918975692
def w1140 : Nat := 2461818260424368810
def w1141 : Nat := 5495742039008267332
def w1142 : Nat := 57632826128646336
def w1143 : Nat := 14699961118026154176
def w1144 : Nat := 8102099357864587376
def w1145 : Nat := 8574993330486673152
def w1146 : Nat := 14719105281917502532
def w1147 : Nat := 4957412899586589892
def w1148 : Nat := 2497847023091983010
def w1149 : Nat := 4957412384190514252
def w1150 : Nat := 2497846507695907370
def w1151 : Nat := 14718973340522138692
def w1152 : Nat := 18396359249707728708
def w1153 : Nat := 14736002868674874504
def w1154 : Nat := 4955161134132118732
def w1155 : Nat := 2495595257637511850
def w1156 : Nat := 14142653325572885572
def w1157 : Nat := 307370966697377860
def w1158 : Nat := 12288221703838402696
def w1159 : Nat := 1084254856221035532
def w1160 : Nat := 18216159773593488588
def w1161 : Nat := 922337200464252108
def w1162 : Nat := 12295003594639319200
def w1163 : Nat := 14767002937602273006
def w1164 : Nat := 17362206638705144562
def w1165 : Nat := 17352598960070512848
def w1166 : Nat := 9607678634631714
def w1167 : Nat := 45212605339443360
def w1168 : Nat := 17364467268972116730
def w1169 : Nat := 2825787833715210
def w1170 : Nat := 3732583368597753036
def w1171 : Nat := 9847871184613059242
def w1172 : Nat := 14754004313567183040
def w1173 : Nat := 18442505391958978800
def w1174 : Nat := 1148682818829742320
def w1175 : Nat := 67818908009165040
def w1176 : Nat := 11577253441925982890
def w1177 : Nat := 4238617326063360
def w1178 : Nat := 14178673910622766284
def w1179 : Nat := 12153140240703856808
def w1180 : Nat := 4502500116791040
def w1181 : Nat := 9847833655188818056
def w1182 : Nat := 17348130682253144304
def w1183 : Nat := 11577242403860029600
def w1184 : Nat := 1012199469779521038
def w1185 : Nat := 2449995727284216354
def w1186 : Nat := 11529391657808076960
def w1187 : Nat := 18082228459751406330
def w1188 : Nat := 720586978613004810
def w1189 : Nat := 5832249823330324560
def w1190 : Nat := 14714329587520883916
def w1191 : Nat := 13892690884632035520
def w1192 : Nat := 12252793386188843690
def w1193 : Nat := 17298309611363758320
def w1194 : Nat := 12295014632705272490
def w1195 : Nat := 9187061766998130688
def w1196 : Nat := 18406492537850232688
def w1197 : Nat := 10304393179985645312
def w1198 : Nat := 9799832791439900672
def w1199 : Nat := 18374836017531226112
def w1200 : Nat := 71776703193481352
def w1201 : Nat := 9800113166905048832
def w1202 : Nat := 9261793957447762056
def w1203 : Nat := 9259550953726576776
def w1204 : Nat := 17294102948594384640
def w1205 : Nat := 18413117198488340616
def w1206 : Nat := 18384256633160204288
def w1207 : Nat := 18446743124521778978
def w1208 : Nat := 62205969867538432
def w1209 : Nat := 15924728286089838592
def w1210 : Nat := 18446500132451983906
def w1211 : Nat := 18374723867345166848
def w1212 : Nat := 71776265106817058
def w1213 : Nat := 2516987647930278638
def w1214 : Nat := 18384294162584445474
def w1215 : Nat := 2459808868564401954
def w1216 : Nat := 5476460711041321984
def w1217 : Nat := 21392424652505164
def w1218 : Nat := 18420003542893920160
def w1219 : Nat := 18419722480234004480
def w1220 : Nat := 26740122793738240
def w1221 : Nat := 6845471435196989440
def w1222 : Nat := 11600991167830753280
def w1223 : Nat := 11574251045037015040
def w1224 : Nat := 18374862405810298880
def w1225 : Nat := 18374967546609729440
def w1226 : Nat := 18374790937554476800
def w1227 : Nat := 11595820078744772844
def w1228 : Nat := 18419899089289257120
def w1229 : Nat := 792352059624980480
def w1230 : Nat := 18374697479066094080
def w1231 : Nat := 71776162027601930
def w1232 : Nat := 720856316012199680
def w1233 : Nat := 14846905667382070794
def w1234 : Nat := 55169937261723844
def w1235 : Nat := 45036683478958240
def w1236 : Nat := 4665800408420073664
def w1237 : Nat := 291612525526254604
def w1238 : Nat := 75642964034764
def w1239 : Nat := 13489125312045449216
def w1240 : Nat := 12614301084225044480
def w1241 : Nat := 4957562467527740620
def w1242 : Nat := 14757432642362994380
def w1243 : Nat := 4557361348983324672
def w1244 : Nat := 6123863036051346684
def w1245 : Nat := 278159262022908
def w1246 : Nat := 12541590431802895884
def w1247 : Nat := 12249940522881288192
def w1248 : Nat := 6196747256691901644
def w1249 : Nat := 12297791853048793224
def w1250 : Nat := 1085099281151364108
def w1251 : Nat := 18374910784321932288
def w1252 : Nat := 12249828372695228928
def w1253 : Nat := 12249966911160360960
def w1254 : Nat := 3689345503322124336
def w1255 : Nat := 12249801984416156160
def w1256 : Nat := 12614488001201809920
def w1257 : Nat := 17352634144442609872
def w1258 : Nat := 18446462749056630818
def w1259 : Nat := 1130122031756410880
def w1260 : Nat := 13901135314323947754
def w1261 : Nat := 11822129413226538
def w1262 : Nat := 4539697694678990592
def w1263 : Nat := 47288517652906152
def w1264 : Nat := 45599642022445218
def w1265 : Nat := 38844139500601482
def w1266 : Nat := 13835269164735971328
def w1267 : Nat := 47851330167505032
def w1268 : Nat := 18398836449405684804
def w1269 : Nat := 38281326986002602
def w1270 : Nat := 1130122761900851370
def w1271 : Nat := 13474826163322893056
def w1272 : Nat := 18397485888349208560
def w1273 : Nat := 12610095452247822080
def w1274 : Nat := 5787390436101386480
def w1275 : Nat := 11596770073971261680
def w1276 : Nat := 12259361138510266368
def w1277 : Nat := 12252605739067637760
def w1278 : Nat := 868073243604157444
def w1279 : Nat := 18442521197438631760
def w1280 : Nat := 1081056325355482880
def w1281 : Nat := 17361464872083148880
def w1282 : Nat := 18442521927583072250
def w1283 : Nat := 1080880446444670730
def w1284 : Nat := 18442510889517118960
def w1285 : Nat := 18374874131071019690
def w1286 : Nat := 18428729679490842624
def w1287 : Nat := 9271364252687040682
def w1288 : Nat := 13906834177581318144
def w1289 : Nat := 18374897590182395904
def w1290 : Nat := 71776943711649984
def w1291 : Nat := 18374755753182379776
def w1292 : Nat := 211930866303168
def w1293 : Nat := 18428941610357145792
def w1294 : Nat := 13907046108447621312
def w1295 : Nat := 18158513701785698304
def w1296 : Nat := 18446739679958006784
def w1297 : Nat := 1082331758844
def w1298 : Nat := 18375530908880142336
def w1299 : Nat := 18374967941746720764
def w1300 : Nat := 18374689782484697856
def w1301 : Nat := 71209853409623292
def w1302 : Nat := 18420566501437407138
def w1303 : Nat := 6701458501668986112
def w1304 : Nat := 18374699678089350144
def w1305 : Nat := 71776170617536524
def w1306 : Nat := 18388197282835070976
def w1307 : Nat := 58265320192671744
def w1308 : Nat := 14915921969323966464
def w1309 : Nat := 3530540633703776256
def w1310 : Nat := 18446515585744318512
def w1311 : Nat := 18374739260507959296
def w1312 : Nat := 71776325236359216
def w1313 : Nat := 4611404544524353536
def w1314 : Nat := 18446475797167279104
def w1315 : Nat := 18446726485818470400
def w1316 : Nat := 14699762381299387392
def w1317 : Nat := 14920368394347727872
def w1318 : Nat := 18082791375345220338
def w1319 : Nat := 5823243173829300432
def w1320 : Nat := 18446726691976900656
def w1321 : Nat := 57685860384829692
def w1322 : Nat := 54044071714357452
def w1323 : Nat := 18446518678120772352
def w1324 : Nat := 18388478689092370416
def w1325 : Nat := 14915938461998386944
def w1326 : Nat := 72001295623376076
def w1327 : Nat := 47888859591746218
def w1328 : Nat := 12249978052305529378
def w1329 : Nat := 18442521059999678256
def w1330 : Nat := 1081091509727579904
def w1331 : Nat := 17361429550272098352
def w1332 : Nat := 18442508690493862896
def w1333 : Nat := 17293822573129236480
def w1334 : Nat := 14757184152735059148
def w1335 : Nat := 4921383587163161676
def w1336 : Nat := 187604171532960
def w1337 : Nat := 17361640450346250240
def w1338 : Nat := 12297828695278266890
def w1339 : Nat := 176652004925610
def w1340 : Nat := 72041032660807920
def w1341 : Nat := 18374951397532692720
def w1342 : Nat := 47862471312673450
def w1343 : Nat := 18420003585843593130
def w1344 : Nat := 6845564893685372160
def w1345 : Nat := 768427416743444650
def w1346 : Nat := 3674937296789962752
def w1347 : Nat := 1080863910820577280
def w1348 : Nat := 12259398667934507554
def w1349 : Nat := 54255126407332032
def w1350 : Nat := 3390945400458252
def w1351 : Nat := 723401685431093760
def w1352 : Nat := 868082022517312512
def w1353 : Nat := 67553994426286080
def w1354 : Nat := 13835269989369692352
def w1355 : Nat := 864704374335605772
def w1356 : Nat := 18446612720724707464
def w1357 : Nat := 176609055252640
def w1358 : Nat := 18446674533894045888
def w1359 : Nat := 18446475848706886668
def w1360 : Nat := 13889366167627297008
def w1361 : Nat := 263882790727680
def w1362 : Nat := 18446744069414584320

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[1,0,3,2]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w3],[w4,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [801]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7668058320836127338
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64]
def s1_QM : List Nat := [1,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,2,5]]
def s1_d_1 : List (List Nat) := [[w5,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w5,w6,w0],[w5,w6],[w7,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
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
def s2_d_1 : List (List Nat) := [[w5,w8],[w9,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w5,w2,w3],[w10,w5,w3],[w5,w6,w3],[w11,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 1943332892117048056
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[2,0,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false)]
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
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,0,1)]),(0,[(1,0,2)]),(2,[(1,0,1)]),(1,[(0,1,2)]),(2,[(3,1,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,6,7,9,11,12],[0,1,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16,32,64,128,512,2048,4096]
def s4_QM : List Nat := [1,2,4,256,1024,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 9 9 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,0,3,2,13,10,12,16,11,14,17,37,9,15,19,21],[7,27,35,4,5,6,8,18,20,22,23,24,25,26,28,29],[30,31,32,33,34,36,38,39,40,41]]
def s4_d_3 : List (List Nat) := [[w5,w0,w3,w12],[w4,w13,w3,w14],[w4,w15,w3,w14],[w4,w16,w0,w14],[w5,w15,w17,w3],[w5,w0,w17,w18],[w19,w0,w3,w14],[w5,w20,w17,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 8 = s4_d_3.length := rfl
def s4_d_4_0 : List (List Nat) := [[w5,w0,w3,w1,w14],[w5,w0,w21,w3,w14],[w5,w0,w22,w3,w14],[w4,w23,w0,w3,w14],[w4,w24,w0,w3,w14],[w24,w5,w13,w3,w14],[w5,w13,w3,w14],[w25,w24,w5,w3,w14],[w26,w5,w0,w3,w14],[w27,w5,w0,w3,w14],[w28,w5,w0,w3,w14],[w5,w0,w3,w29,w14],[w4,w30,w0,w3,w14],[w30,w5,w15,w3,w14],[w5,w15,w3,w14],[w31,w30,w5,w3,w14],[w5,w0,w3,w18,w14],[w16,w5,w0,w3,w14],[w30,w5,w0,w17,w3],[w32,w5,w0,w3,w14],[w5,w0,w3,w33,w14],[w34,w5,w0,w3,w14],[w5,w0,w35,w3,w14],[w36,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_0 : LevelN true s4_T 4 s4_d_4_0 := levelStep_fast (nl := 8) (nx := s4_x_3) (decHints s4_P 38 [154682617164214705,12340470575704474370,148466184594]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_1 : List (List Nat) := [[w5,w0,w3,w37,w14],[w5,w38,w0,w3,w14],[w39,w5,w0,w17,w3],[w40,w5,w0,w3,w14],[w41,w5,w0,w17,w3],[w42,w5,w0,w3,w14],[w41,w5,w20,w3,w14],[w5,w20,w3,w14],[w41,w5,w43,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4_1 : LevelN true s4_T 4 s4_d_4_1 := levelStep_fast (nl := 8) (nx := s4_x_3) (decHints s4_P 12 [12305116048861968]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4 : List (List Nat) := (s4_d_4_0 ++ s4_d_4_1)
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := (LevelN_append s4_l_4_0 s4_l_4_1)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 33 = s4_d_4.length := by decide +kernel
def s4_d_5 : List (List Nat) := [[w23,w5,w0,w3,w14],[w24,w5,w0,w3,w14],[w4,w5,w0,w3,w14],[w30,w5,w0,w3,w14],[w5,w0,w3,w44,w14],[w11,w5,w0,w3,w14],[w39,w5,w0,w3,w14],[w5,w0,w17,w3,w14],[w41,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 33) (nx := s4_x_4) (decHints s4_P 182 [16215266692919594512,514169639356342369,2311494575404065040,1014543410150445314,3430145213935947,1490996801904554442,1302595975595274545,2464396984524480736,146018657686936593,2936913738397130754,11780009456511803548,3709613702298409665,14703057698794103563,3509160848338464194,14]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 9 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 9) (nx := s4_x_5) (decHints s4_P 24 [288566145979587344,701005234953]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 2893606913523066920
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,32]
def s5_QM : List Nat := [1,2,4,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,3,2]]
def s5_d_1 : List (List Nat) := [[w45,w24],[w4,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w45,w5,w3],[w4,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [4896]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 10272304543006887566
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,128]
def s6_QM : List Nat := [1,16,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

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
def s7_d_2 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 769001370403211948
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[2,3,0],true),(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[0,1,2],false)]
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
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7,9,11],[0,1,4,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,128,512,2048]
def s8_QM : List Nat := [1,2,16,64,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,5,4]]
def s8_d_3 : List (List Nat) := [[w46,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w5,w0,w3,w14,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 1) (nx := s8_x_3) (decHints s8_P 5 [201220]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 1 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 1) (nx := s8_x_4) (decHints s8_P 14 [3760753228776544736,5]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 624883983270545580
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
def s9_Z : List SliceD := [(14757395258967641292,4,[2,3,0],true),(12297829382473034410,3,[1,2,3],false),(71777214294589695,3,[0,1,2],false)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,7,11],[0,1,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,128,2048]
def s9_QM : List Nat := [1,2,16,64,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,4,3,2,6,7,8,5,9,10]]
def s9_d_2 : List (List Nat) := [[w7,w5,w48],[w7,w46,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w25,w5,w3,w14],[w7,w24,w5,w14],[w5,w0,w3,w48],[w4,w7,w5,w14],[w7,w5,w14,w47],[w49,w7,w5,w14],[w46,w0,w3,w14],[w5,w50,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [8755]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 8 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w24,w5,w0,w3,w14],[w4,w5,w0,w3,w14],[w51,w5,w0,w3,w14],[w7,w5,w3,w14],[w5,w0,w3,w14,w47],[w49,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 8) (nx := s9_x_3) (decHints s9_P 19 [7032200531297993264,1952]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 6 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 6) (nx := s9_x_4) (decHints s9_P 19 [368733874146062816,4678702]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 2920628923610441864
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,7,11,13],[0,1,2,4,5,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,128,2048,8192]
def s10_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [2272]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 182398568089780872
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,128,512]
def s11_QM : List Nat := [1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 8191 3 13 8192 67117057 549755813887 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [2016]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 12304021926451391168
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s12_B s7_B s7_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,128,512,2048,8192,32768]
def s12_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 9845019008500271264
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [32,128,2048,32768]
def s13_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 182583526561458880
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (1085102592571150095,5,[0,3,1,4],false) := mkSlice (w := 0) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (13889313184910721216,4,[3,4,0],true) := mkSlice (w := 6) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (723401728380766730,4,[3,1,4],false) := mkSlice (w := 1) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SliceProp true s14_R s14_T (71777214294589695,4,[1,0,2,4],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SliceProp true s14_R s14_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SliceProp true s14_R s14_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SliceProp true s14_R s14_T (225176545447116,3,[0,2,3],false) := mkSlice (w := 2) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_16 : SliceProp true s14_R s14_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(17361641481138401520,6,[0,1,3,4],false),(1085102592571150095,5,[0,3,1,4],false),(18446462603027742720,5,[0,1,2,3],false),(1085086035472220160,4,[0,1,3],false),(13889313184910721216,4,[3,4,0],true),(868082074056920076,4,[0,3,4],false),(12297641735351828480,4,[1,2,3],false),(723401728380766730,4,[3,1,4],false),(9838263505978427528,4,[2,3,4],false),(281470681808895,4,[0,1,2,3],false),(71777214294589695,4,[1,0,2,4],false),(11574427654092267680,3,[1,3,4],false),(57421771435671756,3,[0,2,4],false),(225176545447116,3,[0,2,3],false),(264913582878960,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_16
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(0,[(2,0,1)]),(10,[(1,0,1)]),(0,[(3,1,2),(3,4,0)]),(0,[(3,1,3),(3,4,0)]),(5,[(0,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(2,0,2),(2,0,1)]),(10,[(2,0,1)]),(0,[(0,0,2),(1,4,1)]),(8,[(1,0,1)]),(0,[(0,2,3),(3,4,0)]),(0,[(3,2,3),(3,4,0)]),(0,[(0,0,3)]),(0,[(0,0,3),(2,0,2)]),(0,[(0,0,3),(1,4,1)]),(2,[(0,0,2),(3,4,1)]),(0,[(2,0,2),(0,0,2)]),(0,[(0,2,3),(0,4,0)]),(0,[(0,0,2),(3,4,3)]),(7,[(0,0,1)]),(2,[(2,1,2)]),(2,[(1,2,3)]),(2,[(1,2,3),(0,4,0)]),(1,[(1,2,3)]),(0,[(0,0,3),(1,4,2)]),(0,[(3,2,3),(0,4,0)]),(0,[(2,0,2),(3,4,3)]),(7,[(2,0,1)]),(7,[(2,0,2)]),(10,[(1,0,2)]),(8,[(3,0,1)]),(10,[(2,0,2)]),(9,[(0,1,2)]),(1,[(1,2,3),(0,4,0)]),(0,[(0,0,3),(3,4,2)]),(7,[(0,0,2)]),(5,[(0,0,1),(0,0,2)]),(2,[(0,0,2)]),(0,[(1,1,2)]),(0,[(3,2,3)]),(0,[(0,2,3)]),(8,[(3,1,2)]),(0,[(1,1,2),(0,4,0)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(2,[(2,2,3),(3,4,1)]),(2,[(2,2,3)]),(0,[(3,2,3),(1,4,1)]),(5,[(2,0,1)]),(0,[(0,0,3),(0,2,3)]),(0,[(1,1,2),(0,4,3)]),(0,[(3,1,2),(3,4,3)]),(0,[(3,2,3),(3,4,3)]),(0,[(3,1,3),(0,2,3)]),(8,[(0,1,2)]),(9,[(2,1,2)]),(2,[(2,1,2),(0,0,2)]),(2,[(2,1,2),(2,0,2)]),(5,[(0,0,2)]),(0,[(3,2,3),(3,4,1)]),(7,[(0,0,1),(0,0,2)]),(0,[(2,0,1),(1,4,2)]),(0,[(2,0,1),(3,4,2)]),(0,[(3,1,3),(1,4,2)]),(0,[(3,1,3),(3,4,2)]),(2,[(2,0,2)]),(2,[(2,0,2),(1,4,3)]),(5,[(2,0,2)]),(5,[(2,0,2),(2,0,1)]),(0,[(2,0,1),(3,4,3)]),(8,[(0,1,2),(1,3,0)]),(2,[(2,0,3)]),(2,[(2,1,2),(1,2,3)]),(2,[(2,1,2),(2,2,3)]),(0,[(0,0,3),(3,4,1)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[6,7,9,11,13,15,19,23,25],[0,1,2,3,4,5,8,10,12,14,16,17,18,20,21,22,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [64,128,512,2048,8192,32768,524288,8388608,33554432]
def s14_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 93 93 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[5,8,4,3,6,1,2,9,11,7,10,14,12,0,15,16],[13,41,57,51,50,42,23,83,22,27,46,55,45,31,43,58],[38,76,30,40,39,85,59,37,21,75,56,29,34,89,65,35],[63,25,32,72,52,24,26,61,64,36,28,74,17,47,48,33],[117,18,70,106,54,2306,44,92,62,2428,101,77,153,67,90,130],[214,66,116,140,179,180,667,669,123,144,288,361,668,129,143,145],[155,175,184,187,195,196,209,221,373,374,579,685,100,137,156,178],[235,242,271,49,698,53,94,96,102,109,113,115,121,122,131,147],[149,150,151,192,198,220,226,228,272,302,303,346,389,907,93,97],[103,108,114,136,141,142,152,154,177,181,193,200,233,245,274,294],[297,299,300,301,304,312,313,356,428,444,504,537,578,683,691,693],[705,706,707,708,719,908,1126,2648,105,107,110,118,119,120,125,157],[194,197,210,273,295,296,298,309,310,314,316,318,327,347,348,355],[375,84,395,437,460,500,672,684,690,694,718,732,814,1100,69,2307],[95,98,99,104,111,124,134,135,148,158,159,160,161,162,165,172],[176,182,183,186,201,206,207,208,237,238,246,247,250,265,282,284],[290,293,306,307,311,320,325,328,334,336,337]]
def s14_d_2 : List (List Nat) := [[w52,w5,w53],[w52,w54,w55],[w56,w57,w58],[w56,w57,w54],[w56,w54,w59],[w60,w54,w55],[w56,w61,w54],[w62,w63,w64],[w52,w63,w55],[w5,w65,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 10 = s14_d_2.length := rfl
def s14_d_3_0 : List (List Nat) := [[w56,w63,w67,w68],[w56,w63,w69,w68],[w56,w30,w70,w71],[w30,w72,w17,w71],[w73,w30,w0,w71],[w74,w30,w75,w68],[w76,w77,w30,w0],[w78,w63,w0,w3],[w62,w56,w79,w30],[w56,w30,w80,w81],[w56,w82,w83,w80],[w74,w30,w84,w68],[w56,w30,w70,w85],[w56,w63,w70,w68],[w74,w82,w3,w68],[w56,w30,w86,w68],[w74,w30,w70,w68],[w56,w87,w70,w68],[w56,w88,w70,w68],[w56,w89,w30,w68],[w62,w51,w56,w90],[w56,w5,w53,w91],[w56,w5,w70,w53],[w83,w63,w0,w92]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_0 : LevelN true s14_T 3 s14_d_3_0 := levelStep_fast (nl := 10) (nx := s14_x_2) (decHints s14_P 2 [3535711]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_1 : List (List Nat) := [[w52,w93,w5,w94],[w63,w6,w95,w68],[w56,w5,w96,w97],[w98,w56,w54,w55],[w56,w5,w99,w97],[w56,w49,w54,w55],[w62,w56,w54,w55],[w56,w54,w70,w68],[w56,w54,w55,w91],[w56,w58,w55,w47],[w56,w54,w55,w47],[w56,w54,w55,w100],[w101,w56,w54,w55],[w102,w56,w54,w55],[w56,w54,w103,w55],[w56,w104,w54,w55],[w56,w54,w55,w70],[w63,w70,w105,w68],[w62,w63,w106,w14],[w56,w63,w84,w68],[w107,w63,w0,w68],[w63,w108,w14,w68],[w109,w63,w70,w14],[w110,w111,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_1 : LevelN true s14_T 3 s14_d_3_1 := levelStep_fast (nl := 10) (nx := s14_x_2) (decHints s14_P 9 [18176444517066668863,12367273832261]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_2 : List (List Nat) := [[w56,w63,w111,w68],[w56,w63,w112,w68],[w56,w113,w3,w68],[w56,w5,w96,w66],[w56,w63,w94,w114],[w56,w115,w58,w68],[w56,w58,w116,w68],[w56,w58,w117,w68],[w56,w58,w118,w68],[w56,w63,w119,w68],[w63,w3,w64,w68],[w62,w5,w64,w66],[w62,w56,w63,w70],[w52,w63,w70,w68],[w52,w5,w55,w66],[w52,w120,w5,w55],[w52,w121,w5,w94],[w63,w64,w70,w68],[w56,w5,w99,w66],[w56,w63,w70,w122],[w56,w63,w55,w70],[w56,w63,w94,w123],[w124,w63,w94,w3],[w56,w63,w94,w125]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_2 : LevelN true s14_T 3 s14_d_3_2 := levelStep_fast (nl := 10) (nx := s14_x_2) (decHints s14_P 6 [1086492379058331967,15]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_3 : List (List Nat) := [[w62,w63,w0,w95],[w126,w63,w70,w127],[w63,w128,w14,w68],[w129,w63,w70,w14],[w63,w72,w95,w68],[w63,w72,w55,w14],[w63,w130,w14,w68],[w131,w63,w70,w68],[w132,w63,w70,w68],[w133,w63,w0,w55],[w5,w70,w134,w66],[w5,w0,w135,w66],[w136,w83,w63,w0],[w63,w0,w3,w137],[w138,w63,w3,w127],[w139,w63,w0,w127],[w140,w63,w0,w127],[w141,w63,w3,w127],[w63,w142,w3,w127],[w63,w0,w143,w127],[w144,w3,w137,w66],[w0,w145,w137,w66],[w5,w142,w143,w66],[w113,w146,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_3 : LevelN true s14_T 3 s14_d_3_3 := levelStep_fast (nl := 10) (nx := s14_x_2) (decHints s14_P 3 [56907333391]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3_4 : List (List Nat) := [[w147,w0,w148,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3_4 : LevelN true s14_T 3 s14_d_3_4 := levelStep_fast (nl := 10) (nx := s14_x_2) (decHints s14_P 0 []) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_d_3 : List (List Nat) := ((s14_d_3_0 ++ s14_d_3_1) ++ (s14_d_3_2 ++ (s14_d_3_3 ++ s14_d_3_4)))
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := (LevelN_append (LevelN_append s14_l_3_0 s14_l_3_1) (LevelN_append s14_l_3_2 (LevelN_append s14_l_3_3 s14_l_3_4)))
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 97 = s14_d_3.length := by decide +kernel
def s14_d_4_0 : List (List Nat) := [[w5,w0,w75,w149,w68],[w150,w5,w0,w14,w68],[w151,w5,w0,w14,w68],[w5,w0,w152,w14,w153],[w5,w0,w154,w14,w68],[w5,w0,w155,w14,w156],[w5,w0,w3,w14,w157],[w158,w0,w3,w14,w85],[w58,w0,w3,w14,w85],[w56,w159,w58,w3,w68],[w56,w45,w30,w67,w68],[w56,w160,w45,w30,w68],[w56,w45,w63,w3,w68],[w56,w82,w161,w3,w68],[w0,w162,w3,w163,w68],[w56,w164,w3,w163,w68],[w63,w0,w67,w14,w68],[w56,w5,w67,w163,w68],[w56,w165,w5,w67,w68],[w56,w161,w30,w67,w68],[w160,w63,w0,w14,w68],[w56,w160,w165,w5,w68],[w56,w160,w161,w30,w68],[w56,w161,w63,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 3 [1979892]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w56,w166,w5,w3,w68],[w161,w30,w167,w14,w68],[w161,w30,w3,w105,w68],[w168,w161,w30,w0,w68],[w161,w30,w169,w14,w68],[w56,w161,w30,w170,w3],[w62,w56,w161,w30,w3],[w171,w161,w30,w3,w68],[w56,w45,w172,w3,w68],[w5,w0,w84,w149,w68],[w30,w0,w3,w173,w68],[w171,w174,w30,w3,w68],[w30,w175,w0,w3,w176],[w56,w177,w30,w3,w68],[w56,w45,w30,w178,w68],[w56,w45,w179,w30,w68],[w45,w30,w180,w14,w68],[w181,w11,w45,w30,w68],[w56,w45,w30,w70,w68],[w56,w83,w45,w30,w68],[w56,w45,w30,w182,w68],[w56,w45,w30,w183,w68],[w56,w45,w184,w3,w68],[w56,w45,w185,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 5 [74947483]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_2 : List (List Nat) := [[w56,w45,w186,w3,w68],[w56,w45,w30,w187,w68],[w56,w45,w30,w188,w68],[w56,w45,w189,w3,w68],[w190,w45,w30,w3,w68],[w56,w45,w3,w191,w68],[w52,w45,w30,w3,w68],[w56,w192,w30,w3,w68],[w56,w193,w30,w3,w68],[w45,w30,w72,w17,w68],[w73,w45,w30,w0,w68],[w194,w45,w6,w14,w68],[w45,w195,w169,w14,w68],[w56,w45,w196,w3,w68],[w45,w172,w197,w14,w68],[w198,w199,w45,w14,w47],[w198,w194,w45,w3,w14],[w199,w45,w200,w14,w68],[w45,w195,w201,w14,w68],[w202,w45,w195,w3,w68],[w56,w5,w69,w203,w68],[w56,w204,w5,w69,w68],[w56,w205,w204,w5,w68],[w56,w63,w206,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_2 : LevelN true s14_T 4 s14_d_4_2 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 2 [11795263]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_3 : List (List Nat) := [[w63,w0,w69,w14,w68],[w205,w63,w0,w14,w68],[w63,w0,w3,w127,w203],[w207,w5,w0,w3,w203],[w208,w0,w3,w127,w203],[w209,w5,w0,w3,w203],[w5,w0,w3,w127,w210],[w211,w24,w72,w14,w68],[w212,w213,w3,w14,w68],[w212,w58,w3,w14,w68],[w56,w30,w214,w3,w68],[w56,w215,w30,w3,w68],[w30,w0,w216,w14,w71],[w56,w30,w217,w3,w68],[w218,w168,w30,w0,w68],[w218,w171,w30,w3,w68],[w30,w0,w178,w14,w71],[w168,w30,w0,w71,w68],[w219,w30,w220,w3,w68],[w56,w30,w94,w3,w71],[w0,w221,w3,w14,w71],[w30,w0,w70,w14,w71],[w171,w30,w3,w71,w68],[w30,w0,w17,w71,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_3 : LevelN true s14_T 4 s14_d_4_3 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 5 [315185958915603263]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_4 : List (List Nat) := [[w49,w222,w30,w0,w71],[w30,w72,w3,w14,w71],[w181,w30,w0,w3,w71],[w30,w0,w182,w14,w71],[w51,w56,w30,w70,w68],[w51,w30,w72,w17,w68],[w51,w73,w30,w0,w68],[w56,w223,w30,w3,w68],[w56,w30,w224,w3,w68],[w56,w30,w80,w75,w68],[w30,w80,w0,w75,w176],[w56,w225,w30,w75,w68],[w226,w5,w0,w14,w68],[w56,w227,w30,w80,w3],[w228,w30,w80,w0,w3],[w229,w30,w80,w3,w68],[w30,w80,w94,w167,w14],[w230,w30,w80,w0,w176],[w30,w80,w231,w15,w3],[w30,w5,w128,w14,w68],[w30,w175,w0,w3,w66],[w56,w232,w30,w3,w68],[w56,w30,w80,w233,w3],[w30,w80,w0,w234,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_4 : LevelN true s14_T 4 s14_d_4_4 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 9 [17609008528025187423,7782762]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_5 : List (List Nat) := [[w31,w30,w80,w231,w3],[w31,w5,w81,w14,w68],[w62,w31,w5,w55,w14],[w31,w5,w3,w55,w97],[w31,w5,w70,w66,w68],[w120,w31,w5,w70,w68],[w83,w120,w31,w5,w68],[w40,w30,w72,w14,w68],[w181,w40,w30,w0,w68],[w235,w5,w236,w14,w68],[w181,w30,w5,w236,w68],[w237,w30,w80,w0,w68],[w238,w30,w80,w0,w14],[w49,w239,w30,w0,w68],[w49,w240,w30,w0,w68],[w49,w30,w80,w0,w241],[w30,w80,w0,w3,w242],[w243,w5,w0,w244,w14],[w243,w245,w5,w0,w14],[w76,w246,w30,w0,w3],[w246,w30,w5,w0,w247],[w246,w77,w30,w5,w0],[w207,w5,w0,w3,w66],[w78,w5,w0,w3,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_5 : LevelN true s14_T 4 s14_d_4_5 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 4 [1372157620156]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_6 : List (List Nat) := [[w248,w63,w0,w3,w66],[w249,w248,w0,w3,w66],[w76,w246,w0,w3,w14],[w246,w5,w0,w247,w14],[w246,w77,w5,w0,w14],[w56,w30,w80,w250,w3],[w251,w5,w0,w252,w14],[w243,w5,w0,w178,w14],[w243,w179,w5,w0,w14],[w251,w5,w0,w182,w14],[w253,w218,w179,w30,w0],[w254,w255,w30,w0,w3],[w218,w246,w30,w0,w3],[w56,w256,w30,w3,w68],[w56,w257,w30,w80,w3],[w246,w30,w5,w0,w178],[w258,w30,w5,w0,w68],[w246,w179,w30,w5,w0],[w179,w30,w80,w220,w0],[w56,w179,w30,w80,w0],[w30,w80,w0,w259,w3],[w168,w255,w30,w80,w0],[w30,w80,w0,w3,w260],[w171,w255,w30,w80,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_6 : LevelN true s14_T 4 s14_d_4_6 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 4 [511426879]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_7 : List (List Nat) := [[w261,w30,w5,w0,w68],[w246,w5,w0,w178,w14],[w246,w179,w5,w0,w14],[w261,w5,w0,w14,w68],[w56,w82,w80,w3,w68],[w56,w30,w80,w67,w68],[w168,w262,w30,w0,w68],[w171,w262,w30,w3,w68],[w263,w30,w80,w3,w68],[w56,w30,w264,w3,w68],[w56,w79,w30,w3,w68],[w49,w79,w30,w0,w68],[w62,w79,w30,w0,w14],[w79,w30,w0,w3,w176],[w62,w56,w30,w80,w44],[w56,w30,w80,w3,w55],[w30,w80,w0,w265,w68],[w49,w30,w80,w0,w55],[w30,w80,w0,w81,w14],[w62,w30,w80,w0,w33],[w30,w80,w0,w3,w97],[w30,w80,w0,w3,w266],[w56,w30,w80,w3,w267],[w30,w80,w0,w3,w268]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_7 : LevelN true s14_T 4 s14_d_4_7 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 8 [18248563635427131151,868336]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_8 : List (List Nat) := [[w56,w7,w30,w80,w170],[w30,w80,w94,w3,w105],[w56,w30,w80,w84,w68],[w30,w80,w0,w84,w176],[w269,w168,w30,w80,w0],[w56,w270,w30,w80,w3],[w30,w80,w0,w271,w3],[w30,w80,w220,w0,w183],[w223,w168,w30,w0,w68],[w30,w80,w0,w84,w272],[w168,w270,w30,w80,w0],[w168,w30,w80,w94,w0],[w83,w30,w80,w220,w0],[w30,w80,w0,w3,w273],[w30,w80,w94,w169,w14],[w274,w30,w80,w0,w176],[w56,w30,w80,w275,w3],[w56,w30,w80,w231,w3],[w56,w30,w80,w276,w3],[w56,w30,w80,w0,w183],[w56,w277,w0,w3,w68],[w56,w80,w186,w0,w3],[w56,w30,w80,w0,w188],[w56,w189,w80,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_8 : LevelN true s14_T 4 s14_d_4_8 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 3 [3046719]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_9 : List (List Nat) := [[w56,w83,w30,w80,w0],[w56,w30,w80,w70,w68],[w56,w80,w94,w221,w3],[w56,w82,w80,w94,w3],[w56,w30,w80,w94,w70],[w56,w83,w30,w80,w94],[w190,w30,w80,w0,w3],[w56,w278,w30,w80,w3],[w56,w30,w80,w279,w3],[w82,w83,w80,w0,w14],[w30,w80,w0,w70,w66],[w83,w30,w80,w0,w66],[w83,w120,w30,w80,w0],[w280,w80,w0,w3,w66],[w281,w30,w0,w3,w66],[w30,w80,w0,w3,w282],[w171,w30,w80,w94,w3],[w269,w171,w30,w80,w3],[w30,w80,w0,w3,w283],[w284,w171,w30,w3,w68],[w285,w171,w30,w3,w68],[w286,w171,w30,w80,w3],[w287,w30,w80,w0,w14],[w49,w30,w80,w0,w288]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_9 : LevelN true s14_T 4 s14_d_4_9 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 9 [1147105042448315743,489907]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_10 : List (List Nat) := [[w30,w80,w289,w0,w3],[w30,w80,w231,w0,w111],[w140,w30,w80,w231,w0],[w62,w56,w32,w30,w68],[w56,w30,w5,w81,w68],[w62,w56,w30,w5,w55],[w56,w5,w3,w55,w290],[w56,w79,w30,w3,w55],[w30,w5,w0,w55,w99],[w49,w79,w30,w0,w55],[w79,w30,w0,w3,w97],[w291,w5,w72,w14,w68],[w34,w30,w72,w14,w68],[w181,w34,w30,w0,w68],[w30,w5,w72,w35,w68],[w292,w30,w5,w0,w68],[w56,w225,w30,w84,w68],[w168,w30,w0,w224,w68],[w168,w30,w0,w293,w68],[w168,w294,w30,w220,w68],[w107,w30,w5,w0,w68],[w295,w5,w70,w14,w68],[w30,w5,w108,w14,w68],[w56,w30,w70,w296,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_10 : LevelN true s14_T 4 s14_d_4_10 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 11 [17922284791823011703,37297777648]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_11 : List (List Nat) := [[w56,w30,w94,w3,w85],[w297,w184,w0,w3,w68],[w297,w56,w30,w70,w68],[w56,w10,w30,w70,w68],[w56,w63,w94,w3,w68],[w56,w5,w221,w70,w68],[w56,w82,w298,w3,w68],[w56,w82,w5,w70,w68],[w56,w82,w83,w5,w68],[w56,w82,w225,w3,w68],[w56,w161,w30,w70,w68],[w56,w83,w161,w30,w68],[w56,w298,w30,w70,w68],[w299,w56,w30,w70,w68],[w56,w225,w30,w70,w68],[w56,w30,w300,w94,w3],[w63,w0,w70,w14,w68],[w83,w63,w0,w14,w68],[w253,w83,w161,w30,w0],[w301,w30,w94,w0,w3],[w161,w30,w0,w302,w3],[w161,w30,w94,w0,w123],[w30,w5,w94,w0,w99],[w280,w63,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_11 : LevelN true s14_T 4 s14_d_4_11 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 25 [17874647272306818431,4568330144237051879,1008313301368567806,13380504274844782343,14]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_12 : List (List Nat) := [[w235,w5,w303,w14,w68],[w181,w30,w5,w303,w68],[w171,w30,w3,w304,w68],[w192,w30,w72,w17,w68],[w52,w192,w30,w3,w68],[w140,w177,w30,w0,w68],[w5,w0,w3,w14,w305],[w297,w5,w306,w3,w68],[w56,w5,w307,w3,w68],[w51,w56,w308,w3,w68],[w309,w310,w3,w14,w68],[w51,w309,w146,w3,w68],[w51,w5,w146,w311,w68],[w51,w5,w146,w3,w312],[w51,w56,w313,w3,w68],[w314,w5,w0,w14,w68],[w315,w5,w0,w3,w14],[w51,w49,w194,w0,w68],[w51,w5,w146,w3,w316],[w51,w46,w146,w3,w68],[w5,w72,w317,w14,w71],[w51,w168,w195,w0,w68],[w51,w171,w195,w3,w68],[w5,w0,w216,w14,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_12 : LevelN true s14_T 4 s14_d_4_12 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 2 [1463]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_13 : List (List Nat) := [[w319,w0,w216,w14,w71],[w51,w320,w5,w0,w68],[w5,w0,w321,w14,w318],[w51,w56,w164,w3,w322],[w51,w56,w5,w70,w322],[w5,w70,w14,w323,w322],[w56,w5,w324,w3,w68],[w56,w5,w70,w14,w322],[w51,w56,w164,w3,w71],[w51,w56,w5,w70,w71],[w63,w0,w3,w14,w71],[w51,w5,w72,w17,w71],[w51,w73,w5,w0,w71],[w325,w0,w3,w14,w71],[w56,w5,w70,w14,w71],[w319,w0,w70,w14,w71],[w319,w0,w3,w71,w66],[w63,w0,w3,w71,w66],[w249,w0,w3,w71,w66],[w326,w5,w0,w3,w66],[w5,w72,w17,w14,w71],[w73,w5,w0,w14,w71],[w319,w0,w182,w14,w71],[w51,w56,w5,w265,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_13 : LevelN true s14_T 4 s14_d_4_13 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 8 [14120384921809672944,286523]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_14 : List (List Nat) := [[w51,w56,w49,w5,w55],[w51,w56,w5,w327,w68],[w51,w98,w56,w5,w55],[w51,w56,w5,w81,w68],[w62,w51,w56,w5,w55],[w56,w5,w3,w53,w68],[w51,w56,w90,w3,w68],[w56,w5,w3,w55,w53],[w328,w56,w5,w3,w55],[w51,w56,w90,w3,w55],[w51,w49,w90,w0,w68],[w51,w5,w0,w55,w99],[w51,w49,w90,w0,w55],[w62,w51,w90,w0,w14],[w51,w90,w0,w3,w176],[w51,w5,w146,w3,w55],[w51,w90,w0,w3,w97],[w56,w7,w5,w329,w68],[w51,w56,w199,w7,w68],[w330,w5,w72,w14,w68],[w51,w164,w3,w105,w68],[w51,w5,w72,w35,w68],[w51,w292,w5,w0,w68],[w51,w5,w146,w84,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_14 : LevelN true s14_T 4 s14_d_4_14 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 13 [10017412119206510347,66406052512317247]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_15 : List (List Nat) := [[w51,w5,w0,w331,w68],[w56,w5,w332,w3,w68],[w333,w5,w0,w84,w68],[w51,w5,w0,w334,w68],[w51,w313,w168,w0,w68],[w51,w164,w168,w0,w68],[w51,w313,w0,w3,w272],[w51,w107,w5,w0,w68],[w51,w164,w169,w14,w68],[w51,w5,w108,w14,w68],[w51,w274,w5,w146,w68],[w51,w5,w146,w3,w122],[w51,w56,w5,w94,w123],[w51,w56,w335,w70,w68],[w51,w56,w5,w94,w114],[w56,w5,w307,w70,w68],[w56,w83,w5,w307,w68],[w56,w80,w5,w307,w3],[w336,w56,w5,w307,w3],[w337,w56,w5,w70,w68],[w51,w56,w164,w70,w68],[w51,w56,w164,w83,w68],[w51,w56,w164,w170,w3],[w62,w51,w56,w164,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_15 : LevelN true s14_T 4 s14_d_4_15 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 5 [668328850352]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_16 : List (List Nat) := [[w51,w56,w338,w70,w68],[w51,w56,w339,w70,w68],[w56,w5,w94,w3,w329],[w51,w56,w199,w94,w3],[w253,w51,w164,w83,w0],[w51,w164,w0,w302,w3],[w51,w164,w94,w0,w123],[w51,w340,w164,w3,w68],[w51,w341,w164,w0,w68],[w51,w171,w164,w3,w68],[w51,w5,w94,w0,w99],[w342,w5,w0,w3,w66],[w51,w181,w5,w303,w68],[w51,w171,w343,w3,w68],[w51,w5,w146,w3,w288],[w51,w313,w146,w3,w68],[w51,w5,w146,w119,w68],[w51,w344,w345,w3,w68],[w51,w346,w146,w3,w68],[w5,w264,w169,w14,w68],[w347,w5,w94,w0,w14],[w246,w5,w0,w182,w14],[w246,w5,w0,w183,w14],[w62,w56,w79,w5,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_16 : LevelN true s14_T 4 s14_d_4_16 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 10 [13380647058396610431,986958]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_17 : List (List Nat) := [[w56,w80,w5,w81,w14],[w335,w80,w276,w3,w14],[w335,w80,w0,w188,w14],[w335,w80,w0,w3,w66],[w257,w335,w80,w3,w14],[w348,w335,w80,w0,w14],[w335,w80,w0,w3,w203],[w83,w335,w80,w0,w14],[w278,w335,w80,w3,w14],[w335,w80,w0,w3,w349],[w335,w80,w0,w183,w14],[w56,w164,w83,w80,w14],[w56,w164,w80,w3,w66],[w56,w80,w5,w70,w66],[w56,w83,w120,w80,w5],[w56,w63,w80,w94,w3],[w83,w80,w0,w162,w14],[w83,w63,w80,w0,w14],[w281,w63,w0,w3,w14],[w350,w5,w0,w3,w14],[w63,w0,w3,w92,w68],[w63,w351,w0,w3,w68],[w352,w5,w0,w3,w68],[w56,w63,w353,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_17 : LevelN true s14_T 4 s14_d_4_17 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 3 [23074307391]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_18 : List (List Nat) := [[w5,w200,w353,w170,w14],[w287,w5,w353,w0,w14],[w354,w5,w3,w14,w68],[w340,w5,w70,w14,w68],[w5,w0,w70,w92,w66],[w83,w5,w0,w92,w66],[w63,w94,w0,w3,w92],[w63,w0,w3,w92,w66],[w249,w0,w3,w92,w66],[w355,w5,w0,w3,w66],[w62,w56,w5,w356,w14],[w5,w0,w356,w14,w357],[w336,w56,w5,w81,w14],[w336,w5,w0,w358,w14],[w336,w62,w359,w0,w14],[w336,w219,w360,w3,w14],[w336,w361,w360,w0,w14],[w336,w360,w83,w0,w14],[w336,w360,w0,w3,w66],[w336,w360,w0,w3,w349],[w336,w360,w0,w183,w14],[w336,w5,w0,w362,w14],[w5,w276,w3,w14,w363],[w336,w309,w276,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_18 : LevelN true s14_T 4 s14_d_4_18 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 2 [7468831]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_19 : List (List Nat) := [[w364,w5,w0,w187,w14],[w364,w5,w0,w3,w66],[w336,w56,w5,w70,w66],[w336,w56,w83,w120,w5],[w336,w56,w63,w94,w3],[w365,w5,w0,w70,w14],[w336,w5,w0,w366,w14],[w365,w5,w0,w3,w66],[w5,w94,w72,w367,w14],[w364,w5,w0,w70,w14],[w336,w5,w0,w368,w14],[w336,w313,w83,w0,w14],[w336,w83,w63,w0,w14],[w336,w313,w0,w3,w66],[w63,w0,w3,w14,w369],[w370,w5,w0,w371,w14],[w365,w5,w0,w187,w14],[w365,w5,w0,w182,w14],[w364,w5,w0,w182,w14],[w372,w5,w276,w3,w14],[w336,w373,w276,w3,w14],[w374,w5,w94,w170,w14],[w375,w5,w94,w14],[w63,w6,w220,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_19 : LevelN true s14_T 4 s14_d_4_19 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 5 [668321335071]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_20 : List (List Nat) := [[w164,w376,w6,w14,w68],[w164,w42,w6,w14,w68],[w164,w5,w377,w14,w68],[w164,w5,w6,w288,w14],[w63,w72,w3,w14,w68],[w52,w120,w5,w3,w68],[w52,w5,w94,w170,w14],[w93,w5,w94,w72,w14],[w63,w6,w70,w14,w68],[w5,w6,w95,w66,w68],[w63,w6,w94,w170,w14],[w378,w5,w6,w94,w14],[w194,w5,w6,w94,w14],[w297,w98,w5,w55,w14],[w56,w5,w55,w14,w379],[w56,w5,w96,w14,w68],[w98,w380,w5,w55,w14],[w56,w5,w55,w96,w14],[w98,w56,w5,w55,w97],[w56,w5,w362,w14,w68],[w56,w158,w3,w55,w14],[w56,w5,w55,w14,w381],[w56,w5,w99,w14,w68],[w56,w5,w55,w99,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_20 : LevelN true s14_T 4 s14_d_4_20 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 25 [646460676112666868,4724065677058804491,94369059814719887]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_21 : List (List Nat) := [[w56,w49,w5,w55,w97],[w382,w56,w5,w55,w14],[w56,w5,w358,w14,w68],[w56,w5,w55,w14,w357],[w62,w56,w121,w5,w68],[w62,w56,w90,w5,w14],[w62,w56,w5,w55,w97],[w62,w56,w121,w5,w55],[w56,w54,w3,w55,w68],[w56,w383,w5,w3,w68],[w56,w58,w3,w55,w14],[w56,w5,w3,w55,w384],[w56,w79,w5,w3,w97],[w56,w90,w5,w3,w97],[w56,w54,w3,w55,w14],[w56,w54,w5,w3,w55],[w56,w54,w3,w55,w97],[w56,w54,w3,w55],[w56,w385,w3,w55,w97],[w101,w56,w5,w55,w97],[w56,w383,w5,w3,w55],[w56,w58,w44,w47,w68],[w5,w386,w33,w14,w68],[w5,w386,w55,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_21 : LevelN true s14_T 4 s14_d_4_21 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 29 [12321039288273006927,1006763908717998991,2950472417521324023,6344996284372677663,16649229681487822111,72269488]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_22 : List (List Nat) := [[w387,w5,w0,w14,w381],[w269,w5,w0,w99,w14],[w5,w0,w388,w14,w381],[w5,w386,w55,w99,w14],[w5,w0,w99,w14,w97],[w389,w5,w0,w99,w14],[w390,w5,w0,w55,w14],[w49,w54,w0,w55,w14],[w90,w5,w0,w14,w357],[w62,w54,w0,w55,w14],[w101,w54,w0,w55,w14],[w104,w54,w0,w55,w14],[w391,w5,w0,w3,w392],[w208,w0,w3,w14,w393],[w56,w58,w3,w394,w68],[w56,w7,w63,w3,w68],[w56,w7,w395,w5,w68],[w56,w7,w41,w58,w68],[w5,w70,w105,w66,w68],[w120,w5,w70,w105,w68],[w63,w94,w3,w105,w68],[w396,w5,w72,w14,w68],[w63,w3,w106,w14,w68],[w62,w5,w106,w14,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_22 : LevelN true s14_T 4 s14_d_4_22 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 12 [17707343553642975211,14626477432316682018,3247]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_23 : List (List Nat) := [[w11,w63,w70,w14,w68],[w133,w11,w120,w5,w68],[w62,w11,w63,w94,w14],[w5,w0,w397,w14,w68],[w360,w168,w398,w14,w68],[w399,w360,w168,w0,w14],[w5,w0,w400,w14,w68],[w5,w0,w401,w3,w14],[w158,w0,w84,w14,w68],[w56,w5,w84,w402,w68],[w56,w5,w84,w66,w68],[w56,w5,w84,w403,w68],[w56,w5,w404,w14,w68],[w56,w63,w220,w3,w68],[w56,w158,w84,w14,w68],[w56,w405,w84,w14,w68],[w56,w406,w5,w84,w68],[w74,w5,w84,w14,w68],[w56,w407,w5,w14,w68],[w56,w5,w84,w408,w68],[w56,w58,w84,w14,w68],[w56,w208,w84,w14,w68],[w56,w5,w70,w66,w68],[w56,w120,w5,w70,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_23 : LevelN true s14_T 4 s14_d_4_23 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 6 [17919688744136014767,128]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_24 : List (List Nat) := [[w56,w83,w120,w5,w68],[w63,w220,w0,w84,w68],[w58,w84,w14,w323,w68],[w63,w0,w84,w14,w68],[w270,w5,w386,w3,w14],[w168,w270,w5,w386,w14],[w270,w5,w0,w404,w14],[w168,w63,w220,w0,w68],[w168,w63,w0,w14,w68],[w409,w0,w3,w14,w68],[w409,w270,w0,w3,w14],[w410,w411,w5,w14,w68],[w411,w412,w5,w14,w68],[w413,w58,w3,w14,w68],[w107,w5,w0,w66,w68],[w107,w120,w5,w0,w68],[w63,w220,w0,w70,w68],[w83,w63,w220,w0,w68],[w5,w72,w273,w14,w68],[w414,w5,w0,w14,w68],[w93,w415,w5,w0,w68],[w93,w5,w220,w72,w68],[w58,w220,w0,w182,w68],[w58,w220,w0,w216,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_24 : LevelN true s14_T 4 s14_d_4_24 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 8 [161989889544812639,2752]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_25 : List (List Nat) := [[w309,w416,w3,w14,w68],[w207,w309,w0,w3,w176],[w297,w309,w146,w3,w68],[w417,w309,w276,w3,w14],[w418,w309,w0,w3,w176],[w63,w0,w3,w127,w176],[w419,w0,w3,w127,w176],[w391,w309,w0,w3,w176],[w164,w5,w108,w14,w68],[w63,w70,w14,w323,w68],[w5,w108,w14,w66,w68],[w109,w5,w70,w14,w66],[w120,w5,w108,w14,w68],[w5,w94,w70,w14,w420],[w58,w70,w14,w323,w68],[w5,w70,w14,w420,w68],[w83,w5,w94,w14,w420],[w421,w63,w3,w14,w68],[w63,w94,w169,w14,w68],[w109,w63,w94,w3,w14],[w207,w5,w94,w169,w14],[w58,w0,w3,w127,w66],[w110,w0,w3,w127,w176],[w208,w0,w3,w127,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_25 : LevelN true s14_T 4 s14_d_4_25 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 12 [1007540639077400799,2164965742283460520,790508503263]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_26 : List (List Nat) := [[w5,w111,w127,w323,w176],[w391,w5,w0,w3,w66],[w63,w0,w3,w127,w66],[w249,w0,w3,w127,w66],[w136,w5,w0,w3,w66],[w58,w111,w14,w323,w68],[w58,w112,w14,w323,w68],[w110,w231,w3,w14,w68],[w208,w111,w14,w323,w68],[w422,w5,w276,w3,w14],[w5,w0,w187,w14,w156],[w56,w5,w70,w14,w156],[w56,w5,w70,w14,w85],[w56,w423,w5,w3,w68],[w5,w0,w424,w14,w379],[w5,w0,w425,w14,w68],[w98,w5,w94,w424,w14],[w56,w426,w5,w3,w68],[w56,w5,w94,w427,w14],[w158,w0,w3,w14,w428],[w56,w429,w5,w3,w68],[w158,w0,w187,w14,w68],[w56,w63,w276,w3,w68],[w56,w63,w0,w187,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_26 : LevelN true s14_T 4 s14_d_4_26 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 9 [15041318003352403392,1493]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_27 : List (List Nat) := [[w5,w0,w187,w14,w430],[w56,w120,w5,w187,w68],[w56,w63,w0,w188,w68],[w5,w0,w188,w14,w430],[w56,w120,w5,w188,w68],[w5,w0,w3,w430,w66],[w431,w5,w0,w3,w66],[w63,w0,w3,w432,w66],[w249,w0,w3,w432,w66],[w56,w63,w231,w3,w68],[w56,w177,w63,w3,w68],[w56,w5,w111,w66,w68],[w5,w0,w433,w14,w430],[w434,w5,w0,w14,w430],[w56,w5,w368,w14,w68],[w56,w435,w5,w3,w68],[w63,w276,w3,w14,w68],[w136,w5,w276,w3,w14],[w63,w0,w187,w14,w68],[w136,w5,w0,w187,w14],[w63,w0,w188,w14,w68],[w136,w5,w0,w188,w14],[w136,w5,w142,w3,w14],[w136,w5,w0,w436,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_27 : LevelN true s14_T 4 s14_d_4_27 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 4 [56046632958303]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_28 : List (List Nat) := [[w136,w5,w0,w143,w14],[w56,w5,w70,w66,w437],[w56,w5,w94,w96,w14],[w56,w63,w94,w3,w437],[w56,w5,w94,w114,w66],[w5,w0,w182,w134,w14],[w438,w5,w0,w134,w14],[w56,w405,w111,w14,w68],[w405,w0,w3,w14,w430],[w56,w158,w111,w14,w68],[w158,w0,w3,w14,w430],[w158,w0,w155,w14,w68],[w56,w158,w112,w14,w68],[w413,w158,w3,w14,w68],[w56,w158,w70,w14,w68],[w56,w120,w158,w3,w68],[w56,w5,w111,w403,w68],[w56,w405,w70,w14,w68],[w56,w120,w405,w3,w68],[w56,w5,w70,w432,w66],[w56,w63,w94,w3,w432],[w136,w58,w0,w3,w14],[w136,w208,w0,w3,w14],[w56,w413,w58,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_28 : LevelN true s14_T 4 s14_d_4_28 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 6 [18311428226454519327,10509]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_29 : List (List Nat) := [[w56,w36,w58,w3,w68],[w56,w120,w5,w116,w68],[w56,w439,w120,w5,w68],[w56,w58,w275,w3,w68],[w56,w58,w271,w3,w68],[w56,w440,w58,w3,w68],[w56,w58,w3,w37,w68],[w56,w63,w0,w70,w68],[w56,w5,w70,w402,w68],[w56,w5,w441,w70,w68],[w56,w83,w63,w0,w68],[w56,w442,w5,w3,w68],[w56,w63,w146,w3,w68],[w63,w146,w3,w14,w68],[w56,w313,w70,w14,w68],[w56,w313,w83,w14,w68],[w56,w313,w3,w66,w68],[w56,w5,w119,w66,w68],[w56,w443,w70,w14,w68],[w56,w63,w444,w3,w68],[w56,w5,w67,w66,w68],[w56,w120,w5,w67,w68],[w56,w120,w160,w5,w68],[w56,w5,w70,w163,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_29 : LevelN true s14_T 4 s14_d_4_29 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 9 [17748460685678539855,8861422866226]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_30 : List (List Nat) := [[w56,w165,w5,w70,w68],[w56,w83,w165,w5,w68],[w56,w5,w86,w14,w68],[w56,w445,w5,w3,w68],[w56,w164,w63,w3,w68],[w56,w164,w166,w3,w68],[w56,w5,w70,w446,w68],[w56,w447,w5,w70,w68],[w56,w5,w3,w448,w68],[w5,w3,w64,w66,w68],[w62,w5,w94,w64,w14],[w56,w63,w3,w70,w68],[w62,w56,w5,w70,w66],[w62,w56,w120,w5,w70],[w56,w93,w5,w94,w70],[w52,w5,w70,w66,w68],[w52,w120,w5,w70,w68],[w52,w5,w94,w55,w14],[w5,w64,w70,w66,w68],[w120,w5,w64,w70,w68],[w56,w5,w449,w70,w68],[w56,w450,w5,w70,w68],[w451,w5,w70,w14,w68],[w74,w5,w70,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_30 : LevelN true s14_T 4 s14_d_4_30 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 20 [17820662341771261535,14264323964672117521,5256614815521305903,61198433967]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_31 : List (List Nat) := [[w56,w5,w70,w452,w68],[w56,w5,w453,w70,w68],[w56,w63,w94,w70,w68],[w56,w63,w70,w14,w68],[w56,w249,w70,w14,w68],[w56,w5,w70,w127,w66],[w253,w56,w5,w70,w66],[w56,w63,w5,w70,w68],[w56,w63,w70,w66,w68],[w56,w63,w70,w68],[w56,w249,w70,w66,w68],[w56,w5,w55,w70,w66],[w56,w5,w70,w122,w66],[w56,w166,w5,w70,w68],[w56,w120,w5,w55,w70],[w56,w121,w5,w94,w70],[w56,w5,w94,w99,w14],[w56,w454,w5,w14,w68],[w56,w5,w455,w70,w14],[w456,w56,w5,w70,w14],[w56,w457,w5,w14,w68],[w56,w5,w70,w14,w458],[w56,w5,w459,w70,w14],[w56,w5,w70,w460,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_31 : LevelN true s14_T 4 s14_d_4_31 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 14 [13829143090947927867,860679366874436081,67365303103]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_32 : List (List Nat) := [[w56,w406,w5,w70,w68],[w461,w5,w70,w14,w68],[w56,w89,w5,w14,w68],[w56,w5,w70,w408,w68],[w56,w462,w5,w70,w68],[w56,w58,w70,w14,w68],[w56,w208,w70,w14,w68],[w56,w5,w366,w14,w68],[w56,w463,w63,w3,w68],[w56,w83,w63,w94,w68],[w56,w83,w166,w5,w68],[w56,w120,w63,w3,w68],[w56,w63,w94,w3,w127],[w253,w56,w63,w94,w3],[w56,w120,w249,w3,w68],[w56,w5,w94,w123,w66],[w56,w63,w94,w3,w122],[w56,w82,w63,w3,w68],[w56,w175,w63,w94,w3],[w464,w56,w63,w94,w3],[w56,w63,w94,w170,w3],[w62,w56,w63,w94,w3],[w56,w378,w5,w94,w3],[w74,w120,w5,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_32 : LevelN true s14_T 4 s14_d_4_32 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 12 [13775376630714233055,11592047797423045362,62261426356]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_33 : List (List Nat) := [[w56,w120,w5,w465,w68],[w56,w120,w5,w466,w68],[w56,w120,w58,w3,w68],[w56,w120,w208,w3,w68],[w56,w120,w5,w182,w68],[w56,w120,w5,w183,w68],[w56,w467,w5,w3,w68],[w56,w467,w3,w68],[w56,w468,w5,w3,w68],[w469,w120,w5,w3,w68],[w56,w5,w470,w3,w68],[w56,w120,w5,w3,w471],[w472,w56,w120,w5,w3],[w56,w473,w5,w3,w68],[w56,w474,w5,w3,w68],[w56,w120,w5,w475,w68],[w56,w120,w476,w5,w68],[w56,w287,w5,w94,w14],[w56,w93,w5,w94,w91],[w56,w395,w5,w94,w3],[w5,w72,w477,w14,w68],[w52,w93,w5,w0,w68],[w56,w93,w5,w72,w68],[w56,w58,w111,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_33 : LevelN true s14_T 4 s14_d_4_33 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 2 [5305615]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_34 : List (List Nat) := [[w56,w58,w0,w182,w68],[w56,w58,w112,w14,w68],[w56,w58,w0,w216,w68],[w56,w208,w111,w14,w68],[w58,w0,w271,w3,w127],[w5,w94,w0,w478,w14],[w479,w5,w0,w14,w68],[w63,w0,w162,w3,w68],[w62,w164,w376,w0,w14],[w164,w376,w72,w14,w68],[w164,w5,w72,w55,w14],[w207,w164,w83,w0,w14],[w164,w83,w480,w0,w14],[w207,w164,w0,w3,w66],[w5,w0,w481,w14,w68],[w5,w0,w482,w3,w68],[w164,w5,w200,w170,w14],[w287,w164,w5,w0,w14],[w62,w164,w42,w0,w14],[w198,w63,w70,w14,w68],[w278,w63,w3,w14,w68],[w62,w63,w0,w70,w14],[w63,w0,w3,w95,w68],[w133,w63,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_34 : LevelN true s14_T 4 s14_d_4_34 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 4 [65904381260063]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_35 : List (List Nat) := [[w62,w5,w0,w95,w66],[w5,w94,w0,w483,w14],[w133,w93,w5,w94,w0],[w126,w63,w70,w14,w68],[w63,w0,w70,w127,w66],[w63,w0,w70,w14,w122],[w63,w15,w70,w14,w68],[w484,w63,w70,w14,w68],[w63,w72,w70,w14,w68],[w63,w70,w14,w68,w485],[w63,w0,w95,w70,w68],[w133,w63,w0,w70,w68],[w63,w0,w55,w70,w14],[w249,w0,w70,w127,w66],[w5,w72,w95,w66,w68],[w5,w72,w55,w14,w66],[w126,w5,w70,w127,w66],[w126,w5,w70,w14,w122],[w5,w130,w14,w66,w68],[w131,w5,w70,w66,w68],[w486,w5,w70,w14,w68],[w132,w5,w70,w66,w68],[w133,w5,w0,w55,w66],[w249,w0,w70,w127,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_35 : LevelN true s14_T 4 s14_d_4_35 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 37 [16098695151279469503,16105144537785824928,12253724630489364640,1008138772513792223,1008420249536806810,13375937089639661482,17310505662432284147,17636019234941230946,257345669028365]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_36 : List (List Nat) := [[w136,w5,w0,w70,w14],[w207,w5,w0,w70,w66],[w136,w5,w0,w70,w66],[w5,w0,w99,w14,w66],[w380,w5,w0,w99,w14],[w120,w5,w72,w95,w68],[w120,w5,w72,w55,w14],[w132,w120,w5,w70,w68],[w133,w120,w5,w0,w55],[w90,w5,w94,w72,w14],[w121,w5,w94,w72,w14],[w5,w94,w72,w99,w14],[w133,w121,w5,w94,w0],[w207,w0,w338,w70,w14],[w487,w5,w0,w70,w14],[w5,w146,w302,w70,w14],[w5,w0,w302,w99,w14],[w5,w94,w146,w99,w14],[w5,w94,w386,w99,w14],[w208,w0,w70,w127,w14],[w391,w5,w0,w70,w14],[w83,w63,w0,w127,w66],[w83,w63,w0,w14,w122],[w253,w83,w63,w0,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_36 : LevelN true s14_T 4 s14_d_4_36 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 13 [3743405005898429887,3763647885669467]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_37 : List (List Nat) := [[w83,w175,w63,w0,w14],[w464,w83,w63,w0,w14],[w83,w63,w0,w127,w14],[w83,w249,w0,w127,w66],[w136,w83,w5,w0,w14],[w207,w83,w5,w0,w66],[w136,w83,w5,w0,w66],[w113,w0,w3,w14,w68],[w113,w0,w3,w66,w68],[w0,w488,w3,w66,w68],[w63,w0,w119,w14,w68],[w489,w63,w0,w14,w68],[w435,w63,w0,w3,w68],[w435,w249,w0,w3,w68],[w113,w435,w0,w3,w68],[w490,w435,w0,w3,w68],[w126,w63,w94,w3,w127],[w136,w63,w94,w0,w3],[w63,w94,w0,w123,w14],[w63,w491,w3,w14,w68],[w492,w63,w3,w14,w68],[w63,w94,w167,w14,w68],[w129,w63,w94,w3,w14],[w63,w94,w0,w125,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_37 : LevelN true s14_T 4 s14_d_4_37 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 10 [11592094961517328159,11592118166200767990,4853240]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_38 : List (List Nat) := [[w493,w63,w3,w14,w68],[w63,w94,w494,w14,w68],[w131,w63,w94,w3,w68],[w5,w94,w3,w134,w66],[w207,w0,w338,w3,w66],[w487,w5,w0,w3,w66],[w495,w5,w0,w3,w66],[w207,w63,w0,w3,w66],[w249,w63,w0,w3,w127],[w63,w0,w3,w85,w66],[w63,w0,w111,w14,w68],[w140,w63,w0,w14,w68],[w63,w231,w0,w3,w127],[w126,w63,w0,w3,w127],[w141,w63,w3,w14,w68],[w63,w0,w496,w3,w127],[w63,w497,w3,w14,w68],[w498,w63,w0,w3,w14],[w499,w63,w0,w3,w127],[w136,w63,w0,w3,w14],[w136,w63,w0,w3,w68],[w495,w63,w0,w3,w66],[w136,w63,w0,w3,w127],[w136,w63,w0,w3,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_38 : LevelN true s14_T 4 s14_d_4_38 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 15 [2252914921614057695,16572788776422580729,517768771137173183]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_39 : List (List Nat) := [[w63,w0,w500,w14,w68],[w63,w0,w123,w14,w68],[w63,w0,w112,w14,w68],[w501,w63,w0,w14,w68],[w502,w63,w3,w14,w68],[w63,w503,w3,w14,w68],[w504,w63,w0,w3,w68],[w63,w0,w3,w505,w14],[w506,w63,w0,w3,w14],[w63,w217,w3,w14,w68],[w63,w0,w155,w14,w68],[w63,w0,w507,w14,w68],[w63,w0,w3,w14,w85],[w63,w0,w508,w14,w68],[w63,w0,w125,w14,w68],[w63,w0,w509,w14,w68],[w510,w63,w0,w14,w68],[w63,w0,w3,w511,w68],[w171,w63,w3,w14,w68],[w63,w200,w3,w14,w68],[w63,w0,w3,w14,w512],[w63,w0,w3,w513,w68],[w181,w63,w0,w3,w68],[w63,w0,w182,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_39 : LevelN true s14_T 4 s14_d_4_39 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 1 [2655]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_40 : List (List Nat) := [[w63,w0,w183,w14,w68],[w5,w0,w3,w514,w66],[w136,w249,w0,w3,w14],[w249,w144,w3,w127,w66],[w249,w138,w3,w127,w66],[w249,w0,w145,w127,w66],[w249,w139,w0,w127,w66],[w249,w0,w3,w137,w66],[w136,w249,w0,w3,w127],[w136,w249,w0,w3,w66],[w140,w5,w0,w127,w66],[w158,w0,w3,w127,w66],[w405,w0,w3,w127,w66],[w5,w0,w3,w134,w66],[w141,w5,w3,w127,w66],[w515,w5,w0,w14,w68],[w516,w0,w3,w127,w66],[w517,w0,w3,w127,w66],[w5,w0,w3,w518,w66],[w5,w0,w3,w519,w66],[w5,w0,w3,w520,w66],[w5,w0,w3,w137,w66],[w207,w249,w0,w3,w66],[w521,w5,w0,w3,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_40 : LevelN true s14_T 4 s14_d_4_40 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 12 [16114434443379847391,17780182691082926512,4918083]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_41 : List (List Nat) := [[w138,w5,w3,w127,w66],[w139,w5,w0,w127,w66],[w5,w142,w3,w127,w66],[w5,w0,w143,w127,w66],[w136,w5,w142,w3,w127],[w136,w5,w0,w143,w127],[w522,w5,w0,w3,w66],[w136,w5,w523,w3,w66],[w136,w5,w142,w3,w66],[w136,w5,w0,w436,w66],[w136,w5,w0,w143,w66],[w5,w276,w94,w123,w14],[w435,w5,w146,w3,w68],[w113,w120,w0,w3,w68],[w409,w120,w0,w3,w68],[w486,w524,w5,w14,w68],[w493,w525,w3,w14,w68],[w5,w200,w282,w14,w68],[w526,w5,w0,w14,w68],[w5,w0,w527,w14,w68],[w199,w5,w200,w94,w14],[w5,w0,w528,w288,w14],[w5,w0,w529,w14,w381],[w5,w94,w0,w530,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_41 : LevelN true s14_T 4 s14_d_4_41 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 11 [17883639053709080863,18237659443945346]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_42 : List (List Nat) := [[w181,w93,w5,w94,w0],[w207,w5,w94,w531,w14],[w5,w146,w302,w532,w14],[w370,w5,w0,w134,w14],[w5,w72,w533,w14,w68],[w5,w0,w534,w14,w68],[w5,w386,w0,w288,w14],[w5,w386,w95,w14,w68],[w313,w386,w3,w14,w68],[w535,w386,w3,w14,w68],[w5,w386,w534,w14,w68],[w5,w386,w288,w14],[w5,w0,w182,w536,w14],[w537,w5,w0,w14,w68],[w93,w5,w538,w72,w68],[w52,w93,w5,w72,w68],[w93,w5,w539,w0,w68],[w5,w72,w540,w14,w68],[w5,w72,w425,w14,w68],[w5,w0,w541,w14,w68],[w542,w5,w3,w402,w68],[w207,w195,w0,w183,w14],[w207,w543,w0,w182,w14],[w5,w544,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_42 : LevelN true s14_T 4 s14_d_4_42 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 4 [21727413519]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_43 : List (List Nat) := [[w5,w0,w545,w14,w68],[w391,w5,w0,w546,w14],[w391,w5,w0,w182,w14],[w208,w0,w182,w127,w14],[w147,w0,w3,w14,w68],[w391,w58,w0,w546,w14],[w208,w0,w111,w127,w14],[w208,w0,w546,w127,w14],[w391,w208,w0,w546,w14],[w391,w5,w0,w111,w14],[w391,w5,w0,w547,w14],[w76,w5,w0,w148,w14],[w548,w5,w0,w148,w14],[w391,w5,w0,w549,w14],[w550,w5,w0,w148,w14],[w5,w142,w0,w148,w14],[w391,w147,w0,w3,w14],[w391,w147,w0,w3,w68],[w58,w0,w216,w14,w71],[w58,w0,w321,w14,w71],[w5,w231,w0,w99,w14],[w5,w231,w497,w55,w14],[w548,w5,w0,w183,w14],[w195,w480,w0,w183,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_43 : LevelN true s14_T 4 s14_d_4_43 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 2 [940832567519]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_44 : List (List Nat) := [[w391,w5,w523,w182,w14],[w391,w5,w523,w546,w14],[w269,w5,w146,w530,w14],[w391,w5,w146,w182,w14],[w391,w5,w146,w546,w14],[w147,w146,w3,w14,w68],[w391,w5,w0,w530,w14],[w391,w5,w0,w216,w14],[w391,w5,w0,w187,w14],[w76,w5,w0,w183,w14],[w254,w5,w0,w183,w14],[w136,w5,w0,w182,w14],[w136,w5,w0,w183,w14],[w551,w5,w3,w14,w68],[w552,w5,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4_44 : LevelN true s14_T 4 s14_d_4_44 := levelStep_fast (nl := 97) (nx := s14_x_3) (decHints s14_P 0 []) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_d_4 : List (List Nat) := (((((s14_d_4_0 ++ s14_d_4_1) ++ (s14_d_4_2 ++ (s14_d_4_3 ++ s14_d_4_4))) ++ ((s14_d_4_5 ++ (s14_d_4_6 ++ s14_d_4_7)) ++ (s14_d_4_8 ++ (s14_d_4_9 ++ s14_d_4_10)))) ++ (((s14_d_4_11 ++ s14_d_4_12) ++ (s14_d_4_13 ++ (s14_d_4_14 ++ s14_d_4_15))) ++ ((s14_d_4_16 ++ (s14_d_4_17 ++ s14_d_4_18)) ++ (s14_d_4_19 ++ (s14_d_4_20 ++ s14_d_4_21))))) ++ ((((s14_d_4_22 ++ s14_d_4_23) ++ (s14_d_4_24 ++ (s14_d_4_25 ++ s14_d_4_26))) ++ ((s14_d_4_27 ++ (s14_d_4_28 ++ s14_d_4_29)) ++ (s14_d_4_30 ++ (s14_d_4_31 ++ s14_d_4_32)))) ++ (((s14_d_4_33 ++ (s14_d_4_34 ++ s14_d_4_35)) ++ (s14_d_4_36 ++ (s14_d_4_37 ++ s14_d_4_38))) ++ ((s14_d_4_39 ++ (s14_d_4_40 ++ s14_d_4_41)) ++ (s14_d_4_42 ++ (s14_d_4_43 ++ s14_d_4_44))))))
set_option maxRecDepth 16384 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_4_0 s14_l_4_1) (LevelN_append s14_l_4_2 (LevelN_append s14_l_4_3 s14_l_4_4))) (LevelN_append (LevelN_append s14_l_4_5 (LevelN_append s14_l_4_6 s14_l_4_7)) (LevelN_append s14_l_4_8 (LevelN_append s14_l_4_9 s14_l_4_10)))) (LevelN_append (LevelN_append (LevelN_append s14_l_4_11 s14_l_4_12) (LevelN_append s14_l_4_13 (LevelN_append s14_l_4_14 s14_l_4_15))) (LevelN_append (LevelN_append s14_l_4_16 (LevelN_append s14_l_4_17 s14_l_4_18)) (LevelN_append s14_l_4_19 (LevelN_append s14_l_4_20 s14_l_4_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_4_22 s14_l_4_23) (LevelN_append s14_l_4_24 (LevelN_append s14_l_4_25 s14_l_4_26))) (LevelN_append (LevelN_append s14_l_4_27 (LevelN_append s14_l_4_28 s14_l_4_29)) (LevelN_append s14_l_4_30 (LevelN_append s14_l_4_31 s14_l_4_32)))) (LevelN_append (LevelN_append (LevelN_append s14_l_4_33 (LevelN_append s14_l_4_34 s14_l_4_35)) (LevelN_append s14_l_4_36 (LevelN_append s14_l_4_37 s14_l_4_38))) (LevelN_append (LevelN_append s14_l_4_39 (LevelN_append s14_l_4_40 s14_l_4_41)) (LevelN_append s14_l_4_42 (LevelN_append s14_l_4_43 s14_l_4_44))))))
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 1071 = s14_d_4.length := by decide +kernel
def s14_d_5_0 : List (List Nat) := [[w553,w5,w0,w3,w554,w68],[w297,w5,w0,w3,w554,w68],[w45,w30,w0,w3,w554,w68],[w56,w45,w5,w3,w554,w68],[w297,w555,w5,w0,w3,w68],[w56,w555,w45,w5,w3,w68],[w56,w556,w45,w30,w3,w68],[w553,w5,w0,w3,w557,w68],[w297,w5,w0,w3,w557,w68],[w45,w30,w0,w3,w557,w68],[w56,w45,w5,w3,w557,w68],[w297,w5,w0,w3,w558,w68],[w56,w45,w5,w3,w558,w68],[w559,w5,w0,w3,w560,w14],[w198,w45,w5,w3,w560,w14],[w56,w561,w45,w30,w3,w68],[w297,w5,w0,w75,w14,w68],[w297,w562,w5,w0,w14,w68],[w360,w31,w45,w3,w14,w68],[w360,w45,w0,w75,w14,w68],[w360,w562,w45,w0,w14,w68],[w559,w360,w0,w3,w14,w68],[w360,w45,w6,w3,w14,w68],[w56,w360,w45,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 27 [4925543005772165811,3582131468548469430,1448]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w198,w360,w45,w3,w14,w68],[w31,w45,w5,w75,w14,w68],[w31,w562,w45,w5,w14,w68],[w559,w5,w0,w75,w14,w68],[w56,w45,w5,w75,w14,w68],[w198,w45,w5,w75,w14,w68],[w562,w161,w5,w0,w14,w68],[w56,w562,w45,w5,w14,w68],[w313,w45,w0,w3,w14,w68],[w559,w227,w5,w0,w3,w14],[w198,w227,w45,w5,w3,w14],[w553,w5,w0,w67,w14,w68],[w160,w553,w5,w0,w14,w68],[w553,w5,w0,w3,w163,w68],[w553,w563,w0,w3,w14,w68],[w553,w5,w0,w3,w149,w68],[w360,w0,w3,w14,w68,w564],[w31,w5,w75,w14,w68],[w31,w227,w5,w3,w14,w68],[w562,w5,w0,w75,w14,w68],[w5,w0,w75,w14,w68,w564],[w360,w562,w5,w0,w14,w68],[w562,w227,w5,w0,w14,w68],[w313,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 25 [13118734043236753654,17744449372642260400,122076866367671219]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2 : List (List Nat) := [[w56,w227,w5,w3,w14,w68],[w565,w5,w3,w14,w68],[w553,w5,w0,w70,w14,w68],[w83,w553,w5,w0,w14,w68],[w553,w5,w0,w3,w66,w68],[w566,w5,w0,w3,w14,w68],[w567,w5,w0,w3,w14,w68],[w5,w0,w3,w568,w14,w68],[w553,w5,w0,w3,w349,w68],[w569,w5,w0,w3,w14,w68],[w553,w5,w72,w3,w14,w68],[w228,w5,w0,w3,w14,w68],[w553,w58,w0,w3,w14,w68],[w570,w5,w0,w3,w14,w68],[w553,w5,w0,w182,w14,w68],[w553,w5,w0,w183,w14,w68],[w30,w0,w3,w14,w571,w68],[w171,w5,w3,w14,w572,w68],[w573,w5,w0,w3,w14,w68],[w46,w0,w3,w14,w572,w68],[w5,w200,w3,w14,w572,w68],[w574,w0,w3,w14,w572,w68],[w5,w0,w575,w3,w14,w68],[w199,w0,w3,w14,w572,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelN true s14_T 5 s14_d_5_2 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 31 [5429923059525007883,6956982830816781875,370511491171]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_3 : List (List Nat) := [[w278,w5,w3,w14,w572,w68],[w576,w5,w0,w3,w14,w68],[w5,w72,w3,w14,w572,w68],[w5,w0,w3,w14,w577,w68],[w5,w0,w3,w357,w572,w68],[w5,w0,w3,w578,w572,w68],[w579,w5,w0,w3,w14,w68],[w5,w0,w3,w127,w572,w176],[w58,w0,w3,w14,w572,w68],[w5,w0,w3,w14,w571,w176],[w5,w146,w3,w14,w572,w68],[w5,w0,w500,w14,w572,w68],[w5,w0,w123,w14,w572,w68],[w5,w0,w3,w14,w580,w68],[w195,w0,w3,w14,w572,w68],[w5,w276,w3,w14,w572,w68],[w5,w0,w182,w14,w572,w68],[w5,w0,w183,w14,w572,w68],[w45,w335,w581,w3,w14,w68],[w161,w335,w0,w3,w14,w68],[w45,w335,w6,w3,w14,w68],[w198,w45,w335,w3,w14,w68],[w45,w582,w0,w3,w14,w68],[w559,w5,w0,w3,w14,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_3 : LevelN true s14_T 5 s14_d_5_3 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 23 [10667807818288333956,767598858353468]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_4 : List (List Nat) := [[w198,w45,w5,w3,w14,w85],[w297,w164,w0,w3,w14,w68],[w297,w5,w0,w67,w14,w68],[w297,w160,w5,w0,w14,w68],[w297,w5,w0,w3,w163,w68],[w297,w165,w5,w0,w3,w68],[w297,w5,w0,w3,w149,w68],[w297,w5,w0,w3,w583,w68],[w297,w335,w581,w3,w14,w68],[w584,w335,w0,w3,w14,w68],[w335,w0,w3,w14,w85,w68],[w297,w30,w581,w3,w14,w68],[w297,w585,w0,w3,w14,w68],[w297,w5,w586,w3,w14,w68],[w297,w5,w0,w3,w14,w153],[w297,w5,w0,w3,w14,w587],[w588,w5,w0,w152,w14,w68],[w297,w589,w0,w3,w14,w68],[w297,w5,w590,w3,w14,w68],[w591,w5,w0,w592,w14,w68],[w297,w582,w0,w3,w14,w68],[w297,w5,w217,w3,w14,w68],[w297,w5,w0,w155,w14,w68],[w297,w5,w0,w507,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_4 : LevelN true s14_T 5 s14_d_5_4 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 21 [17488244961314574008,5040287454566151107,2259626795]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_5 : List (List Nat) := [[w584,w5,w0,w3,w14,w156],[w584,w30,w0,w3,w14,w68],[w297,w158,w0,w3,w14,w68],[w297,w5,w310,w3,w14,w68],[w593,w5,w0,w3,w14,w85],[w30,w0,w3,w14,w85,w68],[w5,w0,w3,w14,w85,w176],[w297,w49,w30,w0,w3,w68],[w297,w30,w0,w3,w68,w176],[w297,w5,w0,w84,w14,w68],[w297,w168,w5,w0,w14,w68],[w297,w5,w0,w70,w14,w68],[w297,w83,w5,w0,w14,w68],[w297,w5,w0,w3,w66,w68],[w297,w120,w5,w0,w3,w68],[w297,w171,w5,w3,w14,w68],[w297,w46,w0,w3,w14,w68],[w297,w5,w200,w3,w14,w68],[w297,w574,w0,w3,w14,w68],[w5,w0,w3,w594,w14,w68],[w595,w5,w0,w3,w14,w68],[w297,w199,w0,w3,w14,w68],[w297,w278,w5,w3,w14,w68],[w297,w5,w0,w3,w349,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_5 : LevelN true s14_T 5 s14_d_5_5 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 22 [17487828284849452719,3134518187159695123,61021573304]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_6 : List (List Nat) := [[w297,w93,w5,w0,w3,w68],[w596,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w597,w68],[w297,w5,w72,w3,w14,w68],[w297,w58,w0,w3,w14,w68],[w297,w5,w146,w3,w14,w68],[w297,w5,w0,w500,w14,w68],[w297,w5,w0,w123,w14,w68],[w297,w195,w0,w3,w14,w68],[w297,w5,w276,w3,w14,w68],[w297,w5,w0,w182,w14,w68],[w297,w5,w0,w183,w14,w68],[w56,w598,w5,w3,w14,w68],[w56,w159,w5,w3,w68,w176],[w5,w0,w3,w599,w14,w68],[w600,w5,w0,w3,w14,w68],[w159,w5,w72,w3,w14,w68],[w159,w5,w0,w3,w357,w68],[w159,w58,w0,w3,w14,w68],[w159,w5,w0,w182,w14,w68],[w159,w5,w0,w183,w14,w68],[w164,w45,w0,w67,w14,w68],[w164,w160,w45,w0,w14,w68],[w164,w45,w6,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_6 : LevelN true s14_T 5 s14_d_5_6 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 32 [12735915127665485110,99593701847739216,4419514732986134]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_7 : List (List Nat) := [[w56,w164,w45,w3,w14,w68],[w45,w30,w0,w67,w14,w68],[w56,w45,w5,w67,w14,w68],[w160,w45,w30,w0,w14,w68],[w56,w160,w45,w5,w14,w68],[w45,w30,w0,w3,w163,w68],[w45,w63,w0,w3,w14,w68],[w56,w45,w5,w3,w163,w68],[w56,w165,w45,w5,w3,w68],[w56,w161,w45,w30,w3,w68],[w82,w161,w0,w3,w14,w68],[w161,w0,w162,w3,w14,w68],[w164,w0,w3,w14,w163,w68],[w56,w164,w161,w3,w14,w68],[w5,w0,w67,w14,w163,w68],[w165,w5,w0,w67,w14,w68],[w161,w30,w0,w67,w14,w68],[w56,w161,w5,w67,w14,w68],[w160,w5,w0,w14,w163,w68],[w160,w165,w5,w0,w14,w68],[w160,w161,w30,w0,w14,w68],[w56,w160,w161,w5,w14,w68],[w161,w30,w0,w3,w163,w68],[w161,w63,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_7 : LevelN true s14_T 5 s14_d_5_7 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 58 [10763357874120772107,13654870042891745455,12155028411755990544,6854056317070408378,12992744067054928118,9217468819025402622,17514485689878551295,17825039581943119733,125341102502148]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_8 : List (List Nat) := [[w56,w161,w5,w3,w163,w68],[w30,w0,w3,w14,w163,w68],[w63,w0,w3,w14,w163,w68],[w63,w0,w3,w14,w68],[w5,w220,w0,w3,w163,w68],[w56,w5,w0,w3,w163,w68],[w165,w161,w30,w0,w3,w68],[w56,w165,w161,w5,w3,w68],[w56,w165,w5,w3,w68],[w30,w63,w0,w3,w14,w68],[w161,w30,w15,w3,w14,w68],[w31,w161,w30,w3,w14,w68],[w161,w30,w6,w3,w14,w68],[w11,w161,w30,w3,w14,w68],[w161,w30,w220,w0,w3,w68],[w161,w30,w3,w14,w323,w68],[w56,w161,w30,w0,w3,w68],[w56,w161,w30,w3,w14,w68],[w56,w161,w30,w3,w68],[w161,w30,w0,w17,w3,w68],[w49,w161,w30,w0,w3,w68],[w161,w30,w0,w170,w3,w14],[w62,w161,w30,w0,w3,w14],[w161,w5,w3,w14,w601,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_8 : LevelN true s14_T 5 s14_d_5_8 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 63 [16767964774057637471,13213450221924168368,3175812409020494256,17494436959719722651,1272461697620295976,16105143980288351146,12669173650738704496,13627782088088611258,105385]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_9 : List (List Nat) := [[w161,w5,w3,w14,w105,w68],[w168,w161,w5,w0,w14,w68],[w161,w5,w169,w14,w68],[w56,w161,w335,w3,w14,w68],[w56,w161,w5,w170,w3,w14],[w62,w56,w161,w5,w3,w14],[w5,w0,w3,w602,w14,w68],[w171,w161,w5,w3,w14,w68],[w603,w5,w0,w3,w14,w68],[w161,w574,w0,w3,w14,w68],[w56,w45,w563,w3,w14,w68],[w45,w30,w0,w3,w149,w68],[w45,w172,w0,w3,w14,w68],[w56,w45,w5,w3,w149,w68],[w56,w45,w5,w3,w583,w68],[w559,w56,w45,w30,w3,w68],[w5,w220,w0,w3,w149,w68],[w56,w5,w0,w3,w149,w68],[w559,w5,w0,w84,w14,w68],[w559,w270,w5,w0,w3,w14],[w30,w0,w3,w14,w511,w68],[w30,w0,w3,w511,w68],[w604,w0,w3,w14,w511,w68],[w30,w0,w3,w14,w605,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_9 : LevelN true s14_T 5 s14_d_5_9 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 56 [4880278193286355188,3232524196557503246,7339972342302700764,12770446876934620059,4326564206251824064,16081200941515378476,11180850658928]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_10 : List (List Nat) := [[w31,w174,w30,w3,w14,w68],[w174,w30,w6,w3,w14,w68],[w56,w174,w30,w3,w14,w68],[w56,w174,w30,w3,w68],[w174,w30,w0,w17,w3,w68],[w49,w174,w30,w0,w3,w68],[w174,w5,w3,w14,w601,w68],[w56,w174,w335,w3,w14,w68],[w5,w0,w3,w173,w14,w68],[w171,w174,w5,w3,w14,w68],[w606,w5,w0,w3,w14,w68],[w174,w574,w0,w3,w14,w68],[w309,w0,w3,w14,w68,w607],[w30,w175,w0,w3,w14,w68],[w30,w309,w0,w3,w68,w176],[w45,w30,w167,w14,w68],[w129,w45,w30,w3,w14],[w45,w30,w15,w3,w68,w176],[w49,w31,w45,w30,w3,w68],[w31,w45,w30,w3,w68,w176],[w45,w30,w608,w3,w14,w68],[w56,w45,w30,w3,w18,w68],[w56,w16,w45,w30,w3,w68],[w177,w30,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_10 : LevelN true s14_T 5 s14_d_5_10 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 70 [10446397503741858042,580400787250924049,8133406839087888655,18066954293546448767,11569653252508027682,1920030843146924519,11607870917021843633,72545015892852]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_11 : List (List Nat) := [[w56,w45,w30,w3,w68,w607],[w257,w45,w30,w3,w14,w68],[w45,w30,w0,w178,w14,w68],[w45,w179,w30,w0,w14,w68],[w56,w255,w45,w30,w3,w68],[w45,w30,w6,w220,w3,w68],[w56,w45,w30,w6,w3,w68],[w45,w30,w609,w3,w14,w68],[w45,w30,w3,w14,w601,w68],[w222,w45,w30,w6,w14,w68],[w56,w7,w45,w30,w3,w68],[w45,w30,w3,w105,w68],[w11,w45,w30,w14,w68,w91],[w168,w45,w30,w0,w68],[w198,w45,w30,w220,w3,w68],[w45,w30,w169,w14,w68],[w45,w30,w3,w323,w68,w176],[w109,w45,w30,w3,w14],[w56,w45,w30,w94,w3,w68],[w198,w56,w45,w30,w3,w68],[w56,w45,w30,w3,w47,w68],[w56,w49,w45,w30,w3,w68],[w56,w45,w30,w3,w68,w176],[w56,w269,w45,w30,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_11 : LevelN true s14_T 5 s14_d_5_11 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 99 [17585214121618567393,16083745019614066996,6344995624603567232,8798057441021454091,826334620237631774,10444094611693467403,16690709287002509082,11913113452111696113,17346225641657250074,1290018178345754570,756850082860122609]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_12 : List (List Nat) := [[w98,w56,w45,w30,w3,w68],[w102,w56,w45,w30,w3,w68],[w380,w56,w45,w30,w3,w68],[w126,w56,w45,w30,w3,w68],[w56,w45,w30,w170,w3,w68],[w56,w45,w30,w3,w68,w91],[w62,w56,w45,w30,w3,w68],[w56,w222,w45,w30,w3,w68],[w45,w0,w221,w3,w14,w68],[w45,w30,w0,w70,w14,w68],[w83,w45,w30,w0,w14,w68],[w45,w30,w0,w3,w66,w68],[w45,w30,w494,w14,w68],[w131,w45,w30,w3,w68],[w45,w30,w610,w3,w14,w68],[w45,w30,w3,w14,w403,w68],[w198,w45,w30,w170,w3,w14],[w171,w45,w30,w3,w68],[w45,w30,w0,w17,w68,w91],[w45,w30,w200,w3,w14,w68],[w49,w222,w45,w30,w0,w68],[w45,w0,w3,w191,w14,w68],[w278,w45,w30,w3,w14,w68],[w45,w30,w0,w3,w349,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_12 : LevelN true s14_T 5 s14_d_5_12 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 100 [10804559880786772191,801112151949507167,804189342828605195,6123226081027376375,17639179691330621943,8579713607780342405,1662203270976875025,13198780299979331358,16116958858174757538,13219462691886002304,1177869802343920]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_13 : List (List Nat) := [[w192,w30,w0,w3,w14,w68],[w45,w30,w72,w3,w14,w68],[w181,w45,w30,w0,w3,w68],[w193,w30,w0,w3,w14,w68],[w45,w30,w611,w3,w14,w68],[w45,w30,w0,w3,w612,w68],[w45,w30,w231,w0,w3,w68],[w45,w30,w146,w3,w68],[w45,w30,w0,w123,w68],[w45,w30,w276,w3,w14,w68],[w45,w30,w0,w182,w14,w68],[w45,w30,w0,w183,w14,w68],[w45,w5,w377,w14,w68],[w45,w5,w6,w288,w14,w68],[w45,w5,w180,w14,w68],[w45,w195,w6,w3,w14,w68],[w181,w11,w45,w5,w14,w68],[w45,w5,w3,w14,w613,w68],[w614,w45,w5,w3,w14,w68],[w11,w45,w195,w3,w14,w68],[w360,w45,w0,w84,w14,w68],[w360,w168,w45,w0,w14,w68],[w56,w45,w5,w84,w14,w68],[w56,w168,w45,w5,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_13 : LevelN true s14_T 5 s14_d_5_13 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 68 [12629490075373460212,13191809735029247899,1691841498983370928,826141199022731441,1006875522886775265,13111024199341393064,13472333627248587492,3220151983616438]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_14 : List (List Nat) := [[w198,w45,w5,w84,w14,w68],[w198,w270,w45,w5,w3,w14],[w45,w5,w169,w127,w14,w68],[w269,w45,w5,w169,w14,w68],[w615,w45,w5,w3,w14,w68],[w45,w5,w3,w127,w323,w176],[w177,w5,w3,w14,w323,w68],[w45,w58,w3,w14,w323,w68],[w616,w5,w3,w14,w323,w68],[w45,w5,w3,w14,w420,w68],[w617,w5,w3,w14,w323,w68],[w45,w195,w3,w14,w323,w68],[w198,w45,w5,w3,w14,w432],[w56,w45,w5,w70,w14,w68],[w56,w83,w45,w5,w14,w68],[w56,w45,w5,w3,w66,w68],[w56,w120,w45,w5,w3,w68],[w56,w45,w5,w3,w403,w68],[w56,w45,w5,w3,w618,w68],[w98,w45,w335,w3,w14,w68],[w126,w45,w335,w3,w14,w68],[w56,w619,w5,w3,w14,w68],[w56,w45,w585,w3,w14,w68],[w98,w45,w5,w620,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_14 : LevelN true s14_T 5 s14_d_5_14 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 36 [13915494278300301147,12759247264117801245,853423743407431925,204694289953679]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_15 : List (List Nat) := [[w56,w621,w5,w3,w14,w68],[w56,w45,w589,w3,w14,w68],[w56,w622,w5,w3,w14,w68],[w56,w617,w5,w3,w14,w68],[w56,w45,w582,w3,w14,w68],[w56,w45,w5,w187,w14,w68],[w56,w45,w5,w188,w14,w68],[w56,w616,w5,w3,w14,w68],[w56,w45,w5,w114,w14,w68],[w56,w623,w45,w5,w14,w68],[w56,w177,w5,w3,w14,w68],[w56,w45,w158,w3,w14,w68],[w126,w45,w5,w3,w14,w432],[w56,w45,w46,w3,w14,w68],[w56,w45,w574,w3,w14,w68],[w45,w5,w3,w477,w14,w68],[w190,w45,w5,w3,w14,w68],[w56,w624,w5,w3,w14,w68],[w56,w199,w45,w3,w14,w68],[w56,w45,w5,w3,w349,w68],[w56,w93,w45,w5,w3,w68],[w52,w45,w5,w3,w14,w68],[w45,w5,w3,w14,w625,w68],[w56,w192,w5,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_15 : LevelN true s14_T 5 s14_d_5_15 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 46 [8817867349722178603,12757302537285735215,839816576589841072,12735158349683946169,3851868590853954]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_16 : List (List Nat) := [[w56,w193,w5,w3,w14,w68],[w56,w45,w58,w3,w14,w68],[w56,w45,w5,w500,w14,w68],[w56,w45,w5,w123,w14,w68],[w56,w45,w195,w3,w14,w68],[w56,w45,w5,w182,w14,w68],[w56,w45,w5,w183,w14,w68],[w164,w45,w0,w70,w14,w68],[w164,w83,w45,w0,w14,w68],[w45,w5,w0,w3,w127,w66],[w45,w172,w3,w14,w403,w68],[w45,w5,w197,w14,w403,w68],[w370,w45,w5,w14,w403,w68],[w45,w5,w3,w127,w14,w403],[w45,w5,w3,w14,w626,w68],[w198,w45,w46,w3,w14,w68],[w198,w45,w5,w170,w14,w47],[w198,w45,w5,w3,w14,w512],[w627,w45,w5,w3,w14,w68],[w198,w45,w5,w3,w288,w14],[w198,w199,w45,w3,w14],[w198,w93,w45,w5,w3,w14],[w45,w5,w3,w127,w628,w14],[w45,w5,w200,w17,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_16 : LevelN true s14_T 5 s14_d_5_16 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 50 [797332491690136817,12936211757602698682,6078620850646504178,5877501273397015543,1084119260427497653,70]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_17 : List (List Nat) := [[w629,w45,w5,w0,w14,w68],[w45,w5,w72,w17,w14,w68],[w73,w45,w5,w0,w14,w68],[w45,w5,w200,w170,w14,w68],[w199,w45,w0,w14,w47,w68],[w287,w45,w5,w0,w14,w68],[w630,w5,w0,w3,w14,w68],[w631,w45,w5,w3,w14,w68],[w632,w5,w0,w3,w14,w68],[w194,w45,w0,w3,w14,w68],[w633,w45,w5,w3,w14,w68],[w5,w0,w3,w14,w634,w68],[w635,w5,w0,w3,w14,w68],[w45,w196,w0,w3,w14,w68],[w636,w5,w0,w3,w14,w68],[w45,w5,w637,w3,w14,w68],[w5,w0,w3,w14,w638,w68],[w639,w5,w0,w3,w14,w68],[w132,w45,w5,w3,w14,w68],[w640,w5,w0,w3,w14,w68],[w45,w641,w0,w3,w14,w68],[w5,w0,w3,w14,w642,w68],[w643,w5,w0,w3,w14,w68],[w45,w644,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_17 : LevelN true s14_T 5 s14_d_5_17 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 34 [16930358450302419471,5961569960982392628,3154196727046142815,1467389278598155]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_18 : List (List Nat) := [[w45,w5,w645,w3,w14,w68],[w646,w5,w0,w3,w14,w68],[w647,w45,w5,w3,w14,w68],[w648,w5,w0,w3,w14,w68],[w45,w325,w0,w3,w14,w68],[w649,w5,w0,w3,w14,w68],[w542,w45,w5,w3,w14,w68],[w650,w5,w416,w3,w14,w68],[w45,w5,w531,w127,w14,w68],[w45,w5,w276,w3,w127,w14],[w391,w45,w5,w0,w3,w14],[w651,w45,w0,w3,w14,w68],[w651,w177,w0,w3,w14,w68],[w177,w5,w0,w112,w14,w68],[w501,w177,w5,w0,w14,w68],[w253,w45,w5,w276,w3,w14],[w652,w5,w0,w182,w14,w68],[w652,w5,w0,w183,w14,w68],[w617,w5,w0,w182,w14,w68],[w617,w5,w0,w183,w14,w68],[w653,w617,w5,w3,w14,w68],[w45,w195,w654,w3,w14,w68],[w45,w195,w276,w3,w14,w68],[w45,w195,w0,w182,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_18 : LevelN true s14_T 5 s14_d_5_18 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 17 [1020922021240025899,1099246435]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_19 : List (List Nat) := [[w45,w195,w0,w183,w14,w68],[w195,w373,w0,w3,w14,w68],[w45,w195,w655,w3,w14,w68],[w653,w45,w195,w3,w14,w68],[w45,w5,w276,w182,w14,w68],[w45,w5,w276,w183,w14,w68],[w58,w0,w3,w14,w656,w68],[w5,w276,w3,w14,w656,w68],[w158,w0,w3,w14,w656,w68],[w56,w657,w5,w3,w14,w68],[w5,w0,w658,w14,w68,w659],[w660,w360,w5,w0,w14,w68],[w51,w660,w5,w0,w22,w68],[w660,w657,w5,w0,w14,w68],[w661,w0,w22,w3,w14,w68],[w58,w0,w22,w3,w14,w68],[w56,w5,w206,w69,w14,w68],[w56,w205,w5,w206,w14,w68],[w56,w5,w206,w3,w203,w68],[w56,w204,w5,w206,w3,w68],[w56,w204,w5,w3,w68],[w5,w0,w69,w14,w203,w68],[w204,w5,w0,w69,w14,w68],[w253,w5,w0,w206,w69,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_19 : LevelN true s14_T 5 s14_d_5_19 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 40 [8194118618259127033,3527091585142524945,1953423835172310516,1088493469972689599,18353373828662115317,37931]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_20 : List (List Nat) := [[w205,w5,w0,w14,w203,w68],[w205,w204,w5,w0,w14,w68],[w253,w205,w5,w0,w206,w14],[w63,w0,w206,w3,w14,w68],[w63,w0,w3,w14,w203,w68],[w5,w0,w3,w127,w203],[w207,w23,w6,w3,w14,w68],[w56,w662,w5,w3,w14,w68],[w56,w663,w5,w3,w14,w68],[w56,w664,w5,w3,w14,w68],[w56,w23,w158,w3,w14,w68],[w56,w5,w665,w3,w14,w68],[w56,w23,w58,w3,w14,w68],[w56,w666,w5,w3,w14,w68],[w198,w207,w23,w3,w14],[w207,w313,w0,w3,w14,w68],[w207,w23,w416,w3,w14,w68],[w177,w0,w665,w3,w14,w68],[w5,w0,w665,w667,w14,w68],[w668,w5,w0,w665,w14,w68],[w5,w0,w3,w14,w669,w68],[w56,w670,w5,w3,w14,w68],[w671,w25,w5,w3,w14,w68],[w672,w5,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_20 : LevelN true s14_T 5 s14_d_5_20 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 44 [5276545239069663455,13159763559776837547,16107702378387082738,13018233034255497120,5021842410178710338,874389174980707]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_21 : List (List Nat) := [[w56,w5,w673,w3,w14,w68],[w5,w673,w0,w84,w14,w68],[w674,w5,w0,w3,w14,w68],[w675,w5,w94,w3,w14,w68],[w5,w0,w676,w3,w14,w68],[w27,w5,w72,w0,w14,w68],[w27,w5,w72,w14,w68],[w181,w27,w5,w0,w14,w68],[w27,w677,w5,w0,w14,w68],[w677,w5,w0,w14,w68],[w27,w5,w0,w14,w357,w68],[w678,w5,w0,w14,w68],[w679,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w432,w680],[w681,w5,w0,w3,w14,w68],[w56,w5,w682,w3,w14,w68],[w5,w682,w0,w70,w14,w68],[w5,w0,w3,w14,w210,w68],[w5,w682,w0,w3,w127,w14],[w683,w5,w0,w3,w127,w14],[w684,w5,w0,w3,w127,w14],[w5,w685,w0,w3,w14,w68],[w684,w5,w0,w182,w14,w68],[w56,w7,w686,w5,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_21 : LevelN true s14_T 5 s14_d_5_21 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 37 [4928642523856577579,3499420448138310112,17706480221018011145,244237]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_22 : List (List Nat) := [[w686,w5,w200,w0,w14,w68],[w671,w7,w24,w5,w14,w68],[w56,w5,w687,w3,w14,w68],[w313,w24,w0,w3,w14,w68],[w415,w24,w5,w0,w14,w68],[w24,w5,w220,w72,w14,w68],[w56,w24,w5,w200,w14,w68],[w56,w5,w688,w3,w14,w68],[w56,w120,w24,w5,w3,w68],[w52,w24,w5,w0,w14,w68],[w56,w24,w5,w72,w14,w68],[w689,w5,w0,w3,w14,w68],[w5,w0,w688,w3,w127,w14],[w24,w63,w0,w3,w14,w68],[w24,w5,w0,w3,w127,w66],[w690,w24,w5,w0,w14,w68],[w24,w5,w200,w94,w14,w68],[w24,w5,w538,w72,w14,w68],[w52,w24,w5,w72,w14,w68],[w181,w691,w5,w0,w14,w68],[w24,w5,w539,w0,w14,w68],[w692,w5,w0,w14,w357,w68],[w5,w693,w0,w3,w14,w68],[w694,w5,w0,w3,w127,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_22 : LevelN true s14_T 5 s14_d_5_22 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 30 [6576866602447648320,13024146632174745152,6468613]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_23 : List (List Nat) := [[w695,w5,w0,w3,w14,w68],[w253,w5,w696,w94,w3,w14],[w58,w696,w0,w3,w14,w68],[w5,w696,w231,w3,w14,w68],[w5,w696,w146,w3,w14,w68],[w56,w5,w697,w3,w14,w68],[w698,w5,w0,w3,w14,w68],[w58,w0,w3,w14,w48,w68],[w5,w0,w3,w14,w699,w176],[w5,w146,w3,w14,w48,w68],[w212,w5,w94,w3,w14,w68],[w198,w212,w5,w3,w14,w68],[w700,w212,w5,w3,w14,w68],[w701,w212,w5,w3,w14,w68],[w212,w5,w3,w14,w68,w176],[w269,w212,w5,w3,w14,w68],[w5,w0,w3,w702,w14,w68],[w58,w0,w3,w29,w14,w68],[w56,w5,w94,w3,w14,w703],[w56,w5,w704,w3,w14,w68],[w5,w0,w3,w14,w705,w68],[w5,w706,w0,w3,w14,w68],[w707,w5,w0,w3,w14,w68],[w56,w708,w5,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_23 : LevelN true s14_T 5 s14_d_5_23 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 35 [17831004536101562694,11181158587091114509,10538961948751797093,7517483]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_24 : List (List Nat) := [[w5,w0,w3,w709,w14,w68],[w5,w220,w0,w3,w710,w68],[w56,w5,w94,w3,w711,w14],[w56,w5,w0,w3,w710,w68],[w196,w0,w3,w14,w710,w68],[w5,w712,w0,w3,w14,w68],[w207,w4,w6,w0,w14,w68],[w56,w4,w5,w50,w14,w68],[w56,w4,w120,w5,w3,w68],[w62,w56,w4,w5,w94,w14],[w56,w4,w5,w279,w14,w68],[w4,w63,w0,w3,w14,w68],[w4,w5,w0,w528,w14,w68],[w198,w207,w4,w0,w3,w14],[w207,w49,w4,w0,w14,w68],[w4,w5,w645,w0,w14,w68],[w207,w713,w0,w3,w14,w68],[w207,w4,w0,w714,w14,w68],[w207,w4,w0,w3,w14,w176],[w391,w4,w5,w0,w3,w14],[w5,w715,w146,w3,w14,w68],[w51,w56,w30,w581,w3,w68],[w30,w214,w0,w3,w14,w68],[w215,w30,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_24 : LevelN true s14_T 5 s14_d_5_24 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 23 [11190094198169358454,17739444921725204788,91]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_25 : List (List Nat) := [[w56,w30,w581,w3,w68],[w49,w30,w581,w0,w3,w68],[w30,w581,w0,w3,w68,w176],[w51,w30,w0,w3,w14,w716],[w51,w30,w0,w3,w14,w717],[w51,w49,w30,w0,w718,w68],[w51,w30,w0,w216,w14,w68],[w51,w30,w0,w321,w14,w68],[w218,w30,w0,w3,w14,w71],[w30,w217,w0,w3,w14,w68],[w218,w30,w0,w216,w14,w68],[w218,w30,w0,w321,w14,w68],[w218,w30,w220,w0,w3,w68],[w218,w56,w30,w0,w3,w68],[w218,w30,w0,w17,w3,w68],[w218,w49,w30,w0,w3,w68],[w51,w30,w0,w3,w71,w176],[w30,w0,w3,w14,w71,w607],[w255,w30,w0,w3,w14,w71],[w30,w220,w0,w3,w71,w68],[w56,w30,w0,w3,w71,w68],[w219,w30,w0,w3,w14,w68],[w30,w94,w0,w3,w14,w71],[w198,w30,w0,w3,w14,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_25 : LevelN true s14_T 5 s14_d_5_25 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 31 [4422362461403230122,10516140394331231729,8931038276322718783,11172858653091783418,7534783]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_26 : List (List Nat) := [[w30,w0,w17,w3,w71,w68],[w49,w30,w0,w3,w71,w68],[w30,w0,w3,w14,w71,w91],[w222,w30,w0,w3,w14,w71],[w30,w0,w3,w14,w71,w176],[w269,w30,w0,w3,w14,w71],[w51,w30,w0,w178,w14,w68],[w51,w179,w30,w0,w14,w68],[w51,w30,w0,w3,w392,w68],[w51,w56,w7,w30,w3,w68],[w51,w168,w30,w0,w68],[w51,w56,w30,w94,w3,w68],[w51,w0,w221,w3,w14,w68],[w51,w30,w0,w70,w14,w68],[w51,w83,w30,w0,w14,w68],[w51,w30,w0,w3,w66,w68],[w719,w30,w0,w3,w14,w68],[w720,w30,w0,w3,w14,w68],[w51,w171,w30,w3,w68],[w51,w30,w0,w17,w68,w91],[w51,w30,w50,w0,w3,w68],[w51,w49,w222,w30,w0,w68],[w51,w0,w3,w191,w14,w68],[w51,w30,w0,w3,w349,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_26 : LevelN true s14_T 5 s14_d_5_26 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 48 [18280356201816332335,16139509068562688781,8351352134875282864,17739516174947519246,13380439872820588914,802400169620979552,18208299047094023947,41374282705088344]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_27 : List (List Nat) := [[w721,w30,w0,w3,w14,w68],[w30,w0,w3,w14,w722,w68],[w51,w30,w72,w3,w14,w68],[w51,w181,w30,w0,w3,w68],[w723,w30,w0,w3,w14,w68],[w724,w30,w0,w3,w14,w68],[w51,w30,w0,w3,w612,w68],[w51,w30,w231,w0,w3,w68],[w51,w30,w146,w3,w68],[w51,w30,w0,w123,w68],[w51,w30,w0,w182,w14,w68],[w51,w30,w0,w183,w14,w68],[w223,w30,w0,w3,w14,w68],[w30,w0,w224,w3,w14,w68],[w360,w0,w3,w14,w68,w607],[w56,w360,w30,w3,w68],[w49,w360,w30,w0,w3,w68],[w360,w30,w0,w3,w68,w176],[w5,w0,w75,w14,w68,w607],[w30,w80,w0,w75,w14,w68],[w56,w30,w5,w75,w68],[w30,w5,w0,w75,w68,w176],[w255,w562,w5,w0,w14,w68],[w562,w30,w80,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_27 : LevelN true s14_T 5 s14_d_5_27 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 58 [13812785630468431718,1948670002895878706,5719865607752190737,11743877883299557944,8939074955456063119,17964837039497747211,13867599157256052486,6]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_28 : List (List Nat) := [[w227,w30,w80,w0,w3,w14],[w56,w227,w30,w5,w3,w68],[w725,w5,w3,w14,w68],[w5,w0,w726,w3,w14,w68],[w553,w5,w0,w178,w14,w68],[w553,w179,w5,w0,w14,w68],[w56,w553,w30,w80,w3,w68],[w553,w30,w80,w0,w3,w176],[w567,w30,w5,w0,w3,w68],[w228,w30,w5,w0,w3,w68],[w5,w250,w15,w3,w14,w68],[w230,w5,w0,w14,w68,w607],[w5,w0,w727,w3,w14,w607],[w30,w80,w220,w15,w3,w68],[w30,w80,w94,w15,w3,w14],[w30,w80,w0,w167,w14,w68],[w230,w30,w80,w0,w14,w68],[w30,w80,w0,w727,w3,w14],[w30,w80,w0,w15,w3,w176],[w229,w30,w5,w3,w68],[w30,w5,w15,w70,w14,w68],[w30,w5,w94,w167,w14,w68],[w230,w30,w5,w0,w68,w176],[w30,w5,w0,w727,w3,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_28 : LevelN true s14_T 5 s14_d_5_28 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 66 [841062598604230129,11741644315828827659,17782393720592529743,10097153656314641421,202029622794182539,13456628610782589071,13456593766066617016,13898004755339938586,10304429529316462508,18062795423962893808,2594]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_29 : List (List Nat) := [[w5,w0,w727,w221,w3,w14],[w30,w175,w0,w727,w3,w14],[w30,w5,w0,w727,w3,w66],[w30,w5,w231,w15,w3,w68],[w232,w30,w0,w3,w14,w68],[w56,w36,w30,w3,w68],[w36,w30,w0,w3,w68,w176],[w31,w5,w233,w3,w14,w68],[w30,w80,w0,w233,w3,w14],[w56,w30,w5,w233,w3,w68],[w728,w31,w5,w3,w68,w176],[w56,w728,w5,w3,w68,w607],[w56,w728,w30,w80,w3,w68],[w728,w30,w80,w0,w3,w176],[w30,w5,w0,w234,w3,w68],[w729,w30,w80,w0,w3,w14],[w31,w5,w608,w3,w14,w68],[w31,w730,w5,w3,w14,w68],[w31,w58,w0,w3,w14,w68],[w31,w5,w250,w3,w14,w68],[w31,w257,w5,w3,w14,w68],[w31,w5,w0,w178,w14,w68],[w31,w179,w5,w0,w14,w68],[w31,w30,w80,w220,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_29 : LevelN true s14_T 5 s14_d_5_29 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 42 [14681641530938067851,4682238998087266838,16102886212117782299,8718055045024773072,16081031616858935519,17488235684227937488,11072]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_30 : List (List Nat) := [[w31,w30,w80,w94,w3,w14],[w31,w30,w80,w0,w3,w176],[w31,w30,w5,w70,w14,w68],[w31,w30,w5,w50,w3,w68],[w31,w30,w5,w231,w3,w68],[w31,w5,w0,w731,w14,w68],[w31,w5,w732,w0,w14,w68],[w31,w5,w0,w3,w66,w68],[w31,w158,w0,w3,w14,w68],[w62,w31,w5,w44,w14,w68],[w31,w5,w3,w55,w14,w68],[w31,w5,w3,w55,w14],[w31,w5,w3,w267,w14,w68],[w7,w31,w5,w170,w14,w68],[w31,w5,w84,w14,w68],[w270,w31,w5,w3,w14,w68],[w31,w5,w275,w3,w14,w68],[w39,w31,w5,w3,w68,w176],[w31,w5,w0,w70,w14,w68],[w83,w31,w5,w0,w14,w68],[w31,w5,w94,w70,w14,w68],[w31,w5,w70,w14,w68],[w83,w31,w5,w94,w14,w68],[w31,w5,w94,w3,w66,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_30 : LevelN true s14_T 5 s14_d_5_30 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 45 [16069112150960978988,17586412568805606864,5767704511071182656,1004497020433416437,1963837996287331213,1099154084090154480,16122057565738693700,113104]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_31 : List (List Nat) := [[w120,w31,w5,w94,w3,w68],[w120,w31,w5,w3,w68],[w31,w5,w94,w170,w3,w14],[w62,w31,w5,w94,w3,w14],[w31,w563,w0,w3,w14,w68],[w31,w5,w200,w3,w14,w68],[w31,w5,w50,w3,w14,w68],[w733,w5,w0,w3,w14,w68],[w278,w31,w5,w3,w14,w68],[w31,w5,w0,w3,w349,w68],[w734,w5,w0,w3,w14,w68],[w31,w5,w72,w3,w14,w68],[w31,w5,w279,w3,w14,w68],[w31,w5,w231,w3,w14,w68],[w31,w5,w276,w3,w14,w68],[w31,w5,w0,w182,w14,w68],[w31,w5,w0,w183,w14,w68],[w735,w30,w0,w3,w14,w68],[w40,w30,w0,w14,w68,w91],[w30,w80,w236,w3,w14,w68],[w30,w5,w236,w14,w68,w91],[w736,w255,w5,w3,w14,w68],[w736,w30,w80,w3,w14,w68],[w737,w30,w80,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_31 : LevelN true s14_T 5 s14_d_5_31 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 43 [11536845369236967647,1108777328953061387,2500640371328878180,1004421975464977655,519057436590260205,464748]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_32 : List (List Nat) := [[w738,w5,w0,w14,w68],[w5,w0,w3,w739,w14,w68],[w740,w30,w5,w0,w14,w68],[w235,w26,w5,w0,w14,w68],[w26,w30,w5,w72,w14,w68],[w181,w26,w30,w5,w0,w68],[w5,w0,w3,w741,w14,w607],[w5,w491,w3,w18,w14,w68],[w5,w0,w3,w742,w14,w68],[w30,w80,w0,w17,w18,w68],[w30,w80,w0,w170,w18,w14],[w30,w80,w0,w3,w741,w14],[w30,w80,w0,w3,w18,w176],[w56,w30,w5,w608,w3,w68],[w237,w30,w5,w0,w68],[w238,w30,w5,w0,w14,w68],[w30,w5,w0,w3,w741,w176],[w30,w5,w146,w3,w18,w68],[w30,w5,w0,w3,w743,w68],[w239,w30,w0,w3,w14,w68],[w240,w30,w0,w3,w14,w68],[w49,w42,w30,w0,w68],[w62,w42,w30,w0,w14,w68],[w42,w30,w0,w3,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_32 : LevelN true s14_T 5 s14_d_5_32 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 44 [6614655696792248166,16082790762805997403,1042802245633626336,17802181731742233009,4471496891349147149,16203868960407122359,3699]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_33 : List (List Nat) := [[w16,w5,w0,w241,w14,w68],[w30,w80,w0,w3,w241,w14],[w49,w30,w5,w0,w241,w68],[w49,w28,w30,w80,w0,w68],[w62,w28,w30,w80,w0,w14],[w28,w30,w80,w0,w3,w176],[w30,w5,w0,w3,w242,w68],[w56,w730,w30,w5,w3,w68],[w207,w49,w30,w0,w3,w68],[w207,w30,w0,w3,w176],[w243,w5,w0,w3,w14],[w30,w5,w744,w0,w3,w68],[w246,w30,w5,w0,w3],[w248,w5,w0,w3,w66],[w5,w744,w0,w3,w14,w68],[w246,w5,w0,w3,w14],[w30,w80,w220,w0,w3,w607],[w56,w30,w80,w0,w3,w607],[w30,w80,w250,w0,w3,w14],[w30,w58,w220,w0,w3,w68],[w56,w30,w58,w0,w3,w68],[w56,w30,w5,w250,w3,w68],[w58,w220,w0,w3,w14,w68],[w56,w58,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_33 : LevelN true s14_T 5 s14_d_5_33 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 70 [18108900142794915004,16124288884507992004,1005067281446171104,1202772378448374622,10236103051785461983,9298545349970826993,4521574430054253887,2237709507199230175,1603188516719782929,17743973567522900844,145787904]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_34 : List (List Nat) := [[w5,w0,w84,w14,w68,w607],[w5,w250,w3,w14,w323,w68],[w274,w5,w0,w14,w68,w607],[w5,w0,w3,w14,w122,w607],[w56,w39,w5,w3,w68,w607],[w56,w5,w250,w3,w14,w68],[w5,w0,w745,w3,w14,w68],[w5,w250,w0,w746,w14,w68],[w251,w5,w0,w3,w14],[w255,w243,w5,w0,w3,w14],[w464,w255,w5,w0,w178,w14],[w464,w255,w179,w5,w0,w14],[w5,w94,w747,w0,w3,w14],[w464,w5,w94,w0,w70,w14],[w269,w251,w5,w0,w3,w14],[w464,w269,w5,w0,w182,w14],[w218,w30,w0,w178,w14,w68],[w218,w179,w30,w0,w14,w68],[w253,w218,w255,w30,w0,w3],[w256,w30,w0,w3,w14,w68],[w257,w30,w80,w0,w3,w14],[w56,w257,w30,w5,w3,w68],[w255,w30,w80,w0,w178,w14],[w253,w255,w30,w5,w0,w178]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_34 : LevelN true s14_T 5 s14_d_5_34 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 46 [3909890530024227980,1328367336381418995,1134788380969988319,17352092142901186495,14925156875428138765,8930883376654638865,50682978236]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_35 : List (List Nat) := [[w30,w80,w0,w178,w14,w68],[w30,w5,w220,w0,w178,w68],[w56,w30,w5,w0,w178,w68],[w255,w179,w30,w80,w0,w14],[w253,w255,w179,w30,w5,w0],[w179,w30,w80,w0,w14,w68],[w179,w30,w80,w0,w14],[w179,w30,w5,w220,w0,w68],[w56,w179,w30,w5,w0,w68],[w255,w30,w80,w220,w0,w3],[w56,w255,w30,w80,w0,w3],[w255,w30,w80,w0,w17,w3],[w49,w255,w30,w80,w0,w3],[w30,w5,w0,w259,w3,w68],[w168,w255,w30,w5,w0,w68],[w30,w5,w0,w3,w260,w68],[w171,w255,w30,w5,w3,w68],[w255,w246,w30,w5,w0,w3],[w56,w257,w5,w3,w14,w68],[w253,w255,w5,w0,w178,w14],[w253,w255,w179,w5,w0,w14],[w168,w255,w5,w0,w14,w68],[w171,w255,w5,w3,w14,w68],[w255,w246,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_35 : LevelN true s14_T 5 s14_d_5_35 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 69 [8706390324067744908,8614696693587177695,2161711189104359168,16089125061690103552,2161711186999898113,2157226282005164320,134874279251408688,134959689858408305,8074806931268432562,18226313566195286495,8078883794472136461,17726695294516068831,94237]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_36 : List (List Nat) := [[w30,w80,w0,w216,w14,w68],[w30,w80,w0,w321,w14,w68],[w63,w80,w0,w3,w14,w68],[w82,w80,w0,w3,w14,w68],[w30,w80,w0,w67,w14,w68],[w160,w30,w80,w0,w14,w68],[w30,w80,w0,w3,w163,w68],[w165,w30,w80,w0,w3,w68],[w56,w161,w30,w80,w3,w68],[w604,w80,w0,w3,w14,w68],[w748,w80,w0,w3,w14,w68],[w30,w80,w0,w3,w749,w68],[w30,w80,w0,w750,w3,w68],[w56,w751,w30,w80,w3,w68],[w30,w0,w752,w3,w14,w68],[w30,w0,w3,w14,w753,w68],[w262,w30,w220,w0,w3,w68],[w56,w262,w30,w0,w3,w68],[w262,w30,w0,w17,w3,w68],[w49,w262,w30,w0,w3,w68],[w262,w30,w0,w170,w3,w14],[w196,w80,w0,w3,w14,w68],[w754,w80,w0,w3,w14,w68],[w30,w80,w0,w3,w755,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_36 : LevelN true s14_T 5 s14_d_5_36 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 37 [16135039508563410060,17496288921121634817,1351855142997762077,17932209874311774687,406996484330509]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_37 : List (List Nat) := [[w756,w30,w80,w0,w3,w68],[w30,w80,w0,w3,w757,w68],[w30,w80,w0,w3,w758,w68],[w49,w759,w30,w80,w0,w68],[w30,w220,w0,w3,w760,w68],[w56,w30,w0,w3,w760,w68],[w30,w264,w0,w3,w14,w68],[w30,w80,w6,w94,w3,w14],[w79,w30,w0,w3,w14,w68],[w56,w30,w80,w3,w44,w68],[w49,w30,w80,w0,w44,w68],[w62,w30,w80,w0,w44,w14],[w30,w80,w0,w3,w33,w68],[w761,w30,w80,w0,w3,w68],[w30,w80,w0,w3,w55,w14],[w30,w80,w0,w3,w44,w176],[w30,w80,w0,w3,w392,w68],[w30,w80,w0,w3,w394,w68],[w30,w80,w0,w3,w267,w14],[w56,w7,w30,w80,w3,w68],[w7,w30,w80,w0,w17,w68],[w7,w30,w80,w0,w170,w14],[w7,w30,w80,w0,w3,w176],[w762,w30,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_37 : LevelN true s14_T 5 s14_d_5_37 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 62 [8182223435500295953,10131863173578228191,17816019092093859647,17821058134590828829,9869481481902088148,1734413077160595935,1287854799728008961,2179987495824996089,12762628829039681303,1287903397986243039,4674486900841778679,28798]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_38 : List (List Nat) := [[w30,w80,w0,w3,w105,w68],[w30,w80,w0,w35,w3,w68],[w30,w80,w0,w763,w3,w14],[w11,w30,w80,w94,w3,w14],[w30,w80,w0,w84,w14,w68],[w168,w30,w80,w0,w14,w68],[w270,w30,w80,w0,w3,w14],[w56,w30,w80,w220,w3,w68],[w30,w80,w220,w0,w3,w176],[w269,w30,w80,w220,w0,w3],[w30,w220,w0,w764,w3,w68],[w223,w30,w220,w0,w3,w68],[w30,w80,w220,w0,w84,w68],[w168,w30,w80,w220,w0,w68],[w168,w30,w80,w0,w68],[w30,w80,w220,w0,w3,w272],[w270,w30,w80,w220,w0,w3],[w30,w80,w220,w94,w0,w3],[w198,w30,w80,w220,w0,w3],[w30,w80,w220,w0,w170,w3],[w62,w30,w80,w220,w0,w3],[w30,w80,w94,w3,w14,w323],[w30,w80,w0,w169,w14,w68],[w274,w30,w80,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_38 : LevelN true s14_T 5 s14_d_5_38 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 75 [14371391160367126768,17374316482826198902,17370979658494840607,17435070166931746652,2440742219458666348,5113821012899635953,14492421386824763087,8624426214035037686,10330397092630416015,13328052726564596761,17388119737591056151,31936244838]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_39 : List (List Nat) := [[w30,w80,w0,w3,w323,w176],[w30,w80,w0,w3,w14,w122],[w380,w30,w80,w0,w3,w14],[w56,w39,w30,w80,w3,w68],[w56,w30,w80,w94,w3,w14],[w56,w30,w80,w0,w3,w176],[w56,w269,w30,w80,w0,w3],[w584,w56,w30,w0,w3,w68],[w765,w56,w30,w0,w3,w68],[w380,w56,w30,w80,w0,w3],[w126,w56,w30,w80,w0,w3],[w56,w30,w80,w94,w0,w3],[w56,w30,w80,w94,w3,w68],[w56,w30,w80,w94,w3],[w198,w56,w30,w80,w0,w3],[w56,w766,w30,w80,w3,w68],[w56,w30,w80,w0,w170,w3],[w62,w56,w30,w80,w0,w3],[w30,w80,w0,w275,w3,w14],[w39,w30,w80,w0,w3,w176],[w80,w0,w221,w3,w14,w68],[w30,w80,w0,w70,w14,w68],[w83,w30,w80,w0,w14,w68],[w30,w80,w0,w3,w66,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_39 : LevelN true s14_T 5 s14_d_5_39 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 75 [12361002977399149103,17413370748138600363,16087975769228505572,18397060381120786737,1281540059638652812,13380724091794932431,3179136403018587385,10314641395258933953,15129793598738996735,225706748486554079,77422321455775119]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_40 : List (List Nat) := [[w120,w30,w80,w0,w3,w68],[w30,w80,w0,w221,w3,w14],[w80,w94,w0,w221,w3,w14],[w82,w80,w94,w0,w3,w14],[w30,w80,w94,w0,w70,w14],[w83,w30,w80,w94,w0,w14],[w83,w30,w80,w0,w14],[w30,w80,w94,w0,w3,w66],[w30,w80,w0,w3,w14,w66],[w30,w80,w0,w3,w66],[w120,w30,w80,w94,w0,w3],[w30,w80,w94,w0,w17,w3],[w49,w30,w80,w94,w0,w3],[w30,w610,w80,w0,w3,w14],[w30,w80,w0,w3,w14,w403],[w80,w767,w0,w3,w14,w68],[w30,w80,w0,w3,w768,w68],[w30,w80,w769,w0,w3,w68],[w30,w80,w3,w303,w14,w68],[w171,w30,w80,w3,w14,w68],[w770,w30,w80,w0,w3,w14],[w269,w30,w80,w0,w17,w3],[w171,w30,w80,w0,w3,w68],[w171,w30,w80,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_40 : LevelN true s14_T 5 s14_d_5_40 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 86 [17845215141826310369,2160266613057647389,1094646769985163028,12465737127911446259,17373531819679663041,1449580373822485533,13230302177877311967,17324352714663465337,8187387400308092065,14969998123896029663,11825882257867732683,16663351567061052524,1]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_41 : List (List Nat) := [[w30,w80,w0,w170,w14,w47],[w30,w80,w0,w3,w47,w176],[w30,w80,w0,w3,w14,w512],[w49,w41,w30,w80,w0,w68],[w49,w269,w30,w80,w0,w3],[w30,w80,w50,w0,w3,w68],[w30,w80,w0,w3,w288,w14],[w62,w41,w30,w80,w0,w14],[w41,w30,w80,w0,w3,w176],[w80,w0,w3,w191,w14,w68],[w30,w80,w0,w3,w349,w68],[w93,w30,w80,w0,w3,w68],[w30,w80,w0,w3,w191,w14],[w278,w30,w80,w0,w3,w14],[w30,w80,w0,w3,w14,w349],[w30,w80,w0,w3,w349],[w30,w771,w80,w0,w3,w14],[w30,w80,w279,w0,w3,w14],[w30,w80,w0,w3,w14,w357],[w30,w80,w231,w0,w3,w14],[w30,w80,w231,w0,w3],[w30,w80,w0,w182,w14,w68],[w30,w80,w0,w183,w14,w68],[w30,w80,w276,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_41 : LevelN true s14_T 5 s14_d_5_41 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 69 [18108823474867019255,17421082205663380509,17829998802882769949,4746531286239130397,4674585879198768637,16499701494637075966,8350057498761182379,13865576615219428815,65751535627]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_42 : List (List Nat) := [[w269,w30,w80,w0,w182,w14],[w269,w30,w80,w0,w183,w14],[w30,w80,w0,w183,w14],[w772,w30,w6,w3,w14,w68],[w30,w5,w0,w180,w14,w68],[w62,w773,w5,w0,w14,w68],[w56,w32,w30,w3,w68],[w49,w32,w30,w0,w68],[w62,w32,w30,w0,w14,w68],[w32,w30,w0,w3,w68,w176],[w62,w56,w30,w5,w44,w68],[w56,w30,w5,w3,w55,w68],[w56,w30,w5,w3,w55],[w30,w5,w0,w265,w68],[w49,w30,w5,w0,w55,w68],[w49,w30,w5,w0,w55],[w30,w5,w0,w81,w14,w68],[w62,w30,w5,w0,w33,w68],[w62,w30,w5,w0,w55,w14],[w5,w0,w3,w290,w14,w68],[w30,w5,w0,w3,w97,w68],[w30,w5,w0,w3,w55,w176],[w5,w0,w3,w55,w290,w14],[w79,w30,w0,w3,w55,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_42 : LevelN true s14_T 5 s14_d_5_42 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 133 [15625080615485556668,13602075361448959480,824363942315298288,9137523202715186167,13176775490304796507,17844229212145152176,12849296613914365948,67571191759467505,850067214620053983,16071998097910184462,13189676744196465745,1074968832031813856,14725463931956886863,13173238596030631435,16091911694256566752,16934862885731759889,10098510692844637684,10154389484408271541,10323690675033559519,8048221691384]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_43 : List (List Nat) := [[w30,w5,w0,w3,w55,w97],[w30,w5,w0,w3,w266,w68],[w5,w0,w3,w774,w14,w68],[w56,w30,w5,w3,w267,w68],[w30,w5,w0,w3,w268,w68],[w297,w56,w7,w30,w3,w68],[w56,w7,w30,w5,w170,w68],[w7,w30,w5,w146,w3,w68],[w5,w775,w94,w3,w14,w68],[w291,w5,w0,w14,w68,w91],[w34,w30,w0,w14,w68,w91],[w30,w5,w94,w3,w105,w68],[w30,w5,w0,w35,w68,w91],[w11,w235,w5,w0,w14,w68],[w11,w30,w5,w72,w14,w68],[w181,w11,w30,w5,w0,w68],[w56,w30,w5,w84,w68],[w30,w5,w0,w84,w68,w176],[w269,w168,w30,w5,w0,w68],[w56,w270,w30,w5,w3,w68],[w30,w5,w0,w271,w3,w68],[w30,w5,w220,w0,w182,w68],[w30,w5,w220,w0,w183,w68],[w30,w220,w0,w224,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_43 : LevelN true s14_T 5 s14_d_5_43 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 62 [17491623014930370783,18226267034202791740,11236679047294607115,10304341041481273823,17554795983548784113,3024538645208887451,12732151941694878623,18253616991392678320,1305473380486437873,17614459809965079087,2160154382453045561,507877]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_44 : List (List Nat) := [[w360,w168,w30,w0,w3,w68],[w360,w168,w30,w0,w68],[w360,w30,w0,w3,w68,w272],[w168,w30,w5,w0,w84,w68],[w30,w5,w0,w84,w68,w272],[w51,w168,w5,w220,w0,w68],[w360,w168,w30,w5,w0,w68],[w168,w225,w30,w220,w0,w68],[w168,w270,w30,w5,w0,w68],[w168,w30,w5,w94,w0,w68],[w30,w661,w220,w0,w3,w68],[w5,w220,w0,w221,w3,w68],[w30,w5,w220,w0,w70,w68],[w83,w30,w5,w220,w0,w68],[w30,w563,w220,w0,w3,w68],[w5,w220,w0,w3,w191,w68],[w30,w5,w0,w3,w273,w68],[w30,w776,w220,w0,w3,w68],[w415,w30,w5,w0,w3,w68],[w30,w5,w220,w72,w3,w68],[w30,w300,w220,w0,w3,w68],[w30,w5,w70,w14,w323,w68],[w30,w5,w94,w169,w14,w68],[w274,w30,w5,w0,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_44 : LevelN true s14_T 5 s14_d_5_44 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 49 [2010045754563562359,16137837787977546267,8254955977433739361,7052356591796624015,5150868316140008561,792902498793682843,47128684568450288]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_45 : List (List Nat) := [[w30,w5,w0,w3,w122,w176],[w5,w0,w3,w14,w122,w777],[w30,w175,w0,w3,w14,w122],[w30,w5,w0,w3,w122,w66],[w56,w30,w5,w275,w3,w68],[w56,w30,w5,w70,w14,w68],[w56,w30,w5,w200,w3,w68],[w56,w30,w5,w50,w3,w68],[w56,w30,w5,w231,w3,w68],[w56,w30,w5,w276,w3,w68],[w56,w30,w5,w0,w182,w68],[w56,w30,w5,w0,w183,w68],[w297,w56,w30,w581,w3,w68],[w56,w30,w0,w3,w85,w68],[w297,w98,w30,w0,w3,w68],[w126,w297,w30,w0,w3,w68],[w297,w56,w30,w94,w3,w68],[w56,w5,w184,w0,w3,w68],[w56,w185,w5,w0,w3,w68],[w56,w5,w186,w0,w3,w68],[w56,w30,w5,w0,w187,w68],[w56,w30,w5,w0,w188,w68],[w56,w189,w5,w0,w3,w68],[w56,w30,w158,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_45 : LevelN true s14_T 5 s14_d_5_45 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 51 [12335230940711985711,8007664086944288539,17298296430898443772,10879149545736851228,13142030748606672810,17343561596968039840,844440281987118621,11959255578535049247,2252677215903609647,4]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_46 : List (List Nat) := [[w56,w5,w0,w221,w3,w68],[w56,w30,w5,w0,w70,w68],[w56,w83,w30,w5,w0,w68],[w56,w5,w94,w221,w3,w68],[w56,w82,w5,w94,w3,w68],[w56,w82,w5,w3,w68],[w56,w161,w30,w94,w3,w68],[w56,w30,w5,w94,w70,w68],[w56,w30,w5,w70,w68],[w56,w83,w30,w5,w94,w68],[w56,w30,w5,w94,w170,w3],[w62,w56,w30,w5,w94,w3],[w56,w30,w563,w0,w3,w68],[w56,w772,w30,w3,w68],[w190,w30,w5,w0,w3,w68],[w56,w5,w0,w3,w191,w68],[w56,w278,w30,w5,w3,w68],[w52,w30,w5,w0,w3,w68],[w56,w30,w776,w0,w3,w68],[w56,w30,w5,w72,w3,w68],[w56,w30,w300,w0,w3,w68],[w56,w30,w5,w279,w3,w68],[w161,w0,w221,w3,w14,w68],[w63,w94,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_46 : LevelN true s14_T 5 s14_d_5_46 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 91 [10341945218576348299,1127621680744563452,16124608477299875320,5832637265363385697,1125951660764295887,2161358874319658488,8205547654741090214,17825774132702197489,18360998663444965149,68523625571946240,16129112032358232079,16114529328786108529,14601444116068615281,12906740592544911548,12610347580953628895,8205370436127226301,18243974145567444756,12258]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_47 : List (List Nat) := [[w5,w0,w221,w70,w14,w68],[w83,w5,w0,w221,w14,w68],[w63,w0,w221,w3,w14,w68],[w82,w5,w0,w70,w14,w68],[w82,w83,w5,w0,w14,w68],[w161,w30,w0,w70,w14,w68],[w83,w161,w30,w0,w14,w68],[w161,w30,w0,w3,w66,w68],[w120,w161,w30,w0,w3,w68],[w253,w161,w30,w94,w0,w3],[w30,w5,w0,w70,w66,w68],[w120,w30,w5,w0,w70,w68],[w253,w30,w5,w94,w0,w70],[w83,w30,w5,w0,w66,w68],[w83,w120,w30,w5,w0,w68],[w253,w83,w30,w5,w94,w0],[w280,w5,w0,w3,w66,w68],[w30,w63,w0,w3,w66,w68],[w30,w5,w0,w3,w282,w68],[w171,w30,w5,w94,w3,w68],[w30,w5,w0,w528,w3,w68],[w30,w300,w94,w0,w3,w14],[w30,w5,w94,w0,w302,w3],[w30,w5,w94,w0,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_47 : LevelN true s14_T 5 s14_d_5_47 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 82 [10038012615971523887,15428752464339394308,16132729353986342191,8205306396243783793,6480990415147703800,16973840355965915359,14949958134770880735,13925657525882130298,17456479676959054332,16081143650091779869,18144856316219864129,14515628570530394368,800077086588604604,3321404361404641]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_48 : List (List Nat) := [[w30,w563,w0,w170,w3,w14],[w30,w5,w303,w14,w68,w91],[w269,w171,w30,w5,w3,w68],[w235,w5,w0,w17,w14,w68],[w30,w5,w72,w17,w14,w68],[w73,w30,w5,w0,w14,w68],[w181,w30,w5,w0,w17,w68],[w30,w5,w0,w3,w283,w68],[w622,w171,w30,w3,w68],[w286,w171,w30,w5,w3,w68],[w235,w30,w5,w0,w17,w68],[w30,w5,w72,w0,w17,w68],[w30,w5,w72,w17,w68],[w73,w30,w5,w0,w68],[w287,w30,w5,w0,w14,w68],[w30,w5,w0,w3,w512,w176],[w30,w5,w146,w3,w47,w68],[w30,w5,w0,w3,w778,w68],[w49,w30,w5,w0,w288,w68],[w222,w30,w5,w50,w0,w68],[w5,w779,w0,w3,w14,w68],[w30,w5,w289,w0,w3,w68],[w780,w5,w0,w3,w14,w68],[w781,w5,w72,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_48 : LevelN true s14_T 5 s14_d_5_48 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 72 [16089669809272864991,7368416137746447985,5329323672728334815,8582170329970047279,796001467328563979,17798498187092102007,7393601042787574813,13900844932269113823,10193703663481678966,4746711525651389943,1750234035347644]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_49 : List (List Nat) := [[w734,w5,w72,w3,w14,w68],[w192,w30,w72,w3,w14,w68],[w30,w5,w538,w72,w3,w68],[w52,w30,w5,w72,w3,w68],[w721,w181,w30,w0,w3,w68],[w30,w5,w539,w0,w3,w68],[w782,w5,w0,w3,w14,w68],[w30,w5,w783,w0,w3,w68],[w542,w30,w5,w3,w68],[w177,w30,w231,w0,w3,w68],[w30,w5,w231,w0,w111,w68],[w140,w30,w5,w231,w0,w68],[w616,w30,w146,w3,w68],[w784,w30,w5,w146,w3,w68],[w218,w30,w0,w182,w14,w68],[w218,w30,w0,w183,w14,w68],[w51,w335,w581,w3,w14,w68],[w218,w335,w0,w3,w14,w68],[w335,w0,w3,w14,w71,w68],[w51,w49,w335,w0,w3,w68],[w51,w335,w0,w3,w68,w176],[w51,w582,w0,w3,w14,w68],[w584,w5,w0,w3,w14,w322],[w785,w5,w0,w3,w14,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_49 : LevelN true s14_T 5 s14_d_5_49 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 55 [584889066726887174,16095881664478689716,7848677984850837424,15921828328501226348,795998168698854903,8075248323993317857,16098665226412296271,3856342774657]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_50 : List (List Nat) := [[w51,w5,w0,w3,w85,w176],[w51,w5,w786,w3,w14,w68],[w297,w5,w786,w3,w14,w68],[w5,w786,w3,w14,w68],[w297,w5,w787,w3,w68,w176],[w253,w297,w5,w787,w3,w68],[w297,w5,w0,w3,w14,w716],[w297,w5,w0,w3,w14,w717],[w297,w5,w0,w216,w14,w68],[w297,w5,w0,w321,w14,w68],[w5,w0,w3,w14,w788,w68],[w297,w51,w168,w5,w0,w68],[w51,w5,w0,w575,w3,w68],[w297,w51,w171,w5,w3,w68],[w579,w51,w5,w0,w3,w68],[w297,w51,w5,w146,w3,w68],[w297,w51,w5,w0,w123,w68],[w56,w5,w787,w3,w68,w322],[w5,w789,w787,w3,w14,w68],[w5,w0,w790,w3,w14,w322],[w5,w0,w791,w3,w14,w68],[w785,w56,w5,w787,w3,w68],[w51,w56,w5,w792,w3,w68],[w51,w56,w5,w790,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_50 : LevelN true s14_T 5 s14_d_5_50 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 20 [16192001706693001695,11462047027673177587,17034898513062549686]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_51 : List (List Nat) := [[w51,w308,w0,w3,w14,w68],[w253,w51,w5,w0,w790,w3],[w51,w5,w0,w793,w3,w68],[w51,w5,w146,w787,w3,w68],[w51,w309,w581,w3,w14,w68],[w309,w581,w3,w14,w68],[w309,w0,w3,w14,w68,w322],[w785,w309,w0,w3,w14,w68],[w51,w309,w0,w3,w68,w176],[w253,w51,w309,w0,w3,w68],[w5,w0,w311,w14,w68,w322],[w785,w5,w0,w311,w14,w68],[w51,w5,w0,w311,w68,w176],[w253,w51,w5,w0,w311,w68],[w5,w0,w3,w14,w312,w322],[w785,w5,w0,w3,w14,w312],[w51,w5,w0,w3,w312,w176],[w253,w51,w5,w0,w3,w312],[w337,w5,w0,w3,w14,w312],[w51,w5,w0,w3,w312,w203],[w5,w581,w786,w3,w14,w68],[w794,w5,w310,w3,w14,w68],[w795,w51,w5,w0,w3,w68],[w794,w51,w5,w146,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_51 : LevelN true s14_T 5 s14_d_5_51 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 32 [9358386941326269944,16116344333461857207,12811194887616711041,9358322934967302792,47320719907364344]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_52 : List (List Nat) := [[w574,w581,w0,w3,w14,w68],[w5,w581,w0,w3,w14,w716],[w5,w581,w0,w3,w14,w717],[w5,w796,w581,w3,w14,w68],[w46,w581,w0,w3,w14,w68],[w797,w5,w581,w3,w14,w68],[w195,w581,w0,w3,w14,w68],[w5,w581,w0,w216,w14,w68],[w5,w581,w0,w321,w14,w68],[w215,w5,w0,w3,w14,w322],[w5,w581,w789,w3,w14,w68],[w58,w581,w0,w3,w14,w68],[w219,w5,w581,w3,w14,w68],[w51,w313,w0,w3,w14,w68],[w51,w56,w5,w214,w3,w68],[w51,w56,w215,w5,w3,w68],[w51,w56,w335,w581,w3,w68],[w51,w171,w5,w581,w3,w68],[w51,w5,w581,w146,w3,w68],[w51,w5,w581,w0,w123,w68],[w5,w798,w0,w799,w14,w68],[w800,w801,w5,w0,w14,w68],[w313,w581,w0,w3,w14,w68],[w5,w581,w0,w802,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_52 : LevelN true s14_T 5 s14_d_5_52 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 16 [1582504519846245931,2158034242677537265,2088886216]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_53 : List (List Nat) := [[w803,w5,w581,w0,w14,w68],[w120,w5,w581,w0,w3,w68],[w5,w214,w0,w3,w14,w804],[w56,w5,w214,w3,w14,w68],[w805,w215,w5,w0,w3,w14],[w56,w215,w5,w3,w14,w68],[w806,w5,w581,w3,w14,w68],[w164,w581,w0,w3,w14,w68],[w5,w581,w0,w70,w14,w68],[w83,w5,w581,w0,w14,w68],[w5,w581,w0,w3,w66,w68],[w171,w5,w581,w3,w14,w68],[w5,w43,w581,w3,w14,w68],[w199,w581,w0,w3,w14,w68],[w5,w0,w3,w807,w14,w68],[w808,w5,w0,w3,w14,w68],[w5,w581,w0,w3,w349,w68],[w93,w5,w581,w0,w3,w68],[w5,w809,w0,w3,w14,w68],[w810,w5,w0,w3,w14,w68],[w5,w581,w72,w3,w14,w68],[w671,w5,w581,w3,w14,w68],[w5,w581,w146,w3,w14,w68],[w5,w581,w0,w500,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_53 : LevelN true s14_T 5 s14_d_5_53 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 21 [16076520462962491871,7305602804148338049,5017119494]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_54 : List (List Nat) := [[w5,w581,w0,w123,w14,w68],[w5,w0,w811,w3,w14,w68],[w5,w581,w0,w182,w14,w68],[w5,w581,w0,w183,w14,w68],[w51,w574,w0,w718,w14,w68],[w218,w574,w0,w3,w14,w68],[w574,w0,w3,w14,w71,w68],[w51,w574,w220,w0,w3,w68],[w51,w56,w574,w0,w3,w68],[w5,w586,w0,w718,w14,w68],[w51,w56,w5,w586,w3,w68],[w51,w5,w0,w718,w14,w716],[w5,w0,w718,w14,w716],[w51,w5,w220,w0,w3,w716],[w51,w56,w5,w0,w3,w716],[w51,w5,w220,w0,w3,w717],[w51,w56,w5,w0,w3,w717],[w51,w5,w0,w812,w14,w68],[w5,w0,w812,w14,w68],[w5,w0,w3,w14,w813,w68],[w51,w5,w814,w0,w3,w68],[w5,w0,w3,w316,w14,w322],[w5,w0,w3,w815,w14,w68],[w51,w5,w796,w220,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_54 : LevelN true s14_T 5 s14_d_5_54 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 14 [13563004855776653579,6]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_55 : List (List Nat) := [[w51,w5,w50,w0,w718,w68],[w51,w49,w5,w0,w316,w68],[w51,w194,w0,w3,w14,w68],[w253,w51,w5,w0,w3,w316],[w51,w5,w0,w3,w816,w68],[w51,w5,w146,w3,w718,w68],[w51,w46,w0,w317,w14,w68],[w51,w46,w220,w0,w3,w68],[w51,w56,w46,w0,w3,w68],[w51,w46,w0,w3,w68,w176],[w253,w51,w46,w0,w3,w68],[w5,w590,w0,w317,w14,w68],[w51,w56,w5,w590,w3,w68],[w785,w5,w0,w3,w14,w817],[w51,w5,w0,w3,w817,w176],[w51,w5,w818,w0,w3,w68],[w819,w51,w5,w0,w3,w68],[w820,w51,w5,w146,w3,w68],[w5,w0,w317,w14,w71,w91],[w51,w56,w797,w5,w3,w68],[w51,w56,w7,w5,w317,w68],[w721,w5,w0,w317,w14,w68],[w51,w5,w72,w317,w14,w68],[w51,w181,w5,w0,w317,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_55 : LevelN true s14_T 5 s14_d_5_55 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 26 [18339184617189260397,10511251032512657437,16071409668162817136,11175996868593684881]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_56 : List (List Nat) := [[w51,w195,w0,w216,w14,w68],[w51,w195,w0,w321,w14,w68],[w51,w195,w0,w3,w14,w71],[w218,w195,w0,w3,w14,w322],[w51,w195,w0,w3,w14,w322],[w51,w195,w220,w0,w3,w68],[w51,w56,w195,w0,w3,w68],[w51,w195,w0,w17,w3,w68],[w51,w49,w195,w0,w3,w68],[w5,w217,w0,w3,w14,w322],[w51,w56,w5,w217,w3,w68],[w51,w5,w0,w216,w14,w71],[w218,w5,w0,w216,w14,w322],[w51,w5,w0,w216,w14,w322],[w5,w0,w216,w14,w322],[w5,w0,w216,w14,w71],[w51,w5,w220,w0,w216,w68],[w51,w56,w5,w0,w216,w68],[w218,w5,w0,w321,w14,w322],[w51,w5,w220,w0,w321,w68],[w51,w56,w5,w0,w321,w68],[w51,w5,w0,w3,w14,w318],[w218,w5,w0,w3,w14,w318],[w5,w0,w3,w14,w318]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_56 : LevelN true s14_T 5 s14_d_5_56 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 22 [4896417607535424390,16129070633416641887,2160536402007721361,34091408438564729]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_57 : List (List Nat) := [[w51,w5,w821,w0,w3,w68],[w218,w51,w168,w5,w0,w68],[w51,w5,w0,w822,w3,w68],[w218,w51,w171,w5,w3,w68],[w56,w5,w217,w3,w14,w68],[w5,w821,w0,w3,w14,w68],[w218,w168,w5,w0,w14,w68],[w5,w0,w822,w3,w14,w68],[w218,w171,w5,w3,w14,w68],[w51,w56,w5,w94,w3,w322],[w51,w56,w5,w789,w3,w68],[w337,w5,w0,w3,w14,w322],[w51,w164,w0,w3,w14,w322],[w51,w5,w0,w70,w14,w322],[w51,w5,w0,w3,w66,w322],[w51,w5,w0,w182,w14,w322],[w5,w0,w84,w14,w68,w322],[w270,w5,w0,w3,w14,w322],[w5,w94,w3,w14,w323,w322],[w5,w789,w3,w14,w323,w68],[w274,w5,w0,w14,w68,w322],[w5,w0,w3,w14,w122,w322],[w5,w0,w3,w14,w823,w68],[w380,w5,w0,w3,w14,w322]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_57 : LevelN true s14_T 5 s14_d_5_57 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 39 [17951111848403738103,7223540301974747421,10511298121539121987,16091556176400555512,12186169436475984017,1777672208]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_58 : List (List Nat) := [[w56,w39,w5,w3,w68,w322],[w56,w5,w94,w3,w14,w322],[w56,w5,w789,w3,w14,w68],[w5,w0,w275,w3,w14,w322],[w5,w94,w0,w70,w14,w322],[w5,w0,w70,w14,w322],[w5,w0,w3,w14,w66,w322],[w824,w5,w94,w0,w3,w14],[w5,w276,w0,w3,w14,w322],[w269,w5,w0,w182,w14,w322],[w5,w0,w182,w14,w322],[w269,w5,w0,w3,w825,w14],[w51,w58,w0,w3,w14,w71],[w58,w0,w3,w14,w71],[w51,w58,w220,w0,w3,w68],[w51,w56,w58,w0,w3,w68],[w5,w310,w0,w3,w14,w71],[w51,w56,w5,w310,w3,w68],[w5,w0,w3,w14,w71,w318],[w51,w5,w826,w0,w3,w68],[w5,w310,w3,w14,w323,w68],[w56,w5,w310,w3,w14,w68],[w5,w826,w0,w3,w14,w68],[w785,w5,w0,w84,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_58 : LevelN true s14_T 5 s14_d_5_58 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 25 [7634079420230898143,6343822680723152640,2339652929677082896,35883]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_59 : List (List Nat) := [[w785,w274,w5,w0,w14,w68],[w785,w5,w0,w3,w14,w122],[w785,w56,w39,w5,w3,w68],[w827,w5,w0,w3,w14,w68],[w51,w168,w5,w0,w71,w68],[w219,w51,w5,w220,w3,w68],[w51,w5,w0,w3,w828,w68],[w51,w56,w5,w94,w3,w71],[w337,w5,w0,w3,w14,w71],[w51,w164,w0,w3,w14,w71],[w51,w5,w0,w70,w14,w71],[w51,w5,w0,w3,w71,w66],[w51,w171,w5,w3,w71,w68],[w51,w5,w0,w17,w71,w91],[w51,w5,w0,w3,w829,w68],[w51,w49,w222,w5,w0,w71],[w721,w5,w0,w3,w14,w71],[w51,w5,w72,w3,w14,w71],[w51,w181,w5,w0,w3,w71],[w830,w5,w0,w3,w14,w71],[w51,w5,w0,w3,w612,w71],[w51,w5,w231,w0,w3,w71],[w51,w254,w5,w0,w3,w71],[w51,w5,w0,w182,w14,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_59 : LevelN true s14_T 5 s14_d_5_59 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 35 [3418649891856681868,17950783592247926263,16071306209502921183,729016551298236049,1881939155409281503,17445007568604815160,11469012385073662493,34038]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_60 : List (List Nat) := [[w168,w5,w0,w14,w71,w68],[w219,w5,w220,w3,w14,w68],[w56,w5,w94,w3,w14,w71],[w5,w0,w70,w14,w71],[w5,w0,w3,w14,w71,w66],[w5,w0,w3,w71,w66],[w171,w5,w3,w14,w71,w68],[w5,w0,w17,w14,w71,w91],[w49,w222,w5,w0,w14,w71],[w5,w72,w0,w3,w14,w71],[w5,w72,w3,w14,w71],[w181,w5,w0,w3,w14,w71],[w5,w0,w3,w14,w612,w71],[w5,w231,w0,w3,w14,w71],[w254,w5,w0,w3,w14,w71],[w5,w0,w182,w14,w71],[w51,w831,w0,w3,w14,w68],[w51,w164,w6,w3,w14,w68],[w51,w5,w0,w377,w14,w68],[w51,w5,w0,w180,w14,w68],[w51,w56,w5,w3,w832,w68],[w51,w49,w5,w0,w832,w68],[w56,w5,w3,w832,w14,w68],[w49,w5,w0,w832,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_60 : LevelN true s14_T 5 s14_d_5_60 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 71 [16101200687826433727,12949173435930244001,2159621916669386227,11664133886938570586,3425583387098357238,16112223549551337336,4291280494632237729,16085533089272369467,16105175390078941601,5698382061499187120,12686247811629063672,123059]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_61 : List (List Nat) := [[w62,w5,w0,w832,w14,w68],[w51,w56,w49,w5,w44,w68],[w51,w56,w5,w3,w33,w68],[w51,w56,w5,w3,w55,w14],[w51,w98,w56,w5,w44,w68],[w51,w56,w5,w3,w833,w68],[w62,w51,w56,w5,w44,w68],[w51,w56,w5,w3,w55,w68],[w51,w56,w5,w3,w55],[w51,w5,w0,w265,w14,w68],[w51,w49,w5,w0,w33,w68],[w51,w49,w5,w0,w55,w14],[w51,w5,w0,w265,w68],[w51,w49,w5,w0,w55,w68],[w51,w49,w5,w0,w55],[w51,w5,w0,w81,w14,w68],[w62,w51,w5,w0,w33,w68],[w62,w51,w5,w0,w55,w14],[w5,w0,w3,w53,w14,w68],[w328,w5,w0,w3,w14,w68],[w51,w90,w0,w3,w14,w68],[w51,w5,w0,w3,w97,w68],[w51,w121,w5,w0,w3,w68],[w51,w5,w0,w3,w55,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_61 : LevelN true s14_T 5 s14_d_5_61 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 79 [16135284676861230447,13808563174760119713,2157701268009516736,1953997977348595499,840096475478887253,12817140973906665951,827939999996313286,1074968813438623597,13963077152101872095,16099783225654699729,18064465780956592561,6396635336836848413,12330283698136751608,13524837038867329503,14]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_62 : List (List Nat) := [[w253,w51,w5,w0,w3,w55],[w5,w0,w3,w55,w53,w14],[w328,w5,w0,w3,w55,w14],[w51,w90,w0,w3,w55,w14],[w51,w5,w0,w3,w55,w97],[w51,w121,w5,w0,w3,w55],[w51,w5,w0,w3,w266,w68],[w51,w5,w146,w3,w44,w68],[w51,w5,w0,w3,w834,w68],[w51,w56,w835,w5,w3,w68],[w51,w836,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w837],[w51,w56,w5,w3,w394,w68],[w5,w0,w3,w838,w14,w68],[w839,w5,w0,w3,w14,w68],[w51,w56,w5,w3,w267,w68],[w51,w5,w0,w3,w268,w68],[w51,w840,w5,w0,w3,w68],[w51,w56,w7,w5,w17,w68],[w51,w56,w171,w5,w3,w68],[w51,w56,w7,w335,w3,w68],[w51,w56,w7,w5,w841,w68],[w51,w56,w7,w5,w170,w68],[w7,w5,w0,w329,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_62 : LevelN true s14_T 5 s14_d_5_62 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 31 [17926190511768587887,2160234544410523785,18356023230481948571,17378030926779325670,12817220478832784598,16941978512654015998]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_63 : List (List Nat) := [[w51,w199,w7,w0,w14,w68],[w51,w7,w93,w5,w0,w68],[w51,w7,w5,w146,w3,w68],[w330,w5,w0,w14,w47,w68],[w330,w5,w0,w14,w68,w91],[w51,w5,w94,w3,w105,w68],[w51,w5,w0,w35,w47,w68],[w51,w5,w0,w35,w68,w91],[w51,w164,w11,w3,w14,w68],[w51,w11,w5,w72,w14,w68],[w51,w181,w11,w5,w0,w68],[w51,w56,w5,w84,w14,w68],[w51,w56,w5,w220,w84,w68],[w51,w5,w84,w14,w323,w68],[w51,w56,w5,w0,w84,w68],[w51,w56,w5,w84,w68],[w51,w5,w0,w84,w68,w176],[w253,w51,w5,w0,w84,w68],[w51,w56,w168,w5,w220,w68],[w168,w5,w581,w0,w14,w68],[w51,w56,w168,w5,w0,w68],[w51,w168,w5,w0,w127,w68],[w51,w269,w168,w5,w0,w68],[w51,w56,w5,w444,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_63 : LevelN true s14_T 5 s14_d_5_63 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 50 [873119009554166211,17492507652802747888,2159961669413846045,4331885331088080908,800263339191364635,14365389848466905867,16101426256313348286,66562172311696017]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_64 : List (List Nat) := [[w51,w56,w270,w5,w3,w68],[w51,w413,w5,w3,w14,w68],[w51,w171,w5,w220,w3,w68],[w51,w5,w43,w220,w3,w68],[w51,w671,w5,w220,w3,w68],[w51,w5,w220,w146,w3,w68],[w51,w5,w220,w0,w500,w68],[w51,w5,w220,w0,w123,w68],[w51,w5,w0,w271,w3,w68],[w51,w5,w220,w0,w182,w68],[w51,w5,w220,w0,w183,w68],[w5,w842,w220,w0,w3,w68],[w51,w168,w5,w0,w84,w68],[w51,w5,w0,w84,w68,w272],[w843,w51,w5,w0,w84,w68],[w844,w5,w220,w0,w3,w68],[w51,w845,w168,w5,w0,w68],[w51,w168,w553,w5,w0,w68],[w51,w360,w168,w5,w0,w68],[w51,w168,w5,w444,w0,w68],[w51,w168,w270,w5,w0,w68],[w51,w168,w5,w581,w0,w68],[w51,w168,w5,w94,w0,w68],[w5,w220,w332,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_64 : LevelN true s14_T 5 s14_d_5_64 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 21 [4331890506448814559,10096495053149838839,13385225277263518555,486916165062852272]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_65 : List (List Nat) := [[w51,w313,w220,w0,w3,w68],[w51,w5,w220,w0,w119,w68],[w51,w489,w5,w220,w0,w68],[w51,w5,w444,w0,w3,w272],[w333,w5,w220,w0,w3,w68],[w51,w5,w220,w0,w846,w68],[w51,w5,w220,w0,w847,w68],[w5,w220,w0,w307,w3,w68],[w337,w5,w220,w0,w3,w68],[w51,w164,w220,w0,w3,w68],[w51,w5,w220,w0,w70,w68],[w51,w83,w5,w220,w0,w68],[w5,w220,w0,w3,w329,w68],[w848,w5,w220,w0,w3,w68],[w51,w199,w220,w0,w3,w68],[w51,w5,w0,w3,w273,w68],[w51,w849,w5,w0,w3,w68],[w51,w5,w538,w0,w3,w68],[w51,w415,w5,w0,w3,w68],[w51,w5,w220,w72,w3,w68],[w5,w307,w3,w14,w323,w68],[w51,w164,w3,w14,w323,w68],[w51,w5,w70,w14,w323,w68],[w51,w120,w5,w3,w323,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_65 : LevelN true s14_T 5 s14_d_5_65 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 34 [9136609435192260511,6878993077281496567,11096519476868466865,2157700720675459303,13969950166664424668,7886]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_66 : List (List Nat) := [[w51,w5,w94,w169,w14,w68],[w51,w274,w5,w0,w68,w176],[w253,w51,w274,w5,w0,w68],[w51,w5,w0,w3,w122,w176],[w51,w5,w146,w3,w323,w68],[w51,w5,w0,w3,w420,w68],[w253,w51,w5,w0,w3,w122],[w5,w0,w3,w14,w122,w850],[w337,w5,w0,w3,w14,w122],[w51,w5,w0,w3,w122,w66],[w51,w5,w0,w3,w432,w176],[w51,w56,w413,w5,w3,w68],[w51,w56,w5,w275,w3,w68],[w56,w5,w307,w3,w14,w68],[w51,w56,w164,w3,w14,w68],[w51,w56,w5,w70,w14,w68],[w51,w56,w120,w5,w3,w68],[w51,w56,w5,w94,w3,w127],[w253,w51,w56,w5,w94,w3],[w56,w851,w5,w3,w14,w68],[w51,w56,w5,w769,w3,w68],[w51,w56,w5,w200,w3,w68],[w51,w56,w5,w50,w3,w68],[w51,w56,w5,w231,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_66 : LevelN true s14_T 5 s14_d_5_66 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 36 [2066802446224454576,16117406828642419167,945183149424246721,16120949321224456988,16125452861193504385,13885109882336965537,238]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_67 : List (List Nat) := [[w51,w56,w5,w146,w3,w68],[w51,w56,w5,w0,w500,w68],[w51,w56,w5,w0,w123,w68],[w51,w56,w5,w276,w3,w68],[w51,w56,w5,w0,w182,w68],[w51,w56,w5,w0,w183,w68],[w51,w98,w335,w0,w3,w68],[w126,w51,w335,w0,w3,w68],[w51,w56,w335,w94,w3,w68],[w51,w56,w585,w0,w3,w68],[w51,w98,w5,w0,w620,w68],[w51,w56,w589,w0,w3,w68],[w337,w56,w5,w0,w3,w68],[w51,w56,w582,w0,w3,w68],[w51,w56,w5,w0,w187,w68],[w51,w56,w5,w0,w188,w68],[w51,w56,w5,w94,w3,w437],[w51,w56,w5,w0,w114,w68],[w51,w56,w623,w5,w0,w68],[w51,w56,w158,w0,w3,w68],[w126,w51,w5,w0,w3,w432],[w51,w56,w5,w94,w3,w432],[w56,w5,w0,w307,w3,w68],[w51,w56,w164,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_67 : LevelN true s14_T 5 s14_d_5_67 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 29 [2157427717246226609,2157418534611424285,834241114193734445,289657311]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_68 : List (List Nat) := [[w51,w56,w5,w0,w70,w68],[w51,w56,w83,w5,w0,w68],[w51,w56,w5,w307,w3,w68],[w56,w5,w94,w307,w3,w68],[w56,w5,w307,w3,w68],[w337,w56,w5,w94,w3,w68],[w51,w56,w164,w94,w3,w68],[w51,w56,w164,w3,w68],[w51,w56,w5,w94,w70,w68],[w51,w56,w5,w70,w68],[w51,w56,w83,w5,w94,w68],[w51,w56,w5,w94,w170,w3],[w62,w51,w56,w5,w94,w3],[w51,w56,w851,w5,w3,w68],[w51,w56,w852,w5,w3,w68],[w56,w5,w0,w3,w329,w68],[w848,w56,w5,w0,w3,w68],[w51,w5,w0,w3,w477,w68],[w190,w51,w5,w0,w3,w68],[w51,w56,w199,w0,w3,w68],[w51,w56,w278,w5,w3,w68],[w51,w52,w5,w0,w3,w68],[w51,w5,w0,w3,w625,w68],[w51,w56,w5,w72,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_68 : LevelN true s14_T 5 s14_d_5_68 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 74 [13101498313305338084,2159143827536933040,17372866318657662845,16076577412998995229,11212567842784147601,15123031602395995921,2161114155867512308,17983399982444528797,17018291547182983453,15123065768760172318,2160551202448547322,795990124875860494,3104665823410773996,14029470273384422903,15506254]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_69 : List (List Nat) := [[w51,w56,w5,w279,w3,w68],[w253,w51,w5,w0,w275,w3],[w51,w39,w5,w146,w3,w68],[w5,w0,w307,w70,w14,w68],[w83,w5,w0,w307,w14,w68],[w51,w63,w0,w3,w14,w68],[w337,w5,w0,w70,w14,w68],[w337,w83,w5,w0,w14,w68],[w337,w63,w0,w3,w14,w68],[w337,w5,w0,w3,w853,w68],[w51,w164,w0,w70,w14,w68],[w51,w164,w83,w0,w14,w68],[w51,w164,w0,w3,w66,w68],[w51,w164,w120,w0,w3,w68],[w253,w51,w164,w94,w0,w3],[w164,w313,w0,w3,w14,w68],[w51,w164,w0,w3,w853,w68],[w51,w164,w0,w162,w3,w68],[w51,w164,w0,w17,w3,w68],[w51,w49,w164,w0,w3,w68],[w51,w164,w0,w170,w3,w14],[w62,w51,w164,w0,w3,w14],[w51,w5,w0,w70,w66,w68],[w51,w120,w5,w0,w70,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_69 : LevelN true s14_T 5 s14_d_5_69 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 46 [3124686634388156865,17929357061049520607,11321478278607451362,1734310138634640888,2170155844555170271,7934763505028489695,17993210627583065755,16152979557661]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_70 : List (List Nat) := [[w253,w51,w5,w94,w0,w70],[w51,w83,w5,w0,w66,w68],[w51,w83,w120,w5,w0,w68],[w253,w51,w83,w5,w94,w0],[w51,w5,w0,w3,w127,w66],[w253,w51,w5,w0,w3,w66],[w51,w63,w0,w3,w66,w68],[w120,w854,w5,w0,w3,w68],[w51,w120,w5,w146,w3,w68],[w51,w5,w0,w3,w282,w68],[w51,w171,w5,w94,w3,w68],[w51,w5,w0,w528,w3,w68],[w5,w94,w0,w3,w329,w14],[w51,w199,w94,w0,w3,w14],[w51,w93,w5,w94,w0,w3],[w51,w5,w94,w0,w123,w14],[w51,w5,w94,w0,w302,w3],[w51,w5,w94,w0,w123],[w51,w172,w0,w3,w14,w68],[w198,w5,w0,w3,w329,w14],[w198,w51,w199,w0,w3,w14],[w198,w51,w93,w5,w0,w3],[w51,w5,w769,w0,w855,w68],[w51,w856,w5,w769,w0,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_70 : LevelN true s14_T 5 s14_d_5_70 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 50 [16076778613641830879,9701281000249487841,2217708216318204699,16275898070588169115,2157736452389802432,2023209005799382062,2018370066783002385,7175873]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_71 : List (List Nat) := [[w51,w5,w303,w14,w47,w68],[w51,w5,w303,w14,w68,w91],[w857,w171,w5,w3,w14,w68],[w51,w171,w5,w3,w127,w68],[w51,w269,w171,w5,w3,w68],[w51,w629,w5,w0,w14,w68],[w51,w5,w72,w17,w14,w68],[w51,w73,w5,w0,w14,w68],[w51,w181,w5,w0,w17,w68],[w51,w5,w0,w3,w283,w68],[w51,w857,w171,w5,w3,w68],[w51,w286,w171,w5,w3,w68],[w51,w5,w72,w0,w17,w68],[w51,w5,w72,w17,w68],[w51,w73,w5,w0,w68],[w5,w0,w329,w14,w47,w68],[w51,w199,w0,w14,w47,w68],[w51,w93,w5,w0,w47,w68],[w51,w287,w5,w0,w14,w68],[w51,w5,w0,w3,w512,w176],[w51,w5,w146,w3,w47,w68],[w51,w5,w0,w3,w778,w68],[w51,w41,w5,w50,w0,w68],[w51,w49,w5,w0,w288,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_71 : LevelN true s14_T 5 s14_d_5_71 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 48 [13231045735272626951,2157324821515591424,12258218657677938586,12546455766193535279,16108631891180582892,2159713047579046049,1193980573558549530,62308465773]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_72 : List (List Nat) := [[w51,w222,w5,w50,w0,w68],[w253,w51,w5,w0,w3,w288],[w51,w41,w5,w146,w3,w68],[w5,w858,w0,w3,w14,w68],[w51,w196,w0,w3,w14,w68],[w848,w196,w0,w3,w14,w68],[w5,w859,w0,w3,w14,w68],[w51,w196,w0,w3,w349,w68],[w51,w5,w289,w0,w3,w68],[w51,w5,w637,w0,w3,w68],[w51,w641,w0,w3,w14,w68],[w721,w641,w0,w3,w14,w68],[w5,w860,w0,w3,w14,w68],[w861,w5,w0,w3,w14,w68],[w596,w5,w72,w3,w14,w68],[w5,w809,w72,w3,w14,w68],[w51,w5,w538,w72,w3,w68],[w51,w52,w5,w72,w3,w68],[w51,w132,w5,w0,w3,w68],[w51,w181,w641,w0,w3,w68],[w51,w5,w539,w0,w3,w68],[w862,w5,w0,w3,w14,w68],[w51,w644,w0,w3,w14,w68],[w5,w863,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_72 : LevelN true s14_T 5 s14_d_5_72 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 22 [12879135907757809517,5309854676440263538,729729457]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_73 : List (List Nat) := [[w51,w325,w0,w3,w14,w68],[w51,w5,w783,w0,w3,w68],[w51,w542,w5,w3,w14,w68],[w51,w542,w5,w0,w3,w68],[w51,w542,w5,w3,w68],[w51,w391,w5,w0,w3,w14],[w51,w5,w231,w0,w3,w127],[w51,w391,w5,w0,w3,w127],[w51,w5,w231,w0,w111,w68],[w51,w140,w5,w231,w0,w68],[w5,w345,w146,w3,w14,w68],[w51,w5,w444,w146,w3,w68],[w51,w5,w146,w306,w3,w68],[w51,w5,w345,w146,w3,w68],[w51,w344,w146,w3,w68],[w51,w5,w146,w3,w864,w68],[w51,w784,w5,w146,w3,w68],[w51,w195,w0,w182,w14,w68],[w51,w195,w0,w183,w14,w68],[w80,w94,w0,w3,w92,w14],[w269,w80,w0,w3,w92,w14],[w865,w80,w0,w3,w14,w68],[w336,w56,w80,w94,w3,w14],[w336,w80,w0,w3,w14,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_73 : LevelN true s14_T 5 s14_d_5_73 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 46 [795745270211141419,16275954206334038455,1202937237497313997,13610405762688672223,13137245381142114481,4066717336733151504,2729619616]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_74 : List (List Nat) := [[w80,w0,w162,w3,w14,w68],[w56,w164,w80,w3,w14,w68],[w56,w80,w5,w67,w14,w68],[w56,w165,w80,w5,w3,w68],[w56,w772,w80,w3,w14,w68],[w262,w5,w0,w84,w14,w68],[w168,w262,w5,w0,w14,w68],[w262,w335,w0,w3,w14,w68],[w171,w262,w5,w3,w14,w68],[w262,w46,w0,w3,w14,w68],[w262,w5,w0,w170,w14,w47],[w262,w574,w0,w3,w14,w68],[w263,w80,w5,w3,w14,w68],[w5,w6,w264,w3,w14,w68],[w5,w0,w3,w866,w14,w68],[w5,w0,w3,w55,w14,w760],[w5,w0,w3,w105,w760,w68],[w5,w0,w35,w3,w760,w68],[w5,w0,w867,w3,w14,w68],[w11,w5,w264,w3,w14,w68],[w5,w0,w84,w14,w760,w68],[w168,w5,w0,w14,w760,w68],[w309,w0,w3,w14,w760,w68],[w5,w264,w3,w14,w323,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_74 : LevelN true s14_T 5 s14_d_5_74 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 28 [1237638883566219563,2160544754666504671,12721651920547112656,284286794]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_75 : List (List Nat) := [[w5,w0,w169,w14,w760,w68],[w274,w5,w0,w14,w760,w68],[w5,w0,w3,w14,w760,w122],[w335,w0,w3,w14,w760,w68],[w56,w39,w5,w3,w760,w68],[w56,w5,w264,w3,w14,w68],[w5,w264,w0,w868,w14,w68],[w869,w5,w264,w0,w14,w68],[w5,w3,w303,w14,w760,w68],[w171,w5,w3,w14,w760,w68],[w46,w0,w3,w14,w760,w68],[w5,w0,w3,w14,w760,w512],[w574,w0,w3,w14,w760,w68],[w870,w5,w6,w3,w14,w68],[w7,w870,w5,w3,w14,w68],[w871,w870,w5,w3,w14,w68],[w872,w870,w5,w3,w14,w68],[w870,w5,w3,w14,w47,w68],[w49,w870,w5,w3,w14,w68],[w873,w5,w6,w94,w3,w14],[w873,w5,w94,w0,w70,w14],[w83,w873,w5,w94,w0,w14],[w269,w246,w5,w0,w3,w14],[w269,w873,w5,w0,w182,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_75 : LevelN true s14_T 5 s14_d_5_75 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 28 [13309202019715587568,3891167279309659634,17506018693058786308,12647874333]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_76 : List (List Nat) := [[w269,w873,w5,w0,w183,w14],[w831,w80,w0,w3,w14,w68],[w80,w5,w94,w3,w14,w601],[w80,w5,w0,w377,w14,w68],[w5,w0,w3,w14,w384,w68],[w56,w79,w5,w3,w14,w68],[w49,w79,w5,w0,w14,w68],[w62,w79,w5,w0,w14],[w79,w5,w0,w3,w14,w176],[w62,w56,w80,w5,w44,w14],[w56,w80,w5,w3,w55,w14],[w80,w5,w0,w265,w14,w68],[w49,w80,w5,w0,w55,w14],[w80,w5,w0,w81,w14],[w62,w80,w5,w0,w33,w14],[w874,w80,w0,w3,w14,w68],[w80,w5,w0,w3,w14,w97],[w80,w5,w0,w3,w266,w14],[w836,w80,w0,w3,w14,w68],[w56,w80,w5,w3,w267,w14],[w80,w5,w0,w3,w14,w268],[w56,w7,w80,w5,w170,w14],[w5,w0,w3,w14,w875,w68],[w876,w80,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_76 : LevelN true s14_T 5 s14_d_5_76 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 66 [10109249311538934239,15347914288873599412,10370539473710856283,16135169789972954808,2159831240346826225,437375893092032321,17561629645444539312,2157796044317613853,5547047016113056657,7791457281961484075]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_77 : List (List Nat) := [[w80,w5,w94,w3,w14,w105],[w5,w0,w764,w84,w14,w68],[w168,w5,w0,w764,w14,w68],[w56,w223,w5,w3,w14,w68],[w223,w168,w5,w0,w14,w68],[w56,w80,w5,w84,w14,w68],[w56,w270,w80,w5,w3,w14],[w80,w5,w0,w84,w14,w272],[w80,w5,w84,w14,w323,w68],[w198,w80,w5,w0,w84,w14],[w80,w5,w0,w84,w14,w176],[w168,w270,w80,w5,w0,w14],[w168,w80,w5,w94,w0,w14],[w269,w168,w80,w5,w0,w14],[w413,w80,w5,w3,w14,w68],[w83,w80,w5,w220,w0,w14],[w80,w5,w220,w0,w3,w66],[w80,w5,w0,w3,w273,w14],[w80,w5,w220,w0,w3,w349],[w80,w5,w0,w271,w3,w14],[w80,w5,w220,w0,w183,w14],[w175,w5,w0,w3,w14,w176],[w309,w80,w0,w3,w14,w176],[w80,w5,w94,w169,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_77 : LevelN true s14_T 5 s14_d_5_77 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 46 [2159141370324967179,10337378660754247665,338088690581042185,2157279325684561263,5764812144452324162,4298245196261404677,0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_78 : List (List Nat) := [[w274,w80,w5,w0,w14,w176],[w80,w5,w231,w3,w14,w323],[w56,w158,w0,w3,w14,w68],[w765,w335,w0,w3,w14,w68],[w380,w335,w80,w0,w3,w14],[w126,w335,w80,w0,w3,w14],[w56,w335,w80,w94,w3,w14],[w335,w158,w0,w3,w14,w68],[w335,w80,w0,w3,w14,w877],[w878,w335,w80,w0,w3,w14],[w335,w80,w94,w0,w3,w14],[w198,w335,w80,w0,w3,w14],[w335,w80,w0,w170,w3,w14],[w62,w335,w80,w0,w3,w14],[w335,w80,w0,w3,w14,w176],[w269,w335,w80,w0,w3,w14],[w56,w80,w5,w276,w3,w14],[w56,w80,w5,w0,w188,w14],[w56,w80,w5,w0,w3,w66],[w56,w80,w5,w231,w3,w14],[w56,w232,w5,w3,w14,w68],[w56,w80,w5,w275,w3,w14],[w56,w39,w80,w5,w3,w176],[w56,w83,w80,w5,w0,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_78 : LevelN true s14_T 5 s14_d_5_78 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 39 [16100120114803877743,11465587138120579057,18226595178879840735,1423681869319364598,17794249889529917919,18406080626858784756,17428781503112918244,51452]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_79 : List (List Nat) := [[w56,w80,w5,w70,w14,w68],[w56,w120,w80,w5,w3,w68],[w56,w164,w80,w94,w3,w14],[w56,w80,w5,w94,w70,w14],[w56,w83,w80,w5,w94,w14],[w56,w80,w5,w94,w3,w66],[w56,w120,w80,w5,w94,w3],[w190,w80,w5,w0,w3,w14],[w56,w278,w80,w5,w3,w14],[w56,w80,w5,w0,w3,w349],[w56,w80,w5,w279,w3,w14],[w56,w80,w5,w0,w183,w14],[w80,w94,w0,w162,w3,w14],[w164,w83,w80,w0,w14],[w164,w80,w0,w3,w14,w66],[w80,w5,w0,w70,w14,w66],[w83,w80,w5,w0,w14,w66],[w83,w120,w80,w5,w0,w14],[w63,w80,w94,w0,w3,w14],[w175,w5,w0,w3,w14,w66],[w281,w5,w0,w3,w14,w66],[w63,w80,w0,w3,w14,w66],[w80,w5,w0,w3,w282,w14],[w171,w80,w5,w94,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_79 : LevelN true s14_T 5 s14_d_5_79 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 75 [17294631427159948687,16069409580281761837,1165855072230895618,17346299098771489503,16077282436398657581,16104082680405950351,11457245610287497201,16085600282331852272,2161367254386544642,16117530403729791987,3310499627137988098,17888348254549027632,12353424300682742450,4908343533502316331,773952]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_80 : List (List Nat) := [[w574,w80,w94,w0,w3,w14],[w198,w46,w80,w0,w3,w14],[w80,w5,w303,w14,w47,w68],[w284,w171,w5,w3,w14,w68],[w285,w171,w5,w3,w14,w68],[w286,w171,w80,w5,w3,w14],[w269,w171,w80,w5,w3,w14],[w629,w80,w5,w0,w14,w68],[w80,w5,w0,w3,w283,w14],[w879,w5,w0,w3,w14,w176],[w46,w80,w0,w3,w14,w176],[w80,w5,w200,w0,w170,w14],[w287,w80,w5,w0,w14],[w269,w574,w80,w0,w3,w14],[w49,w239,w5,w0,w14,w68],[w49,w80,w5,w0,w288,w14],[w196,w80,w0,w3,w14,w349],[w80,w5,w289,w0,w3,w14],[w80,w5,w645,w0,w3,w14],[w80,w5,w231,w0,w111,w14],[w140,w80,w5,w231,w0,w14],[w195,w80,w0,w183,w14],[w5,w880,w881,w3,w14,w68],[w5,w882,w0,w3,w883,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_80 : LevelN true s14_T 5 s14_d_5_80 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 46 [2160829743615762240,7214186585999214996,8409546178171892127,13547244676963912448,2157989224408402767,8575122099945664724,136]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_81 : List (List Nat) := [[w202,w5,w0,w3,w883,w68],[w336,w884,w0,w3,w14,w68],[w336,w269,w5,w882,w0,w3],[w336,w202,w269,w5,w0,w3],[w336,w5,w276,w881,w3,w14],[w5,w0,w3,w883,w885,w68],[w886,w5,w0,w3,w883,w68],[w5,w880,w353,w3,w14,w68],[w5,w0,w3,w92,w885,w68],[w340,w5,w353,w3,w14,w68],[w336,w313,w0,w3,w14,w68],[w336,w63,w0,w3,w14,w68],[w336,w56,w886,w5,w3,w68],[w336,w309,w353,w3,w14,w68],[w336,w5,w276,w353,w3,w14],[w62,w5,w353,w0,w887,w14],[w313,w353,w0,w3,w14,w68],[w5,w353,w0,w888,w14,w68],[w270,w5,w353,w0,w3,w14],[w5,w351,w0,w3,w885,w68],[w63,w353,w0,w3,w14,w68],[w889,w5,w0,w3,w885,w68],[w56,w5,w353,w3,w885,w68],[w63,w0,w3,w14,w885,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_81 : LevelN true s14_T 5 s14_d_5_81 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 20 [12878327766967878955,3312963632836566865,16081158198157041584,37357730818]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_82 : List (List Nat) := [[w5,w220,w0,w3,w885,w68],[w56,w5,w0,w3,w885,w68],[w5,w0,w3,w14,w122,w885],[w890,w5,w0,w3,w14,w885],[w889,w886,w5,w0,w3,w68],[w889,w5,w880,w3,w14,w68],[w56,w886,w5,w353,w3,w68],[w56,w886,w5,w3,w68],[w360,w353,w0,w3,w14,w68],[w5,w353,w0,w84,w14,w68],[w309,w353,w3,w14,w68],[w891,w5,w353,w3,w14,w68],[w56,w5,w353,w170,w3,w14],[w62,w56,w5,w353,w3,w14],[w5,w892,w0,w3,w14,w68],[w893,w5,w0,w3,w14,w68],[w5,w200,w353,w3,w14,w68],[w5,w353,w0,w170,w14,w47],[w5,w353,w0,w3,w14,w512],[w5,w0,w894,w3,w14,w68],[w5,w895,w0,w3,w14,w68],[w5,w43,w353,w3,w14,w68],[w5,w353,w0,w3,w288,w14],[w62,w41,w5,w353,w0,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_82 : LevelN true s14_T 5 s14_d_5_82 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 26 [13475578593552313227,70926544225284274,3313808061108188772,17308766373600]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_83 : List (List Nat) := [[w671,w5,w353,w3,w14,w68],[w5,w276,w353,w3,w14,w68],[w5,w353,w0,w182,w14,w68],[w336,w5,w0,w3,w883,w66],[w5,w0,w3,w896,w14,w68],[w897,w5,w0,w3,w14,w68],[w5,w0,w3,w55,w14,w883],[w5,w0,w84,w14,w883,w68],[w309,w0,w3,w14,w883,w68],[w5,w880,w3,w14,w323,w68],[w274,w5,w0,w14,w883,w68],[w5,w0,w3,w14,w883,w122],[w56,w5,w880,w3,w14,w68],[w5,w880,w3,w14,w898,w68],[w373,w0,w3,w14,w883,w68],[w899,w5,w0,w14,w883,w68],[w889,w900,w5,w3,w14,w68],[w5,w0,w70,w14,w883,w68],[w5,w0,w3,w883,w66,w68],[w120,w5,w0,w3,w883,w68],[w5,w0,w3,w883,w768,w68],[w5,w769,w0,w3,w883,w68],[w5,w0,w3,w14,w883,w512],[w336,w340,w5,w94,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_83 : LevelN true s14_T 5 s14_d_5_83 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 9 [3314371008291089195,45624304]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_84 : List (List Nat) := [[w336,w5,w0,w3,w92,w66],[w340,w7,w5,w3,w14,w68],[w340,w5,w94,w3,w14,w68],[w5,w0,w70,w92,w14,w68],[w5,w0,w3,w92,w66,w68],[w5,w94,w0,w70,w92,w14],[w83,w5,w94,w0,w92,w14],[w5,w94,w0,w3,w92,w66],[w5,w0,w3,w92,w66],[w5,w0,w182,w92,w14,w68],[w269,w5,w0,w182,w92,w14],[w269,w5,w0,w183,w92,w14],[w56,w5,w3,w356,w14,w68],[w62,w5,w0,w356,w14],[w5,w0,w3,w14,w901,w68],[w269,w5,w0,w3,w356,w14],[w336,w62,w56,w5,w44,w14],[w336,w56,w5,w3,w55,w14],[w336,w5,w0,w81,w14],[w336,w5,w0,w44,w14,w357],[w336,w62,w5,w0,w33,w14],[w5,w0,w3,w902,w14,w68],[w336,w359,w0,w3,w14,w68],[w336,w387,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_84 : LevelN true s14_T 5 s14_d_5_84 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 60 [84992364810990259,17371192045423570416,1359859685893791619,17587365046573411825,16072790798253117741,3311957381445957394,13314631576557682817,18088426975716569170,1359947646797609830,3312409701620198906,177]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_85 : List (List Nat) := [[w336,w389,w5,w0,w3,w14],[w336,w5,w0,w3,w14,w97],[w336,w5,w0,w3,w388,w14],[w5,w0,w3,w14,w903,w68],[w5,w0,w3,w904,w14,w68],[w336,w905,w5,w0,w3,w14],[w336,w56,w5,w3,w267,w14],[w336,w5,w0,w3,w14,w268],[w336,w56,w7,w5,w170,w14],[w56,w5,w906,w3,w14,w68],[w5,w906,w0,w84,w14,w68],[w168,w5,w906,w0,w14,w68],[w5,w906,w3,w14,w323,w68],[w5,w906,w94,w0,w3,w14],[w198,w5,w906,w0,w3,w14],[w907,w5,w0,w84,w14,w68],[w336,w56,w360,w3,w14,w68],[w336,w360,w0,w84,w14,w68],[w336,w360,w168,w0,w14,w68],[w336,w360,w0,w3,w14,w272],[w336,w360,w270,w0,w3,w14],[w360,w313,w0,w3,w14,w68],[w336,w360,w0,w3,w14,w908],[w336,w360,w0,w224,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_85 : LevelN true s14_T 5 s14_d_5_85 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 13 [17915848940817920160,743345996077]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_86 : List (List Nat) := [[w336,w360,w3,w14,w323,w68],[w336,w360,w94,w0,w3,w14],[w336,w198,w360,w0,w3,w14],[w336,w360,w0,w170,w3,w14],[w336,w62,w360,w0,w3,w14],[w336,w360,w0,w3,w14,w176],[w336,w269,w360,w0,w3,w14],[w336,w56,w5,w84,w14,w68],[w336,w56,w270,w5,w3,w14],[w336,w5,w0,w84,w14,w272],[w336,w270,w5,w0,w84,w14],[w336,w5,w84,w14,w323,w68],[w336,w5,w94,w0,w84,w14],[w336,w198,w5,w0,w84,w14],[w336,w5,w0,w84,w14,w176],[w336,w269,w5,w0,w84,w14],[w336,w168,w270,w5,w0,w14],[w270,w909,w5,w0,w3,w14],[w336,w270,w5,w3,w14,w323],[w336,w413,w5,w3,w14,w68],[w336,w83,w5,w220,w0,w14],[w336,w5,w220,w0,w3,w66],[w336,w5,w220,w0,w3,w403],[w336,w5,w0,w3,w273,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_86 : LevelN true s14_T 5 s14_d_5_86 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 18 [2512992296934498075,17416547519254471856,1359928904591647021,15805950]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_87 : List (List Nat) := [[w336,w5,w220,w0,w3,w349],[w336,w5,w910,w0,w3,w14],[w336,w911,w5,w0,w3,w14],[w336,w5,w0,w271,w3,w14],[w336,w5,w220,w0,w183,w14],[w5,w0,w3,w14,w363,w176],[w269,w5,w0,w3,w14,w363],[w336,w309,w0,w3,w14,w176],[w336,w269,w309,w0,w3,w14],[w336,w5,w70,w14,w323,w68],[w336,w5,w94,w70,w14,w323],[w336,w83,w5,w94,w14,w323],[w336,w421,w5,w94,w3,w14],[w336,w274,w5,w0,w14,w176],[w336,w269,w274,w5,w0,w14],[w336,w5,w231,w3,w14,w323],[w336,w5,w276,w3,w14,w323],[w336,w56,w5,w276,w3,w14],[w336,w56,w5,w0,w188,w14],[w336,w56,w5,w0,w3,w66],[w380,w364,w5,w0,w3,w14],[w336,w380,w5,w276,w3,w14],[w336,w380,w5,w0,w187,w14],[w336,w380,w5,w0,w188,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_87 : LevelN true s14_T 5 s14_d_5_87 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 27 [17375695985199555295,11583173728982311213,3310156850346074847,16091974930385788722,1378743842]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_88 : List (List Nat) := [[w336,w380,w5,w0,w3,w66],[w336,w56,w5,w231,w3,w14],[w336,w56,w5,w0,w3,w403],[w56,w912,w5,w3,w14,w68],[w336,w56,w5,w275,w3,w14],[w336,w56,w39,w5,w3,w176],[w336,w56,w83,w5,w0,w14],[w336,w56,w5,w70,w14,w68],[w336,w56,w120,w5,w3,w68],[w336,w56,w5,w94,w70,w14],[w336,w56,w83,w5,w94,w14],[w336,w56,w5,w94,w3,w66],[w336,w56,w120,w5,w94,w3],[w336,w190,w5,w0,w3,w14],[w336,w56,w278,w5,w3,w14],[w336,w56,w5,w0,w3,w349],[w336,w382,w5,w0,w3,w14],[w336,w56,w5,w279,w3,w14],[w336,w56,w5,w0,w183,w14],[w336,w5,w0,w275,w116,w14],[w336,w439,w5,w0,w275,w14],[w336,w269,w5,w0,w70,w14],[w336,w5,w0,w3,w127,w66],[w336,w269,w5,w0,w3,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_88 : LevelN true s14_T 5 s14_d_5_88 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 13 [3310271267771654879,2512852658874933122,3313280294755102728,194]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_89 : List (List Nat) := [[w336,w671,w5,w94,w3,w14],[w336,w5,w276,w94,w3,w14],[w336,w5,w94,w0,w182,w14],[w5,w94,w0,w367,w70,w14],[w336,w5,w0,w70,w14,w66],[w336,w380,w5,w0,w70,w14],[w336,w5,w94,w72,w70,w14],[w913,w5,w94,w0,w3,w14],[w336,w83,w5,w444,w0,w14],[w336,w83,w5,w0,w14,w66],[w336,w380,w83,w5,w0,w14],[w336,w83,w120,w5,w0,w14],[w5,w914,w94,w0,w3,w14],[w336,w313,w94,w0,w3,w14],[w336,w5,w94,w0,w119,w14],[w336,w5,w444,w0,w3,w66],[w336,w63,w94,w0,w3,w14],[w5,w0,w3,w14,w369,w66],[w336,w63,w0,w3,w14,w66],[w364,w5,w94,w0,w3,w14],[w336,w5,w94,w0,w187,w14],[w5,w94,w0,w3,w14,w915],[w336,w5,w916,w0,w3,w14],[w336,w690,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_89 : LevelN true s14_T 5 s14_d_5_89 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 35 [2373699231114195195,2512975804143689563,3312382330082045439,86377100668493571,158434141660521183,17380199314293404383,1359818408050266669,7074590015395933684,224]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_90 : List (List Nat) := [[w336,w5,w200,w94,w3,w14],[w917,w5,w94,w0,w3,w14],[w336,w5,w0,w529,w3,w14],[w336,w5,w918,w0,w3,w14],[w336,w5,w43,w94,w3,w14],[w5,w0,w3,w371,w14,w403],[w336,w370,w5,w0,w14,w403],[w336,w269,w5,w0,w3,w768],[w336,w269,w5,w769,w0,w3],[w336,w766,w5,w276,w3,w14],[w919,w5,w0,w3,w14,w68],[w269,w5,w0,w3,w14,w915],[w336,w5,w200,w0,w170,w14],[w336,w287,w5,w0,w14],[w336,w631,w5,w0,w3,w14],[w920,w5,w0,w3,w14,w68],[w336,w633,w5,w0,w3,w14],[w336,w41,w5,w279,w0,w14],[w336,w41,w5,w0,w14,w357],[w336,w5,w289,w0,w3,w14],[w336,w5,w645,w0,w3,w14],[w336,w5,w231,w0,w111,w14],[w365,w5,w0,w182,w14,w68],[w336,w365,w5,w0,w182,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_90 : LevelN true s14_T 5 s14_d_5_90 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 17 [17312731919391067657,18157352810586361901,11008]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_91 : List (List Nat) := [[w380,w365,w5,w0,w3,w14],[w365,w5,w276,w0,w3,w14],[w269,w365,w5,w0,w182,w14],[w365,w5,w0,w3,w182,w14],[w365,w5,w0,w182,w14],[w921,w365,w5,w0,w3,w14],[w269,w365,w5,w0,w183,w14],[w364,w269,w5,w0,w3,w14],[w336,w269,w5,w0,w187,w14],[w336,w380,w5,w0,w182,w14],[w336,w380,w5,w0,w183,w14],[w372,w269,w5,w0,w3,w14],[w336,w269,w373,w0,w3,w14],[w336,w269,w5,w0,w922,w14],[w336,w923,w5,w276,w3,w14],[w336,w5,w276,w0,w182,w14],[w336,w5,w276,w0,w183,w14],[w924,w269,w5,w0,w3,w14],[w207,w925,w0,w3,w14,w68],[w164,w5,w3,w14,w601,w68],[w374,w5,w94,w3,w14,w68],[w5,w94,w170,w14,w601],[w5,w94,w3,w127,w14,w601],[w926,w5,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_91 : LevelN true s14_T 5 s14_d_5_91 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 48 [7146632900492210911,5993718476968242672,18426533812964109808,3665792855042659117,3665683916573095353,3311287038967921082,16191335611557261475,1138]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_92 : List (List Nat) := [[w375,w5,w0,w14,w68],[w927,w5,w0,w3,w14,w68],[w928,w5,w0,w3,w14,w68],[w41,w5,w0,w14,w929,w68],[w930,w5,w0,w14,w68],[w313,w6,w0,w3,w14,w68],[w5,w6,w220,w3,w66,w68],[w56,w120,w5,w6,w3,w68],[w63,w6,w0,w3,w14,w68],[w5,w6,w0,w3,w127,w66],[w164,w5,w6,w70,w14,w68],[w931,w164,w5,w6,w14,w68],[w41,w164,w5,w6,w14,w68],[w5,w72,w3,w14,w66,w68],[w120,w5,w72,w3,w14,w68],[w52,w5,w94,w3,w14,w68],[w5,w94,w72,w170,w14],[w376,w5,w6,w94,w14,w68],[w5,w6,w70,w14,w66,w68],[w5,w6,w94,w95,w14,w68],[w63,w6,w94,w3,w14,w68],[w5,w6,w94,w170,w14,w66],[w120,w5,w6,w94,w170,w14],[w42,w5,w6,w94,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_92 : LevelN true s14_T 5 s14_d_5_92 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 91 [3461916671938398023,16108052273595025223,15217094500870569010,301177344073346554,9178375946733961951,16591860326284653601,4912847694798390272,3311364182415453690,7218689962335973476,4818662682607673099,17310547397699710455,3311187722580034605,1763]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_93 : List (List Nat) := [[w5,w94,w377,w14,w68],[w5,w6,w94,w288,w14],[w93,w5,w6,w94,w14],[w207,w5,w6,w94,w3,w14],[w269,w5,w0,w377,w14,w68],[w194,w5,w6,w0,w14,w68],[w98,w56,w32,w5,w14,w68],[w56,w49,w32,w5,w14,w68],[w62,w56,w32,w5,w14,w68],[w32,w5,w0,w14,w357,w68],[w932,w5,w0,w3,w14,w68],[w671,w32,w5,w3,w14,w68],[w933,w5,w0,w3,w14,w68],[w32,w58,w0,w3,w14,w68],[w934,w5,w0,w3,w14,w68],[w32,w5,w146,w3,w14,w68],[w935,w5,w0,w3,w14,w68],[w32,w195,w0,w3,w14,w68],[w56,w5,w3,w936,w14,w68],[w297,w98,w5,w44,w14,w68],[w297,w5,w3,w833,w14,w68],[w297,w56,w5,w3,w55,w14],[w56,w5,w327,w14,w68],[w56,w5,w44,w14,w68,w379]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_93 : LevelN true s14_T 5 s14_d_5_93 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 81 [19338230896975691,3311183952306962612,23929772146968212,3213873562491659,12682330083023624971,10677466677816001456,13070781817654665396,16114084263104285520,17647951009458207298,52661564461]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_94 : List (List Nat) := [[w98,w380,w5,w44,w14,w68],[w98,w56,w5,w55,w14,w68],[w98,w56,w5,w55,w14],[w380,w5,w3,w833,w14,w68],[w56,w937,w5,w3,w14,w68],[w62,w56,w5,w833,w14,w68],[w56,w938,w5,w3,w14,w68],[w56,w5,w3,w939,w14,w68],[w380,w56,w5,w3,w55,w14],[w56,w158,w3,w44,w14,w68],[w56,w5,w3,w940,w14,w68],[w126,w56,w5,w3,w55,w14],[w56,w5,w265,w14,w68],[w56,w5,w44,w14,w68,w381],[w56,w49,w5,w55,w14,w68],[w56,w49,w5,w55,w14],[w382,w56,w5,w44,w14,w68],[w56,w5,w81,w14,w68],[w56,w5,w44,w14,w357,w68],[w62,w56,w5,w33,w14,w68],[w62,w56,w5,w55,w14,w68],[w62,w56,w5,w55,w14],[w56,w359,w5,w3,w14,w68],[w56,w387,w5,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_94 : LevelN true s14_T 5 s14_d_5_94 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 106 [4818653976416497140,3311342753857855387,3310350522490178020,3314545830106762196,10665981804377541620,6058799385687547755,4914283967648443898,3310799794953088779,10500464885477072693,17344568626383175744,373219005711768093,801077574412611065,5971563000521683423,16088044597951147511,9596594963871668562,2674568987574662217,13570154596473614815,1]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_95 : List (List Nat) := [[w56,w90,w5,w3,w14,w68],[w56,w5,w3,w55,w97,w68],[w56,w121,w5,w3,w55,w68],[w56,w121,w5,w3,w68],[w56,w5,w3,w55,w14,w176],[w56,w269,w5,w3,w55,w14],[w56,w79,w5,w3,w55,w14],[w56,w90,w5,w3,w55,w14],[w56,w5,w3,w55,w14,w97],[w56,w5,w3,w55,w97],[w56,w389,w5,w3,w55,w14],[w56,w121,w5,w3,w55],[w56,w58,w3,w44,w14,w68],[w56,w5,w3,w266,w14,w68],[w56,w5,w3,w388,w14,w68],[w269,w5,w0,w265,w14,w68],[w5,w386,w44,w14,w68],[w5,w0,w33,w14,w68,w381],[w5,w0,w55,w14,w381],[w5,w0,w99,w14,w68],[w269,w5,w0,w44,w14,w381],[w49,w359,w5,w0,w14,w68],[w49,w387,w5,w0,w14,w68],[w5,w0,w55,w99,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_95 : LevelN true s14_T 5 s14_d_5_95 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 142 [3313051594607424795,17418607102354726869,16119805805730968845,3310622779705965650,10749524210362489829,6431625440807310047,4980401403305366555,2159650891289721503,7124455114438532971,16072102788765786019,7124506641444241218,6209888166701575665,3600455139337855711,12734036657145860831,834905314984114496,16124344598286789390,16963182883482679906,11076090860634291897,16120122437932559856,658983471907827042,1062487087955862239,17296365967902310635,2010344858566256173,3772132854]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_96 : List (List Nat) := [[w49,w90,w5,w0,w14,w68],[w49,w269,w5,w0,w55,w14],[w5,w0,w55,w99,w14],[w49,w79,w5,w0,w55,w14],[w49,w90,w5,w0,w55,w14],[w49,w5,w0,w55,w14,w97],[w49,w389,w5,w0,w55,w14],[w49,w5,w0,w388,w14,w68],[w5,w0,w33,w14,w357,w68],[w5,w0,w358,w14,w68],[w5,w0,w55,w14,w357],[w5,w0,w33,w358,w14,w68],[w62,w359,w5,w0,w14,w68],[w62,w121,w5,w0,w14,w68],[w62,w90,w5,w0,w55,w14],[w62,w90,w5,w0,w14],[w62,w5,w0,w55,w14,w97],[w62,w121,w5,w0,w55,w14],[w941,w5,w0,w3,w14,w68],[w941,w0,w3,w14,w68],[w942,w5,w0,w3,w14,w68],[w58,w0,w3,w33,w14,w68],[w943,w5,w0,w3,w14,w68],[w761,w944,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_96 : LevelN true s14_T 5 s14_d_5_96 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 117 [7954165110818076395,10024438077594528539,10379779951219833097,8277360126198043359,7286259804948788834,16070557806548344811,16070544780789470322,17634195509832888946,8277417606784852269,460691771116150677,7257182660535181200,13741807058545103583,16999957783922552319,453637804463403487,5406207611856384735,1953167007622029060,14461201032936534200,8]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_97 : List (List Nat) := [[w945,w5,w0,w3,w14,w68],[w761,w58,w0,w3,w14,w68],[w5,w0,w3,w14,w946,w68],[w90,w5,w0,w3,w14,w176],[w269,w90,w5,w0,w3,w14],[w54,w0,w3,w55,w14,w68],[w54,w5,w0,w3,w14,w68],[w54,w0,w3,w14,w97,w68],[w54,w0,w3,w14,w68],[w385,w0,w3,w14,w97,w68],[w383,w5,w0,w3,w14,w68],[w207,w5,w0,w3,w55,w14],[w671,w5,w3,w55,w14],[w58,w5,w0,w3,w55,w14],[w58,w0,w3,w55,w14],[w480,w5,w0,w3,w55,w14],[w5,w146,w3,w55,w14],[w195,w5,w0,w3,w55,w14],[w5,w0,w3,w55,w14,w384],[w79,w5,w0,w3,w14,w97],[w5,w0,w3,w55,w14,w946],[w90,w5,w0,w3,w14,w97],[w389,w90,w5,w0,w3,w14],[w941,w5,w0,w3,w55,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_97 : LevelN true s14_T 5 s14_d_5_97 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 65 [14795133998950194682,10055284711077312712,6125089058359999116,13898366863350107016,12721552733956442888,794275449059469040,12056662894414002368,3314000475081237215,16509734]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_98 : List (List Nat) := [[w941,w0,w3,w55,w14],[w54,w5,w0,w3,w55,w14],[w54,w0,w3,w55,w14,w97],[w54,w0,w3,w55,w14],[w385,w0,w3,w55,w14,w97],[w101,w5,w0,w55,w14,w97],[w943,w5,w0,w3,w55,w14],[w383,w5,w0,w3,w55,w14],[w5,w0,w3,w947,w14,w68],[w933,w58,w0,w3,w14,w68],[w948,w5,w0,w3,w14,w68],[w949,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w950,w68],[w56,w951,w5,w3,w14,w68],[w253,w951,w5,w0,w3,w14],[w207,w952,w0,w3,w14,w68],[w671,w952,w5,w3,w14,w68],[w952,w58,w0,w3,w14,w68],[w952,w5,w146,w3,w14,w68],[w5,w0,w3,w127,w392,w176],[w58,w0,w3,w14,w392,w68],[w5,w0,w3,w14,w393,w176],[w5,w146,w3,w14,w392,w68],[w253,w269,w5,w0,w3,w392]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_98 : LevelN true s14_T 5 s14_d_5_98 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 63 [13294873181061597963,11845275189083078832,16108381006528340703,3310401572634671218,10117105634414616374,16959278761612964575,18354265110164370143,9418693171017123373,10130616423141818553,166223568073439]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_99 : List (List Nat) := [[w953,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w393,w954],[w56,w955,w5,w3,w14,w68],[w56,w905,w5,w3,w14,w68],[w56,w5,w3,w394,w68,w176],[w956,w5,w0,w3,w14,w68],[w58,w0,w3,w394,w14,w68],[w5,w0,w3,w14,w957,w68],[w56,w958,w5,w3,w14,w68],[w959,w5,w0,w3,w14,w68],[w960,w5,w0,w3,w14,w68],[w615,w7,w5,w3,w14,w68],[w7,w5,w3,w127,w323,w176],[w7,w58,w3,w14,w323,w68],[w7,w5,w3,w14,w420,w68],[w56,w7,w5,w3,w66,w68],[w56,w7,w120,w5,w3,w68],[w56,w7,w5,w3,w403,w68],[w380,w171,w5,w3,w14,w68],[w56,w286,w5,w3,w14,w68],[w56,w961,w7,w5,w14,w68],[w56,w7,w962,w5,w14,w68],[w56,w7,w158,w3,w14,w68],[w56,w40,w7,w5,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_99 : LevelN true s14_T 5 s14_d_5_99 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 20 [3310347134116675513,12988439355410546871,2816]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_100 : List (List Nat) := [[w56,w7,w770,w5,w14,w68],[w56,w199,w7,w5,w14,w68],[w56,w7,w93,w5,w68],[w56,w7,w58,w3,w14,w68],[w7,w63,w0,w3,w14,w68],[w7,w395,w5,w0,w14,w68],[w391,w7,w5,w0,w3,w14],[w963,w58,w0,w3,w14,w68],[w34,w5,w72,w14,w68],[w181,w34,w5,w0,w14,w68],[w964,w5,w0,w3,w14,w68],[w207,w34,w0,w3,w14,w68],[w965,w5,w0,w3,w14,w68],[w34,w195,w0,w3,w14,w68],[w164,w5,w3,w14,w105,w68],[w5,w94,w70,w14,w105,w68],[w5,w94,w3,w105,w66,w68],[w120,w5,w94,w3,w105,w68],[w5,w94,w3,w14,w966,w68],[w967,w5,w94,w3,w14,w68],[w968,w5,w0,w3,w14,w68],[w969,w5,w0,w3,w14,w68],[w396,w5,w0,w14,w47,w68],[w396,w5,w0,w14,w68,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_100 : LevelN true s14_T 5 s14_d_5_100 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 44 [16071973312979394315,16133914748065353074,124256770442787954,17600069609444996704,16092775371863201053,418978663781757377,9430257206364832479,674100688]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_101 : List (List Nat) := [[w970,w5,w0,w3,w14,w68],[w971,w5,w0,w3,w14,w68],[w5,w72,w35,w14,w68],[w292,w5,w0,w35,w14,w68],[w292,w5,w0,w14,w68],[w181,w5,w0,w35,w14,w68],[w5,w0,w35,w972,w14,w68],[w5,w0,w972,w14,w68],[w5,w0,w35,w14,w357,w68],[w207,w5,w0,w763,w3,w14],[w164,w5,w3,w106,w14,w68],[w5,w3,w106,w14,w66,w68],[w62,w5,w94,w106,w14],[w164,w11,w5,w70,w14,w68],[w164,w11,w5,w14,w47,w68],[w11,w5,w70,w14,w66,w68],[w11,w120,w5,w70,w14,w68],[w133,w11,w5,w94,w14,w68],[w11,w63,w94,w3,w14,w68],[w62,w11,w5,w94,w14,w66],[w62,w11,w120,w5,w94,w14],[w207,w11,w5,w94,w3,w14],[w614,w5,w0,w14,w47,w68],[w181,w292,w5,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_101 : LevelN true s14_T 5 s14_d_5_101 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 65 [2157962166382645727,13969948288728983084,12948693572815097347,376974355956510206,18103142489284064180,16073191898033894111,589391409614009730,9430370691253284336,8659847600940789235,12948710362461799135,51]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_102 : List (List Nat) := [[w5,w0,w973,w14,w357,w68],[w5,w0,w973,w14,w68],[w974,w5,w0,w3,w14,w68],[w5,w975,w0,w3,w14,w68],[w5,w0,w75,w14,w68,w272],[w51,w562,w5,w220,w0,w68],[w270,w562,w5,w0,w14,w68],[w5,w0,w84,w14,w68,w564],[w168,w227,w5,w0,w14,w68],[w976,w5,w0,w84,w14,w68],[w168,w5,w977,w0,w14,w68],[w360,w168,w5,w0,w14,w68],[w5,w0,w84,w14,w68,w908],[w270,w5,w0,w3,w14,w908],[w56,w5,w224,w3,w14,w68],[w168,w5,w0,w224,w14,w68],[w5,w0,w224,w3,w14,w272],[w56,w360,w5,w84,w14,w68],[w56,w360,w168,w5,w14,w68],[w171,w360,w5,w3,w14,w68],[w360,w978,w0,w3,w14,w68],[w360,w978,w0,w84,w14,w68],[w360,w5,w84,w14,w323,w68],[w360,w5,w43,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_102 : LevelN true s14_T 5 s14_d_5_102 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 27 [7562019980853512087,16509617562396258740,7111666613655182196]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_103 : List (List Nat) := [[w360,w979,w0,w3,w14,w68],[w168,w980,w5,w0,w14,w68],[w360,w168,w981,w0,w14,w68],[w360,w168,w979,w0,w14,w68],[w360,w168,w10,w0,w14,w68],[w360,w168,w0,w14,w68,w954],[w360,w168,w5,w14,w323,w68],[w671,w360,w5,w3,w14,w68],[w360,w5,w0,w119,w14,w68],[w360,w489,w5,w0,w14,w68],[w360,w120,w5,w0,w3,w68],[w360,w661,w0,w3,w14,w68],[w360,w5,w146,w3,w14,w68],[w360,w5,w0,w846,w14,w68],[w360,w5,w0,w847,w14,w68],[w360,w982,w0,w3,w14,w68],[w360,w413,w5,w3,w14,w68],[w983,w5,w0,w984,w14,w68],[w360,w5,w796,w3,w14,w68],[w985,w5,w0,w986,w14,w68],[w223,w5,w0,w3,w14,w908],[w907,w5,w0,w224,w3,w14],[w219,w360,w5,w3,w14,w68],[w360,w5,w0,w987,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_103 : LevelN true s14_T 5 s14_d_5_103 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 22 [12118607951390786603,17487953557892215219,14424461721050003501,829700211423]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_104 : List (List Nat) := [[w361,w360,w5,w0,w14,w68],[w204,w360,w5,w0,w3,w68],[w164,w360,w0,w3,w14,w68],[w360,w5,w0,w70,w14,w68],[w360,w83,w5,w0,w14,w68],[w360,w5,w0,w3,w66,w68],[w360,w46,w0,w3,w14,w68],[w360,w574,w0,w3,w14,w68],[w5,w0,w3,w988,w14,w68],[w989,w5,w0,w3,w14,w68],[w199,w360,w0,w3,w14,w68],[w360,w5,w0,w3,w349,w68],[w93,w360,w5,w0,w3,w68],[w990,w5,w0,w3,w14,w68],[w5,w0,w991,w3,w14,w68],[w360,w5,w72,w3,w14,w68],[w360,w992,w0,w3,w14,w68],[w207,w360,w0,w3,w14,w68],[w360,w58,w0,w3,w14,w68],[w360,w5,w0,w500,w14,w68],[w360,w5,w0,w123,w14,w68],[w993,w5,w0,w3,w14,w68],[w360,w195,w0,w3,w14,w68],[w360,w5,w0,w182,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_104 : LevelN true s14_T 5 s14_d_5_104 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 17 [17378825894106043103,13287314357033839403,2824978]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_105 : List (List Nat) := [[w360,w5,w0,w183,w14,w68],[w380,w168,w5,w0,w14,w68],[w158,w220,w0,w3,w14,w68],[w126,w5,w0,w84,w14,w68],[w56,w10,w5,w84,w14,w68],[w56,w5,w94,w84,w14,w68],[w198,w56,w5,w84,w14,w68],[w56,w168,w5,w94,w14,w68],[w56,w5,w231,w3,w14,w68],[w56,w5,w276,w3,w14,w68],[w56,w270,w5,w94,w3,w14],[w56,w5,w220,w70,w14,w68],[w56,w83,w5,w220,w14,w68],[w56,w5,w220,w3,w66,w68],[w56,w5,w220,w3,w403,w68],[w297,w56,w5,w84,w14,w68],[w56,w5,w220,w187,w14,w68],[w56,w5,w220,w188,w14,w68],[w380,w56,w5,w84,w14,w68],[w56,w158,w220,w3,w14,w68],[w126,w56,w5,w84,w14,w68],[w56,w168,w5,w84,w14,w68],[w56,w5,w994,w84,w14,w68],[w56,w5,w84,w14,w68,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_105 : LevelN true s14_T 5 s14_d_5_105 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 49 [17703887827059679967,12732167090851272749,661450466017861441,12804494787798969840,16080434454708827233,3774216663431249794,17883213934081626847,4120218145761340914,1014714372831]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_106 : List (List Nat) := [[w56,w270,w5,w84,w14,w68],[w299,w56,w5,w84,w14,w68],[w56,w5,w84,w14,w296,w68],[w56,w5,w84,w14,w68,w954],[w56,w225,w5,w84,w14,w68],[w56,w5,w84,w14,w68,w176],[w56,w269,w5,w84,w14,w68],[w56,w168,w270,w5,w14,w68],[w56,w313,w5,w3,w14,w68],[w56,w313,w3,w14,w68],[w56,w120,w5,w3,w68],[w56,w270,w5,w3,w14,w68],[w56,w982,w5,w3,w14,w68],[w56,w5,w3,w273,w14,w68],[w56,w5,w220,w3,w349,w68],[w52,w5,w220,w3,w14,w68],[w56,w415,w5,w3,w14,w68],[w56,w5,w910,w3,w14,w68],[w56,w58,w220,w3,w14,w68],[w56,w911,w5,w3,w14,w68],[w56,w5,w271,w3,w14,w68],[w56,w5,w220,w182,w14,w68],[w56,w5,w220,w183,w14,w68],[w56,w5,w94,w70,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_106 : LevelN true s14_T 5 s14_d_5_106 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 45 [3310636940197266143,17839566568172751705,11037756789832255789,17415902800579826399,12803935634596760441,3310784843858858225,2235846858622929817,4859]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_107 : List (List Nat) := [[w56,w83,w5,w94,w14,w68],[w56,w5,w94,w3,w66,w68],[w56,w120,w5,w94,w3,w68],[w995,w5,w0,w84,w14,w68],[w171,w270,w5,w3,w14,w68],[w168,w270,w5,w0,w14,w68],[w5,w0,w84,w14,w68,w996],[w997,w5,w0,w14,w68],[w5,w0,w3,w998,w14,w68],[w168,w978,w5,w0,w14,w68],[w979,w5,w0,w84,w14,w68],[w5,w0,w84,w14,w68,w999],[w168,w5,w0,w1000,w14,w68],[w5,w0,w3,w1000,w14,w272],[w5,w0,w3,w334,w14,w68],[w5,w0,w273,w84,w14,w68],[w5,w220,w0,w84,w349,w68],[w313,w5,w0,w84,w14,w68],[w313,w0,w84,w14,w68],[w671,w5,w84,w14,w68],[w661,w5,w0,w84,w14,w68],[w5,w84,w14,w323,w68,w272],[w5,w94,w0,w84,w14,w272],[w198,w5,w0,w84,w14,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_107 : LevelN true s14_T 5 s14_d_5_107 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 26 [1365077903938428736,7147689480423586847,27496879299965727]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_108 : List (List Nat) := [[w5,w231,w0,w84,w14,w68],[w5,w0,w1000,w84,w14,w272],[w1001,w5,w0,w84,w14,w272],[w1002,w5,w0,w84,w14,w68],[w5,w146,w84,w14,w68],[w5,w0,w334,w84,w14,w68],[w5,w0,w334,w14,w68],[w5,w0,w84,w14,w68,w272],[w982,w5,w0,w84,w14,w68],[w5,w276,w0,w84,w14,w68],[w270,w5,w84,w14,w323,w68],[w198,w270,w5,w0,w84,w14],[w413,w5,w84,w14,w68],[w1003,w5,w220,w0,w14,w68],[w5,w220,w0,w84,w66,w68],[w5,w220,w0,w84,w403,w68],[w58,w220,w0,w84,w14,w68],[w911,w5,w0,w84,w14,w68],[w5,w0,w271,w84,w14,w68],[w5,w220,w0,w358,w14,w68],[w5,w84,w14,w323,w68,w176],[w269,w5,w84,w14,w323,w68],[w164,w5,w0,w84,w14,w68],[w5,w0,w84,w14,w66,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_108 : LevelN true s14_T 5 s14_d_5_108 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 38 [16076518388539700790,5405323289146013889,17335164172719002335,3311118991264618797,16094662173539045369,67850114]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_109 : List (List Nat) := [[w563,w5,w0,w84,w14,w68],[w5,w0,w84,w14,w403,w68],[w207,w5,w0,w84,w14,w68],[w58,w5,w0,w84,w14,w68],[w58,w0,w84,w14,w68,w176],[w58,w0,w84,w14,w68],[w208,w0,w84,w14,w68,w176],[w480,w5,w0,w84,w14,w68],[w5,w0,w331,w14,w68],[w195,w5,w0,w84,w14,w68],[w168,w1004,w5,w0,w14,w68],[w168,w5,w0,w1005,w14,w68],[w270,w5,w0,w3,w14,w999],[w5,w220,w386,w3,w14,w68],[w168,w5,w1006,w220,w14,w68],[w1007,w168,w5,w220,w0,w68],[w168,w5,w220,w0,w471,w14],[w472,w168,w5,w220,w0,w14],[w313,w168,w0,w3,w14,w68],[w168,w415,w5,w0,w14,w68],[w168,w5,w220,w72,w14,w68],[w168,w398,w5,w220,w14,w68],[w168,w5,w1008,w220,w0,w14],[w399,w168,w5,w220,w0,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_109 : LevelN true s14_T 5 s14_d_5_109 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 39 [17955277444604793567,6637727167936041695,17417419886842026779,7233241555293051437,13094641287014932494,176349045]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_110 : List (List Nat) := [[w168,w270,w5,w0,w14,w999],[w168,w5,w220,w386,w14,w68],[w168,w270,w5,w0,w1009,w14],[w168,w5,w220,w0,w402,w68],[w168,w1010,w5,w0,w14,w68],[w168,w1011,w5,w0,w14,w68],[w406,w168,w5,w220,w0,w68],[w1012,w5,w220,w0,w14,w68],[w168,w5,w0,w293,w14,w68],[w168,w294,w5,w220,w14,w68],[w168,w5,w220,w0,w408,w68],[w168,w5,w0,w334,w14,w68],[w313,w168,w5,w0,w14,w68],[w313,w168,w0,w14,w68],[w168,w982,w5,w0,w14,w68],[w168,w5,w276,w0,w14,w68],[w168,w270,w5,w14,w323,w68],[w168,w270,w5,w94,w0,w14],[w198,w168,w270,w5,w0,w14],[w168,w413,w5,w14,w68],[w5,w220,w0,w404,w14,w68],[w168,w5,w220,w0,w66,w68],[w168,w5,w220,w0,w403,w68],[w168,w58,w220,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_110 : LevelN true s14_T 5 s14_d_5_110 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 39 [8298495772296651487,6590161663736176667,11249413214049803767,4192272573779795739,3310222800076444083,37658746682]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_111 : List (List Nat) := [[w168,w208,w220,w0,w14,w68],[w168,w911,w5,w0,w14,w68],[w292,w5,w220,w0,w14,w68],[w168,w5,w0,w271,w14,w68],[w5,w94,w0,w404,w14,w68],[w5,w0,w404,w14,w68],[w164,w168,w5,w0,w14,w68],[w168,w5,w0,w14,w66,w68],[w207,w168,w5,w0,w14,w68],[w269,w292,w5,w0,w14,w68],[w168,w195,w5,w0,w14,w68],[w313,w5,w0,w3,w14,w272],[w313,w270,w5,w0,w3,w14],[w313,w0,w3,w14,w68,w272],[w313,w0,w3,w14,w272],[w313,w270,w0,w3,w14],[w5,w0,w119,w14,w68,w272],[w166,w5,w220,w0,w3,w68],[w1013,w5,w0,w3,w14,w68],[w1013,w5,w0,w3,w14,w272],[w1013,w5,w0,w3,w14],[w0,w443,w119,w14,w68],[w671,w313,w5,w3,w14,w68],[w313,w5,w0,w119,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_111 : LevelN true s14_T 5 s14_d_5_111 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 34 [3312680014171039323,13211923011862464793,17416143097841170240,16262704695781080093,454775024]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_112 : List (List Nat) := [[w313,w489,w5,w0,w14,w68],[w313,w120,w5,w0,w3,w68],[w313,w5,w3,w14,w323,w68],[w671,w313,w3,w14,w68],[w313,w0,w119,w14,w68],[w313,w489,w0,w14,w68],[w313,w120,w0,w3,w68],[w650,w313,w0,w3,w14,w68],[w313,w416,w0,w3,w14,w68],[w1014,w313,w0,w3,w14,w68],[w313,w0,w1015,w3,w14,w68],[w313,w3,w14,w323,w68],[w49,w313,w0,w3,w14,w68],[w313,w0,w3,w14,w68,w176],[w671,w5,w119,w14,w68],[w671,w120,w5,w3,w68],[w1016,w5,w3,w14,w68],[w5,w0,w1017,w3,w14,w68],[w58,w444,w0,w3,w14,w68],[w1018,w5,w0,w3,w14,w68],[w413,w5,w3,w14,w68,w272],[w5,w94,w0,w70,w14,w272],[w5,w231,w0,w111,w14,w68],[w270,w1002,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_112 : LevelN true s14_T 5 s14_d_5_112 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 26 [16072796331227962907,12817439916288169634,17333345811397927089,53176877]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_113 : List (List Nat) := [[w270,w5,w146,w3,w14,w68],[w270,w5,w146,w3,w14],[w270,w5,w0,w847,w14,w68],[w1019,w5,w220,w0,w3,w68],[w270,w1013,w5,w0,w3,w14],[w413,w270,w5,w3,w14,w68],[w982,w5,w3,w14,w323,w68],[w982,w5,w94,w0,w3,w14],[w198,w982,w5,w0,w3,w14],[w270,w58,w0,w3,w14,w68],[w856,w270,w5,w0,w14,w68],[w164,w270,w5,w0,w3,w14],[w270,w5,w0,w3,w14,w381],[w207,w270,w5,w0,w3,w14],[w270,w5,w0,w123,w14,w68],[w270,w1018,w5,w0,w3,w14],[w270,w480,w5,w0,w3,w14],[w410,w413,w5,w3,w14,w68],[w411,w413,w5,w14,w68],[w115,w413,w5,w14,w68],[w412,w413,w5,w3,w14,w68],[w1020,w413,w5,w3,w14,w68],[w413,w5,w3,w14,w68,w176],[w269,w413,w5,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_113 : LevelN true s14_T 5 s14_d_5_113 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 19 [9956886630085832177,836031192743731012,5380163255050126484,9]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_114 : List (List Nat) := [[w58,w220,w3,w14,w323,w68],[w5,w231,w0,w70,w14,w68],[w107,w5,w94,w0,w14,w68],[w5,w220,w0,w70,w66,w68],[w120,w5,w220,w0,w70,w68],[w107,w5,w220,w0,w14,w68],[w107,w5,w0,w14,w68],[w83,w5,w220,w0,w66,w68],[w83,w120,w5,w220,w0,w68],[w5,w220,w0,w362,w14,w68],[w5,w0,w362,w14,w68],[w63,w220,w94,w0,w3,w68],[w63,w220,w0,w3,w14,w68],[w63,w5,w220,w0,w3,w68],[w63,w220,w0,w3,w66,w68],[w63,w220,w0,w3,w68],[w249,w220,w0,w3,w66,w68],[w172,w5,w220,w0,w3,w68],[w415,w5,w0,w17,w14,w68],[w5,w220,w72,w17,w14,w68],[w73,w5,w220,w0,w14,w68],[w5,w0,w273,w14,w47,w68],[w287,w5,w220,w0,w14,w68],[w58,w220,w0,w3,w47,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_114 : LevelN true s14_T 5 s14_d_5_114 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 55 [9164885346243023583,3414431869716908530,17634300733286697457,373227856035834413,3388164842709710003,11736303657256158192,17920547356070718965,10070943720458414381,2596360350484107]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_115 : List (List Nat) := [[w41,w58,w220,w0,w3,w68],[w1021,w5,w0,w3,w14,w68],[w5,w0,w273,w14,w68,w91],[w1022,w5,w0,w3,w14,w68],[w196,w5,w220,w0,w3,w68],[w395,w5,w220,w0,w3,w68],[w93,w5,w220,w0,w68,w91],[w415,w5,w0,w170,w14,w68],[w5,w220,w72,w170,w14,w68],[w1023,w5,w220,w0,w14,w68],[w211,w5,w0,w3,w14,w68],[w1024,w5,w0,w3,w14,w68],[w52,w415,w5,w3,w14,w68],[w1025,w5,w0,w3,w14,w68],[w1026,w5,w0,w3,w14,w68],[w58,w220,w0,w3,w127,w68],[w391,w5,w220,w0,w3,w68],[w911,w58,w0,w3,w14,w68],[w269,w58,w220,w0,w3,w68],[w1027,w58,w0,w3,w14,w68],[w218,w58,w220,w0,w3,w68],[w911,w208,w0,w3,w14,w68],[w1028,w5,w0,w3,w14,w68],[w5,w220,w0,w182,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_115 : LevelN true s14_T 5 s14_d_5_115 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 34 [3966314472802314416,3310342400621261535,3310385355130009115,9160404251577758987,61550181408515]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_116 : List (List Nat) := [[w253,w5,w220,w0,w182,w68],[w5,w0,w271,w182,w14,w68],[w5,w0,w271,w183,w14,w68],[w440,w5,w0,w3,w14,w68],[w5,w0,w271,w117,w14,w68],[w1029,w5,w0,w271,w14,w68],[w418,w5,w0,w3,w14,w68],[w207,w309,w0,w3,w14,w68],[w309,w5,w0,w3,w127,w176],[w309,w58,w0,w3,w14,w68],[w1030,w5,w0,w3,w14,w68],[w309,w480,w0,w3,w14,w68],[w309,w5,w146,w3,w14,w68],[w195,w309,w0,w3,w14,w68],[w309,w5,w276,w3,w14,w68],[w297,w309,w581,w3,w14,w68],[w309,w0,w3,w14,w68,w156],[w593,w309,w0,w3,w14,w68],[w297,w309,w0,w3,w68,w176],[w253,w297,w309,w0,w3,w68],[w309,w0,w3,w14,w163,w68],[w175,w309,w0,w3,w14,w176],[w417,w309,w353,w3,w14,w68],[w309,w0,w3,w14,w149,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_116 : LevelN true s14_T 5 s14_d_5_116 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 38 [5184405558772774404,797899833966902943,13061052394120970719,2052284607960194554,24195828651]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_117 : List (List Nat) := [[w417,w309,w0,w3,w14,w176],[w417,w269,w309,w0,w3,w14],[w418,w309,w0,w3,w14,w68],[w309,w0,w3,w127,w176],[w63,w309,w0,w3,w14,w68],[w63,w0,w3,w14,w68,w176],[w419,w0,w3,w14,w68,w176],[w1030,w309,w0,w3,w14,w68],[w309,w146,w3,w14,w68],[w172,w309,w0,w3,w14,w68],[w309,w276,w3,w14,w68],[w164,w5,w70,w14,w323,w68],[w164,w83,w5,w14,w323,w68],[w164,w421,w5,w3,w14,w68],[w164,w5,w94,w169,w14,w68],[w164,w5,w169,w14,w68],[w5,w70,w14,w66,w323,w68],[w120,w5,w70,w14,w323,w68],[w5,w94,w108,w14,w68],[w253,w5,w94,w70,w14,w323],[w109,w5,w94,w70,w14],[w5,w108,w14,w68],[w5,w70,w14,w323,w68,w176],[w253,w5,w70,w14,w323,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_117 : LevelN true s14_T 5 s14_d_5_117 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 115 [16089098654525028875,3312748936630942130,13348577704795835323,16192607656278175226,16071952387601052592,12797876589454867890,4295267660036550739,18132545165102240842,18425034358331203579,3411459177857694641,266765378890298289,312986703790816014,4269482843401370372,11465676127794561259,4746830285794910452,4251978006091808798,556948]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_118 : List (List Nat) := [[w83,w120,w5,w14,w323,w68],[w253,w83,w5,w94,w14,w323],[w63,w94,w3,w14,w323,w68],[w421,w5,w3,w14,w66,w68],[w5,w94,w169,w14,w66,w68],[w109,w5,w94,w3,w14,w66],[w120,w5,w94,w169,w14,w68],[w109,w120,w5,w94,w3,w14],[w166,w5,w3,w14,w323,w68],[w253,w421,w5,w94,w3,w14],[w5,w94,w169,w127,w14],[w207,w5,w94,w3,w14,w323],[w615,w5,w94,w3,w14],[w58,w94,w3,w14,w323,w68],[w5,w94,w3,w14,w420,w68],[w480,w5,w94,w3,w14,w323],[w5,w94,w3,w14,w420],[w207,w5,w0,w169,w14,w68],[w195,w5,w0,w169,w14,w68],[w207,w274,w5,w0,w14,w68],[w274,w58,w5,w0,w14,w68],[w274,w58,w0,w14,w68,w176],[w274,w58,w0,w14,w68],[w274,w208,w0,w14,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_118 : LevelN true s14_T 5 s14_d_5_118 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 75 [12889038646652027376,16069678836755475966,8948077670221871298,1784233615966285306,4254559521861583583,11253915685102204175,14041975151528333371,540168832228001113,7736108796631615474,11253915685526482955,603636605215]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_119 : List (List Nat) := [[w274,w480,w5,w0,w14,w68],[w274,w5,w146,w14,w68],[w274,w195,w5,w0,w14,w68],[w5,w416,w3,w14,w323,w68],[w207,w5,w0,w3,w323,w176],[w207,w5,w0,w3,w14,w122],[w58,w0,w3,w127,w323,w176],[w208,w0,w3,w127,w323,w176],[w5,w231,w3,w127,w323,w176],[w391,w5,w0,w3,w323,w176],[w5,w0,w3,w127,w66,w176],[w5,w0,w3,w127,w66],[w58,w5,w0,w3,w14,w122],[w58,w231,w3,w14,w323,w68],[w58,w0,w3,w14,w122,w176],[w58,w0,w3,w14,w66,w68],[w177,w58,w3,w14,w323,w68],[w63,w58,w0,w3,w14,w68],[w58,w0,w3,w14,w122,w68],[w58,w0,w3,w14,w122],[w110,w0,w3,w14,w68,w176],[w208,w231,w3,w14,w323,w68],[w208,w0,w3,w14,w122,w176],[w5,w111,w14,w323,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_119 : LevelN true s14_T 5 s14_d_5_119 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 52 [11460332780404203275,18069250481531606014,16130818528958725165,16117307714995616946,3312818999543856322,2318559896765593613,15195017239392860858,16115237224721800211,12827890970149125058,14041948566410046968,13]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_120 : List (List Nat) := [[w651,w5,w3,w14,w323,w68],[w5,w231,w111,w14,w323,w68],[w140,w5,w231,w14,w323,w68],[w1031,w5,w231,w3,w14,w68],[w422,w5,w0,w3,w14,w176],[w63,w0,w3,w14,w66,w68],[w480,w5,w0,w3,w14,w122],[w5,w146,w3,w14,w122,w68],[w5,w146,w3,w14,w122],[w195,w5,w0,w3,w14,w122],[w5,w276,w3,w14,w122],[w422,w269,w5,w0,w3,w14],[w63,w0,w3,w14,w122,w68],[w5,w0,w3,w14,w163,w122],[w5,w0,w3,w14,w853,w122],[w422,w5,w0,w3,w14,w66],[w422,w380,w5,w0,w3,w14],[w63,w5,w0,w3,w14,w122],[w63,w0,w3,w14,w122,w66],[w63,w0,w3,w14,w122],[w249,w0,w3,w14,w122,w66],[w582,w5,w0,w3,w14,w122],[w380,w5,w0,w3,w14,w156],[w56,w5,w94,w3,w14,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_120 : LevelN true s14_T 5 s14_d_5_120 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 29 [10949018213450520095,17785523622809373579,7867219051586219309,17353177567776471803,37897600301]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_121 : List (List Nat) := [[w126,w5,w0,w3,w14,w85],[w56,w5,w94,w3,w14,w85],[w297,w5,w0,w187,w14,w68],[w297,w5,w0,w188,w14,w68],[w297,w5,w0,w114,w14,w68],[w297,w623,w5,w0,w14,w68],[w56,w806,w5,w3,w14,w68],[w297,w413,w5,w3,w14,w68],[w297,w56,w164,w3,w14,w68],[w297,w56,w5,w70,w14,w68],[w297,w56,w120,w5,w3,w68],[w56,w1032,w5,w3,w14,w68],[w297,w852,w5,w3,w14,w68],[w335,w5,w200,w3,w14,w68],[w335,w5,w276,w3,w14,w68],[w335,w5,w0,w187,w14,w68],[w335,w5,w0,w188,w14,w68],[w335,w5,w0,w3,w66,w68],[w56,w335,w5,w70,w14,w68],[w335,w5,w608,w3,w14,w68],[w257,w335,w5,w3,w14,w68],[w335,w5,w0,w1033,w14,w68],[w348,w335,w5,w0,w14,w68],[w335,w5,w0,w3,w203,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_121 : LevelN true s14_T 5 s14_d_5_121 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 29 [3312910857572053311,2373601628940974205,17825774666283274975,2159179011686378797,17497011493549832319,860714791660920605]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_122 : List (List Nat) := [[w335,w5,w0,w70,w14,w68],[w83,w335,w5,w0,w14,w68],[w335,w563,w0,w3,w14,w68],[w5,w0,w3,w1034,w14,w68],[w278,w335,w5,w3,w14,w68],[w335,w5,w0,w3,w349,w68],[w1035,w5,w0,w3,w14,w68],[w335,w776,w0,w3,w14,w68],[w335,w5,w72,w3,w14,w68],[w335,w300,w0,w3,w14,w68],[w335,w58,w0,w3,w14,w68],[w335,w5,w0,w182,w14,w68],[w335,w5,w0,w183,w14,w68],[w56,w5,w1036,w3,w14,w68],[w56,w222,w5,w50,w14,w68],[w5,w0,w620,w14,w68,w379],[w380,w5,w0,w3,w14,w379],[w56,w5,w94,w3,w14,w379],[w56,w5,w386,w3,w14,w68],[w56,w5,w94,w3,w14,w1037],[w5,w0,w1038,w14,w68],[w98,w1039,w5,w0,w14,w68],[w98,w5,w94,w620,w14,w68],[w98,w5,w0,w424,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_122 : LevelN true s14_T 5 s14_d_5_122 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 31 [16131645318958543887,4827610251690143473,15173483646232255771,12672335460281988101,15199348010480]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_123 : List (List Nat) := [[w5,w0,w3,w14,w1040,w68],[w98,w5,w94,w3,w14,w432],[w98,w56,w120,w5,w3,w68],[w56,w1041,w5,w0,w14,w68],[w158,w0,w3,w620,w14,w68],[w5,w0,w3,w1042,w14,w68],[w56,w1043,w5,w3,w14,w68],[w62,w56,w5,w94,w620,w14],[w56,w5,w94,w3,w424,w14],[w1044,w56,w5,w94,w3,w14],[w56,w5,w279,w620,w14,w68],[w56,w5,w0,w427,w14,w68],[w56,w633,w5,w3,w14,w68],[w56,w5,w1045,w3,w14,w68],[w56,w5,w916,w3,w14,w68],[w56,w5,w200,w170,w14,w68],[w56,w5,w94,w3,w14,w1046],[w56,w5,w1047,w3,w14,w68],[w126,w5,w0,w3,w14,w428],[w56,w5,w94,w3,w14,w428],[w102,w961,w5,w0,w14,w68],[w102,w158,w0,w3,w14,w68],[w102,w56,w120,w5,w3,w68],[w102,w56,w5,w94,w170,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_123 : LevelN true s14_T 5 s14_d_5_123 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 37 [18243502318996872963,811369993654366384,4662381485645353695,16072834637775106482,198598530630114]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_124 : List (List Nat) := [[w56,w5,w3,w1048,w14,w68],[w56,w5,w1049,w3,w14,w68],[w52,w5,w0,w841,w14,w68],[w56,w5,w72,w841,w14,w68],[w380,w158,w0,w3,w14,w68],[w126,w5,w0,w187,w14,w68],[w56,w5,w276,w187,w14,w68],[w56,w5,w276,w188,w14,w68],[w56,w5,w276,w3,w66,w68],[w380,w5,w276,w3,w14,w437],[w56,w256,w5,w3,w14,w68],[w56,w5,w0,w187,w66,w68],[w380,w5,w0,w187,w14,w437],[w5,w0,w187,w14,w68,w437],[w56,w5,w94,w187,w14,w68],[w56,w5,w0,w188,w66,w68],[w380,w5,w0,w188,w14,w437],[w56,w5,w94,w188,w14,w68],[w380,w5,w0,w3,w66,w437],[w380,w56,w63,w0,w3,w68],[w56,w63,w0,w3,w14,w68],[w5,w0,w3,w432,w66],[w56,w63,w5,w0,w3,w68],[w56,w63,w0,w3,w66,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_124 : LevelN true s14_T 5 s14_d_5_124 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 54 [12695134927283578260,14933423958491278837,17714314158048933985,3312457873967404554,16113367042922569598,3311521074472942306,18150315226461036414,17425235708739571245,17162651806324198359,35723]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_125 : List (List Nat) := [[w56,w63,w0,w3,w68],[w56,w249,w0,w3,w66,w68],[w56,w5,w231,w3,w66,w68],[w5,w0,w3,w14,w430,w68],[w380,w5,w146,w3,w14,w68],[w380,w5,w0,w114,w14,w68],[w380,w5,w0,w3,w14,w430],[w5,w0,w3,w14,w430],[w380,w1050,w5,w0,w3,w14],[w431,w380,w5,w0,w3,w14],[w56,w1051,w5,w3,w14,w68],[w380,w413,w5,w3,w14,w68],[w380,w56,w5,w70,w14,w68],[w380,w56,w120,w5,w3,w68],[w380,w852,w5,w3,w14,w68],[w582,w5,w276,w3,w14,w68],[w582,w5,w0,w187,w14,w68],[w582,w5,w0,w188,w14,w68],[w582,w5,w0,w3,w66,w68],[w5,w276,w3,w14,w66,w68],[w253,w380,w5,w276,w3,w14],[w5,w0,w187,w14,w66,w68],[w253,w380,w5,w0,w187,w14],[w5,w0,w188,w14,w66,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_125 : LevelN true s14_T 5 s14_d_5_125 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 52 [10055410066434200287,16347833048428737247,15434102966586308797,10245115082093670149,17506300026550936287,2251568887264296493,11398037686214143483,3312544804101849218,10317171176529649519,2558128863]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_126 : List (List Nat) := [[w253,w380,w5,w0,w188,w14],[w380,w63,w0,w3,w14,w68],[w253,w380,w5,w0,w3,w66],[w380,w63,w0,w3,w66,w68],[w380,w249,w0,w3,w66,w68],[w5,w0,w1052,w3,w14,w68],[w380,w5,w0,w3,w14,w381],[w207,w380,w5,w0,w3,w14],[w380,w58,w0,w3,w14,w68],[w136,w5,w0,w3,w14,w68],[w380,w5,w0,w123,w14,w68],[w380,w136,w5,w0,w3,w14],[w136,w5,w0,w3,w14],[w380,w480,w5,w0,w3,w14],[w56,w1050,w5,w94,w3,w14],[w56,w5,w70,w14,w68,w437],[w56,w1053,w5,w3,w14,w68],[w56,w5,w94,w114,w14,w68],[w56,w623,w5,w94,w14,w68],[w56,w5,w94,w70,w14,w437],[w56,w83,w5,w94,w14,w437],[w56,w5,w94,w3,w66,w437],[w56,w1053,w5,w94,w3,w14],[w56,w5,w94,w114,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_126 : LevelN true s14_T 5 s14_d_5_126 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 66 [17866588271618487007,14856806387419160365,631980825451355947,17500828920140628837,3310341245371362808,15195109056381640639,17343965024915229569,18370991069443376173,18370991022130462509,835699352076947517,1170366352569127391,39179]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_127 : List (List Nat) := [[w5,w94,w0,w70,w14,w437],[w269,w5,w0,w182,w14,w437],[w269,w5,w0,w3,w134,w14],[w5,w0,w3,w134,w14],[w56,w405,w231,w3,w14,w68],[w56,w405,w0,w3,w403,w68],[w126,w405,w0,w3,w14,w432],[w56,w158,w231,w3,w14,w68],[w56,w158,w0,w3,w403,w68],[w126,w158,w0,w3,w14,w432],[w584,w158,w0,w3,w14,w68],[w158,w0,w3,w14,w432,w68],[w56,w177,w158,w3,w14,w68],[w720,w56,w158,w0,w3,w68],[w56,w39,w158,w3,w14,w68],[w56,w158,w94,w3,w14,w68],[w56,w766,w158,w3,w14,w68],[w56,w5,w231,w3,w403,w68],[w126,w5,w231,w3,w14,w432],[w126,w56,w5,w111,w14,w68],[w56,w651,w5,w3,w14,w68],[w56,w5,w231,w111,w14,w68],[w56,w140,w5,w231,w14,w68],[w56,w172,w5,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_127 : LevelN true s14_T 5 s14_d_5_127 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 36 [17298609859358375417,4463828109399633981,16100436779055575632,4753835138268203011,279135482030341617,6934967298697477628,4103958980130046943]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_128 : List (List Nat) := [[w126,w5,w94,w3,w14,w432],[w126,w5,w0,w3,w14,w430],[w126,w431,w5,w0,w3,w14],[w56,w1031,w5,w3,w14,w68],[w126,w413,w5,w3,w14,w68],[w126,w56,w5,w70,w14,w68],[w126,w56,w120,w5,w3,w68],[w56,w5,w416,w3,w14,w68],[w431,w56,w5,w94,w3,w14],[w56,w5,w70,w14,w432,w68],[w56,w5,w94,w70,w14,w432],[w56,w83,w5,w94,w14,w432],[w56,w5,w94,w3,w432,w66],[w431,w5,w94,w0,w3,w14],[w198,w431,w5,w0,w3,w14],[w431,w5,w0,w3,w14,w176],[w431,w269,w5,w0,w3,w14],[w58,w0,w3,w14,w432,w68],[w58,w0,w3,w14,w432,w176],[w208,w0,w3,w14,w432,w176],[w136,w5,w0,w3,w14,w176],[w56,w410,w5,w3,w14,w68],[w56,w412,w5,w3,w14,w68],[w56,w413,w5,w3,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_128 : LevelN true s14_T 5 s14_d_5_128 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 40 [4975082790064554975,4467012139399117323,3171624785523588016,810669781611645723,13538628626256303071,4463933504710635696,5814346179178389281,1094578975]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_129 : List (List Nat) := [[w56,w36,w5,w3,w68,w176],[w253,w56,w36,w5,w3,w68],[w56,w308,w5,w3,w14,w68],[w56,w5,w275,w116,w14,w68],[w56,w439,w5,w275,w14,w68],[w56,w5,w275,w3,w68,w176],[w56,w120,w5,w275,w3,w68],[w253,w56,w5,w275,w3,w68],[w56,w39,w58,w3,w14,w68],[w56,w5,w271,w3,w68,w176],[w56,w39,w58,w5,w3,w68],[w56,w39,w58,w3,w68,w176],[w56,w39,w58,w3,w68],[w56,w39,w208,w3,w68,w176],[w56,w39,w480,w5,w3,w68],[w5,w146,w0,w70,w14,w68],[w198,w56,w5,w70,w14,w68],[w198,w56,w120,w5,w3,w68],[w56,w5,w0,w70,w66,w68],[w56,w120,w5,w0,w70,w68],[w56,w10,w5,w70,w14,w68],[w56,w83,w5,w0,w66,w68],[w56,w83,w120,w5,w0,w68],[w56,w63,w94,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_129 : LevelN true s14_T 5 s14_d_5_129 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 50 [17762723713741296607,4465059405235478321,1431970125203054465,4466061062190266039,1431952533134450577,18019992324469243385,17922096567960711485,4954309202148571216,2161186723193549839,16123236306722456454,573203]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_130 : List (List Nat) := [[w56,w166,w5,w0,w3,w68],[w56,w120,w10,w5,w3,w68],[w56,w5,w146,w70,w14,w68],[w56,w83,w5,w146,w14,w68],[w56,w5,w146,w3,w66,w68],[w5,w94,w146,w70,w14,w68],[w5,w146,w70,w14,w68],[w5,w146,w3,w14,w66,w68],[w56,w313,w94,w3,w14,w68],[w56,w5,w94,w119,w14,w68],[w56,w489,w5,w94,w14,w68],[w56,w5,w444,w70,w14,w68],[w56,w83,w5,w444,w14,w68],[w56,w5,w444,w3,w66,w68],[w56,w5,w94,w67,w14,w68],[w56,w160,w5,w94,w14,w68],[w56,w5,w94,w3,w163,w68],[w56,w165,w5,w94,w3,w68],[w56,w161,w5,w70,w14,w68],[w56,w83,w161,w5,w14,w68],[w56,w161,w5,w3,w66,w68],[w56,w120,w161,w5,w3,w68],[w56,w164,w5,w70,w14,w68],[w56,w164,w83,w5,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_130 : LevelN true s14_T 5 s14_d_5_130 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 82 [17379180618954563355,13740512228269929153,797739524780474382,16087488933409004299,123325481586111779,3400848800286179764,18167312255689088769,16096496154138595901,11690774140189324530,4463119345775796032,16941131278816320450,18402235646488617951,17325874548513693488,17874630722533167677,16124608480322495037,2160991009249294545,188333]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_131 : List (List Nat) := [[w56,w164,w5,w3,w66,w68],[w56,w164,w120,w5,w3,w68],[w56,w82,w164,w5,w3,w68],[w337,w56,w164,w5,w3,w68],[w56,w164,w5,w170,w3,w14],[w62,w56,w164,w5,w3,w14],[w5,w637,w94,w3,w14,w68],[w190,w5,w94,w3,w14,w68],[w56,w5,w94,w3,w446,w68],[w56,w447,w5,w94,w3,w68],[w56,w5,w1054,w70,w14,w68],[w56,w120,w5,w1054,w3,w68],[w5,w94,w3,w64,w14,w68],[w56,w83,w5,w70,w14,w68],[w56,w5,w3,w70,w66,w68],[w56,w120,w5,w3,w70,w68],[w56,w5,w94,w170,w70,w14],[w62,w56,w5,w94,w70,w14],[w52,w5,w94,w70,w14,w68],[w5,w94,w64,w70,w14,w68],[w56,w5,w338,w70,w14,w68],[w56,w298,w5,w70,w14,w68],[w56,w5,w94,w70,w66,w68],[w56,w5,w70,w14,w66,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_131 : LevelN true s14_T 5 s14_d_5_131 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 72 [16076461084335398683,4463551080856154675,15122893741832010515,16076473201725693228,17596653580242506803,4464813114732270397,17884884162552873075,838582063055213373,17812826190388350767,18173114156283040573,18389286955576709949,16131082387875365949,16083548288036237635,4464549234728629315,4697100745763315556,18033503160709432287,308285]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_132 : List (List Nat) := [[w56,w5,w70,w66,w68],[w56,w120,w5,w94,w70,w68],[w56,w120,w5,w70,w14,w68],[w56,w120,w5,w70,w68],[w56,w5,w94,w55,w70,w14],[w56,w5,w94,w70,w127,w14],[w253,w56,w5,w94,w70,w14],[w56,w5,w339,w70,w14,w68],[w299,w56,w5,w70,w14,w68],[w56,w5,w70,w14,w296,w68],[w56,w319,w5,w70,w14,w68],[w56,w5,w70,w14,w68,w954],[w56,w225,w5,w70,w14,w68],[w56,w5,w70,w127,w14,w68],[w56,w5,w70,w14,w68,w176],[w253,w56,w5,w70,w14,w68],[w56,w269,w5,w70,w14,w68],[w56,w5,w94,w3,w1055,w68],[w56,w5,w94,w3,w1056,w68],[w56,w463,w5,w3,w66,w68],[w56,w463,w120,w5,w3,w68],[w56,w83,w120,w5,w3,w68],[w56,w83,w5,w94,w66,w68],[w56,w83,w120,w5,w94,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_132 : LevelN true s14_T 5 s14_d_5_132 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 85 [17500782488492717023,15293657278054481406,18393791100297823199,16070318976992747565,12824918989280770355,4890859983335570463,3836488899640040944,4465850360771785695,5079855037074890501,4890721444918084575,4615985469131136507,18236165079516533727,17592781974558156573,6043730910393636157,16518637544943205883,449796273500079071,4465458905240134623,4851185230496915238,16118930297189589983,16118929726948373811,5096207971]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_133 : List (List Nat) := [[w56,w83,w120,w5,w14,w68],[w56,w83,w120,w5,w68],[w56,w83,w5,w94,w127,w14],[w253,w56,w83,w5,w94,w14],[w56,w63,w94,w3,w14,w68],[w56,w120,w5,w3,w66,w68],[w56,w5,w94,w3,w127,w66],[w253,w56,w5,w94,w3,w66],[w56,w63,w5,w94,w3,w68],[w56,w63,w94,w3,w66,w68],[w56,w63,w94,w3,w68],[w56,w249,w94,w3,w66,w68],[w56,w5,w94,w170,w3,w66],[w62,w56,w5,w94,w3,w66],[w56,w5,w94,w3,w122,w66],[w56,w166,w5,w94,w3,w68],[w56,w120,w5,w338,w3,w68],[w56,w120,w298,w5,w3,w68],[w56,w120,w5,w94,w170,w3],[w62,w56,w120,w5,w94,w3],[w56,w166,w5,w3,w14,w68],[w56,w120,w5,w3,w296,w68],[w56,w120,w5,w3,w47,w68],[w56,w49,w120,w5,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_133 : LevelN true s14_T 5 s14_d_5_133 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 82 [16102125676187815483,10643627559577580290,17880380704658957279,16115636457923642941,7196482874491402339,4466554740874165753,3737831498783645606,14140732333182954993,18258683081948742623,16105503323328587325,16590688315108093955,17817329773005726687,16093118480724755261,8349417789101487715,16120140082783912690,17470552807856058739,798612667439747901,4463722398511657311,5133524891464571766,17686726134893392863,16265370037257987901,7085552]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_134 : List (List Nat) := [[w56,w120,w5,w3,w68,w176],[w56,w269,w120,w5,w3,w68],[w56,w1016,w5,w3,w68],[w120,w1016,w5,w3,w68],[w299,w56,w120,w5,w3,w68],[w56,w120,w5,w1057,w3,w68],[w56,w120,w166,w5,w3,w68],[w56,w166,w5,w3,w68],[w56,w120,w5,w3,w1058,w68],[w56,w120,w5,w1059,w3,w68],[w56,w120,w5,w3,w1060,w68],[w56,w120,w1061,w5,w3,w68],[w56,w120,w5,w3,w68,w954],[w56,w120,w225,w5,w3,w68],[w56,w120,w5,w170,w3,w68],[w56,w120,w5,w3,w68,w91],[w62,w56,w120,w5,w3,w68],[w56,w222,w120,w5,w3,w68],[w56,w5,w3,w282,w14,w68],[w56,w690,w5,w3,w14,w68],[w56,w5,w94,w170,w14,w47],[w253,w56,w5,w94,w3,w47],[w56,w5,w94,w3,w14,w512],[w498,w56,w5,w94,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_134 : LevelN true s14_T 5 s14_d_5_134 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 58 [17974956309718987743,18119070964634068797,16090810730274342717,2164854080347880819,4463543037735148315,9502340393082281975,8349405123867423154,4467115491260382708,12789971368141905736,9502326108739682304,262294]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_135 : List (List Nat) := [[w56,w5,w528,w3,w14,w68],[w56,w5,w94,w3,w14,w381],[w56,w5,w94,w3,w14,w1062],[w56,w5,w94,w3,w14,w1063],[w56,w5,w94,w3,w288,w14],[w62,w56,w41,w5,w94,w14],[w5,w94,w3,w477,w14,w68],[w56,w5,w94,w3,w349,w68],[w56,w93,w5,w94,w3,w68],[w56,w5,w94,w170,w14,w91],[w56,w199,w5,w94,w3,w14],[w56,w93,w5,w94,w3],[w5,w94,w3,w14,w625,w68],[w56,w300,w5,w94,w3,w14],[w207,w56,w5,w94,w3,w14],[w56,w58,w94,w3,w14,w68],[w56,w5,w302,w3,w14,w68],[w56,w5,w94,w500,w14,w68],[w56,w5,w94,w123,w14,w68],[w56,w480,w5,w94,w3,w14],[w56,w5,w94,w302,w3,w14],[w56,w5,w94,w123,w14],[w56,w5,w94,w182,w14,w68],[w56,w5,w94,w183,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_135 : LevelN true s14_T 5 s14_d_5_135 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 87 [13042454491298470720,12732555285957435281,5705945845551402481,1049587061256324063,12733567872958922928,8205313006162403216,5005537622112542900,12804669283847848459,16072107921060705568,848433720892191185,8349462643511083161,10]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_136 : List (List Nat) := [[w1019,w56,w5,w0,w3,w68],[w56,w1064,w5,w3,w14,w68],[w56,w884,w5,w3,w14,w68],[w56,w269,w5,w769,w3,w68],[w56,w766,w58,w3,w14,w68],[w52,w5,w0,w17,w14,w68],[w56,w5,w72,w17,w14,w68],[w56,w73,w5,w0,w14,w68],[w56,w287,w5,w0,w14,w68],[w56,w58,w0,w3,w47,w68],[w56,w41,w5,w279,w14,w68],[w56,w41,w58,w0,w3,w68],[w1065,w5,w0,w3,w14,w68],[w5,w0,w477,w14,w68,w91],[w56,w5,w289,w3,w14,w68],[w1066,w5,w0,w3,w14,w68],[w190,w5,w289,w3,w14,w68],[w56,w196,w5,w0,w3,w68],[w56,w5,w289,w3,w349,w68],[w56,w395,w5,w0,w3,w68],[w56,w93,w5,w0,w68,w91],[w52,w5,w0,w170,w14,w68],[w56,w5,w72,w170,w14,w68],[w56,w1023,w5,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_136 : LevelN true s14_T 5 s14_d_5_136 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 35 [16077367659487496971,16108136418510833283,3117248160313769586,9817281432550243423,788797854783800287,4654538361051017972,607]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_137 : List (List Nat) := [[w56,w5,w539,w3,w14,w68],[w1067,w5,w0,w3,w14,w68],[w52,w5,w539,w3,w14,w68],[w1068,w5,w0,w3,w14,w68],[w1069,w5,w0,w3,w14,w68],[w56,w5,w645,w3,w14,w68],[w1070,w5,w0,w3,w14,w68],[w56,w222,w5,w279,w14,w68],[w56,w5,w783,w3,w14,w68],[w56,w1071,w5,w3,w14,w68],[w56,w58,w0,w3,w127,w68],[w56,w391,w5,w0,w3,w68],[w58,w0,w3,w14,w768,w68],[w56,w58,w231,w3,w14,w68],[w56,w1072,w58,w3,w14,w68],[w56,w269,w58,w0,w3,w68],[w584,w58,w0,w3,w14,w68],[w604,w58,w0,w3,w14,w68],[w56,w177,w58,w3,w14,w68],[w56,w1073,w58,w3,w14,w68],[w218,w56,w58,w0,w3,w68],[w56,w208,w231,w3,w14,w68],[w56,w5,w111,w14,w68,w176],[w56,w5,w0,w182,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_137 : LevelN true s14_T 5 s14_d_5_137 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 41 [1946728235837696811,12865530313950582923,16073893461007810040,16107995654127877763,4466021658162020227,58047023113]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_138 : List (List Nat) := [[w253,w56,w5,w0,w182,w68],[w56,w5,w276,w182,w14,w68],[w56,w5,w276,w183,w14,w68],[w671,w36,w5,w3,w14,w68],[w36,w5,w0,w3,w127,w176],[w36,w58,w0,w3,w14,w68],[w36,w5,w146,w3,w14,w68],[w36,w195,w0,w3,w14,w68],[w308,w5,w0,w116,w14,w68],[w308,w439,w5,w0,w14,w68],[w120,w5,w0,w116,w14,w68],[w253,w5,w0,w275,w116,w14],[w439,w120,w5,w0,w14,w68],[w253,w439,w5,w0,w275,w14],[w58,w0,w275,w3,w14,w68],[w5,w146,w275,w3,w14,w68],[w207,w5,w0,w275,w3,w14],[w480,w5,w0,w275,w3,w14],[w207,w39,w5,w0,w3,w176],[w5,w0,w271,w3,w127,w176],[w39,w58,w0,w3,w127,w176],[w39,w208,w0,w3,w127,w176],[w391,w39,w5,w0,w3,w176],[w58,w0,w271,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_138 : LevelN true s14_T 5 s14_d_5_138 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 31 [194131221443425124,1431873403112873288,1947191715789927575,14489169725687436255,26468104]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_139 : List (List Nat) := [[w208,w0,w271,w3,w14,w68],[w440,w58,w0,w3,w14,w68],[w5,w0,w67,w14,w66,w68],[w120,w5,w0,w67,w14,w68],[w253,w5,w94,w0,w67,w14],[w160,w5,w0,w14,w66,w68],[w120,w160,w5,w0,w14,w68],[w5,w0,w70,w14,w163,w68],[w83,w5,w0,w14,w163,w68],[w165,w5,w0,w70,w14,w68],[w83,w165,w5,w0,w14,w68],[w253,w83,w161,w5,w0,w14],[w301,w5,w94,w0,w3,w14],[w161,w5,w0,w302,w3,w14],[w161,w5,w94,w0,w123,w14],[w5,w0,w70,w14,w853,w68],[w83,w5,w0,w14,w853,w68],[w5,w0,w3,w853,w66,w68],[w120,w5,w0,w3,w853,w68],[w5,w0,w162,w70,w14,w68],[w83,w5,w0,w162,w14,w68],[w5,w0,w162,w3,w66,w68],[w278,w164,w5,w3,w14,w68],[w164,w376,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_139 : LevelN true s14_T 5 s14_d_5_139 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 69 [6621410840417976411,11690780257983996895,4463234903012097524,9863715248995643314,11176512674550644404,16106875510379768635,8205279880218786161,6922841079745125146,4972782693562684383,18244890418432171904,22845]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_140 : List (List Nat) := [[w62,w164,w5,w0,w70,w14],[w164,w376,w0,w70,w14,w68],[w164,w5,w72,w70,w14,w68],[w164,w5,w0,w55,w70,w14],[w164,w83,w5,w0,w127,w14],[w253,w164,w83,w5,w0,w14],[w671,w164,w5,w3,w14,w68],[w164,w5,w0,w119,w14,w68],[w164,w489,w5,w0,w14,w68],[w164,w63,w0,w3,w14,w68],[w164,w5,w0,w3,w127,w66],[w164,w5,w276,w3,w14,w68],[w164,w5,w0,w187,w14,w68],[w164,w5,w0,w188,w14,w68],[w164,w166,w0,w3,w14,w68],[w207,w164,w94,w0,w3,w14],[w1074,w5,w94,w0,w3,w14],[w164,w480,w94,w0,w3,w14],[w164,w5,w0,w302,w3,w14],[w164,w5,w94,w0,w123,w14],[w1075,w5,w0,w1076,w14,w68],[w931,w5,w0,w1077,w14,w68],[w62,w931,w164,w5,w0,w14],[w82,w5,w0,w3,w853,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_140 : LevelN true s14_T 5 s14_d_5_140 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 42 [16098466474000727542,17839848192048760211,4467492300632324413,5277641184160775065,17489738675875034079,1915120047105319741,16276003753830224863,18128078165914942227,13829257517373]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_141 : List (List Nat) := [[w337,w5,w0,w162,w3,w68],[w340,w164,w5,w3,w14,w68],[w164,w5,w0,w1078,w14,w68],[w341,w164,w5,w0,w14,w68],[w164,w657,w5,w0,w3,w14],[w5,w0,w3,w1079,w14,w68],[w1080,w5,w0,w3,w14,w68],[w40,w164,w0,w3,w14,w68],[w171,w164,w5,w3,w14,w68],[w1081,w5,w0,w3,w14,w68],[w5,w0,w1082,w3,w14,w68],[w164,w5,w200,w3,w14,w68],[w164,w5,w0,w170,w14,w47],[w164,w5,w0,w3,w14,w512],[w1083,w5,w0,w3,w14,w68],[w1084,w5,w0,w3,w14,w68],[w1085,w5,w0,w3,w14,w68],[w1086,w5,w0,w3,w14,w68],[w164,w42,w0,w3,w14,w68],[w164,w5,w43,w3,w14,w68],[w164,w5,w0,w3,w288,w14],[w62,w41,w164,w5,w0,w14],[w207,w164,w0,w3,w14,w68],[w164,w5,w0,w182,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_141 : LevelN true s14_T 5 s14_d_5_141 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 29 [16275758129482077151,18130154791754407412,15653946691359793631,3665756559377339359,16806853554432720382,6706664415]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_142 : List (List Nat) := [[w164,w5,w0,w183,w14,w68],[w198,w63,w0,w3,w14,w68],[w198,w5,w70,w14,w66,w68],[w198,w63,w94,w3,w14,w68],[w1087,w5,w0,w70,w14,w68],[w278,w5,w3,w14,w66,w68],[w83,w5,w0,w14,w66,w68],[w83,w120,w5,w0,w14,w68],[w5,w0,w70,w14,w446,w68],[w447,w5,w0,w70,w14,w68],[w1088,w5,w0,w14,w68],[w63,w1054,w0,w3,w14,w68],[w1089,w5,w0,w3,w14,w68],[w5,w0,w3,w448,w14,w68],[w83,w376,w5,w0,w14,w68],[w62,w376,w5,w94,w0,w14],[w83,w5,w0,w95,w14,w68],[w133,w83,w5,w0,w14,w68],[w63,w0,w3,w70,w14,w68],[w62,w5,w0,w70,w14,w66],[w5,w0,w3,w95,w66,w68],[w133,w5,w0,w3,w66,w68],[w62,w120,w5,w0,w70,w14],[w133,w120,w5,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_142 : LevelN true s14_T 5 s14_d_5_142 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 63 [16117054900301740928,5223664604520771747,4464707990705914352,9598261396666310467,4818631940976275590,9456980062065143285,13016492789271274463,10609906444757058744,4818634164009582068,4946042568314600950,29323912829681136]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_143 : List (List Nat) := [[w5,w0,w282,w70,w14,w68],[w171,w5,w94,w70,w14,w68],[w5,w0,w528,w70,w14,w68],[w5,w94,w0,w70,w14,w381],[w199,w5,w94,w0,w70,w14],[w93,w5,w94,w0,w70,w14],[w133,w5,w94,w0,w170,w14],[w62,w5,w94,w0,w95,w14],[w132,w5,w94,w3,w14,w68],[w376,w5,w94,w72,w14,w68],[w313,w5,w0,w70,w14,w68],[w313,w0,w70,w14,w68],[w671,w5,w70,w14,w68],[w1090,w5,w0,w14,w68],[w120,w5,w0,w70,w14,w68],[w63,w94,w0,w70,w14,w68],[w253,w5,w94,w0,w70,w14],[w63,w5,w0,w70,w14,w68],[w63,w0,w70,w14,w66,w68],[w63,w0,w70,w14,w68],[w249,w0,w70,w14,w66,w68],[w5,w72,w70,w14,w66,w68],[w126,w5,w70,w14,w66,w68],[w5,w70,w14,w66,w68,w485]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_143 : LevelN true s14_T 5 s14_d_5_143 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 97 [11808228852859012096,8808472646414249462,17328230644815101743,16094522564982037053,13272739168715585171,17379114209434121396,17623839051413916221,16946479440817013821,18060524784243483615,16130273170671254077,13924565667098654082,18348755478222750687,16072007863377005117,17599501297847759283,4467203658617844239,266802321325775834,11808231189625126390,16878918230861364728,699148156305650655]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_144 : List (List Nat) := [[w5,w0,w95,w70,w66,w68],[w133,w5,w0,w70,w66,w68],[w5,w0,w55,w70,w14,w66],[w5,w0,w70,w127,w14,w66],[w5,w0,w70,w127,w66],[w253,w5,w0,w70,w14,w66],[w5,w0,w70,w14,w122,w66],[w582,w5,w0,w70,w14,w68],[w5,w0,w368,w14,w68],[w5,w0,w70,w14,w66,w68],[w253,w380,w5,w0,w70,w14],[w166,w5,w0,w70,w14,w68],[w120,w5,w146,w70,w14,w68],[w120,w5,w72,w70,w14,w68],[w120,w5,w0,w95,w70,w68],[w133,w120,w5,w0,w70,w68],[w120,w5,w0,w55,w70,w14],[w5,w94,w72,w95,w14,w68],[w5,w94,w72,w55,w14],[w253,w5,w94,w72,w70,w14],[w493,w5,w70,w14,w68],[w5,w94,w130,w14,w68],[w131,w5,w94,w70,w14,w68],[w132,w5,w94,w70,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_144 : LevelN true s14_T 5 s14_d_5_144 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 134 [9490174766372332511,12961226425711829983,4464669991718567408,7760792084299374411,4465956606551211504,4465780687634299099,9634289474657274667,13006611090606258251,16078126251452415486,17450877388557599059,5413146238716665659,4463098283299168072,18245172118886216741,17637186185293933629,16098167433556077629,4464127020722111939,16085518595182026549,13228162113446019779,4464107233101083573,16086862558062918475,10105501953341767219,16950146687344816864,4463137890313166592,4466079750996352923,76]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_145 : List (List Nat) := [[w133,w5,w94,w0,w55,w14],[w90,w5,w94,w0,w70,w14],[w121,w5,w94,w0,w70,w14],[w5,w0,w338,w70,w127,w14],[w207,w5,w94,w0,w70,w14],[w58,w94,w0,w70,w14,w68],[w1091,w5,w0,w70,w14,w68],[w5,w0,w302,w70,w14,w68],[w5,w94,w0,w99,w14,w68],[w480,w5,w94,w0,w70,w14],[w253,w5,w0,w302,w70,w14],[w5,w94,w0,w302,w70,w14],[w253,w5,w94,w523,w70,w14],[w253,w5,w94,w146,w70,w14],[w253,w5,w94,w0,w532,w14],[w253,w5,w94,w0,w99,w14],[w5,w94,w0,w99,w70,w14],[w5,w94,w0,w99,w14],[w207,w5,w0,w70,w14,w68],[w5,w0,w70,w127,w14,w954],[w5,w0,w70,w127,w14,w176],[w58,w0,w70,w14,w68],[w253,w269,w5,w0,w70,w14],[w195,w5,w0,w70,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_145 : LevelN true s14_T 5 s14_d_5_145 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 71 [4466361228481257225,5099165474554634076,11258423284565032441,18069532129527251935,16134993952785886013,4465671187191430339,11368175715124901068,13740636660755776479,16077296386461605374,17946778403113660611,12741773658410210621,2755630671855435251,4049360081776780]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_146 : List (List Nat) := [[w5,w0,w366,w14,w68],[w83,w1092,w5,w0,w14,w68],[w83,w5,w0,w14,w1055,w68],[w83,w5,w0,w1056,w14,w68],[w463,w63,w0,w3,w14,w68],[w1093,w5,w94,w0,w3,w14],[w83,w63,w0,w3,w14,w68],[w313,w83,w5,w0,w14,w68],[w313,w83,w0,w14,w68],[w83,w63,w94,w0,w14,w68],[w83,w63,w5,w0,w14,w68],[w83,w63,w0,w14,w66,w68],[w83,w63,w0,w14,w68],[w83,w249,w0,w14,w66,w68],[w83,w5,w0,w127,w14,w66],[w83,w5,w0,w127,w66],[w253,w83,w5,w0,w14,w66],[w83,w5,w0,w14,w122,w66],[w83,w582,w5,w0,w14,w68],[w253,w380,w83,w5,w0,w14],[w83,w166,w5,w0,w14,w68],[w83,w120,w5,w146,w14,w68],[w207,w83,w5,w94,w0,w14],[w83,w480,w5,w94,w0,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_146 : LevelN true s14_T 5 s14_d_5_146 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 58 [17871519031743360504,229111844971995090,15200814083957009912,1382031152873104351,5565872805807734263,18348473492144772063,3408448627610218813,16104095978974166526,16081577991915669971,5565873595892074707,11330484952991257567,17911906415366595551,41135615293]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_147 : List (List Nat) := [[w83,w5,w94,w0,w302,w14],[w207,w83,w5,w0,w14,w68],[w1094,w5,w0,w14,w68],[w83,w195,w5,w0,w14,w68],[w313,w5,w0,w3,w66,w68],[w313,w0,w3,w14,w66,w68],[w313,w0,w3,w66,w68],[w5,w0,w119,w14,w66,w68],[w489,w5,w0,w14,w66,w68],[w63,w444,w0,w3,w14,w68],[w435,w5,w0,w3,w14,w68],[w63,w444,w0,w3,w66,w68],[w249,w444,w0,w3,w66,w68],[w435,w5,w0,w3,w66,w68],[w435,w5,w0,w3,w68],[w120,w63,w0,w3,w14,w68],[w126,w63,w94,w3,w14,w68],[w63,w94,w0,w3,w127,w66],[w63,w94,w0,w3,w14,w122],[w253,w63,w94,w0,w3,w14],[w82,w63,w0,w3,w14,w68],[w63,w94,w15,w3,w14,w68],[w484,w63,w94,w3,w14,w68],[w175,w63,w94,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_147 : LevelN true s14_T 5 s14_d_5_147 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 90 [16078745639980138720,9275193472610262227,2534955863110439903,4463269865268656971,16419922232502868989,18248019252095981680,13606464649694340063,16420086024644799986,15942165316489788913,4485013681422328799,2584867740178506719,11808194397580180978,3260036187508588024,18060524595264742367,9096700314666351933,17934424046216467423,16113384679584778557,13708376928363084707,15267074962548646879,16137717]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_148 : List (List Nat) := [[w464,w63,w94,w0,w3,w14],[w63,w94,w3,w14,w68,w485],[w63,w94,w0,w170,w3,w14],[w62,w63,w94,w0,w3,w14],[w63,w94,w0,w3,w127,w14],[w249,w94,w0,w3,w127,w66],[w126,w5,w94,w3,w127,w66],[w126,w5,w94,w3,w14,w122],[w493,w5,w3,w14,w66,w68],[w5,w94,w494,w14,w66,w68],[w131,w5,w94,w3,w66,w68],[w486,w5,w94,w3,w14,w68],[w378,w5,w94,w0,w3,w14],[w136,w5,w94,w0,w3,w14],[w5,w0,w338,w3,w127,w66],[w207,w5,w94,w0,w3,w66],[w136,w5,w94,w0,w3,w66],[w5,w94,w0,w123,w14,w66],[w63,w5,w0,w3,w127,w66],[w584,w63,w0,w3,w66,w68],[w175,w63,w0,w3,w14,w66],[w464,w63,w0,w3,w14,w66],[w63,w231,w0,w3,w14,w68],[w126,w63,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_148 : LevelN true s14_T 5 s14_d_5_148 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 82 [15266975335395352459,16014235829774269942,4818724050387788767,8659844444139765239,17978241607512781791,832389618742564413,13093054137555284959,16077256793498972336,16140406248626396899,17889106022480345267,11330491186516670269,3404149706428895967,18353258824446637023,16139561820206640445,796079341552139219,15849279654941451231,17572952696572670943,3313157249859312630,17572904175072894785,16116680884621277368,2803]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_149 : List (List Nat) := [[w63,w0,w496,w3,w14,w68],[w63,w0,w3,w14,w100,w68],[w499,w63,w0,w3,w14,w68],[w1095,w63,w0,w3,w14,w68],[w63,w0,w3,w127,w14,w66],[w63,w0,w3,w127,w66,w68],[w63,w0,w3,w127,w66],[w253,w63,w0,w3,w14,w66],[w269,w63,w0,w3,w66,w68],[w253,w63,w0,w3,w14,w68],[w177,w63,w0,w3,w14,w68],[w484,w63,w0,w3,w14,w68],[w1096,w63,w0,w3,w14,w68],[w63,w0,w3,w103,w14,w68],[w1097,w63,w0,w3,w14,w68],[w1098,w63,w0,w3,w14,w68],[w584,w63,w0,w3,w14,w68],[w175,w63,w0,w3,w14,w68],[w63,w0,w3,w14,w68,w607],[w464,w63,w0,w3,w14,w68],[w1099,w63,w0,w3,w14,w68],[w63,w0,w17,w3,w14,w68],[w63,w0,w3,w14,w47,w68],[w49,w63,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_149 : LevelN true s14_T 5 s14_d_5_149 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 65 [4465265420688154507,17239208403371264991,16068929232161442651,16077936421948879108,4465868644838929907,351279937660116911,10951268550748163571,351087591663329163,18315567959397912054,12361149858999230347,18231943208537621727,16069210703128420429,17443813058730832148,5619006589854757197,10064244779741667137,1504074188040115423,15678969]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_150 : List (List Nat) := [[w41,w63,w0,w3,w14,w68],[w63,w0,w170,w3,w14,w68],[w63,w0,w3,w14,w68,w91],[w62,w63,w0,w3,w14,w68],[w222,w63,w0,w3,w14,w68],[w63,w0,w3,w127,w14,w68],[w269,w63,w0,w3,w14,w68],[w337,w5,w0,w3,w127,w66],[w249,w0,w3,w127,w14,w66],[w249,w0,w3,w127,w66,w68],[w249,w0,w3,w127,w66],[w253,w249,w0,w3,w14,w66],[w269,w249,w0,w3,w66,w68],[w5,w0,w111,w14,w66,w68],[w140,w5,w0,w14,w66,w68],[w5,w231,w0,w3,w127,w66],[w158,w0,w3,w14,w66,w68],[w126,w5,w0,w3,w127,w66],[w171,w5,w3,w14,w66,w68],[w5,w200,w3,w14,w66,w68],[w5,w0,w3,w14,w66,w512],[w498,w5,w0,w3,w14,w66],[w5,w0,w3,w14,w66,w381],[w5,w0,w3,w14,w1062,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_150 : LevelN true s14_T 5 s14_d_5_150 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 67 [16107990679780843403,3312601209139755540,17978318370358222687,16069492178373566797,5616873701032980772,5618662057160130370,17490306593901043538,1093800454940200237,10891075509469267124,3146734443792298975,2657003168754836703,8164457624828530168,5617197545636708535,609536189115238545]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_151 : List (List Nat) := [[w49,w5,w0,w3,w127,w66],[w141,w5,w3,w14,w66,w68],[w5,w0,w496,w14,w100,w68],[w5,w0,w496,w3,w127,w66],[w1100,w0,w3,w14,w66,w68],[w5,w497,w3,w14,w66,w68],[w516,w0,w3,w14,w66,w68],[w499,w1095,w5,w0,w14,w68],[w499,w5,w0,w3,w127,w66],[w5,w0,w3,w513,w66,w68],[w181,w5,w0,w3,w66,w68],[w207,w5,w0,w3,w14,w66],[w5,w0,w3,w127,w296,w66],[w136,w5,w0,w3,w14,w66],[w207,w5,w0,w3,w66,w68],[w5,w0,w3,w127,w66,w954],[w136,w5,w0,w3,w66,w68],[w10,w5,w0,w3,w127,w66],[w1061,w5,w0,w3,w127,w66],[w5,w0,w3,w127,w1101,w66],[w207,w5,w0,w3,w127,w66],[w207,w5,w0,w3,w66],[w5,w0,w3,w127,w66,w1102],[w249,w5,w0,w3,w127,w66]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_151 : LevelN true s14_T 5 s14_d_5_151 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 71 [5616069765492372447,12372036822697762754,4951146898669194027,18168892662740888491,16137046164462625357,1504064530056871923,21946862478090427,5618454037844137183,17875717073566300176,12841133900255258707,3809850937295810736,5616186874504490483,17880220665435343699,104719677972459]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_152 : List (List Nat) := [[w136,w5,w0,w3,w127,w66],[w136,w5,w0,w3,w127],[w136,w5,w0,w3,w66],[w5,w0,w500,w14,w66,w68],[w5,w0,w123,w14,w66,w68],[w253,w269,w5,w0,w3,w66],[w480,w5,w0,w3,w14,w66],[w5,w0,w182,w14,w66,w68],[w5,w0,w183,w14,w66,w68],[w195,w5,w0,w3,w66,w68],[w120,w582,w5,w0,w3,w68],[w253,w5,w276,w94,w3,w14],[w120,w5,w0,w187,w14,w68],[w253,w5,w94,w0,w187,w14],[w120,w5,w0,w188,w14,w68],[w120,w435,w5,w0,w3,w68],[w380,w120,w5,w146,w3,w68],[w380,w5,w94,w0,w123,w14],[w5,w94,w1103,w3,w14,w68],[w120,w493,w5,w3,w14,w68],[w120,w5,w94,w494,w14,w68],[w131,w120,w5,w94,w3,w68],[w207,w120,w5,w94,w0,w3],[w166,w5,w146,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_152 : LevelN true s14_T 5 s14_d_5_152 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 65 [16105802405848080139,13345536835524096772,17572907013718101492,15226103219231084019,351149874525123807,17585172280670047732,16072097610691862605,9910119637797157908,5107890517988733880,1463100206764958687,17313208145819092191,17560578504950573629,1358016851]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_153 : List (List Nat) := [[w269,w120,w5,w146,w3,w68],[w120,w58,w0,w3,w14,w68],[w181,w120,w5,w0,w3,w68],[w207,w120,w5,w0,w3,w68],[w120,w5,w0,w182,w14,w68],[w120,w5,w0,w183,w14,w68],[w120,w1018,w5,w0,w3,w68],[w120,w195,w5,w0,w3,w68],[w524,w493,w5,w14,w68],[w1104,w493,w5,w3,w14,w68],[w486,w493,w5,w3,w14,w68],[w1105,w5,w0,w3,w14,w68],[w5,w0,w282,w14,w47,w68],[w343,w5,w0,w3,w14,w68],[w690,w5,w0,w17,w14,w68],[w5,w200,w94,w17,w14,w68],[w629,w5,w94,w0,w14,w68],[w1106,w5,w0,w3,w14,w68],[w5,w200,w94,w170,w14],[w253,w5,w200,w94,w3,w14],[w199,w5,w94,w0,w14,w47],[w287,w5,w94,w0,w14],[w5,w94,w0,w3,w14,w778],[w1107,w5,w94,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_153 : LevelN true s14_T 5 s14_d_5_153 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 67 [681133166189559282,4269658961998410719,4921859643935048927,4962795600347913317,7227701689284685895,4464394637066653177,20622588607592921,4941660424060356196,4464194132397831243,151656]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_154 : List (List Nat) := [[w1108,w5,w0,w3,w14,w68],[w41,w5,w0,w528,w14,w68],[w1109,w5,w0,w3,w14,w68],[w41,w5,w94,w0,w14,w381],[w49,w5,w0,w529,w14,w68],[w49,w5,w94,w0,w288,w14],[w62,w42,w5,w94,w0,w14],[w1110,w5,w0,w3,w14,w68],[w194,w5,w94,w0,w3,w14],[w93,w5,w94,w0,w14,w91],[w181,w5,w94,w0,w170,w14],[w395,w5,w94,w0,w3,w14],[w1111,w5,w94,w0,w3,w14],[w58,w94,w0,w3,w127,w14],[w391,w5,w94,w0,w3,w14],[w5,w0,w302,w3,w127],[w207,w5,w94,w3,w14,w1112],[w207,w671,w5,w94,w3,w14],[w5,w94,w531,w127,w14],[w5,w0,w302,w532,w14,w68],[w269,w5,w94,w0,w123,w14],[w253,w5,w94,w0,w182,w14],[w5,w94,w146,w302,w3,w14],[w5,w94,w0,w302,w500,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_154 : LevelN true s14_T 5 s14_d_5_154 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 74 [16071733947013134646,4962830784704518980,17959781553309765115,16102688580195402463,17738270663242544194,16107977854705980493,2386801157728045762,13710328940910379010,50583377038036464,17305908696724058926,363881033175983661,32]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_155 : List (List Nat) := [[w5,w94,w0,w302,w123,w14],[w5,w146,w302,w3,w14],[w253,w5,w0,w302,w532,w14],[w1113,w5,w94,w0,w3,w14],[w5,w94,w0,w302,w532,w14],[w1114,w5,w94,w0,w302,w14],[w5,w94,w146,w123,w14],[w46,w563,w0,w3,w14,w68],[w563,w5,w0,w170,w14,w47],[w172,w5,w0,w197,w14,w68],[w370,w172,w5,w0,w14,w68],[w253,w370,w5,w0,w14,w403],[w207,w5,w0,w3,w14,w403],[w5,w0,w3,w134,w14,w403],[w1115,w5,w0,w3,w14,w68],[w198,w199,w5,w0,w14,w47],[w198,w287,w5,w0,w14],[w198,w1107,w5,w0,w3,w14],[w1116,w5,w0,w3,w14,w68],[w198,w194,w5,w0,w3,w14],[w198,w395,w5,w0,w3,w14],[w207,w5,w0,w3,w628,w14],[w671,w772,w5,w3,w14,w68],[w772,w195,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_155 : LevelN true s14_T 5 s14_d_5_155 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 50 [1100249473129235423,4613176802615968991,14114037213626646000,3390021504959449870,382225473520661429,813168822117466943,5]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_156 : List (List Nat) := [[w772,w5,w276,w3,w14,w68],[w207,w5,w0,w3,w768,w68],[w5,w276,w3,w14,w768,w68],[w195,w5,w0,w3,w768,w68],[w884,w5,w0,w855,w14,w68],[w884,w856,w5,w0,w14,w68],[w269,w856,w5,w769,w0,w68],[w58,w769,w0,w3,w14,w68],[w207,w5,w769,w0,w3,w68],[w195,w5,w769,w0,w3,w68],[w40,w5,w200,w0,w14,w68],[w40,w5,w72,w0,w14,w68],[w40,w5,w72,w14,w68],[w181,w40,w5,w0,w14,w68],[w207,w40,w0,w3,w14,w68],[w1117,w5,w0,w3,w14,w68],[w40,w195,w0,w3,w14,w68],[w629,w5,w303,w14,w68],[w269,w5,w303,w14,w47,w68],[w181,w5,w303,w14,w68],[w5,w303,w14,w357,w68],[w207,w5,w3,w303,w14,w68],[w195,w5,w3,w303,w14,w68],[w1118,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_156 : LevelN true s14_T 5 s14_d_5_156 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 57 [4899932064970972024,3386878052496244838,4625201216216116028,5323782418261553156,8447754238980320]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_157 : List (List Nat) := [[w171,w5,w276,w3,w14,w68],[w171,w629,w5,w14,w68],[w171,w5,w3,w304,w14,w68],[w171,w343,w5,w3,w14,w68],[w286,w171,w5,w70,w14,w68],[w207,w171,w5,w3,w14,w68],[w1118,w171,w5,w3,w14,w68],[w171,w195,w5,w3,w14,w68],[w269,w171,w5,w182,w14,w68],[w713,w0,w14,w47,w68],[w1119,w5,w0,w14,w68],[w5,w1049,w0,w70,w14,w68],[w770,w5,w200,w0,w14,w68],[w207,w770,w5,w0,w3,w14],[w1120,w629,w5,w0,w14,w68],[w629,w1121,w5,w0,w14,w68],[w1122,w629,w5,w0,w14,w68],[w629,w5,w1123,w0,w14,w68],[w1124,w629,w5,w0,w14,w68],[w629,w5,w0,w1125,w14,w68],[w269,w629,w5,w0,w14,w68],[w192,w5,w72,w17,w14,w68],[w5,w538,w72,w17,w14,w68],[w52,w5,w72,w17,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_157 : LevelN true s14_T 5 s14_d_5_157 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 33 [13203113609629923115,229699593499172721,16069218263099256976,8120582273]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_158 : List (List Nat) := [[w5,w539,w0,w17,w14,w68],[w1126,w5,w0,w14,w357,w68],[w1126,w5,w0,w14,w68],[w1127,w5,w0,w3,w14,w68],[w5,w1128,w0,w3,w14,w68],[w253,w1129,w5,w0,w3,w14],[w207,w46,w0,w3,w14,w68],[w46,w58,w0,w3,w14,w68],[w1130,w5,w0,w3,w14,w68],[w46,w480,w0,w3,w14,w68],[w46,w5,w146,w3,w14,w68],[w199,w5,w200,w0,w14,w68],[w671,w5,w200,w3,w14,w68],[w58,w200,w0,w3,w14,w68],[w5,w200,w231,w3,w14,w68],[w5,w1131,w0,w3,w14,w68],[w5,w200,w146,w3,w14,w68],[w287,w5,w0,w14,w349,w68],[w93,w287,w5,w0,w14,w68],[w395,w5,w0,w14,w47,w68],[w1132,w287,w5,w0,w14,w68],[w1133,w287,w5,w0,w14,w68],[w391,w5,w0,w3,w14,w47],[w58,w5,w0,w3,w14,w512]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_158 : LevelN true s14_T 5 s14_d_5_158 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 26 [3903354436892100422,10686477518545744171,13020780820876237611,4]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_159 : List (List Nat) := [[w196,w58,w0,w3,w14,w68],[w58,w0,w3,w14,w512],[w5,w231,w0,w3,w14,w512],[w1107,w5,w0,w3,w14,w176],[w5,w1131,w146,w3,w14,w68],[w1134,w5,w0,w3,w14,w68],[w1135,w5,w0,w3,w14,w68],[w269,w5,w0,w3,w14,w778],[w195,w5,w0,w3,w14,w512],[w498,w5,w276,w0,w3,w14],[w1107,w269,w5,w0,w3,w14],[w5,w1136,w0,w3,w14,w68],[w207,w574,w0,w3,w14,w68],[w42,w5,w50,w0,w14,w68],[w5,w50,w0,w288,w14,w68],[w671,w5,w50,w3,w14,w68],[w5,w386,w0,w70,w14,w68],[w41,w5,w386,w0,w14,w68],[w5,w386,w70,w14,w68],[w5,w444,w386,w3,w14,w68],[w5,w386,w3,w14,w1137,w68],[w52,w5,w386,w3,w14,w68],[w120,w5,w386,w3,w14,w68],[w41,w5,w386,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_159 : LevelN true s14_T 5 s14_d_5_159 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 58 [17942388233286136603,139245815605044557,3310248381293392960,3310248347078557894,6712998991708348186,18143808276557561664,6115613217962947917,773064]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_160 : List (List Nat) := [[w5,w0,w288,w14,w381],[w5,w0,w530,w14,w68],[w269,w41,w5,w0,w14,w381],[w5,w276,w0,w3,w14,w381],[w269,w5,w0,w182,w14,w381],[w269,w5,w0,w3,w536,w14],[w49,w240,w5,w0,w14,w68],[w5,w0,w288,w530,w14,w68],[w49,w194,w5,w0,w14,w68],[w42,w5,w279,w0,w14,w68],[w42,w5,w0,w14,w357,w68],[w42,w58,w0,w3,w14,w68],[w42,w5,w146,w3,w14,w68],[w42,w195,w0,w3,w14,w68],[w58,w43,w0,w3,w14,w68],[w5,w43,w231,w3,w14,w68],[w5,w43,w276,w3,w14,w68],[w5,w1138,w0,w3,w14,w68],[w207,w5,w0,w3,w288,w14],[w480,w5,w0,w3,w288,w14],[w5,w146,w3,w288,w14],[w41,w5,w645,w0,w14,w68],[w1127,w58,w0,w3,w14,w68],[w207,w199,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_160 : LevelN true s14_T 5 s14_d_5_160 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 39 [702570702481609951,17966230210784246972,4471506851474675021,7111942136075394544,12708325869171448619,59544321]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_161 : List (List Nat) := [[w93,w5,w0,w14,w357,w68],[w93,w5,w0,w357,w68],[w1139,w5,w0,w3,w14,w68],[w1140,w5,w0,w3,w14,w68],[w5,w289,w0,w84,w14,w68],[w207,w5,w0,w3,w349,w68],[w195,w5,w0,w3,w349,w68],[w1141,w5,w0,w3,w14,w68],[w93,w5,w0,w530,w14,w68],[w93,w5,w72,w0,w14,w68],[w93,w5,w72,w14,w68],[w181,w93,w5,w0,w14,w68],[w181,w93,w5,w0,w68],[w207,w93,w5,w0,w3,w68],[w93,w195,w5,w0,w3,w68],[w5,w538,w72,w170,w14,w68],[w52,w5,w72,w170,w14,w68],[w5,w539,w0,w170,w14,w68],[w181,w5,w0,w530,w14,w68],[w1142,w5,w0,w3,w14,w68],[w671,w5,w72,w3,w14,w68],[w5,w1143,w0,w3,w14,w68],[w5,w276,w72,w3,w14,w68],[w1144,w192,w5,w72,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_161 : LevelN true s14_T 5 s14_d_5_161 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 59 [16072855073797869795,13854248872711944835,5619309012949683147,17573120710297313205,5619309042827503677,16119876138277138644,5619459755882057556,9251154179061505798,6316726]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_162 : List (List Nat) := [[w5,w72,w3,w14,w638,w68],[w1145,w5,w72,w3,w14,w68],[w52,w192,w5,w3,w14,w68],[w211,w5,w72,w3,w14,w68],[w52,w5,w538,w3,w14,w68],[w168,w5,w538,w72,w14,w68],[w1067,w5,w72,w3,w14,w68],[w52,w5,w72,w841,w14,w68],[w1142,w5,w72,w3,w14,w68],[w5,w1143,w72,w3,w14,w68],[w5,w1146,w0,w3,w14,w68],[w1147,w5,w0,w3,w14,w68],[w1148,w5,w0,w3,w14,w68],[w168,w5,w539,w0,w14,w68],[w1149,w5,w0,w3,w14,w68],[w1150,w5,w0,w3,w14,w68],[w5,w645,w0,w84,w14,w68],[w222,w5,w645,w0,w14,w68],[w5,w1151,w0,w3,w14,w68],[w5,w0,w3,w14,w1152,w68],[w5,w1153,w0,w3,w14,w68],[w1154,w5,w0,w3,w14,w68],[w1155,w5,w0,w3,w14,w68],[w5,w1156,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_162 : LevelN true s14_T 5 s14_d_5_162 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 27 [17726592404181489156,28341442925971019,2347]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_163 : List (List Nat) := [[w542,w10,w5,w3,w14,w68],[w649,w542,w5,w3,w14,w68],[w1157,w542,w5,w3,w14,w68],[w542,w5,w3,w14,w296,w68],[w5,w416,w3,w14,w1112,w68],[w671,w5,w416,w3,w14,w68],[w207,w5,w0,w119,w14,w68],[w207,w489,w5,w0,w14,w68],[w207,w1158,w0,w3,w14,w68],[w207,w5,w0,w531,w14,w68],[w207,w1159,w5,w0,w14,w68],[w207,w5,w3,w1160,w14,w68],[w207,w1161,w5,w3,w14,w68],[w207,w1162,w0,w3,w14,w68],[w207,w195,w0,w3,w14,w68],[w207,w5,w0,w182,w14,w68],[w207,w5,w0,w183,w14,w68],[w207,w269,w195,w0,w3,w14],[w207,w5,w276,w0,w3,w14],[w207,w269,w5,w0,w182,w14],[w207,w269,w5,w0,w183,w14],[w207,w391,w5,w0,w3,w14],[w650,w5,w1163,w3,w14,w68],[w207,w5,w882,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_163 : LevelN true s14_T 5 s14_d_5_163 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 29 [7268540465926262256,16071987535649966913,2760134860205112900,16069798805992501425,1179513444]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_164 : List (List Nat) := [[w207,w5,w0,w790,w3,w14],[w207,w5,w0,w1164,w14,w68],[w207,w5,w0,w1165,w14,w68],[w207,w5,w0,w3,w14,w312],[w1166,w5,w416,w3,w14,w68],[w207,w5,w0,w3,w14,w717],[w1167,w5,w0,w1168,w14,w68],[w207,w5,w0,w3,w316,w14],[w1169,w5,w0,w714,w14,w68],[w207,w5,w0,w216,w14,w68],[w207,w5,w0,w321,w14,w68],[w207,w5,w231,w0,w3,w14],[w313,w5,w3,w14,w1112,w68],[w313,w3,w14,w1112,w68],[w1170,w5,w3,w14,w68],[w671,w1171,w5,w3,w14,w68],[w671,w5,w1172,w3,w14,w68],[w550,w5,w0,w3,w14,w68],[w671,w58,w0,w3,w14,w68],[w671,w5,w231,w3,w14,w68],[w713,w5,w0,w14,w1173,w68],[w713,w0,w14,w1173,w68],[w1174,w5,w0,w14,w68],[w391,w5,w0,w3,w14,w1173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_164 : LevelN true s14_T 5 s14_d_5_164 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 26 [17682503530012254431,1948663718916675149,5416482911784319003,8103922443]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_165 : List (List Nat) := [[w1175,w1176,w5,w0,w14,w68],[w391,w5,w0,w3,w14],[w269,w391,w5,w0,w3,w14],[w253,w269,w5,w0,w182,w14],[w5,w0,w182,w127,w14,w954],[w5,w0,w182,w127,w14,w176],[w269,w58,w0,w3,w127,w14],[w195,w5,w0,w183,w127,w14],[w5,w543,w0,w182,w127,w14],[w5,w142,w0,w3,w14,w68],[w391,w5,w0,w546,w14,w68],[w58,w231,w0,w3,w127,w14],[w391,w58,w0,w3,w127,w14],[w391,w58,w0,w3,w14],[w208,w231,w0,w3,w127,w14],[w391,w208,w0,w3,w127,w14],[w391,w208,w0,w3,w14],[w5,w0,w111,w127,w14,w176],[w391,w5,w231,w0,w3,w14],[w5,w231,w0,w111,w127,w14],[w140,w5,w231,w0,w127,w14],[w5,w0,w546,w127,w14,w176],[w391,w5,w0,w546,w127,w14],[w391,w5,w0,w148,w127,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_165 : LevelN true s14_T 5 s14_d_5_165 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 44 [17826618447889369983,2339142785705141037,7146635798272953840,17342286774875250475,18213365817124365901,63346596650272333,7268770413648600849,2656925842032446974,49388342775]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_166 : List (List Nat) := [[w391,w5,w0,w546,w14,w176],[w76,w391,w5,w0,w3,w14],[w391,w548,w5,w0,w3,w14],[w550,w391,w5,w0,w3,w14],[w391,w5,w142,w0,w3,w14],[w391,w5,w0,w3,w546,w14],[w391,w5,w0,w546,w14],[w1177,w391,w5,w0,w3,w14],[w391,w5,w0,w148,w14],[w550,w391,w5,w0,w3,w68],[w391,w5,w142,w0,w3,w68],[w391,w5,w0,w546,w68],[w58,w231,w0,w111,w14,w68],[w58,w0,w111,w14,w68],[w58,w276,w0,w3,w14,w68],[w269,w58,w0,w182,w14,w68],[w58,w0,w182,w14,w68],[w177,w58,w0,w112,w14,w68],[w58,w0,w112,w14,w68],[w501,w177,w58,w0,w14,w68],[w58,w0,w3,w14,w163,w68],[w58,w0,w3,w14,w749,w68],[w58,w1178,w0,w3,w14,w68],[w58,w0,w3,w14,w757,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_166 : LevelN true s14_T 5 s14_d_5_166 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 49 [1109257519764235487,177011576559138015,17385950594520264607,17326719647514384205,9171384874196473677,465241956240002571,9151469095778180910,3314032159896387059,774265886902312765]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_167 : List (List Nat) := [[w58,w217,w0,w3,w14,w68],[w218,w58,w0,w216,w14,w68],[w58,w0,w216,w14,w68],[w218,w58,w0,w321,w14,w68],[w218,w58,w0,w3,w14,w71],[w208,w231,w0,w111,w14,w68],[w208,w0,w111,w14,w68],[w253,w5,w231,w0,w111,w14],[w5,w276,w231,w3,w14,w68],[w5,w231,w0,w182,w14,w68],[w5,w231,w0,w112,w14,w68],[w177,w5,w0,w111,w14,w68],[w140,w177,w5,w0,w14,w68],[w651,w5,w0,w111,w14,w68],[w651,w140,w5,w0,w14,w68],[w5,w231,w497,w111,w14,w68],[w5,w231,w0,w55,w111,w14],[w1001,w5,w231,w0,w111,w14],[w380,w140,w5,w0,w14,w68],[w5,w231,w0,w187,w14,w68],[w269,w548,w5,w0,w3,w14],[w269,w195,w480,w0,w3,w14],[w480,w5,w276,w0,w3,w14],[w269,w480,w5,w0,w182,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_167 : LevelN true s14_T 5 s14_d_5_167 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 45 [17887722344075972080,16102424722194501260,16068943542754486388,13136419961897350610,17705680478634724848,12055556378898475037,13963214912078427712,3019]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_168 : List (List Nat) := [[w269,w480,w5,w0,w183,w14],[w269,w391,w5,w523,w3,w14],[w391,w5,w523,w3,w14],[w253,w269,w5,w523,w182,w14],[w269,w5,w146,w123,w14],[w269,w391,w5,w146,w3,w14],[w391,w5,w146,w3,w14],[w253,w269,w5,w146,w182,w14],[w5,w276,w146,w3,w14,w68],[w5,w146,w0,w182,w14,w68],[w1179,w5,w146,w3,w14,w68],[w346,w5,w146,w3,w14,w68],[w313,w5,w146,w3,w14,w68],[w313,w146,w3,w14,w68],[w5,w146,w119,w14,w68],[w5,w142,w146,w3,w14,w68],[w269,w5,w146,w182,w14,w68],[w5,w146,w182,w14,w68],[w269,w391,w5,w0,w500,w14],[w391,w5,w0,w500,w14],[w253,w269,w5,w0,w546,w14],[w5,w276,w0,w500,w14,w68],[w269,w391,w5,w0,w123,w14],[w391,w5,w0,w123,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_168 : LevelN true s14_T 5 s14_d_5_168 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 61 [969645866891310303,5616587863101583538,16078430614298758103,598398312687599748,16275739789515257055,14852292939683404575,16074558602498415371,9152963485848248964,12697984891934703371,12054704]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_169 : List (List Nat) := [[w253,w269,w5,w0,w530,w14],[w5,w276,w0,w123,w14,w68],[w269,w5,w0,w530,w14,w68],[w391,w5,w0,w182,w14,w68],[w253,w391,w5,w0,w182,w14],[w253,w391,w5,w0,w546,w14],[w218,w391,w5,w0,w3,w14],[w391,w195,w5,w0,w3,w14],[w380,w391,w5,w0,w3,w14],[w391,w5,w276,w0,w3,w14],[w269,w391,w5,w0,w182,w14],[w391,w5,w0,w3,w182,w14],[w391,w5,w0,w182,w14],[w921,w391,w5,w0,w3,w14],[w269,w391,w5,w0,w183,w14],[w391,w5,w0,w183,w14],[w76,w269,w5,w0,w3,w14],[w269,w391,w5,w0,w546,w14],[w269,w391,w5,w0,w148,w14],[w254,w269,w5,w0,w3,w14],[w253,w269,w5,w0,w216,w14],[w253,w218,w5,w0,w183,w14],[w253,w195,w5,w0,w183,w14],[w136,w269,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_169 : LevelN true s14_T 5 s14_d_5_169 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 43 [310171093337081055,13254239800276153187,17403281044604683487,397687877617530957,5618069969301344159,828582401935728502,5616613592681434610,16121893042289696632,16100137713621924724,2555246724]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_170 : List (List Nat) := [[w253,w269,w5,w0,w187,w14],[w253,w380,w5,w0,w182,w14],[w253,w380,w5,w0,w183,w14],[w253,w5,w276,w0,w182,w14],[w253,w5,w276,w0,w183,w14],[w1180,w269,w5,w0,w3,w14],[w391,w5,w0,w182,w68],[w195,w5,w0,w187,w14,w68],[w195,w5,w0,w188,w14,w68],[w653,w5,w654,w3,w14,w68],[w1181,w195,w0,w3,w14,w68],[w195,w5,w0,w922,w14,w68],[w195,w5,w0,w1182,w14,w68],[w653,w5,w276,w3,w14,w68],[w1183,w195,w0,w3,w14,w68],[w653,w5,w0,w182,w14,w68],[w1183,w195,w0,w182,w14,w68],[w653,w5,w0,w183,w14,w68],[w248,w195,w5,w0,w183,w14],[w617,w5,w655,w3,w14,w68],[w195,w5,w0,w201,w14,w68],[w1184,w195,w5,w0,w14,w68],[w202,w195,w5,w0,w3,w68],[w195,w5,w0,w727,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_170 : LevelN true s14_T 5 s14_d_5_170 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 17 [2991761828997334239,2760126055446184160,13151105615071]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_171 : List (List Nat) := [[w1185,w653,w5,w3,w14,w68],[w1186,w5,w0,w1187,w14,w68],[w195,w5,w0,w3,w741,w14],[w1188,w1189,w5,w0,w14,w68],[w582,w5,w654,w3,w14,w68],[w582,w5,w0,w182,w14,w68],[w582,w5,w0,w183,w14,w68],[w5,w1190,w3,w14,w68],[w373,w5,w276,w3,w14,w68],[w373,w276,w3,w14,w68],[w5,w1191,w276,w3,w14,w68],[w5,w1191,w276,w182,w14,w68],[w158,w276,w0,w3,w14,w68],[w1192,w5,w0,w182,w14,w68],[w5,w0,w1193,w14,w68],[w1183,w5,w0,w183,w14,w68],[w5,w1191,w0,w183,w14,w68],[w1194,w5,w0,w183,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5_171 : LevelN true s14_T 5 s14_d_5_171 := levelStep_fast (nl := 1071) (nx := s14_x_4) (decHints s14_P 18 [13280535550558373087,13344974426209193600,34431569506]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_d_5 : List (List Nat) := (((((((s14_d_5_0 ++ s14_d_5_1) ++ (s14_d_5_2 ++ (s14_d_5_3 ++ s14_d_5_4))) ++ ((s14_d_5_5 ++ s14_d_5_6) ++ (s14_d_5_7 ++ (s14_d_5_8 ++ s14_d_5_9)))) ++ (((s14_d_5_10 ++ s14_d_5_11) ++ (s14_d_5_12 ++ (s14_d_5_13 ++ s14_d_5_14))) ++ ((s14_d_5_15 ++ (s14_d_5_16 ++ s14_d_5_17)) ++ (s14_d_5_18 ++ (s14_d_5_19 ++ s14_d_5_20))))) ++ ((((s14_d_5_21 ++ s14_d_5_22) ++ (s14_d_5_23 ++ (s14_d_5_24 ++ s14_d_5_25))) ++ ((s14_d_5_26 ++ (s14_d_5_27 ++ s14_d_5_28)) ++ (s14_d_5_29 ++ (s14_d_5_30 ++ s14_d_5_31)))) ++ (((s14_d_5_32 ++ s14_d_5_33) ++ (s14_d_5_34 ++ (s14_d_5_35 ++ s14_d_5_36))) ++ ((s14_d_5_37 ++ (s14_d_5_38 ++ s14_d_5_39)) ++ (s14_d_5_40 ++ (s14_d_5_41 ++ s14_d_5_42)))))) ++ (((((s14_d_5_43 ++ s14_d_5_44) ++ (s14_d_5_45 ++ (s14_d_5_46 ++ s14_d_5_47))) ++ ((s14_d_5_48 ++ s14_d_5_49) ++ (s14_d_5_50 ++ (s14_d_5_51 ++ s14_d_5_52)))) ++ (((s14_d_5_53 ++ s14_d_5_54) ++ (s14_d_5_55 ++ (s14_d_5_56 ++ s14_d_5_57))) ++ ((s14_d_5_58 ++ (s14_d_5_59 ++ s14_d_5_60)) ++ (s14_d_5_61 ++ (s14_d_5_62 ++ s14_d_5_63))))) ++ ((((s14_d_5_64 ++ s14_d_5_65) ++ (s14_d_5_66 ++ (s14_d_5_67 ++ s14_d_5_68))) ++ ((s14_d_5_69 ++ (s14_d_5_70 ++ s14_d_5_71)) ++ (s14_d_5_72 ++ (s14_d_5_73 ++ s14_d_5_74)))) ++ (((s14_d_5_75 ++ s14_d_5_76) ++ (s14_d_5_77 ++ (s14_d_5_78 ++ s14_d_5_79))) ++ ((s14_d_5_80 ++ (s14_d_5_81 ++ s14_d_5_82)) ++ (s14_d_5_83 ++ (s14_d_5_84 ++ s14_d_5_85))))))) ++ ((((((s14_d_5_86 ++ s14_d_5_87) ++ (s14_d_5_88 ++ (s14_d_5_89 ++ s14_d_5_90))) ++ ((s14_d_5_91 ++ s14_d_5_92) ++ (s14_d_5_93 ++ (s14_d_5_94 ++ s14_d_5_95)))) ++ (((s14_d_5_96 ++ s14_d_5_97) ++ (s14_d_5_98 ++ (s14_d_5_99 ++ s14_d_5_100))) ++ ((s14_d_5_101 ++ (s14_d_5_102 ++ s14_d_5_103)) ++ (s14_d_5_104 ++ (s14_d_5_105 ++ s14_d_5_106))))) ++ ((((s14_d_5_107 ++ s14_d_5_108) ++ (s14_d_5_109 ++ (s14_d_5_110 ++ s14_d_5_111))) ++ ((s14_d_5_112 ++ (s14_d_5_113 ++ s14_d_5_114)) ++ (s14_d_5_115 ++ (s14_d_5_116 ++ s14_d_5_117)))) ++ (((s14_d_5_118 ++ s14_d_5_119) ++ (s14_d_5_120 ++ (s14_d_5_121 ++ s14_d_5_122))) ++ ((s14_d_5_123 ++ (s14_d_5_124 ++ s14_d_5_125)) ++ (s14_d_5_126 ++ (s14_d_5_127 ++ s14_d_5_128)))))) ++ (((((s14_d_5_129 ++ s14_d_5_130) ++ (s14_d_5_131 ++ (s14_d_5_132 ++ s14_d_5_133))) ++ ((s14_d_5_134 ++ s14_d_5_135) ++ (s14_d_5_136 ++ (s14_d_5_137 ++ s14_d_5_138)))) ++ (((s14_d_5_139 ++ s14_d_5_140) ++ (s14_d_5_141 ++ (s14_d_5_142 ++ s14_d_5_143))) ++ ((s14_d_5_144 ++ (s14_d_5_145 ++ s14_d_5_146)) ++ (s14_d_5_147 ++ (s14_d_5_148 ++ s14_d_5_149))))) ++ ((((s14_d_5_150 ++ s14_d_5_151) ++ (s14_d_5_152 ++ (s14_d_5_153 ++ s14_d_5_154))) ++ ((s14_d_5_155 ++ (s14_d_5_156 ++ s14_d_5_157)) ++ (s14_d_5_158 ++ (s14_d_5_159 ++ s14_d_5_160)))) ++ (((s14_d_5_161 ++ s14_d_5_162) ++ (s14_d_5_163 ++ (s14_d_5_164 ++ s14_d_5_165))) ++ ((s14_d_5_166 ++ (s14_d_5_167 ++ s14_d_5_168)) ++ (s14_d_5_169 ++ (s14_d_5_170 ++ s14_d_5_171))))))))
set_option maxRecDepth 16384 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_0 s14_l_5_1) (LevelN_append s14_l_5_2 (LevelN_append s14_l_5_3 s14_l_5_4))) (LevelN_append (LevelN_append s14_l_5_5 s14_l_5_6) (LevelN_append s14_l_5_7 (LevelN_append s14_l_5_8 s14_l_5_9)))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_10 s14_l_5_11) (LevelN_append s14_l_5_12 (LevelN_append s14_l_5_13 s14_l_5_14))) (LevelN_append (LevelN_append s14_l_5_15 (LevelN_append s14_l_5_16 s14_l_5_17)) (LevelN_append s14_l_5_18 (LevelN_append s14_l_5_19 s14_l_5_20))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_21 s14_l_5_22) (LevelN_append s14_l_5_23 (LevelN_append s14_l_5_24 s14_l_5_25))) (LevelN_append (LevelN_append s14_l_5_26 (LevelN_append s14_l_5_27 s14_l_5_28)) (LevelN_append s14_l_5_29 (LevelN_append s14_l_5_30 s14_l_5_31)))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_32 s14_l_5_33) (LevelN_append s14_l_5_34 (LevelN_append s14_l_5_35 s14_l_5_36))) (LevelN_append (LevelN_append s14_l_5_37 (LevelN_append s14_l_5_38 s14_l_5_39)) (LevelN_append s14_l_5_40 (LevelN_append s14_l_5_41 s14_l_5_42)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_43 s14_l_5_44) (LevelN_append s14_l_5_45 (LevelN_append s14_l_5_46 s14_l_5_47))) (LevelN_append (LevelN_append s14_l_5_48 s14_l_5_49) (LevelN_append s14_l_5_50 (LevelN_append s14_l_5_51 s14_l_5_52)))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_53 s14_l_5_54) (LevelN_append s14_l_5_55 (LevelN_append s14_l_5_56 s14_l_5_57))) (LevelN_append (LevelN_append s14_l_5_58 (LevelN_append s14_l_5_59 s14_l_5_60)) (LevelN_append s14_l_5_61 (LevelN_append s14_l_5_62 s14_l_5_63))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_64 s14_l_5_65) (LevelN_append s14_l_5_66 (LevelN_append s14_l_5_67 s14_l_5_68))) (LevelN_append (LevelN_append s14_l_5_69 (LevelN_append s14_l_5_70 s14_l_5_71)) (LevelN_append s14_l_5_72 (LevelN_append s14_l_5_73 s14_l_5_74)))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_75 s14_l_5_76) (LevelN_append s14_l_5_77 (LevelN_append s14_l_5_78 s14_l_5_79))) (LevelN_append (LevelN_append s14_l_5_80 (LevelN_append s14_l_5_81 s14_l_5_82)) (LevelN_append s14_l_5_83 (LevelN_append s14_l_5_84 s14_l_5_85))))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_86 s14_l_5_87) (LevelN_append s14_l_5_88 (LevelN_append s14_l_5_89 s14_l_5_90))) (LevelN_append (LevelN_append s14_l_5_91 s14_l_5_92) (LevelN_append s14_l_5_93 (LevelN_append s14_l_5_94 s14_l_5_95)))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_96 s14_l_5_97) (LevelN_append s14_l_5_98 (LevelN_append s14_l_5_99 s14_l_5_100))) (LevelN_append (LevelN_append s14_l_5_101 (LevelN_append s14_l_5_102 s14_l_5_103)) (LevelN_append s14_l_5_104 (LevelN_append s14_l_5_105 s14_l_5_106))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_107 s14_l_5_108) (LevelN_append s14_l_5_109 (LevelN_append s14_l_5_110 s14_l_5_111))) (LevelN_append (LevelN_append s14_l_5_112 (LevelN_append s14_l_5_113 s14_l_5_114)) (LevelN_append s14_l_5_115 (LevelN_append s14_l_5_116 s14_l_5_117)))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_118 s14_l_5_119) (LevelN_append s14_l_5_120 (LevelN_append s14_l_5_121 s14_l_5_122))) (LevelN_append (LevelN_append s14_l_5_123 (LevelN_append s14_l_5_124 s14_l_5_125)) (LevelN_append s14_l_5_126 (LevelN_append s14_l_5_127 s14_l_5_128)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_129 s14_l_5_130) (LevelN_append s14_l_5_131 (LevelN_append s14_l_5_132 s14_l_5_133))) (LevelN_append (LevelN_append s14_l_5_134 s14_l_5_135) (LevelN_append s14_l_5_136 (LevelN_append s14_l_5_137 s14_l_5_138)))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_139 s14_l_5_140) (LevelN_append s14_l_5_141 (LevelN_append s14_l_5_142 s14_l_5_143))) (LevelN_append (LevelN_append s14_l_5_144 (LevelN_append s14_l_5_145 s14_l_5_146)) (LevelN_append s14_l_5_147 (LevelN_append s14_l_5_148 s14_l_5_149))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_5_150 s14_l_5_151) (LevelN_append s14_l_5_152 (LevelN_append s14_l_5_153 s14_l_5_154))) (LevelN_append (LevelN_append s14_l_5_155 (LevelN_append s14_l_5_156 s14_l_5_157)) (LevelN_append s14_l_5_158 (LevelN_append s14_l_5_159 s14_l_5_160)))) (LevelN_append (LevelN_append (LevelN_append s14_l_5_161 s14_l_5_162) (LevelN_append s14_l_5_163 (LevelN_append s14_l_5_164 s14_l_5_165))) (LevelN_append (LevelN_append s14_l_5_166 (LevelN_append s14_l_5_167 s14_l_5_168)) (LevelN_append s14_l_5_169 (LevelN_append s14_l_5_170 s14_l_5_171))))))))
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 4122 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := [[w45,w5,w0,w3,w14,w554,w68],[w555,w45,w5,w0,w3,w14,w68],[w1195,w45,w5,w0,w3,w14,w68],[w556,w553,w5,w0,w3,w14,w68],[w297,w556,w5,w0,w3,w14,w68],[w556,w161,w5,w0,w3,w14,w68],[w556,w45,w30,w0,w3,w14,w68],[w56,w556,w45,w5,w3,w14,w68],[w5,w0,w3,w14,w554,w68],[w555,w5,w0,w3,w14,w68],[w45,w5,w0,w3,w14,w557,w68],[w45,w5,w0,w3,w558,w14,w68],[w45,w5,w0,w3,w560,w14,w68],[w561,w553,w5,w0,w3,w14,w68],[w297,w561,w5,w0,w3,w14,w68],[w559,w561,w5,w0,w3,w14,w68],[w561,w45,w30,w0,w3,w14,w68],[w56,w561,w45,w5,w3,w14,w68],[w198,w561,w45,w5,w3,w14,w68],[w5,w0,w3,w14,w1196,w68],[w1197,w5,w0,w3,w14,w68],[w1144,w5,w0,w14,w47,w68],[w297,w553,w5,w0,w3,w14,w68],[w360,w553,w45,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 284 [12656984895560562191,12991378986423495493,12613252085774868306,4449701639842959974,3762268429788509748,3783414302555979693,16103451747224194884,18044512205675016976,6435900239524427642,12970966024087363811,2309843460222960306,1438572427345491714,6193216757675237135,804904836266566517,17823012574497439605,7596114280713721575,7366033770412598841,6863693912433233705,7348270951306956406,3130766399416407831,2368949905917172057,7040134853919160066,230162499949833782,5117007385778728963,12646076942282404622,16930139791794305579,0]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := [[w360,w45,w0,w3,w14,w68],[w31,w553,w45,w5,w3,w14,w68],[w553,w45,w5,w0,w75,w14,w68],[w45,w5,w0,w75,w14,w68],[w562,w553,w45,w5,w0,w14,w68],[w562,w45,w5,w0,w14,w68],[w1198,w45,w5,w0,w3,w14,w68],[w227,w45,w5,w0,w3,w14,w68],[w553,w161,w5,w0,w3,w14,w68],[w559,w553,w5,w0,w3,w14,w68],[w553,w45,w5,w6,w3,w14,w68],[w56,w553,w45,w5,w3,w14,w68],[w198,w553,w45,w5,w3,w14,w68],[w360,w553,w0,w3,w14,w68],[w31,w553,w5,w3,w14,w68],[w553,w5,w0,w3,w75,w14,w68],[w553,w5,w0,w75,w14,w68],[w562,w553,w5,w0,w3,w14,w68],[w562,w553,w5,w0,w14,w68],[w562,w5,w0,w14,w68],[w1198,w5,w0,w3,w14,w68],[w553,w5,w0,w3,w14,w68,w564],[w227,w553,w5,w0,w3,w14,w68],[w227,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 285 [6186585979519820474,18059521873744108458,17334243890031557233,644138853618215448,12999152533226873081,10331526589426131185,17358011007192941746,1801228710157022228,7862043800805514093,8136154052111220607,15244682387602249483,8133361104590113103,2254944975705279998,1964117196322764829,17416687355103289554,4634176588668374901,12317713806782081353,14001498801472319722,12732154136430173981,12253761701127299505,12628359101176461867,12974812191044776379,12613205680400654177,1955671515379134907,9651698195500833611,1948681672370271771,16010773569157922830,9646744013706785257,3711219543461863245,4564413554059936184,9286224291685341954,4275480456850840459,17563705294363178595,461617301]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := [[w553,w5,w6,w0,w3,w14,w68],[w7,w553,w5,w0,w3,w14,w68],[w553,w5,w3,w14,w323,w68],[w56,w553,w5,w3,w14,w68],[w553,w5,w94,w0,w3,w14,w68],[w198,w553,w5,w0,w3,w14,w68],[w553,w5,w0,w3,w14,w47,w68],[w49,w553,w5,w0,w3,w14,w68],[w553,w5,w0,w170,w3,w14,w68],[w553,w5,w0,w3,w14,w68,w91],[w62,w553,w5,w0,w3,w14,w68],[w222,w553,w5,w0,w3,w14,w68],[w553,w5,w0,w3,w14,w68,w176],[w269,w553,w5,w0,w3,w14,w68],[w30,w0,w3,w14,w572,w68],[w5,w0,w17,w3,w14,w572,w68],[w5,w0,w3,w14,w572,w47,w68],[w49,w5,w0,w3,w14,w572,w68],[w41,w5,w0,w3,w14,w572,w68],[w5,w0,w170,w3,w14,w572,w68],[w5,w0,w3,w14,w572,w68,w91],[w62,w5,w0,w3,w14,w572,w68],[w222,w5,w0,w3,w14,w572,w68],[w5,w0,w3,w127,w14,w572,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelN true s14_T 6 s14_d_6_2 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 194 [12473788126142543459,1993435533111073590,3360162416567231994,1965192433148602923,14421231694551915434,1964411797439520834,3907752575145354162,2007183998357508319,5721290295821529955,6945502473024599286,14265734540978406240,13520011278985458991,18035307896524975018,7179229978130624490,17740914109709956707,4321842250152950285,8794954101739615139,11100803974847919674,2645359328830857439,342196665739118086]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_3 : List (List Nat) := [[w5,w0,w3,w14,w572,w68,w176],[w253,w5,w0,w3,w14,w572,w68],[w269,w5,w0,w3,w14,w572,w68],[w5,w0,w3,w14,w571,w68],[w297,w45,w335,w0,w3,w14,w68],[w45,w335,w0,w3,w14,w68],[w297,w45,w5,w581,w3,w14,w68],[w584,w45,w5,w0,w3,w14,w68],[w45,w5,w0,w3,w14,w85,w68],[w297,w161,w5,w0,w3,w14,w68],[w559,w297,w5,w0,w3,w14,w68],[w297,w45,w30,w0,w3,w14,w68],[w297,w45,w5,w6,w3,w14,w68],[w198,w297,w45,w5,w3,w14,w68],[w297,w335,w0,w3,w14,w68],[w297,w5,w581,w0,w3,w14,w68],[w297,w5,w581,w3,w14,w68],[w588,w297,w5,w0,w3,w14,w68],[w297,w5,w0,w3,w152,w14,w68],[w591,w297,w5,w0,w3,w14,w68],[w297,w5,w0,w592,w3,w14,w68],[w584,w297,w5,w0,w3,w14,w68],[w584,w5,w0,w3,w14,w68],[w297,w5,w0,w3,w14,w68,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_3 : LevelN true s14_T 6 s14_d_6_3 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 212 [16865405283661307755,15417439331205393074,16571592590103721023,12270323832222549695,3907617136757094955,12171556302441565062,804915843442668218,12878789907420670507,840654764666695858,3390399778696170490,14631623579956494552,1670697030043697109,6882907265665011192,3428069207992064255,18136535402271530794,13808596841573686029,13154780378616094488,837871569703598752,15019410386818263290,1007468949848833889,1005389094466936764,17793998928382998236,16102896647695972043,16110782551790842832,9288255573135492560,15050814802455345203,2085]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_4 : List (List Nat) := [[w593,w297,w5,w0,w3,w14,w68],[w297,w5,w0,w3,w14,w85,w68],[w5,w0,w3,w14,w85,w68],[w297,w30,w0,w3,w14,w68],[w297,w5,w6,w0,w3,w14,w68],[w297,w7,w5,w0,w3,w14,w68],[w297,w5,w220,w0,w3,w14,w68],[w297,w5,w94,w0,w3,w14,w68],[w198,w297,w5,w0,w3,w14,w68],[w297,w5,w0,w17,w3,w14,w68],[w297,w5,w0,w3,w14,w47,w68],[w297,w49,w5,w0,w3,w14,w68],[w297,w41,w5,w0,w3,w14,w68],[w297,w5,w0,w170,w3,w14,w68],[w297,w5,w0,w3,w14,w68,w91],[w62,w297,w5,w0,w3,w14,w68],[w297,w222,w5,w0,w3,w14,w68],[w297,w5,w0,w3,w127,w14,w68],[w297,w5,w0,w3,w14,w68,w176],[w253,w297,w5,w0,w3,w14,w68],[w297,w269,w5,w0,w3,w14,w68],[w598,w5,w0,w3,w14,w68],[w56,w159,w5,w3,w14,w68],[w159,w5,w0,w3,w14,w47,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_4 : LevelN true s14_T 6 s14_d_6_4 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 224 [17479306679764717048,11316974288275217677,3148283014589108447,7161633275861577976,11594725108394633291,15050838616575078234,3511734194904545962,2025553732156220262,10363028951813634603,1012745526848268322,4261496923840700639,14193669519581622914,16203852369538474806,5728031144364368806,18028313439250938618,15851792038228569613,18437982507593151030,27976743918374669,11684797100809517094,18066768223064161327,2885486907606753123,17352364941096157858,9445545552704605965,16081969105937334502,6890702834976336368,11461091623354849962,1213188434677674]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_5 : List (List Nat) := [[w49,w159,w5,w0,w3,w14,w68],[w159,w5,w0,w170,w3,w14,w68],[w159,w5,w0,w3,w14,w68,w91],[w62,w159,w5,w0,w3,w14,w68],[w222,w159,w5,w0,w3,w14,w68],[w159,w5,w0,w3,w14,w68,w176],[w269,w159,w5,w0,w3,w14,w68],[w164,w161,w45,w0,w3,w14,w68],[w164,w45,w0,w3,w14,w68],[w161,w45,w5,w0,w67,w14,w68],[w45,w5,w0,w67,w14,w68],[w160,w161,w45,w5,w0,w14,w68],[w160,w45,w5,w0,w14,w68],[w45,w5,w0,w3,w14,w163,w68],[w165,w45,w5,w0,w3,w14,w68],[w161,w45,w30,w0,w3,w14,w68],[w161,w45,w5,w6,w3,w14,w68],[w56,w161,w45,w5,w3,w14,w68],[w161,w45,w5,w0,w170,w3,w14],[w62,w161,w45,w5,w0,w3,w14],[w164,w161,w0,w3,w14,w68],[w161,w5,w0,w67,w14,w68],[w160,w161,w5,w0,w14,w68],[w160,w5,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_5 : LevelN true s14_T 6 s14_d_6_5 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 292 [12389647978111078623,14919852077337813859,17225699254021779679,1396403983561928987,6853103122320850015,1237101222377299451,3103237635640000991,1228087951316686862,11817972151253405178,16135267145730760186,4925605942858265089,18090381424590713958,16094473399697113615,16953521379788445185,9817619532957548772,5729689437159199635,134950662022136824,2260598096220977528,17490575637799107114,1525325107811434525,135055340855463707,16104905209907450043,2161166928719165953,17357324994724795456,134875953244360733,18099406012603702780,17632753290873383489,2112034236450488195,17560578085832161409,5441395624030769462,17907457670006300547,1287813144306864413,13275287237916561030,17902122945762561924,4305715098926219549,16149470563066741711,98573969]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_6 : List (List Nat) := [[w161,w5,w0,w3,w14,w163,w68],[w5,w0,w3,w14,w163,w68],[w165,w161,w5,w0,w3,w14,w68],[w165,w5,w0,w3,w14,w68],[w161,w30,w0,w3,w14,w68],[w161,w5,w6,w0,w3,w14,w68],[w161,w5,w6,w3,w14,w68],[w11,w161,w5,w3,w14,w68],[w161,w5,w220,w0,w3,w14,w68],[w161,w5,w3,w14,w323,w68],[w56,w161,w5,w0,w3,w14,w68],[w56,w161,w5,w3,w14,w68],[w161,w5,w0,w17,w3,w14,w68],[w49,w161,w5,w0,w3,w14,w68],[w161,w5,w0,w170,w3,w14],[w62,w161,w5,w0,w3,w14],[w5,w0,w3,w1199,w14,w68],[w1200,w5,w0,w3,w14,w68],[w45,w563,w0,w3,w14,w68],[w45,w5,w0,w3,w14,w149,w68],[w45,w5,w0,w3,w583,w14,w68],[w559,w45,w30,w0,w3,w14,w68],[w559,w56,w45,w5,w3,w14,w68],[w559,w45,w5,w0,w170,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_6 : LevelN true s14_T 6 s14_d_6_6 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 446 [13296616075134105743,12470994123642445297,1287764149830286001,2440857727101825535,11666684112920468721,4692172062527765026,2440724627363205599,1969510209767518644,11320820391883465489,5546331165176830747,16073756041702143087,2160340098164323601,17982778969341370337,8572161780928680360,16111329833751214191,7162466240009400625,5409076150552214179,12228802734809828198,5425672145365835258,10325526590931049275,12266413831562662316,4272573799776103311,17415738478164449435,4297480906539215974,8002513571469832420,4556423039215734439,3393481565410075338,16216240078163081543,1273072684937429424,14935559660637438831,17416582904118374835,3183188409731295852,3907069617971460975,3593654515058846063,3593651147553839165,9948005252375100865,5421076777867995238,1852300078141553563,1037148295882924363,5420991770195333451,1346940896561217435,1576932097096571435,4477534855267167019,5697382431618436641,13910232432757580195,1004649140159642285,2160267294437617480,18277925411673287444,18434652929217720762,17852463819377095709,3187701105273998252,1387635506421903839,990978507377221114]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_7 : List (List Nat) := [[w5,w0,w3,w14,w149,w68],[w5,w0,w3,w583,w14,w68],[w559,w5,w220,w0,w3,w14,w68],[w559,w56,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w511,w68],[w1201,w5,w0,w3,w14,w68],[w174,w30,w0,w3,w14,w68],[w174,w5,w6,w3,w14,w68],[w56,w174,w5,w3,w14,w68],[w174,w5,w0,w17,w3,w14,w68],[w49,w174,w5,w0,w3,w14,w68],[w30,w309,w0,w3,w14,w68],[w45,w30,w15,w3,w14,w68],[w31,w45,w30,w3,w14,w68],[w45,w30,w0,w3,w18,w14,w68],[w16,w45,w30,w0,w3,w14,w68],[w45,w30,w0,w3,w14,w68,w607],[w255,w45,w30,w0,w3,w14,w68],[w45,w30,w6,w0,w3,w14,w68],[w45,w30,w6,w3,w14,w68],[w7,w45,w30,w0,w3,w14,w68],[w11,w45,w30,w3,w14,w68],[w45,w30,w220,w0,w3,w68],[w45,w30,w3,w14,w323,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_7 : LevelN true s14_T 6 s14_d_6_7 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 472 [7214199045316849889,1576932096391496973,12805153560988922155,17415997475629970992,14767867912491441084,11580515918605459634,16072971320032501242,11902629785666501441,2454051293442127029,4186956019259878312,12115398381098034715,2159618634386381598,4746691420781460164,4746696979283975673,14984634785033154845,5841821689116205486,14963855891024725157,13673242668402945709,14146333227185583028,14563414437653032397,17542060327200481186,5899627341381522717,5899462861777747398,15863118205812846024,17346363026883062283,840531745132221725,804451912994391546,17806846699959872085,17411386409761798713,12735706817893225757,1995288950645367474,840717505680842401,17344500185811603935,16657419905099503133,17965386080542356144,5904977642806704838,7052485412545224618,8449967518490766104,6159624528551868327,16131037825284582187,7052406603134553185,7052479450873663101,17657431586667204862,17343897677213726237,12362286784497256221,8174560051767404299,838431541008840975,3121756690801732139,8120192144631706970,16116876864027521503,796758279788516209,12053635889352457146,3394053907263765003,14]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_8 : List (List Nat) := [[w56,w45,w30,w0,w3,w68],[w56,w45,w30,w3,w14,w68],[w56,w45,w30,w3,w68],[w45,w30,w94,w0,w3,w14,w68],[w45,w30,w3,w14,w68,w485],[w198,w45,w30,w0,w3,w14,w68],[w198,w45,w30,w3,w14,w68],[w45,w30,w0,w17,w3,w68],[w45,w30,w0,w3,w14,w47,w68],[w49,w45,w30,w0,w3,w14,w68],[w49,w45,w30,w0,w3,w68],[w45,w30,w0,w170,w3,w14,w68],[w45,w30,w0,w3,w14,w68,w91],[w62,w45,w30,w0,w3,w14,w68],[w222,w45,w30,w0,w3,w14,w68],[w45,w30,w0,w3,w14,w68,w176],[w45,w30,w0,w3,w68,w176],[w253,w45,w30,w0,w3,w68],[w269,w45,w30,w0,w3,w14,w68],[w45,w5,w6,w220,w3,w14,w68],[w56,w45,w5,w6,w3,w14,w68],[w45,w5,w6,w94,w3,w14,w68],[w45,w5,w3,w14,w601,w68],[w41,w45,w5,w6,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_8 : LevelN true s14_T 6 s14_d_6_8 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 471 [1258651344327813899,6488464885709583781,17734606567748187482,11723637869485119994,12374215386150369038,8205289874960285263,13506821995993964025,804915881313770992,16653731669464707306,584888560320902923,18049008574476103857,4746705289869130341,11460295586809302948,2157275947246416052,9358260251972984600,2157517885506550868,11460403339062271848,12732205703606128821,1203553568891698368,1203507572260897247,11639304693387057745,1661291284499671825,1878469802412769759,15572876931768584974,1043277153004556465,804784284861528431,796713280355741927,9187869980925948087,8793592704612109172,12042058913054750716,1692440762101768375,1377529110576037057,8122229962129428959,1809874827360659211,10511296744117992692,10511357678423498611,1665762697858543796,17878721425111679455,2168643610353983243,2160163457112444148,18330177427475652505,8053270326208841757,797619948450970540,2160067825340721649,10444264322457788389,16245013516089628943,2157418702648840609,12731990133909283273,833430574248697360,16797857176112718091,2158263303451677151,10706364861682513095,16077368278744358775,2160039247414709089,2160117235406115904,5176357757452934979,4995710551699237675,11664116826162612551,13021705609934752065,500169749572]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_9 : List (List Nat) := [[w222,w45,w5,w6,w14,w68],[w45,w5,w6,w3,w127,w14,w68],[w269,w45,w5,w6,w3,w14,w68],[w56,w7,w45,w5,w3,w14,w68],[w198,w7,w45,w5,w3,w14,w68],[w45,w5,w3,w14,w105,w68],[w11,w45,w5,w14,w47,w68],[w11,w45,w5,w14,w68,w91],[w11,w45,w5,w3,w127,w14,w68],[w269,w11,w45,w5,w3,w14,w68],[w360,w45,w220,w0,w3,w14,w68],[w56,w45,w5,w220,w3,w14,w68],[w45,w5,w220,w0,w84,w14,w68],[w45,w5,w0,w84,w14,w68],[w168,w45,w5,w220,w0,w14,w68],[w168,w45,w5,w0,w14,w68],[w45,w5,w444,w0,w3,w14,w68],[w270,w45,w5,w0,w3,w14,w68],[w198,w45,w5,w220,w3,w14,w68],[w45,w5,w169,w14,w68],[w45,w5,w3,w127,w14,w323,w68],[w45,w5,w3,w14,w323,w68,w176],[w253,w45,w5,w3,w14,w323,w68],[w269,w45,w5,w3,w14,w323,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_9 : LevelN true s14_T 6 s14_d_6_9 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 318 [15871707492082009766,7052430562675803284,11664169761483551870,18032950876688697668,11836957256909977117,8576856935061294878,15914688773094058763,5423488567215502353,5022881671528516427,16088048894608023028,11664122211311317361,11664170727262208342,16100925715262429512,1054320302569159073,1971855057015060255,17417125221517620751,5312591630180671328,1006008176583394740,16450270608510098413,5449882276402869680,15563611242228457951,10652966652961845686,15050868444964851347,13219271538753728959,10216933596600933872,9894359518214356267,16869917747349622033,2158193850390221018,16469916630981401818,8738269613847145105,5280832617534747103,1948684239684739551,12816992880176520986,12816995154966732562,9942282297411624100,16114402906051043220,16073726713818752945,4273]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_10 : List (List Nat) := [[w109,w45,w5,w3,w14],[w380,w45,w5,w0,w3,w14,w68],[w45,w5,w0,w3,w14,w432,w68],[w56,w45,w5,w94,w3,w14,w68],[w198,w56,w45,w5,w3,w14,w68],[w56,w45,w335,w3,w14,w68],[w98,w56,w45,w5,w3,w14,w68],[w56,w45,w5,w3,w620,w14,w68],[w102,w56,w45,w5,w3,w14,w68],[w56,w45,w5,w841,w3,w14,w68],[w380,w56,w45,w5,w3,w14,w68],[w56,w45,w5,w3,w14,w68,w437],[w126,w56,w45,w5,w3,w14,w68],[w56,w45,w5,w3,w14,w432,w68],[w56,w45,w5,w17,w3,w14,w68],[w56,w45,w5,w3,w14,w47,w68],[w56,w49,w45,w5,w3,w14,w68],[w56,w41,w45,w5,w3,w14,w68],[w56,w45,w5,w170,w3,w14,w68],[w56,w45,w5,w3,w14,w68,w91],[w62,w56,w45,w5,w3,w14,w68],[w56,w222,w45,w5,w3,w14,w68],[w56,w45,w5,w3,w127,w14,w68],[w56,w45,w5,w3,w14,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_10 : LevelN true s14_T 6 s14_d_6_10 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 241 [4940700708661139425,10511932532462263977,15577716971656676500,11177371141030381888,6482089296204579041,2161287720636953055,2161501180758315483,2157659564222308331,873119892371274395,18060931773751863819,1057132810534510502,16102413492646232543,15500815737393377473,16116425130703445851,2158450824473191873,1204644591702865895,13970056221698039290,17806656569656221178,15861098146906049297,15122999320949735903,16073841708884499952,2098098031107633617,827569393598773787,10889134747598215543,3178972439944286687,8618326041066020346,10795655304091601732,17857299924902551034,8186732652139583517,14780238645188809183,10510590067501178362,8204674754741702492,1951943060191567684,12664648942543245498,12013526544863]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_11 : List (List Nat) := [[w253,w56,w45,w5,w3,w14,w68],[w56,w269,w45,w5,w3,w14,w68],[w164,w45,w94,w0,w3,w14,w68],[w45,w5,w94,w0,w70,w14,w68],[w45,w5,w0,w70,w14,w68],[w83,w45,w5,w94,w0,w14,w68],[w83,w45,w5,w0,w14,w68],[w45,w5,w0,w3,w14,w66,w68],[w120,w45,w5,w0,w3,w14,w68],[w45,w5,w94,w0,w3,w127,w14],[w253,w45,w5,w94,w0,w3,w14],[w45,w5,w494,w14,w68],[w131,w45,w5,w3,w14,w68],[w45,w5,w0,w3,w14,w403,w68],[w45,w5,w0,w3,w618,w14,w68],[w198,w45,w5,w0,w3,w127,w14],[w45,w5,w3,w14,w403,w68],[w198,w45,w5,w3,w14,w47,w68],[w198,w41,w45,w5,w3,w14,w68],[w198,w45,w5,w170,w3,w14],[w198,w45,w5,w3,w127,w14],[w622,w45,w5,w0,w3,w14,w68],[w622,w5,w0,w3,w14,w68],[w171,w45,w5,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_11 : LevelN true s14_T 6 s14_d_6_11 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 365 [16140089597527962079,16114127203426439393,16081824244100475073,17411341351632368609,1117030721561513501,6576555855588588930,1012731638321538628,9358298667594842639,16495360187986495446,4451212156633284736,17888264706452416825,17817533153837784589,15896494883501209629,17906839482992489519,7934763506391035933,1004779160590199333,2158660929709869886,4940700651216872814,2157666107406753449,2167520686540972440,5842674569591304618,2169188965495478949,16080969013332183565,842131921337114289,6128179713484510507,2157725727411839291,16275887087808097150,1937074581506226552,16075446387199827726,16131363839670090721,2157636675304365793,16835653412034034703,16797724980461566224,17501443220376067568,1918827126323101469,10923893844702990513,826835116698777187,3114763161654202007,6128997439206766891,14194975606894183449,17345443669096763163,7858205]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_12 : List (List Nat) := [[w770,w45,w5,w0,w3,w14,w68],[w45,w5,w0,w17,w14,w47,w68],[w45,w5,w0,w17,w14,w68,w91],[w621,w45,w5,w0,w3,w14,w68],[w621,w5,w0,w3,w14,w68],[w45,w46,w0,w3,w14,w68],[w45,w5,w200,w3,w14,w68],[w45,w5,w0,w170,w14,w47,w68],[w45,w5,w0,w3,w14,w512,w68],[w619,w45,w5,w0,w3,w14,w68],[w619,w5,w0,w3,w14,w68],[w45,w574,w0,w3,w14,w68],[w45,w5,w0,w3,w14,w1062,w68],[w49,w41,w45,w5,w0,w14,w68],[w49,w222,w45,w5,w0,w14,w68],[w1202,w45,w5,w0,w3,w14,w68],[w1202,w5,w0,w3,w14,w68],[w45,w5,w43,w3,w14,w68],[w45,w5,w0,w3,w288,w14,w68],[w62,w41,w45,w5,w0,w14,w68],[w624,w45,w5,w0,w3,w14,w68],[w624,w5,w0,w3,w14,w68],[w199,w45,w0,w3,w14,w68],[w278,w45,w5,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_12 : LevelN true s14_T 6 s14_d_6_12 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 340 [11476122892090280456,5729105607091232250,4925608129237283295,6985336198658278927,6179465664639153059,17347690901015058006,12877398083180912141,5539954494724312642,6986882009414380318,4912102605918695871,1004463105145626411,8019396997223302595,17626840384442601295,16116323809893670902,16275955305912249329,7409431900870768958,17359549349778568086,4138026808189987869,9592087349174334143,4403940894880527705,16131010236017315273,8642934400762082801,6576481712494999904,12733965895281632820,12805531125026042944,5814343606218306737,3100919597795644446,18383118815236911583,7511857882728559071,7366052357466752185,2477456360332980659,6426888691869748886,16089687957020543861,9015626914623687392,1846227297227444457,17431511298864982841,6049388951399390493,62068481928]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_13 : List (List Nat) := [[w45,w5,w0,w3,w14,w349,w68],[w93,w45,w5,w0,w3,w14,w68],[w192,w45,w5,w0,w3,w14,w68],[w192,w5,w0,w3,w14,w68],[w45,w5,w72,w3,w14,w68],[w45,w5,w0,w3,w513,w14,w68],[w181,w45,w5,w0,w3,w14,w68],[w193,w45,w5,w0,w3,w14,w68],[w193,w5,w0,w3,w14,w68],[w45,w5,w0,w3,w14,w357,w68],[w45,w5,w0,w3,w578,w14,w68],[w1203,w45,w5,w0,w3,w14,w68],[w45,w5,w611,w3,w14,w68],[w45,w5,w0,w3,w14,w612,w68],[w45,w5,w0,w1204,w3,w14,w68],[w5,w0,w3,w127,w14,w1205,w68],[w650,w45,w5,w0,w3,w14,w68],[w650,w5,w0,w3,w127,w14,w68],[w650,w5,w0,w3,w14,w68],[w45,w5,w3,w127,w14,w1112,w68],[w671,w45,w5,w0,w3,w14,w68],[w671,w45,w5,w3,w127,w14,w68],[w671,w45,w5,w3,w14,w68],[w269,w45,w5,w0,w3,w127,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_13 : LevelN true s14_T 6 s14_d_6_13 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 291 [8043713569718400335,16080982276205305761,3313138278166649041,17418023599963048752,7129725551009795035,16592177213029487636,13744792746016841968,1027200175153689361,7112920139142320607,8426237166499398699,2157469477262303455,7574478509477900578,2159839761555342417,11962369445856363631,3313152613128467723,5020702114920213376,10489827041830100742,12914465879727597899,16075142689806364145,5411599547927959697,12695083235124317683,207010259709961402,11592175293240031581,4925607716465889722,4912169790973589035,14147285332731748139,2160038976343524701,16114121714447867817,15338188504371495442,3310340039217318799,9378793100184603969,18239531292912262667,9805762114767825707,10426592559388044043,1953237649075150425,763142121130888]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_14 : List (List Nat) := [[w45,w5,w0,w3,w127,w14,w176],[w177,w45,w5,w0,w3,w14,w68],[w177,w5,w0,w3,w14,w68],[w45,w58,w0,w3,w14,w68],[w45,w5,w231,w0,w3,w14,w68],[w616,w45,w5,w0,w3,w14,w68],[w616,w5,w0,w3,w14,w68],[w45,w5,w146,w0,w3,w14,w68],[w45,w5,w146,w3,w14,w68],[w45,w5,w0,w500,w14,w68],[w45,w5,w0,w123,w14,w68],[w253,w269,w45,w5,w0,w3,w14],[w269,w652,w5,w0,w3,w14,w68],[w269,w617,w5,w0,w3,w14,w68],[w617,w45,w5,w0,w3,w14,w68],[w617,w5,w0,w3,w14,w68],[w269,w45,w195,w0,w3,w14,w68],[w45,w195,w0,w3,w14,w68],[w269,w45,w5,w654,w3,w14,w68],[w269,w45,w5,w276,w3,w14,w68],[w45,w5,w276,w0,w3,w14,w68],[w45,w5,w276,w3,w14,w68],[w269,w45,w5,w0,w182,w14,w68],[w45,w5,w0,w182,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_14 : LevelN true s14_T 6 s14_d_6_14 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 352 [3310474608686249151,574412643481023089,1359821461235118305,17920124328056955707,13969949569124778438,14465577487094320671,17433680285180960520,3110603405570211597,16279701164807675100,2159496771035407024,3522108551410041273,796594117498536806,3102445366310456769,12838373983483794098,7129673600143010594,3101593320364815935,1249072773332857009,1005920214579167556,4686858408951880511,11040884073375588110,2454942218534121907,2130729337489526417,16073644560489582225,18235883091345143570,9233188413014466861,3729300308606270523,8871519668219847526,16078464140167397855,6347017592131941154,2808310001999160031,3135118822355427208,12817114925782654763,2512914591900376568,17668234800576151762,15087390779018023469,4263552303898526384,12878201187684497451,11028767832357909427,17924658526813115665,2512795223163719981,7369115240470077252,9223898758731748084,4890788108839045120,808575950606]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_15 : List (List Nat) := [[w269,w45,w5,w0,w183,w14,w68],[w45,w5,w0,w183,w14,w68],[w5,w0,w3,w14,w656,w68,w176],[w269,w5,w0,w3,w14,w656,w68],[w5,w0,w3,w14,w1206,w68],[w5,w0,w3,w14,w656,w68,w1207],[w1208,w5,w0,w3,w14,w656,w68],[w1208,w5,w0,w3,w14,w68],[w56,w5,w22,w3,w14,w68],[w5,w0,w22,w658,w14,w68],[w660,w5,w0,w22,w14,w68],[w660,w5,w0,w14,w68],[w5,w0,w1209,w3,w14,w68],[w5,w0,w22,w3,w14,w68,w659],[w657,w5,w0,w22,w3,w14,w68],[w657,w5,w0,w3,w14,w68],[w5,w0,w22,w3,w14,w68,w176],[w269,w5,w0,w22,w3,w14,w68],[w5,w0,w3,w127,w14,w1210],[w5,w0,w3,w1211,w14,w68],[w1212,w5,w0,w3,w14,w68],[w5,w6,w206,w3,w14,w68],[w56,w5,w206,w3,w14,w68],[w5,w0,w206,w69,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_15 : LevelN true s14_T 6 s14_d_6_15 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 429 [3312118447426579960,11040989640758524242,134983803981476851,16648151919467430017,2512969644803821200,5486192866521910187,9420139725123322457,13052881109190725813,9370649064474873472,13261836926291422709,9456293553841095346,13275501773360169190,12813217929094149456,16297948387585842241,16482360017200814916,4914715937292534194,11053034915680673563,1382026429007263515,12746343168936569161,8738282775878955009,9419381994410860606,804880685931296845,9455323258337473208,17450869814366013467,17635571532994978224,6407825310678000429,17081736819137459125,3310629767021256507,5411434164838472259,12835454788556902672,800322099300346640,12876088363062551395,3675190437879306258,12948889144184951266,16472842841547804192,6441911720675202192,1204184358502089877,3173649102791052046,7146636860841975614,16076587528273190683,9032954974137833778,5993712642850848136,16107742952805713988,214602203679538]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_16 : List (List Nat) := [[w205,w5,w0,w206,w14,w68],[w205,w5,w0,w14,w68],[w5,w0,w206,w3,w14,w203,w68],[w5,w0,w3,w14,w203,w68],[w204,w5,w0,w206,w3,w14,w68],[w204,w5,w0,w3,w14,w68],[w5,w0,w206,w3,w127,w14],[w253,w5,w0,w206,w3,w14],[w23,w5,w6,w3,w127,w14,w68],[w269,w23,w5,w6,w3,w14,w68],[w56,w1213,w5,w3,w14,w68],[w380,w56,w23,w5,w3,w14,w68],[w126,w56,w23,w5,w3,w14,w68],[w56,w23,w5,w3,w14,w68,w176],[w56,w269,w23,w5,w3,w14,w68],[w23,w5,w3,w14,w403,w68],[w198,w23,w5,w3,w127,w14],[w5,w0,w3,w14,w1214,w68],[w207,w23,w0,w3,w14,w68],[w671,w23,w5,w3,w14,w68],[w5,w0,w665,w3,w14,w68],[w23,w58,w0,w3,w14,w68],[w1215,w5,w0,w3,w14,w68],[w23,w5,w146,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_16 : LevelN true s14_T 6 s14_d_6_16 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 483 [1117104846915650713,10692440488986383372,4963861761010563144,2195861738244746744,4818673500075188336,11758319558952184592,1056962184439739103,12334140209715299039,7156873379166530347,6248756680550221923,16071963244865129253,1048831699589134386,2428937401619131163,13389682326267717170,17431344183275205041,13080793854693664801,1725081346861727920,1831576426673969544,820201731749583249,795997137991294734,6166716833529526091,4662363725319441181,2092778839300236636,11980383611901980145,6246863266156856031,16073728137534915295,12759229569665620546,797484138336686770,12731969807739564257,4818582281424800528,3135279202231720347,9608520318803192587,12733940599107633887,1948733800352853488,1288239704171395099,2164842787846877451,13821742856075414315,3310452182799724724,3108012792975797220,16099079361393664689,16072906453134940226,815755544195444818,10127470630750003425,1455471420676896944,17922274961617629474,3103563651892745261,2703656982261408043,797434051071959378,12731871516239397089,1538420257217126929,1]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_17 : List (List Nat) := [[w666,w5,w0,w3,w14,w68],[w23,w5,w276,w3,w14,w68],[w1216,w5,w0,w3,w14,w68],[w1217,w5,w0,w3,w14,w68],[w670,w5,w0,w3,w14,w68],[w56,w25,w5,w3,w14,w68],[w25,w5,w0,w3,w127,w14,w68],[w269,w25,w5,w0,w3,w14,w68],[w736,w5,w3,w14,w68],[w26,w5,w0,w14,w47,w68],[w5,w220,w0,w3,w14,w1218,w68],[w56,w5,w0,w3,w14,w1218,w68],[w5,w673,w0,w3,w14,w1218,w68],[w5,w673,w0,w3,w14,w68],[w5,w94,w0,w3,w14,w1218,w68],[w5,w0,w3,w127,w14,w1218,w68],[w269,w5,w0,w3,w14,w1218,w68],[w5,w0,w3,w14,w1219,w1218,w68],[w5,w0,w3,w14,w1219,w68],[w1220,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w716],[w5,w0,w3,w14,w717],[w675,w5,w0,w3,w14,w68],[w27,w5,w0,w14,w47,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_17 : LevelN true s14_T 6 s14_d_6_17 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 375 [3725236345353481019,15052077057047679846,953367890746012592,12878187978528078651,6967267983468057522,10441062660047252267,13356299365738162987,3127234913261792097,3127105323987511449,3110580957664511531,10439485299591818744,15109826959590445791,1049819582250040026,9897672477785608927,16804156824517533506,2193784211526721073,16376274832383160800,4147872787342307760,6137831888434606083,16081020236854539701,5971554697193847856,17978977000256769638,8443677948319061293,155427114927530024,6031870986626739080,13116874867798663944,64882952996676274,3596414608019041067,16293620906522173726,2193784213942197809,424215783457829344,3703710532804719646,17345949375861523285,7603534093818081549,6564923461882229830,3365643]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_18 : List (List Nat) := [[w1221,w5,w0,w3,w14,w68],[w27,w1222,w5,w0,w3,w14,w68],[w1222,w5,w0,w3,w14,w68],[w27,w5,w6,w0,w14,w68],[w7,w27,w5,w0,w14,w68],[w27,w5,w94,w0,w3,w14,w68],[w49,w27,w5,w0,w14,w68],[w27,w5,w0,w14,w68,w91],[w62,w27,w5,w0,w14,w68],[w269,w27,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w755,w68],[w756,w5,w0,w3,w14,w68],[w1223,w5,w0,w14,w47,w68],[w5,w220,w0,w3,w14,w68,w680],[w56,w5,w0,w3,w14,w68,w680],[w5,w682,w0,w3,w14,w68],[w5,w0,w3,w127,w14,w680],[w5,w0,w3,w1224,w14,w68],[w684,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w1225,w68],[w5,w0,w3,w1226,w14,w68],[w7,w686,w5,w0,w14,w68],[w686,w5,w220,w0,w3,w14,w68],[w56,w686,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_18 : LevelN true s14_T 6 s14_d_6_18 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 456 [7386660631759467190,16148600946572833456,12878143420618525472,3462819734789569266,337914764125024803,3698919032001792046,10377141314645366528,7350039216140147470,10787726075412985177,5971588506406746123,5971521562599981576,14430429496686900,12745287001876751991,16071749339488926981,17357730938886163282,3312729846120961325,1040335036976477173,3130759197216145552,16155365556090392809,12940347453478470176,2203235493727843937,12913072476223904560,3462863700986121009,2405730488547651587,16071977311296185055,1018122664355845218,3310624017539804659,10377757342340144998,1330301257375834847,9668650208018705905,5886962461594279714,1216590985207100683,7124506826710788907,3594488291084394298,2982191236793949966,6435900238718886158,12766319430957490403,3906364765011022098,16166677160902517278,410725158510159504,6597914742344789497,5932049401579569283,12987897]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_19 : List (List Nat) := [[w686,w5,w0,w14,w47,w68],[w686,w5,w0,w3,w127,w14],[w24,w5,w0,w14,w601,w68],[w56,w7,w24,w5,w14,w68],[w7,w24,w5,w0,w127,w14,w68],[w269,w7,w24,w5,w0,w14,w68],[w5,w220,w0,w687,w3,w14,w68],[w5,w0,w687,w3,w14,w68],[w56,w24,w5,w220,w3,w14,w68],[w24,w5,w220,w0,w84,w14,w68],[w24,w5,w444,w0,w3,w14,w68],[w270,w24,w5,w0,w3,w14,w68],[w24,w5,w220,w0,w14,w47,w68],[w24,w5,w220,w0,w14,w68,w91],[w1227,w5,w0,w3,w14,w68],[w1217,w56,w5,w0,w3,w14,w68],[w102,w56,w24,w5,w0,w14,w68],[w380,w24,w5,w0,w3,w14,w68],[w24,w5,w0,w3,w14,w432,w68],[w56,w24,w5,w94,w3,w14,w68],[w56,w24,w5,w0,w14,w47,w68],[w56,w24,w5,w0,w14,w68,w91],[w5,w94,w0,w688,w3,w14,w68],[w5,w0,w688,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_19 : LevelN true s14_T 6 s14_d_6_19 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 295 [3683387802467909734,12703303643456991323,9224360510928457221,5405308267322728320,4675592993773990112,3675049738902390531,13349828817662456576,6572610970984832912,3311090661438911547,10786884354993140726,17739099392299326299,2905724645814983467,13790830387250420610,3869495610996135361,7171335026287440568,16075367930408809907,3141636318525350514,9378804855325701675,4133061707355765083,10788715052842439391,3312456569756080948,5971569893542422566,7148823767604906386,5073074028486798836,13155669822009733855,23171132477352802,64839486079367433,6165912168359992107,680852315608666883]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_20 : List (List Nat) := [[w24,w5,w94,w0,w70,w14,w68],[w24,w5,w0,w3,w14,w66,w68],[w120,w24,w5,w0,w3,w14,w68],[w24,w5,w94,w0,w14,w47,w68],[w24,w5,w94,w0,w3,w127,w14],[w24,w5,w200,w0,w14,w68],[w24,w5,w0,w127,w14,w47,w68],[w269,w24,w5,w0,w14,w47,w68],[w24,w5,w72,w0,w14,w68],[w24,w5,w72,w14,w68],[w181,w24,w5,w0,w14,w68],[w24,w5,w0,w14,w357,w68],[w5,w0,w3,w127,w14,w1228,w68],[w5,w0,w3,w14,w1228,w68],[w671,w24,w5,w0,w3,w14,w68],[w24,w5,w0,w127,w14,w1173,w68],[w269,w24,w5,w0,w3,w127,w14],[w269,w694,w5,w0,w3,w14,w68],[w694,w5,w0,w3,w14,w68],[w24,w5,w276,w0,w3,w14,w68],[w269,w24,w5,w0,w182,w14,w68],[w5,w696,w94,w3,w14,w68],[w5,w696,w0,w3,w127,w14,w68],[w5,w696,w0,w3,w14,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_20 : LevelN true s14_T 6 s14_d_6_20 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 308 [6572356044764743088,3798555334066991839,3870125757804256091,3310382318626201449,5071065768418871447,15433265326276364574,14467701235723051,12804663321310998004,2162924527932365572,3110580677069955140,16083312141341692993,1036355986746458738,4701207511584080896,3311525810541702676,17170535672579319,7356680527822138155,1156390322562164275,1026630358660100097,4147835815477805791,3126261204649402371,2750400528500622047,13128937785923928867,17548291765863525872,5201077419166418989,6581263384898644840,3472876930261736235,1010413459028859651,12710102859564483295,2749055371586515077,4951255075585213782,17632846493412969246,326561499557885997]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_21 : List (List Nat) := [[w253,w5,w696,w0,w3,w14,w68],[w269,w5,w696,w0,w3,w14,w68],[w5,w220,w0,w3,w14,w48,w68],[w56,w5,w0,w3,w14,w48,w68],[w5,w697,w0,w3,w14,w68],[w5,w94,w0,w3,w14,w48,w68],[w198,w5,w0,w3,w14,w48,w68],[w5,w0,w3,w127,w14,w48,w68],[w5,w0,w3,w14,w48,w68,w176],[w253,w5,w0,w3,w14,w48,w68],[w269,w5,w0,w3,w14,w48,w68],[w5,w0,w3,w14,w699,w68],[w212,w5,w0,w3,w14,w68],[w212,w5,w3,w14,w68],[w5,w94,w0,w3,w29,w14,w68],[w198,w5,w0,w3,w29,w14,w68],[w1229,w5,w0,w3,w14,w68],[w5,w0,w3,w29,w14,w68,w176],[w269,w5,w0,w3,w29,w14,w68],[w5,w220,w0,w3,w14,w68,w703],[w56,w5,w0,w3,w14,w68,w703],[w5,w94,w0,w3,w14,w703],[w5,w704,w0,w3,w14,w68],[w5,w0,w3,w1230,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_21 : LevelN true s14_T 6 s14_d_6_21 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 330 [9430421725087298114,16092582233212666998,4846127373381884546,1029110471196882790,6594078508889834207,16131088695010928795,17615308969417342082,2911337973632395309,4288899471282733744,10196958119972004707,6212261895059192183,12818386331981981797,661454067053366081,3310621489430277748,16664568433448258329,12939649987641821001,8672013098343280113,2770428131137156507,2357867540819309115,8532126348012073648,9760623873386227251,3312036238347843703,3311194417086816569,12836583515075141961,2959243817996856816,10583248027752752142,3139775440307429975,3310624221549497889,3311271997087632281,5815584365630005897,16313742230902157835,0]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_22 : List (List Nat) := [[w1231,w5,w0,w3,w14,w68],[w708,w5,w0,w3,w14,w68],[w5,w220,w0,w3,w711,w14,w68],[w56,w5,w0,w3,w711,w14,w68],[w5,w94,w0,w3,w711,w14],[w198,w5,w0,w3,w711,w14],[w5,w0,w3,w14,w710,w68],[w1232,w5,w0,w3,w14,w68],[w4,w5,w6,w94,w14,w68],[w4,w5,w6,w0,w127,w14,w68],[w269,w4,w5,w6,w0,w14,w68],[w5,w220,w0,w1233,w3,w14,w68],[w56,w4,w5,w220,w3,w14,w68],[w4,w168,w5,w220,w0,w14,w68],[w49,w4,w5,w220,w0,w14,w68],[w62,w4,w5,w220,w0,w14,w68],[w1234,w56,w5,w0,w3,w14,w68],[w98,w56,w4,w5,w0,w14,w68],[w56,w4,w5,w94,w3,w14,w68],[w56,w49,w4,w5,w0,w14,w68],[w62,w56,w4,w5,w0,w14,w68],[w4,w5,w0,w3,w14,w66,w68],[w4,w120,w5,w0,w3,w14,w68],[w49,w4,w5,w94,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_22 : LevelN true s14_T 6 s14_d_6_22 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 318 [4220681358224306865,149293948562597451,12927077475433550368,8594949834366120881,2000151315880276196,2237011389783924551,11479555461984115835,7315644598298837179,16088410724219503973,72260570990251922,2689790288125625860,11736115031114268708,16802357856860598961,3996295910893943711,3110709857784133174,8302216705048138167,1011932275576021607,13115608601001947575,11190208140624479332,5405496049083375691,5076879783030126432,8387751026294879331,16097175883489948854,17600078037045953698,17699955018379000109,12940146709738252845,8532682993212993012,8522133631477669750,4153127384799993974,163145488]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_23 : List (List Nat) := [[w62,w4,w5,w94,w0,w14],[w253,w4,w5,w94,w0,w3,w14],[w4,w5,w0,w3,w14,w403,w68],[w4,w5,w0,w3,w618,w14,w68],[w198,w4,w5,w0,w3,w127,w14],[w4,w5,w50,w0,w14,w68],[w49,w4,w5,w0,w127,w14,w68],[w49,w269,w4,w5,w0,w14,w68],[w4,w5,w279,w0,w14,w68],[w4,w5,w0,w14,w357,w68],[w207,w4,w0,w3,w14,w68],[w671,w4,w5,w0,w3,w14,w68],[w4,w5,w0,w3,w127,w14,w176],[w4,w58,w0,w3,w14,w68],[w4,w5,w231,w0,w3,w14,w68],[w4,w5,w146,w0,w3,w14,w68],[w4,w5,w146,w3,w14,w68],[w253,w269,w4,w5,w0,w3,w14],[w4,w5,w276,w0,w3,w14,w68],[w297,w51,w30,w0,w3,w14,w68],[w51,w30,w581,w0,w3,w14,w68],[w30,w581,w0,w3,w14,w68],[w1235,w51,w30,w0,w3,w14,w68],[w51,w30,w0,w3,w718,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_23 : LevelN true s14_T 6 s14_d_6_23 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 290 [10684304455561645641,13160326527119372516,8536017302884946985,834307170033426531,5138125125736637151,16086864892169204407,7427388510068135074,1347334158351438899,34390474870199089,1233551651089652019,6918431437298412331,16874412430625801206,3312540126110855347,2879131270490311482,3924716312179433233,12889295733843342518,16108403400661738240,16108470066969843586,10127472965686789778,3929441212542968032,10965685309472728928,3310340021042925667,123249218492760347,16167180496474800162,17359797074090733040,13663687192121158150,795737432668549810,16191763232089881131,827305528165877745,7177380977321180412,2849087]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_24 : List (List Nat) := [[w820,w51,w30,w0,w3,w14,w68],[w51,w30,w0,w317,w3,w14,w68],[w218,w51,w30,w0,w3,w14,w68],[w218,w30,w0,w3,w14,w68],[w51,w30,w0,w3,w14,w68,w322],[w785,w51,w30,w0,w3,w14,w68],[w51,w30,w0,w3,w14,w71,w68],[w30,w0,w3,w14,w71,w68],[w51,w30,w0,w3,w18,w14,w68],[w51,w16,w30,w0,w3,w14,w68],[w51,w30,w0,w3,w14,w68,w607],[w51,w255,w30,w0,w3,w14,w68],[w51,w30,w6,w0,w3,w14,w68],[w51,w7,w30,w0,w3,w14,w68],[w51,w30,w220,w0,w3,w68],[w51,w56,w30,w0,w3,w68],[w51,w30,w94,w0,w3,w14,w68],[w198,w51,w30,w0,w3,w14,w68],[w51,w30,w0,w17,w3,w68],[w51,w30,w0,w3,w14,w47,w68],[w51,w49,w30,w0,w3,w14,w68],[w51,w49,w30,w0,w3,w68],[w51,w30,w0,w170,w3,w14,w68],[w51,w30,w0,w3,w14,w68,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_24 : LevelN true s14_T 6 s14_d_6_24 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 237 [16121529806137800311,5904801694502427826,1207773919990166239,7491033267481292273,12766320392462137215,3310475421462634727,3312048839735316828,17545914394519723900,16126314925036383277,3102186267945336258,16073660628244441932,8264587434276025042,1348747561504567987,3312330314301813425,1041768760653045565,11580675347508440565,3137933572792060702,16100845542548839211,796753072443430866,3311974522935942923,1953174066648820380,17657361992590221067,13390010641443684177,1948646671905533425,15195106857153254111,795860724573229342,12876562929276155853,8122238826846031473,9207177772708786455,4605487313171720987,16347925669247221625,16347916061966931825,1967560603335843682,17790027073658126183,3310621689545195053,142]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_25 : List (List Nat) := [[w62,w51,w30,w0,w3,w14,w68],[w51,w222,w30,w0,w3,w14,w68],[w51,w30,w0,w3,w14,w68,w176],[w51,w30,w0,w3,w68,w176],[w253,w51,w30,w0,w3,w68],[w51,w269,w30,w0,w3,w14,w68],[w360,w30,w0,w3,w14,w68],[w30,w5,w0,w75,w14,w68],[w562,w30,w5,w0,w14,w68],[w227,w30,w5,w0,w3,w14,w68],[w553,w5,w15,w3,w14,w68],[w553,w5,w0,w3,w18,w14,w68],[w16,w553,w5,w0,w3,w14,w68],[w553,w5,w0,w3,w14,w68,w607],[w255,w553,w5,w0,w3,w14,w68],[w553,w30,w80,w0,w3,w14,w68],[w56,w553,w30,w5,w3,w68],[w49,w553,w30,w5,w0,w3,w68],[w553,w30,w5,w0,w3,w68,w176],[w5,w0,w15,w3,w14,w68,w607],[w30,w80,w0,w15,w3,w14,w68],[w7,w30,w5,w15,w3,w14,w68],[w30,w5,w220,w15,w3,w68],[w30,w5,w94,w15,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_25 : LevelN true s14_T 6 s14_d_6_25 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 316 [17759401620375462623,3327581488964111661,16220693909584293362,6642230109528900336,17400521044450290449,1347337983341219373,3312131572477397774,800248823635108334,16347805869274216369,800248939336904191,16077619710844385803,4552570366410732274,17416812698993888795,13533793754541940525,7042414904557322673,5412059212507361478,15632802508237900555,1990360076395852219,12747217957024882444,16068873668567571313,14928860035381509106,3312980618052153783,16076597979076700959,11653656792565415410,1993435533111456479,885686760967039547,2250401178510634483,2323277981721574897,16077619711053788346,18298933542197786866,3146397924486012689,17500738681639209898,17357358891637207476,17425275640027541293,17500830672470626365,4464760338720435702,6270100896825080384,6535444604987129328,11546650027611884370,13619975714865087455,10732146021082463154,6170407280996625691,1993410044231395867,12804272617729113594,18087546376416178881,797913474601259325]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_26 : List (List Nat) := [[w30,w5,w0,w167,w14,w68],[w230,w30,w5,w0,w14,w68],[w30,w5,w0,w727,w3,w14,w68],[w30,w5,w0,w727,w3,w14],[w129,w30,w5,w0,w3,w14],[w30,w5,w0,w15,w3,w68,w176],[w36,w30,w0,w3,w14,w68],[w30,w5,w0,w233,w3,w14,w68],[w728,w31,w5,w3,w14,w68],[w728,w5,w0,w3,w14,w68,w607],[w728,w30,w80,w0,w3,w14,w68],[w56,w728,w30,w5,w3,w68],[w728,w30,w5,w0,w3,w68,w176],[w729,w30,w5,w0,w3,w14,w68],[w31,w5,w0,w3,w18,w14,w68],[w31,w16,w5,w0,w3,w14,w68],[w31,w5,w0,w3,w14,w68,w607],[w31,w255,w5,w0,w3,w14,w68],[w31,w30,w80,w0,w3,w14,w68],[w7,w31,w30,w5,w3,w14,w68],[w31,w30,w5,w220,w3,w68],[w31,w30,w5,w94,w3,w14,w68],[w49,w31,w30,w5,w0,w3,w68],[w31,w30,w5,w0,w3,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_26 : LevelN true s14_T 6 s14_d_6_26 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 353 [51636657611712267,16100564274517799856,8620474488092261379,12252900184519215980,4254635276501051989,16072974352280236522,10393736755140408083,12370829483467733003,9968060314664648177,17431908351103800287,1431879289852813629,1203834533015761079,5899610925178070362,17346951772522618397,16118105848007353629,1446745307902035987,3144271980554572203,16869171020315884075,1432087625568481714,13263578692281389499,4466748254650973681,3310350351698693345,1432041029515586303,12683226286709929308,17427682878262754808,2467393307245531453,1993418609858050571,1432050127699435434,1314472405080449470,17383317472122322426,14030155036162776859,811278986971425648,4225823266234061686,12829455981825013098,12115773104315835776,2584945506027393560,18136753615030861306,4466039701319533117,5828140719338151874,12806560635107019693,15862767620049711569,12732153002858754481,2013740140825913584,827060356918916875,13884910114549603831,11650537486934073107,78815]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_27 : List (List Nat) := [[w1236,w31,w5,w0,w3,w14,w68],[w1237,w31,w5,w0,w3,w14,w68],[w729,w31,w5,w0,w3,w14,w68],[w729,w5,w0,w3,w14,w68],[w1238,w31,w5,w0,w3,w14,w68],[w5,w1239,w0,w3,w14,w68],[w31,w5,w6,w0,w3,w14,w68],[w31,w5,w3,w44,w14,w68],[w7,w31,w5,w0,w3,w14,w68],[w7,w31,w5,w3,w14,w68],[w31,w5,w220,w3,w14,w68],[w39,w31,w5,w3,w14,w68],[w31,w5,w94,w0,w3,w14,w68],[w31,w5,w94,w3,w14,w68],[w198,w31,w5,w0,w3,w14,w68],[w766,w31,w5,w3,w14,w68],[w31,w5,w0,w3,w14,w47,w68],[w49,w31,w5,w0,w3,w14,w68],[w31,w5,w0,w170,w3,w14,w68],[w31,w5,w0,w3,w14,w68,w91],[w62,w31,w5,w0,w3,w14,w68],[w222,w31,w5,w0,w3,w14,w68],[w31,w5,w0,w3,w14,w68,w176],[w269,w31,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_27 : LevelN true s14_T 6 s14_d_6_27 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 324 [2584838256682221046,17952437871125638341,13421639429250818877,16610185287765768320,9417792659540095872,16092274039635590158,6353366255852529699,796716386488823989,12901593382415382539,795917615214758704,3737893250346644495,850114038083042807,12298676586387552822,4464209740359274267,841519286788862867,13054627179985624843,2097299863075771809,12257421267471437595,18062353759261155099,16093001106620918336,17527438176057146931,2358209738311746527,3173667794478701326,17457042050636832542,16088051877178236736,4890815067860350275,12114878758134234615,18059639062746711007,7072146762766199360,6501689598001243507,806345778879396443,16128584311136601055,6971083900223093299,4464209672277343731,7013194943217482245,17320958807586848243,2683031715457677888,6043799080288796154,6043607765259458722,2186624500]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_28 : List (List Nat) := [[w40,w30,w0,w3,w14,w68],[w30,w5,w236,w3,w14,w68],[w736,w30,w5,w3,w14,w68],[w737,w30,w5,w0,w3,w14,w68],[w26,w5,w0,w18,w14,w68],[w255,w26,w5,w0,w3,w14,w68],[w26,w30,w80,w0,w3,w14,w68],[w26,w30,w5,w0,w14,w68,w91],[w5,w0,w3,w18,w14,w68,w607],[w464,w5,w0,w3,w18,w14,w68],[w30,w80,w0,w3,w18,w14,w68],[w30,w5,w608,w0,w3,w14,w68],[w30,w5,w220,w0,w3,w18,w68],[w56,w30,w5,w0,w3,w18,w68],[w30,w5,w0,w17,w18,w68],[w30,w5,w0,w170,w18,w14,w68],[w30,w5,w0,w3,w741,w14,w68],[w30,w5,w0,w3,w18,w68,w176],[w253,w30,w5,w0,w3,w18,w68],[w42,w30,w0,w3,w14,w68],[w30,w5,w0,w3,w241,w14,w68],[w28,w16,w5,w0,w14,w68],[w28,w5,w0,w3,w14,w68,w607],[w28,w30,w80,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_28 : LevelN true s14_T 6 s14_d_6_28 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 333 [17810376941655614131,13186670787504334141,8448173351405400496,4734309441169635015,16691378165384427278,13199671693114569136,1953274131749211761,8318624264056705209,13220971873344124727,2745907207266885489,3797011067093376769,1027074820276477704,13021907072657067127,929216999181217968,17749775860566539123,6043580953285068093,6043678133942253324,16070600425434117561,4463462557335548259,17826483035646095926,7196583145913800253,12205844710951973559,7052461872592667476,14588297901591994801,11978995232812240508,4463321267158020538,7196484407701596006,16102125632057037003,9467656249407552611,7196706291093890015,7196595463300970361,819904407624610174,16070881903589373707,12731877845595435379,875736760915292337,4464786073380418527,3100514976852812631,1977492819308606431,13220764326920320795,16103683011288448497,17397532762539871827,10898139849861916477,685023]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_29 : List (List Nat) := [[w49,w28,w30,w5,w0,w68],[w62,w28,w30,w5,w0,w14,w68],[w28,w30,w5,w0,w3,w68,w176],[w730,w30,w5,w0,w3,w14,w68],[w30,w5,w1240,w0,w3,w14,w68],[w16,w248,w5,w0,w3,w14,w68],[w16,w255,w5,w0,w3,w14,w68],[w16,w30,w80,w0,w3,w14,w68],[w16,w30,w5,w220,w0,w3,w68],[w56,w16,w30,w5,w0,w3,w68],[w222,w16,w30,w5,w0,w14,w68],[w41,w16,w5,w0,w14,w68],[w207,w30,w0,w3,w14,w68],[w248,w5,w0,w3,w14,w607],[w255,w248,w5,w0,w3,w14],[w248,w30,w80,w0,w3,w14,w68],[w49,w248,w30,w5,w0,w3,w68],[w248,w30,w5,w0,w3,w176],[w207,w248,w0,w3,w14,w68],[w1241,w5,w0,w3,w14,w68],[w248,w5,w6,w0,w3,w14,w68],[w248,w5,w94,w0,w3,w14],[w198,w248,w5,w0,w3,w14],[w49,w248,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_29 : LevelN true s14_T 6 s14_d_6_29 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 286 [13550048937724735927,12803929951354073319,8349516165910314481,8349453208684584824,8349470565671886707,12450014916321426939,1713406287248768505,6214394369839466016,8266129276985749939,18022976292383059991,2014584512349980477,10913438915590840752,1020930658785035065,5511028441237991608,9345453085382351627,1278305271311895323,1274766201081197535,3103403526926070751,2384391082685792440,8349401296299078011,2010643864394734461,1274994444232834545,13261740867132121355,18266901014171357572,1536068749022145323,1953237374213129560,6350629952239715208,12747471799480322062,12758147213421985264,2166237266401343504,104039391]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_30 : List (List Nat) := [[w248,w5,w0,w3,w14,w176],[w269,w248,w5,w0,w3,w14],[w30,w80,w0,w3,w14,w607],[w30,w58,w0,w3,w14,w68],[w30,w5,w220,w0,w3,w68,w607],[w56,w30,w5,w0,w3,w68,w607],[w30,w5,w250,w0,w3,w14,w68],[w58,w0,w3,w14,w68],[w5,w220,w0,w3,w14,w68,w607],[w5,w0,w3,w14,w323,w68,w607],[w56,w5,w0,w3,w14,w68,w607],[w39,w5,w0,w3,w14,w68,w607],[w5,w250,w0,w3,w14,w68],[w5,w0,w3,w127,w14,w607],[w30,w480,w0,w3,w14,w68],[w30,w5,w1242,w3,w14,w68],[w30,w5,w491,w3,w14,w68],[w30,w5,w0,w508,w14,w68],[w30,w5,w0,w125,w14,w68],[w464,w255,w5,w0,w3,w14],[w5,w491,w0,w3,w14,w68],[w5,w491,w3,w14,w68],[w5,w0,w125,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_30 : LevelN true s14_T 6 s14_d_6_30 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 423 [2167502314769801499,829419763968711435,8867906599574311304,4464901075865826017,1709031265040515448,14465687613605458207,8867055979710177544,14520695399820473009,9817272709469312710,16069474525190493898,16116557737071867233,16100436804732889731,8664348149262891043,16153878067120092940,17920490449745878545,16075003063477373863,3110313352688432114,16734805231973300795,6535296171152498437,10655419936144405074,10655282684066610673,2390024579092183219,13417068703938114318,16134213766142384774,16288149934273864339,3108249164373238192,3103273829398352562,1950252915905179947,4658228421626814828,16220573988041056516,1950534850694942368,1160598560812243723,12745498167658750478,4907535671238963377,16216074815701147659,1228386532877799856,1014285392243962139,12803981246930661666,16098466447796670640,10655247385712533363,3103737784641863159,5887701918812348897,16292628219270399266,2162257914891345425,16293462572500978459,2175768713773653653,8485906695135721]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_31 : List (List Nat) := [[w464,w5,w94,w0,w3,w14],[w464,w269,w5,w0,w3,w14],[w218,w255,w30,w0,w3,w14,w68],[w257,w30,w5,w0,w3,w14,w68],[w255,w30,w5,w0,w178,w14,w68],[w30,w5,w0,w178,w14,w68],[w255,w179,w30,w5,w0,w14,w68],[w179,w30,w5,w0,w14,w68],[w255,w30,w80,w0,w3,w14,w68],[w255,w30,w80,w0,w3,w14],[w255,w30,w5,w220,w0,w3,w68],[w56,w255,w30,w5,w0,w3,w68],[w255,w30,w5,w0,w17,w3,w68],[w49,w255,w30,w5,w0,w3,w68],[w253,w255,w30,w5,w0,w3],[w257,w5,w0,w3,w14,w68],[w255,w5,w0,w178,w14,w68],[w255,w179,w5,w0,w14,w68],[w179,w5,w0,w14,w68],[w255,w5,w6,w0,w3,w14,w68],[w255,w5,w220,w0,w3,w14,w68],[w56,w255,w5,w0,w3,w14,w68],[w255,w5,w0,w17,w3,w14,w68],[w49,w255,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_31 : LevelN true s14_T 6 s14_d_6_31 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 359 [135686686695617042,795741389381045033,10655438919086836480,10655247385710436645,10655371780143391244,1943652848238149117,4464106959156489042,1890938318779779986,4456661457738834911,4196782642261384135,279009034893566943,6560730961619579969,14111855570139727963,16094524960912289984,14385587282150413731,9120878864867508416,16107755155086083981,17819949821859412387,38134515861364797,8596577776419872248,11808288389776188383,17489643998956633596,13033746190005393981,16100830322110624434,16265381137587499939,4467188059612886960,11925280291145637882,14573075152932877279,9155276755767541233,4465217734442875558,16102479705444200410,4463265001469932723,12961202254877090139,17861584251539152657,16089740722700417341,12876548696486033827,15588517566587746435,9834522328146621360,9490289743850113803,1045912465458103115,604811147247323197,8610891780660396528,16395833691059908840,137674279057039005,5338650908252455774,6348423504339094441,3905074063244506079,3927564470812799927,7]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_32 : List (List Nat) := [[w255,w5,w0,w3,w127,w14],[w253,w255,w5,w0,w3,w14],[w218,w30,w80,w0,w3,w14,w68],[w161,w30,w80,w0,w3,w14,w68],[w751,w30,w80,w0,w3,w14,w68],[w262,w30,w0,w3,w14,w68],[w1223,w30,w80,w0,w3,w14,w68],[w759,w30,w80,w0,w3,w14,w68],[w30,w0,w3,w14,w760,w68],[w30,w80,w6,w0,w3,w14,w68],[w30,w80,w0,w3,w44,w14,w68],[w7,w30,w80,w0,w3,w14,w68],[w11,w30,w80,w0,w3,w14,w68],[w30,w80,w220,w0,w3,w14,w68],[w30,w80,w220,w0,w3,w68],[w30,w80,w0,w3,w14,w323,w68],[w56,w30,w80,w0,w3,w14,w68],[w56,w30,w80,w0,w3,w68],[w39,w30,w80,w0,w3,w14,w68],[w30,w80,w94,w0,w3,w14,w68],[w30,w80,w94,w0,w3,w14],[w198,w30,w80,w0,w3,w14],[w766,w30,w80,w0,w3,w14,w68],[w30,w80,w0,w17,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_32 : LevelN true s14_T 6 s14_d_6_32 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 354 [2198346517722988728,9502537205669791503,16108036596187024916,18281200644736031155,18425315820793097021,16081296478015786045,14114050447685579715,17854454612094742805,14114025912544496701,4463485121315336474,18285704176886026700,954199912798612541,4463863135644799967,941073367825637181,8634490570882941207,16103490945354120688,8870916848674011603,17369949932461666529,17428154235814923581,16072852289112501565,16074442042708455907,16075286468443895011,16113384655962441699,16126895424148470499,17365385322480664035,17376566073732882360,17572861001536053037,17572833806294924785,9817274290022596084,2584960899059201407,17572797960198569468,12521097022252465655,16113666125963673082,16271292131050486515,18392136776637431280,8051181660998206687,17511366580962919927,6939472002130067533,18050171141214248865,17650697002277920740,16113965198655586381,15009918941340019460,2163099426918186481,17762082847178294495,16098184973934080061,16137796521947955107,18362266030920563395,16073714238599695933,5617137584075305492,2141764946660482897,1504061872938620127,13241159314734112552,1504115749031304978,17446400787831934460,16069492178373566797,12762396362679383075,2656862431241704114,2656915207731076978,8236510893830196725,18371272561531868127,16109461560641921101,5618562552503857684,1955933428461461922,1504201442114740750,13241673355024058051,2868270556406216642,17749775816499219953,5616273843835690871,2426109982483]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_33 : List (List Nat) := [[w30,w80,w0,w17,w3,w68],[w30,w80,w0,w3,w14,w47,w68],[w49,w30,w80,w0,w3,w14,w68],[w49,w30,w80,w0,w3,w68],[w41,w30,w80,w0,w3,w14,w68],[w30,w80,w0,w170,w3,w14,w68],[w30,w80,w0,w170,w3,w14],[w62,w30,w80,w0,w3,w14],[w222,w30,w80,w0,w3,w14,w68],[w30,w80,w0,w3,w127,w14,w68],[w30,w80,w0,w3,w14,w176],[w30,w80,w0,w3,w176],[w269,w30,w80,w0,w3,w14,w68],[w269,w30,w80,w0,w3,w14],[w30,w5,w0,w609,w3,w14,w68],[w30,w5,w0,w3,w14,w601,w68],[w1243,w30,w5,w0,w3,w14,w68],[w30,w5,w6,w220,w0,w3,w68],[w56,w30,w5,w6,w0,w3,w68],[w30,w5,w6,w94,w3,w14,w68],[w766,w30,w5,w6,w3,w14,w68],[w222,w30,w5,w6,w0,w14,w68],[w773,w5,w0,w3,w14,w68],[w1244,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_33 : LevelN true s14_T 6 s14_d_6_33 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 352 [14368239773761896300,8213507961936100854,5618015470048742679,8559131634668795715,16100384580022886670,13939570991486170420,7816055287705436543,11767333058011280607,4465187049432355047,16074224418957520007,18248013363497890003,16075249119648697847,9461483045072760947,16379014409176757471,310184551905481695,16072908660747013655,3106707452495755107,16419968406548242731,16100673322211102202,6002718754428810052,7227698927083843815,16100967770493940081,1026243340656515443,16077417551773060599,2384306868135660596,1306460681925239339,16095651710914729905,5618263485844419844,3809882983544308100,4464197387716899197,7196589592548728816,7826719253216050681,5616389774646764511,5616753664198893972,12876601821208305572,18249957273674730994,16222495772161598541,2543965362881248753,3133487052343555295,289488037568004983,4893062167760477036,338896192701603316,17780468278720591215,16070545292193432909,11653035577153990996,1949603112837768462,868661527893412515,4203452929612600543,2289744596874086]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_34 : List (List Nat) := [[w32,w30,w0,w3,w14,w68],[w56,w30,w5,w3,w44,w68],[w49,w30,w5,w0,w44,w68],[w62,w30,w5,w0,w44,w14,w68],[w30,w5,w0,w3,w33,w68],[w761,w30,w5,w0,w3,w68],[w30,w5,w0,w3,w55,w14,w68],[w30,w5,w0,w3,w55,w14],[w1245,w30,w5,w0,w3,w14],[w30,w5,w0,w3,w44,w68,w176],[w30,w5,w1246,w0,w3,w14,w68],[w30,w5,w0,w3,w14,w392,w68],[w30,w5,w0,w3,w392,w68],[w30,w5,w0,w3,w394,w68],[w30,w5,w0,w3,w267,w14,w68],[w7,w30,w5,w220,w0,w3,w68],[w7,w30,w5,w3,w14,w323,w68],[w56,w7,w30,w5,w0,w3,w68],[w56,w7,w30,w5,w3,w14,w68],[w56,w7,w30,w5,w3,w68],[w7,w30,w5,w0,w17,w68],[w7,w30,w5,w0,w170,w14,w68],[w7,w30,w5,w0,w3,w68,w176],[w253,w7,w30,w5,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_34 : LevelN true s14_T 6 s14_d_6_34 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 459 [18017681836612826533,821356125351501117,3840990699855706743,5616204604129374391,837874730107461461,1948664048711856311,12597658504817144042,6115790801952897709,796703615792532984,824360954527346871,6115619424907762443,5616183245763639156,16083674442367295413,7085533731094822228,17822114877673919711,13067935111903700301,11724324839097786801,4513138849242391226,2185616962274572059,1258661725263149729,6498199459084982795,9345080137888510943,4485007701048262664,17351055308235296250,2760127890851886413,4465894136606231307,5618398912304951427,1055079122166352694,10758519736088898059,17346951730081095436,16222283296218793293,1878289531750977714,7299768475732478734,9156491903339740657,13155211035462571547,6714297544821517813,6582961615330397212,17718250735504461516,14731468887498159117,796603991618292940,3101585049342323558,364218603449031451,3737777756593418679,17862366364021612441,6303229378929067597,16694134447128790957,10711718115120470416,16192361368383986459,8852498929344515696,12311383126314519307,12496695085890470138,18075447654282496779,8991279085238859341,795853663813391583,10441488249953651558,12944257875610783222,14704458825288531440,14289348895694382047,7]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_35 : List (List Nat) := [[w5,w775,w0,w3,w14,w68],[w291,w5,w0,w3,w14,w68],[w34,w30,w0,w3,w14,w68],[w30,w5,w0,w3,w105,w68],[w30,w5,w0,w35,w3,w68],[w30,w5,w0,w763,w3,w14,w68],[w11,w30,w5,w94,w3,w14,w68],[w11,w30,w5,w0,w14,w68,w91],[w30,w5,w0,w84,w14,w68],[w168,w30,w5,w0,w14,w68],[w270,w30,w5,w0,w3,w14,w68],[w56,w30,w5,w220,w3,w68],[w30,w5,w220,w0,w3,w47,w68],[w49,w30,w5,w220,w0,w3,w68],[w30,w5,w220,w0,w3,w68,w176],[w269,w30,w5,w220,w0,w3,w68],[w360,w30,w220,w0,w3,w68],[w30,w5,w220,w0,w3,w84,w68],[w30,w5,w220,w0,w84,w68],[w168,w30,w5,w220,w0,w3,w68],[w168,w30,w5,w220,w0,w68],[w168,w30,w5,w0,w68],[w30,w5,w220,w0,w3,w68,w272],[w270,w30,w5,w220,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_35 : LevelN true s14_T 6 s14_d_6_35 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 450 [3919157908707439287,7268659724502652203,4203449561817839533,8824841434981426715,8438457616922801947,4465050162014408885,12033749282628917198,7818078387321222926,18045931898271107851,4463824481432307485,1691672641529767902,12910503694857236913,16080977073977426801,1229044781924646627,16071152994773726431,8193956466822135011,12700279451878219531,11212568956872920832,5620321772786021131,2157915674223370007,13626563497662144279,12915743952336067355,13656003746793809435,4463315401193862321,8421479562719509791,8319023067186643381,123691434274921262,3310622806985358832,12731871546906113917,11607314791268794801,14068668791478416095,13450128789329539512,1970977611097743536,5709989226538016027,1016502133153798941,14263708490689705183,4464742746576253296,16115426945181547144,16076571798762551668,12734668718581085939,1991079720427404784,5616236902616075022,17589924683979218903,16436939190568279808,12745668195273257392,16071970196436152496,1751327445156476276,1947892565702210587,1956899738556073183,8192527391504054679,13251646129055260443,12805005736773808304,18367746697044869552,13956850617675119917,16656314694541111734,821992633365642738,18227158370156088172,17373598839155095629,5619916050123099965,92594055]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_36 : List (List Nat) := [[w30,w5,w220,w94,w0,w3,w68],[w198,w30,w5,w220,w0,w3,w68],[w30,w5,w220,w0,w170,w3,w68],[w30,w5,w220,w0,w3,w68,w91],[w62,w30,w5,w220,w0,w3,w68],[w222,w30,w5,w220,w0,w3,w68],[w30,w5,w94,w3,w14,w323,w68],[w30,w5,w0,w169,w14,w68],[w274,w30,w5,w0,w14,w68],[w30,w5,w0,w3,w323,w68,w176],[w30,w5,w0,w3,w14,w122,w68],[w30,w5,w0,w3,w14,w122],[w109,w30,w5,w0,w3,w14],[w380,w30,w5,w0,w3,w14,w68],[w56,w39,w30,w5,w3,w68],[w56,w30,w5,w94,w3,w14,w68],[w56,w30,w5,w0,w3,w47,w68],[w56,w49,w30,w5,w0,w3,w68],[w56,w30,w5,w0,w3,w68,w176],[w56,w269,w30,w5,w0,w3,w68],[w297,w56,w30,w0,w3,w68],[w98,w56,w30,w5,w0,w3,w68],[w102,w56,w30,w5,w0,w3,w68],[w380,w56,w30,w5,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_36 : LevelN true s14_T 6 s14_d_6_36 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 327 [17572947267156463093,10974693297258414366,1982955621547934943,4714423551492480849,9574371667581109471,16076578432987984317,1266883316591492996,1978236288889052993,2327788638719126555,12766642050618791135,3227291100732016,17801355437587539771,8807156285136384077,11578962215211939527,12736043265213506906,17359758417304690339,17377699015676348749,10727373436621574221,665961560020200213,12368578783165675531,11120981819273072113,16897706552415922500,14702861521401127089,1203834532813903071,2175134033342670170,5907241397200685854,13187910849512541227,16077465505267125920,11653509199148677651,12802185963009840095,15194913029573620145,12804220364159733240,10727305581090533552,14505525336899299243,13407411541502489055,10970199166184529398,16116808501733969402,2157405503377768084,1895440530259894215,11719738147359457035,16071952040245375162,11880397195710608548,5619530122333647029,5617972078716586810,17369230503845355386,18344533112096000589,16138400752050608717,3588]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_37 : List (List Nat) := [[w126,w56,w30,w5,w0,w3,w68],[w56,w30,w5,w94,w0,w3,w68],[w56,w30,w5,w94,w3,w68],[w198,w56,w30,w5,w0,w3,w68],[w56,w766,w30,w5,w3,w68],[w56,w30,w5,w0,w170,w3,w68],[w56,w30,w5,w0,w3,w68,w91],[w62,w56,w30,w5,w0,w3,w68],[w56,w222,w30,w5,w0,w3,w68],[w30,w5,w0,w275,w3,w14,w68],[w39,w30,w5,w0,w3,w68,w176],[w30,w5,w0,w221,w3,w14,w68],[w5,w94,w0,w221,w3,w14,w68],[w5,w0,w221,w3,w14,w68],[w82,w5,w94,w0,w3,w14,w68],[w82,w5,w0,w3,w14,w68],[w161,w30,w94,w0,w3,w14,w68],[w30,w5,w94,w0,w70,w14,w68],[w30,w5,w0,w70,w14,w68],[w83,w30,w5,w94,w0,w14,w68],[w83,w30,w5,w0,w14,w68],[w30,w5,w94,w0,w3,w66,w68],[w30,w5,w0,w3,w14,w66,w68],[w30,w5,w0,w3,w66,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_37 : LevelN true s14_T 6 s14_d_6_37 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 430 [15658449264494486751,5616131530294600927,9724692002614862320,16883414550516095482,12881883587094226143,797431371971366416,1948736964249834207,3173642643031831775,1503936386815997151,17632963821874269681,12012471301319220992,12948157568789466618,9736207430487170976,13603697781879543007,1129081832996577552,838818381304089248,2157431706540029151,5619846782668562200,17347501686556778422,5616005982659225629,14186235218177890828,6115713806418173810,18014670552904191479,12793939150643349533,1503968703374538769,1232608708825533943,13705543931959907295,12734100767191944689,11725893576665286384,16090321307841126155,6252367770234765076,18066947877351673330,13453020313782549581,13454808312635534842,4441920909010609450,6130488895817823078,2676733617464544037,17925697617832564543,1957326074243161165,2673760724179884885,15043112487858408274,16081032594903380409,1675123892010792132,18213928792848254175,17936797125016804429,1458590722593610829,5618199599268838904,5616222793806771986,3422081704713838411,16137028519649689075,6560730959505653555,15044228933543266395,1504021599923721655,10727460297938880474,6579190147976941042,7804166949015592460,16071152711055819999,16081595546805959620,3978038426918056916,16088232223021331175,16679114170964602947,5619107910093975024,1151318393112983346,14186202778288271603,16139860875574975164,788324220874633940,18017507182348776559,16085805902429399818,16105068546937107924,12333999752943941761,12349518873280621355,75180846465094059]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_38 : List (List Nat) := [[w120,w30,w5,w94,w0,w3,w68],[w120,w30,w5,w0,w3,w68],[w30,w5,w94,w0,w17,w3,w68],[w49,w30,w5,w94,w0,w3,w68],[w30,w5,w94,w0,w170,w3,w14],[w62,w30,w5,w94,w0,w3,w14],[w253,w30,w5,w94,w0,w3],[w1247,w5,w0,w3,w14,w68],[w1248,w5,w0,w3,w14,w68],[w30,w1249,w0,w3,w14,w68],[w30,w5,w0,w494,w14,w68],[w1250,w30,w5,w0,w14,w68],[w30,w5,w0,w3,w1251,w68],[w131,w30,w5,w0,w3,w68],[w30,w610,w5,w0,w3,w14,w68],[w610,w5,w0,w3,w14,w68],[w1252,w5,w0,w3,w14,w68],[w30,w563,w0,w3,w14,w68],[w30,w5,w0,w3,w14,w403,w68],[w198,w30,w5,w0,w170,w3,w14],[w5,w767,w0,w3,w14,w68],[w748,w5,w0,w3,w14,w68],[w772,w30,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_38 : LevelN true s14_T 6 s14_d_6_38 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 477 [5618333160283642545,16072588369026063836,3110610208002520020,15109883999200325915,831024348443763129,16103024305672347403,15339102857950263332,17409642739725507000,14535100144874361629,12091887969926111052,16071988901429174171,14469855064483961556,5616799953911151024,12757516104293867965,16072802476491665888,11608885024258912724,16258313573634554453,3113785754205205169,5814399311129160533,3103174837123817749,11604388432906873387,18019221027934190165,1218802114023757853,795954085404702478,12745645588072781217,5959758858597043728,3106096922140783915,1346771870507133457,1307540374800542251,17487771076793998842,16103167005217516845,13282587627492547108,1309187479000802099,16229584739283022514,9303044920117015473,798633437138455381,17090581014630150577,16247899014542783311,13280537725488672240,16275250350679241951,17090583052387557553,996666681872557279,3147102159785362443,7366294332410557114,1054326246142726835,3682552933093847269,11653811445484890282,11581748280161950298,16107143051236190844,11649322256204472404,18661553]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_39 : List (List Nat) := [[w30,w5,w0,w3,w768,w68],[w30,w5,w769,w0,w3,w68],[w30,w5,w3,w303,w14,w68],[w171,w30,w5,w3,w14,w68],[w770,w30,w5,w0,w3,w14,w68],[w30,w5,w0,w17,w14,w68,w91],[w269,w30,w5,w0,w17,w3,w68],[w171,w30,w5,w0,w3,w68],[w171,w30,w5,w3,w68],[w30,w5,w0,w17,w68,w91],[w30,w5,w200,w0,w3,w14,w68],[w30,w5,w0,w170,w14,w47,w68],[w30,w5,w0,w3,w47,w68,w176],[w253,w30,w5,w0,w3,w47,w68],[w30,w5,w0,w3,w14,w512,w68],[w30,w5,w50,w0,w3,w14,w68],[w30,w5,w0,w3,w14,w1062,w68],[w49,w41,w30,w5,w0,w68],[w49,w222,w30,w5,w0,w14,w68],[w49,w30,w5,w0,w3,w127,w68],[w49,w269,w30,w5,w0,w3,w68],[w30,w5,w50,w0,w3,w68],[w49,w222,w30,w5,w0,w68],[w30,w5,w0,w3,w288,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_39 : LevelN true s14_T 6 s14_d_6_39 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 413 [11725869893227469323,1258490757684079371,1969659311044082203,5618982369314441284,1689326737490504418,11760884627247577761,12747337246633851477,1040814918919839601,13349151714481984735,8192523470105938832,8913713279050134595,8085332971128560398,1184399281724594990,9460685228548111856,17358244493896404464,16135638736932140349,8643503757059813860,16078780794017211615,1290047589856227284,17345344700619124913,17503014886679504925,795759495032311117,7948279291447211803,12891550832231410699,5616806064351721153,17349667925089707843,14379165126066404941,11407038176823283312,5365949130810526732,12723196067118445685,3809888826500708257,17826177476507595189,16104279490878885453,1689780012860841700,12987805573506196703,14505527921254522691,8557134476652581047,16659791096103155483,17415895514513109424,8661793658541702733,3310622572272608479,1980866812977667886,3312737135182249745,13187452289729480478,8805908424731833008,17358855868965653278,8482440072950910797,12733771479407195359,14346531035434317680,12714751398568461942,13195517079860760050,1]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_40 : List (List Nat) := [[w62,w41,w30,w5,w0,w14,w68],[w41,w30,w5,w0,w3,w68,w176],[w30,w5,w0,w3,w191,w14,w68],[w5,w0,w3,w191,w14,w68],[w754,w5,w0,w3,w14,w68],[w278,w30,w5,w0,w3,w14,w68],[w30,w5,w0,w3,w14,w349,w68],[w30,w5,w0,w3,w349,w68],[w93,w30,w5,w0,w3,w68],[w1253,w5,w0,w3,w14,w68],[w235,w30,w5,w0,w3,w14,w68],[w235,w5,w0,w3,w14,w68],[w30,w776,w0,w3,w14,w68],[w30,w5,w72,w0,w3,w14,w68],[w30,w5,w72,w3,w14,w68],[w1254,w30,w5,w3,w14,w68],[w30,w5,w0,w3,w513,w68],[w181,w30,w5,w0,w3,w14,w68],[w181,w30,w5,w0,w3,w68],[w30,w771,w5,w0,w3,w14,w68],[w771,w5,w0,w3,w14,w68],[w1255,w5,w0,w3,w14,w68],[w30,w300,w0,w3,w14,w68],[w30,w5,w279,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_40 : LevelN true s14_T 6 s14_d_6_40 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 487 [3980605270257296607,16491978691811954167,16083448143686094324,8266201611901825348,8638834234522203947,9574472779392218335,3687171988692618748,3509801331485451819,8121716805719254555,800245965544878519,4465630723955603214,15293648994923821508,9058110097568535007,8422539668875436767,16107255132046882127,16137327613775148177,1996465929096492100,12804493190436664094,12805733881501913265,310175578260446000,6132514798426786679,17730129883662017291,449780704996974125,4463396169785335564,17358575231037298164,16227334456895276605,1207216347223552192,2454855826577352238,3104636965783704031,1218218536628182827,4932848158851209998,16081044879672628191,17352005284636989073,16072306865863604045,4922238617338640612,6973261168558601439,3321111014151348486,17542891691383972575,2183675967122145101,11902479112276141279,1013422070824870309,1282412148931223842,12836022185415303451,8120466296974420752,1585481155285552663,16073642006797673183,5620128255598311924,3310452757457061807,16078520023827476878,3536580108723558289,16074111978761794743,6626166223169221956,3110601290903942325,2194575599586161427,7136891609248031051,1015404533429362998,16078432533329342691,3110609529336633489,1933415452708541663,1530648053904249207,14367694416092716867,30808076732]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_41 : List (List Nat) := [[w30,w5,w0,w3,w14,w357,w68],[w30,w5,w1256,w0,w3,w14,w68],[w30,w5,w611,w0,w3,w14,w68],[w30,w5,w0,w3,w14,w612,w68],[w30,w5,w0,w3,w612,w68],[w30,w5,w0,w1204,w3,w68],[w30,w5,w0,w3,w127,w176],[w30,w5,w231,w0,w3,w14,w68],[w30,w5,w231,w0,w3,w68],[w30,w5,w523,w3,w14,w68],[w30,w5,w146,w3,w14,w68],[w30,w5,w0,w500,w14,w68],[w30,w5,w0,w123,w14,w68],[w30,w5,w146,w0,w3,w68],[w30,w5,w146,w3,w68],[w30,w5,w0,w123,w68],[w218,w269,w30,w0,w3,w14,w68],[w30,w5,w276,w0,w3,w14,w68],[w269,w30,w5,w0,w182,w14,w68],[w30,w5,w0,w182,w14,w68],[w269,w30,w5,w0,w183,w14,w68],[w30,w5,w0,w183,w14,w68],[w297,w51,w335,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_41 : LevelN true s14_T 6 s14_d_6_41 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 442 [8380630333920056499,11033238837021165079,13703886192986778651,2159623036819558623,17782114251453816745,5827406204672724813,9346765496842412722,14322205141756850360,855488154670576054,1985256279801706251,16216074339782602929,1274812341044507057,2356037774110119610,14430905182629051503,3310440229038111344,3737848318823936462,3103739626433482929,2168840420360688095,13913712744319634935,306426580923651782,11592576663209255137,800252811177734414,1306291289398971163,12745712709345075467,7844793301389586609,6920700135436575003,1274766132210884870,12761812712775424782,12763779770688256401,1949529648452541968,12817559485339601675,3101584979153103376,8605847350789476651,3319360066796874769,1948680998281405151,423107565270754271,1203030505988865553,800245569898602350,16698816980688179687,16073957703249354513,11619390336972821202,3101585091675271505,17411672525132309471,13579429323634174285,18315573731839786488,14294501349667450685,4465633456512415152,17708121708279041036,17964289868519285837,8360334083133017100,1093809856274009356,8320177470940197879,3310962706709217415,8643619326418450191,10199939617205744863,7561738090034093867]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_42 : List (List Nat) := [[w51,w335,w0,w3,w14,w68],[w297,w51,w5,w581,w3,w14,w68],[w584,w51,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w85,w68],[w297,w51,w5,w787,w3,w14,w68],[w297,w5,w787,w3,w14,w68],[w297,w1235,w5,w0,w3,w14,w68],[w297,w5,w0,w3,w718,w14,w68],[w820,w297,w5,w0,w3,w14,w68],[w297,w5,w0,w317,w3,w14,w68],[w297,w218,w5,w0,w3,w14,w68],[w297,w5,w0,w3,w14,w68,w322],[w785,w297,w5,w0,w3,w14,w68],[w297,w5,w0,w3,w14,w71,w68],[w297,w51,w5,w220,w0,w3,w68],[w297,w51,w5,w0,w17,w3,w68],[w297,w51,w49,w5,w0,w3,w68],[w297,w51,w5,w0,w3,w68,w176],[w253,w297,w51,w5,w0,w3,w68],[w5,w0,w787,w3,w14,w68,w322],[w785,w5,w0,w787,w3,w14,w68],[w51,w56,w5,w787,w3,w14,w68],[w51,w56,w5,w787,w3,w68],[w51,w5,w0,w790,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_42 : LevelN true s14_T 6 s14_d_6_42 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 199 [6769104521453025835,8096898210169752400,9249814057550744363,11724283662961280479,12356956011987968111,2714841512136275231,6703008926400378906,6771737211806539531,1251422258826443504,16203736734170748383,1576032674311626663,18040872496087602804,423147156438021819,17660267224489195542,9629324009239699805,423101767566356703,13087890520128118268,16072081935838524080,423191723480496405,16075886802979421368,16114184992501406981,12735359372039682837,17392336705865997808,17921271648970202901,800895342733103709,6771757565779516683,11756047643378573281,17882054298391538718,2728990462667391581,108155762736308]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_43 : List (List Nat) := [[w51,w5,w0,w787,w3,w68,w176],[w253,w51,w5,w0,w787,w3,w68],[w51,w309,w0,w3,w14,w68],[w51,w5,w0,w311,w14,w68],[w51,w5,w0,w1257,w14,w68],[w51,w5,w0,w3,w14,w1258],[w51,w5,w0,w3,w14,w312,w68],[w51,w5,w0,w3,w14,w312],[w794,w51,w5,w581,w3,w14,w68],[w794,w5,w581,w3,w14,w68],[w794,w5,w0,w3,w14,w68,w322],[w785,w794,w5,w0,w3,w14,w68],[w794,w51,w5,w0,w3,w68,w176],[w253,w794,w51,w5,w0,w3,w68],[w1235,w5,w581,w0,w3,w14,w68],[w5,w581,w0,w3,w718,w14,w68],[w820,w5,w581,w0,w3,w14,w68],[w5,w581,w0,w317,w3,w14,w68],[w218,w5,w581,w0,w3,w14,w68],[w5,w581,w0,w3,w14,w68,w322],[w785,w5,w581,w0,w3,w14,w68],[w5,w581,w0,w3,w14,w71,w68],[w51,w5,w214,w0,w3,w14,w68],[w51,w215,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_43 : LevelN true s14_T 6 s14_d_6_43 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 268 [16075359037376501215,6769497237893224485,5830520301811376482,10685250115432766965,4306107526973176746,2728930808649460267,7393315927114276349,12697300956492315305,17381043648731193523,8305827752327193437,8622720313768018871,1172073165913566380,2025680909796188686,6769813898937444369,7160148594314098755,16107873129356175883,2030737196060635957,16077115500029927196,6771906537441851685,1053866362798996130,2374063286831262237,13054445968398955999,3882035112702238552,6772611055473259008,11797937145466956819,2728931524630754783,16096812785708785150,8571297862223088949,1467604619866633811,16079079898961242681,6770112964232868677,5034921408948204116,12111623622498836391,6769677507922314719,11652041463477816228,18021264263623139154,50269]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_44 : List (List Nat) := [[w51,w5,w581,w3,w14,w323,w68],[w51,w56,w5,w581,w0,w3,w68],[w51,w56,w5,w581,w3,w14,w68],[w51,w56,w5,w581,w3,w68],[w51,w5,w581,w0,w17,w3,w68],[w51,w49,w5,w581,w0,w3,w68],[w51,w5,w581,w0,w3,w68,w176],[w253,w51,w5,w581,w0,w3,w68],[w5,w798,w581,w0,w3,w14,w68],[w5,w581,w0,w3,w799,w14,w68],[w800,w5,w581,w0,w3,w14,w68],[w801,w5,w581,w0,w3,w14,w68],[w5,w214,w581,w0,w3,w14,w68],[w5,w214,w0,w3,w14,w68],[w5,w581,w0,w3,w14,w68,w804],[w805,w5,w581,w0,w3,w14,w68],[w215,w5,w581,w0,w3,w14,w68],[w215,w5,w0,w3,w14,w68],[w5,w6,w581,w0,w3,w14,w68],[w7,w5,w581,w0,w3,w14,w68],[w5,w581,w3,w14,w323,w68],[w56,w5,w581,w0,w3,w14,w68],[w56,w5,w581,w3,w14,w68],[w5,w581,w94,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_44 : LevelN true s14_T 6 s14_d_6_44 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 229 [838189762356565259,423145650287458981,15969660761854833333,2138442222648575985,14149741881796127758,3164336071940355851,5553706519924538554,6770611207477872095,3702334785769037604,3901627963810006495,5034781760154654175,6187846201267019257,2271177793586159094,9456297907137802936,9347236606738923750,9810904731753509816,6771207488544392671,7150402905289439381,13750812235403433270,7162471853148429811,1054047523687220067,13068871436077770207,3101606448881447866,2092778673883712346,12813253014410046373,17699662498763720688,10112234461008463197,18326800366151673890,27210544477]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_45 : List (List Nat) := [[w198,w5,w581,w0,w3,w14,w68],[w5,w581,w0,w17,w3,w14,w68],[w5,w581,w0,w3,w14,w47,w68],[w49,w5,w581,w0,w3,w14,w68],[w41,w5,w581,w0,w3,w14,w68],[w5,w581,w0,w170,w3,w14,w68],[w5,w581,w0,w3,w14,w68,w91],[w62,w5,w581,w0,w3,w14,w68],[w222,w5,w581,w0,w3,w14,w68],[w5,w581,w0,w3,w127,w14,w68],[w5,w581,w0,w3,w14,w68,w176],[w253,w5,w581,w0,w3,w14,w68],[w269,w5,w581,w0,w3,w14,w68],[w51,w574,w0,w3,w14,w68],[w51,w5,w586,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w716],[w51,w5,w0,w3,w14,w717,w68],[w51,w5,w0,w3,w14,w717],[w1235,w51,w5,w0,w718,w14,w68],[w1235,w5,w0,w718,w14,w68],[w1235,w218,w5,w0,w3,w14,w68],[w1235,w5,w0,w3,w14,w71,w68],[w1235,w51,w5,w220,w0,w3,w68],[w1235,w51,w56,w5,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_45 : LevelN true s14_T 6 s14_d_6_45 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 243 [8456531993950692274,7581424344191360506,11476089655890258219,18020694289263522670,3775669287217473117,7340645730928125407,12945990614559618663,18037224396748639028,1910755460351239773,7340767155093973802,18019110354353020411,6771758412589642845,17488369274718642166,8175686152550841869,8265079342453618547,14372523387658302135,6771632690766899914,10028944030854521703,16086354153478118897,1014215335896643701,12060060228661408034,36312888024724959,11181869198560529912,8592645848511372791,17359013910459484019,7695182254978352989,8493608471515723231,6772489594243966776,2195915897119815671,16085934358487065363,5142538483090191221,8968320142906852831,16102442322475480506,42267966325]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_46 : List (List Nat) := [[w5,w0,w3,w718,w14,w68,w322],[w785,w5,w0,w3,w718,w14,w68],[w51,w5,w6,w0,w718,w14,w68],[w51,w5,w796,w0,w3,w14,w68],[w51,w5,w220,w0,w3,w718,w68],[w51,w56,w5,w0,w3,w718,w68],[w51,w49,w5,w0,w718,w14,w68],[w51,w49,w5,w0,w718,w68],[w62,w51,w5,w0,w718,w14,w68],[w51,w5,w0,w3,w316,w14,w68],[w51,w5,w0,w3,w718,w68,w176],[w253,w51,w5,w0,w3,w718,w68],[w51,w46,w0,w3,w14,w68],[w51,w5,w590,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w817,w68],[w820,w51,w5,w0,w317,w14,w68],[w820,w5,w0,w317,w14,w68],[w820,w5,w0,w3,w14,w68,w322],[w785,w820,w5,w0,w3,w14,w68],[w820,w51,w5,w220,w0,w3,w68],[w820,w51,w56,w5,w0,w3,w68],[w820,w51,w5,w0,w3,w68,w176],[w253,w820,w51,w5,w0,w3,w68],[w218,w5,w0,w317,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_46 : LevelN true s14_T 6 s14_d_6_46 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 184 [14282728785952466876,5365815141916866168,8396362988727956533,12592568635429871374,7456060027681597420,14751356265022591990,8986517301124468347,13269959600961435467,17804565370711334386,9646456989621389405,7112920045803499898,7407036405930581803,8481039736557503967,16102576890866687787,5458261953952480901,8228522781240286710,17526142716479922049,14662795141071222877,540280083037853151,10116058966312249840,6772435133176607350,1827892830978238281,17830095475389783540,18412368351987718493,63649885]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_47 : List (List Nat) := [[w5,w0,w317,w3,w14,w71,w68],[w51,w797,w5,w0,w3,w14,w68],[w51,w7,w5,w0,w317,w14,w68],[w51,w5,w220,w0,w317,w3,w68],[w51,w56,w5,w0,w317,w3,w68],[w51,w1259,w5,w0,w3,w14,w68],[w51,w5,w0,w317,w14,w47,w68],[w51,w5,w0,w317,w14,w68,w91],[w5,w0,w317,w14,w47,w68],[w218,w51,w195,w0,w3,w14,w68],[w51,w195,w0,w3,w14,w68],[w51,w5,w217,w0,w3,w14,w68],[w218,w51,w5,w0,w216,w14,w68],[w51,w5,w0,w216,w14,w68],[w218,w51,w5,w0,w321,w14,w68],[w51,w5,w0,w321,w14,w68],[w218,w51,w5,w0,w3,w14,w71],[w218,w51,w5,w0,w3,w14,w322],[w218,w5,w0,w3,w14,w322],[w218,w5,w0,w3,w14,w71],[w218,w51,w5,w220,w0,w3,w68],[w218,w51,w56,w5,w0,w3,w68],[w218,w51,w5,w0,w17,w3,w68],[w218,w51,w49,w5,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_47 : LevelN true s14_T 6 s14_d_6_47 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 258 [12067779978188645139,10799381914740299353,10513540483887045816,1843625403558295339,8315655978778887712,6771045349893834207,8343303103228801193,229750322214024206,16077452508416307888,12766439018619150229,17875125974114184066,12788863462543399517,5358707025380007410,11624612170747454943,16076227147881232271,6772226201080285093,3312567254443548554,4926362144970050747,12276241230547609291,17909230204227018684,17570149339020380765,14685320011961064029,877631091263266571,1576115502299719135,610017243008203158,17345014793201966976,17968783678544223069,17446297203073656287,9418679501260266077,7664558143490270687,7636879972111066591,6769256989577946591,11952354965171796043,8141860372926568588,11952372395125628696,1255200230132637181,16887926469502936543,16089775932009723359,1264207437984741301,149471249147359]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_48 : List (List Nat) := [[w218,w195,w0,w3,w14,w68],[w5,w217,w0,w3,w14,w68],[w218,w5,w0,w216,w14,w68],[w218,w5,w0,w321,w14,w68],[w5,w0,w321,w14,w68],[w218,w5,w6,w0,w3,w14,w68],[w218,w5,w220,w0,w3,w14,w68],[w218,w56,w5,w0,w3,w14,w68],[w218,w5,w0,w17,w3,w14,w68],[w218,w49,w5,w0,w3,w14,w68],[w51,w5,w220,w0,w3,w68,w322],[w51,w56,w5,w0,w3,w68,w322],[w51,w5,w94,w0,w3,w14,w322],[w51,w5,w789,w0,w3,w14,w68],[w51,w222,w5,w0,w3,w14,w322],[w51,w269,w5,w0,w3,w14,w322],[w5,w220,w0,w3,w14,w68,w322],[w5,w0,w3,w14,w323,w68,w322],[w56,w5,w0,w3,w14,w68,w322],[w39,w5,w0,w3,w14,w68,w322],[w5,w94,w0,w3,w14,w322],[w5,w789,w0,w3,w14,w68],[w269,w5,w0,w3,w14,w322],[w51,w58,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_48 : LevelN true s14_T 6 s14_d_6_48 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 307 [1709258000876186385,16085464973411290382,9588536780148235954,9498347368118204501,6771315731745749828,9232113720689352650,3312547988915108761,2193784214053199628,424215783457829344,17963370034012373790,16091737002111617879,16098105898137373109,4446705653606739125,12432171884447228774,13105240796466901473,14258308862967504382,14258163727278137216,1576125306675879411,6771683256236793343,16105464675671908347,2331841998020800933,1956215534979040735,14258121045708359135,5921033246798011897,14258127225297356255,16080770722949783037,1017186655063396565,12769659818209506,2654273624247358943,2330028270567153408,7137678610891190568,6768915884896069686,14726191416984592268,9033640780093576671,12765489603052249600,13308683214738565922,2441242131327901176,1237273141640519154,12442545674058587947,17]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_49 : List (List Nat) := [[w51,w5,w310,w0,w3,w14,w68],[w785,w51,w5,w0,w3,w14,w71],[w785,w5,w0,w3,w14,w71],[w785,w51,w5,w220,w0,w3,w68],[w785,w51,w56,w5,w0,w3,w68],[w5,w310,w0,w3,w14,w68],[w785,w5,w220,w0,w3,w14,w68],[w785,w5,w0,w3,w14,w323,w68],[w785,w56,w5,w0,w3,w14,w68],[w785,w39,w5,w0,w3,w14,w68],[w51,w5,w220,w0,w3,w71,w68],[w51,w56,w5,w0,w3,w71,w68],[w219,w51,w5,w0,w3,w14,w68],[w51,w5,w94,w0,w3,w14,w71],[w198,w51,w5,w0,w3,w14,w71],[w51,w5,w0,w17,w3,w71,w68],[w51,w49,w5,w0,w3,w71,w68],[w51,w5,w0,w3,w14,w71,w91],[w51,w222,w5,w0,w3,w14,w71],[w51,w5,w0,w3,w14,w71,w176],[w51,w5,w0,w3,w71,w176],[w51,w269,w5,w0,w3,w14,w71],[w5,w6,w0,w3,w14,w71,w68],[w5,w220,w0,w3,w14,w71,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_49 : LevelN true s14_T 6 s14_d_6_49 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 214 [3041582920276552536,16109048071923291615,16073666709595158997,8138308807204739797,6769214486294126065,15411103153963524029,3103584733436960684,4371679561685996209,16563991343299633749,5646937676409336354,16117069295554353328,2802891939503938597,16081894629052761426,17862929287516911589,6771740494098566189,17414265132718879150,11624383061838967901,16564121085733946079,6769717685077683706,6771741886104592366,16074134517731496398,16103940848510434754,13193083306358280949,8745415128965406204,17717001908371021298,15195021301535170034,3311541966196825888,1861639607988355613,16095323780764413425,15194890176139565813,3652928775401103138,14042069389570217012,17690599038998410424,716637]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_50 : List (List Nat) := [[w56,w5,w0,w3,w14,w71,w68],[w219,w5,w0,w3,w14,w68],[w5,w94,w0,w3,w14,w71],[w198,w5,w0,w3,w14,w71],[w5,w0,w17,w3,w14,w71,w68],[w49,w5,w0,w3,w14,w71,w68],[w5,w0,w3,w14,w71,w91],[w222,w5,w0,w3,w14,w71],[w5,w0,w3,w14,w71,w176],[w269,w5,w0,w3,w14,w71],[w51,w5,w1260,w0,w3,w14,w68],[w1261,w51,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w601,w68],[w51,w1262,w5,w0,w3,w14,w68],[w51,w1243,w5,w0,w3,w14,w68],[w51,w5,w6,w220,w0,w3,w68],[w51,w56,w5,w6,w0,w3,w68],[w51,w5,w6,w94,w3,w14,w68],[w51,w766,w5,w6,w3,w14,w68],[w51,w41,w5,w6,w0,w14,w68],[w51,w222,w5,w6,w0,w14,w68],[w1263,w51,w5,w0,w3,w14,w68],[w1263,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w832,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_50 : LevelN true s14_T 6 s14_d_6_50 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 314 [16075627505174732273,15780434928415406530,12259755003496018623,18279035512508929410,9493295403932319035,17879848810029653790,17359125235956715809,6365935388772470893,398674076639116107,12759737038410950784,2307339314820673811,3676871593984651553,16075388235901573169,7204061831891170165,4255366731456120543,17372361642822000443,16077314672881778797,1421013285780895750,16084667884621979521,16090019220247408850,1284334110146835718,7922873742715641662,495140949929431456,16090098921903286299,3312541223207078918,13200376543345839917,3112910139808997170,301304381270094516,4922688674856730688,16171850873787044071,16100863174458272177,13841495949367017222,4203452791636669818,17657383476750099302,47975168414061]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_51 : List (List Nat) := [[w5,w0,w3,w832,w14,w68],[w51,w56,w5,w3,w44,w14,w68],[w51,w56,w5,w3,w44,w68],[w51,w49,w5,w0,w44,w14,w68],[w51,w49,w5,w0,w44,w68],[w62,w51,w5,w0,w44,w14,w68],[w51,w5,w0,w3,w33,w14,w68],[w51,w5,w0,w3,w33,w68],[w51,w761,w5,w0,w3,w14,w68],[w51,w761,w5,w0,w3,w68],[w51,w5,w0,w3,w55,w14,w68],[w51,w5,w0,w3,w55,w14],[w1245,w51,w5,w0,w3,w14],[w51,w5,w0,w3,w44,w68,w176],[w253,w51,w5,w0,w3,w44,w68],[w51,w835,w5,w0,w3,w14,w68],[w1264,w51,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w392,w68],[w51,w5,w0,w3,w392,w68],[w51,w5,w0,w3,w394,w14,w68],[w51,w5,w0,w3,w394,w68],[w51,w5,w0,w3,w267,w14,w68],[w51,w7,w5,w220,w0,w3,w68],[w51,w7,w5,w3,w14,w323,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_51 : LevelN true s14_T 6 s14_d_6_51 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 339 [18039821323037549242,12976805440953463149,9378837151498726908,17732606787710971381,12252981225575838061,17039675812361606879,16135459379228012023,12308740186063219478,17784923933930253814,175067398559195501,15197152223761468262,7867364898389323126,16099644306279769823,18092894093837759526,16115880191999300205,6493048742478599958,1648087264959047269,2801181731040250743,12731872627189850389,13431517087360428882,2801099431089320626,7922597006927883767,14637382650224369554,18097398041357461215,11915012498423530093,10315178160139273824,12227811796310683882,16126213160974081838,16069527305700099622,2387531084191363878,1226774211801952481,7923927146523844875,1676304369029345730,2029823613476353759,17391678240139392735,17490058359616537453,12443941337556802861,14297998362916803295,17585977938533886817,13900199090293779228,14347161169899035761,7357786793968889329,16653310622345943899,17992845857705136400,11088827641831080813,48820280224099703]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_52 : List (List Nat) := [[w51,w56,w7,w5,w0,w3,w68],[w51,w56,w7,w5,w3,w14,w68],[w51,w56,w7,w5,w3,w68],[w51,w7,w5,w0,w17,w14,w68],[w51,w7,w5,w0,w17,w68],[w51,w7,w5,w0,w170,w14,w68],[w51,w7,w5,w0,w3,w68,w176],[w253,w51,w7,w5,w0,w3,w68],[w51,w330,w5,w0,w3,w14,w68],[w330,w5,w0,w3,w14,w68],[w1265,w51,w5,w0,w3,w14,w68],[w1265,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w105,w68],[w51,w5,w0,w3,w105,w68],[w51,w5,w0,w35,w3,w14,w68],[w51,w5,w0,w35,w3,w68],[w51,w5,w0,w763,w3,w14,w68],[w51,w11,w5,w94,w3,w14,w68],[w51,w11,w5,w0,w14,w47,w68],[w51,w11,w5,w0,w14,w68,w91],[w51,w56,w5,w220,w3,w14,w68],[w51,w5,w220,w0,w84,w14,w68],[w51,w5,w0,w84,w14,w68],[w51,w168,w5,w220,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_52 : LevelN true s14_T 6 s14_d_6_52 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 283 [18358805449952156053,17074111519158932333,7867224265848184661,16646551041396960429,7925991284777082560,14082191756260726564,7923448865345220013,13189903587356646625,10168022322202283637,17421091998672543607,1685593052176929901,12733214667733845788,7366294316990008946,8122092542644398931,8738917831374927783,6171913958098054316,1040533972363470394,3101585049610726572,195109623940077323,16116710102285727600,5106925533547440710,12875794871378975611,1229055292645997218,14611788803413395167,5106981294608264314,17547270972035939517,4127231845200802925,7921856894873760688,6259751881506480100,7923808039146491808,11228686429944748821,17709806624452627302,13626585544397639261,17318274837670680287,7923334638625047917,528855665972440421]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_53 : List (List Nat) := [[w51,w168,w5,w0,w14,w68],[w51,w5,w444,w0,w3,w14,w68],[w51,w270,w5,w0,w3,w14,w68],[w51,w5,w220,w3,w14,w323,w68],[w51,w56,w5,w220,w0,w3,w68],[w51,w56,w5,w220,w3,w68],[w51,w5,w220,w0,w17,w3,w68],[w51,w5,w220,w0,w3,w47,w68],[w51,w49,w5,w220,w0,w3,w68],[w51,w41,w5,w220,w0,w3,w68],[w51,w5,w220,w0,w3,w127,w68],[w51,w5,w220,w0,w3,w68,w176],[w253,w51,w5,w220,w0,w3,w68],[w51,w269,w5,w220,w0,w3,w68],[w51,w5,w1266,w220,w0,w3,w68],[w51,w5,w220,w0,w3,w84,w68],[w51,w5,w220,w0,w84,w68],[w51,w845,w5,w220,w0,w3,w68],[w51,w168,w5,w220,w0,w3,w68],[w51,w168,w5,w220,w0,w68],[w51,w168,w5,w0,w68],[w51,w5,w444,w220,w0,w3,w68],[w51,w5,w220,w0,w3,w68,w272],[w843,w51,w5,w220,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_53 : LevelN true s14_T 6 s14_d_6_53 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 206 [16088262005296411763,17716880263834204246,16072915867701816957,6259842495630725764,16081120297016281802,3034395767360764485,18074473600440360442,6171428879763187053,13067571310466298042,17424948816967803313,7925988271621674349,17845466716840583029,16087359007328171373,17800035497980769397,16114274052371228013,7412821273214843861,7308766492960910834,16093171207387455916,7925023487053133414,18358686721460592518,5048360298490599021,17534447482345731508,17840567862253536621,17854078699287062125,16104140954482312813,7884988328971204966,17863085900463267652,17966793458890307181,3346586701159729005,17786641366801437407,6771947944508598125,12424647892305700766,16074885147877891949,7923932771266720102,7412792417930633157,16111467076067916490,7925058672247304806,109750]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_54 : List (List Nat) := [[w51,w270,w5,w220,w0,w3,w68],[w51,w5,w220,w94,w0,w3,w68],[w198,w51,w5,w220,w0,w3,w68],[w51,w5,w220,w0,w170,w3,w68],[w51,w5,w220,w0,w3,w68,w91],[w62,w51,w5,w220,w0,w3,w68],[w51,w222,w5,w220,w0,w3,w68],[w51,w5,w94,w3,w14,w323,w68],[w51,w5,w0,w169,w14,w68],[w51,w274,w5,w0,w14,w68],[w51,w5,w0,w3,w323,w68,w176],[w253,w51,w5,w0,w3,w323,w68],[w51,w5,w0,w3,w14,w122,w68],[w51,w5,w0,w3,w14,w122],[w109,w51,w5,w0,w3,w14],[w51,w380,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w432,w68],[w51,w56,w39,w5,w3,w14,w68],[w51,w56,w39,w5,w3,w68],[w51,w56,w5,w94,w3,w14,w68],[w51,w56,w766,w5,w3,w14,w68],[w51,w56,w5,w0,w17,w3,w68],[w51,w56,w5,w0,w3,w47,w68],[w51,w56,w49,w5,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_54 : LevelN true s14_T 6 s14_d_6_54 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 259 [14370407478872862193,17492295923591378655,12720100451348985709,7922261512306103219,7923105937734105640,16102741373255382872,9718621532230625414,18052361602943808441,3231453664000325741,4284951035607937201,7924825607525317376,11580612175777463000,6771661077287445850,7922652027935275870,15158547052637904872,1923328883890249644,6769237267098736351,9311594648812104930,9720421302152993457,11579764951579750827,5291158548746184026,17420419144117229279,12889620045249866093,1202989983865330192,17490488606662109710,13243855454577675357,16077139757894836570,18022176271423888982,12288473969738112093,7924530906724608523,17717139347441311657,10871563254129680159,16820379007739850236,12024510994316236511,7921909670938886321,16135509462946911475,8986939514559963814,7020535292182754783]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_55 : List (List Nat) := [[w51,w56,w41,w5,w0,w3,w68],[w51,w56,w5,w0,w3,w127,w68],[w51,w56,w5,w0,w3,w68,w176],[w253,w51,w56,w5,w0,w3,w68],[w51,w56,w269,w5,w0,w3,w68],[w51,w56,w335,w0,w3,w68],[w51,w98,w56,w5,w0,w3,w68],[w51,w56,w5,w0,w3,w620,w68],[w102,w51,w56,w5,w0,w3,w68],[w51,w56,w5,w0,w841,w3,w68],[w51,w380,w56,w5,w0,w3,w68],[w51,w56,w5,w0,w3,w68,w437],[w126,w51,w56,w5,w0,w3,w68],[w51,w56,w5,w0,w3,w432,w68],[w51,w56,w5,w94,w0,w3,w68],[w51,w56,w5,w94,w3,w68],[w198,w51,w56,w5,w0,w3,w68],[w51,w56,w766,w5,w3,w68],[w51,w56,w5,w0,w170,w3,w68],[w51,w56,w5,w0,w3,w68,w91],[w62,w51,w56,w5,w0,w3,w68],[w51,w56,w222,w5,w0,w3,w68],[w51,w5,w0,w275,w3,w14,w68],[w51,w39,w5,w0,w3,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_55 : LevelN true s14_T 6 s14_d_6_55 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 256 [2985308126863389124,12011638339741773297,16114294454819511793,17701081307912469717,1202754771696446061,18030827348237981407,840605199471970925,12734681411949890474,13593797763798822384,4665068266076369120,7922859650115828238,6577813879926480826,18048631576052344543,13036895363156347757,16114520340351023728,12024377281449537974,1202765351146450424,7741118600818570975,16108089413730809567,11199873700070495398,16117352684837531915,1520930227039984310,7925691991548885518,13177300019582425835,3201480746578243071,14764453155391096287,16072807926596267506,16073729072961272918,14330238982206704310,14330432421041980100,17926261290119855814,5860638942612397165,12377826507294010869,14604833434745553082,14330414904266645314,16114115722816024062,17818710587650994646,5579395630458940781,12785146796504490266,17054788383337465567,6769675557441907153,7924595352954920786,371212303213]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_56 : List (List Nat) := [[w253,w51,w39,w5,w0,w3,w68],[w51,w5,w0,w307,w3,w14,w68],[w5,w94,w0,w307,w3,w14,w68],[w5,w0,w307,w3,w14,w68],[w337,w51,w5,w0,w3,w14,w68],[w337,w5,w94,w0,w3,w14,w68],[w337,w5,w0,w3,w14,w68],[w51,w164,w94,w0,w3,w14,w68],[w51,w164,w0,w3,w14,w68],[w51,w5,w94,w0,w70,w14,w68],[w51,w5,w0,w70,w14,w68],[w51,w83,w5,w94,w0,w14,w68],[w51,w83,w5,w0,w14,w68],[w51,w5,w94,w0,w3,w66,w68],[w51,w5,w0,w3,w14,w66,w68],[w51,w5,w0,w3,w66,w68],[w51,w120,w5,w94,w0,w3,w68],[w51,w120,w5,w0,w3,w14,w68],[w51,w120,w5,w0,w3,w68],[w51,w5,w94,w0,w17,w3,w68],[w51,w49,w5,w94,w0,w3,w68],[w51,w5,w94,w0,w170,w3,w14],[w62,w51,w5,w94,w0,w3,w14],[w51,w5,w94,w0,w3,w127,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_56 : LevelN true s14_T 6 s14_d_6_56 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 342 [7885223627261342109,12366088510710592184,2361820921850287839,2677910952396110293,13505725215229308405,13273905925476488927,14616115403576947378,14186301846293176227,18218995347260516820,5976833873758071917,16092433315788120869,8565658970267721925,15483114599235677693,3345596072093183487,18034065742100678367,18352413790875635309,16563989144411424093,1976638189370022798,18336089036356978399,16121037273316698221,17935268300152968390,15483235996465602157,17859056611780029944,18223498951183039853,9055944994235309165,7407248611647480031,6768959022048173003,16068964386644815917,7925416942015724242,10871649290913505271,17936688458427559420,17833551441845788013,16140459056104935021,15194924635090974662,8639414763838824315,16081927465009119240,9813610837740220550,16122444601760918401,16081135097794387686,7924840760253215701,18027748719383751597,12878312918462999306,1107309114587003570,12876552157492440568,7922229140545147114,16636188247739760943,12805105823211482610,15667456334890736402,4471495750596353869,1347054239935256031,1258493722438174431,17855495950324100599,8716399602336235373,2061378388041363867,12641034499078616799,12811605004979665338,16112696041877291300,10871442582703032774,30]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_57 : List (List Nat) := [[w253,w51,w5,w94,w0,w3,w14],[w253,w51,w5,w94,w0,w3],[w1267,w51,w5,w0,w3,w14,w68],[w1267,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w1268,w68],[w5,w0,w3,w14,w1268,w68],[w51,w5,w0,w494,w14,w68],[w51,w1250,w5,w0,w14,w68],[w51,w5,w0,w3,w1251,w14,w68],[w51,w5,w0,w3,w1251,w68],[w51,w131,w5,w0,w3,w14,w68],[w51,w131,w5,w0,w3,w68],[w51,w719,w5,w0,w3,w14,w68],[w719,w5,w0,w3,w14,w68],[w720,w51,w5,w0,w3,w14,w68],[w720,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w403,w68],[w51,w5,w0,w3,w618,w14,w68],[w198,w51,w5,w0,w170,w3,w14],[w198,w51,w5,w0,w3,w127,w14],[w51,w851,w5,w0,w3,w14,w68],[w851,w5,w0,w3,w14,w68],[w1269,w51,w5,w0,w3,w14,w68],[w1269,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_57 : LevelN true s14_T 6 s14_d_6_57 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 314 [3417652386630443551,2159158340295300831,7922131631893060654,12398249236441796926,4203442896022582700,796592537057760102,11723198657222224661,1348031312743736741,3766035519657550350,1054089750401655009,6489887175786066145,16216085790166409637,2383900754622421664,3102442967649137330,13054618863695737525,11579514065777922226,1347100952967911290,2393209676279917355,16072807558350549291,7922413640589647314,12948391185241066495,3724730033780381715,2221082841912253971,17560145256367864635,567205186753003373,16220875683168509696,12878795672767892304,5959024502169229986,6530402939248017960,3919157909404039691,43142752426]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_58 : List (List Nat) := [[w51,w5,w0,w3,w14,w768,w68],[w51,w5,w0,w3,w768,w68],[w51,w5,w769,w0,w3,w14,w68],[w51,w5,w769,w0,w3,w68],[w51,w5,w3,w303,w14,w68],[w51,w171,w5,w0,w3,w14,w68],[w51,w171,w5,w3,w14,w68],[w51,w770,w5,w0,w3,w14,w68],[w51,w5,w0,w17,w14,w47,w68],[w51,w5,w0,w17,w14,w68,w91],[w51,w5,w0,w17,w3,w127,w68],[w51,w269,w5,w0,w17,w3,w68],[w51,w171,w5,w0,w3,w68],[w51,w171,w5,w3,w68],[w51,w5,w0,w17,w68,w91],[w51,w5,w200,w0,w3,w14,w68],[w51,w5,w0,w170,w14,w47,w68],[w51,w5,w0,w3,w47,w68,w176],[w253,w51,w5,w0,w3,w47,w68],[w51,w5,w0,w3,w14,w512,w68],[w51,w5,w50,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w1062,w68],[w51,w49,w41,w5,w0,w14,w68],[w51,w49,w41,w5,w0,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_58 : LevelN true s14_T 6 s14_d_6_58 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 308 [6488327014589375157,12734071661015028805,14632681248478110386,4923857855232532391,17843726678181489544,13448055749420724349,16738575692612465,16667960723424877371,5380864902458015216,2062760638941558197,2018859418301947659,4915427688261655631,14053164882029574003,3310628532055306702,16117446834321156093,2670055651935262983,6591589660319675831,6952978256928730608,18232787634273060831,5358703549974937725,12810779271484016607,6769404788609085621,16095426439975480292,2063033397382596598,3350628505137700636,16654133278764742111,18007393160594030069,8283772888276209197,15623576306213551607,17961542181321674104,3057372039513140749,7025040476645627871,9078841093536552927,11636729216450523521,16075326221415112176,12042112976486492183,30144070993501980,567307047772485633,16702574602884619130,13174947453640736240,12680700]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_59 : List (List Nat) := [[w51,w49,w222,w5,w0,w14,w68],[w51,w49,w5,w0,w3,w127,w68],[w51,w49,w269,w5,w0,w3,w68],[w51,w5,w50,w0,w3,w68],[w51,w49,w222,w5,w0,w68],[w51,w5,w43,w0,w3,w14,w68],[w51,w5,w0,w3,w288,w14,w68],[w62,w51,w41,w5,w0,w14,w68],[w51,w41,w5,w0,w3,w68,w176],[w253,w51,w41,w5,w0,w3,w68],[w51,w5,w0,w3,w329,w14,w68],[w5,w0,w3,w329,w14,w68],[w848,w51,w5,w0,w3,w14,w68],[w848,w5,w0,w3,w14,w68],[w51,w199,w0,w3,w14,w68],[w51,w278,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w349,w68],[w51,w5,w0,w3,w349,w68],[w51,w93,w5,w0,w3,w14,w68],[w51,w93,w5,w0,w3,w68],[w721,w51,w5,w0,w3,w14,w68],[w721,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w722,w68],[w5,w0,w3,w14,w722,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_59 : LevelN true s14_T 6 s14_d_6_59 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 314 [14752675135067385952,2069300116089351674,2174666647856345360,3346933973621013159,9075007706385934189,12426243772691277521,1041202188811302367,12067068472389867487,463301701636409172,17570659664763318785,8177971876861165949,17401330032399217127,8266105513601130263,16088104650312217271,17403843363599241255,7133840322297056365,3998001193690199907,8153731073975724843,3638333804096137183,17475901016702924387,16203699732066327661,16653053654586514938,967697255552544241,5872121139366131423,5070483158518862055,16139896065886209343,17820231296030028246,16203798502057906813,3112746765264510460,16072910231984136072,3106201583418733863,17805841452108837297,8264589664894443483,9075143017257951019,17789047476596905825,15503605878877093371,1915683281067438355,6191307655512192479,12204175439286577119,3310532058172038675,1237107185116307806,7340633276917670623,7112981939843751767,321970475]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_60 : List (List Nat) := [[w51,w5,w72,w0,w3,w14,w68],[w51,w5,w72,w3,w14,w68],[w51,w1254,w5,w3,w14,w68],[w51,w5,w0,w3,w513,w14,w68],[w51,w5,w0,w3,w513,w68],[w51,w181,w5,w0,w3,w14,w68],[w51,w181,w5,w0,w3,w68],[w51,w723,w5,w0,w3,w14,w68],[w723,w5,w0,w3,w14,w68],[w724,w51,w5,w0,w3,w14,w68],[w724,w5,w0,w3,w14,w68],[w51,w5,w279,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w357,w68],[w51,w5,w0,w3,w578,w14,w68],[w51,w1270,w5,w0,w3,w14,w68],[w830,w51,w5,w0,w3,w14,w68],[w51,w5,w611,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w612,w68],[w51,w5,w0,w3,w612,w68],[w51,w5,w0,w1204,w3,w14,w68],[w51,w5,w0,w1204,w3,w68],[w51,w671,w5,w0,w3,w14,w68],[w51,w269,w5,w0,w3,w127,w14],[w51,w5,w0,w3,w127,w14,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_60 : LevelN true s14_T 6 s14_d_6_60 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 331 [4679485712313372351,9034341738765245940,5107023898440271583,1260432674444045822,9075961783677084383,1156182514602913986,8101396765329121822,5107023763852156689,9077495602410061310,3321893705905332144,2453916877253728933,12745499327255853729,16080994319777272241,7111431716903712390,2873062917886051883,13600035106473243607,7832197554970700642,12790044761285811702,9075552452429607602,14636162023235041043,3105762866278385375,3798032260676104881,7355270080423465830,8580677673115578593,16347810682302042481,4863312916730574010,16075142440292869299,3768274060920167138,12913147643482456519,6980987011463064338,13058151294203649835,14100775108626739317,17944274967942884042,13703876101298699821,18070741207728842252,1517135498945535837,11652414325293201375,6564871310778251231,16117446467866093147,13243868878686832695,798573704187574988,1346882425163769311,43887038897]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_61 : List (List Nat) := [[w51,w5,w0,w3,w127,w176],[w51,w5,w231,w0,w3,w14,w68],[w51,w5,w231,w0,w3,w68],[w51,w5,w523,w3,w14,w68],[w51,w5,w146,w0,w3,w14,w68],[w51,w5,w146,w3,w14,w68],[w51,w5,w0,w500,w14,w68],[w51,w5,w0,w123,w14,w68],[w253,w51,w269,w5,w0,w3,w14],[w51,w5,w146,w0,w3,w68],[w51,w5,w146,w3,w68],[w51,w5,w0,w123,w68],[w51,w269,w195,w0,w3,w14,w68],[w51,w5,w276,w0,w3,w14,w68],[w51,w269,w5,w0,w182,w14,w68],[w51,w5,w0,w182,w14,w68],[w51,w269,w5,w0,w183,w14,w68],[w51,w5,w0,w183,w14,w68],[w80,w0,w3,w92,w14,w68],[w336,w80,w220,w0,w3,w14,w68],[w336,w56,w80,w0,w3,w14,w68],[w336,w80,w94,w0,w3,w14],[w336,w269,w80,w0,w3,w14],[w164,w80,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_61 : LevelN true s14_T 6 s14_d_6_61 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 431 [1961281757843075355,495161400782239711,12024518267269688826,1919041612960464372,9076756639645365727,1930567696927678419,2369179554672153009,1279516037722741522,16071952219139017633,7412816825159957349,9038150124258815474,1096590272816738587,12757309207419575645,16070107843899829745,18070120519049277846,1954033475722711421,7353364301186272753,7412658980824157712,17373499554500603379,1402657316701556493,2225586473318556174,2052073465370304270,17802480914259572447,1576063731588244349,17608507426401836540,12398822357612933419,17501459242999363295,17386110908084903469,12132128683542430557,1389324605336229343,12417688560698633326,2076544196859000545,16247264651565719324,2415585193612090994,11679883183397925560,1890207126714826657,9715917513002886879,14979781311118958397,13145091856646016240,15411041697790277052,3313530983050239751,7923633703398104062,9254906840960715674,8138813274326334967,3995545394608664799,16081915507820726391,3138320060447061862,2170779309543842091,5178873666961608235,5955023111937818969,5178904418447777576,16072792925369709240,2894486209608846407,9240122764604989217,4465334608620298464,16251286719541272332,10252408522223063425,135365089]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_62 : List (List Nat) := [[w80,w5,w0,w67,w14,w68],[w160,w80,w5,w0,w14,w68],[w80,w5,w0,w3,w14,w163,w68],[w165,w80,w5,w0,w3,w14,w68],[w56,w161,w80,w5,w3,w14,w68],[w772,w80,w0,w3,w14,w68],[w80,w5,w0,w3,w14,w749,w68],[w80,w5,w0,w750,w3,w14,w68],[w56,w751,w80,w5,w3,w14,w68],[w5,w0,w3,w14,w753,w68],[w5,w1271,w0,w3,w14,w68],[w262,w5,w6,w0,w3,w14,w68],[w7,w262,w5,w0,w3,w14,w68],[w262,w5,w220,w0,w3,w14,w68],[w56,w262,w5,w0,w3,w14,w68],[w262,w5,w0,w17,w3,w14,w68],[w262,w5,w0,w3,w14,w47,w68],[w49,w262,w5,w0,w3,w14,w68],[w41,w262,w5,w0,w3,w14,w68],[w262,w5,w0,w170,w3,w14],[w199,w80,w0,w3,w14,w68],[w80,w5,w0,w3,w14,w755,w68],[w756,w80,w5,w0,w3,w14,w68],[w80,w5,w0,w3,w14,w757,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_62 : LevelN true s14_T 6 s14_d_6_62 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 372 [16970889854626074296,16743234546211262136,9491605036480050352,4294607619067800395,8269698562761699576,16074783094548754656,1250356015912580035,4465470905598623226,5178948125462093644,14114176056482364926,3105931498571574101,11867232976269285931,2198064610699214330,9418931035589964161,17489663042745014402,3174501734046342205,16073817927127750623,12876120168953093315,13129738607828422883,3103355167248081251,5827999191813948081,3912280500417010453,4256943313551504955,2701594369195719553,16073770043750701023,4245836652719817815,6331972856907510075,7313269334560121845,17371293270335127025,13160627328880379261,4936229674716696931,12762425035891761505,3114871866136794035,9739925929211065102,5406636224248217905,5565870113925632736,16105178492247921631,4465463876196152275,491982057280276317,469035]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_63 : List (List Nat) := [[w80,w5,w0,w3,w758,w14,w68],[w49,w759,w80,w5,w0,w14,w68],[w5,w0,w3,w14,w1272,w68],[w5,w1273,w0,w3,w14,w68],[w41,w1274,w5,w0,w14,w68],[w207,w80,w0,w3,w14,w68],[w5,w6,w0,w3,w14,w760,w68],[w5,w0,w3,w44,w14,w760,w68],[w7,w5,w0,w3,w14,w760,w68],[w11,w5,w0,w3,w14,w760,w68],[w5,w220,w0,w3,w14,w760,w68],[w5,w0,w3,w14,w760,w323,w68],[w56,w5,w0,w3,w14,w760,w68],[w39,w5,w0,w3,w14,w760,w68],[w5,w264,w0,w3,w14,w68],[w5,w0,w17,w3,w14,w760,w68],[w5,w0,w3,w14,w760,w47,w68],[w49,w5,w0,w3,w14,w760,w68],[w41,w5,w0,w3,w14,w760,w68],[w195,w80,w0,w3,w14,w68],[w80,w5,w0,w216,w14,w68],[w80,w5,w0,w321,w14,w68],[w870,w5,w0,w3,w14,w68],[w870,w5,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_63 : LevelN true s14_T 6 s14_d_6_63 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 365 [15266968577333344470,1790306802220916647,1346879260911403792,1023637505823029547,1181647359087785526,64007216148164907,7124471066095816806,7364714906521278320,9417784532534472969,589435093363753345,17537126188653167427,7593567591496791421,1577805771517682441,17538431461847563765,7484725835906129213,5079481171087766450,1538742779945319925,5861582790496577503,9077400734235546591,1830677564517905830,17518470197312401707,13056997988892063357,7484883066048091530,16069153978864532976,9074812948769013095,1227087907827102198,13105302319001597919,12766345401270875660,1736153152829817522,5433174810806749230,13532670227971345352,10952907970785779333,17327837668607800249,12790751287369526077,1276023060042748594,8637634874564731170,16095321568845082803,800245829191382135,7457382296478358283,404024162271]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_64 : List (List Nat) := [[w1275,w5,w0,w14,w68],[w873,w5,w6,w0,w3,w14,w68],[w7,w873,w5,w0,w3,w14,w68],[w873,w5,w94,w0,w3,w14],[w873,w5,w0,w3,w14,w47,w68],[w49,w873,w5,w0,w3,w14,w68],[w269,w873,w5,w0,w3,w14],[w80,w5,w0,w3,w14,w601,w68],[w1262,w80,w5,w0,w3,w14,w68],[w80,w5,w6,w94,w0,w3,w14],[w80,w5,w6,w94,w3,w14],[w41,w80,w5,w6,w0,w14,w68],[w269,w80,w5,w6,w0,w3,w14],[w79,w5,w0,w3,w14,w68],[w56,w80,w5,w3,w44,w14,w68],[w49,w80,w5,w0,w44,w14,w68],[w62,w80,w5,w0,w44,w14],[w80,w5,w0,w3,w33,w14,w68],[w761,w80,w5,w0,w3,w14,w68],[w80,w5,w0,w3,w55,w14],[w80,w5,w0,w3,w44,w14,w176],[w80,w5,w0,w3,w14,w392,w68],[w80,w5,w0,w3,w394,w14,w68],[w80,w5,w0,w3,w267,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_64 : LevelN true s14_T 6 s14_d_6_64 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 357 [137674265622126051,3902226094237113865,3998622071294230007,76087172806027062,16111484669765193745,1012051516253583991,5436834169880018420,17417528584602877428,9078262748718778429,4836286661288661463,16081201422561215540,6073148358263246711,6128837302706896910,13022290123461734624,17294413817855298308,16085561201239586685,16173753667487510663,17886061760768973440,16923751121392507005,17634585995369161905,16089248174153676925,15267012005334386055,16086496713210625534,18434323318331897991,9075799140087601277,16085595301859511208,31775746309194887,10825448980461641531,9790626586416846872,2938737238282962987,1038091076981941215,16107734651470850312,16419890638843776087,9257287547309656739,17931220427055516546,9790675292857129085,9076411171381733678,16111655715805473784,7112982303411930851,9096693696638924331,683970685970108639,2174213920]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_65 : List (List Nat) := [[w7,w80,w5,w3,w14,w323,w68],[w56,w7,w80,w5,w3,w14,w68],[w198,w7,w80,w5,w0,w3,w14],[w7,w80,w5,w0,w17,w14,w68],[w7,w80,w5,w0,w170,w14],[w7,w80,w5,w0,w3,w14,w176],[w762,w5,w0,w3,w14,w68],[w80,w5,w0,w3,w14,w105,w68],[w80,w5,w0,w35,w3,w14,w68],[w80,w5,w0,w763,w3,w14],[w11,w80,w5,w94,w3,w14],[w11,w80,w5,w0,w14,w47,w68],[w5,w220,w0,w764,w3,w14,w68],[w223,w5,w220,w0,w3,w14,w68],[w223,w5,w0,w3,w14,w68],[w56,w80,w5,w220,w3,w14,w68],[w80,w5,w220,w0,w84,w14,w68],[w80,w5,w0,w84,w14,w68],[w168,w80,w5,w220,w0,w14,w68],[w168,w80,w5,w0,w14,w68],[w80,w5,w220,w0,w3,w14,w272],[w270,w80,w5,w220,w0,w3,w14],[w270,w80,w5,w0,w3,w14],[w80,w5,w220,w3,w14,w323,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_65 : LevelN true s14_T 6 s14_d_6_65 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 338 [10943628363096996756,8246820854088725648,16085503856870854809,17819336445483788771,7184279364937164925,2989813697871738742,6129407321536701426,13274779881612666929,340600148507619441,9331666613018857262,9075514763493916145,16536640869445935193,6128844398074781467,12733981286315767083,721165271061147650,265717965846480670,16157513933041270256,4296702184615096496,5425439513167201456,16107110731495968612,16109162499462264471,6165103093671573655,17500856558814651195,12950251902556737233,9076147290468381106,5434012902587097001,9074939607681064731,6331854693195271113,5410650479404672178,13095291186864413467,13445461337752057012,13805748697216679412,13373403331397006516,217028743069122033,16076502109915025198,4465045371250143847,9076738999295663919,17572783730041225242,4463551198389698044,13261550542818631647,2306890305627521250,15272796070610529665,10943530609795789758,993689085]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_66 : List (List Nat) := [[w80,w5,w220,w94,w0,w3,w14],[w198,w80,w5,w220,w0,w3,w14],[w80,w5,w220,w0,w170,w3,w14],[w62,w80,w5,w220,w0,w3,w14],[w80,w5,w220,w0,w3,w14,w176],[w269,w80,w5,w220,w0,w3,w14],[w175,w5,w0,w3,w14,w68],[w309,w80,w0,w3,w14,w68],[w80,w5,w94,w3,w14,w323],[w80,w5,w0,w169,w14,w68],[w274,w80,w5,w0,w14,w68],[w80,w5,w0,w3,w14,w323,w176],[w80,w5,w0,w3,w14,w122],[w584,w56,w5,w0,w3,w14,w68],[w765,w56,w5,w0,w3,w14,w68],[w1276,w5,w0,w3,w14,w68],[w56,w335,w80,w0,w3,w14,w68],[w335,w80,w0,w3,w14,w68],[w380,w56,w80,w5,w0,w3,w14],[w380,w80,w5,w0,w3,w14],[w126,w56,w80,w5,w0,w3,w14],[w56,w39,w80,w5,w3,w14,w68],[w56,w80,w5,w94,w0,w3,w14],[w56,w80,w5,w94,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_66 : LevelN true s14_T 6 s14_d_6_66 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 371 [16090003030287447425,2573147339581419943,1051555325363335483,17314940510426648052,17314951119319562877,16114918477268672317,17633549532710959271,12769502736671058557,9289378924016083338,13054337018713595723,13349964888150287026,17560636706006662640,11048917253166194595,351064861336800011,14591093288845643426,6510463038280838304,12949370511236793253,508351711987331184,7594110075216457888,16072121503913850041,16879577142217913959,17344415118633378736,1992806896132795005,9415859680395820538,9757012898375947690,351178194957810187,1777514620392188838,17964643808621213151,13431950680604065869,12752171378069200659,1045210130333873496,17345578320661056267,13545277310690597757,1019141585096276591,16078514216166930767,9691170631419360951,13249444409753601503,13510230124818824696,13249549962861918175,1981007451632926206,3110729562071106783,9496028410762247048,900150944430612235,17315763013844775227,3205984350505248735,14402371205610432479,5617486853073475603,2385495471042322177,16073714299584860866,1908612003658567]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_67 : List (List Nat) := [[w56,w80,w5,w94,w3,w14],[w198,w56,w80,w5,w0,w3,w14],[w56,w766,w80,w5,w3,w14,w68],[w56,w80,w5,w0,w170,w3,w14],[w62,w56,w80,w5,w0,w3,w14],[w56,w80,w5,w0,w3,w14,w176],[w56,w269,w80,w5,w0,w3,w14],[w232,w5,w0,w3,w14,w68],[w80,w5,w0,w275,w3,w14],[w39,w80,w5,w0,w3,w14,w176],[w80,w5,w0,w70,w14,w68],[w83,w80,w5,w0,w14,w68],[w80,w5,w0,w3,w14,w66,w68],[w120,w80,w5,w0,w3,w14,w68],[w164,w80,w94,w0,w3,w14],[w80,w5,w94,w0,w70,w14],[w83,w80,w5,w94,w0,w14],[w83,w80,w5,w0,w14],[w80,w5,w94,w0,w3,w14,w66],[w80,w5,w0,w3,w14,w66],[w120,w80,w5,w94,w0,w3,w14],[w80,w5,w94,w0,w17,w3,w14],[w49,w80,w5,w94,w0,w3,w14],[w80,w5,w0,w3,w14,w403]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_67 : LevelN true s14_T 6 s14_d_6_67 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 459 [149665381777871115,835792856349014688,10398234054534048779,16108388448800478431,14423841995069716935,1504074173596242866,17492359043716616611,14735198106449690957,14402319528614098096,16090005529688636925,18342885007298600903,9075046915525009741,17566254792901077179,18071676405961723005,12155301091082230653,12761006172870481233,9351689074932316833,11037006249871124555,1905389822229524920,16074033749503238050,4358915447629920423,10284052652768905216,9224989118161717483,5441395482183315531,17886965682519685355,16175545434762180656,1520543767252174962,5178906454576075999,3101922387593177228,1641526679249127970,5625514762378801426,9500307325441061096,5223480435333086027,10916154075108378638,9491473732253837403,17560578075714778955,11058621905975151741,9766750543853946696,17448316540681161743,7889735202652029120,506381209912729403,4288473640573798151,3624820349876056312,13026625892938281447,4777742888196540083,6736809825614157791,12377156157121748872,10195569805176467640,16092010157803298577,3110770724218517028,2448689316442876843,1921647416551245824,9076679453707204619,13654342482501960892,15555178098407111176,1306053945902505485,12848193459836555441,4253665494930994097,2243335]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_68 : List (List Nat) := [[w198,w80,w5,w0,w3,w14,w47],[w198,w41,w80,w5,w0,w3,w14],[w80,w5,w0,w3,w14,w768,w68],[w80,w5,w769,w0,w3,w14,w68],[w735,w5,w0,w3,w14,w68],[w80,w5,w3,w303,w14,w68],[w171,w80,w5,w0,w3,w14,w68],[w171,w80,w5,w3,w14,w68],[w770,w80,w5,w0,w3,w14],[w80,w5,w0,w17,w14,w47,w68],[w269,w80,w5,w0,w17,w3,w14],[w879,w5,w0,w3,w14,w68],[w46,w80,w0,w3,w14,w68],[w80,w5,w200,w0,w3,w14,w68],[w80,w5,w0,w170,w14,w47],[w80,w5,w0,w3,w14,w47,w176],[w80,w5,w0,w3,w14,w512],[w1277,w5,w0,w3,w14,w68],[w574,w80,w0,w3,w14,w68],[w80,w5,w50,w0,w3,w14,w68],[w49,w41,w80,w5,w0,w14,w68],[w49,w269,w80,w5,w0,w3,w14],[w239,w5,w0,w3,w14,w68],[w80,w5,w43,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_68 : LevelN true s14_T 6 s14_d_6_68 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 402 [4260079650647063335,2656868766062981490,9331889608996961789,5417307942699154936,461675815764002848,16174207329114330675,3459894482370343856,1962397899064759715,16114003576239742727,10491200205950422999,3809857809236856616,9077302458015645171,12898363072199915806,8102465793459387889,8133632057985217759,12695896609032892640,589972818973164210,338808397247748995,5655958009680848051,12841133653998137419,13067269145605602803,16085466442154337843,2716430020651681511,7484813691803973042,17431162007993152703,13156222961940397693,16089954705709773444,13209987857157351255,16708156107258322804,16096795192488488969,17754236466716153831,5616751982740506493,4288192666719543155,1397861588304529184,2532010216849961318,6331790558138380979,17326040317480006456,1844415903360408957,5655948844936257347,18223780426428085180,553518280420131661,9456245866668569823,521846373657837798,16708155861552575407,21154898750213771]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_69 : List (List Nat) := [[w80,w5,w0,w3,w288,w14],[w62,w41,w80,w5,w0,w14],[w41,w80,w5,w0,w3,w14,w176],[w80,w5,w0,w3,w14,w349,w68],[w93,w80,w5,w0,w3,w14,w68],[w278,w80,w5,w0,w3,w14],[w80,w5,w0,w3,w14,w349],[w80,w5,w279,w0,w3,w14],[w80,w5,w0,w3,w14,w357],[w80,w5,w231,w0,w3,w14],[w80,w5,w0,w182,w14,w68],[w80,w5,w0,w183,w14,w68],[w269,w195,w80,w0,w3,w14],[w80,w5,w276,w0,w3,w14],[w269,w80,w5,w0,w182,w14],[w269,w80,w5,w0,w183,w14],[w80,w5,w0,w183,w14],[w5,w0,w881,w3,w14,w883,w68],[w336,w56,w5,w881,w3,w14,w68],[w336,w5,w882,w0,w3,w14,w68],[w336,w202,w5,w0,w3,w14,w68],[w336,w269,w5,w0,w881,w3,w14],[w5,w353,w0,w3,w14,w883,w68],[w5,w353,w0,w3,w92,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_69 : LevelN true s14_T 6 s14_d_6_69 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 445 [13126694083034855424,18101338180369980290,17633888337410079546,13231151245258051197,266758531238808437,16708209709101632286,16075054510574358005,7065725788321873716,4307730612686288913,12150777896558472,17832143516954737410,62062980460127309,8378066622555296136,9075517595152449015,14402492358266969978,3110648215196798476,8103013815018643217,9077637299206142527,1676710556412983292,13828266873145994059,1288674938702202628,17889668891222805278,16073204065425790029,18349880400164618743,5433174810794396797,13531703757250530248,9225830869186936837,544241592081529753,16176939151000290527,5408405029320654977,4255364751687874527,948899472929722637,17560115525778059067,1046436999944788861,17359192434272417851,1042728300102797181,9437256743727821288,16072926920471459899,13262538089626991991,16685142655896664963,8079034715332441857,4255195708680298247,17651822816235843696,2504250242248826749,12805132178126983724,9078924808387788274,13886277564225335935,17094713648988282659,12645537072216505840,14951381474916169695,800479090866692538,586120698]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_70 : List (List Nat) := [[w336,w5,w351,w0,w3,w14,w68],[w336,w5,w0,w3,w14,w885,w68],[w336,w889,w5,w0,w3,w14,w68],[w336,w886,w5,w0,w3,w14,w68],[w336,w5,w353,w3,w14,w323,w68],[w336,w56,w5,w353,w3,w14,w68],[w336,w269,w5,w353,w0,w3,w14],[w5,w353,w0,w3,w887,w14,w68],[w1278,w5,w353,w0,w3,w14,w68],[w5,w351,w353,w0,w3,w14,w68],[w5,w351,w0,w3,w14,w68],[w5,w353,w0,w3,w14,w885,w68],[w5,w0,w3,w14,w885,w68],[w889,w5,w353,w0,w3,w14,w68],[w889,w5,w0,w3,w14,w68],[w886,w5,w353,w0,w3,w14,w68],[w886,w5,w0,w3,w14,w68],[w7,w5,w353,w0,w3,w14,w68],[w5,w220,w353,w0,w3,w14,w68],[w5,w353,w3,w14,w323,w68],[w56,w5,w353,w0,w3,w14,w68],[w56,w5,w353,w3,w14,w68],[w5,w353,w0,w3,w14,w47,w68],[w41,w5,w353,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_70 : LevelN true s14_T 6 s14_d_6_70 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 297 [17089756371947039725,16114533536529840095,3036186739013234696,1192884500724415989,2472724728550126117,16090583160168974559,11819942421773419272,4346129706756284466,639265271181146079,13029391700764691959,12901435575515185649,12806015344063483489,1803936958280478946,639260048500459743,2287984676573455019,15027934415281631935,17565786998490138847,1792192266817740941,18016896391559886112,2417856592515436941,3137524637684359949,10228152674933786667,3013667576947990289,1953214662797120795,1792180911230112293,16077766487045268324,7029541515984745752,16869306137399844640,16076473276560412145,14969888198255552536,10228152095386249890,1949531640842292192,16076518191209294336,6059838606515501832,10228635833751145973,12472964411052484273,2945181470932474079,16078458560612720480,17865573160]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_71 : List (List Nat) := [[w5,w353,w0,w170,w3,w14],[w62,w5,w353,w0,w3,w14],[w5,w353,w0,w3,w127,w14,w68],[w269,w5,w353,w0,w3,w14,w68],[w5,w0,w3,w14,w1279,w68],[w1280,w5,w0,w3,w14,w68],[w5,w0,w1281,w14,w47,w68],[w5,w0,w3,w92,w14,w883,w68],[w336,w5,w880,w0,w3,w14,w68],[w336,w5,w94,w0,w3,w14,w883],[w5,w0,w3,w44,w14,w883,w68],[w7,w5,w0,w3,w14,w883,w68],[w5,w220,w0,w3,w14,w883,w68],[w5,w0,w3,w14,w883,w323,w68],[w56,w5,w0,w3,w14,w883,w68],[w39,w5,w0,w3,w14,w883,w68],[w5,w880,w0,w3,w14,w883,w68],[w5,w880,w0,w3,w14,w68],[w5,w0,w3,w14,w883,w898,w68],[w889,w5,w0,w3,w14,w883,w68],[w900,w5,w0,w3,w14,w883,w68],[w5,w94,w0,w3,w14,w883,w68],[w766,w5,w0,w3,w14,w883,w68],[w5,w0,w3,w14,w883,w47,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_71 : LevelN true s14_T 6 s14_d_6_71 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 245 [3316443738111852472,1792189185264693499,10228273995665564174,16139509150152451648,12129260890409077272,2945253918879590623,3130766396069416438,2752653065035796713,7040134853919160162,1959099456261860918,12898565742579101747,1018570951310585137,9075870211690648091,2945073500894473167,6496688036512742568,2945182179739248863,10228187735943143180,16085825630098097634,17659614648268365880,15139095491204431453,2417853354646680240,16105479550707065660,16074254025772367400,14265115825956475448,10229275084108041715,17670118676255792929,9815841075249570701,6501191886943980170,12938264924827604284,2]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_72 : List (List Nat) := [[w41,w5,w0,w3,w14,w883,w68],[w5,w0,w3,w14,w883,w1282,w68],[w1283,w5,w0,w3,w14,w883,w68],[w5,w0,w3,w127,w14,w883,w68],[w336,w340,w5,w0,w3,w14,w68],[w336,w5,w94,w0,w3,w92,w14],[w336,w269,w5,w0,w3,w92,w14],[w7,w5,w0,w3,w92,w14,w68],[w340,w5,w0,w3,w14,w68],[w5,w94,w0,w3,w92,w14,w68],[w5,w94,w0,w3,w92,w14],[w198,w5,w0,w3,w92,w14],[w5,w0,w3,w92,w14,w1284,w68],[w5,w0,w3,w92,w14,w47,w68],[w269,w5,w0,w3,w92,w14,w68],[w269,w5,w0,w3,w92,w14],[w5,w0,w3,w92,w14,w176],[w5,w0,w3,w356,w14,w68],[w336,w56,w5,w3,w44,w14,w68],[w336,w62,w5,w0,w44,w14],[w336,w5,w0,w3,w33,w14,w68],[w336,w761,w5,w0,w3,w14,w68],[w336,w5,w0,w3,w55,w14],[w336,w269,w5,w0,w3,w44,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_72 : LevelN true s14_T 6 s14_d_6_72 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 304 [12827996335373485568,17257214002049263650,11540553071521034812,9078193482207125308,10229247700213179028,12803930221406348259,13823836999383213617,1953405062164238512,5251061366982129887,16091837870119626752,2445650446059581240,11581627175996546850,13062935958675913227,49738654940135600,16222161711284301344,17295564427484988755,16323657348066337933,2902815651530846384,2481749163222639282,1949531636243767777,196517508987567602,12198245491118481418,13423224078086846000,6170417649188900337,10229298242543333419,8099412278363348884,1011701193125007280,25016039397896443,1553175935949930615,10228433082404172539,5011928134723555381,168196666663313586,2945083678151824650,18023979654530665227,6403840288104834189,10227890867693522422,123264853]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_73 : List (List Nat) := [[w336,w5,w0,w3,w14,w392,w68],[w336,w5,w0,w3,w394,w14,w68],[w336,w5,w0,w3,w267,w14],[w336,w7,w5,w3,w14,w323,w68],[w336,w56,w7,w5,w3,w14,w68],[w336,w7,w5,w94,w0,w3,w14],[w336,w7,w5,w0,w170,w14],[w336,w269,w7,w5,w0,w3,w14],[w336,w5,w906,w0,w3,w14,w68],[w5,w220,w906,w0,w3,w14,w68],[w5,w906,w0,w3,w14,w68],[w907,w5,w220,w0,w3,w14,w68],[w336,w360,w220,w0,w3,w14,w68],[w336,w360,w0,w3,w14,w68],[w336,w56,w5,w220,w3,w14,w68],[w336,w5,w220,w0,w84,w14,w68],[w336,w5,w0,w84,w14,w68],[w336,w168,w5,w220,w0,w14,w68],[w336,w5,w444,w0,w3,w14,w68],[w336,w5,w220,w0,w3,w14,w272],[w336,w270,w5,w220,w0,w3,w14],[w336,w270,w5,w0,w3,w14,w68],[w336,w270,w5,w0,w3,w14],[w336,w5,w220,w3,w14,w323,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_73 : LevelN true s14_T 6 s14_d_6_73 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 248 [18099890510200214166,745591069321039346,2162487264509623048,18142062745180758011,16071452197908091977,6980624682077518680,5250932947195463430,18157341128531304383,16541144106852856240,13270961339385207007,6009547675330862802,16075192016961242402,18362135413353479768,6236907900492596877,17899802419264907487,2280666391824537229,1953244533577712056,16108365277247174826,10231730711871487336,8709706102750109686,17487968116967706098,1970199443137320589,16122072230900226271,16097991456191280744,1792226054987102072,16123605685166826198,13093570184179987685,10920653471426776564,16120509465255114975,17851454186539912312,16081208404511585933,10228134018587746295,15139725277165838214,8614811561725693438,16090666764158728415,12805713822760865400,17446945865938250625,1951903573946136461,17332348939231127775,63373]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_74 : List (List Nat) := [[w336,w5,w220,w94,w0,w3,w14],[w336,w198,w5,w220,w0,w3,w14],[w336,w5,w220,w0,w170,w3,w14],[w336,w62,w5,w220,w0,w3,w14],[w336,w5,w220,w0,w3,w14,w176],[w336,w269,w5,w220,w0,w3,w14],[w336,w5,w0,w3,w14,w363,w68],[w5,w0,w3,w14,w363,w68],[w336,w309,w0,w3,w14,w68],[w336,w5,w94,w3,w14,w323,w68],[w336,w5,w94,w3,w14,w323],[w336,w274,w5,w0,w14,w68],[w336,w5,w0,w3,w14,w323,w176],[w336,w269,w5,w0,w3,w14,w323],[w336,w5,w0,w3,w14,w122,w68],[w336,w5,w0,w3,w14,w122],[w593,w56,w5,w0,w3,w14,w68],[w336,w865,w5,w0,w3,w14,w68],[w865,w5,w0,w3,w14,w68],[w889,w56,w5,w0,w3,w14,w68],[w336,w380,w56,w5,w0,w3,w14],[w336,w380,w5,w0,w3,w14,w68],[w336,w380,w5,w0,w3,w14],[w126,w336,w56,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_74 : LevelN true s14_T 6 s14_d_6_74 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 296 [14106090480188156127,9862628706870595058,4075179376082739026,10227967743004937713,6381020323194134279,3249221723044241316,16072072595038400928,16076030838525785992,3137412109144290168,3144280184695202490,13129746244612188731,16116287344627888063,16549130740270738312,10230525297603701376,6772614353072179569,16139770004868041666,16757317772338134152,2206958128458251040,11644302068696451295,12266514105770836128,13107128523388140117,11015574494403082912,18061842376279297522,2994313525975959693,18111663487919792811,11788417223663415868,10685253399708445578,12253008560932839179,4340532157947753144,14285944883234449375,12878904237771488755,2689271726781827970,13479135913723475979,842448316920819888,12735626550449140254,11015656864206085920,11064775903512735992,15751585073227041672,16069065082106601216,10231783487995297176,134137]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_75 : List (List Nat) := [[w336,w5,w0,w3,w14,w432,w68],[w336,w56,w39,w5,w3,w14,w68],[w336,w56,w5,w94,w0,w3,w14],[w336,w56,w5,w94,w3,w14,w68],[w336,w56,w5,w94,w3,w14],[w336,w198,w56,w5,w0,w3,w14],[w336,w56,w766,w5,w3,w14,w68],[w336,w56,w5,w0,w170,w3,w14],[w336,w62,w56,w5,w0,w3,w14],[w336,w56,w5,w0,w3,w14,w176],[w336,w56,w269,w5,w0,w3,w14],[w336,w912,w5,w0,w3,w14,w68],[w912,w5,w0,w3,w14,w68],[w336,w5,w0,w275,w3,w14,w68],[w336,w5,w0,w275,w3,w14],[w336,w39,w5,w0,w3,w14,w176],[w336,w269,w39,w5,w0,w3,w14],[w336,w5,w94,w0,w70,w14,w68],[w336,w5,w0,w70,w14,w68],[w336,w5,w0,w3,w14,w66,w68],[w336,w120,w5,w0,w3,w14,w68],[w336,w5,w94,w0,w3,w127,w14],[w336,w269,w5,w94,w0,w3,w14],[w336,w5,w94,w0,w3,w70,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_75 : LevelN true s14_T 6 s14_d_6_75 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 222 [16563987987736509500,3066372628907855351,11015587594900361739,17629586707641936552,11730548677705161357,14036207119652403610,9983908253625126386,16081294486350178527,17334792514505060248,6404042313971051149,10228415334781193725,15316161987756292826,11015570002714337803,12168560776553701566,3626851439821335391,11901654070137566054,12106476997672216799,2462109016715274837,13321378927031782906,10230077047643971585,1011094399012626218,4097997305695503368,17356973148297813766,12674983899687053,2398412488970516703,18178743796690188842,18026258549375449997,11554703899425997709,2447065243209752380,16071017065016588860,2164306814661755576,2]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_76 : List (List Nat) := [[w336,w5,w94,w0,w70,w14],[w336,w463,w5,w94,w0,w3,w14],[w336,w83,w5,w94,w0,w14],[w336,w83,w5,w0,w14],[w336,w5,w444,w94,w0,w3,w14],[w336,w5,w94,w0,w3,w14,w66],[w336,w5,w0,w3,w14,w66],[w336,w380,w5,w94,w0,w3,w14],[w336,w120,w5,w94,w0,w3,w14],[w336,w5,w94,w0,w3,w14,w47],[w336,w41,w5,w94,w0,w3,w14],[w336,w5,w0,w3,w14,w403],[w336,w5,w0,w3,w14,w768,w68],[w336,w5,w769,w0,w3,w14,w68],[w336,w269,w766,w5,w0,w3,w14],[w5,w0,w3,w14,w915,w68],[w336,w5,w200,w0,w3,w14,w68],[w336,w5,w0,w170,w14,w47],[w336,w269,w5,w0,w3,w14,w47],[w336,w5,w0,w3,w14,w512],[w917,w5,w0,w3,w14,w68],[w336,w5,w43,w0,w3,w14,w68],[w336,w5,w0,w3,w288,w14],[w336,w62,w41,w5,w0,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_76 : LevelN true s14_T 6 s14_d_6_76 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 348 [10055967613994012552,16166615499935486943,13514733728741166578,14667650766588120560,17295093538003909888,17852532839256437901,18354666415420606400,16071532810550115213,17719136748002215848,10232094416302708877,17706147384545636636,17638594074668711053,13321390175274812557,15676455021533957625,840981800655825119,5250928693785143519,18066957830551412917,17476464280267881613,18273600936849082765,17337888756272696461,11734566433548381069,11136822199085345547,10230991838786412329,17504521960263905484,133102070933748877,3282544557061710112,17982296656345508625,16078481299523779597,5588387360940276024,1991591529456411586,16135588418237751083,10227795210206631384,3135702567176691533,17704087672147165407,2753441739857821069,2750339726754906915,15667206026008518436,15627451734219853307,11352994179008366345,10228238449122660397,17757439201936277645,14474335192602424205,12876828174700088827,7138924444299878274,17496593072034816822,10228310331656039565,16078089122581705746,6559038934503391704,17354866548483994032,7359447834037509517,10228466687979581664,1141908716920037549,16513911]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_77 : List (List Nat) := [[w336,w269,w41,w5,w0,w3,w14],[w336,w278,w5,w0,w3,w14],[w336,w5,w0,w3,w14,w349],[w336,w5,w279,w0,w3,w14],[w336,w5,w0,w3,w14,w357],[w5,w0,w3,w127,w1285,w14,w68],[w336,w671,w5,w0,w3,w14,w68],[w336,w269,w5,w0,w3,w127,w14],[w336,w5,w231,w0,w3,w14],[w269,w365,w5,w0,w3,w14,w68],[w336,w5,w276,w0,w3,w14,w68],[w336,w269,w5,w0,w182,w14,w68],[w336,w5,w0,w182,w14,w68],[w336,w269,w365,w5,w0,w3,w14],[w269,w365,w5,w0,w3,w14],[w336,w380,w269,w5,w0,w3,w14],[w336,w269,w5,w0,w654,w3,w14],[w336,w923,w269,w5,w0,w3,w14],[w336,w269,w5,w276,w0,w3,w14],[w336,w5,w276,w0,w3,w14],[w336,w269,w5,w0,w3,w182,w14],[w336,w269,w5,w0,w182,w14],[w336,w921,w269,w5,w0,w3,w14],[w336,w269,w5,w0,w183,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_77 : LevelN true s14_T 6 s14_d_6_77 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 272 [18096026438133117664,13442681594275604703,6381023096449654896,768108990071351519,1165072337010164256,984282787946147874,15627225350473974011,6403884659098132782,17357113267069705984,3108325478929333645,5948675337721946754,16290120942998123068,16780133077676634288,17625082333825273346,9809407237077854605,3126217169198988066,15627327489608661819,16069978168609377782,5250919883187029800,202797832784780806,8138253037373195216,10229619649680373519,16780305069209345918,17416131208072302074,17356466101245955725,16135990622361176973,17382785764297859048,17643096744082218893,12217692844176654221,1583260801797716191,10230480567005941307,948917271802874672,10228272904367824653,16069000210836676441,17909101439814071528,10229281927448217917,17796219316299423726,858180980300623501,17302679143724932872,276400593042144909,46]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_78 : List (List Nat) := [[w336,w5,w0,w183,w14],[w925,w5,w0,w3,w127,w14,w68],[w269,w925,w5,w0,w3,w14,w68],[w171,w5,w3,w14,w68],[w168,w5,w0,w14,w68],[w831,w5,w0,w3,w14,w68],[w5,w94,w3,w14,w601,w68],[w5,w0,w17,w14,w601,w68],[w5,w0,w170,w14,w601,w68],[w5,w0,w3,w127,w14,w601,w68],[w269,w5,w0,w3,w14,w601,w68],[w5,w0,w3,w14,w1286,w68],[w98,w41,w5,w0,w14,w68],[w1287,w5,w0,w3,w14,w68],[w5,w1288,w0,w3,w14,w68],[w269,w1262,w5,w0,w3,w14,w68],[w83,w5,w0,w14,w68],[w5,w0,w3,w14,w446,w68],[w447,w5,w0,w3,w14,w68],[w5,w0,w3,w1289,w14,w68],[w1290,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_78 : LevelN true s14_T 6 s14_d_6_78 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 412 [137146491559872256,18156980977166507806,8595112052522435040,2164424106632450884,3593976070950253027,5280785040187607518,3653376097678935520,15018932041781772979,16087735218655360991,4674807844924819704,312161529666074847,4665603808975359472,7224675627109392898,3676009929458855942,7369030506911057664,4675593139111124740,13802954665907583199,13269859610031874115,311966668268998130,4829125653523620707,3767053298654050527,3770935931158425603,8194337468760929126,4648488841016738276,4837444549312001109,137241358907998336,3102546799467503111,3895109642032804535,10892847884333351734,10912259284329183573,4990290414244201273,1216590985207099973,3462815339425901355,2451103064864796898,123456]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_79 : List (List Nat) := [[w5,w0,w3,w14,w929,w68],[w5,w0,w3,w1291,w14,w68],[w1292,w41,w5,w0,w14,w68],[w360,w5,w6,w0,w3,w14,w68],[w56,w5,w6,w220,w3,w14,w68],[w5,w6,w444,w0,w3,w14,w68],[w270,w5,w6,w0,w3,w14,w68],[w5,w6,w220,w94,w3,w14,w68],[w335,w5,w6,w0,w3,w14,w68],[w380,w5,w6,w0,w3,w14,w68],[w5,w6,w0,w3,w14,w432,w68],[w56,w5,w6,w94,w3,w14,w68],[w164,w5,w6,w0,w3,w14,w68],[w5,w6,w0,w3,w14,w66,w68],[w120,w5,w6,w0,w3,w14,w68],[w5,w6,w94,w0,w3,w127,w14],[w164,w5,w6,w94,w3,w14,w68],[w164,w5,w6,w3,w14,w68],[w5,w94,w72,w3,w14,w68],[w5,w6,w94,w70,w14,w68],[w5,w6,w94,w3,w14,w66,w68],[w120,w5,w6,w94,w3,w14,w68],[w41,w5,w6,w94,w14,w68],[w5,w6,w94,w170,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_79 : LevelN true s14_T 6 s14_d_6_79 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 393 [10633582222317065105,3461543040674796814,16299409961941087758,4149387082008177427,1197381579624560182,3694205151390326595,17741143769698748160,7365138078637511684,289360997894014003,16096801045636379824,4846782728007559600,4949460405810672907,7135166649489547054,3985859391896420831,6961991286261199924,6071989052645786677,12705780813803162079,5448119082223211700,13066772784797664331,16116777005758673129,18127162195909916920,2395948082135800731,711369789664542734,17604646967275549882,711322726486425757,11382577437845271085,16160047986926466272,4618968102392077812,17992190431969215828,17583388894280589469,16070321231354339741,11381804834747628297,4746869551862318145,340314101490228720,3314843127021700678,11171655927291878203,27057678139654174,3317737712178438149,17560126343634509925,124923198583197]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_80 : List (List Nat) := [[w5,w6,w94,w3,w127,w14],[w772,w5,w6,w3,w14,w68],[w42,w5,w6,w0,w14,w68],[w5,w0,w377,w14,w68],[w5,w6,w0,w288,w14,w68],[w269,w41,w5,w6,w0,w14,w68],[w93,w5,w6,w0,w14,w68],[w5,w0,w180,w14,w68],[w207,w5,w6,w0,w3,w14,w68],[w5,w0,w3,w127,w14,w1293,w68],[w671,w5,w6,w0,w3,w14,w68],[w269,w5,w6,w0,w3,w127,w14],[w195,w5,w6,w0,w3,w14,w68],[w269,w5,w1294,w0,w3,w14,w68],[w5,w6,w276,w0,w3,w14,w68],[w269,w5,w6,w0,w182,w14,w68],[w56,w32,w5,w3,w14,w68],[w49,w32,w5,w0,w14,w68],[w62,w32,w5,w0,w14,w68],[w32,w5,w0,w3,w127,w14,w68],[w32,w5,w0,w3,w14,w68,w176],[w253,w32,w5,w0,w3,w14,w68],[w269,w32,w5,w0,w3,w14,w68],[w297,w56,w5,w3,w44,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_80 : LevelN true s14_T 6 s14_d_6_80 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 360 [1009452286557336752,13065025033793896523,4994492742854640820,16077368278929466894,10707670151266541652,8377737314114487908,4907198960258937012,495238410552352244,3333198567950507903,4612868123350342111,12982221831566983179,19147308803399155,3460481809321897476,8615841230212871779,8617468782655521547,11380612282941748115,16149419676311609457,2163699717783244273,4836306596950590438,3314420075656721972,7364234233995976506,16096766956873757539,4900873202563298465,6672955718643006000,5343659471027838553,11382226436101180324,16962349075374496961,7870178825851844201,11383260672699709252,3683497962974210497,9790693921304761567,17946410572501520052,17703397108613763485,3017171540863484573,7431676016426197537,7217545426115701289,3017259098068123833,9411954166457338214,178799232231903]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_81 : List (List Nat) := [[w98,w56,w5,w44,w14,w68],[w56,w5,w3,w833,w14,w68],[w380,w56,w5,w3,w44,w14,w68],[w126,w56,w5,w3,w44,w14,w68],[w56,w49,w5,w44,w14,w68],[w62,w56,w5,w44,w14,w68],[w56,w5,w3,w33,w14,w68],[w56,w5,w3,w55,w14,w68],[w56,w5,w3,w55,w14],[w56,w5,w3,w44,w14,w68,w176],[w56,w269,w5,w3,w44,w14,w68],[w5,w0,w265,w14,w68],[w5,w0,w44,w14,w68,w381],[w49,w5,w0,w33,w14,w68],[w49,w5,w0,w55,w14,w68],[w49,w5,w0,w55,w14],[w49,w269,w5,w0,w44,w14,w68],[w5,w0,w81,w14,w68],[w5,w0,w44,w14,w357,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_81 : LevelN true s14_T 6 s14_d_6_81 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 514 [3017145991349377348,16088142857552650140,7922035917054852393,17482408784320596881,6056005251694714777,1413550499725696798,12973564355128254219,16072033306664091824,3017248213518861113,4170233447941643773,10969043813873349782,5276494287814570819,17346108324036451828,18102746026558054765,16112141817199838109,2566475961128058425,16101861778092061769,11384335557430475542,11035118646616627460,1960365399227042571,1964725419848963807,16076536773147477019,795736085154886729,829680413524483925,17894172773969987551,12558533471554748781,11382219226077316548,16074646664314112435,8403143276879364681,10708980150617890587,840663079850729227,11380760928501014009,5264233766617811795,841128455411720084,15090990703513785567,6649919209840428186,16128689822671019513,17319119084471582281,5323091568813020573,17535292198648913401,6115619113676678301,9076743837612171130,17984158519122133128,10378860231107318685,16999855715879157771,16071387343582999408,11380764920085742937,16072793302218899573,6475945820158323033,17396826718276098966,17417218678515151763,16124467697418286493,529699682522237017,5619746725288603792,7854445416835112885,1953225273807599923,651067400287947622,10445428603688584336,17784831337472527977,17788185945152755357,10377578540494160493,2782644803951524244,16088438912475949535,5324835807509309785,8369622686902464148,10949532656152862523,690426910531162932,17559539018312357008,17956702246510649757,12747815456600617885,8547256708486307316,1711289241]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_82 : List (List Nat) := [[w62,w5,w0,w33,w14,w68],[w62,w5,w0,w55,w14,w68],[w62,w5,w0,w55,w14],[w359,w5,w0,w3,w33,w14,w68],[w359,w5,w0,w3,w14,w68],[w5,w0,w3,w1295,w14,w68],[w5,w0,w3,w33,w14,w68,w1296],[w387,w5,w0,w3,w33,w14,w68],[w387,w5,w0,w3,w14,w68],[w5,w0,w3,w33,w14,w68,w176],[w269,w5,w0,w3,w33,w14,w68],[w1263,w761,w5,w0,w3,w14,w68],[w874,w5,w0,w3,w14,w68],[w389,w761,w5,w0,w3,w14,w68],[w389,w5,w0,w3,w14,w68],[w1297,w761,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w1298,w68],[w761,w5,w0,w3,w14,w68,w176],[w761,w269,w5,w0,w3,w14,w68],[w90,w5,w0,w3,w55,w14,w68],[w90,w5,w0,w3,w14,w68],[w5,w0,w3,w55,w14,w97,w68],[w5,w0,w3,w14,w97,w68],[w121,w5,w0,w3,w55,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_82 : LevelN true s14_T 6 s14_d_6_82 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 467 [1051143971794710761,16079343765324917215,9076203367101757801,3479557623854456760,10414686946688884628,9225882775515869414,11382918465923709235,328921723095770790,1049469134036854425,13158953737573599556,7925982765467331039,5323141823391722338,3163389480352479298,18208978943228910501,6009554892373075357,10230667315750710059,6476118216030612021,16081090623769017530,9273108103784533865,7136940634752988549,9807448563724485480,12868616040260306971,1984778876362202611,3725981125176373944,10227930193267492456,11381920387639950149,7713020871143647413,5407074257662088860,4203452804522191656,1056132057401570150,9275666333184810763,3725981262615327416,10227930512672427624,12842937506215278677,5815698209764223872,1045034284709458104,2705088454309806258,15747545283488737317,2689397429781061298,9398440100198299235,16072965926821799195,5322989406572415270,18152879617943460517,8781886911010168811,476366290272361977,24912427597029276,13231006325142867445,13269538731487788559,10231483321039691250,9827808017073793893,6134098773246261259,15957553055278940256,137613354878003679]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_83 : List (List Nat) := [[w121,w5,w0,w3,w14,w68],[w5,w0,w3,w55,w127,w14],[w5,w0,w3,w55,w14,w176],[w253,w5,w0,w3,w55,w14],[w269,w5,w0,w3,w55,w14],[w79,w5,w0,w3,w55,w14],[w90,w5,w0,w3,w55,w14],[w5,w0,w3,w1295,w55,w14],[w5,w0,w3,w55,w14,w97],[w389,w5,w0,w3,w55,w14],[w121,w5,w0,w3,w55,w14],[w5,w0,w3,w14,w1299,w68],[w5,w0,w3,w1300,w14,w68],[w1245,w5,w0,w3,w127,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_83 : LevelN true s14_T 6 s14_d_6_83 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 504 [6132547518076758811,6377996156679692827,13485711442692481563,9556059725547810992,9973748990524197643,52363820274293531,9934800820119961611,7602190934809971537,9803075834546227979,7268677436098207488,9934662094190439922,11382479292297420803,432517130001673108,11531467609072898054,16071940678754016752,9267292029067462025,802204439760264971,18061698447453510923,580515767114033309,10925160952237021321,13297522072881442875,6172888836086275572,9934811761591871498,13448985299005344647,16106201075763064484,9838640080480416903,16072126639569719464,2209202585513884041,14167747092224685791,14311871623001222651,9934844699316182829,15608905424063597195,9274465795406344378,470064176271821279,13261709473606043288,5618955078260881536,9934915068057018198,11383677562292641279,11380849905875991065,16112841900314714068,476361379569847657,9286624791279868383,9240073084191353358,9934810764631113958,9868686341413581755,12252899368153767755,17343556662782630367,833178087443159197,13677628017064249500,13720743880135931360,1346905114367721648,2754904873976222642,12764699231177810098,7161603794400717586,2891788020423217634,6940246085131701003,8800]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_84 : List (List Nat) := [[w1245,w269,w5,w0,w3,w14],[w1245,w5,w0,w3,w14,w1299],[w1245,w5,w0,w3,w1300,w14],[w207,w5,w0,w3,w44,w14,w68],[w671,w5,w3,w44,w14,w68],[w1301,w5,w0,w3,w14,w68],[w58,w5,w0,w3,w44,w14,w68],[w58,w0,w3,w44,w14,w68],[w5,w0,w3,w266,w14,w68],[w480,w5,w0,w3,w44,w14,w68],[w5,w146,w3,w44,w14,w68],[w5,w0,w3,w834,w14,w68],[w195,w5,w0,w3,w44,w14,w68],[w5,w0,w3,w388,w14,w68],[w5,w0,w3,w14,w1302,w68],[w1303,w5,w0,w3,w14,w68],[w951,w5,w0,w3,w14,w68],[w56,w952,w5,w3,w14,w68],[w952,w5,w0,w3,w127,w14,w68],[w952,w5,w0,w3,w14,w68,w176],[w253,w952,w5,w0,w3,w14,w68],[w269,w952,w5,w0,w3,w14,w68],[w836,w5,w0,w3,w14,w68],[w5,w0,w3,w127,w14,w392,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_84 : LevelN true s14_T 6 s14_d_6_84 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 479 [13065982524312854706,16289768401971591939,376987017265488048,801835220053919246,6940246085131706546,6457587229523911264,12901459094444830897,813756263538446512,11382860269227817742,804785275153156888,9273568193236456715,3017189778031726773,11381031742981739857,111488940905509416,10088443456932153536,8781891900177178764,153161462389983430,9163551586103929311,11244941296318770683,11268892052990272800,11265926339046957110,6139142896367043157,1202815821626777073,6124949038651858699,1948663474594820272,11380633651837267979,375732857991801650,63244262392856752,6161170628283163395,11380790124638178075,17393638401917277522,3115131201093986461,4276256785152139067,5421035854316657119,9274356750531979743,13140196440779609013,7112920127623474018,3141650734773315737,12878340422215736078,1987690221233408402,3100743923713356470,9915201807070072424,11140180407012071707,5900857426547695497,12485290562932117141,5519688525489224109,9122568102731422175,16080506651169858994,4131241865332366233,2204549962398872422,18412931288387240159,12240745353156621325,0]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_85 : List (List Nat) := [[w5,w0,w3,w14,w392,w68,w176],[w253,w5,w0,w3,w14,w392,w68],[w269,w5,w0,w3,w14,w392,w68],[w5,w0,w3,w14,w393,w68],[w955,w5,w0,w3,w14,w68],[w56,w5,w3,w394,w14,w68],[w905,w5,w0,w3,w14,w68],[w5,w0,w3,w394,w14,w68,w176],[w269,w5,w0,w3,w394,w14,w68],[w5,w0,w3,w1304,w14,w68],[w1305,w5,w0,w3,w14,w68],[w958,w5,w0,w3,w14,w68],[w56,w5,w3,w267,w14,w68],[w5,w0,w3,w14,w268,w68],[w840,w5,w0,w3,w14,w68],[w7,w360,w5,w0,w3,w14,w68],[w56,w7,w5,w220,w3,w14,w68],[w7,w5,w169,w14,w68],[w7,w5,w3,w127,w14,w323,w68],[w7,w5,w3,w14,w323,w68,w176],[w253,w7,w5,w3,w14,w323,w68],[w269,w7,w5,w3,w14,w323,w68],[w7,w335,w5,w0,w3,w14,w68],[w56,w7,w5,w94,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_85 : LevelN true s14_T 6 s14_d_6_85 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 354 [16098570915032443359,16089499317519118505,10829641911115539369,3135214155732838694,362656996617726431,11382327068281158037,3126454962753542186,16072944312616388139,16076578113738131369,16107860710524279094,768390587949889961,10818318351603347541,9914861357488463753,11380601815980171035,3103455804814740378,1019561956531868337,4131367847774446182,1225654259504145995,4131224252911911058,13490215795161150310,12240518360465091425,15753021144492411293,17336571321042625759,5617186899209074061,16081204858735484822,11265999768447531830,13124167204250989973,12746763622012859057,2479674943107871633,7532712079324475830,4677346199383165289,8206471123841210686,331368479497248798,13393586663157971423,16110582149974102178,13603520012974883769,11381755779511368400,2511986507]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_86 : List (List Nat) := [[w198,w56,w7,w5,w3,w14,w68],[w56,w171,w5,w3,w14,w68],[w297,w56,w7,w5,w3,w14,w68],[w56,w7,w335,w5,w3,w14,w68],[w56,w7,w5,w841,w14,w68],[w380,w56,w7,w5,w3,w14,w68],[w56,w7,w5,w3,w14,w68,w437],[w126,w56,w7,w5,w3,w14,w68],[w56,w7,w5,w3,w14,w432,w68],[w56,w7,w5,w17,w14,w68],[w56,w7,w5,w170,w14,w68],[w56,w7,w5,w3,w127,w14,w68],[w56,w7,w5,w3,w14,w68,w176],[w253,w56,w7,w5,w3,w14,w68],[w56,w269,w7,w5,w3,w14,w68],[w7,w164,w5,w0,w3,w14,w68],[w7,w5,w0,w3,w14,w66,w68],[w7,w120,w5,w0,w3,w14,w68],[w253,w7,w5,w94,w0,w3,w14],[w7,w563,w5,w0,w3,w14,w68],[w7,w5,w0,w3,w14,w403,w68],[w7,w5,w0,w3,w618,w14,w68],[w198,w7,w5,w0,w3,w127,w14],[w40,w7,w5,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_86 : LevelN true s14_T 6 s14_d_6_86 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 251 [4942989461405583691,11381796118426254415,4924008626526027899,10396242030731321241,10667802996232923460,10512583593026760009,836435813845868025,4943467910914000607,5301871156218535417,7754628237038169417,16111960008074805424,7922039251041950009,5263357607853769971,11383204960895105428,10943523266507366379,18130912317491482098,11380677159369437252,5274272413274576026,10379419492824431071,18114598214117714244,6105156449688589974,11382338268803976035,7150354365949487451,7305778376845203003,3718009123725072745,57301295831934549,13992459241227]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_87 : List (List Nat) := [[w7,w770,w5,w0,w14,w68],[w269,w7,w5,w0,w17,w14,w68],[w199,w7,w5,w0,w14,w68],[w7,w93,w5,w0,w14,w68],[w207,w7,w5,w0,w3,w14,w68],[w671,w7,w5,w0,w3,w14,w68],[w671,w7,w5,w3,w14,w68],[w7,w5,w0,w3,w127,w14,w176],[w7,w58,w5,w0,w3,w14,w68],[w7,w58,w0,w3,w14,w68],[w7,w5,w231,w0,w3,w14,w68],[w7,w480,w5,w0,w3,w14,w68],[w7,w5,w146,w0,w3,w14,w68],[w7,w5,w146,w3,w14,w68],[w253,w269,w7,w5,w0,w3,w14],[w7,w195,w5,w0,w3,w14,w68],[w7,w5,w276,w0,w3,w14,w68],[w34,w5,w0,w14,w47,w68],[w34,w5,w0,w14,w68,w91],[w34,w5,w0,w3,w127,w14,w68],[w269,w34,w5,w0,w3,w14,w68],[w876,w5,w0,w3,w14,w68],[w1265,w5,w0,w3,w14,w105,w68],[w5,w94,w3,w14,w105,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_87 : LevelN true s14_T 6 s14_d_6_87 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 365 [268261066255077856,13671203954421360213,4148857979835017472,205251991963743571,11383256755570964880,651783017835194859,7147412003242242224,11380790774824038582,17381195905839634939,795789558901623197,16090047761322574051,3312540126104567193,12240567436990696422,7594135356755014064,14465671858142386377,17924480449847882008,9582973436041885,14546393278766956684,7594019182627294208,1571768596565288505,49594787052494321,9572029659995931,50512036565933917,11381662642910987603,3906369528146565962,811902150469445134,17754086946344272967,9179707424142517837,11380842946756624864,11382698292123546476,11382738785477866636,3919157908598699180,17345467189279020331,804860888638507389,526353575933703947,14744205022237181663,18359451494588089792,6142352786590792861,137987481611]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_88 : List (List Nat) := [[w269,w5,w0,w3,w14,w105,w68],[w5,w0,w3,w14,w1306,w68],[w1307,w5,w0,w3,w14,w105,w68],[w1307,w5,w0,w3,w14,w68],[w396,w5,w0,w35,w3,w14,w68],[w396,w5,w0,w3,w14,w68],[w5,w0,w35,w14,w47,w68],[w168,w5,w0,w35,w14,w68],[w5,w0,w1308,w3,w14,w68],[w1309,w5,w0,w35,w3,w14,w68],[w1309,w5,w0,w3,w14,w68],[w49,w5,w0,w35,w14,w68],[w5,w0,w35,w14,w68,w91],[w62,w5,w0,w35,w14,w68],[w269,w5,w0,w35,w3,w14,w68],[w5,w0,w3,w127,w14,w1310],[w5,w0,w3,w1311,w14,w68],[w1312,w5,w0,w3,w14,w68],[w5,w0,w763,w14,w47,w68],[w5,w0,w763,w3,w127,w14],[w5,w94,w3,w106,w14,w68],[w164,w11,w5,w94,w3,w14,w68],[w164,w11,w5,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_88 : LevelN true s14_T 6 s14_d_6_88 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 453 [11381361690340905012,2753441570162748189,2320489057614832901,6161726792721465472,578712771175547707,11381079061899709960,13057733731445487421,16103314377648132786,13459789572526797785,5074227329211670001,10600914097731199774,16470952358356140867,3124827382263710512,229796294007524184,339180929710928000,6162852692628307976,6125493984046777147,580406558147479560,7358445303063876366,15699520048481710916,1028628616547094004,11381124242998140400,12510421286924447885,14816275262290333232,209136886371709155,1009724272157475942,2355984247933981153,7156419380814483634,1347333912850915939,16299372465219679576,2355631155174903377,1963644642489551630,9358550442171293760,360381475965557215,1009000071909344645,1009844271611240251,160763253082414933,13819822254155030603,4322784872809307731,11797928788886150971,1926588436348294502,12964138896710885281,2730156010569657]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_89 : List (List Nat) := [[w11,w5,w94,w70,w14,w68],[w11,w5,w94,w3,w14,w66,w68],[w11,w120,w5,w94,w3,w14,w68],[w11,w5,w94,w14,w47,w68],[w62,w11,w5,w94,w14],[w11,w5,w94,w3,w127,w14],[w269,w11,w5,w0,w14,w47,w68],[w11,w5,w72,w14,w68],[w181,w11,w5,w0,w14,w68],[w11,w5,w0,w14,w357,w68],[w5,w0,w3,w14,w613,w68],[w207,w11,w5,w0,w3,w14,w68],[w614,w5,w0,w3,w14,w68],[w11,w195,w5,w0,w3,w14,w68],[w5,w220,w0,w75,w14,w68],[w562,w5,w220,w0,w14,w68],[w5,w220,w0,w3,w14,w68,w564],[w227,w5,w220,w0,w3,w14,w68],[w553,w5,w0,w3,w84,w14,w68],[w553,w5,w0,w84,w14,w68],[w168,w553,w5,w0,w3,w14,w68],[w168,w553,w5,w0,w14,w68],[w553,w5,w0,w3,w14,w68,w272],[w270,w553,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_89 : LevelN true s14_T 6 s14_d_6_89 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 401 [12948659048071562160,17559781492655037941,16086934739742314141,17359651445638448873,12099447476409326749,4291541150184303071,5786784532189011717,52330015674506736,11381915694227472459,4614797654776367934,12817278203313802208,1124558071468718515,17562043891911293363,794053347587956381,12949344520836608176,16852203726773947136,14546413530239678011,4891047312662466149,18322577466619911966,14888326286085840928,17308290235169086960,48868828853464221,17613002500515144159,1026215842871194080,546910203136567775,13160045215336300697,6341116089563525296,1010254537462646027,1548286094374555733,11380806101325367775,6163679525372378030,5787729359454581563,265716448429727493,17658051948651126256,12438363400834453405,15110064751288820191,4914712412031828411,4734484638259076891,12109606670881219731,121853492911272375,9286168562987146736,13270747051157593589,13285511100173887522,12807060551790838001,1979043822913666544,12804213890929516302,1998784044547130421,17294070718114888159,16262707603473915805,4463609434645437936,30253646826435]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_90 : List (List Nat) := [[w5,w220,w0,w3,w14,w68,w908],[w5,w220,w0,w224,w3,w14,w68],[w56,w360,w5,w220,w3,w14,w68],[w56,w360,w5,w0,w3,w14,w68],[w56,w360,w5,w3,w14,w68],[w360,w5,w1266,w0,w3,w14,w68],[w360,w5,w220,w0,w84,w14,w68],[w360,w5,w0,w3,w84,w14,w68],[w360,w5,w0,w84,w14,w68],[w845,w360,w5,w0,w3,w14,w68],[w360,w168,w5,w220,w0,w14,w68],[w360,w168,w5,w0,w3,w14,w68],[w360,w168,w5,w0,w14,w68],[w360,w5,w444,w0,w3,w14,w68],[w360,w5,w0,w3,w14,w68,w272],[w843,w360,w5,w0,w3,w14,w68],[w360,w270,w5,w0,w3,w14,w68],[w360,w5,w220,w3,w14,w323,w68],[w297,w360,w5,w0,w3,w14,w68],[w983,w360,w5,w0,w3,w14,w68],[w360,w5,w0,w3,w984,w14,w68],[w985,w360,w5,w0,w3,w14,w68],[w360,w5,w0,w986,w3,w14,w68],[w223,w360,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_90 : LevelN true s14_T 6 s14_d_6_90 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 247 [2501942685909776863,13807469611477344698,18005338112572699304,15393790150162904461,12680412446078382513,2280261018891004762,12806725171198730423,11383015043585385537,15110092364394995135,48960940784651761,16072814619864398303,7112193616673373945,17081574707319320057,13023666078703271236,2158548483938688500,15110064735604686234,17266223774431612411,9574449521572752887,4858820626818907090,16091552759782060726,17415898347429903732,17818166843362573581,16069012236793280109,2159487976108588281,16076505202370994090,18017458570440605300,18419154075131934349,16123077956999291245,17446675438120074506,16138453526425165725,16114359790132394088,1950932609226633498,1936451837015274152,12534374141259058676,17734507597057941424,7357438364735197357,1201884551789522419,16080132015520853494,36803834906]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_91 : List (List Nat) := [[w360,w5,w0,w3,w14,w68,w908],[w907,w360,w5,w0,w3,w14,w68],[w360,w5,w0,w224,w3,w14,w68],[w5,w0,w224,w3,w14,w68],[w360,w5,w3,w14,w323,w68],[w360,w5,w94,w0,w3,w14,w68],[w198,w360,w5,w0,w3,w14,w68],[w360,w5,w0,w17,w3,w14,w68],[w360,w5,w0,w3,w14,w47,w68],[w49,w360,w5,w0,w3,w14,w68],[w41,w360,w5,w0,w3,w14,w68],[w360,w5,w0,w170,w3,w14,w68],[w360,w5,w0,w3,w14,w68,w91],[w62,w360,w5,w0,w3,w14,w68],[w222,w360,w5,w0,w3,w14,w68],[w360,w5,w0,w3,w127,w14,w68],[w360,w5,w0,w3,w14,w68,w176],[w253,w360,w5,w0,w3,w14,w68],[w269,w360,w5,w0,w3,w14,w68],[w380,w5,w220,w0,w3,w14,w68],[w126,w5,w220,w0,w3,w14,w68],[w56,w5,w0,w84,w14,w68],[w56,w168,w5,w0,w14,w68],[w56,w5,w0,w3,w14,w68,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_91 : LevelN true s14_T 6 s14_d_6_91 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 281 [9347984697430973151,12535815857686715103,16117372476233480865,16117568189758307098,17489763808316198426,13270850593557917485,7510871540736164786,9807574324775958542,11651854275156658715,1733500867168493342,18332148512310569089,16078604870984073901,4276860485669433098,13202965722929516786,16111112641015635873,3759062735187583786,783528922451206006,16114832390943858484,12535816700178593578,12875217845568365458,16096792182877072095,1251203411435610488,4259291303401676712,16079977086325858859,12536510333593169706,1274821807303221009,16083389984122204858,10674508442375156794,13203111162635307883,6623965953584395187,13020157650608524123,17603341547850673648,1954073328713700269,3797570177033171684,5267816799114490697,11344454258899791348,4242272384009559819,15253118770852442780,5]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_92 : List (List Nat) := [[w56,w270,w5,w0,w3,w14,w68],[w56,w5,w220,w94,w3,w14,w68],[w198,w56,w5,w220,w3,w14,w68],[w297,w56,w5,w220,w3,w14,w68],[w98,w56,w5,w220,w3,w14,w68],[w102,w56,w5,w220,w3,w14,w68],[w380,w56,w5,w220,w3,w14,w68],[w126,w56,w5,w220,w3,w14,w68],[w56,w5,w220,w3,w84,w14,w68],[w56,w5,w220,w84,w14,w68],[w56,w5,w84,w14,w68],[w56,w168,w5,w220,w3,w14,w68],[w56,w168,w5,w220,w14,w68],[w56,w5,w444,w3,w14,w68],[w56,w5,w220,w3,w14,w68,w272],[w56,w270,w5,w220,w3,w14,w68],[w56,w270,w5,w3,w14,w68],[w56,w5,w220,w3,w14,w47,w68],[w56,w49,w5,w220,w3,w14,w68],[w56,w5,w220,w170,w3,w14,w68],[w56,w5,w220,w3,w14,w68,w91],[w62,w56,w5,w220,w3,w14,w68],[w56,w222,w5,w220,w3,w14,w68],[w56,w5,w220,w3,w14,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_92 : LevelN true s14_T 6 s14_d_6_92 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 214 [17563540327720768088,16128425944124093357,12537804620357827130,1953195192891399940,17661768285353294559,4920990781439062957,12537241668305902644,12535809892365819732,16132929572090879348,12534673801920586570,16119700219889075364,16076466856779693817,16076659546192628298,13712017254972783946,13207614109525493184,1971525899003407856,17318275659083379935,409258671350695277,5027172863979059423,17416082623276893276,11041025607839462829,18419143813956782815,5020934938998267675,6173855516317588235,2001126494350008091,17417489997939557828,16108390068035384007,4268098647485185354,4942047449320459019,15379221483383102293,5051661469884323807,17708640109255312489,12973680502519870893,6656811021741960689,6547985324242505286,112064178]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_93 : List (List Nat) := [[w56,w269,w5,w220,w3,w14,w68],[w56,w5,w220,w3,w14,w68],[w380,w56,w5,w0,w3,w14,w68],[w380,w5,w0,w3,w14,w68],[w126,w56,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w432,w68],[w56,w5,w94,w3,w14,w68],[w56,w5,w0,w3,w14,w68,w176],[w56,w269,w5,w0,w3,w14,w68],[w995,w5,w220,w0,w3,w14,w68],[w171,w5,w220,w3,w14,w68],[w168,w5,w220,w0,w14,w68],[w5,w220,w0,w3,w14,w68,w996],[w1313,w5,w220,w0,w3,w14,w68],[w5,w1266,w0,w84,w14,w68],[w270,w5,w1266,w0,w3,w14,w68],[w978,w5,w220,w0,w3,w14,w68],[w168,w5,w220,w0,w84,w14,w68],[w168,w5,w0,w84,w14,w68],[w5,w0,w3,w84,w14,w68,w272],[w843,w5,w0,w3,w84,w14,w68],[w49,w5,w220,w0,w84,w14,w68],[w5,w220,w0,w170,w84,w14,w68],[w62,w5,w220,w0,w84,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_93 : LevelN true s14_T 6 s14_d_6_93 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 314 [3940071789842312690,12813221781679856351,17416916969009033681,9803047301121176263,4039280487141485355,16116143927050398595,3134701310674075559,3904823533712358159,12745762052328727846,17573820567238561793,17416944641106003629,8479699443482846893,17664666615608482133,2676692697744849575,11838322301780811608,3121913212420863771,8073510961548706649,4126920254860746523,1973783260051807044,1956899738654580215,1987396601563427913,2775945947488103924,10982836225655917320,16110585788907478089,16129270369097587562,6576015882717100394,12537575920363440863,5072450307399324836,17634134259738764361,7412652642629117613,3716776659521848137,12535372175233232372,12536163831492547111,13004952708320707639,1987416862663504785,860]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_94 : List (List Nat) := [[w5,w220,w0,w3,w1000,w14,w68],[w1001,w5,w220,w0,w3,w14,w68],[w978,w5,w220,w0,w84,w14,w68],[w5,w444,w0,w84,w14,w68],[w5,w220,w0,w84,w14,w68,w272],[w5,w0,w84,w14,w68,w272],[w843,w5,w0,w84,w14,w68],[w270,w5,w220,w0,w84,w14,w68],[w270,w5,w0,w84,w14,w68],[w5,w220,w84,w14,w323,w68],[w5,w220,w94,w0,w84,w14,w68],[w198,w5,w220,w0,w84,w14,w68],[w5,w220,w0,w1000,w84,w14,w68],[w1001,w5,w220,w0,w84,w14,w68],[w5,w220,w0,w84,w14,w68,w176],[w269,w5,w220,w0,w84,w14,w68],[w5,w220,w0,w84,w14,w68],[w5,w84,w14,w323,w68],[w5,w94,w0,w84,w14,w68],[w198,w5,w0,w84,w14,w68],[w5,w0,w84,w127,w14,w68],[w5,w0,w84,w14,w68,w176],[w253,w5,w0,w84,w14,w68],[w269,w5,w0,w84,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_94 : LevelN true s14_T 6 s14_d_6_94 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 415 [8853851021247379036,5413437268354110594,6638497121504418587,12536844566017239775,17343839041579064167,13020154670018693037,17632069388904296881,16125558455197964365,12999885908884715128,13235512278421843445,9488509197113653983,5165065250871422452,16263822737551767190,16071969419293734320,12937398245385154954,13503725840993480929,12537259260526850481,10006817344700750758,4951260738656421045,8614810706257398684,10006800273864362719,783451447880889528,10006789125045502387,5155178033349259705,12807528013961773492,17603365526202199540,12533994656995715245,2002041288055775080,9848805564787407583,8853955596775267164,12805276214967643633,5474035119941194929,12533559192157260511,12533688046874976232,13533793775527243829,5237107698227043393,6985561189808098075,18273319471562249951,5029645989002665824,16440863168271146779,16090054397001053363,1946681927012759928,4242160233745783519,12798960808122168394,12999152464869324213,17600551381736467953,5366285149945518621,1948663557117393631,12978038982743613275,12732153010481656240,12805054123993686448,17678563022071771572,16107596837843630461,13035070281275537818,12533969523700248053,11261315598991941413,12746508234999109134,1953376612316983521,1953181998741827812,1016645482213126374,12732153018252729244,12535124925585875376,16594522775172172777,1989548039499723952,16080575244374330139,338250122363450202]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_95 : List (List Nat) := [[w1004,w5,w220,w0,w3,w14,w68],[w5,w43,w220,w3,w14,w68],[w5,w220,w0,w3,w14,w68,w1314],[w5,w220,w0,w3,w1005,w14,w68],[w845,w168,w5,w0,w14,w68],[w845,w5,w0,w3,w14,w68,w272],[w979,w5,w220,w0,w3,w14,w68],[w5,w220,w0,w3,w14,w68,w999],[w5,w220,w0,w1009,w3,w14,w68],[w168,w5,w220,w0,w1060,w14,w68],[w168,w5,w444,w0,w3,w14,w68],[w168,w270,w5,w0,w3,w14,w68],[w168,w5,w220,w0,w14,w47,w68],[w168,w5,w220,w0,w14,w68,w91],[w222,w168,w5,w220,w0,w14,w68],[w168,w5,w981,w220,w0,w14,w68],[w168,w979,w5,w220,w0,w14,w68],[w168,w5,w220,w0,w14,w68,w999],[w168,w5,w220,w0,w1009,w14,w68],[w168,w5,w220,w0,w994,w14,w68],[w168,w10,w5,w220,w0,w14,w68],[w168,w5,w220,w0,w14,w296,w68],[w168,w5,w220,w0,w14,w68,w954],[w168,w225,w5,w220,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_95 : LevelN true s14_T 6 s14_d_6_95 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 217 [16097484518836511411,7412673476285284250,12746950928361502048,9451122334501024833,4735685791776110172,16499409975291325945,7412673244356936848,3126814715826187773,12534633414903127929,12534686001238319879,13157269933665064234,1987119736976962625,17774264459929627359,4842569693513856941,7585808086895091555,5303742794712416283,17589776662107217984,12534003380663050413,7701096736427269962,8853936877102985663,9992907038472724224,16069969487597578975,11023086871930847146,17417536791224943839,6560496359044746157,17823884265482018587,17416188175937413293,12535588782157544365,8912050520111298395,75816731]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_96 : List (List Nat) := [[w168,w5,w444,w0,w14,w68],[w168,w5,w220,w0,w14,w68,w272],[w168,w270,w5,w220,w0,w14,w68],[w168,w270,w5,w0,w14,w68],[w168,w5,w220,w14,w323,w68],[w168,w5,w220,w94,w0,w14,w68],[w198,w168,w5,w220,w0,w14,w68],[w168,w5,w220,w0,w14,w68,w176],[w269,w168,w5,w220,w0,w14,w68],[w168,w5,w0,w14,w47,w68],[w41,w168,w5,w0,w14,w68],[w168,w5,w94,w0,w14,w68],[w168,w5,w0,w127,w14,w68],[w269,w168,w5,w0,w14,w68],[w313,w5,w220,w0,w3,w14,w68],[w313,w220,w0,w3,w14,w68],[w671,w5,w220,w3,w14,w68],[w5,w220,w0,w119,w14,w68],[w489,w5,w220,w0,w14,w68],[w120,w5,w220,w0,w3,w68],[w270,w5,w220,w0,w3,w14,w68],[w5,w444,w0,w3,w14,w68,w272],[w5,w444,w0,w3,w14,w272],[w270,w5,w444,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_96 : LevelN true s14_T 6 s14_d_6_96 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 409 [13194201853047913183,13234863183673089905,16072813854643940849,17301502305395391082,1953231476758390445,12537364813556919795,16121670569511346170,1986092708513449530,12096412885178441499,5020948138649161200,16436762032788650719,1964864321551972752,10501755373492153849,12533519657533830158,12537663879791697763,12533993626791844652,12536279439274941244,14618522409876774732,1024119441409630103,3692467102115968052,16155289579795203040,11289943961831367729,17859291367033457375,17543455037546020013,16126455619273103997,1012248748123862586,15901637554701795508,810845963759251895,17054554661715030240,8914276447596420592,12534720881558859255,6259853183692767435,11723448180412153339,1992435967788194587,8853889598069595931,2138630220915912182,7922308633702911259,12804215716996389719,17846321780926950900,3291552675708775341,13031974219875080927,6128138139051549104,1616213631234415387,1982113493471415067,1953384308965226523,10441107949135230687,12990663214314832948,12535518408456049473,9288985906187974624,13176088969327777792,16076473347176999761,1953284253323214602,7700957209965998520,421894902397344650,1949405467301632735,800382265064676063,837016390096334363,16105394396050720795,248149923562714]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_97 : List (List Nat) := [[w444,w0,w443,w3,w14,w68],[w313,w5,w444,w0,w3,w14,w68],[w313,w5,w0,w3,w14,w68],[w313,w444,w0,w3,w14,w68],[w313,w0,w3,w14,w68],[w671,w5,w444,w3,w14,w68],[w671,w5,w0,w3,w14,w68],[w5,w444,w0,w119,w14,w68],[w489,w5,w444,w0,w14,w68],[w489,w5,w0,w14,w68],[w120,w5,w444,w0,w3,w68],[w120,w5,w0,w3,w14,w68],[w270,w5,w0,w3,w14,w68],[w5,w444,w3,w14,w323,w68],[w49,w5,w444,w0,w3,w14,w68],[w5,w444,w0,w3,w14,w68,w176],[w661,w5,w220,w0,w3,w14,w68],[w270,w5,w0,w3,w14,w68,w272],[w5,w220,w3,w14,w323,w68,w272],[w5,w220,w94,w0,w3,w14,w272],[w198,w5,w220,w0,w3,w14,w272],[w5,w220,w231,w0,w3,w14,w68],[w5,w220,w0,w3,w14,w68,w176],[w269,w5,w220,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_97 : LevelN true s14_T 6 s14_d_6_97 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 370 [12535127963916402872,12804218082876164269,18220121248241307010,9808186873588211117,3106136168126426109,12732678363013454635,1967311397845857488,17861079866745937741,13280365081995698063,12534846526714743682,16076587240109344798,16076473315274294250,16924350025842078954,16090547274562974902,1121387370688657989,10281138170321219770,13275216978342764299,9562470337580233905,1957799991249382904,9289482973170599963,16924275673972531019,7365778695555897484,12731887082444838179,12514932009501569460,17345756810590345951,12806128168586493613,17932680569901450417,12806128167895379629,2202788114125676081,16107153870798566880,16924258585890754266,5886940471659011724,13052091991451640245,8479699414606264785,7150402905289437416,14408069437348521270,17419882535241614264,16262749059235417773,795794750047121585,16924385471911299867,5620120678198874985,16074112442110439580,1948223414029119514,12948406242164732341,1953191937745542945,18247142596944571893,11286688442223744941,20288287664]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_98 : List (List Nat) := [[w5,w220,w0,w3,w14,w68,w272],[w5,w94,w0,w3,w14,w272],[w5,w231,w0,w3,w14,w68],[w5,w0,w3,w127,w14,w272],[w1002,w5,w220,w0,w3,w14,w68],[w5,w444,w0,w3,w14,w68],[w5,w220,w146,w3,w14,w68],[w5,w220,w0,w846,w14,w68],[w5,w220,w0,w847,w14,w68],[w5,w220,w0,w3,w618,w68],[w843,w270,w5,w0,w3,w14,w68],[w843,w270,w5,w0,w3,w14],[w5,w146,w0,w3,w14,w68],[w5,w146,w3,w14,w68],[w5,w0,w847,w14,w68],[w5,w0,w3,w618,w14,w68],[w982,w5,w220,w0,w3,w14,w68],[w5,w220,w276,w0,w3,w14,w68],[w270,w5,w220,w3,w14,w323,w68],[w270,w5,w220,w94,w0,w3,w14],[w198,w270,w5,w220,w0,w3,w14],[w270,w982,w5,w0,w3,w14,w68],[w982,w5,w0,w3,w14,w68],[w5,w276,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_98 : LevelN true s14_T 6 s14_d_6_98 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 392 [1018624414654434015,5765182684032858847,16288977454386991621,7733577823490334512,3259162931015853400,12803928017854341298,12799995958924086816,16077860212889951137,13267469067824628986,9347277655323642754,16076462101938364856,1945754199649268326,16262500117134368605,13185096461113733665,1950651133981734224,3499550074121909983,1275674574584945476,10501117656748464863,16078443964475730243,13329211356658374650,2428885723306373297,17859832814257904398,12534001526064766893,1967982815901048735,12766317229847011083,5887709078471458322,16292628219270399266,2162258052330298897,16293462572500978459,2175768851212607125,1346890911633514985,2753441761988401195,18361935364419114254,16093804554891510189,16098308175456840634,15829580441101515962,4242139632616798943,2429721805698495679,15053330114441415391,3041727709111455374,18157070101112862882,999708944351860141,9803557088665484075,16085597108465645155,2964885050]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_99 : List (List Nat) := [[w270,w5,w0,w3,w14,w68,w176],[w270,w5,w769,w0,w3,w14,w68],[w270,w5,w3,w14,w323,w68],[w270,w5,w94,w0,w3,w14],[w198,w270,w5,w0,w3,w14],[w270,w5,w0,w17,w3,w14,w68],[w49,w270,w5,w0,w3,w14,w68],[w270,w5,w0,w3,w127,w14],[w253,w270,w5,w0,w3,w14,w68],[w253,w270,w5,w0,w3,w14],[w413,w5,w220,w3,w14,w68],[w413,w5,w3,w14,w68],[w5,w220,w3,w14,w323,w68,w176],[w269,w5,w220,w3,w14,w323,w68],[w164,w5,w220,w0,w3,w14,w68],[w5,w94,w231,w0,w3,w14,w68],[w198,w5,w220,w94,w3,w14,w68],[w5,w220,w94,w0,w70,w14,w68],[w5,w220,w0,w70,w14,w68],[w83,w5,w220,w94,w0,w14,w68],[w83,w5,w220,w0,w14,w68],[w5,w220,w94,w0,w3,w66,w68],[w5,w220,w0,w3,w14,w66,w68],[w5,w220,w0,w3,w66,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_99 : LevelN true s14_T 6 s14_d_6_99 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 367 [13281708551509303122,13266355435000809459,1962227300061654515,17560589897906928411,12535834687829654471,6125042108461701327,5411970520478432760,14767497513520806715,6771970434655815739,9927406830319128581,16087776608340128611,1045594329422463243,1981786704727445122,18077232367817308187,855432700201137333,16071955205683278260,12835453244502292218,18022031665764061617,13013342387233771949,2282746347193556881,840590649533849371,16543986284699368953,10428660939729452529,12096578812282779972,5280832618643382179,16123095511909261083,4301146489521941771,13888523572870408987,16077136945387082690,17553587881584230170,855439840805764269,9368809192328020494,16088101277046717944,17301668238201847563,6557995278189662653,4632761420498961631,13687602267159938140,337191510825518129,6245920939331334372,16110310168320532352,9088144834534700571,607416973356247775,10469425580329969631,16087221668073703492,125529484525340699,12536492757729156063,13052748882382610249,2008362089351958704,15523340687263251962,17476463933765000159,3219505882512172205,13165524419726555963,0]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_100 : List (List Nat) := [[w120,w5,w220,w94,w0,w3,w68],[w563,w5,w220,w0,w3,w14,w68],[w5,w220,w0,w3,w14,w403,w68],[w5,w220,w0,w3,w403,w68],[w40,w5,w220,w0,w3,w14,w68],[w5,w220,w0,w3,w14,w68,w1315],[w770,w5,w220,w0,w3,w14,w68],[w5,w220,w0,w17,w14,w68,w91],[w46,w5,w220,w0,w3,w14,w68],[w5,w220,w0,w170,w14,w47,w68],[w5,w220,w0,w3,w47,w68,w176],[w253,w5,w220,w0,w3,w47,w68],[w5,w220,w0,w3,w14,w512,w68],[w498,w5,w220,w0,w3,w14,w68],[w574,w5,w220,w0,w3,w14,w68],[w5,w220,w0,w3,w14,w68,w381],[w5,w220,w0,w3,w14,w1062,w68],[w49,w222,w5,w220,w0,w14,w68],[w42,w5,w220,w0,w3,w14,w68],[w5,w220,w0,w3,w14,w68,w1063],[w5,w220,w0,w3,w288,w14,w68],[w62,w41,w5,w220,w0,w14,w68],[w41,w5,w220,w0,w3,w68,w176],[w199,w5,w220,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_100 : LevelN true s14_T 6 s14_d_6_100 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 195 [1278451057851664053,5709186724018854879,4260503851276492563,5283649111269481183,16085516334824491787,18197602689723790216,4268098677377809581,11258068582190693131,3905950220952494659,3161248478318935542,6769801804183738785,13686924367691216584,578159811370934066,11867554875072675986,5142534814502103876,4767078613570671372,9241958407858203359,7042107695297539039,7723782982080770151,7148535509559805961,3089312892338531081,17810292947055221622,53295213]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_101 : List (List Nat) := [[w5,w220,w0,w3,w273,w14,w68],[w5,w0,w3,w273,w14,w68],[w849,w5,w0,w3,w14,w68],[w5,w220,w0,w3,w14,w349,w68],[w5,w220,w0,w3,w349,w68],[w93,w5,w220,w0,w3,w68],[w5,w220,w0,w170,w14,w68,w91],[w776,w5,w220,w0,w3,w14,w68],[w5,w538,w0,w3,w14,w68],[w415,w5,w220,w0,w3,w14,w68],[w415,w5,w0,w3,w14,w68],[w5,w220,w72,w3,w14,w68],[w181,w5,w220,w0,w3,w14,w68],[w300,w5,w220,w0,w3,w14,w68],[w5,w220,w910,w0,w3,w14,w68],[w5,w910,w0,w3,w14,w68],[w5,w1316,w0,w3,w14,w68],[w5,w220,w0,w3,w14,w357,w68],[w62,w222,w5,w220,w0,w14,w68],[w992,w5,w220,w0,w3,w14,w68],[w5,w220,w0,w1317,w3,w14,w68],[w5,w220,w0,w3,w14,w612,w68],[w207,w5,w220,w0,w3,w14,w68],[w5,w220,w0,w3,w127,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_101 : LevelN true s14_T 6 s14_d_6_101 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 349 [17695831815869848287,5616751980533473981,9862718798170611672,4150729922909114004,10532757796511264246,1973181725564939231,7040130862706273067,7922313478437812494,5743688185708394840,2913258500807372277,11194505395214723039,13067345584230739443,1969642101786459633,1961629429494036763,13689169071246510137,16128162106332636018,11722290507185781547,3161292858517376497,7220426237916852927,7040396395172535054,12534878606068570847,269638402153570186,9992911795276299231,16105778636123424307,16463029382066159986,3161332444575411696,8277365610587311948,16592536932908851010,12312575728993807856,16077363251669909513,15185562075014319194,12761800865823453412,16550151613299613460,10571270703923808587,5420457731546893131,1051703235268808934,12805063372540107487,16580909241946324466,3797019947781665680,409933345735827353,472954955992264987,2009359637072159300,2359307709925792479,6034251900737829855]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_102 : List (List Nat) := [[w58,w5,w220,w0,w3,w14,w68],[w58,w220,w0,w3,w14,w68,w176],[w58,w220,w0,w3,w14,w68],[w208,w220,w0,w3,w14,w68,w176],[w911,w5,w220,w0,w3,w14,w68],[w911,w5,w0,w3,w14,w68,w176],[w911,w5,w0,w3,w14,w68],[w269,w5,w220,w0,w3,w68,w176],[w480,w5,w220,w0,w3,w14,w68],[w5,w220,w0,w500,w14,w68],[w5,w220,w0,w123,w14,w68],[w253,w269,w5,w220,w0,w3,w68],[w195,w5,w220,w0,w3,w14,w68],[w269,w5,w0,w271,w3,w14,w68],[w5,w220,w0,w271,w3,w14,w68],[w5,w0,w271,w3,w14,w68],[w269,w5,w220,w0,w182,w14,w68],[w5,w220,w0,w182,w14,w68],[w269,w5,w220,w0,w183,w14,w68],[w5,w220,w0,w183,w14,w68],[w309,w5,w0,w3,w127,w14,w68],[w309,w5,w0,w3,w14,w68,w176],[w253,w309,w5,w0,w3,w14,w68],[w269,w309,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_102 : LevelN true s14_T 6 s14_d_6_102 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 336 [17486897987663379226,9920862450163924465,13688193946564091808,9502340384199614323,17341109655976525304,12535992329310099629,17451425326923710540,17703083937700245421,4314257943843037067,17346086696289287668,16766321329574159293,4314276635557153503,6391661146246721978,13282669058473735093,12803851247622327795,9244609919817334257,13687016076839985569,7922307848882690896,12988391282748693302,12533829206960026145,10680597980592058643,3512229511080130964,13688783142681910169,11723497509889264595,16838381376036384241,17563473654918925023,10006753639934216987,3099811305994628607,7412809872715168479,13052883663334309365,17358584619805879798,1968677021855982781,17635036072494489371,6576291151709465773,4785883185059362015,11357502651629626944,17592940248801740868,13038974241496613821,8421578723923541764,10992716764885183995,11383140175876156127,16112049916313049446,11579514730378793834,12096410539759258591,18241231237117291306,18042754899478821501,16081125379304768093,13687992593951012683,1880501737525187732,5425675755010894395,930094494345]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_103 : List (List Nat) := [[w297,w309,w0,w3,w14,w68],[w175,w309,w0,w3,w14,w68],[w417,w309,w0,w3,w14,w68],[w309,w0,w3,w127,w14,w68],[w309,w0,w3,w14,w68,w176],[w253,w309,w0,w3,w14,w68],[w269,w309,w0,w3,w14,w68],[w164,w5,w94,w3,w14,w323,w68],[w164,w5,w3,w14,w323,w68],[w5,w94,w70,w14,w323,w68],[w5,w70,w14,w323,w68],[w83,w5,w94,w14,w323,w68],[w5,w94,w3,w14,w66,w323,w68],[w120,w5,w94,w3,w14,w323,w68],[w120,w5,w3,w14,w323,w68],[w421,w5,w94,w3,w14,w68],[w5,w94,w169,w14,w68],[w5,w94,w3,w127,w14,w323],[w5,w94,w3,w14,w323,w68,w176],[w253,w5,w94,w3,w14,w323,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_103 : LevelN true s14_T 6 s14_d_6_103 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 447 [5305906642619857419,16482608713555487380,17635517530353830715,10685253399625096159,430833408002481931,13689323540764143850,6620025717947841317,13686642971822841763,5666577955712393029,821271368571026427,16191860476634054138,17559732519383110801,17635518480751756733,17968200697676717023,16117903540493460925,5280847373699623771,12746225676250462987,16504298203353096416,1027025042706313392,6620022531682965771,16554663386285400240,17707577262983166779,822816886232073145,12732718167313300235,7772997056256520371,3944575393764654576,18038510915900711857,7773118099194816621,12761541780680194724,17560735272027496691,17561060928517699725,4645108916588078781,5218510038882770702,2976300892845633600,4268922132079964687,13687816113441600015,13687482001588765862,40653633849384886,16085618817039055177,17602666412050198680,651305324643964589,16076538668788399600,2573361743497392251,7772943929346748597,17544862218315021814,13686919186671695533,17416917341360047191,6547964594316101741,12683180333772026295,4262302951728816643,4253577227464186079,11309583732399905109,17429111341137182202,12096399048814770509,750938985854877196,4016634386297338654,801086012331524325,13065984515392437215,8925865122181918899,17343566106680232711,2571568266727827389,13689671692520721189,2142406]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_104 : List (List Nat) := [[w253,w5,w94,w3,w14,w323],[w109,w5,w94,w3,w14],[w5,w0,w169,w127,w14,w68],[w269,w5,w0,w169,w14,w68],[w274,w5,w0,w127,w14,w68],[w274,w5,w0,w14,w68,w176],[w253,w274,w5,w0,w14,w68],[w269,w274,w5,w0,w14,w68],[w207,w5,w0,w3,w14,w323,w68],[w615,w5,w0,w3,w14,w68],[w5,w0,w3,w127,w323,w176],[w5,w0,w3,w127,w14,w122],[w109,w5,w0,w3,w127,w14],[w58,w5,w0,w3,w14,w323,w68],[w58,w0,w3,w14,w323,w68,w176],[w58,w0,w3,w14,w323,w68],[w208,w0,w3,w14,w323,w68,w176],[w5,w231,w3,w14,w323,w68,w176],[w5,w231,w3,w14,w323,w68],[w5,w0,w3,w14,w122,w68,w176],[w5,w0,w3,w14,w122,w176],[w5,w0,w3,w14,w66,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_104 : LevelN true s14_T 6 s14_d_6_104 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 483 [795895444981669643,17343570504725695385,821834357447558845,2370333905437851824,135422465808408622,2863712879085272560,13808563252511891259,13045521288852893872,217017721331649360,13688536795151600398,3459894482056854519,266751080942055427,16114083328979634990,4264358338429165707,10727458408594357003,2994328224729165300,11784758216023444447,1039105059698632159,796639103512434357,12252999408866604555,795745498885884895,7922035982599621599,7185784602815761400,4275388811027588022,12941338973930495035,13688844858690679728,16074556391327869748,13686593061360892027,12876719181177544600,2550787927807418546,12817109646208709205,800263095496782001,3106905265442381627,816486311952059147,16120843707627363295,801107589146393739,858144588454267871,18052691242784885727,5280796365176875197,2918503942775668920,810104914608597006,2157824417605570741,17921144388908135739,16075807708803065021,3007835117270802843,13689689282900258955,11231848975067640377,10024765979184986293,13688887578781751473,10018462412272733136,12102170415909832896,12865022681730222987,13688895146506629672,16125347323816381097,16080592826524183451,3281961969422039707,7771451486363388686,11231776869896937323,774044501963378254,15253118748860634475,13687044765274278763,16093980439537527417,13686909719682085014,6771876438633864985,10766794694139443822,11942966428656870548,7750567276495617521,2898]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_105 : List (List Nat) := [[w5,w0,w3,w14,w66,w68],[w480,w5,w0,w3,w14,w323,w68],[w5,w146,w3,w14,w323,w68],[w5,w0,w3,w14,w420,w68],[w253,w5,w0,w3,w14,w122,w68],[w253,w5,w0,w3,w14,w122],[w195,w5,w0,w3,w14,w323,w68],[w5,w276,w3,w14,w323,w68],[w5,w0,w3,w14,w403,w68],[w269,w5,w0,w3,w14,w122],[w109,w269,w5,w0,w3,w14],[w422,w5,w0,w3,w14,w122,w68],[w422,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w122,w66,w68],[w175,w5,w0,w3,w14,w122],[w422,w5,w0,w3,w14,w122],[w5,w0,w3,w14,w122,w66],[w380,w5,w0,w3,w14,w122],[w109,w5,w0,w3,w14,w403],[w297,w56,w5,w581,w3,w14,w68],[w56,w5,w0,w3,w14,w68,w156],[w56,w5,w0,w3,w14,w85,w68],[w297,w98,w5,w0,w3,w14,w68],[w297,w5,w0,w3,w620,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_105 : LevelN true s14_T 6 s14_d_6_105 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 506 [12334218029052137131,5938958918673476395,701989845356208978,6385913004459210763,17403243704238951391,2570393584581789629,5467116432631314591,4686858193190383801,794129839563059380,16192283300341809328,2714508712528098224,17343563040071295499,12875987834973923693,2675334008148827632,13653752675562467765,2676839550009684144,13687936850286665909,18059637376043160650,17343556662783064765,9842910616438266557,2355580065683303179,6130941836380539778,13686901878383828796,2157623060621680631,17707577295648013179,12949348961467960891,809490894253437363,1015627114331257611,2474816934115455275,1018009393060602627,7691579338706276875,16467828468713280904,1046290121881065856,16290095069259148255,4628297119381447040,9981571421271368160,12338776000926395018,18099589038203910738,12384770048700178427,6172892523353204905,12253039681985922202,17633860455932335327,13349964888156966269,9989183633111039472,12384840417680536298,10195576259292515837,18423064899991940063,1999029071626505149,9274200902134195898,12108784180032216031,9906439184819404282,12384633472077627620,801837417714727053,4268855249112118241,5618918873057243684,13688738527380758298,8939076878850187083,3048362710057656875,3126684221835859423,9411946685725932084,7]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_106 : List (List Nat) := [[w102,w297,w5,w0,w3,w14,w68],[w297,w5,w0,w841,w3,w14,w68],[w297,w380,w5,w0,w3,w14,w68],[w297,w5,w0,w3,w14,w68,w437],[w126,w297,w5,w0,w3,w14,w68],[w297,w5,w0,w3,w14,w432,w68],[w297,w56,w39,w5,w3,w14,w68],[w297,w56,w5,w94,w3,w14,w68],[w297,w56,w766,w5,w3,w14,w68],[w98,w335,w5,w0,w3,w14,w68],[w102,w335,w5,w0,w3,w14,w68],[w380,w335,w5,w0,w3,w14,w68],[w126,w335,w5,w0,w3,w14,w68],[w56,w5,w0,w3,w14,w68,w877],[w56,w878,w5,w0,w3,w14,w68],[w56,w335,w5,w94,w3,w14,w68],[w335,w5,w0,w3,w1318,w14,w68],[w1319,w335,w5,w0,w3,w14,w68],[w335,w5,w0,w3,w14,w68,w877],[w878,w335,w5,w0,w3,w14,w68],[w878,w5,w0,w3,w14,w68],[w335,w5,w94,w0,w3,w14,w68],[w198,w335,w5,w0,w3,w14,w68],[w335,w5,w0,w3,w14,w47,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_106 : LevelN true s14_T 6 s14_d_6_106 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 216 [2048590251108281238,16080993676566420374,8916564036070048699,7201461480300526559,12117958080880819167,5354205719265005791,16072163712017612273,16090162977388232645,6507136019968816827,11586600738658106335,2159268512943688671,14036558338907889420,13687507853987747484,17345733527945862988,797501613462526845,3133938709357665778,4467473934315126962,17690335816707712297,13885073440875248445,16130325937753099090,16084055263165674423,17879484805331724491,12291716072274353021,18143841456806808543,3136396359109364925,7508547374756150315,3110729962965121038,2894830600764768488,16130976836973733679,802680920740855499,9077215196178333178,45823106834981771]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_107 : List (List Nat) := [[w49,w335,w5,w0,w3,w14,w68],[w335,w5,w0,w170,w3,w14,w68],[w335,w5,w0,w3,w14,w68,w91],[w62,w335,w5,w0,w3,w14,w68],[w222,w335,w5,w0,w3,w14,w68],[w335,w5,w0,w3,w14,w68,w176],[w269,w335,w5,w0,w3,w14,w68],[w56,w585,w5,w0,w3,w14,w68],[w56,w5,w50,w3,w14,w68],[w56,w5,w0,w3,w14,w68,w379],[w56,w5,w0,w3,w14,w1037,w68],[w98,w5,w0,w620,w14,w68],[w98,w380,w5,w0,w3,w14,w68],[w98,w5,w0,w3,w14,w432,w68],[w98,w56,w5,w94,w3,w14,w68],[w98,w56,w222,w5,w0,w14,w68],[w126,w5,w0,w3,w620,w14,w68],[w56,w1039,w5,w0,w3,w14,w68],[w56,w5,w94,w3,w620,w14,w68],[w62,w56,w5,w0,w620,w14,w68],[w56,w5,w0,w3,w424,w14,w68],[w1044,w56,w5,w0,w3,w14,w68],[w56,w589,w5,w0,w3,w14,w68],[w56,w5,w200,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_107 : LevelN true s14_T 6 s14_d_6_107 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 296 [16084612526473098677,16116614910836781275,7353079716275679707,6754830227931913183,17741609535592942394,3035620994435165053,13689737663150420933,16116800173098752637,17476741582190146507,2159366045510847357,6820384134992799020,13969959580918428339,7925373131008375186,11158758056120375610,17567906610865475769,16123623306065796541,612531974971457243,17623870584546581471,13970057037284122301,4586598509983817540,3769158790406913523,15176553813591848500,17597511937018948575,18364517418142793149,16996303788194139837,17936675585124070854,11091204091748335037,17344966539747442166,13096674338132078269,16996315674554842608,16090128829621648892,18224906139802140651,17680147744133893821,4118941316620951485,4533962688803102552,11915431655352805675,7930259187092430329,821420272309685215,8277411339107519300,6648485601766334275,17585223919060927812,282557]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_108 : List (List Nat) := [[w56,w5,w0,w3,w14,w68,w1046],[w56,w5,w0,w3,w14,w428,w68],[w102,w5,w0,w841,w14,w68],[w102,w5,w0,w3,w14,w68,w437],[w126,w102,w5,w0,w3,w14,w68],[w102,w56,w5,w94,w3,w14,w68],[w102,w56,w5,w0,w170,w14,w68],[w380,w5,w0,w841,w3,w14,w68],[w56,w961,w5,w0,w3,w14,w68],[w56,w5,w94,w841,w3,w14,w68],[w56,w5,w0,w3,w14,w68,w1320],[w56,w962,w5,w0,w3,w14,w68],[w56,w5,w0,w841,w14,w68,w91],[w5,w0,w841,w14,w47,w68],[w126,w380,w5,w0,w3,w14,w68],[w56,w582,w5,w0,w3,w14,w68],[w380,w56,w5,w276,w3,w14,w68],[w56,w5,w276,w0,w3,w14,w68],[w56,w5,w276,w3,w14,w68],[w380,w56,w5,w0,w187,w14,w68],[w56,w5,w0,w187,w14,w68],[w380,w56,w5,w0,w188,w14,w68],[w56,w5,w0,w188,w14,w68],[w380,w56,w5,w0,w3,w66,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_108 : LevelN true s14_T 6 s14_d_6_108 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 287 [6898940444392180486,18149375184851106783,10440627882177838583,7636943402860407775,10796795025968653972,17480352234091198822,10663362213750800317,13687668039434501087,13687842103705198527,16072168109960640783,8514981415265454827,817335023592928011,18301466749323295199,7497122189978405789,338722185075744578,16098884187927059960,8713303098626674683,17597358165470701364,14840421801762475917,14029287892646300432,16115440901887307683,16092125490061373878,9274333160643883788,6030514194674486495,12949323090310937403,2159488165406291330,12024586051169083276,4275119568686120440,927472193488663867,927601670398987762,5529846078301265801,14841628267492231903,16089885784438267808,4993048621041449380,17600293775698878222,8699792902095618253,4148824930057502199,11880385599007361177,8758936915984215546,11388722811457167257,6632922095514094815,507944052324363]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_109 : List (List Nat) := [[w56,w5,w0,w3,w14,w66,w68],[w56,w5,w0,w3,w66,w68],[w380,w5,w0,w3,w14,w68,w437],[w380,w5,w0,w3,w14,w437],[w380,w5,w0,w3,w14,w432],[w380,w56,w39,w5,w3,w14,w68],[w380,w56,w5,w94,w3,w14,w68],[w380,w56,w766,w5,w3,w14,w68],[w380,w582,w5,w0,w3,w14,w68],[w582,w5,w0,w3,w14,w68],[w380,w5,w276,w3,w14,w68],[w380,w5,w0,w187,w14,w68],[w380,w5,w0,w188,w14,w68],[w5,w0,w188,w14,w68],[w380,w5,w0,w3,w14,w66,w68],[w380,w5,w0,w3,w66,w68],[w380,w5,w0,w17,w3,w14,w68],[w380,w49,w5,w0,w3,w14,w68],[w380,w5,w0,w3,w127,w14],[w380,w5,w0,w3,w14,w68,w176],[w253,w380,w5,w0,w3,w14,w68],[w253,w380,w5,w0,w3,w14],[w56,w1050,w5,w0,w3,w14,w68],[w56,w5,w94,w3,w14,w68,w437]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_109 : LevelN true s14_T 6 s14_d_6_109 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 302 [12536352088943276632,17657219259083746084,6371226427434196916,2435875699798750901,17590179649604206191,16096372981237764557,17634371468908167095,13165828068475236813,829170239786578102,927543206579084511,14843034101229678774,13965082705979706352,9275176089313680607,16105638086399953678,17778327989441498652,16118609504316883661,17950467454852267532,13352186780005110477,3233452775928155638,8272538763135208948,7150637772260148168,9417792268481080118,17359301089081673775,3233319011999040205,9884521068534632072,9460800269908310107,16108136576009776351,13275351853890505516,14523529255831074916,137111513383226872,6787452535325269511,14842224860436754912,3233447979014622146,1045882341701454735,274141358162717547,3233458745199639775,4015485988181888511,16720607797623087974,4885833891491919953,4347044517678530744,5445359871085829899,9497511862491102431,2165004150783950047,16119172450094997384,1741514319529377068,16072038235393285899,16072154984475667260,4289056947961148]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_110 : List (List Nat) := [[w56,w5,w94,w3,w14,w437],[w56,w5,w146,w3,w14,w68],[w56,w5,w0,w114,w14,w68],[w56,w623,w5,w0,w14,w68],[w5,w94,w0,w3,w14,w437],[w5,w0,w114,w14,w68],[w269,w5,w0,w3,w14,w437],[w126,w56,w405,w0,w3,w14,w68],[w126,w56,w158,w0,w3,w14,w68],[w56,w158,w5,w0,w3,w14,w68],[w56,w158,w0,w3,w14,w68],[w126,w56,w5,w231,w3,w14,w68],[w56,w5,w231,w0,w3,w14,w68],[w56,w5,w231,w3,w14,w68],[w126,w56,w5,w0,w3,w403,w68],[w56,w5,w0,w3,w14,w403,w68],[w56,w5,w0,w3,w403,w68],[w126,w5,w0,w3,w14,w432,w68],[w126,w5,w0,w3,w14,w432],[w126,w56,w39,w5,w3,w14,w68],[w126,w56,w5,w94,w3,w14,w68],[w126,w56,w766,w5,w3,w14,w68],[w158,w0,w3,w14,w68],[w126,w5,w0,w3,w127,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_110 : LevelN true s14_T 6 s14_d_6_110 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 399 [14840969216735772706,16074699401957673907,17345907761215484492,797528495234827469,16071951814805691163,16071952450997856540,12533993510890915238,10426027861446972789,17343971418456013203,835817325788257309,2203470642174357993,4661420342707707910,5675062488801102606,4386240233205063435,794125430199214415,168076504335543051,16221457785054306962,3738711300665187875,2334216940525052510,2369320899044494834,10722507384308901934,1210900182412709087,5539195874883980794,9075060910000778126,945179478613679947,17921757827151905503,9560566654536119501,12663552518690126559,6692105026866297008,14577579435450813936,18138774593156046047,14840307312304555181,5539309678994710341,8488707094975668060,6249097092586298591,7740280737477520235,10794565090012766731,17350081600234034399,14840588146548140429,12731928396209976757,7335797874667867632,12533714047871361205,795810428224486196,804777993526619637,14253316396051008290,7754622137630931771,18090743147376891195,18256712352829212109,825792598787470541,13965082719938349883,836383036331381215,490314156671458527,13884998832186838522,16078425967886192114,14840324902800457052,16149365359849110227,13203110577563639313,16293462574395719160,16216099193902276792,35696819]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_111 : List (List Nat) := [[w431,w56,w5,w0,w3,w14,w68],[w56,w5,w94,w3,w14,w432,w68],[w56,w5,w94,w3,w14,w432],[w431,w5,w0,w3,w14,w432,w68],[w431,w5,w0,w3,w14,w68],[w5,w94,w0,w3,w14,w432],[w198,w5,w0,w3,w14,w432],[w49,w5,w0,w3,w14,w432,w68],[w5,w0,w3,w14,w432,w68,w176],[w5,w0,w3,w14,w432,w176],[w269,w5,w0,w3,w14,w432],[w56,w413,w5,w3,w14,w68],[w56,w36,w5,w3,w14,w68],[w56,w5,w275,w3,w14,w68],[w56,w39,w5,w3,w14,w68,w176],[w56,w39,w5,w3,w68,w176],[w253,w56,w39,w5,w3,w68],[w56,w269,w39,w5,w3,w14,w68],[w5,w94,w146,w0,w3,w14,w68],[w56,w164,w5,w0,w3,w14,w68],[w198,w56,w5,w94,w3,w14,w68],[w56,w5,w94,w0,w70,w14,w68],[w56,w5,w0,w70,w14,w68],[w56,w83,w5,w94,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_111 : LevelN true s14_T 6 s14_d_6_111 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 381 [795807609556508858,16071952845552622815,14843122059917178220,16129024074211593062,16072128183933122283,14841732279026185580,9811948357601790870,7364745898289405151,12731878642129480227,16115794783786546356,16108651150543027052,2435867616075287148,9587613074948064648,809252702200004696,6176350372626018783,16631219720365089280,7922032117109238543,16138312798770760569,16728656776318201980,1047435317215097008,16072927847465936907,12307139268163702124,17343411502728890635,4661421863716198093,12732657869235012619,837867979110182384,9077745820297482426,14842362524277123612,12733172241366048599,11046757576700886512,17413413341413086943,17418090332222162893,8479699460964722637,14839847292644333909,8997935517006553031,5814348005240675245,17777593526290085557,4358919826642282445,17333475321247344863,1957040502689700045,16264568493550799630,1948768972098293232,13046354711741664011,16123095558110780955,5246115367569932394,16937459013797328160,5773036065087237201,9377538421963546412,5246122269972204767,16110938133629820800,12745432430904473484,7223856127643874741,17603077667014839878,16490895401002440909,17601947452343365105,16089118467036567757,660230503052]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_112 : List (List Nat) := [[w56,w83,w5,w0,w14,w68],[w56,w5,w94,w0,w3,w66,w68],[w56,w120,w5,w94,w0,w3,w68],[w56,w120,w5,w0,w3,w68],[w56,w5,w94,w146,w3,w14,w68],[w5,w94,w146,w3,w14,w68],[w56,w5,w444,w94,w3,w14,w68],[w56,w161,w5,w94,w3,w14,w68],[w56,w164,w5,w94,w3,w14,w68],[w56,w164,w5,w3,w14,w68],[w56,w5,w1054,w94,w3,w14,w68],[w56,w5,w94,w3,w70,w14,w68],[w56,w5,w94,w70,w14,w68],[w56,w5,w70,w14,w68],[w56,w463,w5,w94,w3,w14,w68],[w56,w83,w5,w94,w3,w14,w68],[w56,w83,w5,w94,w14,w68],[w56,w5,w94,w3,w14,w66,w68],[w56,w5,w94,w3,w66,w68],[w56,w120,w5,w94,w3,w14,w68],[w56,w120,w5,w94,w3,w68],[w56,w120,w5,w3,w14,w68],[w56,w120,w5,w3,w68],[w56,w5,w94,w17,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_112 : LevelN true s14_T 6 s14_d_6_112 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 500 [17059063032025397651,16112049914893126367,16135111034735139761,10682902113720071367,18198165958912469727,16747568401464916173,16107350526099674800,1948719493364628364,5814637006647167003,16071952730929804571,13094742630978158220,17345205904461966832,18414338215314100685,7700962611598133709,3012327669319684279,5318172481267813872,16308941766012771551,14840136692936081584,7701007813339570009,11082787610684534263,18130611520126229727,18080208668197898701,12456949757282410294,5616290743994469872,17492947613795147547,16085395483201059949,12733555071737787564,1273000935460421104,16076578319814017903,1021284792287490740,14864094614515324639,13460690481673063922,12456770399453883615,13609872361421196797,16076669777210183168,16085676936518389676,17966755430945125564,16080610441966850765,16107631973594166172,21637583726311356,11226910495333600752,17632964370050034911,16098835917633969261,14841785054326027626,3233544735230320571,922674685356527089,14762636635812978500,5534359599965851122,4925913783269182687,4386245237801245788,14142928375729540604,7840192683517234677,17855892279411906271,16089828718463114365,6648937872034744780,14842682257978553436,17612134544239812556,994720059892952269,13609760709102656735,44155290029772274,5855971441958670,14153370158197402847,5617304709196806549,12168616783020220267,5606405241115889143,15915608305036549343,14840016754881449463,16116639226906225821,6691469152662698716,16092955545465315083,14839832323470258764,15915701077133811546,12429355446759615999,17563158644545595615,16086239878418783181,13166091952381097834,4525540299746758134,13609609044472683743,14842418372747841023,12838882083213085474,13033147988962627056,7398845589385825777,16095528560434809611,10230990740952839852,13609855868676661146,5606403042083393012,16071952261436333279,16924275661136066540,1964869944800817341,15667454573954159899,2003765366120979227,859851017031573275,13815881540862733535,17345591833037622768,14839556677976178621,3444676148659424054,16076531040809443099,17068391279767959036,14840894452256338365,14402388248106295167,12668051432518176246,18301749069333920991,13393705076787310541,244430280]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_113 : List (List Nat) := [[w56,w5,w94,w3,w14,w47,w68],[w56,w49,w5,w94,w3,w14,w68],[w56,w41,w5,w94,w3,w14,w68],[w56,w5,w94,w170,w3,w14,w68],[w56,w5,w94,w170,w3,w14],[w56,w5,w94,w3,w14,w68,w91],[w62,w56,w5,w94,w3,w14,w68],[w62,w56,w5,w94,w3,w14],[w56,w222,w5,w94,w3,w14,w68],[w56,w5,w94,w3,w127,w14,w68],[w56,w5,w94,w3,w127,w14],[w56,w5,w94,w3,w14,w68,w176],[w253,w56,w5,w94,w3,w14,w68],[w253,w56,w5,w94,w3,w14],[w56,w269,w5,w94,w3,w14,w68],[w56,w563,w5,w0,w3,w14,w68],[w56,w5,w0,w3,w618,w68],[w56,w852,w5,w3,w14,w68],[w56,w772,w5,w3,w14,w68],[w56,w5,w769,w3,w14,w68],[w56,w766,w5,w3,w14,w68,w176],[w56,w269,w766,w5,w3,w14,w68],[w56,w40,w5,w0,w3,w14,w68],[w56,w5,w0,w3,w14,w68,w1315]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_113 : LevelN true s14_T 6 s14_d_6_113 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 357 [17580891580962984160,16078094697102246109,999517986985210637,8132927041548697077,15993478586731126620,13406616974034591616,5917952896393928480,15995675231159973316,137653498330079184,12456876254505713136,14330308114238005145,16110578444514122072,15992478992717181420,18161292174464769793,16203381705257783773,11384219544886329897,1050537309157007538,17600078127318442507,5617856666447699944,5027261616455344011,999685785423629817,17505436726972129290,12805171544501434301,13653751933825982640,18345095371314557152,13676857401110637773,2152479975050811659,12735595766963106500,15994003971641308080,17357068388335034993,15992484715228272573,12734523742385912209,16139051620988092960,17346982717439210444,15992762824124997853,16130994399166193585,3241674674770382572,12228645123490295989,13813066869429181211,2071077373031084208,16275429280729486603,13582668855883598603,11028084836432474289,4945737559265579349,11626006887191670970,12024360255727186661,14407496045457850801,16099002113104747332,9160973352135685405,4806643380855477340,17346273404965826743,17275232174688357277,5]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_114 : List (List Nat) := [[w56,w770,w5,w0,w3,w14,w68],[w56,w5,w0,w17,w14,w68,w91],[w56,w46,w5,w0,w3,w14,w68],[w56,w5,w0,w170,w14,w47,w68],[w56,w5,w0,w3,w47,w68,w176],[w253,w56,w5,w0,w3,w47,w68],[w56,w5,w0,w3,w14,w512,w68],[w498,w56,w5,w0,w3,w14,w68],[w56,w574,w5,w0,w3,w14,w68],[w56,w5,w0,w3,w14,w68,w381],[w56,w5,w0,w3,w14,w1062,w68],[w56,w49,w222,w5,w0,w14,w68],[w56,w42,w5,w0,w3,w14,w68],[w56,w5,w0,w3,w14,w68,w1063],[w56,w5,w0,w3,w288,w14,w68],[w62,w56,w41,w5,w0,w14,w68],[w56,w41,w5,w0,w3,w68,w176],[w5,w0,w3,w477,w14,w68],[w190,w56,w5,w0,w3,w14,w68],[w190,w5,w0,w3,w14,w68],[w56,w199,w5,w0,w3,w14,w68],[w56,w278,w5,w3,w14,w68],[w56,w5,w0,w3,w14,w349,w68],[w56,w5,w0,w3,w349,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_114 : LevelN true s14_T 6 s14_d_6_114 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 300 [10775880221970350600,15993516125858937311,6777345255934910258,6769703948373466615,15993685113073503192,15993490662315985680,17343556317233749858,4593091629961912541,13688007219364290037,7209664165335557231,11901920864042351175,14840448564424069599,15995160656691216947,17332103618515165024,16095974404633505213,13227839194224522285,12852160269633148528,5979618674837365376,2287253963416930400,17667022427420954079,7728381529316487901,16110732523557367263,17036537615671802157,10635726462429778153,4153125868090909539,8042071996309332821,11325954665946985137,10795655394431153763,18214773493193225439,13218469100015037069,6256026742594342384,15483231611688247051,12746206252328787440,17907511899753239537,16110517785986690333,10231553689541017012,3305531466109768634,6548002677234655067,10168556784681280411,17041055595641363961,17966533323653949663,639197]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_115 : List (List Nat) := [[w56,w93,w5,w0,w3,w68],[w56,w5,w0,w170,w14,w68,w91],[w52,w56,w5,w0,w3,w14,w68],[w52,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w625,w68],[w56,w776,w5,w0,w3,w14,w68],[w56,w5,w72,w3,w14,w68],[w56,w181,w5,w0,w3,w14,w68],[w1321,w5,w0,w3,w14,w68],[w382,w56,w5,w0,w3,w14,w68],[w382,w5,w0,w3,w14,w68],[w56,w300,w5,w0,w3,w14,w68],[w56,w5,w279,w3,w14,w68],[w56,w5,w0,w3,w14,w357,w68],[w62,w56,w222,w5,w0,w14,w68],[w1322,w56,w5,w0,w3,w14,w68],[w56,w992,w5,w0,w3,w14,w68],[w56,w5,w0,w3,w14,w612,w68],[w207,w56,w5,w0,w3,w14,w68],[w56,w5,w0,w3,w127,w68,w176],[w5,w0,w3,w14,w768,w68,w176],[w56,w58,w5,w0,w3,w14,w68],[w56,w58,w0,w3,w14,w68,w176],[w56,w58,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_115 : LevelN true s14_T 6 s14_d_6_115 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 404 [9442704341610643353,10427404455507783864,16113802359965602271,10465766957333216525,15993516194577133023,4458304000109699040,17637694780311723876,15993041759070126013,13686692444211371875,17630781068078760959,4816283053237495597,13879518756489938372,2158389557607980532,16080959252921889981,6075554087317977149,6221269213204307796,15843400367023817528,17356867801164094964,4733536389671285008,5423459854716036672,5148422845069478690,4925887191784146143,16088039697759134747,4458370552537432893,10426592595992861765,10981609143347329365,4170215304845975353,4128591249256133821,5447216490371180107,13022522323665215307,15933162480907366676,12746192027383516661,2157827044328333105,16081314095418022365,6169554219511444950,17974673125732684217,17554456943719597021,17599468433011523039,12703878153636987869,6223099327563171253,5958457632793424976,12773279401809046751,17572474559135609008,9949821500936620907,17370930081015824907,17086087850495016381,18218713712564978399,2683265729116174285,5611213341483916786,6115312484333444594,171125438373814033,2473547088490695820,17892202587646487775,16074928139047770173,8998064013748072649,1359511071669931517,18392102206413614559,17629]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_116 : List (List Nat) := [[w56,w208,w0,w3,w14,w68,w176],[w56,w5,w231,w3,w14,w68,w176],[w56,w1072,w5,w3,w14,w68,w176],[w56,w269,w5,w0,w3,w68,w176],[w56,w480,w5,w0,w3,w14,w68],[w56,w5,w0,w500,w14,w68],[w56,w5,w0,w123,w14,w68],[w253,w56,w269,w5,w0,w3,w68],[w269,w131,w5,w0,w3,w14,w68],[w56,w195,w5,w0,w3,w14,w68],[w56,w269,w5,w654,w3,w14,w68],[w56,w269,w5,w276,w3,w14,w68],[w56,w269,w5,w0,w182,w14,w68],[w56,w5,w0,w182,w14,w68],[w56,w269,w5,w0,w183,w14,w68],[w56,w5,w0,w183,w14,w68],[w36,w5,w0,w3,w127,w14,w68],[w36,w5,w0,w3,w14,w68,w176],[w253,w36,w5,w0,w3,w14,w68],[w269,w36,w5,w0,w3,w14,w68],[w5,w0,w3,w127,w14,w1323],[w308,w5,w0,w275,w3,w14,w68],[w308,w5,w0,w3,w14,w68],[w5,w0,w275,w116,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_116 : LevelN true s14_T 6 s14_d_6_116 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 325 [16116124816511585778,5611236829230396044,817046325553323506,11767307501638693458,5611305150257530914,3043552686813393316,2152501604064582047,7351030226123427320,13041613015552930880,15992533082555706864,4114894853501744225,16071977575974015897,10500590749153464545,17431641807419989790,13640804086897640669,1328302174075225120,11952305050167591391,2920225154042660227,5191512229766094680,18006761252429029184,10213589690650445021,9225639532161034975,11127831269168308703,5412727579506040644,9263914143851498975,16102496282793532921,9913435675782150619,16071743953109383168,17987281112698583718,1263754329427883693,13686744785520287578,2728613012031286020,11324900900039282170,7479900301130325493,4926339493950073761,9376971749713072409,6764219577181709611,12835737664495102598,9594319835176315729,16094615746918539178,14840737410370274653,8493217823391827079,35934667236]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_117 : List (List Nat) := [[w439,w5,w0,w275,w14,w68],[w439,w5,w0,w14,w68],[w5,w0,w275,w3,w14,w68,w176],[w120,w5,w0,w275,w3,w14,w68],[w5,w0,w275,w3,w127,w14],[w253,w5,w0,w275,w3,w14,w68],[w253,w5,w0,w275,w3,w14],[w207,w39,w5,w0,w3,w14,w68],[w671,w39,w5,w3,w14,w68],[w39,w5,w0,w3,w127,w176],[w5,w0,w271,w3,w14,w68,w176],[w39,w58,w5,w0,w3,w14,w68],[w39,w58,w0,w3,w14,w68,w176],[w39,w58,w0,w3,w14,w68],[w39,w208,w0,w3,w14,w68,w176],[w39,w480,w5,w0,w3,w14,w68],[w39,w5,w146,w3,w14,w68],[w39,w195,w5,w0,w3,w14,w68],[w5,w94,w0,w67,w14,w68],[w160,w5,w94,w0,w14,w68],[w5,w94,w0,w3,w14,w163,w68],[w165,w5,w94,w0,w3,w14,w68],[w161,w5,w0,w70,w14,w68],[w83,w161,w5,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_117 : LevelN true s14_T 6 s14_d_6_117 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 380 [16106954596329014852,9532287386009207224,4205763386293477120,5268656318831675870,12091596233579552841,3196956852577050780,15994355817072423349,6378549346256939157,9811188730563140379,17962251275178457241,16563660777666234317,1953320553329779995,12804339394875721881,5571562271681142257,17716595088761625425,13045610621739932427,4289694155455978993,12835454313348143899,15996607614255816177,12731871523337264918,6259427809848385009,12713062866581617887,16073781397544939857,16115126175341081181,7917065959022391436,2736130891318868150,14839616663617217163,16108064003461013463,16080618231326175884,6764143973948587613,2369368510544523699,1033530893236821490,13278263106544202417,4615733202749261781,3335036330885111683,7917188388901067999,13904726273922842681,7917198874446454919,12720714069818970267,16124819559191382266,11303783463017549165,11624102260319617373,14841770274070126066,16106925621421902057,12415853038342737005,1049229720785996669,17891538756861184843,7917202172981524672,13551203802992736399,566875107843821043]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_118 : List (List Nat) := [[w161,w5,w0,w3,w14,w66,w68],[w120,w161,w5,w0,w3,w14,w68],[w253,w161,w5,w94,w0,w3,w14],[w5,w94,w0,w3,w14,w853,w68],[w5,w94,w0,w162,w3,w14,w68],[w164,w5,w1054,w0,w3,w14,w68],[w164,w5,w94,w0,w70,w14,w68],[w164,w5,w0,w3,w70,w14,w68],[w164,w5,w0,w70,w14,w68],[w463,w164,w5,w0,w3,w14,w68],[w164,w83,w5,w94,w0,w14,w68],[w164,w83,w5,w0,w3,w14,w68],[w164,w83,w5,w0,w14,w68],[w164,w5,w444,w0,w3,w14,w68],[w164,w5,w0,w3,w14,w66,w68],[w380,w164,w5,w0,w3,w14,w68],[w164,w120,w5,w0,w3,w14,w68],[w164,w5,w94,w0,w170,w3,w14],[w62,w164,w5,w94,w0,w3,w14],[w164,w5,w94,w0,w3,w127,w14],[w253,w164,w5,w94,w0,w3,w14],[w1075,w164,w5,w0,w3,w14,w68],[w164,w5,w0,w3,w1076,w14,w68],[w931,w164,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_118 : LevelN true s14_T 6 s14_d_6_118 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 299 [16113185292071431647,12113023619585342660,15994654881589182379,16080891909293181110,17381605353340137853,566875125340739293,17761598073898040799,5608374074040940509,9790248037465816568,10229112536439553503,18121886217992799475,869171700746705856,16076863166640500838,12501394024015197961,5618194770074798209,9070176454498443148,9070105949010919496,9070118796600530910,4237307170522045951,17858986872603143147,1084953888873479521,5408880615567409075,5422263280782848417,15995032013711116340,359047574991593303,13381055733912570895,16123163808920108991,10092335309028126950,17514493774568451039,4334958670881225520,5250620531246263793,17761597699699084767,7924841843032565725,14840442550271991582,16075684251934071386,9496558755746019469,17373611782655619355,7696074411645515997,12971690918137174181,15995195706612506388,17471958820612600264,18084448389077915869,7101577464003889629,11376087827732094795,14401934500846236513,17873061967107105050,14813]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_119 : List (List Nat) := [[w164,w5,w0,w1077,w3,w14,w68],[w82,w164,w5,w0,w3,w14,w68],[w164,w5,w0,w3,w14,w853,w68],[w5,w0,w3,w14,w853,w68],[w337,w164,w5,w0,w3,w14,w68],[w164,w5,w0,w162,w3,w14,w68],[w5,w0,w162,w3,w14,w68],[w164,w5,w0,w17,w3,w14,w68],[w164,w5,w0,w3,w14,w47,w68],[w49,w164,w5,w0,w3,w14,w68],[w41,w164,w5,w0,w3,w14,w68],[w164,w5,w0,w170,w3,w14,w68],[w164,w5,w0,w170,w3,w14],[w62,w164,w5,w0,w3,w14],[w222,w164,w5,w0,w3,w14,w68],[w164,w5,w0,w3,w127,w14,w68],[w269,w164,w5,w0,w3,w14,w68],[w198,w5,w0,w70,w14,w68],[w198,w5,w0,w3,w14,w66,w68],[w198,w120,w5,w0,w3,w14,w68],[w5,w94,w3,w14,w403,w68],[w198,w5,w94,w70,w14,w68],[w198,w5,w94,w3,w14,w66,w68],[w198,w120,w5,w94,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_119 : LevelN true s14_T 6 s14_d_6_119 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 348 [1925532909509140278,17846884731658827583,6804360413977725405,14028944527697263745,13325427796025422515,7924671292901130930,14794195918129061869,16090919402003624371,16103145993920255718,3134699651913947293,15110054728670334235,1957688484114067892,7040000446011476779,16335039750009461518,4295835540247511472,11375995793800027633,16097811057610832317,16114070641071488925,3723877869170848173,13323582166764137951,1634207867607150521,12528759823428726239,4205054379907128825,9803801731893536834,16112749149031193346,14839624353019050470,3320366449823781274,7178139051921329147,12821672164895629238,6534124906379870137,11800946149494333536,5852671784714629512,12528883175333079117,4628299297721081340,13036513799818987104,289356657471000067,16923952514589765691,5916387760232807201,12698779725232393714,16286056253731722163,450453581129982896,16072793927704394555,2682855685267689389,2676703530476158431,2284141339]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_120 : List (List Nat) := [[w198,w5,w94,w3,w127,w14],[w198,w5,w0,w3,w127,w14],[w1087,w5,w94,w0,w3,w14,w68],[w278,w5,w94,w3,w14,w68],[w83,w5,w94,w0,w14,w68],[w5,w94,w0,w3,w14,w446,w68],[w447,w5,w94,w0,w3,w14,w68],[w5,w1054,w0,w70,w14,w68],[w5,w1054,w0,w3,w14,w66,w68],[w120,w5,w1054,w0,w3,w14,w68],[w376,w5,w94,w0,w3,w14,w68],[w83,w5,w0,w70,w14,w68],[w5,w0,w3,w70,w14,w66,w68],[w120,w5,w0,w3,w70,w14,w68],[w5,w94,w0,w17,w70,w14,w68],[w49,w5,w94,w0,w70,w14,w68],[w5,w94,w0,w170,w70,w14],[w62,w5,w94,w0,w70,w14],[w5,w94,w0,w3,w95,w14,w68],[w133,w5,w94,w0,w3,w14,w68],[w253,w5,w94,w0,w3,w70,w14],[w376,w5,w94,w0,w70,w14,w68],[w5,w444,w0,w70,w14,w68],[w5,w94,w0,w70,w14,w66,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_120 : LevelN true s14_T 6 s14_d_6_120 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 426 [6127180356694180482,16222160138501488776,8657116038298600785,10530351291922374136,10051435724291222751,9286501784882448432,16179112355620217856,10395642607563562880,6619711477266082527,17715698522246563971,16092517516526013133,14841757071307852716,4629702331944601834,13681660506023640543,13681659668218519046,13681720017421197176,16090198119456568457,15993886069845135548,15996233783000823495,316947422104629451,16070638285829982980,4625251656717847485,17643940005430869215,17314936506196224989,5664964324169087965,17727861638095833567,6930157957227154653,7363497542082587491,5462297942891077104,17297003309973097951,11026727096449260765,10150533052444303104,1036954487941075000,202835641184305156,17630710703995997684,10706186630545915101,15993897999992048459,17631818900077151435,17779330898685344989,17546179994871712989,14834663769629203677,11382901395445112653,14834835036137735616,13609305133317676530,9801442483006679444,15995587270901888441,15994490489344483308,15987562657722792188,9501996541982755713,17633995858619118776,4313885140334759389,5189479163871747976,384479]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_121 : List (List Nat) := [[w5,w0,w70,w14,w66,w68],[w380,w5,w0,w70,w14,w68],[w120,w5,w94,w0,w70,w14,w68],[w120,w5,w0,w70,w14,w68],[w5,w94,w72,w70,w14,w68],[w5,w94,w70,w14,w68,w485],[w5,w94,w0,w95,w70,w14,w68],[w133,w5,w94,w0,w70,w14,w68],[w5,w94,w0,w55,w70,w14],[w5,w94,w0,w70,w127,w14],[w5,w94,w0,w70,w14,w68,w176],[w253,w5,w94,w0,w70,w14,w68],[w253,w5,w94,w0,w70,w14],[w5,w94,w0,w70,w14,w68],[w5,w0,w70,w127,w14,w68],[w5,w0,w70,w14,w68,w176],[w253,w5,w0,w70,w14,w68],[w269,w5,w0,w70,w14,w68],[w1092,w5,w94,w0,w3,w14,w68],[w5,w94,w0,w3,w14,w1055,w68],[w5,w94,w0,w3,w1056,w14,w68],[w463,w83,w5,w0,w14,w68],[w463,w5,w0,w3,w14,w66,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_121 : LevelN true s14_T 6 s14_d_6_121 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 522 [17788620112165586143,13649836219975040477,16090655547130240859,13687822314389764536,13609729424918044417,7773017294772096508,16126789883910811717,15996466880036339629,9281320688524068444,17140452645493726712,211069966968807298,5441395423664692100,16072932476347346399,16722654812955785912,17613259249610097840,9565046777853520333,6583009546848685560,16072861549249228255,7350891499611879917,958690577753820639,17719940151007569631,16107350525546009021,15995640043784765372,5442667073822908366,13037039068880166747,12528438787526331892,13609666986118078283,16085526286800519239,1060615158213398509,2296255818796752368,18293355617414218756,15843083521634566147,5755024999454727647,15994759330353049055,9857780383710412924,18225469479762968031,10222990310202371741,9892453760773257344,16466371821626711519,5268312098634391024,18293445618296675832,9532857865239132296,9808521065312257156,9425153565892295499,566043838982781003,18293443419198717407,9227310346889125708,18446145870093784031,1071590908922626285,1071646627066732434,15339238252685094389,16082035350316150257,16106769956093163501,3594010527813829580,64244318255111672,15994549744718753268,9290354770247530589,2152149130452403384,7257132678750532532,13258756654729528504,6557418001261068526,18144122974732552144,17728028548947566781,16935137551589609709,4165254116261512192,578811370137511424,18188876715102486192,17357115981152898253,5242451617202090221,15054958200722326452,17559617597554616320,3508565726996257997,7930521601150877995,14839839519448960735,7723707305721071084,5199965206206775728,63312028965264880,577588773738573300,12762884323270913503,19395366389]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_122 : List (List Nat) := [[w463,w120,w5,w0,w3,w14,w68],[w253,w463,w5,w94,w0,w3,w14],[w83,w5,w0,w3,w14,w66,w68],[w83,w120,w5,w0,w3,w14,w68],[w83,w5,w444,w0,w14,w68],[w83,w5,w94,w0,w14,w66,w68],[w83,w5,w0,w14,w66,w68],[w380,w83,w5,w0,w14,w68],[w83,w120,w5,w94,w0,w14,w68],[w83,w120,w5,w0,w14,w68],[w83,w5,w94,w0,w127,w14],[w253,w83,w5,w94,w0,w14],[w5,w0,w3,w14,w1324,w68],[w5,w0,w1325,w3,w14,w68],[w83,w5,w0,w14,w47,w68],[w41,w83,w5,w0,w14,w68],[w83,w5,w0,w14,w1324,w68],[w83,w5,w0,w1325,w14,w68],[w83,w5,w0,w127,w14,w68],[w269,w83,w5,w0,w14,w68],[w313,w5,w94,w0,w3,w14,w68],[w313,w94,w0,w3,w14,w68],[w671,w5,w94,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_122 : LevelN true s14_T 6 s14_d_6_122 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 492 [15915444271914270175,5430740751025827313,4846844200412734283,3765855589074482251,9765472911282592991,16106932674828037623,4289762061794905528,17734858049895111903,665914770961959104,15339061543441838232,9362410912351153650,2224634003258416863,2008582953778012026,2224646550488403444,17147686401280499595,17633915611353487841,9491602219044711901,16109297660288286175,4653271606517166126,5423261081479805056,17299150765839146827,5224177968087357117,9079229220282824960,7773021358095130477,7912250449354870269,17877282778572671880,2224642467188191981,16085530228151152123,16070020905832417244,6763826651694630190,5616707674333639136,16127933355654569805,8590859143416246318,1023888951312824107,16155259910632825675,10617615639645718112,3581213138851619251,235061526026781443,3755442652087546951,5423211375354999924,5419151842685777507,3738044080568067843,10389367847996574521,8650855246685484180,16178120941987311327,32349764599275648,266918005097068595,2918661866035118208,17494478529045066968,16110200449803484381,10230072680695828186,9803736006992836652,16114704068326121291,5442669066482912046,5412905319655226171,816559479394971832,9635697158873122901,16924275811242860363,3091926668]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_123 : List (List Nat) := [[w5,w94,w0,w119,w14,w68],[w489,w5,w94,w0,w14,w68],[w120,w5,w94,w0,w3,w14,w68],[w5,w444,w0,w3,w14,w66,w68],[w5,w444,w0,w3,w66,w68],[w63,w5,w94,w0,w3,w14,w68],[w63,w94,w0,w3,w14,w66,w68],[w63,w94,w0,w3,w14,w68],[w249,w94,w0,w3,w14,w66,w68],[w120,w5,w0,w3,w14,w66,w68],[w126,w5,w94,w3,w14,w66,w68],[w5,w94,w3,w14,w66,w68,w485],[w5,w94,w0,w170,w3,w14,w66],[w62,w5,w94,w0,w3,w14,w66],[w5,w94,w0,w3,w127,w14,w66],[w5,w94,w0,w3,w127,w66],[w253,w5,w94,w0,w3,w14,w66],[w5,w94,w0,w3,w14,w122,w66],[w253,w5,w94,w0,w3,w14],[w63,w5,w0,w3,w14,w66,w68],[w63,w5,w0,w3,w14,w68],[w63,w0,w3,w14,w66,w68],[w63,w0,w3,w14,w68],[w337,w5,w0,w3,w14,w66,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_123 : LevelN true s14_T 6 s14_d_6_123 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 461 [9496085590741743032,10101256769046995172,1029147736071660571,17835063972013813944,10173314352892303581,617239962701072667,5466793656954725739,18027592286215004040,15199081595690410733,9275193848689012447,17148351543757430542,4288773607435198211,13295539653029261544,13452546226591413172,10223078026130838193,15993910513884854966,15992807628453371757,4386228882687057789,17779647128520617456,17815922796211289823,4530476424419574765,17148369136392207033,12528745736432443331,18148931307148402174,17734857650731539935,16132718469415121389,13309331930090435243,9348900985332932088,18004511463862922207,855119050262183373,5683266675000926091,11375517360208473585,15077170929219542751,17411565829489610233,18002082738195679693,5318171376788155853,16122286269621204283,17430036607648265038,16097252605975055837,11237587145950451534,162671504647911531,355208384045731551,14841869717245582833,16078397465744647214,4254644269109604589,16107773737477856479,18180714522977631054,5442665580532294637,16771948122627763679,3813972433261867186,17694166707479047672,13627574914854781933,16078058326548729328,9863426290841790270,2487199615308062475,1740924801369926433,12682330822210875937,17345851318325653680,15955684705691462989,5683398204005539755,6132422573195705855,11685200057869755953,12046560249599689183,16117053734128902059,639418767674882774,5616864907078007472,17145972042338590573,2080576982241697557,17921053131420331508,16102037685142509037,17145270713680001118,6836382793084100501,11150349366099045884,18185218248317909983,17922285131319207405,16079801140775945965,17374311696233788270,7989217436278025951,5809073348969688567,16109866217913311115,13050551087775923227,17923954742607498744,16124837179999364845,17149547813981257070,6620053880170274567,3079885446439103994,16099028766679268831,402754716724542934]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_124 : List (List Nat) := [[w249,w0,w3,w14,w66,w68],[w5,w231,w0,w3,w14,w66,w68],[w126,w5,w0,w3,w14,w66,w68],[w5,w94,w0,w3,w14,w66,w68],[w5,w0,w17,w3,w14,w66,w68],[w5,w0,w3,w14,w66,w47,w68],[w49,w5,w0,w3,w14,w66,w68],[w41,w5,w0,w3,w14,w66,w68],[w5,w0,w496,w3,w14,w66,w68],[w5,w0,w3,w14,w66,w100,w68],[w499,w5,w0,w3,w14,w66,w68],[w1095,w5,w0,w3,w14,w66,w68],[w5,w0,w170,w3,w14,w66,w68],[w5,w0,w3,w14,w66,w68,w91],[w62,w5,w0,w3,w14,w66,w68],[w222,w5,w0,w3,w14,w66,w68],[w5,w0,w3,w127,w14,w66,w68],[w5,w0,w3,w127,w14,w66],[w5,w0,w3,w127,w66,w68],[w5,w0,w3,w127,w66],[w253,w5,w0,w3,w14,w66,w68],[w253,w5,w0,w3,w14,w66],[w269,w5,w0,w3,w14,w66,w68],[w269,w5,w0,w3,w66,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_124 : LevelN true s14_T 6 s14_d_6_124 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 362 [12370246826071117483,13232034621631044575,6335985494525762421,17905994874658127583,9142055050529445869,16116111411816299032,17468180709088082814,4312176829221554157,13726654048271986869,15994232669034831654,2702817743385364539,7259660622390521567,12722351718602326195,17406095090404079158,17146205296425904365,5012189053692337992,4662184212071333087,16097711008314121951,13141186609038702478,17778679570306231797,7729104041572464877,17747482088836337375,17146179455688587501,6594938859930181576,12819195022855958006,5203589797069446646,13129886315206110943,10838281453304344052,7138344906753526603,9466874202415981643,10078884227243830772,17343536845805879487,10803555728273381869,16089966338138013407,4386270664024176014,16115548472213442185,9816595894561113726,17907636722908313659,2356219049742457325,17770886418179956216,16107017274192017197,17147911739118842499,17148404322123249833,9142247792431783865,12733940363331411447,857915872247734144,17146532605081203896,16134688813579455448,17343044723131465630,16071973088024599277,16191477358314697390,7922031215896018419,795879215372099375,9425460896108317474,17344813910891736799,16105578905016023021,13164620842552690350,17148967268130879618,2499180207396485271]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_125 : List (List Nat) := [[w582,w5,w94,w0,w3,w14,w68],[w5,w276,w94,w3,w14,w68],[w5,w94,w0,w187,w14,w68],[w5,w94,w0,w188,w14,w68],[w380,w120,w5,w0,w3,w14,w68],[w380,w120,w5,w0,w3,w68],[w253,w380,w5,w94,w0,w3,w14],[w166,w5,w94,w0,w3,w14,w68],[w120,w5,w94,w146,w3,w14,w68],[w120,w5,w94,w3,w14,w68,w485],[w120,w5,w94,w0,w170,w3,w14],[w62,w120,w5,w94,w0,w3,w14],[w120,w5,w94,w0,w3,w127],[w120,w166,w5,w0,w3,w14,w68],[w166,w5,w0,w3,w14,w68],[w120,w5,w146,w3,w14,w68],[w120,w5,w0,w3,w1058,w14,w68],[w120,w5,w1059,w0,w3,w14,w68],[w120,w5,w0,w3,w14,w68,w176],[w120,w5,w0,w3,w14,w47,w68],[w49,w120,w5,w0,w3,w14,w68],[w120,w5,w0,w170,w3,w14,w68],[w120,w5,w0,w3,w14,w68,w91],[w62,w120,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_125 : LevelN true s14_T 6 s14_d_6_125 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 314 [17649007768147333816,17904884914430407149,5959735015024134365,3233336615458971656,17706054689684663944,6981856818167847133,12600942207739052046,9287693789418171977,16179085857646096095,10100693818824590384,1012429829588102879,12601057386162030862,17559738480781356537,3741924693419500237,16085484045168471544,5683343780476140974,17147647857955566522,14839412309626843306,15995055394279510514,17068381926050357176,18009295816497942004,8551770194955674349,16072201348819318027,12700349978706309566,811350305892065152,11429560482426470436,12731847530816007391,12819508999781057152,6322475197407985844,12969486336620019423,3110724442567020977,17787774985773918747,16113543005652080573,800316844112196860,6764162609311757776,1948681068146979260,13102198293448317663,14839839087121003361,17068534199636796015,17068623543684596157,13386154863300379835,7593958200935986737,1948845456368656278,7143189170049498847,1272958452]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_126 : List (List Nat) := [[w222,w120,w5,w0,w3,w14,w68],[w120,w5,w0,w3,w127,w68],[w269,w120,w5,w0,w3,w14,w68],[w269,w120,w5,w0,w3,w68],[w493,w5,w94,w3,w14,w68],[w493,w5,w3,w14,w68],[w5,w94,w494,w14,w68],[w131,w5,w94,w3,w14,w68],[w40,w5,w94,w0,w3,w14,w68],[w5,w94,w0,w3,w282,w14,w68],[w5,w0,w3,w282,w14,w68],[w286,w5,w0,w3,w14,w68],[w171,w5,w94,w3,w14,w68],[w5,w94,w0,w17,w14,w47,w68],[w46,w5,w94,w0,w3,w14,w68],[w5,w916,w0,w3,w14,w68],[w690,w5,w0,w3,w14,w68],[w5,w200,w94,w3,w14,w68],[w5,w94,w0,w170,w14,w47],[w253,w5,w94,w0,w3,w14,w47],[w5,w94,w0,w3,w14,w512]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_126 : LevelN true s14_T 6 s14_d_6_126 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 460 [1016669808732800517,10082988378547561138,17906515316246580104,2498352075212001197,17923180793856581435,13753776789257767917,4252436950718054949,16071097336659988191,17147548962259862013,13753744780433577227,4322309898525138701,2440984128894403045,8481500056248670,13136682607817457119,16285612191717780979,2688658112398421493,17820425983788785170,11375943185828490221,10393376421123162747,17463061942282018288,5616757972012829933,10511609878994673533,72002589736371488,2084592696995733347,5981718835071718112,3459554921671262219,579108837528702568,2522158592742521102,9191726032049156611,9182268808444616159,414450866239363039,1980350181830236976,16096741301412367876,674675679897273294,5437166951251965368,10229974300420651126,12914128560196896956,3164304253176974913,3910869724259568427,13026430979199742747,16069087497158430196,16071902263291626446,7089349472941722994,17633391626250376261,12989734683562150125,13316826662545714676,7205931949693263348,1215396069975475214,16089403875245612868,15992490007067626190,9416428139850948384,1796364944435629791,4985728827546555992,2629720]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_127 : List (List Nat) := [[w498,w5,w94,w0,w3,w14],[w574,w5,w94,w0,w3,w14,w68],[w5,w94,w0,w528,w3,w14,w68],[w5,w0,w528,w3,w14,w68],[w5,w1036,w0,w3,w14,w68],[w5,w94,w0,w3,w14,w381],[w5,w94,w0,w3,w14,w1062],[w49,w41,w5,w94,w0,w14,w68],[w49,w5,w94,w0,w3,w127,w14],[w42,w5,w94,w0,w3,w14,w68],[w5,w0,w529,w3,w14,w68],[w5,w918,w0,w3,w14,w68],[w5,w43,w94,w3,w14,w68],[w5,w94,w0,w3,w14,w1063],[w5,w94,w0,w3,w288,w14],[w62,w41,w5,w94,w0,w14],[w199,w5,w94,w0,w3,w14,w68],[w5,w94,w0,w3,w14,w349,w68],[w93,w5,w94,w0,w3,w14,w68],[w5,w94,w0,w170,w14,w91],[w199,w5,w94,w0,w3,w14],[w93,w5,w94,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_127 : LevelN true s14_T 6 s14_d_6_127 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 515 [1261571817660891666,5415840167202398784,17835384881920663616,16100543664603220701,369432462154059223,5394734825693222180,7924599076164595755,17946291462103761551,9439798242942603485,16207590775443495782,7507503601659358081,17946291578406645774,3522410912910716349,14840362286400982495,5935988370400356659,2892034443162092837,9551817259149559927,24503576818955573,4525800265776005125,17147844666042740208,400502933568815149,15994297160537430912,5421751159085823610,18198470717680246571,12746114272975934034,5422860476854195078,17882472429779421963,12746173096848264589,13307537987358442374,2602612356514942452,12818400243440575554,1945808205368922288,5919278976018162715,6768339159040403744,295976871064396800,999594076884310495,17625121772943189001,5421751158656249069,769516624570257636,9332624629275942720,11261395576710771416,2651157786047410358,15285985478994671286,7921252099481962557,299771839148787849,3245370355981612046,567135940332412674,691444039159208608,11082759452064872880,14906898127776226057,16541922336461228953,7922025297397620912,16071526943708610751,8408012906600217,36875]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_128 : List (List Nat) := [[w5,w94,w0,w3,w513,w14,w68],[w181,w5,w94,w0,w3,w14,w68],[w300,w5,w94,w0,w3,w14],[w5,w94,w0,w3,w578,w14],[w207,w5,w94,w0,w3,w14,w68],[w5,w94,w0,w3,w127,w14,w176],[w253,w5,w94,w0,w3,w127],[w207,w5,w94,w0,w3,w127,w14],[w207,w5,w94,w0,w3,w14],[w5,w94,w3,w127,w14,w1112],[w671,w5,w94,w3,w127,w14],[w58,w94,w0,w3,w14,w68],[w1091,w5,w94,w0,w3,w14,w68],[w1091,w5,w0,w3,w14,w68],[w5,w94,w0,w302,w3,w14,w68],[w5,w0,w302,w3,w14,w68],[w5,w94,w0,w500,w14,w68],[w5,w94,w0,w123,w14,w68],[w253,w269,w5,w94,w0,w3,w14],[w480,w5,w94,w0,w3,w14],[w253,w5,w94,w0,w302,w3,w14],[w253,w5,w0,w302,w3,w14],[w5,w94,w0,w302,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_128 : LevelN true s14_T 6 s14_d_6_128 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 471 [16091852464417445894,6632077708335680973,558129664077359140,12682512120905457375,12835730963233550608,16059567036312387732,10736593929552310825,2930297589562316043,17147190459520376600,16073782399172796258,16098971252443708126,17882631795362611083,9802122047577574893,17599187359691237376,9362400874994833901,15992879359388375720,1228087741398059976,18180714155575213535,16087928770188478957,13689511163507635134,6381001298612707207,18297545502348742277,12682841203277529264,13035930727748406144,12672548870029380484,16140529368909802992,2933742073671447707,12745822317057924864,17448393162194022920,2689248396783435741,1522876746556662542,936149755492347905,16225082636184338981,15994164662750040608,1036090556660476753,13046406313514062640,63664000333700896,5407395924922076772,4675406969073312795,16082953650515872544,17416316996397501949,10377016707601341165,2355420027939134943,17146254772230090226,3381632325176199966,17375497513782537712,16779832872039471325,17595247015496917259,14392923910907575021,17212545492600757727,2454459456837053940,17145398266410766047,2080345316466799214,571639441244823073,16138893298245765899,7925162027169741038,13055617564878693087,15994164662802010288,6416203263354204305,5]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_129 : List (List Nat) := [[w253,w5,w94,w523,w3,w14],[w253,w5,w94,w146,w3,w14],[w253,w5,w94,w0,w500,w14],[w253,w5,w94,w0,w123,w14],[w5,w94,w0,w123,w14],[w5,w94,w0,w3,w127,w14],[w195,w5,w94,w0,w3,w14,w68],[w5,w94,w0,w182,w14,w68],[w5,w94,w0,w183,w14,w68],[w5,w0,w494,w127,w14,w68],[w269,w5,w0,w494,w14,w68],[w1250,w5,w0,w127,w14,w68],[w269,w1250,w5,w0,w14,w68],[w1326,w5,w0,w3,w14,w68],[w5,w0,w3,w628,w14,w68],[w269,w5,w0,w3,w1251,w14,w68],[w1327,w5,w0,w3,w1251,w14,w68],[w1327,w5,w0,w3,w14,w68],[w1267,w131,w5,w0,w3,w14,w68],[w1328,w5,w0,w3,w14,w68],[w563,w5,w0,w3,w14,w47,w68],[w41,w563,w5,w0,w3,w14,w68],[w563,w5,w0,w170,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_129 : LevelN true s14_T 6 s14_d_6_129 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 502 [2468010027088220690,12686901774495298192,17212512725120319664,16069092306676805107,148301175157631982,17145786569991392011,2382600534661284430,12731676905446632946,2995498410030735648,2382599927741935794,12731676905447681522,2202552541600275952,17788968753737435536,1071733626710748668,16928466189058543766,11663744592999153675,6365981156357769481,9583809582467168344,2921332172286266200,17147507119762569240,10137003920577191786,10705309493999930872,17502285498243804664,3381631635312390621,4630560271498076024,12388831219389313792,40779519903731209,1018012575988965640,2166427005172712195,2535531004148012347,2355631348697342130,13045609470523475470,12817350856614284832,802268920875456099,797896557513978386,1320999814764574805,4260734081746148897,4279372935705376133,16288153318708290134,1950535082368442432,3110671666159919387,1237098027772092949,5959219132672052747,3594166147964080821,17212508113103905718,13562092352437625789,17294168942662653986,1003985105062059341]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_130 : List (List Nat) := [[w5,w0,w3,w14,w1329,w68],[w1330,w5,w0,w3,w14,w68],[w5,w0,w1331,w14,w47,w68],[w198,w370,w5,w0,w14,w68],[w172,w5,w0,w3,w14,w403,w68],[w172,w5,w0,w3,w14,w68],[w766,w5,w3,w14,w403,w68],[w5,w0,w3,w14,w403,w47,w68],[w41,w5,w0,w3,w14,w403,w68],[w5,w0,w197,w14,w403,w68],[w5,w0,w197,w14,w68],[w370,w5,w0,w3,w14,w403,w68],[w370,w5,w0,w14,w403,w68],[w5,w0,w3,w127,w14,w403],[w253,w5,w0,w3,w14,w403],[w1019,w5,w0,w3,w618,w14,w68],[w1019,w5,w0,w3,w14,w68],[w5,w0,w3,w618,w14,w1332,w68],[w5,w0,w3,w618,w14,w47,w68],[w5,w0,w3,w14,w626,w68],[w198,w46,w5,w0,w3,w14,w68],[w198,w5,w0,w170,w14,w47],[w198,w5,w0,w3,w127,w14,w47],[w198,w5,w0,w3,w14,w512]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_130 : LevelN true s14_T 6 s14_d_6_130 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 391 [6438185025492019095,13214166258810938112,3329956398419767986,8287522386634826278,4835511419831088948,433579367510116831,1009844508978032731,3099514761247411140,17146245781236085259,6128576319387000814,1306372792668021564,16073909392722969055,2514048600247238171,7161661420385460257,13322174390409080886,12745252313651670515,12683890332006060259,16365684757288914435,137709647551274609,17518446210976179006,12949467336242077213,4878539943947662261,12686620291363781435,13466289806388167603,12950116169446977712,17441084701428489763,135302706748141549,12759175697444822798,12876414084732812561,18077186879871131938,16070588808027037176,12876915994038848481,3617062727590368259,14910845774701159766,16073021476367626811,350750746737905134,16086869981853449951,16719449682740734,6156400846607097332,482]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_131 : List (List Nat) := [[w627,w5,w0,w3,w14,w68],[w198,w42,w5,w0,w3,w14,w68],[w198,w5,w0,w3,w288,w14],[w198,w62,w41,w5,w0,w14],[w198,w199,w5,w0,w3,w14],[w198,w93,w5,w0,w3,w14],[w198,w5,w0,w3,w578,w14],[w198,w5,w0,w3,w628,w14],[w5,w0,w3,w127,w628,w14],[w198,w207,w5,w0,w3,w127,w14],[w198,w207,w5,w0,w3,w14],[w198,w5,w0,w3,w127,w14,w1173],[w198,w5,w0,w123,w14],[w198,w5,w0,w182,w14,w68],[w772,w5,w0,w3,w127,w14,w68],[w269,w772,w5,w0,w3,w14,w68],[w604,w5,w0,w3,w14,w68],[w1269,w5,w0,w3,w14,w768,w68],[w5,w0,w3,w127,w768,w68],[w269,w5,w0,w3,w14,w768,w68],[w269,w5,w0,w3,w768,w68],[w380,w5,w0,w3,w14,w768,w68],[w884,w5,w769,w0,w3,w14,w68],[w884,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_131 : LevelN true s14_T 6 s14_d_6_131 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 393 [312230183953759967,16097367216444826723,12745257331386437601,847304994459070976,2157699487028494395,4779797566440322063,291538670912930818,13836267260380966388,12732280130120114251,9075035381780314384,2164294102733000720,153134642382167819,10385439213568859632,5843721959329804302,12829387211189394949,2158723619832012304,9286628035464465215,13474452466655443771,12763181493153304752,3310340207101891856,4476579179217678772,279537645428235817,289268706742233374,4272719793565140070,12326255438931706080,17432777206868604184,829388970880520173,9418525126182983082,13449652699919198242,4924105572957073586,6435642627645276344,16537235284346058882,1045597222614222976,5764289904607811807,1991077374589413049,2377321228805463546,3110671666159921691,18045780747305362053,11203037]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_132 : List (List Nat) := [[w5,w769,w0,w855,w14,w68],[w856,w5,w769,w0,w14,w68],[w856,w5,w0,w14,w68],[w5,w769,w0,w3,w14,w68,w176],[w5,w769,w0,w3,w127,w68],[w269,w5,w769,w0,w3,w14,w68],[w269,w5,w769,w0,w3,w68],[w207,w766,w5,w0,w3,w14,w68],[w671,w766,w5,w3,w14,w68],[w766,w5,w0,w3,w127,w176],[w766,w58,w0,w3,w14,w68],[w766,w5,w146,w3,w14,w68],[w766,w195,w5,w0,w3,w14,w68],[w766,w5,w276,w3,w14,w68],[w40,w5,w0,w14,w47,w68],[w40,w5,w0,w14,w68,w91],[w40,w5,w0,w3,w127,w14,w68],[w269,w40,w5,w0,w3,w14,w68],[w49,w5,w303,w14,w68],[w5,w17,w303,w14,w47,w68],[w5,w303,w14,w47,w68],[w5,w303,w14,w68,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_132 : LevelN true s14_T 6 s14_d_6_132 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 405 [9075230098161883931,12989306410854704176,1958575130455161281,8219033524507133003,5267819623440965403,10672287567840281012,4940466259679375801,6775952150504685177,9807575591961235423,13052190734821953503,13295823160407851553,9236283855844616518,9287694939051851256,5405126541595696926,1755013304555868127,797734516717190879,9821154441202389000,16059590977602553883,2166937481176555804,16107991435813445666,3305513483917374479,1954001632858351793,13064943696009169675,17145746200420097568,17147562224983728079,10228212414641584351,14656477024586170477,1143633366023369911,8072249621839297719,1143665847755993312,4183807830225051400,8159602301736522083,4376671865407528747,5264198011171991088,16181514039527204756,16212382738654918453,12818370658461549315,18266021627202887537,121847071146657536,5616802502867484144,136337274504607725,16122335174452325892,929823]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_133 : List (List Nat) := [[w62,w5,w303,w14,w68],[w5,w3,w303,w127,w14,w68],[w269,w5,w3,w303,w14,w68],[w269,w171,w5,w0,w3,w14,w68],[w171,w5,w17,w14,w47,w68],[w622,w171,w5,w3,w14,w68],[w286,w171,w5,w3,w14,w68],[w171,w5,w3,w127,w14,w68],[w269,w171,w5,w3,w14,w68],[w713,w0,w3,w14,w68],[w1161,w5,w3,w14,w68],[w93,w5,w0,w3,w14,w68],[w5,w0,w1333,w14,w47,w68],[w5,w1049,w0,w3,w14,w68],[w5,w0,w3,w127,w14,w1315],[w5,w1334,w3,w14,w68],[w5,w0,w123,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_133 : LevelN true s14_T 6 s14_d_6_133 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 409 [10389295403348760291,330049065844635972,794641233910390281,1949497544932596483,1954001147510083765,18079489273591611,265742065824250675,1946593944116523952,8907544055736729824,8329762942000029508,14358943219696451,13569322536860323479,8761506642711707121,16072077999525982697,16102354926747219428,3675038490193508383,16181916945073303028,7948282756050050960,49786086187079647,11672757504562498452,1949499002273526199,2296635130261909984,16085767013709602299,17301422612523257119,12699726507763825997,2162263412986940929,17524034534668210659,16797864635144593917,2193784211526721073,10892847891821244896,8512474974493817173,3459612450742200631,1050240539841917811,3676047793898855216,17513972152352813312,6090753677216580349,12826866348027020595,2457595624647942432,2175768851212607128,3596438925505077737,10529013383488069918,8092791266]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_134 : List (List Nat) := [[w5,w0,w3,w578,w14,w68],[w5,w0,w183,w14,w68],[w770,w5,w0,w14,w47,w68],[w770,w5,w0,w3,w127,w14],[w5,w200,w0,w17,w14,w68],[w629,w5,w0,w17,w14,w68],[w629,w5,w0,w14,w68],[w269,w5,w0,w17,w14,w47,w68],[w5,w72,w0,w17,w14,w68],[w5,w72,w17,w14,w68],[w73,w5,w0,w14,w68],[w181,w5,w0,w17,w14,w68],[w5,w0,w17,w14,w357,w68],[w207,w5,w0,w17,w3,w14,w68],[w195,w5,w0,w17,w3,w14,w68],[w5,w276,w0,w17,w3,w14,w68],[w269,w5,w0,w3,w283,w14,w68],[w5,w0,w3,w283,w14,w68],[w269,w5,w0,w17,w182,w14,w68],[w621,w46,w5,w0,w3,w14,w68],[w1335,w5,w0,w3,w14,w68],[w879,w46,w5,w0,w3,w14,w68],[w1336,w46,w5,w0,w3,w14,w68],[w1129,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_134 : LevelN true s14_T 6 s14_d_6_134 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 450 [7161613296174043825,8206436553621643747,2162265612009631774,339568774336087523,3696068801055109918,3108343595841925147,3508342583904968760,18300740607791968312,1026824239344543344,16111174998536795209,4843466369144557871,7365109284220239347,4827286449707483907,17430728250648506335,6853907092416262909,16708207316799960900,418517284384632836,17539771431213079360,5112112282593128701,16108898644964346292,2512432449058136343,17582824741754912819,3449476278179345117,16071394196204401738,18088672287825719780,12015023555216089469,343115749050413536,3459298889323046430,16081877043788062195,518333953541634788,16160091799806533406,3688005197237509621,15023432096307805680,8295074573051748100,5420525465714505991,229753055848103411,13479237500448487008,3449504563778944497,1143658307064295730,13978596136643616253,18299170050793141171,12700114837559090257,9076130796221300210,1440582058956546016,14268364344457821685,13842766964879396361,13003657742289973305,3127234569664408421,3252825445446162731,3110691784792705115,16336823488851170694,17895913498793738368,9213]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_135 : List (List Nat) := [[w46,w5,w0,w3,w127,w14,w68],[w46,w5,w0,w3,w14,w68,w176],[w253,w46,w5,w0,w3,w14,w68],[w269,w46,w5,w0,w3,w14,w68],[w5,w200,w0,w170,w14,w68],[w5,w200,w0,w3,w127,w14,w68],[w5,w200,w0,w3,w14,w68,w176],[w253,w5,w200,w0,w3,w14,w68],[w269,w5,w200,w0,w3,w14,w68],[w199,w5,w0,w14,w47,w68],[w5,w0,w170,w14,w349,w47,w68],[w93,w5,w0,w170,w14,w47,w68],[w93,w5,w0,w14,w47,w68],[w287,w5,w0,w170,w14,w68],[w287,w5,w0,w14,w68],[w207,w5,w0,w3,w14,w47,w68],[w671,w5,w0,w3,w14,w47,w68],[w5,w0,w3,w127,w14,w47,w176],[w58,w5,w0,w3,w14,w47,w68],[w58,w0,w3,w14,w47,w68],[w5,w231,w0,w3,w14,w47,w68],[w5,w0,w1337,w14,w47,w68],[w5,w0,w3,w14,w512,w176],[w5,w0,w3,w14,w349,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_135 : LevelN true s14_T 6 s14_d_6_135 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 371 [16074261724041228289,16134248974908860135,18298889615232071655,8535444944888657747,1158542611544268577,16110773297838778187,5073824909889501247,13687645724466170126,6969677201691423823,10716667016472723894,3646169883615690230,4602489868876250612,10155038513494482764,12989283721122910275,16102513943723322737,3279744192220419351,1945611457412058847,1963358190342914015,16076555643460276191,338248478128977431,3491265211618716048,4602465788244300692,5755401823628162671,16587685363845477442,17851791697347812849,16069017734271693181,4984885842160876248,12997368664843804491,16089960875521519620,4602409465939366719,100898004417839289,4971395147624341388,630939445970832386,14573612534917770207,2164191328714930376,10619525315019272332,8430165361598335334,16112813393894733618,16126913018028519215,18300464906870061079,526884874212995140,13198659010846794342,3906325350087299186,102916099]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_136 : List (List Nat) := [[w480,w5,w0,w3,w14,w47,w68],[w5,w146,w0,w3,w14,w47,w68],[w5,w146,w3,w14,w47,w68],[w5,w0,w123,w14,w47,w68],[w5,w0,w3,w14,w778,w68],[w253,w269,w5,w0,w3,w14,w47],[w195,w5,w0,w3,w14,w47,w68],[w5,w276,w0,w3,w14,w47,w68],[w5,w0,w183,w14,w47,w68],[w5,w0,w3,w14,w357,w68],[w269,w5,w0,w3,w14,w512],[w498,w269,w5,w0,w3,w14],[w1107,w5,w0,w3,w14,w512,w68],[w1107,w5,w0,w3,w14,w68],[w631,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w512,w349,w68],[w5,w1047,w0,w3,w14,w68],[w574,w5,w0,w3,w127,w14,w68],[w269,w574,w5,w0,w3,w14,w68],[w41,w5,w50,w0,w14,w68],[w222,w5,w50,w0,w14,w68],[w5,w50,w0,w3,w127,w14,w68],[w269,w5,w50,w0,w3,w14,w68],[w5,w386,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_136 : LevelN true s14_T 6 s14_d_6_136 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 434 [7205180385112612707,17296931325554324321,5617624857438835709,1572165279572025310,16144099593565368331,2194099792271573424,12905924757799780721,16131049586574964321,17488954957682835172,17709277367172310269,223773417931126013,18298233459054437219,14194769124917458628,7581279251613507939,3748093569716403094,3593928591881429481,3861154511128177425,3684871810318551822,9491570401938399458,5755468806346508390,1261256463861426319,153138213183020875,16081932480813204657,8229874246452861937,18216743319624660519,16137802607709089773,2550783979195382769,17560888574618198681,1346963489285520781,9453168056036573227,13687565443813153689,13425194691213664879,2836688809580552050,6908322713151484103,18299307555511638338,4613483973742365493,3676067654086296587,2478725619768161503,5022918710998711796,12755113995245215711,17519580962735860498,3826727637827868157,12534045896275431507,18298158451705903402,925797]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_137 : List (List Nat) := [[w5,w386,w3,w14,w68],[w41,w5,w0,w14,w68,w381],[w269,w5,w0,w3,w14,w381],[w1338,w0,w3,w14,w68],[w101,w41,w5,w0,w14,w68],[w269,w5,w0,w3,w14,w1062],[w49,w629,w5,w0,w14,w68],[w49,w42,w5,w0,w14,w68],[w49,w5,w0,w288,w14,w68],[w49,w269,w41,w5,w0,w14,w68],[w49,w93,w5,w0,w14,w68],[w5,w0,w3,w127,w14,w778,w68],[w207,w49,w5,w0,w3,w14,w68],[w671,w49,w5,w0,w3,w14,w68],[w49,w269,w5,w0,w3,w127,w14],[w269,w181,w5,w0,w3,w14,w68],[w49,w195,w5,w0,w3,w14,w68],[w49,w5,w276,w0,w3,w14,w68],[w49,w269,w5,w0,w182,w14,w68],[w1202,w42,w5,w0,w3,w14,w68],[w1043,w5,w0,w3,w14,w68],[w239,w42,w5,w0,w3,w14,w68],[w1339,w42,w5,w0,w3,w14,w68],[w240,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_137 : LevelN true s14_T 6 s14_d_6_137 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 380 [8483698594677217,18300482497437720543,135871041206476693,13599883651400589102,60233380981126041,16100576187348021469,891676469713895646,14839663371680210702,3675341775292063539,6475931142363012898,16800716849828340233,2202791411317808689,3449647577654243810,3718133823401692735,218481449291015936,3918167412225258272,5147667384335873847,7360568394296335972,13726394916492699580,536618707685961695,16572670965113380831,9074767954565948928,1720373193462505406,3471692521087598076,18300711196527015523,12939952227349627125,1051439206465237761,17380170507011338720,17392865576714216701,6579722819980222247,14194766258034903862,8516647415439296054,4253366123387790815,4923421135135072310,13142264967211431515,812257766279949202,9635278585065239643,13067302838518621368,16336810614907634355,13094316071961788544,149769770350003]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_138 : List (List Nat) := [[w62,w42,w5,w0,w14,w68],[w42,w5,w0,w3,w127,w14,w68],[w42,w5,w0,w3,w14,w68,w176],[w253,w42,w5,w0,w3,w14,w68],[w269,w42,w5,w0,w3,w14,w68],[w5,w43,w0,w3,w14,w68,w176],[w269,w5,w43,w0,w3,w14,w68],[w5,w1045,w0,w3,w14,w68],[w5,w0,w3,w127,w14,w1063],[w194,w5,w0,w3,w288,w14,w68],[w194,w5,w0,w3,w14,w68],[w633,w5,w0,w3,w14,w68],[w62,w5,w0,w288,w14,w68],[w93,w5,w0,w3,w288,w14,w68],[w5,w0,w3,w288,w127,w14],[w253,w5,w0,w3,w288,w14],[w62,w287,w5,w0,w14,w68],[w41,w5,w279,w0,w14,w68],[w41,w5,w0,w14,w357,w68],[w207,w41,w5,w0,w3,w14,w68],[w1175,w41,w5,w0,w14,w68],[w41,w58,w5,w0,w3,w14,w68],[w41,w58,w0,w3,w14,w68],[w41,w5,w231,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_138 : LevelN true s14_T 6 s14_d_6_138 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 400 [16606865156248302311,17358904028024747073,18298536507981184493,9727199548697357059,8545296569314522983,8549800179953308081,5854643442385907679,18299256719113445186,4831835919096059606,389096852981743846,1950376063091334976,3135105339635141387,16077279523935152134,7431629218086117205,4247932315075226411,16081687544261477855,14226835134667945438,5204801261783612363,17428760505440876131,9366325375491062607,7351194994654359732,6955355734548712392,17797654531947693600,7531857009809296139,16179217293101112091,1728802474443668976,1720123821865832032,7359446600211368718,7371043160996410227,18299261113297224823,4270314360322757734,17610846488665579339,4149908586471912157,2881740643507260206,1232686060538966859,7583815340610514911,3104678889588881182,3929106936871534559,17926781466551718284,39408841263986429,630647837644545932,18300009023754647070,14022]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_139 : List (List Nat) := [[w41,w480,w5,w0,w3,w14,w68],[w41,w5,w146,w3,w14,w68],[w41,w5,w0,w123,w14,w68],[w41,w195,w5,w0,w3,w14,w68],[w41,w5,w276,w0,w3,w14,w68],[w41,w5,w0,w183,w14,w68],[w199,w5,w0,w3,w127,w14,w68],[w269,w199,w5,w0,w3,w14,w68],[w5,w0,w170,w14,w357,w68],[w62,w93,w5,w0,w14,w68],[w93,w5,w0,w3,w14,w349,w68],[w196,w5,w0,w3,w14,w349,w68],[w196,w5,w0,w3,w14,w68],[w848,w5,w0,w3,w14,w349,w68],[w5,w289,w0,w3,w14,w349,w68],[w5,w289,w0,w3,w14,w68],[w190,w5,w0,w3,w14,w349,w68],[w5,w0,w3,w127,w14,w349,w68],[w5,w0,w3,w127,w349,w68],[w269,w5,w0,w3,w14,w349,w68],[w269,w5,w0,w3,w349,w68],[w93,w395,w5,w0,w3,w14,w68],[w395,w5,w0,w3,w14,w68],[w5,w637,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_139 : LevelN true s14_T 6 s14_d_6_139 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 358 [16073658266201257494,3315125077941533039,9075229886888653026,10885606981670842609,11040416302868142878,12033038773255341664,2195009419085546758,4120918866168951273,8376941004814955339,9488934207738084849,2371489493011280593,7365214837841719523,4602413158856013387,9214180110848189295,1042129439970823734,8300612826823659152,16078552120592036531,6129449632310099431,9417926991857287135,1332487039751157794,16347496189252522975,4123545884790272231,207115958705380853,17506863029554115249,16072940246083261053,3715723233055710509,6463472477856355125,9979941050872835551,3718884810059627392,3726930993067067490,180285283934286600,1978048149699277490,4359448521291462427,8194337468760929126,278653818301619703,359715811523878623,3101620254304353399,10499623420186329823,1988693433741686371,163237369]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_140 : List (List Nat) := [[w93,w5,w0,w123,w14,w68],[w93,w5,w0,w14,w68,w91],[w93,w5,w0,w3,w127,w68],[w269,w93,w5,w0,w3,w14,w68],[w269,w93,w5,w0,w3,w68],[w5,w72,w0,w170,w14,w68],[w5,w72,w170,w14,w68],[w1023,w5,w0,w14,w68],[w181,w5,w0,w170,w14,w68],[w207,w5,w0,w170,w3,w14,w68],[w195,w5,w0,w170,w3,w14,w68],[w5,w72,w0,w3,w127,w14,w68],[w269,w5,w72,w0,w3,w14,w68],[w192,w5,w72,w3,w14,w68],[w5,w538,w72,w3,w14,w68],[w52,w5,w72,w3,w14,w68],[w5,w72,w3,w127,w14,w68],[w269,w5,w72,w3,w14,w68],[w1254,w5,w3,w127,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_140 : LevelN true s14_T 6 s14_d_6_140 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 460 [153137993931649303,13566990746555255,9214083801570131132,12879727362108808973,16716781746803260895,17296353592809618928,225938851006454013,9275175538201167906,12836346357167962160,9456296496547760132,16177967946599007024,17582123616273777680,17429001202388181981,11381234197876495037,4906230339548144336,288263507009412609,17457517719662354190,8034385648945385629,16232118639141184014,4917331894994935330,18299972324408817122,1167388882463748216,18298371747853829134,16094512833765564168,9214229047361549376,17880199772538207738,10367084597121890301,13013430348959430744,4921212826527752228,293930499987705823,5714487438947061348,2202224700518404063,4715073045533704482,4945794553670000430,17368692650790483009,18241794553549219629,189114962273376765,11519959652232377408,4920461818577542977,11519990134671615967,4899997749596274753,8277422119475421771,6648687980581281615,5479155673996451652,1172159650771775455,5016973996022501934,337879605489566283,4949985178201404130,2368909229616135668,2326953955144246450,801839793878223630,801113733232722401]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_141 : List (List Nat) := [[w269,w1254,w5,w3,w14,w68],[w671,w5,w0,w3,w14,w68,w91],[w1340,w5,w0,w3,w14,w68],[w181,w5,w0,w3,w127,w14,w68],[w5,w276,w0,w3,w14,w68,w91],[w5,w0,w3,w1341,w14,w68],[w269,w5,w0,w3,w513,w14,w68],[w1342,w5,w0,w3,w513,w14,w68],[w1342,w5,w0,w3,w14,w68],[w132,w5,w0,w3,w14,w68],[w721,w181,w5,w0,w3,w14,w68],[w181,w641,w5,w0,w3,w14,w68],[w641,w5,w0,w3,w14,w68],[w52,w181,w5,w0,w3,w14,w68],[w181,w5,w539,w0,w3,w14,w68],[w5,w539,w0,w3,w14,w68],[w222,w5,w279,w0,w14,w68],[w644,w5,w0,w3,w14,w357,w68],[w644,w5,w0,w3,w14,w68],[w5,w645,w0,w3,w14,w357,w68],[w5,w645,w0,w3,w14,w68],[w5,w0,w183,w14,w357,w68],[w222,w5,w0,w14,w357,w68],[w1111,w5,w0,w3,w578,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_141 : LevelN true s14_T 6 s14_d_6_141 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 410 [64804123904816053,3895086676901044750,11024235403171893215,13067352507069673739,7359838585297980212,9359125448849862914,13139973051655544963,3103737776491265523,240016417576991521,7089569759326921571,1951794939897974310,18299627231222280625,1306433886614872953,804784650503381275,17880001171912274971,1964961960163569709,7922412710625336820,13399580856494715264,9076466291514179058,17678883494449110787,2390116363032300029,16245185280339009298,3305438982577587793,15203576503890564546,3141821433978740486,1404554588434039519,4224340605805215199,4458297859099682387,16160156802855665141,10606561170368356417,13020789172295984715,12695068229442947858,12912580333293002581,4025956108994683410,17963615592239296787,14555056455752296445,16708295216486080299,7899277708597562879,17359549348382587150,16110079415383991261,1022855021477707423,10376643199852917579,16078188348710182987,1275282177112981151,1]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_142 : List (List Nat) := [[w1111,w5,w0,w3,w14,w68],[w647,w5,w0,w3,w14,w68],[w62,w671,w5,w0,w3,w14,w68],[w62,w5,w276,w0,w3,w14,w68],[w1071,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w1343,w68],[w1344,w5,w0,w3,w14,w68],[w325,w5,w0,w3,w14,w68],[w5,w783,w0,w3,w14,w68],[w1345,w5,w0,w3,w14,w68],[w542,w5,w0,w3,w14,w68],[w542,w5,w3,w14,w68],[w207,w222,w5,w0,w3,w14,w68],[w222,w195,w5,w0,w3,w14,w68],[w5,w416,w0,w3,w127,w14,w68],[w207,w5,w444,w0,w3,w14,w68],[w207,w5,w0,w3,w14,w1112,w68],[w207,w671,w5,w0,w3,w14,w68],[w207,w1346,w5,w0,w3,w14,w68],[w207,w5,w0,w1333,w3,w14,w68],[w207,w5,w0,w3,w14,w1173,w68],[w207,w1175,w5,w0,w3,w14,w68],[w207,w1347,w5,w0,w3,w14,w68],[w207,w269,w5,w0,w3,w127,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_142 : LevelN true s14_T 6 s14_d_6_142 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 369 [4584628505612775707,13191362249268867942,206903311115149073,5996089431276303038,1949670523386603573,3912233119405806777,7256342115099390898,7361978439772293923,3098957789077117739,64138859759644715,5886168615429233499,3110595387289941339,12875990697205508960,12745945471766955617,3315130572004334337,3919023370973221599,17371191912944068139,6016230006877852941,3115081311058059008,16592105879478531295,17585995932840047360,18299622901894140893,153230907031315274,16072798124692740891,7162465036935541266,16088037842246305365,4733811538701366703,18298326152485143563,6773889602787740538,4026089415384555291,9655838410385096183,9711661166776593432,12299294964150774552,14627123897561263601,11168352171923652319,16077199617281043453,13690854768484679134,12321268805889151400,17144624000606793905,6617439272093816909,16076722505282159601,12709917937331204751,1390252606410718708,9364951728594045771]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_143 : List (List Nat) := [[w207,w269,w5,w0,w3,w14,w68],[w207,w269,w5,w0,w3,w14],[w207,w5,w0,w3,w127,w14,w176],[w650,w207,w5,w0,w3,w14,w68],[w207,w5,w0,w1163,w3,w14,w68],[w1166,w207,w5,w0,w3,w14,w68],[w207,w5,w416,w0,w3,w14,w68],[w5,w416,w0,w3,w14,w68],[w1167,w207,w5,w0,w3,w14,w68],[w207,w5,w0,w3,w1168,w14,w68],[w1169,w207,w5,w0,w3,w14,w68],[w207,w5,w0,w714,w3,w14,w68],[w218,w207,w5,w0,w3,w14,w68],[w207,w5,w0,w3,w14,w176],[w313,w5,w0,w3,w127,w14,w68],[w313,w0,w3,w127,w14,w68],[w5,w0,w119,w127,w14,w68],[w489,w5,w0,w127,w14,w68],[w5,w444,w3,w14,w1112,w68],[w1158,w5,w0,w3,w127,w14,w68],[w5,w0,w531,w127,w14,w68],[w1159,w5,w0,w127,w14,w68],[w671,w1346,w5,w3,w14,w68],[w671,w5,w0,w3,w14,w1173,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_143 : LevelN true s14_T 6 s14_d_6_143 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 325 [16085729707796671265,9399277960218670271,4386343300598012712,11240413747958513140,1304666527249402641,18298325036310797083,13030527796262395835,15121959388777936912,18157949372675587583,3311584978064440817,3313596951681818433,2260435329971566804,3310392793317561016,1957705858899246401,5102007232514667192,17527163069130544310,18298596432295640317,7336327933228691788,13736787021460733427,9006626202474774002,1202708632912900481,2170299472509117151,1787893824173476831,4818655373134468879,17643060095142059916,841326472198669357,13261836128019721720,6565827936203080884,12535781967868440543,9676942622965478590,17834307510997846043,580410819658369789,12465392696790411294,13618305521764798024,15713261526452997000,815483575131415231,815345080607831819,16154464708099768501,18017660305401577648,12889501193738058493,6615752122249228467,2198240973376446341,53427327467934470]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_144 : List (List Nat) := [[w671,w1175,w5,w0,w3,w14,w68],[w650,w671,w5,w0,w3,w14,w68],[w1348,w5,w0,w3,w14,w68],[w1349,w671,w5,w0,w3,w14,w68],[w1350,w671,w5,w0,w3,w14,w68],[w671,w5,w0,w3,w14,w68,w176],[w1171,w5,w0,w3,w127,w14,w68],[w713,w5,w0,w3,w127,w14,w68],[w713,w0,w3,w127,w14,w68],[w5,w3,w1160,w127,w14,w68],[w1161,w5,w3,w127,w14,w68],[w5,w0,w1333,w14,w1173,w68],[w1162,w5,w0,w3,w127,w14,w68],[w5,w1172,w0,w3,w127,w14,w68],[w5,w0,w3,w127,w14,w1173,w176],[w1175,w1347,w5,w0,w14,w68],[w1176,w5,w0,w3,w127,w14,w68],[w5,w523,w3,w127,w14,w68],[w5,w146,w3,w127,w14,w68],[w5,w0,w500,w127,w14,w68],[w5,w0,w123,w127,w14,w68],[w5,w0,w3,w127,w14,w176],[w253,w269,w5,w0,w3,w14],[w253,w269,w5,w0,w3,w127]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_144 : LevelN true s14_T 6 s14_d_6_144 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 325 [12732996317261160627,13329843507548779188,6161299307026756274,16082551130430681272,17077070009538932175,18299180678922570533,14978790434723597069,16131735808170339180,10428507907438901297,1946402960023487240,8124457961467708128,1009281512593436848,10989311409887972184,3474276415132698891,135071707116372192,579569072753270751,2175242880078774704,9812215444954854145,16096063795551487280,2188943199202444511,1347429512180006392,13050057424535251072,1955158182356261712,1948663475401241314,16292653589221546763,147282555112919473,16220591612976170502,1009654180539503027,802236744973032226,9718731856683338523,16290203739705302818,9286995139204156290,2338621784802]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_145 : List (List Nat) := [[w195,w5,w0,w3,w127,w14,w68],[w5,w0,w182,w127,w14,w68],[w5,w0,w183,w127,w14,w68],[w269,w5,w0,w3,w127,w14,w176],[w269,w5,w0,w3,w127,w176],[w269,w195,w5,w0,w3,w127,w14],[w5,w276,w0,w3,w127,w14],[w269,w5,w0,w182,w127,w14],[w269,w5,w0,w183,w127,w14],[w269,w5,w0,w182,w14,w68],[w269,w5,w0,w183,w14,w68],[w269,w5,w0,w3,w127,w14],[w58,w0,w3,w127,w14,w68],[w5,w231,w0,w3,w127,w14,w68],[w391,w5,w0,w3,w127,w14,w68],[w391,w5,w0,w3,w14,w68],[w58,w0,w3,w127,w14,w176],[w208,w0,w3,w127,w14,w176],[w5,w231,w0,w3,w127,w14,w176],[w5,w231,w0,w3,w127,w14],[w391,w5,w0,w3,w127,w14,w176],[w391,w5,w0,w3,w127,w14],[w391,w5,w0,w3,w14,w176],[w391,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_145 : LevelN true s14_T 6 s14_d_6_145 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 437 [9300988620354300705,5226954993638039387,21258281548481595,13825901872384302984,16154465229346441333,18298700192603562114,9273219358021586877,16131656517046247944,13119794319398699292,2355958235891888304,5441395694279540235,9853840297264383624,13275359219760553951,13258768818068533252,16717414609266949509,2267422284743476176,9259541597270022528,17879900897925628128,10087691466557170288,4458356639321280479,18298374110686604799,7746274638458643133,1008233138253385695,9078678677698399010,17680797744101503362,3675191274496060925,16222444018611385826,350704305723871778,2462906811458445115,2513333909524980144,2373360817954065375,17505455613463694880,13687052864022822397,2315482418836791240,2814572736914849266,499863545302806495,18298926546276027359,12933758381430082430,795904572801408802,51802107107114719,17447137362145697968,17343564633786490621,1983868814208515837,2000581136504061425,5619911908969351947,2170980202645168560,2387522420682396187,17540922314390368223,16131614726913425149,16140617326590418727,18298160461531623679,18298213238145277743,8155440272275087967,17373480755758370993,1946621423753732989,121655455198677771]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_146 : List (List Nat) := [[w391,w5,w0,w3,w127,w68],[w391,w5,w0,w3,w68],[w58,w231,w0,w3,w14,w68],[w1072,w58,w0,w3,w14,w68],[w269,w58,w0,w3,w14,w68],[w177,w58,w0,w3,w14,w68],[w1073,w58,w0,w3,w14,w68],[w1351,w58,w0,w3,w14,w68],[w218,w58,w0,w3,w14,w68],[w208,w231,w0,w3,w14,w68],[w5,w231,w0,w111,w14,w68,w176],[w5,w0,w111,w14,w68,w176],[w269,w5,w231,w0,w3,w14,w68],[w253,w5,w231,w0,w3,w14],[w177,w5,w231,w0,w3,w14,w68],[w651,w5,w231,w0,w3,w14,w68],[w651,w5,w0,w3,w14,w68],[w5,w231,w0,w3,w111,w14,w68],[w5,w231,w0,w111,w14,w68],[w1352,w5,w231,w0,w3,w14,w68],[w140,w5,w231,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_146 : LevelN true s14_T 6 s14_d_6_146 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 431 [4288040445264666699,18298654323401828411,18298134081549581167,16293462568257773711,16069092432899350017,17464710912557386239,8489008176777661,17284571436609084383,16108001486727876128,12682437688649363789,6038748624617528824,936712490146827147,3161490801063493599,19384352347463905,16069091457812389855,139485144577265407,15992563884663701504,1779169389492363092,15993861037461609583,12721696982826684788,2396809972852727544,16108121744990112530,2231754311182915661,17925452549863772928,14465808362473810221,10055223905250643464,17926015499675632111,1155173437443342366,1709914162714386161,12442483551607971598,2387206998831737617,792667553242672898,13686441340501146142,17455668422268280745,17221836031036203005,18437471548805464065,16069036992809512970,4612806282076617883,1010758909065543836,139448128091775051,2883623935142916048,13835602459852754465,17227025797559136432,17433238377893785601,572714785426116638,9165108843238256401,12953819702612898320,17734920326943483226,6922478814200848225,12686674176828899376,16140705307168874229,2162546815826525495,17239784066807422787,746717833243672833,18299831861013126896,7204315761131777934,1225523358577909504,9074759706417831671,13253523116979118051,18418560421162189295,10925843199437]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_147 : List (List Nat) := [[w140,w5,w0,w14,w68],[w380,w5,w231,w0,w3,w14,w68],[w5,w276,w0,w3,w14,w68,w176],[w269,w5,w0,w182,w14,w68,w176],[w5,w0,w182,w14,w68,w176],[w269,w5,w0,w182,w68,w176],[w269,w480,w5,w0,w3,w14],[w5,w146,w523,w3,w14,w68],[w5,w523,w500,w14,w68],[w5,w523,w123,w14,w68],[w253,w269,w5,w523,w3,w14],[w269,w5,w523,w3,w14,w68],[w5,w146,w0,w500,w14,w68],[w5,w146,w0,w123,w14,w68],[w5,w146,w500,w14,w68],[w5,w146,w123,w14,w68],[w253,w269,w5,w146,w3,w14],[w616,w5,w146,w0,w3,w14,w68],[w344,w5,w0,w3,w14,w68],[w784,w5,w146,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_147 : LevelN true s14_T 6 s14_d_6_147 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 356 [16797871373482368483,1161643930869390849,18300501338943589128,14988524072173964735,15924692745788066619,846692932944523395,4314234062682062815,288476675073957372,580413358618995136,9657978197988067342,1161631359013163744,139524735345348090,1274942980691718081,5814627956393255566,1948663474863541797,16221404987148067339,135743636496195105,16302487355411259934,2440984160046226945,1364874291853782894,139342255798231218,12698837286697181186,16407196300209947651,459405086836267808,800266352225633307,3459646863611927307,2162258412994009371,13757918566199003931,16302487355402531810,135700673019452929,16302487355402871326,17145796465597816321,2314558709541495486,1311112568097599265,1954879030504071346,1347174706409573131,3612215840114532529,1203906209721201510,3535572780295719710,45152]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_148 : List (List Nat) := [[w269,w5,w146,w0,w3,w14,w68],[w616,w5,w146,w3,w14,w68],[w344,w5,w146,w3,w14,w68],[w5,w146,w3,w864,w14,w68],[w784,w5,w146,w3,w14,w68],[w5,w444,w146,w3,w14,w68],[w269,w5,w146,w3,w14,w68],[w253,w269,w5,w0,w500,w14],[w269,w5,w0,w500,w14,w68],[w253,w269,w5,w0,w123,w14],[w269,w5,w0,w123,w14,w68],[w269,w391,w5,w0,w3,w14,w68],[w253,w5,w276,w0,w3,w14,w68],[w253,w269,w5,w0,w182,w14,w68],[w253,w5,w0,w182,w14,w68],[w253,w269,w391,w5,w0,w3,w14],[w253,w391,w5,w0,w3,w14],[w269,w391,w5,w0,w3,w14],[w253,w218,w269,w5,w0,w3,w14],[w253,w269,w195,w5,w0,w3,w14],[w253,w380,w269,w5,w0,w3,w14],[w253,w269,w5,w276,w0,w3,w14],[w253,w5,w276,w0,w3,w14],[w253,w269,w5,w0,w3,w182,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_148 : LevelN true s14_T 6 s14_d_6_148 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 447 [833673900601594040,9250958711957090059,420470899057144754,1013909267636694811,14826150165194936587,14991938562388101629,1306355101159063733,2238628205293723915,799142776147075254,4674748508987584689,12731871519807572740,6701954541079691441,17415431855850778385,17712659671369464477,4899928511887646813,2314552357078171824,5178887895521358265,12826796396891910576,17724724535145536283,14839889697862021037,2229495129109629841,12835787674282298656,803257974534496545,2233539257478290208,795759583650979888,4921060081028760047,2368909229611483631,17429523335890411954,1018134779858726942,12732153343514898187,14839889783394672368,3467476369681652083,2428041838412685063,1946118134718996705,338247195266314722,13753957337577062626,2229897675021491955,17225013954375460400,17243106504068530945,4614993740254180097,1017847558235418628,36281676066721376,5611436473652919484,16072799310897409533,2450503421945383135,2231589698775679471,17357437220028549424,139342354431770109,17303447702197707505,12845112688235261982,17573619897746895025,2232712424721166366,17225758534183992624,1441696156226679553,2229338998460121583,1161635409654064192,9378535250746941177,2232430949864316664,139358976171116864,18018936164175508163,139545626057326622,16080927038084607955,18392734955527403820,360832858966601758,842456731489731055,833955314848161630,4406351956770]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_149 : List (List Nat) := [[w253,w269,w5,w0,w182,w14],[w253,w921,w269,w5,w0,w3,w14],[w253,w269,w5,w0,w183,w14],[w269,w391,w5,w0,w3,w68],[w253,w269,w5,w0,w182,w68],[w269,w5,w0,w216,w14,w68],[w269,w5,w0,w321,w14,w68],[w218,w5,w0,w182,w14,w68],[w218,w5,w0,w183,w14,w68],[w380,w195,w5,w0,w3,w14,w68],[w195,w5,w0,w654,w3,w14,w68],[w923,w195,w5,w0,w3,w14,w68],[w195,w5,w276,w0,w3,w14,w68],[w1353,w195,w5,w0,w3,w14,w68],[w269,w195,w5,w0,w182,w14,w68],[w195,w5,w0,w3,w182,w14,w68],[w195,w5,w0,w182,w14,w68],[w921,w195,w5,w0,w3,w14,w68],[w269,w195,w5,w0,w183,w14,w68],[w195,w5,w0,w183,w3,w14,w68],[w195,w5,w0,w183,w14,w68],[w269,w653,w5,w0,w3,w14,w68],[w269,w248,w195,w5,w0,w3,w14],[w617,w195,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_149 : LevelN true s14_T 6 s14_d_6_149 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 325 [139597303111680495,2232677240541536020,17379424995882496032,4620407120389812254,2666675366513352446,2229291573162803695,15060581430438327104,12970911889489887968,16131635488329302511,268029606842469896,338475721968185096,9502653496181162210,9500444021399730364,11277940359105624900,8685543858123297000,3460462381930906103,5205458446027096067,495264827339146164,10953300648991415804,6771312502074213305,4620403496896700224,5773320397289261706,5773321718687526389,139367694189375702,5773322401967489397,12384618591101656824,13425264521215545558,17704691522479001808,142010413775576833,17321603956790778044,17604310219685056542,12699319982099288094,139397467920138373,14684134228287634901,4433931615150554491,3654129590497959821,3312543437529762635,3797858181941532930,8735572670509063,2254978510208819072,17507707817802628592,12970911794129139713,2231058759259854989,3337201392906336848,6250960144750997272,319816250552123]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_150 : List (List Nat) := [[w195,w5,w0,w655,w3,w14,w68],[w1185,w195,w5,w0,w3,w14,w68],[w653,w195,w5,w0,w3,w14,w68],[w653,w5,w0,w3,w14,w68],[w1186,w195,w5,w0,w3,w14,w68],[w195,w5,w0,w3,w1187,w14,w68],[w1188,w195,w5,w0,w3,w14,w68],[w1189,w195,w5,w0,w3,w14,w68],[w248,w195,w5,w0,w3,w14,w68],[w269,w582,w5,w0,w3,w14,w68],[w269,w5,w0,w187,w14,w68],[w269,w5,w0,w188,w14,w68],[w380,w5,w654,w3,w14,w68],[w380,w5,w0,w182,w14,w68],[w380,w5,w0,w183,w14,w68],[w269,w1181,w5,w0,w3,w14,w68],[w269,w373,w5,w0,w3,w14,w68],[w269,w373,w0,w3,w14,w68],[w269,w5,w0,w922,w14,w68],[w269,w5,w0,w1182,w14,w68],[w923,w5,w276,w3,w14,w68],[w5,w276,w0,w3,w182,w14,w68],[w5,w276,w0,w182,w14,w68],[w5,w276,w0,w183,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_150 : LevelN true s14_T 6 s14_d_6_150 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 337 [16100982142808752623,2738732926218737186,942483908075724529,1753413316014047727,9380423392067396319,7137380973024555704,9417792266626083638,17237070309878021180,1684380305788921345,3928829852736560883,1734941246696587759,14841999733110702773,2933534336072412994,4270683826305915784,17359296851412575880,8613367392124853901,434654236258927087,17258040614600049456,1048318499324728833,13305324277364615275,16072930006741371779,17832159130622136040,17147531139276824606,4620404039915464794,10697458618595457567,17246010167095567032,12114557619622172161,17238513722014707194,9707677775666210305,18061827835512282894,64890132574523422,13295462686856431673,4275474398468077696,578721349065793667,6926251866220193806,17145459718533102478,286224350135159039,17563862757766672486,13340470629155729709,4879193384869032883,4253370501231558715,2230323845721349947,3797576093745262672,19259]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_151 : List (List Nat) := [[w5,w276,w0,w183,w14,w68],[w617,w5,w276,w0,w3,w14,w68],[w256,w5,w0,w3,w14,w68],[w5,w1354,w276,w0,w3,w14,w68],[w1355,w5,w276,w0,w3,w14,w68],[w126,w5,w276,w0,w3,w14,w68],[w269,w1192,w5,w0,w3,w14,w68],[w1353,w5,w0,w182,w14,w68],[w5,w0,w183,w182,w14,w68],[w269,w1183,w5,w0,w3,w14,w68],[w269,w5,w1191,w0,w3,w14,w68],[w269,w1183,w5,w0,w182,w14,w68],[w269,w5,w1191,w0,w182,w14,w68],[w269,w181,w5,w0,w182,w14,w68],[w269,w1194,w5,w0,w3,w14,w68],[w921,w5,w0,w183,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6_151 : LevelN true s14_T 6 s14_d_6_151 := levelStep_fast (nl := 4122) (nx := s14_x_5) (decHints s14_P 202 [4297047534342251231,10613642060780592955,15993325385701951744,17233891497116141812,12876556650818544897,12950194758513550899,927475695046245875,13183727086042041191,14988524167918186707,2810790941519733259,4622665668623368835,702622023318963120,5437093928325831438,10768140726446326967,217967598672283979,3652437853314691120,9543161655345672027,139452572098639112,139430204924999767,2230412423930703829,16072788197936918640,139445016777163119,10981748344380467303,9259404613964039097,0]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_d_6 : List (List Nat) := (((((((s14_d_6_0 ++ s14_d_6_1) ++ (s14_d_6_2 ++ s14_d_6_3)) ++ ((s14_d_6_4 ++ s14_d_6_5) ++ (s14_d_6_6 ++ (s14_d_6_7 ++ s14_d_6_8)))) ++ (((s14_d_6_9 ++ s14_d_6_10) ++ (s14_d_6_11 ++ (s14_d_6_12 ++ s14_d_6_13))) ++ ((s14_d_6_14 ++ s14_d_6_15) ++ (s14_d_6_16 ++ (s14_d_6_17 ++ s14_d_6_18))))) ++ ((((s14_d_6_19 ++ s14_d_6_20) ++ (s14_d_6_21 ++ s14_d_6_22)) ++ ((s14_d_6_23 ++ s14_d_6_24) ++ (s14_d_6_25 ++ (s14_d_6_26 ++ s14_d_6_27)))) ++ (((s14_d_6_28 ++ s14_d_6_29) ++ (s14_d_6_30 ++ (s14_d_6_31 ++ s14_d_6_32))) ++ ((s14_d_6_33 ++ s14_d_6_34) ++ (s14_d_6_35 ++ (s14_d_6_36 ++ s14_d_6_37)))))) ++ (((((s14_d_6_38 ++ s14_d_6_39) ++ (s14_d_6_40 ++ s14_d_6_41)) ++ ((s14_d_6_42 ++ s14_d_6_43) ++ (s14_d_6_44 ++ (s14_d_6_45 ++ s14_d_6_46)))) ++ (((s14_d_6_47 ++ s14_d_6_48) ++ (s14_d_6_49 ++ (s14_d_6_50 ++ s14_d_6_51))) ++ ((s14_d_6_52 ++ s14_d_6_53) ++ (s14_d_6_54 ++ (s14_d_6_55 ++ s14_d_6_56))))) ++ ((((s14_d_6_57 ++ s14_d_6_58) ++ (s14_d_6_59 ++ s14_d_6_60)) ++ ((s14_d_6_61 ++ s14_d_6_62) ++ (s14_d_6_63 ++ (s14_d_6_64 ++ s14_d_6_65)))) ++ (((s14_d_6_66 ++ s14_d_6_67) ++ (s14_d_6_68 ++ (s14_d_6_69 ++ s14_d_6_70))) ++ ((s14_d_6_71 ++ s14_d_6_72) ++ (s14_d_6_73 ++ (s14_d_6_74 ++ s14_d_6_75))))))) ++ ((((((s14_d_6_76 ++ s14_d_6_77) ++ (s14_d_6_78 ++ s14_d_6_79)) ++ ((s14_d_6_80 ++ s14_d_6_81) ++ (s14_d_6_82 ++ (s14_d_6_83 ++ s14_d_6_84)))) ++ (((s14_d_6_85 ++ s14_d_6_86) ++ (s14_d_6_87 ++ (s14_d_6_88 ++ s14_d_6_89))) ++ ((s14_d_6_90 ++ s14_d_6_91) ++ (s14_d_6_92 ++ (s14_d_6_93 ++ s14_d_6_94))))) ++ ((((s14_d_6_95 ++ s14_d_6_96) ++ (s14_d_6_97 ++ s14_d_6_98)) ++ ((s14_d_6_99 ++ s14_d_6_100) ++ (s14_d_6_101 ++ (s14_d_6_102 ++ s14_d_6_103)))) ++ (((s14_d_6_104 ++ s14_d_6_105) ++ (s14_d_6_106 ++ (s14_d_6_107 ++ s14_d_6_108))) ++ ((s14_d_6_109 ++ s14_d_6_110) ++ (s14_d_6_111 ++ (s14_d_6_112 ++ s14_d_6_113)))))) ++ (((((s14_d_6_114 ++ s14_d_6_115) ++ (s14_d_6_116 ++ s14_d_6_117)) ++ ((s14_d_6_118 ++ s14_d_6_119) ++ (s14_d_6_120 ++ (s14_d_6_121 ++ s14_d_6_122)))) ++ (((s14_d_6_123 ++ s14_d_6_124) ++ (s14_d_6_125 ++ (s14_d_6_126 ++ s14_d_6_127))) ++ ((s14_d_6_128 ++ s14_d_6_129) ++ (s14_d_6_130 ++ (s14_d_6_131 ++ s14_d_6_132))))) ++ ((((s14_d_6_133 ++ s14_d_6_134) ++ (s14_d_6_135 ++ s14_d_6_136)) ++ ((s14_d_6_137 ++ s14_d_6_138) ++ (s14_d_6_139 ++ (s14_d_6_140 ++ s14_d_6_141)))) ++ (((s14_d_6_142 ++ s14_d_6_143) ++ (s14_d_6_144 ++ (s14_d_6_145 ++ s14_d_6_146))) ++ ((s14_d_6_147 ++ s14_d_6_148) ++ (s14_d_6_149 ++ (s14_d_6_150 ++ s14_d_6_151))))))))
set_option maxRecDepth 16384 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_0 s14_l_6_1) (LevelN_append s14_l_6_2 s14_l_6_3)) (LevelN_append (LevelN_append s14_l_6_4 s14_l_6_5) (LevelN_append s14_l_6_6 (LevelN_append s14_l_6_7 s14_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_9 s14_l_6_10) (LevelN_append s14_l_6_11 (LevelN_append s14_l_6_12 s14_l_6_13))) (LevelN_append (LevelN_append s14_l_6_14 s14_l_6_15) (LevelN_append s14_l_6_16 (LevelN_append s14_l_6_17 s14_l_6_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_19 s14_l_6_20) (LevelN_append s14_l_6_21 s14_l_6_22)) (LevelN_append (LevelN_append s14_l_6_23 s14_l_6_24) (LevelN_append s14_l_6_25 (LevelN_append s14_l_6_26 s14_l_6_27)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_28 s14_l_6_29) (LevelN_append s14_l_6_30 (LevelN_append s14_l_6_31 s14_l_6_32))) (LevelN_append (LevelN_append s14_l_6_33 s14_l_6_34) (LevelN_append s14_l_6_35 (LevelN_append s14_l_6_36 s14_l_6_37)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_38 s14_l_6_39) (LevelN_append s14_l_6_40 s14_l_6_41)) (LevelN_append (LevelN_append s14_l_6_42 s14_l_6_43) (LevelN_append s14_l_6_44 (LevelN_append s14_l_6_45 s14_l_6_46)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_47 s14_l_6_48) (LevelN_append s14_l_6_49 (LevelN_append s14_l_6_50 s14_l_6_51))) (LevelN_append (LevelN_append s14_l_6_52 s14_l_6_53) (LevelN_append s14_l_6_54 (LevelN_append s14_l_6_55 s14_l_6_56))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_57 s14_l_6_58) (LevelN_append s14_l_6_59 s14_l_6_60)) (LevelN_append (LevelN_append s14_l_6_61 s14_l_6_62) (LevelN_append s14_l_6_63 (LevelN_append s14_l_6_64 s14_l_6_65)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_66 s14_l_6_67) (LevelN_append s14_l_6_68 (LevelN_append s14_l_6_69 s14_l_6_70))) (LevelN_append (LevelN_append s14_l_6_71 s14_l_6_72) (LevelN_append s14_l_6_73 (LevelN_append s14_l_6_74 s14_l_6_75))))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_76 s14_l_6_77) (LevelN_append s14_l_6_78 s14_l_6_79)) (LevelN_append (LevelN_append s14_l_6_80 s14_l_6_81) (LevelN_append s14_l_6_82 (LevelN_append s14_l_6_83 s14_l_6_84)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_85 s14_l_6_86) (LevelN_append s14_l_6_87 (LevelN_append s14_l_6_88 s14_l_6_89))) (LevelN_append (LevelN_append s14_l_6_90 s14_l_6_91) (LevelN_append s14_l_6_92 (LevelN_append s14_l_6_93 s14_l_6_94))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_95 s14_l_6_96) (LevelN_append s14_l_6_97 s14_l_6_98)) (LevelN_append (LevelN_append s14_l_6_99 s14_l_6_100) (LevelN_append s14_l_6_101 (LevelN_append s14_l_6_102 s14_l_6_103)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_104 s14_l_6_105) (LevelN_append s14_l_6_106 (LevelN_append s14_l_6_107 s14_l_6_108))) (LevelN_append (LevelN_append s14_l_6_109 s14_l_6_110) (LevelN_append s14_l_6_111 (LevelN_append s14_l_6_112 s14_l_6_113)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_114 s14_l_6_115) (LevelN_append s14_l_6_116 s14_l_6_117)) (LevelN_append (LevelN_append s14_l_6_118 s14_l_6_119) (LevelN_append s14_l_6_120 (LevelN_append s14_l_6_121 s14_l_6_122)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_123 s14_l_6_124) (LevelN_append s14_l_6_125 (LevelN_append s14_l_6_126 s14_l_6_127))) (LevelN_append (LevelN_append s14_l_6_128 s14_l_6_129) (LevelN_append s14_l_6_130 (LevelN_append s14_l_6_131 s14_l_6_132))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_133 s14_l_6_134) (LevelN_append s14_l_6_135 s14_l_6_136)) (LevelN_append (LevelN_append s14_l_6_137 s14_l_6_138) (LevelN_append s14_l_6_139 (LevelN_append s14_l_6_140 s14_l_6_141)))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_142 s14_l_6_143) (LevelN_append s14_l_6_144 (LevelN_append s14_l_6_145 s14_l_6_146))) (LevelN_append (LevelN_append s14_l_6_147 s14_l_6_148) (LevelN_append s14_l_6_149 (LevelN_append s14_l_6_150 s14_l_6_151))))))))
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 3582 = s14_d_6.length := by decide +kernel
def s14_d_7_0 : List (List Nat) := [[w556,w45,w5,w0,w3,w14,w68],[w556,w5,w0,w3,w14,w68],[w561,w45,w5,w0,w3,w14,w68],[w1144,w5,w0,w3,w14,w68],[w553,w45,w5,w0,w3,w14,w68],[w553,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w572,w68],[w297,w45,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelN true s14_T 7 s14_d_7_0 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 404 [6849571579455489604,12210461110072721299,12656346046217295012,17359537834130251782,1098378251459217683,10380289227874045503,10512278948734187844,4869550107728413844,5237481166218937497,11864276802674196289,5360966134411536399,12632455179160254222,5992942221017167161,1022441219536630611,4126581549221953343,10633529913218905886,3471773244768257172,18046481958215737358,2951011116708302672,17374077753090446580,17431887122208516778,16926513092843596292,580395558420586674,3814757465709028090,7314091295414361019,16899181229909172662,17445584314537603504,12518559038945867789,12204664533258451483,12546759400449878623,17604319853443785775,13112036135143414746,5978505166241996571,16873762547203462122,3743030438321824445,11792292649282237583,11790669204288375798,7642032145624332987,11719114589271990495,1007286851552806138,12291530490827038634,5040067680261969087,16865404366003824634,12310020429311533818,4455099]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := [[w297,w5,w0,w3,w14,w68],[w159,w5,w0,w3,w14,w68],[w161,w45,w5,w0,w3,w14,w68],[w161,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w68,w1356],[w559,w45,w5,w0,w3,w14,w68],[w559,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelN true s14_T 7 s14_d_7_1 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 388 [18284156686488379323,11172857224198091627,3220319487181917859,18090395313829163231,13440143967411483114,10353599259524971435,7564537721896120229,17996110297158358266,16126279740630739981,12335302186504027584,11937401752698629029,11792295896055724709,18349793135410720186,15050778366826307338,9011127943390105076,15050778841053712607,18060826563662705082,15050835138706465218,15128119874127191887,1233603534160395087,16865411302196749999,12416171976721277354,16073749551380816095,1711771914127407072,13152317275833579534,13773125649310110708,1008772092133960701,8940966306808719887,4548098793468457183,17649852838257298934,9984214226836388390,5412469931639808481,1769053594515869176,3323975250730934657,2443798744732412709,2163173345299476010,1005114578237010658,14560387111647896287,10685208626123895063,1878300240373620209,3435807668917215246,2157682829966840230,16073681450379886880,2748083912359154689,16072824810099319590,2441265466431120897,9231810170625056798,103492100300330]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := [[w174,w5,w0,w3,w14,w68],[w45,w30,w0,w3,w14,w68],[w45,w5,w6,w0,w3,w14,w68],[w45,w5,w6,w3,w14,w68],[w7,w45,w5,w0,w3,w14,w68],[w11,w45,w5,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_2 : LevelN true s14_T 7 s14_d_7_2 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 435 [5841926667480772954,4209293599796079194,12294859903279624426,12690574315013937788,13843495819478671777,1877456695360091626,1262335278054383098,6626436578174046600,16427577765801601103,12287215885453271226,18023438668836764751,17344951547616538653,4692171038679567158,2157423309871582763,2160180936976752481,14964073836532529809,2161184524168196276,17712395779444964081,17784506149869597213,13327681443656732486,16496888223934494319,7368652236996829007,17526055248445223723,3141824119456529045,16089517472353239732,5280832616190474001,1377527089680695525,10440831890583026933,5090354803782673076,1007352740534155158,13843496655156993886,10899970226164869961,14936485401269968375,17623844564324927384,14812278652233401117,13126633119733841357,5301878240312898226,6293099420188956021,11929941265402095171,10456782839442178123,5280953204252730698,6156672664849439317,10828422886057729679,8738269612540293866,5159772633161429967,14829563983050018633,2557]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_3 : List (List Nat) := [[w45,w5,w220,w0,w3,w14,w68],[w45,w5,w3,w14,w323,w68],[w56,w45,w5,w0,w3,w14,w68],[w56,w45,w5,w3,w14,w68],[w45,w5,w94,w0,w3,w14,w68],[w45,w5,w3,w14,w68,w485],[w198,w45,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_3 : LevelN true s14_T 7 s14_d_7_3 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 472 [10590825451682380373,11653420920268794811,135005111715442446,1149295290220722855,12326878896280457909,16087211772590009594,6071379596230476353,16543681043967884533,2182291238166047984,12664022805791322025,1031863405986990366,5280785722241668395,13498577341777769845,12978804861982481909,13102130137898172895,804784936199044011,11592160647453519290,1287173357272673530,11581363326275240415,9231809744667851534,18063113330124009050,17574643291951272733,3110786313796515308,13523111346598441658,5899474847585712683,5899527624020057971,1752427424130327926,11619021301994836447,16280654350992244572,7930262597300566954,135005742287089887,16221398216568712125,12374689716601033183,16128830572681886395,2157331836028452433,2160724284620791574,11725060767326789462,306334020100301099,2207505612658418735,3153354688848640555,16109746465590415589,16112298228353812577,16131045462630005601,1539896088682913121,1035654053584828821,4942037852116128841,6137092779725152025,2158760554016622891,1665754503062938887,3110618118500721941,17356610241458961569,16074035223054292255,10439067135553459057,16546683398755094434,17705609310531604242,2159920108426556697,327]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_4 : List (List Nat) := [[w198,w45,w5,w3,w14,w68],[w45,w5,w0,w17,w3,w14,w68],[w45,w5,w0,w3,w14,w47,w68],[w49,w45,w5,w0,w3,w14,w68],[w41,w45,w5,w0,w3,w14,w68],[w45,w5,w0,w170,w3,w14,w68],[w45,w5,w0,w3,w14,w68,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_4 : LevelN true s14_T 7 s14_d_7_4 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 477 [1347386813650743521,16505161772352987435,11835356671346978243,14402848187534648289,1761434213247935229,4149860477711802158,11200979602675575203,1987480787942269155,8379475000885375199,8593463958678762169,10923864015316277593,17949453217483104014,8205358303081191197,17537281820742599839,1006485106974805877,7368313261214785357,8134709291579123300,2890735903245661436,12906738069394338859,6076573614491318772,2157757377778344692,12193834726954669128,10917252609995258170,6312226015025357497,10961190955000960345,15777016653626447684,8151576791678639,11021556747512092479,11369853058989287799,11845706855080910660,5584991063505134698,2158421474863295275,4969755122957608168,1989464787955114823,4903025198817280075,11479202518672880095,4652745401149886021,17949410752027924756,13786911978938771741,17905764514921188848,4942703065442729741,3114553574512208785,10511288664331287183,1053650856292358484,17967425108918607345,5265997149820447005,5693430572953846030,2413100350264253430,7370301178356293394,1544524738022647396,2158623839216157361,6076580280280552454,12186162128630018527,19789897540]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_5 : List (List Nat) := [[w62,w45,w5,w0,w3,w14,w68],[w222,w45,w5,w0,w3,w14,w68],[w45,w5,w0,w3,w127,w14,w68],[w45,w5,w0,w3,w14,w68,w176],[w253,w45,w5,w0,w3,w14,w68],[w269,w45,w5,w0,w3,w14,w68],[w5,w0,w21,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_5 : LevelN true s14_T 7 s14_d_7_5 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 452 [18199573394111501203,6436093648076134685,5733609672764497557,5707064472539205918,16108546821392903159,5265307391252961504,17974403834613537044,10417353227231630877,2157334587681038660,1032534942118789130,4801363930077323076,17538763060574134751,15050990432175579061,5552770051083870857,17587724354826062068,13019925261856072825,11863008781414506244,12079181322446545375,2890092653047651240,3119916247558435202,6615738503392070411,12258228234404536799,16089665205073322463,11056863839074066017,2135233421330420884,17337904193065441009,2457506206033624849,1306600373433802225,8031872065224710690,12766318118819544600,17373884213157023170,17623875129523378973,1302118737178122781,4259827668327994026,12816981640489382577,17948088191371807220,14991938562306439965,2002965630094609885,2183976512125800993,17681659576723557825,13799463694001894941,16116846677937062644,13238259016768813745,18352695679561625826,17348392492435890140,4882429292457171997,13970049229033619935,12686986751157661974,18099819627912561844,5698095528528100621,14131715774081984447,10024434251066663391,16369234662928883281,16513308203499287361,16375338112960582320,3315462152113939232]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_6 : List (List Nat) := [[w5,w0,w3,w14,w656,w68],[w5,w0,w22,w3,w14,w68],[w5,w0,w3,w14,w68,w1210],[w5,w0,w206,w3,w14,w68],[w23,w5,w6,w3,w14,w68],[w56,w23,w5,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_6 : LevelN true s14_T 7 s14_d_7_6 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 365 [13527594681248289253,12878812496985305274,5958514282782702507,5288414965060421918,16072076163235767625,3080989481708337345,1963105030170866187,10685119616125156059,12518559653488679707,6755926472924508389,4869488355675923755,4594198931414368735,17424953740570448351,2158299402713836829,15122836075309517133,16221404992724922805,5958510981879308577,16285612199431711726,16320233551527305778,16545413535049260530,5272333935499639940,1711675451472182420,17666303389531812069,1433759992764542237,17970601444271995221,2098106698717977885,16112181881411195359,10706341528162136545,2157527557325756745,12562243965970372686,5278979911817286111,10584745432906589982,17717687730222025028,9087689476401405793,10685230688215215029,16275745964589780569,17862785020319828761,10685279527240064029,12374409272417237771,13466289600381667657,12459504]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_7 : List (List Nat) := [[w198,w23,w5,w3,w14,w68],[w23,w5,w0,w3,w127,w14,w68],[w23,w5,w0,w3,w14,w68,w176],[w253,w23,w5,w0,w3,w14,w68],[w269,w23,w5,w0,w3,w14,w68],[w25,w5,w0,w3,w14,w68],[w26,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_7 : LevelN true s14_T 7 s14_d_7_7 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 428 [10685231205096428821,5849701896756785433,11045440367041483214,13885127470261291412,795826859971117332,15122947588801618399,2157799823106945457,12758895527039382141,2157422969791623344,815345827779128318,1216170975921483957,797499190629232907,11241232519780174651,15122924254556237980,7733333813200232981,3395141142132497905,17777596824074498347,10740545343060028957,6134150336233911444,12778139387311288497,11141636170328183474,16216073622648852033,1274712971755117824,16216140773782654497,6345769654418104818,11093413025807578037,4268140497202795835,4880053845666017509,8879703232458865422,13313167418042134545,4256248553051856371,2158266244495539003,10571184248197943742,3113470870151194923,17359677753246293497,4904684878263525149,1112687561198027673,16111989626431041537,217091163160136433,3977750623386595807,16419875722561279262,16365676486554696914,137704065460084337,1022367963293889310,480]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_8 : List (List Nat) := [[w24,w5,w0,w3,w14,w1218,w68],[w5,w0,w3,w14,w1218,w68],[w1235,w5,w0,w3,w14,w68],[w27,w24,w5,w0,w3,w14,w68],[w27,w5,w0,w3,w14,w68],[w1223,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w68,w680]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_8 : LevelN true s14_T 7 s14_d_7_8 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 415 [14797480055979348851,3126261713804395267,13126601162705422739,13970181645080406885,14972213646408776095,18170747255499676543,3312959505013749504,13083523024537123072,3715473003452692213,12876747577770062683,18064911133508453,505211712399803103,1024344065869984258,16078382816936146229,3596581896594536706,16149505718444222238,12877757492060249649,3112240621760563554,3330756308639953707,10625977475240420187,13198772992081802675,13084531357480871346,13847994577101794800,1949551431951540662,16131944382680859359,14779467571247505154,1359866089076219095,17945597338461272464,13847994579338404141,4696674082665717555,7002516885674733043,16086357819700164403,16790325489470158610,4115781947993038385,3328299982150762985,1369148820220284464,3109210742304412190,11174239478294196227,238939625306845922,3113714345158259459,16225892088471745122,979003896546]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_9 : List (List Nat) := [[w1357,w5,w0,w3,w14,w68],[w686,w5,w0,w3,w14,w68],[w24,w5,w6,w0,w14,w68],[w7,w24,w5,w0,w14,w68],[w24,w5,w220,w0,w3,w14,w68],[w56,w24,w5,w0,w3,w14,w68],[w24,w5,w94,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_9 : LevelN true s14_T 7 s14_d_7_9 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 436 [16086357819700162867,16799325060862980130,2202791411317808689,3100167465245729426,361706279506674352,194411480005749552,3461019470670922463,2093945141623328526,17356927805533723919,4768741574369813037,3674995719821008393,7052744965916472064,16369235762512343822,208011304682869584,8760705870517709619,3972983231671820318,10837877633653289006,16615576788666821478,10635595025069893122,10530224082877747935,4775251863992644,17582216232092406935,4122001072581546541,13346765091168726521,17428682709747572209,3615820546504727455,15842419160490126299,10441281473093640927,229103103865996339,10462670406725637273,3665807721142301407,13525217838830398963,17740692485136167602,27916549820404525,16111924919797232351,17945595482194483953,4947691558556774701,3312435867617573817,10605407039334728914,3310198726175436281,17428790027603861427,16069691052424516873,14030894897436819986,3311005577510916791,3314406192796722899,2163121099774287843,4818641459327400201,86670650880]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_10 : List (List Nat) := [[w24,w5,w0,w14,w47,w68],[w49,w24,w5,w0,w14,w68],[w24,w5,w0,w14,w68,w91],[w62,w24,w5,w0,w14,w68],[w24,w5,w0,w3,w127,w14,w68],[w269,w24,w5,w0,w3,w14,w68],[w5,w696,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_10 : LevelN true s14_T 7 s14_d_7_10 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 377 [13759023773628248294,9166739955347577653,18191252502968468224,70979411945881543,9179623766065622519,17741438151938743905,16384128860341338354,3112746981218497200,1036077517140038883,10389297546542332211,16599707377276806942,1359808911829581872,3320350707462373428,2534949030433546720,6065774881925180916,17502709999626104310,12910460096826733613,17526125404550278706,6789514256244245549,135423068934050527,12703368158894431745,3310198709034278656,207025052506578836,3310708792102149901,5480319317745599185,2512887843096579115,7134056811539390287,3318923552701039327,3678669996680889055,3310303243490181855,3312312531610185856,7012912968411071587,5404552846609952782,206899556642653104,12745204683775336197,1010005744703893511,1027581800660943583,2190410911463011371,5120108189701253989,17502182652197881614,17533321895769023789,28479504328377645]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_11 : List (List Nat) := [[w5,w0,w3,w14,w48,w68],[w5,w0,w3,w29,w14,w68],[w5,w0,w3,w14,w68,w703],[w5,w0,w3,w711,w14,w68],[w4,w5,w6,w0,w14,w68],[w4,w5,w220,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_11 : LevelN true s14_T 7 s14_d_7_11 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 362 [13202068586017223751,3311400466216525426,17674224220422239365,3129549520391939373,3313614544884117734,3312385628843466709,8207375193034139398,16606599707034594163,16100758854714083185,3904044781184303714,7112920002290134516,2190788356619810422,16076538050249171175,16578948104090400354,2531781734707633681,10821574336774792747,3126306480721157924,2499750868474465829,7882107687257956142,8586960421201921806,7449358434307240625,16092740453599049502,1670263992513154914,3126255594352336640,7355475993293447526,5129020426498732263,1037066198061187302,3117461701183034981,7421983252605578036,16429470104308433678,464679194729065970,8277411909082754544,17430150221719291512,16089218379800671533,13016602205522607970,16072894297169329597,2181061653805087346,3311473034024022751,199]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_12 : List (List Nat) := [[w56,w4,w5,w0,w3,w14,w68],[w4,w5,w94,w0,w3,w14,w68],[w198,w4,w5,w0,w3,w14,w68],[w49,w4,w5,w0,w14,w68],[w62,w4,w5,w0,w14,w68],[w4,w5,w0,w3,w127,w14,w68],[w4,w5,w0,w3,w14,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_12 : LevelN true s14_T 7 s14_d_7_12 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 460 [7238647093512943204,17624606225795824566,338969978507355949,2181242321872962736,17624324717945574111,5457153976614717229,8277350348752903198,6805925573555279,6072968189296985670,5971507308937561102,3054248844152987466,195839190140903300,5408370359970082836,4048160687612971891,8277405307154399460,17369896141696794703,4640438809585735725,288559314918973479,16070957689641240083,3311276321834666114,17312085458417480885,18015499099121453,7449121106758075396,3312736671357938547,7365179875603310248,425383968480132713,16087001764522549104,3310158382836483202,4697583383045609160,1434446995459858323,1506020758628019809,5508710558340092993,4683840566809690847,5971503774047408129,9756123305200869651,9378776236243677623,5425759252923482384,5425543623141720799,7176536535230655988,1982392300944963147,5404347238014300161,13840778675171859456,2451755759698259449,74036038009380960,12694285251951726096,14123351301060307714,10583284316473855497,3763015169]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_13 : List (List Nat) := [[w253,w4,w5,w0,w3,w14,w68],[w269,w4,w5,w0,w3,w14,w68],[w51,w30,w0,w3,w14,w68],[w553,w30,w5,w0,w3,w14,w68],[w30,w5,w0,w15,w3,w14,w68],[w728,w30,w5,w0,w3,w14,w68],[w31,w30,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_13 : LevelN true s14_T 7 s14_d_7_13 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 447 [12875903493469570658,3311433112503975954,2163047729027482457,17415443204715252701,4505936557106477,3318537646308708369,8612981139147494111,4921162443172570699,519234360205349599,3311187739676030128,3311481988678619493,16103547360537356406,5409324727153244018,9884822713072692720,10583346071934646351,13732284237874180602,1886440483437015266,13016211314026128095,1970938303002816689,8803958588599345887,16072109217437376283,11460265942960880290,12735795875096555964,1958486064028593649,5184965742796324255,13308945568978026143,15788312601640513009,16072251341010612959,1057698160256859314,11654666843307577627,17416351093099573983,7489972875258694701,18022028710826704667,14041971897677896583,12805918330299740597,839176940429122464,10100994223756319674,13641155505642158859,14042118886618966946,14041972583392288425,15865609375238191787,13448507951356513450,11604982364415114160,3255536010345131505,12267011514706278923,3310456729458155719,15195041467890015053,1976286327727539349,2208966000180849211,11325986546866380571,804883174952118811,8124695054822091563,16081152550570734266,17343850007533525714,3310345643416992308,15937659340684463037,808097872310624011,13528763663559735819,12818052796692442608,16347797315025498544,189672947]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_14 : List (List Nat) := [[w31,w5,w0,w3,w14,w68],[w26,w30,w5,w0,w3,w14,w68],[w30,w5,w0,w3,w18,w14,w68],[w28,w30,w5,w0,w3,w14,w68],[w16,w30,w5,w0,w3,w14,w68],[w16,w5,w0,w3,w14,w68],[w248,w30,w5,w0,w3,w14,w68],[w248,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_14 : LevelN true s14_T 7 s14_d_7_14 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 502 [845281637103745979,16096062285302051663,13045619889074300642,2357883854450979504,13522870278726214367,13520011396569021354,3313169580573830074,17346438796071329742,3310412768405552685,16114990933987221279,13182844659152499954,11470097547997949424,16072149899234964191,8637673151181585650,9219676627530624506,1945623144719784718,8143598230605238711,801708834702193463,12733772931884232935,14357543716935921841,4666538438846968246,1950126770183024116,17655200479437711206,14974401767558307901,11736376723472826304,4463261568448323445,11546658814679894656,17417583863973485339,16648729386367631421,278954972567958192,4466675499186273790,12747170580594825985,4907741735087370513,8220159424365442827,795812339323367863,12735287028115157431,5854100859393192368,14347185548854288140,9312871903027967840,1669443964336517351,10772459275601133041,2395342274100136697,16118732642506235767,1431993648428250129,9084850963117181820,16387592927476914974,10615917684462400176,2369785340764533219,137138916483989731,16365520196388598558,12831087403288641010,14342744471538365633,13024893571136844208,4463547380967518385,9345288351203922337,17373509746009777119,16076458735694529085,5484001314575856931,6363782259354837983,5433703672668479243,12775721698661502483,3320491147334339600,12732151911658628063,12843686806903816624,9302215551410811320,7591088896597784]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_15 : List (List Nat) := [[w30,w5,w0,w3,w14,w68,w607],[w5,w0,w3,w14,w68,w607],[w464,w30,w5,w0,w3,w14,w68],[w464,w5,w0,w3,w14,w68],[w255,w30,w5,w0,w3,w14,w68],[w255,w5,w0,w3,w14,w68],[w30,w80,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_15 : LevelN true s14_T 7 s14_d_7_15 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 468 [16108300503914881759,16091429573307004626,2387538858210296595,17357243628014107410,17429478380748765741,3737753575022592829,7827558740854521329,16225095143861065580,16221407174804050608,3108666676221976865,16092274002581696738,3325965359617275443,16293466060184171487,16330964785014399538,12758178440567202482,4465901442027295937,17348179348230443459,13957204167661577021,17296948528359256340,17373517500026413117,1949515140085515325,2457591104748456715,17384984325083438625,17519673691224548413,16149363877923140669,795759574889143825,16293462573192180251,8891299674218315254,3312312531610155935,14430623334358035117,16103258042884439536,3110715736076761923,4285165942844889883,5425465626738220859,1379191659020620767,1708572758180229403,18177618240784752507,4467082507526591549,12761817324853649396,3103738237237321489,13079926174610127739,7229367341018332659,7295254518847288966,9417784280058237617,1707210706753102815,8868004456279028043,6043614419260620273,16105180386639606712,9302268272134371923,9355451905721318904,3737724030712816607,16107119256478282260,4467521212694526402,1431934940920143664,17455372997567242940,4466801033770562066,16073456879815155701,17381147917821014371,16518627718046237245,16093118423259749279,4465428841950475875,7196671106871451542,17743617811820199420,8349417788973020127,6286449433382436338,17902898646961517535,13203974778435639101,16662740103100920799,4463212224826523121,24]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_16 : List (List Nat) := [[w30,w5,w6,w0,w3,w14,w68],[w30,w5,w0,w3,w44,w14,w68],[w7,w30,w5,w0,w3,w14,w68],[w11,w30,w5,w0,w3,w14,w68],[w30,w5,w220,w0,w3,w14,w68],[w30,w5,w220,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_16 : LevelN true s14_T 7 s14_d_7_16 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 473 [4911243508464591583,16347879274897163291,2584915786568446843,17810455283638333449,11736167839367655709,17502977131811168121,9502332918771955773,17763286925368682404,17801355455069386813,1031581649452439613,796680509465688587,6171438543021939603,16878084077744683531,839687833436006385,1054097020109078007,13189770147075972875,1994958153965911536,12256895964998046687,4463525972925387743,17969844148043119177,1223039105075079485,18213043596382120747,17419009426469124413,3313123062157449533,1034353330252484522,13754802357289411295,12683464156843305264,17370226399722413556,12281614659336251949,15653945591853563383,4463269511838995423,11808170054836598538,11808169347094560242,3132071287954298708,801212433692587790,1696236318032896991,809053259008982513,12050225277204394214,16683090000893342671,16648535319108036512,13668900643127574000,11724376347047211441,3310341099433433899,13057025054596155902,15792746390264036849,1990785316997488411,13358766808721251291,13592953343427260861,17370870492686152113,18031834224259689021,12804212986138718650,18281153083241872881,11935301159228267303,17344951767531133739,4463552131980009005,16446567157608684497,13423891274326522395,13464596367000330146,13671481143703100333,6574682729520709104,12961213758574080991,12802394474142752632,4465979003730386705,18076109676742572729,16072289338622208829,451]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_17 : List (List Nat) := [[w30,w5,w0,w3,w14,w323,w68],[w56,w30,w5,w0,w3,w14,w68],[w56,w30,w5,w0,w3,w68],[w39,w30,w5,w0,w3,w14,w68],[w30,w5,w94,w0,w3,w14,w68],[w30,w5,w0,w3,w14,w68,w485]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_17 : LevelN true s14_T 7 s14_d_7_17 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 449 [5306747049253911051,7151136472405093012,16864606922826464011,7196518707469473008,16077465543371520683,11800521360416678595,16121655989343592647,8952582955413321155,18136191320354320801,1953167143428893572,12761446384535650487,5887860511747059888,8304057972435488949,16221386121917226763,14551336810832333579,13732564930270739962,14114030178359177648,18213646556550938106,17347518177408179261,13406439816966110269,13809126120973122466,805368012442779133,12775935823404940791,11944354403228187568,278953845283020709,12840852204679983290,16127704707601022448,12374409340868275985,4466368770698633147,4466888995036330600,16115801272887409401,16113103180717336531,6511312119177018067,12515989534012519098,14387379227276141242,15942163353608890272,1093805278632143387,12806042573762892873,12820312443127013027,13750580155022851569,15266960810329244657,4463544297958817279,3312587938807930670,3310398391224381326,306296649040453422,16078047079606782737,2237713849417237571,1715624254678727723,4467399166885117820,891217907625524231,4465176360058807263,16117888259884784526,17419048008300755939,12267233105792392765,17713747140489819103,4465901388708166717,17572781029983510510,11604420807933759665,1274837613320342101,16073546431009649631,1202990043413222643,11723198664384175918,4463485872756547854,1950480017641967983,11474592455451426289,17]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_18 : List (List Nat) := [[w198,w30,w5,w0,w3,w14,w68],[w766,w30,w5,w0,w3,w14,w68],[w30,w5,w0,w17,w3,w14,w68],[w30,w5,w0,w17,w3,w68],[w30,w5,w0,w3,w14,w47,w68],[w49,w30,w5,w0,w3,w14,w68],[w49,w30,w5,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_18 : LevelN true s14_T 7 s14_d_7_18 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 463 [1350866561277039122,1216729587252140818,16244778627078503921,3310446652496494064,284535283331756522,2390043468214898756,16077308755961508114,4463367895062027938,17782113076352638939,839258454122168125,1174860860494972127,8147580034543922090,13448598268278372876,16505306395592117745,9300008018565374128,11705945119400831010,12165312257309836255,4907641224455827873,3127216864408844043,1979107121242518195,3130766385766194944,16076459180804988791,5618143174475087778,1948782519276473168,16073753549667502859,13222654207319570180,18027337082589001409,3126262785993912759,8536203923918337895,2159200309953872311,17503005886572128066,5618135316883261245,17167148977967261616,17358868658676001803,5763493915070545997,17230195048275899460,17631597707585282486,805581138750667884,18183070133088600007,16126332469726087947,17357355767502253316,16136483161932357709,14971948753660801044,8220440936936319871,12889074869384711182,7149305176636895089,16069057041858258459,11464807801982221139,1962996641207410557,16076494408392105932,7809608943849665556,8266216135734910828,1662645754997761835,18216153133082320759,8525663702281043501,17804204831985181663,4464166154981140376,14730373873555007464,2437804775]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_19 : List (List Nat) := [[w41,w30,w5,w0,w3,w14,w68],[w30,w5,w0,w170,w3,w14,w68],[w30,w5,w0,w3,w14,w68,w91],[w62,w30,w5,w0,w3,w14,w68],[w222,w30,w5,w0,w3,w14,w68],[w30,w5,w0,w3,w127,w14,w68],[w30,w5,w0,w3,w14,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_19 : LevelN true s14_T 7 s14_d_7_19 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 503 [3653182544273957302,16126575588350303031,1040544478712147987,4736891505231204635,2584839346978500788,1977274526509152112,1948664241133057819,17349014613008693003,17813972641193636173,1503977390833878100,9157189621964398461,1239458458827092195,8154737682645221928,8823641935621591935,17412006286577236494,16073133738319407933,2656862431245049843,16100587686719502194,5417251008170327556,4629129714018313457,1950657740256888323,2656954551478930929,3310956439683784469,1346905533494518091,16139561840607693867,1266160144913136339,5618245893018148634,1949514109300033472,16076765310299033073,16132542513502297380,1225909224030158628,16076180738630815275,1014212473707237940,3311350030996017435,16228270542814394271,1014575652072788512,4465310500482937823,2193568844584574732,440051909980263647,865166533117359327,6002729446896773931,8308567594509277969,16859075898561465356,881283717848759567,9378764932629000422,16077463439518266991,4463288798957075571,5858610323284811548,13024886079650075871,9344999235741921457,3103738948738558796,17877929548052543505,3106123763151521085,1953175415415577420,1990795661713817073,1503950605235195403,10614404997113908758,7740300113417728433,1274818434341532383,17848182116042220511,1779730522909565302,12696737094940483342,14114047302267120402,11767341587337330165,1504040579921005073,16254421178046484860,923569]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_20 : List (List Nat) := [[w30,w5,w0,w3,w68,w176],[w253,w30,w5,w0,w3,w14,w68],[w253,w30,w5,w0,w3,w68],[w269,w30,w5,w0,w3,w14,w68],[w297,w51,w5,w0,w3,w14,w68],[w51,w5,w0,w787,w3,w14,w68],[w794,w51,w5,w0,w3,w14,w68],[w51,w5,w581,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_20 : LevelN true s14_T 7 s14_d_7_20 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 439 [15195000204539145713,4464972559277698546,1595363981941530592,8349548469761964878,17780969077341904415,16081816344615409981,3103563219821534004,3103345297396511275,3809940947985174798,16072240769421848860,1232613234963455540,2007761772050755867,13642492963310411280,1949523944735972880,93996909942475531,3110613028977056620,16099826270039052977,4962813824442691652,1948681060956970514,4473976305987033867,13171869908588450783,16226256087923965424,13236848548436528632,4962872902416839346,892924322623315828,1949522372783981791,16085516215534567195,12646583912173866226,8932037001682754337,16071163404317095857,14114064894537478531,1950541413906140671,11839395768569911969,1056036712489895135,13299938752512201391,12629465194626516219,382241230089307359,11769277077540394207,7299760315909361146,16121666797261247711,18038288239877142612,4962862045123818829,15829513142452674478,5619741227783722057,16864621207371791333,8987619584927682037,5618850951512047034,16079625220306637078,11845838844278317924,13256251315840662138,18020983343334276026,6129012861019588173,12197044548377666783,12951619015654896570,5620040294417051296,12297410825275236342,5619056347534609909,5616117239516101286,16116755024418496279,5617806087782528116,16130727471764724599,13239373776648055186,11723637474094447804,16130652851370751199,5619494939253406324,9574643247166578647,1592816]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_21 : List (List Nat) := [[w5,w581,w0,w3,w14,w68],[w1235,w51,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w718,w14,w68],[w820,w51,w5,w0,w3,w14,w68],[w51,w5,w0,w317,w3,w14,w68],[w5,w0,w317,w3,w14,w68],[w218,w51,w5,w0,w3,w14,w68],[w218,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_21 : LevelN true s14_T 7 s14_d_7_21 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 472 [13415006945312168923,16130677508418681517,18076232559777000082,5616877475662290849,12923164850910000696,7515933432408169309,10974694534209307871,14433468928898911730,18340029519816576506,11643176817445042253,5282145758708143327,17840129667293877471,16116498475861903693,5619811598904195988,8826937482171893737,17399653844873422047,4201280817343830605,526351129766755103,8302233789064848607,12823899741652405751,14373700965734674663,17600442135697619658,13088832109120788301,12271733628400989804,13606131955467527391,18211612274311238386,5620110665587546701,17344733791663160570,3102543314479160141,12759741042583612365,14643302133119274492,8885033259578482684,10037944250008063435,8421524755218222111,13033269664382634866,13597739170498131834,5619846784134660596,16072306930825000939,3985115656472198802,16103100814443636685,14186057472807500468,16710938433139714930,16090321293882482593,3130761398000154052,5618095734367178027,11153946901272913804,8206450462072824606,3835154892765273715,12925862123550619934,3675187026327710514,1288045093524784351,12667585578288865057,14694205411151444642,5617973688772052191,10583261406808826141,17560577648671455167,5617313331780994893,1501069852089979164,17955277584027800799,16104113565075471121,15339114171430992084,16085547610679510970,7522925962270575572,1017484621112467275,8868627234342915576,1707281092320105649,5617031844371685150,17875213196082494222,1262331591150743117,8511880]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_22 : List (List Nat) := [[w51,w5,w0,w3,w14,w68,w322],[w5,w0,w3,w14,w68,w322],[w785,w51,w5,w0,w3,w14,w68],[w785,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w71,w68],[w5,w0,w3,w14,w71,w68],[w51,w5,w6,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_22 : LevelN true s14_T 7 s14_d_7_22 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 415 [15370210848153903839,12271728817415677151,16074425549544207583,11736182805974095060,16090884223391186449,1260530645043377636,14632609588694403786,1346905371633906145,2387436796513430286,16077290678491226414,5619618084673157860,18324569515315032798,2531073713614414418,5485653585526399782,8897724052371546802,1365961890063507217,3039350407713354187,15442278337801965041,14649641848441042143,17644843807497395728,16095669290210569716,3737726149133518580,2533262554657263140,135405027452986918,10326175465510920478,3167402381968798943,17637119645953679390,5617030760245447213,3192476767887875959,1573127922869281249,4192276160703624415,5497816851256462353,12138573045849453791,26458600023979231,14662795836454405599,5488564410218907103,6769280079348425003,14389797815530156384,3311484154239073044,5488503421383524682,6769275352089014604,17562074678238591872,13059163820763357277,1279125615394446835,6770245072279373279,1758713612038851568,14179602522067441119,17402666601294381748,16105740742091153757,16083330198350050772,17525551591194903573,7828627503297025525,16069121981763761934,11736132631998986245,8508952461544726137,12111832038988177166,6771749039665705191,9013355551275737009,46352176607]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_23 : List (List Nat) := [[w51,w5,w0,w3,w44,w14,w68],[w51,w7,w5,w0,w3,w14,w68],[w51,w11,w5,w0,w3,w14,w68],[w51,w5,w220,w0,w3,w14,w68],[w51,w5,w220,w0,w3,w68],[w51,w5,w0,w3,w14,w323,w68],[w51,w56,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_23 : LevelN true s14_T 7 s14_d_7_23 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 482 [17392324956365629963,2728994067877879290,11794931510512312225,1043281123258579499,1221643039477199082,13125142233898011514,2729043239355178492,18062572372931508905,2728928611701604957,7407017714388426670,14670796147662075359,17678193215399976806,3802409238453803085,3110598610740623225,3701380330375573775,16092309186627778015,17370229135105635893,8838051448838348560,18029562507277383135,18245735189934224221,16126250475727610717,2620520312552157253,5034870751869820407,8315397901535368565,8824569460480279479,16102466939599052574,11843887678630000709,12996819697560652663,9026866281441517434,6166255728091442348,5616240384621693403,3160278296813690798,17418413175620709339,16126251575155614813,2692579823380639829,18033923572867915690,16133123077731997021,16110886563161810773,6772382358967286357,9213227246764285909,13089052974495215026,15802566651591413245,17646474900496827615,15792907545378512717,13464546529005970106,16121608337528053677,16079642810950578277,16101888052365751141,16075710880336967269,18055315711137356133,14293856453511512925,17752625019664883194,5616240586319230431,13522783876284283559,3144274888736553914,12266573167361056571,11725732160767977995,16885505708691159595,6771850066838117873,13455409188478614055,8493689347919797755,13440814905287990774,3144274888736551147,16072888938267347723,4940612480889912436,5619618081988803241,12745944215738245039,9060756327152614320,16073794974955064267,840706316055591541,17750339467819034079,13212992478382122077,18335807573996631519,16075702157518567261,6770183333614580357,109436760]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_24 : List (List Nat) := [[w51,w56,w5,w0,w3,w68],[w51,w39,w5,w0,w3,w14,w68],[w51,w5,w94,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w68,w485],[w198,w51,w5,w0,w3,w14,w68],[w51,w766,w5,w0,w3,w14,w68],[w51,w5,w0,w17,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_24 : LevelN true s14_T 7 s14_d_7_24 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 461 [13487055627333909435,6507812373372058783,17988748927443891423,16099328524294289997,5617946825388324820,16121527269037095903,18282175630300542853,18052080526889027677,2127352450665396317,12302619796601472479,18067223148627737275,18029562159385190749,11643457642960700253,5286649362630481375,13228725124111635935,12197043383542995885,11798292891171681210,13671374633027906347,16086472733174469037,10799381341387225973,17882377675501821433,10799571836947783554,747034132385193469,6170766589509006559,16492042267314459871,16109363631529189158,6771094659276459013,8939931076221329178,11952495387609600270,16098783134943673524,6771344419000808277,11952459256658517914,6772030515068952059,10799376123874893748,18019361249163697648,16139315562921581149,17378086877266833589,1172073165913537373,6583683536286458382,13105218411063219537,1054600061504237847,10042448214990364897,13105212799665163025,17423122873546301210,18353821125123890013,6769127801809468253,8199673664567947548,4349897665012429025,5617491282908864273,423072428667977769,16278874316681371408,13952453555484253682,16238957647340894922,17853922205157512609,11580261644491197533,13439348291577881946,6771909349952561842,16126367696911982508,13933567773268291013,11647317850202173930,17602687968274923969,17830707761194547533,13198781696620637773,16103216951158840178,8578616184882986693,8493538781377148383,2116112484460818895,17815498994494561783,1642531534949725]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_25 : List (List Nat) := [[w51,w5,w0,w17,w3,w68],[w51,w5,w0,w3,w14,w47,w68],[w51,w49,w5,w0,w3,w14,w68],[w51,w49,w5,w0,w3,w68],[w51,w41,w5,w0,w3,w14,w68],[w51,w5,w0,w170,w3,w14,w68],[w51,w5,w0,w3,w14,w68,w91]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_25 : LevelN true s14_T 7 s14_d_7_25 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 434 [2025658094515269111,17827324198670726367,4499383960952671565,17829009832031254315,6771130557421550941,16651798931053485274,867837865899154928,7832684776087077087,1043362726698868494,13817807197850446643,805581176192369842,14030600562412420215,16124115905805271743,14675496014658271573,16126209164418867066,6772241618679151317,3112968867594756045,12889068155366785718,5616931351606357873,280594779860952587,16102354572545121776,18162593804274270100,1958486292154937623,6187793218546859423,6769727297745187274,6769725937742634766,7113282667103956030,6115744942770317099,13033267750681821642,18071478370896930657,17647121436468781149,6773104975899221597,2066058121980208994,17415895742054003431,13219021715874464923,12447055135259275268,2067407301894888954,1576008592980336113,14659926932911422653,6772483540506271223,8322579947254570910,17525609850653556959,9143960764597915229,2887148625882768863,12751343622892468098,8211715382039361522,5286660151593623031,16102358012378719711,17651260017805751029,16694102712676474717,13897849733567836433,16072903638490412107,3485206540612286916,17716904704363027953,6769349348642874903,12766330642960945567,6772962901626846386,11609142803056418649,15411103923683941873,16072816070630034296,18401128767782067701,285240817]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_26 : List (List Nat) := [[w62,w51,w5,w0,w3,w14,w68],[w51,w222,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w127,w14,w68],[w51,w5,w0,w3,w14,w68,w176],[w51,w5,w0,w3,w68,w176],[w253,w51,w5,w0,w3,w14,w68],[w253,w51,w5,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_26 : LevelN true s14_T 7 s14_d_7_26 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 383 [1378222367945200403,12876143650601885459,17357279029118476562,9156223134915977325,17553146734308286228,1306291502991158093,16102380633167527694,16650007793538826085,7407029504383540721,14627850391552263903,16088225721307012966,2946725801676389012,15055839079013146400,11560171438343138091,13866014834686675729,8638025018806094795,18212017994160217759,6771104279250798429,12803981618056650542,5407579463272344561,5488564692784648267,16114818308381940523,16084709407507590918,16126120017700712885,103003216704042197,16073935167358951291,7740487030394449942,16293478766692046047,12788852254212906480,17378004143409144503,17644907733048064813,16128900937433158321,7924529805559460981,16117465377789317425,16073653695502449381,10028937895959466518,16595186716993998321,13033218644924990687,3106945007408257743,3103309919750794001,1927617468660841153,5502861556244209454,5867620827883811148,14632601381397520145,5483439170231211743,10727304982713932561,1950377557435997453,6772945306114437855,13105379661687676759,13717395797708876818,12760035719555969505,1648231074475617042,3310675490703363612,5616944072511844763,16094543432722472950,3882010524079800516,16229668974715231728,5]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_27 : List (List Nat) := [[w51,w269,w5,w0,w3,w14,w68],[w336,w80,w0,w3,w14,w68],[w161,w80,w5,w0,w3,w14,w68],[w751,w80,w5,w0,w3,w14,w68],[w262,w5,w0,w3,w14,w68],[w1223,w80,w5,w0,w3,w14,w68],[w759,w80,w5,w0,w3,w14,w68],[w1274,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_27 : LevelN true s14_T 7 s14_d_7_27 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 415 [3108067273025763451,17560585184658846385,5618259247053728077,17901911813017957022,1648051568558944605,18062097384611903422,2801180704543076717,16227153315571301553,16695153053287935472,6727804473209871856,11632218401009886687,16335724490520650417,16144889122318720528,2573286977303637489,7935379789889087199,1812381195605386975,7921981975755536385,1932728105276668082,1736164147946204698,4268087733329846030,13954422694940124895,11575570533377241511,1711826590429624031,1736300697841127841,16116776877714300686,3103569556684251702,3558232045763039921,4858804423023784161,4465566605691392689,7164657818450387222,4475033688122551802,18101901645279999711,6991242294761472877,17356937878260080400,940970866168099693,1736193731713931648,9489102969436888833,9286475242575627440,7924106006904257450,1612571535292700452,77515428260747280,8306572076353534736,16362469367883203297,16376335039288529744,3113735783758196208,3683383611938976233,17501865600927469113,197616952429]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_28 : List (List Nat) := [[w248,w80,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w760,w68],[w218,w80,w5,w0,w3,w14,w68],[w873,w5,w0,w3,w14,w68],[w80,w5,w6,w0,w3,w14,w68],[w80,w5,w0,w3,w44,w14,w68],[w7,w80,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_28 : LevelN true s14_T 7 s14_d_7_28 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 434 [4299397532738943768,9331765954030372016,4773238230443196801,4465285507806495457,1302298144623944006,17962289923687113003,16124133491886498925,16077647122160024902,6259755082847686742,5002922315514998257,6780084445097582897,17403247627128086827,7923159970607551853,5483151742376904805,16095328610031245329,1303842773143526995,16073717971617493291,7018315973961578582,1346941402234090257,17298292269275750689,12803940821909615981,1954031547272245424,17861588338054420191,4648842034143102573,5427946818156933936,3919176430989533013,18434604934608004063,8103993826056058221,1010126215286449119,175643026318780127,7921891590365290514,1010777012579655750,16589917791780759263,11912432704098481072,809403757953655125,551237814560406135,12287629554071767664,4283969527277206091,14298360053407311583,7924666984903342250,10995000354823093222,17634583217332497227,1318288563976795757,17677947957671855282,5419628837392311149,1114576508845442783,504527469487715505,17632567666896924842,16085578816816105325,1327621086082678]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_29 : List (List Nat) := [[w11,w80,w5,w0,w3,w14,w68],[w80,w5,w220,w0,w3,w14,w68],[w80,w5,w0,w3,w14,w323,w68],[w56,w80,w5,w0,w3,w14,w68],[w39,w80,w5,w0,w3,w14,w68],[w80,w5,w94,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_29 : LevelN true s14_T 7 s14_d_7_29 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 442 [9758728668025259269,10911642319743791792,7921834020888342000,6171425785832472759,5106812816147757882,542188938097374139,56134400619841294,2801022395271182047,2195187137850871221,17373498158981017080,17418028450083460390,13671417399962748013,7196635922554863026,16115329584520347066,7923153936788992390,11927465873672981304,9765738175472787338,1760337387045029599,14442476136743595514,13800964297494202079,4943357712377985955,16116143618140270777,17431773986703085718,13414843875037197885,11706790203634625442,11715796925929850591,7924729001597073930,13084891696028662601,7924666983074625699,1771848767717439609,16337858478991179953,7925093856958836208,10871594962683747096,9308543365108129676,17352336851284141791,3953972608511610637,16492151521295287448,16124643620802961585,11972502656544128355,11639235716146816735,1904442816960491002,17629023233434101471,16103304323745667693,16107776426020329638,741687569379207590,13449683121543491002,5106830826166114979,12748254849097905087,11813991510836190883,5960452612082607839,1217405847550120235,12766330657542782990,2261896816103389202,5440385832695308577,16108714919025485535,17559536801048137382,1765719609230563949,129]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_30 : List (List Nat) := [[w80,w5,w94,w0,w3,w14],[w198,w80,w5,w0,w3,w14],[w766,w80,w5,w0,w3,w14,w68],[w80,w5,w0,w17,w3,w14,w68],[w80,w5,w0,w3,w14,w47,w68],[w49,w80,w5,w0,w3,w14,w68],[w41,w80,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_30 : LevelN true s14_T 7 s14_d_7_30 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 512 [11724324589096037873,9338232906957990677,15379213841615157393,3103181214240746264,8349528662487079450,16090086095634660368,13177377164465242550,7924184072173576067,7412703357593640921,12287754680963582884,11720300316165576415,16234222586160461535,83247191453511968,1018115449536194306,17365898855191761121,8349409899500909117,9718491429493284369,17342075670425427883,12877246173573135213,7922290115015590306,12445380501335712498,1031784081281365727,4463315177043132641,11864416146660921639,5328003552438129170,16071112944877006324,12911835975015141046,32003368433315313,5133526829267859243,16139614569863635063,6299955344183328966,149182060283016927,8349740152023444976,3953954086772829680,17632549440013153466,16090110597475804525,14371350445528847814,16090232254436865215,32286826973804230,5451544538649588919,12699145929713644730,21243418798420196,3082396756042434271,9236936781335106123,7923803042997847775,338017209394700492,16088015589751259760,17538763445727595318,16086380626543886909,4464883484195848022,16071489855105824631,16172442509197052086,7016912468601236976,14783957803121637451,9224696612668811851,12682935756121051723,5408370925759231044,13021127938872208883,16100377247168198513,337976052984100198,4426463076857857759,78960351]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_31 : List (List Nat) := [[w80,w5,w0,w170,w3,w14,w68],[w80,w5,w0,w170,w3,w14],[w62,w80,w5,w0,w3,w14],[w222,w80,w5,w0,w3,w14,w68],[w80,w5,w0,w3,w127,w14,w68],[w80,w5,w0,w3,w14,w176],[w269,w80,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_31 : LevelN true s14_T 7 s14_d_7_31 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 480 [7001798567422871586,1743738468886590134,3953880282094895384,72622749846991550,16069450403085812666,2307162452541769174,17356733190618218784,3126255761661827099,9331747007049674855,193670669735653745,16647299949978939505,7452877833304370672,267303230609321456,16100499547697934353,3108241447618808006,1328854183521161505,17356610052045854431,423626511662194204,17798755379479380449,18032369399822263917,15483217700498401901,228323909017035107,2452781803294076947,7003454221329500168,14356895145104781326,144197686797607425,9297699126376562706,3103745094427159372,17875544670270393880,1306357750416766061,2456854656367344552,135405029315148568,1227760666533761041,5629345464730906896,16604191468972745394,6444086497057928927,13649831828640999135,5579380068031926562,12788842056881611376,3103345284922151602,9240166550145538062,3303072604538462027,16249129299020489090,17443023033856090496,2416200476191195757,529]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_32 : List (List Nat) := [[w269,w80,w5,w0,w3,w14],[w336,w5,w0,w881,w3,w14,w68],[w336,w5,w353,w0,w3,w14,w68],[w5,w353,w0,w3,w14,w68],[w5,w0,w1281,w3,w14,w68],[w336,w5,w0,w3,w14,w883,w68],[w5,w0,w3,w14,w883,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_32 : LevelN true s14_T 7 s14_d_7_32 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 457 [9344831449262160664,10292659718498465713,10364717039146079967,2192677664952546487,8899796699269983735,1734196984372795416,12788837219842813425,17848182113403108116,13800963553881712237,17632937103141268979,11719863636713012333,2356014197000766076,63633284947185170,16077289792700080032,3133426337069376998,1332623426436903602,16077885983639348642,12766317539888146662,16636048537671573778,16027744717407940090,17294432983322182268,2314331032400162413,14394262507244973554,8939671417080392471,3462741593700440000,16082463081789257439,7923510558399001590,17789094755611107183,11723480220004478457,14946866672489701381,18405647588404456954,16068852124986779594,3494215113884238087,2203676247601479152,8318679761479184611,3835154892736037233,4481084004382619934,3906599856364718047,16393241127168422699,16636051970423055138,16086330241511251747,1013913311950874887,18059572984395510059,16297967058551492205,8897749129471600564,8869759959736260529,12788950991860380027,15023441042714206738,107522375412645360,17516714610620700639,17939771706775519613,1720131453518700925,17512836347681300232,2451859793842188669,16103498071616196128,556109557301300503]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_33 : List (List Nat) := [[w336,w5,w0,w3,w92,w14,w68],[w5,w0,w3,w92,w14,w68],[w336,w5,w0,w3,w44,w14,w68],[w336,w7,w5,w0,w3,w14,w68],[w336,w5,w220,w0,w3,w14,w68],[w336,w5,w0,w3,w14,w323,w68],[w336,w56,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_33 : LevelN true s14_T 7 s14_d_7_33 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 482 [11416046760119164690,17357571774357832194,2383161951390961789,18077868894863618578,17357632598343610749,13846280899981869693,12775615950175144724,14177696781509641410,793971787211600148,5815544456933353439,795759796856282891,16078486728383913755,12900106475736708391,2315415015768584289,3108243182262688526,17445673450658605023,2873158564709573245,5773653644261263881,567184343955428645,504451136170756876,11532243642157500942,12549244981840371757,2314911639564920799,187187877816168450,4320886448752453122,16072511299668414048,76327182656340263,4025986222352683168,17312819866499948547,17669836856789237776,17294614248476861309,2801119662369178493,4026116353220619701,7922627232395394555,6156453628566510510,16176351214607070943,13669196428297696479,12880074894036827570,5179099621073223101,2629524738122124208,4935376331824684845,9076521122352416735,9077365549868506996,9077928499758365188,5179109326270750660,18081510435341640639,18376902045334101869,17677285644374351693,9075855052110431613,17431810366290668325,9075574122594587517,3245417522297036597,9077774689846525434,9077101667062112101,16080762035476013717,16078047231003900759,7924354985578331366,16523264994819685218,18405647588406488560,12632016515161101385,5179063890591066635,16536648972633968048,1620717550620858335,7092590982791159586,16096848015106489258,17611290292990419015,16102196014967903869,9077682208918861927,208134070]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_34 : List (List Nat) := [[w336,w39,w5,w0,w3,w14,w68],[w336,w5,w94,w0,w3,w14,w68],[w336,w5,w94,w0,w3,w14],[w336,w198,w5,w0,w3,w14],[w336,w766,w5,w0,w3,w14,w68],[w336,w5,w0,w3,w14,w47,w68],[w336,w41,w5,w0,w3,w14,w68],[w336,w5,w0,w170,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_34 : LevelN true s14_T 7 s14_d_7_34 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 471 [11738207995081651538,13349964888151905698,1054330448170286577,12518329302634867499,12715878322672373290,18428653411208478371,5956609889074616189,16079847241633769413,7922415246639244071,16069819695064289906,6304463642911704183,16068890094441813983,153301480328000343,7922262194524747743,10555402173702372466,3100692352657952800,14029130939259361247,1711504267000032023,9077418323604283772,16072352970032275367,9079107177347415415,9790551252919639816,11852893708101853186,7385327690922163706,12836534229819449098,5828240808000760658,16308235682789515858,2318834571819033264,1288097735665810930,8538256121678389278,190648798587002378,3103579044260475394,18043810420258644267,18014434941477746813,9835283381006009981,1035880724659700912,16071402991928205104,17496596867341887271,13817817505741183101,3290591869642240002,12669474385198586,206189075572164575,3244388342836332511,4632803651607234527,11636721128576155120,11735486394134430128,3246570727619984890,9075544927588941296,17300997929912041544,567174277749549437,1657889838256492034,8174561273945194519,4025987184860274177,18128815887355469576,9075562805355086050,57528]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_35 : List (List Nat) := [[w336,w62,w5,w0,w3,w14],[w336,w5,w0,w3,w127,w14,w68],[w336,w5,w0,w3,w14,w176],[w336,w269,w5,w0,w3,w14,w68],[w336,w269,w5,w0,w3,w14],[w925,w5,w0,w3,w14,w68],[w5,w1266,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_35 : LevelN true s14_T 7 s14_d_7_35 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 377 [2387518195250899746,7937073235446193966,2708879227569187627,135405022717354498,16200149279382241566,1133332467937476080,9075328436030398254,17472692761152062016,2499826625042108797,18053099095135744530,11060261114116994941,16290128534412601266,2500098886255934972,3102456643082903851,9078772922432236322,9075342028961210213,2860597212054938281,16078890886309182962,9402938207653340423,18063753246009372962,16824868599837542781,7922415144950440416,9790582080255693442,9075565347975733768,13269538614722645241,2315121646776016679,17305045454832262944,16103512251880411773,9075500775433433511,16068942967479983930,16071279848546236071,12788831143216482727,16069260287109959703,16137661836995457335,16069538223402907479,12998530034957225095,5992957071407196994,8367723585978265828,3963218744418972644,3473458610555470660,1025879391365398000,16653811438744466219,17357957623402667523,3462760200081238653,135211557130422558]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_36 : List (List Nat) := [[w5,w0,w3,w14,w601,w68],[w98,w5,w0,w3,w14,w68],[w1262,w5,w0,w3,w14,w68],[w5,w1054,w0,w3,w14,w68],[w5,w0,w3,w14,w68,w1358],[w1292,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_36 : LevelN true s14_T 7 s14_d_7_36 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 373 [1028829381887560948,16088935250011897331,1616214682852085671,7229515332617254656,16083273461253665876,6009020519422312887,1023446325529621604,9075962153328162783,3112744782613454939,1022895682643112819,281254104688510864,3738068269374452510,1027630154085031726,4991756092037051435,4903915551476495941,4913959956202659872,173071338261410227,3761420503537173360,4159037972446118723,2177847291676928782,16072847011841769959,16072849781039184567,2163017075344489655,4674791268870391267,3102455341521182227,2760183349602616323,3693004484510098726,7085114744505512738,16968986027160892386,4483671061446177763,2535746351040280543,1305501909537866777,4477867279527391714,12986207759626979]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_37 : List (List Nat) := [[w1243,w5,w0,w3,w14,w68],[w5,w6,w220,w0,w3,w14,w68],[w56,w5,w6,w0,w3,w14,w68],[w5,w6,w94,w0,w3,w14,w68],[w5,w6,w94,w3,w14,w68],[w766,w5,w6,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_37 : LevelN true s14_T 7 s14_d_7_37 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 376 [5787232037081624640,4674807140053963616,9502366528725639936,4827913640698306420,3675834704417800222,3205990733261869792,1576075417722656503,16520969494592895289,9076042499089294480,9076252128554792252,17358356573497262156,17623875535009823869,5072235807312410613,1037012348129458534,14402230736762786617,4464357039970796697,16471165518017322856,16092503124934190224,5280851852555867079,14950763150561969216,3472335158576264535,288482191261972038,1037012105500565508,9078350710747034416,16072872280203976588,1031357689917036231,12889562159176548416,9079195136998444532,4463163085567314701,7412654210805635960,6197522760952331780,144746310835044366,16089954507686403870,3314901446733116375,4469497033224738783,10195572197301934047,17313772650686730325,16509645109608482877,16160006316564168704,7]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_38 : List (List Nat) := [[w5,w6,w0,w17,w14,w68],[w41,w5,w6,w0,w14,w68],[w5,w6,w0,w170,w14,w68],[w222,w5,w6,w0,w14,w68],[w5,w6,w0,w3,w127,w14,w68],[w269,w5,w6,w0,w3,w14,w68],[w32,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_38 : LevelN true s14_T 7 s14_d_7_38 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 401 [16660818579130126819,5828593959515332099,5972621804777107683,1036918944592618323,7394204645409555171,7137753945617563124,3593664988005785390,7924032270888541764,13249366091356373078,17502116009823437638,15555151686346497405,8318680234148306492,3834026794640502814,16367175246730704142,9074911893588665171,1039724442545217645,7987097682641314272,14467390747600142,16103046936949198659,14640059095481877,9075190862899720707,8277341107811578042,5406568595147865590,217088571667055360,12691708556307460168,5901931391915855360,3472283936444303327,16708106130875790902,8646152565288803842,9512983258732947423,16708167204464701504,17294719832446983989,11308761306590359165,7380827437070213599,9074836253435775744,14807259294252277915,5958795630328930048,4465929458715863854,7922089040431606440,18031959796091595382,7950636176701368231,10267628696396883935,16117958614580064998,3914123125324775]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_39 : List (List Nat) := [[w56,w5,w3,w44,w14,w68],[w49,w5,w0,w44,w14,w68],[w62,w5,w0,w44,w14,w68],[w5,w0,w3,w33,w14,w68],[w761,w5,w0,w3,w14,w68],[w5,w0,w3,w55,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_39 : LevelN true s14_T 7 s14_d_7_39 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 359 [4604894956709930975,17430354966466878532,4940645568894148477,9502325963726774105,7924719465590546349,14165329747843611270,9077387993684631445,17861063186126427215,10339684970657709558,3788434629497184011,220231044625426835,9076605140420261855,6771135917503669902,8073096916984258386,41728106843903542,18300341070052450148,18410134737552600957,10229529188374909843,10441201221986390784,9502347178985613636,749531834498801535,16111989833187098096,2345801774332986615,3342806578101089254,16076476700635627579,6957486417810008707,9393939315365622458,2873203545613084127,9076131347356706222,5651164171176502623,16528783337321199583,1956823793851560368,10228160776008404466,16127546379233860528,16180853686630326309,16136553530648323557,16071976085908140056,1818874471388172824,7412831690829225466,828218015713058732,7054116469230213343,5876619971453122590,16114605003404351711,9074930091980008485,6266723621252999683,9075850770296202862,7208256603239671519,1792276031265628038,1792311215521324936,13947068266418015834,247999881121264]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_40 : List (List Nat) := [[w5,w0,w3,w55,w14],[w1245,w5,w0,w3,w14,w68],[w1245,w5,w0,w3,w14],[w5,w0,w3,w44,w127,w14,w68],[w5,w0,w3,w44,w14,w68,w176],[w253,w5,w0,w3,w44,w14,w68],[w269,w5,w0,w3,w44,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_40 : LevelN true s14_T 7 s14_d_7_40 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 363 [2945265202680979941,6173632306647130016,10228209494230281814,1336996172869592640,2605577792656648415,2730973926614248206,6208457338176200462,16506504151708067406,10228486685347454573,10228271109515645570,16077395358661866130,2190408711432770707,2945196587021428703,5815566648587848571,5412776292596517643,795845256033297163,5815678248873048891,800330515929303819,2356140778378173195,3161143183354079,6430561495740309259,16324969096766498271,702572567066742256,13857671405851601678,16098402055526156745,17337904402118855432,4098004906739417485,12745199385061642832,1031325658439425539,10592719224731201712,4098006303414485506,12757322151661406979,16190686998246415856,795759506116096000,16150474312756759323,6031508333385154736,4290016954917008309,4268099102986737887,16032234890166876383,4252437326694388657,5421009724855529696,4305597321598466015,3321650481934375135,3097017208140347]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_41 : List (List Nat) := [[w952,w5,w0,w3,w14,w68],[w5,w6,w0,w3,w14,w68],[w5,w0,w3,w14,w392,w68],[w5,w0,w3,w394,w14,w68],[w5,w0,w3,w14,w68,w1359],[w5,w0,w3,w267,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_41 : LevelN true s14_T 7 s14_d_7_41 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 379 [3128192718703136998,10824646958068946518,16110099408421969678,8146798874116855864,10657329879354142991,6801724703087917460,18174522258527762655,8442899318756856717,7286263339290943973,3606877587177877989,3899642624731926542,10850377795472077542,1006717104738398694,4674529009025277940,17487733726627028895,16078833629901354605,5302031165391007552,7592621902503691157,4098080400510094949,2634026652363165183,10682794679117057529,13349951296741741030,6768999161216758194,16070934680206434131,2188838338473881680,11048696020311036985,16593874863947452052,10561520134589048400,16076571447823583455,2441265872443316296,3342428358895021601,2532475643701269648,1037343446692421733,16081836712345347429,1049873712709265992,12195170245401245995,9750538879847846111,4496918436106041055,5251084230768283696,5829435717675161932,16072957056437360614,549890977352]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_42 : List (List Nat) := [[w7,w5,w220,w0,w3,w14,w68],[w7,w5,w3,w14,w323,w68],[w56,w7,w5,w0,w3,w14,w68],[w56,w7,w5,w3,w14,w68],[w7,w5,w94,w0,w3,w14,w68],[w198,w7,w5,w0,w3,w14,w68],[w7,w5,w0,w17,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_42 : LevelN true s14_T 7 s14_d_7_42 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 476 [4122560133027239060,10706350734074711636,10655316054414162527,4853842841035824635,6073948845997527270,6430657897161088814,5280802913123492878,16548817540538949406,5281125313578233331,5279033593970373918,3859006919244367134,7368985570924845279,16102436807952800073,4111333688725075544,16521817267345077593,12031728459866281024,11771843812564512085,6403888117767417428,16110582346374766423,16094813512720685400,14139532126510045784,6403852948103625029,472314293122338301,14127327181911922116,5286176241917446549,6648582083881242105,6771970815914753529,12481565816484388787,5278615547839657951,10229298269222992220,7556853867441872694,243873415892126022,4796971958037447939,17632884976506063769,5445855693067285373,5788698432494921951,11044116036392115998,2972488086398651204,3822264015858851891,16072336477319597664,5278470591324970344,17583661500769116169,5802199765005387629,6982424334367211534,16615585488070665022,10227931185931150850,15230601138197804022,4859390006046635487,1625229457104672149,10227728161918156948,1618649025287]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_43 : List (List Nat) := [[w7,w5,w0,w170,w14,w68],[w7,w5,w0,w3,w127,w14,w68],[w7,w5,w0,w3,w14,w68,w176],[w253,w7,w5,w0,w3,w14,w68],[w269,w7,w5,w0,w3,w14,w68],[w34,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w105,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_43 : LevelN true s14_T 7 s14_d_7_43 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 463 [7594758431381533670,16072946385223049790,9166478295756124792,4000179363889209147,10675376069807520084,7167724631983689737,4098013200740530958,13156344269405990922,1966933453248760164,16101693275003388456,6103867336307012728,10229195988035533023,12963204659554082597,4268017215358776976,14172836243058674432,17996555637798859033,6927107186419827853,16112763502734745696,16070944495517954723,1220598685002303608,17611571763939903936,7566892469011720077,16162027113004621923,506197699378308640,14379413129526999263,5406905665937307871,49553034301267200,9572063979822875,49561989653192669,12001518412783521264,7386157985722010368,17831077368393406795,5417980844516833165,17370635207487828198,5250998408302351245,2512870227630224562,266750950464861370,12788216773479848159,16505262583611372468,3117252023954592433,6079279948462159667,16534719880997236967,3348043553102381875,8293534793919197664,4075177615232462900,4836407019534081792,17745835611666713396,17489545044568798301,8565612798965409933,9862846168871301129,3703141157336981079,16077288479515673444,16077886509301151880,3096312456]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_44 : List (List Nat) := [[w5,w0,w35,w3,w14,w68],[w5,w0,w3,w14,w68,w1310],[w5,w0,w763,w3,w14,w68],[w11,w5,w94,w3,w14,w68],[w11,w5,w0,w14,w47,w68],[w49,w11,w5,w0,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_44 : LevelN true s14_T 7 s14_d_7_44 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 332 [10228439301926007269,1960265591881785288,10690974069433082847,3676905795421171191,4578154445432983028,43029503758215135,4842100633350566402,17308522549725792479,2162203194794658189,16226472886164429023,5958510981879308577,3675785424508179054,10228345676542190386,10228486784131719801,16153013795135219097,6771050155635389104,8062883742464542628,12357300148401865520,51947461405150704,229687607761580261,16509646035191989040,8686868981653016051,18036650372954924005,4463595746194610573,898150412775717546,17559541571829423934,4030435415493261,17294852671878113503,9862675669138295437,5109489857240174177,12217685454210563574,5034866817771970036,2181713469746833020,7223776726625674822,6926085052912634723,3523676261169623523,11015609185503404803,16158486190814670387,2114229393]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_45 : List (List Nat) := [[w11,w5,w0,w14,w68,w91],[w62,w11,w5,w0,w14,w68],[w11,w5,w0,w3,w127,w14,w68],[w269,w11,w5,w0,w3,w14,w68],[w553,w5,w220,w0,w3,w14,w68],[w360,w5,w220,w0,w3,w14,w68],[w360,w5,w0,w3,w14,w68],[w56,w5,w220,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_45 : LevelN true s14_T 7 s14_d_7_45 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 467 [13763860736520195,6944553924822621955,11808190075044288479,16437683306751188859,208971590674038273,2176987369875629598,9983903378548897759,3328413505736827107,8760705860255455455,16071381781397401630,793628450731459496,5789844471877534976,2306318045491552128,2160488529802008799,12684294402224098259,5372213861912218368,3314849643926086400,10227739990028312587,8591554222168672442,16589910506236324063,9862602808660865792,10227824896971389700,1009848312624455785,49786275434127419,16071969569565776654,10499256934528163810,13810533564635064543,17419287504767127025,2009151554966370881,1953202752041049883,16076630536309946591,11651298682089878968,11364087293870218011,8565653998245620036,10055971959402630655,2161078811383241691,13669748539802770419,10230411300282695089,13321590033459240875,904660269667159549,11801928205977372895,7822178370901020154,11208888589224495327,12374142314958945722,17558565168159570475,15892630018475867277,10229323110049097123,10228515390267777004,1126701309581193741,16130677508421652133,15842447144601234354,5251094669872281567,18066435360664771503,6741319428244945805,10200081241897537018,18147500634993711327,16135709161343143309,10588500243644284888,3354602166286879658,13321542903578287883,7304258817244188586,10230220419141419193,16072061251109315934,16502752493990442984,1581707430890996]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_46 : List (List Nat) := [[w56,w5,w220,w3,w14,w68],[w56,w5,w0,w3,w14,w68],[w5,w1266,w220,w0,w3,w14,w68],[w5,w220,w0,w3,w84,w14,w68],[w5,w220,w0,w84,w14,w68],[w5,w0,w84,w14,w68],[w845,w5,w220,w0,w3,w14,w68],[w168,w5,w220,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_46 : LevelN true s14_T 7 s14_d_7_46 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 447 [3102505917946194143,16504512368453871839,12735872840924827120,13514732629221302769,2132223465403637531,16133123058568519451,5178890087260338005,13905110133902520784,17507989138087841269,16091236062812520333,13256591173380847096,10228160707288862193,17933280449937334191,13833051566544646589,16094651975012690875,17358343442110435337,802959188674154653,13349955611309378015,6538008102560312240,16086382922345831454,813261786825250057,16116536565172668895,17417613894475290633,11065517979742766685,17992054204357282271,5551213489082319005,10727747966542824249,13742979845318374427,5695329207784189429,16780155329415733156,17754545007825214543,12989306090279928221,3333986547860086260,4733534990320813381,1864284748176955871,1864286947201598790,10231012676593457992,1449591533366468571,17418749394217319748,2764646421846911805,13624653293224910619,17933138612752801547,1269445590291422705,18021680691196897247,15104494515460747677,11381692409684302303,1341496823916727042,4907198742284901876,16076518241459186143,4774342694639088937,6772249061062765524,2629534643373718789,9411947569387529917,10564868717243853023,18098242174073347572,11881232477611606685,260632924556271092,1413554797225303876,12738677128407784948,7225396798341116337,11381075934168695222,16112353461702171459,6432563677381281081,13321493345116331513,16105890387105210227,16088650037283756658,11381723936174215928,4170126768452410129,10230280500277014537,11383159886660473903,3550345667]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_47 : List (List Nat) := [[w168,w5,w220,w0,w14,w68],[w168,w5,w0,w3,w14,w68],[w168,w5,w0,w14,w68],[w5,w444,w220,w0,w3,w14,w68],[w5,w444,w0,w3,w14,w68],[w5,w220,w0,w3,w14,w68,w272],[w5,w0,w3,w14,w68,w272],[w843,w5,w220,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_47 : LevelN true s14_T 7 s14_d_7_47 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 469 [1864476630582533625,17503634856285937136,16109457091675665309,8235358909220630857,2159224493240862943,10033441297192163636,13071098776376330719,3782448959688568305,16780200615467174367,9556065880997826197,11071147477995291056,16111979020756404703,5323003646938422345,3112744785574490558,7156751504765936499,10685072566422557539,16365522387446493411,1022845195755164560,1022697404940442079,4123387644050673200,17307403225077406175,12961318212277453853,7923914623065382777,6813376279521722456,15091866540547577,6476135700905613791,10229031252164211125,2427923322292083532,11381752495133887259,17415905029672514693,17343849634650105245,13409994879142678413,16264549803874972081,9345458895474499056,15149969378318899679,17323622821554680500,13273970616204990109,13772816132443192562,1960576518861411508,5088487828212282584,7378758713802582495,13288397604625795944,6476046976509451761,13020105293272882686,17933065188893831600,11381917563094794676,16617711448918334422,17391931928760678427,16098237781664312125,18073928246400775495,18093738198707429261,16087875999988916637,14239803363866708041,16070987458568608223,17778920360601582425,2854709000247646109,4507528490009197023,6159199507372610709,1288062554772765151,3102455341521179198,13180029962161091040,2988665217077600038,3630520196361686565,5828312001199075938,13509074478965860274,11347345974942036401,8781898004561785883,8781767522219307455,7340615702310490551,11381469129316807097,1955158289546943441,1016418409978628575]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_48 : List (List Nat) := [[w843,w5,w0,w3,w14,w68],[w270,w5,w220,w0,w3,w14,w68],[w270,w5,w0,w3,w14,w68],[w5,w220,w3,w14,w323,w68],[w5,w220,w94,w0,w3,w14,w68],[w198,w5,w220,w0,w3,w14,w68],[w5,w220,w0,w17,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_48 : LevelN true s14_T 7 s14_d_7_48 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 461 [9934696764431053026,2477655042065735155,1019653957092941299,12817277678945960417,6782948933815546033,8781870418306758367,16092820030671527408,11382137633431132297,16135671297327871335,18043073477421750216,16100243281780111469,11384547763561560040,10708984590566902753,1962227640861080031,11381071770835852792,16111801336915943192,13513578072199378680,3135278093428556209,4296707653758650847,9676890796069205381,17850069392287085750,16132173527196699037,5405214550271440449,4998431393636674891,17818456662003808493,4272573939927516285,16780158902795459039,4263112211758550519,17632887626326990651,11382993969899854237,11087714527113502569,10230147416413117320,11913674274969524797,11138666293646717925,17961624828775669236,11382172536896074909,1952202670921948073,16521817082358761951,16076531298160907411,4824452279944985497,15680964522738028017,12136632985798262266,5160560090590889951,16078443957670812127,11382160373685650152,17623321963464093776,11382941678230881437,17917744782476440103,765041700721600925,11383176391049256436,16094349892509440826,17417576859902539433,16072879536577291677,835804320330832104,12865268985406545675,17503413642565991201,11087828136315993741,17990155631466924383,11381075318629444253,1574253340598949128,16124678860072505759,17319129889533459334,15320670486656197277,16072823126475101440,16780224442557250441,795898046173536089,13447179590683195163,7292340565123658169,3715722697111856709,10778684671773383492,11043311486982200825,13031902167921719620,42590925969]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_49 : List (List Nat) := [[w5,w220,w0,w3,w14,w47,w68],[w49,w5,w220,w0,w3,w14,w68],[w41,w5,w220,w0,w3,w14,w68],[w5,w220,w0,w170,w3,w14,w68],[w5,w220,w0,w3,w14,w68,w91],[w62,w5,w220,w0,w3,w14,w68],[w222,w5,w220,w0,w3,w14,w68],[w5,w220,w0,w3,w127,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_49 : LevelN true s14_T 7 s14_d_7_49 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 477 [4698063067133473871,5740365032679584735,11380849435026710436,340383803344024499,6076562030962033840,16089462310814237108,16087906662058160569,10440570570208265401,16111269086880655701,16111501832829466553,10230583920248617842,4843918697307257247,5302313319369448948,11383159514520849913,6144676375777551499,11381793511708374358,11381910853173437443,6769393602234096571,11381470431920004021,4733815694118568981,13671204209481227038,11383571182729123057,7925602931640760811,3718195991728873416,16109851723167676895,10441122524898234825,10707687830020703283,16081402040349817055,16088068010123301833,1607584254130426041,12961151038854519007,16115083199497264639,271234060553243640,8979601630108470084,14546425353303639652,14546361040890699337,11381808649775371354,5313295332790101084,14546507584432372137,14546375642085891581,4735831455176414623,8277494952165995764,15595401897652796924,1864272334357874655,10714666820108357222,13393439849123281225,15699348472725456028,12710389866105431138,1964934889749173249,14114032574495678356,16592191183452069361,16465767460207042032,1029276883438505457,1954237740911548895,2001108902231252474,1953351254880137227,5887859444069801456,17445680181804343835,5888062748066228125,12733212842685150491,17357352989038260449,122079711782987677]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_50 : List (List Nat) := [[w5,w220,w0,w3,w14,w68,w176],[w253,w5,w220,w0,w3,w14,w68],[w269,w5,w220,w0,w3,w14,w68],[w309,w5,w0,w3,w14,w68],[w309,w0,w3,w14,w68],[w5,w94,w3,w14,w323,w68],[w5,w0,w169,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_50 : LevelN true s14_T 7 s14_d_7_50 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 400 [17488567105885245727,16133158297285940573,16116652295698905049,17261731925742037236,11383346316781685215,17777590154507033794,13663357812131161757,11087699407191988703,16092621368997154299,5322021046199473128,17122107125974113097,12253762343493073375,6135399892764318175,1949585512537725723,1053266287317868299,11380844412614447540,6769386390983613271,15176565396351949797,17415668377971596059,12745662727337245085,16852221432688406704,11381697830135418354,16780252361320423246,17617692487384429906,12582487393593233053,6853101321101171167,6769952435527540508,17933321063207722997,16090062524194528767,5016430493373349417,18201824815674309435,17419599960973508493,4119437216867233437,13455364403771303012,6798925406831828898,16072974677790811289,16072961789491324004,5280832619143668311,18296401039676139999,18074345277445500573,2278251931501264541,18005190414361542234,6889932358976249330,9195777567220547387,1683776903631684762,6331958369980202586,17622477540809866739,16085643587110608797,18228846414469659753,10705590606546460573,10707640578798997588,48963131038102857,12901369414006409951,2186309880396267091,4846122973749489891,3955627105882072883,4855810930053830879,4675581813650055395,12948823901159651]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_51 : List (List Nat) := [[w5,w0,w169,w14,w68],[w274,w5,w0,w14,w68],[w5,w0,w3,w127,w14,w323,w68],[w5,w0,w3,w14,w323,w68,w176],[w253,w5,w0,w3,w14,w323,w68],[w269,w5,w0,w3,w14,w323,w68],[w5,w0,w3,w14,w122,w68],[w5,w0,w3,w14,w122]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_51 : LevelN true s14_T 7 s14_d_7_51 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 433 [4340893090075495669,6269073825760501239,6915804161549852446,363347923989381918,6189668074973605360,16114853495064223518,12535177636162282646,783503937050959728,12731106646992100858,797974820368063994,1948692555326865585,1948741101789407711,12685196745123961611,13045484509046542512,17429131815243434752,16085465935481913517,805593338402094346,16099141741603499506,17779342574136194499,6444072084081557405,17373443710841673695,3579792840944394669,13518081408082245306,1936384472378110438,7711687957095230964,10707320068772727232,783409780417928692,16096337818240135357,1936384472675723034,7733286069609803256,795907527767285941,4663954249744429285,13554391348661521166,8493519567138453168,798537770323582453,12803932034406486193,783380791625310640,854840260369100979,12533715343827864287,4254531704395063249,4255430729382158250,10642256863949414203,6365039893269623737,16071951870057493429,18005175731288783937,8466190844845701909,4308148188601704251,13019971809149431870,12732721824540962291,4261015336921575603,16110582161688669682,679472512628664003,3144967053172929210,9077101667113594360,4869680445167872661,5513612745046901654,3250155897883077343,17733732638809170168,17933806493755208109,8952585707233551021,12536458604296232442,16089471722874362498,12537487960186945034,162]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_52 : List (List Nat) := [[w109,w5,w0,w3,w14,w68],[w109,w5,w0,w3,w14],[w297,w56,w5,w0,w3,w14,w68],[w56,w335,w5,w0,w3,w14,w68],[w335,w5,w0,w3,w14,w68],[w5,w220,w0,w3,w14,w68],[w98,w56,w5,w0,w3,w14,w68],[w56,w5,w0,w3,w620,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_52 : LevelN true s14_T 7 s14_d_7_52 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 469 [2677078894714204386,2389967804085708323,16221404991194483726,4660647813740110113,12534083882646897893,16506275593142330096,12875213000163765746,136748588849999346,5874767530949472324,16071951977369583710,4940612480889912362,16128144494466895529,840970315645188695,12536103464515215291,4242131011786956786,12534708393198090914,4463261757145276243,11929471259807300365,4242236565078337759,2286433517993963000,11794347641007639465,14100201576609799947,12734966644455694091,13349954303850570224,4242122178819764400,5899446938753691838,16102723756185739442,12253086832425417366,13515860693006081803,845281637103753995,3623954456637648371,16071987685640317707,5395066828373227926,12748188672236760564,16121685590104845243,13455536976186550852,11581681052203908603,13435554879295584779,12533721494200823280,5395247130137517988,13784074851695063229,2185014222665788849,15829516875514745929,16087866123780206010,16085179875010701097,8619324602688888487,16552591183316984242,10706345577089637877,5078335363364024756,6548120632892696932,12536092466900519313,16114915170163810101,3716672205913562088,16097463689499303748,17425517567228351313,10230383846786435165,17945605870896891070,4661425406278819783,4848483870320751627,5899446774374905012,9646441727100903236,13068395347705601609,17585182478994181696,16090616958652368301,20058]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_53 : List (List Nat) := [[w102,w56,w5,w0,w3,w14,w68],[w56,w5,w0,w841,w3,w14,w68],[w5,w0,w841,w3,w14,w68],[w380,w56,w5,w0,w3,w14,w68],[w380,w5,w0,w3,w14,w68],[w56,w5,w0,w3,w14,w68,w437],[w5,w0,w3,w14,w68,w437]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_53 : LevelN true s14_T 7 s14_d_7_53 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 425 [12534730914590770068,16087256851188605958,4242209820736615018,16087058396239269371,7700951600775578474,17605465895744697525,17601690543000071485,4662464411492208269,12733772068593035999,7700945030530614416,5899446133766091843,9646441680401836438,2203832029677983131,11126951657206470879,7701044771146716446,11044085903229161660,4499627277469004003,15744007685932986848,3738068269464216403,1022895691350226462,63897997564310320,8749916054977437470,8853821428265050026,12534722475415023090,16102530279384413271,12734625997084555386,18175084696008109552,5428436184665677453,12533715347446619979,17873650773275631543,16108845865218594733,9078296836755551187,16780365542232416229,18409272612979192765,3115509044082313389,17560250587867378360,12534841087658768557,16083914335871067720,12535922255192782474,15921361439662405777,14174154256851680059,9496250890942430707,7484971027023107807,10228717862680780672,4268149868261751598,9564109450325306872,14460490552430840651,4876827649747290847,12702031048302529297,2358895406113222880,13281642244713013426,842044349353947312,11159689030278181050,5952315177651777008,10680759240698672395,5815569935462428852,16302487355939402927,16190968610899014162,2560823389868187425,2440991740717730271,2748082144875062062,16308180933647740454,57936]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_54 : List (List Nat) := [[w126,w56,w5,w0,w3,w14,w68],[w126,w5,w0,w3,w14,w68],[w56,w5,w0,w3,w14,w432,w68],[w5,w0,w3,w14,w432,w68],[w56,w39,w5,w3,w14,w68],[w56,w5,w94,w0,w3,w14,w68],[w56,w5,w94,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_54 : LevelN true s14_T 7 s14_d_7_54 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 460 [9077584562963311327,11073782742668468133,18202106832552106719,12536126485756369325,795759093530419193,16780363480633260767,7701038462119349758,12835469403741711109,10745012201189977584,18340310580381475295,16082211270146648429,12312678017562181464,2355583450122726900,12312579846481586974,3630572219045638695,2162819696870219554,4507524746948191201,3324184557518106475,17345115744822143711,13020107024133655472,795966901351817952,12731780852207495903,13446250926922292720,6122889150976134640,12536520387683464459,5815566903204842426,861346349824544267,1102057491886968587,16105077282903748795,12537083338180065686,17881117887771621594,16210757484758670461,12535866691826005259,5407573741640813546,9460766164342848223,2356802403330378630,9273680050114132056,17699425239743838943,12050189672575749037,13725528067085209786,6606203293973261808,17502396205230283861,12304923916451277741,17973297422087714271,13012188589343538682,12534002350701653489,5395050270302068635,13465494196845583862,1117088578216173051,830157959400951294,18350725375515536882,3194720072592390668,17340792646560764895,16982503950846477949,12536064979041496564,16111537450238544668,17344429649339218554,6403937009636035757,6753956118787579735,14035532968337578254,6678274725653032434,17620860674931595999,17652104466065939117,17756250452261893549,12537874986059212461,16079445919914450697,1006777578975787690,3219139122025147535,16081500146151994079,18263749245775248323,3057365421065509213,16081341060607369004,17712035972078500810,985714166274714797,17652104466065906399,16138559052566179245,12535447265716597978,18003948259968607613,16126737137904102829,12537980542922915290,16924297249304534798,7975300904260644339,518879]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_55 : List (List Nat) := [[w198,w56,w5,w0,w3,w14,w68],[w56,w766,w5,w3,w14,w68],[w56,w5,w0,w17,w3,w14,w68],[w56,w5,w0,w3,w14,w47,w68],[w56,w49,w5,w0,w3,w14,w68],[w56,w41,w5,w0,w3,w14,w68],[w56,w5,w0,w170,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_55 : LevelN true s14_T 7 s14_d_7_55 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 468 [12850632243880807154,135003470957591328,16095226112626260648,769539051698296073,16924258273969941215,10229727400525624665,1018011107102819742,4464752780621331211,7484765349608808317,17430512265401524055,16091555779641203629,4652423651073678058,16078044780206903444,6178566997535303338,711381612318025052,6771880286876157077,16115188846090903527,16072020274312751207,13220686067661848042,3918332008402817456,11036617000713117508,6482753477117128186,10228212798687517017,4677425466351819542,811205246020411284,17831933316072922953,12746949776010871981,5000459673328607024,17598366055757333862,17331504809310982957,10228877363027132333,17673608207675876495,5741511061711134125,12535482450122241172,5000459674423522431,17963415766031480166,4914430936096546701,17989923028192627423,1562179046490087341,13811970165148566681,14114008750756811231,17983990276738801149,4943173028738801549,8618756407315790091,7234672020639980299,12534824030035461174,17623117871764489439,5643538097300107181,16436832550053601035,855473587014708720,17373410576730996208,10426740900055983277,4665158776766204895,4856699737697653561,13689423295394882180,7923122432099875152,13689137012125720410,12650033460587435360,16851816682205714756,17346062616554946035,13687728972694327485,18848]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_56 : List (List Nat) := [[w56,w5,w0,w3,w14,w68,w91],[w62,w56,w5,w0,w3,w14,w68],[w56,w222,w5,w0,w3,w14,w68],[w56,w5,w0,w3,w127,w14,w68],[w56,w5,w0,w3,w14,w68,w176],[w253,w56,w5,w0,w3,w14,w68],[w56,w269,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_56 : LevelN true s14_T 7 s14_d_7_56 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 484 [17933250900380074207,4900996862068540235,855484968586650187,18233912985370519116,12483402723828696605,14144193311760815583,17126609823216825413,12535001304549683428,4903045922698511407,13686642922925071327,3584287079985812241,17983125758486116777,4663866357537395133,10231134775415672308,4843918732757514703,16111933459809838260,7923685382590165378,11047186921953943402,16140247927012260063,16088142149535568106,584305767958857499,15325170217103877696,3919363388669294815,4940939124631808068,13015893244693005660,16126613959504427328,1030753527944595349,17358227209826986719,122072939620168125,847149454190463755,12312595858228901902,12329694286109253512,807989248103145227,1968553572412481307,12534338956610439947,16072796529517857598,13766109612731315977,11384810548537192731,10006835004510421079,12534004705074749628,6489626237463027499,8024600757013884754,5214604060789710332,18310474684895307487,12318716759789007293,7556916471007357919,17850825725501738484,16131522182711839661,12636707887599451546,13688122479542525780,17346770509505317136,811419751600308925,5962197049964945182,3003321168198699787,13688984938381000889,1282389041174416242,1011917731233733387,12835455650427144927,13080105931295301104,16076455437160320496,13180592857191332282,3161278497904521392,10573877571841203704,16073825312632359669,5406142405677023050,8767930180828377163,12258320944956670130,6569589743912889311,8853839020647243534,16090846756713783187,16087629658415144747,16275839857118459401,9974899804544450043,17755687407014668255,12536537980673458061,811419724572974974,535519]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_57 : List (List Nat) := [[w36,w5,w0,w3,w14,w68],[w5,w38,w0,w3,w14,w68],[w5,w0,w3,w14,w68,w1323],[w5,w0,w275,w3,w14,w68],[w39,w5,w0,w3,w127,w14,w68],[w39,w5,w0,w3,w14,w68,w176],[w253,w39,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_57 : LevelN true s14_T 7 s14_d_7_57 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 378 [7233969759087407589,16072963040612301369,10685140149909760422,13465620318328270330,4314247547155197525,4881325009611767281,2175772068718751971,3895113284424165172,16410642114084222006,16221404991666185026,5958510981879308577,2748090913168295166,9934710040455751203,12224704000422522406,10572890334922792747,9982613381078448452,539868351953544927,17598183153336311386,17551581051621901245,13270766559715435453,5264244425214901751,16128443564627892553,1985871793478302523,1966666425460055825,5933081150432696400,16078334571260737563,18022231146717979963,17415618887981597885,12732151898790237373,17560013994376598672,4314186119758161085,11382479294904579762,13688333983260240727,10799611281849048884,4953380662334352889,13784949345041599455,8912044111397436922,13012189511629191903,1949560676464587697,12873150246279270939,13279953847928036129,11046167749847830961,13164269897933448219,13677444279784304913,16410538359218117377,1953341084348136415,16262692566185483019,944]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_58 : List (List Nat) := [[w269,w39,w5,w0,w3,w14,w68],[w161,w5,w94,w0,w3,w14,w68],[w164,w5,w94,w0,w3,w14,w68],[w164,w5,w0,w3,w14,w68],[w198,w5,w94,w0,w3,w14,w68],[w198,w5,w94,w3,w14,w68],[w198,w5,w0,w3,w14,w68],[w5,w1054,w94,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_58 : LevelN true s14_T 7 s14_d_7_58 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 452 [13689434053145475899,4255413160755149732,16073693532672179097,17559600140488258619,12859992707659491229,4259062862639395043,13687705965417273288,15329682230522971316,9784008690471583224,16248010835352293743,16090104678451558528,11699190203710144603,11608745668246746298,2499806220628493496,13687252764520905813,2691558001832484677,14416329138683495036,13953804746234404343,13686687240748982151,6620157028203224933,14248821168082894329,18400546880380296159,18193973640853128893,12234837008190380255,13687402298680932881,2412828753788657478,3921473626308321969,7773046294383651807,7772999917780066105,747031752971042299,1346957779356511199,8970073266175966251,3052868559743752129,14402366533347499793,10230619855683157499,12535762826894630889,16114408867265961931,13687138415638605947,16073725018424205111,17372771762298549883,2572120545098373053,4251980055733921083,13240006424842976752,16091449491206168379,4260491411966615449,16078416790074315490,1288097735711272315,16206130622637412894,1031478106969071488,5629934799857656288,7089284092564517419,11380844828220777010,2441265466498475368,152562620600491553,13686722813413421794,7205908274841354296,17318801205619318672,9224498455344343229,11006225962299342320,13595796688704421368,134234336]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_59 : List (List Nat) := [[w5,w94,w0,w3,w70,w14,w68],[w5,w94,w0,w70,w14,w68],[w5,w0,w70,w14,w68],[w463,w5,w94,w0,w3,w14,w68],[w83,w5,w94,w0,w3,w14,w68],[w83,w5,w94,w0,w14,w68],[w83,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_59 : LevelN true s14_T 7 s14_d_7_59 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 461 [15217088888118926155,16089976408413011268,13142779961939069303,10078857160819465988,15555152621118289085,15555227476579847746,4613036965834543697,9529788194930548494,17593802277993421791,4779801663033850301,17635524780175439250,15606588953818267005,5087905933158653431,15250841442705078228,16084463097505832839,12087096782911933047,13249529346941247307,11231847444681318282,11231900221289783177,11015538940061883980,13465639319428046335,4317190560140799486,13687839761728699359,11231778741113816074,13687472667492218946,7481675453819510602,9028131722061143838,16608509607167174367,13465656911615139315,13687682531576294911,9997419065393439911,13687587891050032095,5092409287058325690,13301748374996560863,1012034343228784117,18067870967172990564,18207477150507580920,12686670653027139588,12745351117666280452,17819434345221344004,2163047558472517053,12384627158565276467,4880740135135474878,16144751524387066336,652468892878549056,14464986635072897099,337928340388621279,1082480158453043275,16102855479605845884,13904832924684491361,12224339155199455,17634934510515419103,17851107317783681981,12240518365661072317,15771338361454321554,773457542958321809,3653311062808968688,13537607420325727799,3906368266051718716,2194158153060926613,10705963656403869808,17357976589838786052,12948823901207485]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_60 : List (List Nat) := [[w83,w5,w0,w14,w68],[w5,w444,w94,w0,w3,w14,w68],[w5,w94,w0,w3,w14,w66,w68],[w5,w0,w3,w14,w66,w68],[w380,w5,w94,w0,w3,w14,w68],[w120,w5,w94,w0,w3,w14,w68],[w120,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_60 : LevelN true s14_T 7 s14_d_7_60 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 493 [17513581904787633011,8762705110435568829,12024459984893436895,16104159642212068861,399658809219322793,1746479594049626000,9321534202887141320,9864992015272107853,16089117141474445839,14690610918707447755,17633989167964616841,16106204735103072701,7628846567884978891,827727693732952201,18064320593888850408,8817478402566780349,2219113380583361503,7924030543910376927,8926125381878538059,15617912431145696763,17706992627959307231,18071783699524823997,17909372577600027837,16072711525720067517,12168512329397746281,3219506359251410416,6816724967006329567,7733276211800701407,4629819128724773855,15843531881593428959,13688829322236518277,11366507656424609165,3665837099560869365,18078539255401806526,11123320045980859965,15843590637767876523,18364517284193353212,17491941229287115357,6304470711752714861,16099186134414821343,13162296966257227880,13688333154339237366,2444292786350579470,13509637158666630507,6826881904063462902,10285644849662585823,13688320248298520054,16996548426293043134,16107315356803575294,13686997678016036843,18149295108470267695,7110610948332699124,13687144801677945567,16073775240290492223,10357702693395924987,12663542179642078336,4363612966007782904,9491363144002464735,13537622055234434232,16107276759697586311,4268088122836646907,13688773661824088799,16136324832993468383,16080413490367295707,13523746713307602169,2688851838576806623,11323665700704088587,11952498701644164063,629926188284603898,18130330640745003999,16072148587846297789,1984323678287820987,13816471969748052447,16090655516375448543,12537170200922812840,16072042696920457020,17369503101345460236,13261747188910465229,16080976768592133617,11380792088754779148,11382299260332651999,7425555290202431288,10853096430295184923,17445582716812770831,11316151502952055741,1989808380484465375,11952476848851379167,15454066515949515196,12734324728552783353,17347296076069445105,1980930686858513581,1948870882369326047,927490494445522143,17351804270576455164,16076602509000236827,567144732]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_61 : List (List Nat) := [[w5,w94,w3,w14,w68,w485],[w5,w94,w0,w17,w3,w14,w68],[w5,w94,w0,w3,w14,w47,w68],[w49,w5,w94,w0,w3,w14,w68],[w41,w5,w94,w0,w3,w14,w68],[w5,w94,w0,w170,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_61 : LevelN true s14_T 7 s14_d_7_61 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 428 [136548494564262881,9429375989452488176,16092237638136761567,16091451499734762524,2080432482090374428,8105317669208543830,6773101436648349456,2080437756939919322,3504308418047172360,17416317022530952974,360360235344281277,17944889607855141013,2954432687460355501,834257478982043936,4630509045392831664,254417417525861599,5470675025005536304,16089286475215334367,2080457103027621404,12534690451988677711,311966977522353309,16089987357189468224,9521399013023433004,1172111139918785759,17738798236339195376,16177719276554384077,14839924000784994384,16100878440972944018,18438826800486314619,13687299123099724381,13690214849630496265,10377613840086654814,1009947656222380256,877321220940049631,16090031363709596692,6075123760856591916,2612092457820570638,8408850384946281695,3460039806840699871,16076720088078290532,6736804561638700779,17311907356718527492,807215209052943053,4386242242245761035,7230057717992261636,13688747146353005398,671124325823019198,15771483371988093919,6038746705269096972,14839924044268293616,549890629747]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_62 : List (List Nat) := [[w5,w94,w0,w170,w3,w14],[w5,w94,w0,w3,w14,w68,w91],[w62,w5,w94,w0,w3,w14,w68],[w62,w5,w94,w0,w3,w14],[w222,w5,w94,w0,w3,w14,w68],[w5,w94,w0,w3,w127,w14,w68],[w5,w94,w0,w3,w127,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_62 : LevelN true s14_T 7 s14_d_7_62 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 522 [13687120825667227128,9497512072867780695,11952442425830556672,4634314338589346239,4448985305955015647,10398827573786234360,17984157581474364912,14841904563623353773,135469733194449043,3462815329961513492,5552057957325075632,3376256340400837266,370743352925242382,17459083712775713284,1338179579724080077,2317477100898238994,1306343088253612619,13687762186467062562,1011342125568052190,10521728435061894649,16110107199944307202,10418271057735470140,1005636685957077289,5266533012882715087,17572770330672664724,13687566138428743441,13032255462364702249,16071381778952146420,5261346405054976936,5792860849827536704,2368909141881345381,1692191381610577986,13688694369790665224,17583211851729991918,585503154219523757,2178861614323457816,5440386315090600440,17907099227159768031,17907866419719407072,14839845115578547901,13688756318012213249,2572130632296805740,9562470494914055135,14839936019651856418,2159553802949068804,5409999570304961510,16078407176670027595,16078396818371506508,10078801695194788277,13537622029500369794,13307565556742707338,13688369869836122200,17346611082327482127,827956439734497485,14840780811466115915,17343561744833776436,13366881515381391533,847466130719675572,173439105949451]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_63 : List (List Nat) := [[w5,w94,w0,w3,w14,w68,w176],[w253,w5,w94,w0,w3,w14,w68],[w253,w5,w94,w0,w3,w14],[w269,w5,w94,w0,w3,w14,w68],[w1249,w5,w0,w3,w14,w68],[w5,w0,w494,w3,w14,w68],[w5,w0,w494,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_63 : LevelN true s14_T 7 s14_d_7_63 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 417 [13984280805030044897,624838180182360615,10006859481338208030,17466311695920057852,5669452534922638541,1019262575977083106,9287253447413989893,14839943593304387810,12534096458968522628,3048056248156741563,2471933209207430914,696895778515255841,2006544897407916830,2732241455403762187,346198875471612718,1302740817857007090,18396324751703100639,5932672058381174221,2548156719509069579,16072034038340505072,16074292510059262028,17366173867531244907,6769243657992169517,11231696966678601515,13537540911316778485,13687842104791658683,10227868271001657311,17344218543013167270,9272949900646772397,9608606794278297361,17561802520434542677,17331124385645367229,17403699925151290829,13259204748248192957,9816930128543530484,2080531566378220511,16924310798151568881,14181257453504701367,5062893373466811986,13105208919530083078,280677907589434901,1288643115202056260,5846253004562631653,16369234662928883287,16501787268184490816,3750992775284588623,3750992775287288374,8205365153052373518,16075304059925634640,5894640050521577653,11947469484898661093,190635810]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_64 : List (List Nat) := [[w1250,w5,w0,w14,w68],[w5,w0,w3,w127,w14,w68,w485],[w269,w5,w0,w3,w14,w68,w485],[w5,w0,w3,w1251,w14,w68],[w131,w5,w0,w3,w14,w68],[w563,w5,w0,w3,w14,w68],[w5,w94,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_64 : LevelN true s14_T 7 s14_d_7_64 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 372 [17572797625304764902,17718588242333654807,2471945530190775757,16152175597203443889,14253314486812073762,2174777783462529826,1336407051754150667,2162857776489249566,1017634154255354658,16077894710906135058,16288347557820771164,5920311422503800304,3104092707744923678,17416177489217154271,1996747936917196605,4829621319557780001,5483992708584571910,17429523723086328290,12779911667678906061,3485315988206594834,8904388255599846500,2184652498264961506,13105221975881221184,16108902123921169916,793231944696354332,12789115607135941090,17379498032068897554,12745499610234081085,16284750107056088354,16297997034757034241,12153490309533114385,6254919418152282847,81758370119732720,12789233566349791777,13913802312175853138,12384691189668364839,13249367503605745254,9879454124439637898,2187176978170116623,383419861052644944,2764330014599611396,144555506]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_65 : List (List Nat) := [[w5,w0,w1331,w3,w14,w68],[w198,w5,w0,w3,w14,w403,w68],[w5,w0,w3,w14,w403,w68],[w198,w5,w0,w3,w618,w14,w68],[w5,w0,w3,w618,w14,w68],[w198,w766,w5,w3,w14,w68],[w198,w5,w0,w3,w14,w47,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_65 : LevelN true s14_T 7 s14_d_7_65 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 435 [3114013402664092793,1022319481964294627,20628182968645941,17357865607934181410,16083307903802644173,1297634887979645548,16285582328153223698,5625601258136740787,16150948561659421618,16301638809866335155,16079348559083676593,130074371737973361,6769454764221017585,3106759026324402476,11199873015624359739,14307359528826953506,12534567426665913840,16761821341248315146,13687482960217093435,7845004936667144919,16075543838491205391,16096846791183676028,14840399681860691068,17560575530954187351,6175189295352797133,2314889456182786875,1360714969291349819,12836300953901838926,2935768661411160096,1401146279579505957,4463542804633682187,1764530859671728591,81646694217882411,5818104377472769803,9934689340752518923,2466595589252493488,439998618223456267,12745752232327806175,2171218477835429057,2451895819405960507,2874728010675547359,16293462572351230432,1035885112201250565,16073185300317003568,16086970183974922876,14397431885597772668,379780390080868676,971896811776237632,3421855025410662174,544]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_66 : List (List Nat) := [[w198,w41,w5,w0,w3,w14,w68],[w198,w5,w0,w170,w3,w14],[w198,w62,w5,w0,w3,w14],[w198,w5,w0,w3,w127,w14,w68],[w198,w5,w0,w3,w127,w14],[w198,w253,w5,w0,w3,w14],[w198,w269,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_66 : LevelN true s14_T 7 s14_d_7_66 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 380 [7350439778660386402,14402283186514948208,121605771018788961,16160135102936858944,17607370905032592930,4468697005203438445,14839395965159574751,442021412816355446,16184042083046720002,17437724395556097521,656968094543072349,399939855605451081,7085941364878724592,2748900192384377426,3323689669883732366,80512375699442911,3315938575615263201,2314894331223444703,1306521334181584699,16078894361054618190,12835296519004037515,10078839439879781923,10150896964932586993,17462652526708444663,10889128243962284717,10965685658040791217,16111854104879165616,793016567939668620,5814346177970071775,49552295565729291,16308188331463572703,14840735839217246800,496049416308187751,279549448150617311,2440984031131853086,2317138434677595963,6141535580106930976,2458417345279012923,4255374849334964795,237220354]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_67 : List (List Nat) := [[w772,w5,w0,w3,w14,w68],[w5,w1360,w0,w3,w14,w68],[w5,w0,w3,w14,w768,w68],[w5,w769,w0,w3,w14,w68],[w766,w5,w0,w3,w127,w14,w68],[w766,w5,w0,w3,w14,w68,w176],[w253,w766,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_67 : LevelN true s14_T 7 s14_d_7_67 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 404 [7233969759087407589,11267426730837408313,4493082460071379178,1880835606522175049,6401830973207422687,5280841435060035422,17928250805146569033,2175772068718751971,3750998096348309300,16419649485204763662,13349955608938472258,14258304464907685360,11303801558549859243,18071658819034570225,4941654976928311421,12746674899904980025,14839568699591609840,16087031526115303225,13407033356769242395,16098624785399959025,17418028427237894044,12521660407816536141,17790810105012139743,5073477462958395053,1034311546993172374,16078328655784054555,14892831009255846041,17416709023553852901,15694466064549136845,157217926704700639,9601848096271435851,9411642561931573381,9681859077533987256,9274465792474861041,147255440719260895,2426559630873338884,15113507168355229208,14840041536239755115,1306796916224352660,1019711182114324642,2355420010222265707,14839556358589754591,16071975863692956276,1308340780921922476,12803928017854276126,2369086922772176672,133934]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_68 : List (List Nat) := [[w269,w766,w5,w0,w3,w14,w68],[w40,w5,w0,w3,w14,w68],[w5,w17,w3,w303,w14,w68],[w5,w3,w303,w14,w68],[w171,w5,w0,w3,w14,w68],[w171,w5,w17,w3,w14,w68],[w171,w5,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_68 : LevelN true s14_T 7 s14_d_7_68 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 403 [9948320419800450392,9287979661385603157,2956628857864380219,5404934784882380418,9820606908650719240,9075009340032523487,2572275476600651912,6464668737045924648,7436335181418690393,2372110538095948471,17812712014147020576,17984904238964662061,18351598636513883789,7696079162438700537,14839487743464060787,3978664436681343114,17357750390935013694,3761590348371176141,14840268067653431310,649807596253078458,17820829426832917342,4492060233207114845,237192005186019139,17862699632677465311,8205436186961967821,6076532622039264155,11659249241197667379,10706401145576300576,16103188773628822393,3498609179754437,5262983462973424439,800760683218657177,3099537292104734,10512337846551035103,4483112488176459411,3462764274644812775,16358168048818139150,4148826342523084288,21337095092959580,8864455571289634617,2048565523342480863,14839413779654784768,28938535003]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_69 : List (List Nat) := [[w49,w5,w0,w17,w14,w68],[w49,w5,w0,w3,w14,w68],[w5,w0,w1333,w3,w14,w68],[w5,w0,w3,w14,w68,w1315],[w1361,w5,w0,w3,w14,w68],[w770,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_69 : LevelN true s14_T 7 s14_d_7_69 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 340 [3473135554670270179,2162826469983774990,137674500968757555,3102473131733870110,7163315184297521843,3932848642760696606,10705951737098695142,2162262406694575620,16084380339279901161,3593905977133053884,3835022749629494542,17501865600927480094,16405432511996599245,3459637049814999810,12745797316919763937,1129833730168520754,3823034003466694185,2537254138583134256,2742171202876137254,5900581013040653179,16072852001545991477,2202880324322672316,2443517472423154147,16964479383649852969,5810151428721410736,16082413668741087312,17357823470247215308,8092391287713027869,2162509432290631159,11360856934298095107,2075579100299393759,14762533510396981251,7682]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_70 : List (List Nat) := [[w5,w0,w17,w14,w47,w68],[w5,w0,w17,w14,w68,w91],[w62,w5,w0,w17,w14,w68],[w5,w0,w17,w3,w127,w14,w68],[w269,w5,w0,w17,w3,w14,w68],[w46,w5,w0,w3,w14,w68],[w5,w200,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_70 : LevelN true s14_T 7 s14_d_7_70 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 416 [8642159141412827615,7434701875753430239,14840560820471389982,12984648344254865338,16077397451331603265,17747786670394051612,14839414286638603469,16603872356912739868,17356933733229131265,8936513302766516941,16581699181772789215,16069688835146006577,16096393121480265385,3459712742957475788,3342199362560591360,17429940886223637727,7053689034155166925,505501807111432462,16797932572338893598,1432230653429942529,13244187065383955679,13811659351289322993,811123677960396544,3618109462705733812,201481047615669894,445915854365576688,16491930176145580059,17602753312641120114,3520934267651615949,121600694873611487,6771448870714793744,13609600653466197853,16068962002698751472,14839363109907202424,14839613720018149484,14840967456125738797,6569621743842014781,14330258086251935740,15915539826328151477,4499033648311173062,18430817982785505276,11381131705491876973,17641107664311022842,14841573949479110605,2158541221589213069,4043656506208597016,18231942513080361444,16123746457602736909,1007266861790656454,1028304252148246211,7224409655514973507,3233377852954174542,14840176870967090752,18292741861488584381,68130172365]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_71 : List (List Nat) := [[w5,w0,w170,w14,w47,w68],[w5,w0,w3,w127,w14,w47,w68],[w5,w0,w3,w14,w47,w68,w176],[w253,w5,w0,w3,w14,w47,w68],[w269,w5,w0,w3,w14,w47,w68],[w5,w0,w3,w14,w512,w68],[w498,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_71 : LevelN true s14_T 7 s14_d_7_71 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 430 [16102347734895591903,8851226375007187180,9790544718066921958,16087062237530047355,17632127719010878714,14840290395828523725,14840184165498675115,16599931734301996606,3414324885298918961,15915570367883949247,17068436638426811159,17631791212331327303,13129870664657004493,16162094211703877729,5404476567990875314,15411300667578417704,704495693444533755,13866595265144286431,16095774846962567631,53706705137683932,14839413590630075908,16181096941965686478,2450766123329389744,7143661662499703232,4900196555034779744,16574126023025417984,16131054595073766144,6768933191656801276,16069039033637724109,15041702657673523897,1946032090215477437,8408257889034957792,3962287256594533879,1011054676959880779,18221365404579029555,15915522364351493304,16090174537012955930,17310512313761920424,16070162896837962957,2644351638202680572,4903844130889333983,6770107466656903654,1005928755086024669,13317089105320815428,7554926844840435586,17890543881573490462,9605611615954461133,18331048847171857631,1075480632080254976,18221424311790502658,16290130230148992617,2749138608902525520,1217744463145525006,2171053746130280772,5258761001177645798,7074698038169751026,755074523710]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_72 : List (List Nat) := [[w574,w5,w0,w3,w14,w68],[w5,w50,w0,w3,w14,w68],[w5,w0,w17,w3,w14,w68],[w1353,w5,w0,w3,w14,w68],[w5,w0,w3,w14,w68,w381],[w101,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_72 : LevelN true s14_T 7 s14_d_7_72 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 397 [3996264722312687843,7450971882279873395,1040896713480434359,8302231120181232095,57541805013786398,18077332054835041143,248669466834821017,17947088537934225155,10685118932504377373,17443812699109541011,8495442482681053517,6077962716718155487,6081101231764140947,10679047504689024505,666914136223463732,3500177473053954880,15992286734418238960,3114013402663766352,3833986265154220518,5268757900547317561,16366330765520265289,16365524915886089728,10615917684462400176,4534244335206396131,2163700238130473219,1288133061734470115,1360718289027740057,17860998130630308370,11167484064475054859,17465203390195879410,3459699446098587869,3684563667128475120,17573716668795571698,5635707540689031389,4183244902445034283,4106402349876327694,2387999828512729379,16365555380760687390,50727383784946]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_73 : List (List Nat) := [[w5,w0,w3,w14,w1062,w68],[w49,w41,w5,w0,w14,w68],[w49,w5,w0,w170,w14,w68],[w49,w222,w5,w0,w14,w68],[w49,w5,w0,w3,w127,w14,w68],[w49,w269,w5,w0,w3,w14,w68],[w42,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_73 : LevelN true s14_T 7 s14_d_7_73 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 414 [1503973592048173535,12735174726001221491,16082358061262114306,9425454147875870649,3594051508025483344,3675841108283437104,15993091930210716672,14762638009893446592,16110298047572293429,16084621320633868813,7595005065474476813,12114119007740519214,1035255349217703748,1977096483730744799,7670241112834228,13609629830947544543,16797918696669847102,3683389258581089841,17645980789003324985,14841056347979911645,3521234572673221532,459418152432840934,5618034350733264358,6769725937863155537,18077247392437897070,49540549116878924,14839956565989264863,18123293042156023871,7011531988435190333,16090633450175063519,7161571183276540957,5899137031754090011,2152548012815938016,1215391427721372518,21126038123643824,16123130688891313650,5371351185741018084,64899627102625268,14424449086304223283,1136841483634545887,17293855413221980127,18022806536654442973,7718570919732762653,3156226688702146091,6561021161749073243,14835382694871948786,14803353827108874052,7626810130897362135,16090792880586219294,15993379870933470508,206592676600145632,229084496911216095]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_74 : List (List Nat) := [[w5,w43,w0,w3,w14,w68],[w5,w0,w3,w14,w68,w1063],[w5,w0,w3,w288,w14,w68],[w62,w41,w5,w0,w14,w68],[w41,w5,w0,w3,w127,w14,w68],[w41,w5,w0,w3,w14,w68,w176],[w253,w41,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_74 : LevelN true s14_T 7 s14_d_7_74 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 424 [17594172048917667316,1215702649532639261,1004820445339213299,5901458297907044145,14839611823026885350,4170126436233127154,13107197026756406848,4905877805079911920,3107815937699552865,16089876986673148130,15993093801433517818,16077868151586574946,2526008929246127917,7183035763124135547,15993042791172012062,18020273387094269826,3273545436335824698,16626583896994602752,11735804164040351617,17892795681521393492,17718922956739978189,17574999431930360541,15994455050020106973,15194573458605137858,17794529128711315200,3755014673887616717,17515587418819124729,7417954109456363741,2160370882833493609,11411549371716027401,8185256039892776119,16090024513446394335,12683460606648386364,1948680962895319476,14839837644657728267,16078334455637747451,17806057402531522349,12973535378705687517,3737409018528149680,12803738914736052998,1359507755461771700,2164476797232376732,13929054053952241698,4890328985742534111,17996609540926463472,28110050050431901,15992341677027138564,7359128404085552816,8099164495769629104,16071939987267116528,665933717413312573,12804347126655680539,121845877163733424,12731885457273400799,7668001339912369]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_75 : List (List Nat) := [[w269,w41,w5,w0,w3,w14,w68],[w199,w5,w0,w3,w14,w68],[w278,w5,w0,w3,w14,w68],[w62,w5,w0,w170,w14,w68],[w62,w5,w0,w3,w14,w68],[w5,w0,w170,w3,w14,w349,w68],[w5,w0,w3,w14,w349,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_75 : LevelN true s14_T 7 s14_d_7_75 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 457 [4921207191567118560,16083674672398024159,15992586505192213565,13021364334406355762,16080522434517827588,5404845051941797079,10511244175594232651,3654436984169272722,9216017465838198643,10511250290259985934,17830159080119277971,3967686900546867037,18008661202637289879,593594733217534141,8290790425737350640,16069076420626944055,10572529508741520957,2062078203259006521,5787236130550051049,3766022231975393641,16085575794913453279,3765914433477412822,10078937634303480979,265765378787459076,16083246035168539568,1288907526041911101,10440350203630460435,6939447990346224158,3545092854197117454,14839610788292146446,4940702760391730063,16581727307419247465,3342622974183819570,8146575731735015011,669138489490092145,16074717006089024995,17734667276058114492,8497258026114765,3995670977712185894,3413155819325301983,3809467276100629983,3134476612769018551,10943466226968811231,4367914162466689908,5611370837487697401,13688495214088740341,11255498245899508032,245942293984681011,670437681300300547,17279743657173638640,1774322182]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_76 : List (List Nat) := [[w93,w5,w0,w170,w3,w14,w68],[w93,w5,w0,w3,w14,w68],[w5,w0,w170,w14,w68,w91],[w5,w0,w170,w3,w127,w14,w68],[w269,w5,w0,w170,w3,w14,w68],[w776,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_76 : LevelN true s14_T 7 s14_d_7_76 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 392 [16082721366977638679,7125554853473894124,3718055805995922978,16072837231147155945,2176062013302518093,8266340958131454768,16076677344714940203,3739357616532722121,5611263151995412445,145833785932177215,4006348920937700850,5718998897258509175,17541528068549899743,16076499889069612413,4386392838347920585,3717031956879494646,1950584150246088669,1945640660008558339,6764166800478395871,16293481465074762771,5028795662981078625,7053327294786046943,229232084896734687,15993973214105432112,7162796945493320293,1755804724138729232,4878669088348483592,7521859549511492104,1945718720098590464,13128052863743909343,1766009223185047556,7508349076603526641,2535542430287029894,4251539764407238786,5611203806893899835,15992948439116996090,7062348049192517685,13119359911561392398,17357227341388656226,3103840110347648861,3321163790739182657,13687684593109832162,5103376310342880]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_77 : List (List Nat) := [[w5,w72,w0,w3,w14,w68],[w5,w72,w3,w14,w68],[w1254,w5,w3,w14,w68],[w5,w0,w3,w127,w14,w68,w91],[w269,w5,w0,w3,w14,w68,w91],[w5,w0,w3,w513,w14,w68],[w181,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_77 : LevelN true s14_T 7 s14_d_7_77 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 360 [17594172048912489972,16596941061669296413,2454936089912298993,8979601874976317025,3522466801973588196,11381839316226860628,9075004971781514412,4496788012784542237,17449862919337827807,3311856894202590685,13789443244753544804,15994156803162186257,2458259462396179669,7304239629804035940,16503121916792266542,2086819305736838765,16078438762235171361,266031309986529901,6764165521767003211,7917082619611569962,1017896007179305009,2624999506529947168,1307572071938345742,16594417097501854494,7917087018123920128,6764129224649478407,7917085917895843627,17357518514887346946,2157829081203377885,1451530287486944425,12876256281931669291,17717125053678767601,8979598978418090270,811128743473908564,1946679169985531380,2429613306025140812,17717098115756842782,7917282918688434967,17673615926571228670,14762639468546426845,17513979664029130346,17731880722753148637,2657055945198564397,2454743744339369757,17635143927891701345,16097029123778806205,16077401372635327180,6725367113069]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_78 : List (List Nat) := [[w300,w5,w0,w3,w14,w68],[w5,w279,w0,w3,w14,w68],[w5,w0,w170,w3,w14,w68],[w62,w5,w0,w3,w14,w357,w68],[w5,w0,w3,w14,w357,w68],[w62,w5,w0,w3,w578,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_78 : LevelN true s14_T 7 s14_d_7_78 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 416 [3536897586359111907,1167803476943645459,7089276102900113166,16074245453521687217,16085049249148834100,14109198826046725321,1306328817709846818,5272323812113325561,3809831442079585172,2494270650840440594,10616208365431658463,17359683994105118195,3698689368381796797,4979819662439691412,3476179967483846185,10714666812502377257,2189509676080445764,10615233911429535511,155660698270447187,17357979957093163872,2334609421149576141,4458338865040790274,2592892461345619519,2175964935825276435,3606880048988087115,3574144094125297187,5617088444377875167,16084568622951690547,3104113599273702525,10598825757678333425,15699419168318228703,15993828050925772688,2645182104069691751,17632494947286332306,922665618668458973,16082703773993219659,5408322315782139709,13021637311949222370,16089969732646678839,4472956115009550588,13129697374049178514,7359781252648526692,226]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_79 : List (List Nat) := [[w5,w0,w3,w578,w14,w68],[w62,w222,w5,w0,w14,w68],[w62,w5,w0,w3,w127,w14,w68],[w62,w269,w5,w0,w3,w14,w68],[w992,w5,w0,w3,w14,w68],[w5,w611,w0,w3,w14,w68],[w5,w0,w3,w14,w612,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_79 : LevelN true s14_T 7 s14_d_7_79 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 378 [16076503850002911711,12096098493197389876,1306350685193876145,17344945229267679635,16090113218413443037,7256206546918583612,3616869014681557811,8884302864241593904,3917532864571367963,17452149903334715954,16575041437073377245,2171054846274397701,1648958598606346719,15993603899619586578,12843720925977555574,226504651790633731,12745752252013634403,1316983984085474852,5414648374926488082,12959070493976158498,2382444550392122980,2644178287817175099,9069973693815383566,9069983579301620590,12694243275588963855,2093960939237863426,15699300225378163983,6926080892869533506,17594160778924023886,17668992559665650205,16159212305490329869,1009947631853837921,136302470849954564,17600808273370932798,3809872996200748301,13866014834674699767,16153006197337837791,17603900180734542512,1010216499769811389,144799085380378117,3]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_80 : List (List Nat) := [[w5,w0,w1204,w3,w14,w68],[w222,w5,w0,w3,w127,w14,w68],[w269,w222,w5,w0,w3,w14,w68],[w248,w5,w0,w3,w127,w14,w68],[w207,w5,w0,w3,w127,w14,w68],[w207,w5,w0,w3,w14,w68],[w5,w444,w0,w3,w127,w14,w68],[w5,w0,w3,w127,w14,w1112,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_80 : LevelN true s14_T 7 s14_d_7_80 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 480 [12745227687321379295,17415954306436030210,16127511153120084813,10222895199496027654,1954105275326521092,3467314790326616244,433442889280790560,470100628996163646,3316916553889777166,13007434212956823320,21216191005788227,16169761191739056642,5222167795502318385,9259999174599390132,16177176711010484240,180709135333654658,1190269764983344258,14419492326458921649,9273114042281460932,12648375050975281336,12733542975829774769,3103266792337366512,5407428431234944018,13026681104532786251,18054332328850260401,16074699454587844829,15996378919022229900,17410316985985523704,1245770810340092381,16090361179112840671,16093223901607097757,16112153201764947869,7826657380742937245,14030052805188623839,3103738238974424260,13978643230514810444,16090270215640468500,1677273191477416227,16119102146290338830,12535164692518007928,4386229776090390448,14842330411646111230,2152560977895022585,15992590543224036851,15992530740079316072,12528816807510662953,11015229472464822144,613243673831803784,130025738324913631,13019307841710317448,9275193237569134464,17359155035090996043,18061930371566242333,17873462057046727389,13295102968153721565,12702765041087995776,15992480944991428080,12948048395009657722,17874236319296331953,36745537414946989]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_81 : List (List Nat) := [[w671,w5,w0,w3,w127,w14,w68],[w671,w5,w0,w3,w14,w68],[w1346,w5,w0,w3,w127,w14,w68],[w5,w0,w1333,w3,w127,w14,w68],[w5,w0,w3,w127,w14,w1173,w68],[w1175,w5,w0,w3,w127,w14,w68],[w1175,w5,w0,w3,w14,w68],[w1347,w5,w0,w3,w127,w14,w68],[w253,w5,w0,w3,w127,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_81 : LevelN true s14_T 7 s14_d_7_81 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 484 [5407425126408298975,9273387380684927152,17881751167741692639,13514704334713760285,12732918455141183664,16105067644342624128,15995006725065323596,795794678583528362,18242687334711274975,5088487847160122155,12528839013955403279,815350591951932270,6031740061844146655,11664211013351890699,4818848367678369979,16140069820974366683,4290098657768816390,8709894119242196959,13211836220397030901,13171866980019204320,17068373253790151600,17540921568362880503,12736089444704831453,9561154656476795267,9856635697549604992,9622724409547373535,829139213162086581,1157004783731099977,9235719484182754496,4313867948257762807,835429826777968651,98480074038304905,3473891455211982320,14136227613255795120,15993899168223152971,15993490687502102891,5407498290283279514,7521112386616134879,13021229364097325851,2903414985494373553,1010125777807609986,5404356943492621899,17963452328851666763,16104875578975955677,5412768964161505725,6003548387070357731,16427950510992253843,16660818546191983456,649056068616527361,3315462087604626206,13261835058368344344,13317951107471781892,4662493010725559797,1989427717745279160,2389159720565901339,16071977885479514657,16069456713924881597,12805389587374550717,2355858353033425072,1949531757281916384,1891826]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_82 : List (List Nat) := [[w253,w5,w0,w3,w127,w68],[w253,w5,w0,w3,w14,w68],[w269,w5,w0,w3,w127,w14,w68],[w269,w5,w0,w3,w127,w14],[w269,w5,w0,w3,w14,w68],[w5,w0,w3,w127,w14,w68,w176],[w5,w0,w3,w127,w14,w176],[w5,w0,w3,w127,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_82 : LevelN true s14_T 7 s14_d_7_82 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 431 [135405006021988322,795872558739349790,3324184419971686184,2387666650718653919,11381592274741908766,14840243003131572808,1288062551292912363,1948663474863333950,17789814471512669682,829451639344729309,17332170089926493112,9307214134257011933,9816505270660888335,9562470769968560907,1976198369518678242,8997620794638786034,10150537106959150584,12456381218119611576,14834677805911164856,8138198854332571126,1943427435517002463,1982601842510395151,12891517765452429071,12732159979130238128,15993603581794812336,927162964821875537,1119065010529310648,12902401574329406394,14762219484781272564,14829754892642209267,12788820725125027764,338808012802601239,2899034608844044767,15994536414327124098,2480940291200180956,16090272002574512657,15699385551246769769,3403840866131768246,2801251213123645618,16079484402828189698,14834591236200800477,15716983130307813157,16076445025148342449,12824525456604601635,1648055152542961137,4457984335267361042,12731871518054543536,16076456285728453041,17448596282470691403,121750975270324909,17357438250755091679,16108775498823200221,15996167810709322205,9088584972788425068,12456725844657406432,2796136607774678561,63822105693511154]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_83 : List (List Nat) := [[w58,w5,w0,w3,w14,w68],[w58,w0,w3,w14,w68,w176],[w58,w0,w3,w14,w68],[w208,w0,w3,w14,w68,w176],[w5,w231,w0,w3,w14,w68,w176],[w5,w231,w0,w3,w14,w68],[w1072,w5,w0,w3,w14,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_83 : LevelN true s14_T 7 s14_d_7_83 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 382 [77991794152771810,1707111833892427283,12816983616443822379,1013311097037327888,1013366949297689311,16069144608299414751,16104201498938703400,2455671121760874522,2451152125349912321,2387999746450072080,16108705104347734318,3325147325088526618,2165630946457214431,16297926658023883490,17437337363212525043,4463101169304145629,16069162402630725891,16113208698461880104,14841133043241841178,787249237466227284,2516630315225923039,16216900408761572831,2162910754471226915,17378228991604480479,11737012701864555709,15987532584669028832,17443090145480490531,154228354850147805,16077294238966279647,2791258561620866425,13687594712571210526,5610904739705643554,9141727673945288930,15993040914548846047,1275045545750945694,11767325529763545451,4714691664484709599,2425608353386782481,7408102511168401422,15993389338711682527,12533777107399598078,11382121972230905745,10229557140937123305,5885631543042310311,11087699459000081119,15992492068503756334,6763843475055190115,2441354372637908770,11382493035635613186,1015977190282617431,12684987734077338130,1019262032734764534,3979892287537696]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_84 : List (List Nat) := [[w5,w0,w1337,w3,w14,w68],[w253,w5,w0,w3,w14,w176],[w269,w5,w0,w3,w14,w68,w176],[w269,w5,w0,w3,w68,w176],[w480,w5,w0,w3,w14,w68],[w253,w5,w0,w523,w3,w14,w68],[w253,w5,w523,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_84 : LevelN true s14_T 7 s14_d_7_84 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 345 [2175998877198332393,5828502490657026423,153156006487217043,7160974022316089827,3331798267731174179,18150090210164084274,1288062559053872093,1948663474863465022,17501584095358934514,13167552101411327197,15992334907055529462,18148928554047496255,12831369818798105313,17560709084807536119,16069444766871482077,14834626441779291597,18293340467015204368,12860911011862023684,2441089678802165266,1247867886105593086,12766320388684734768,135436819606736402,1288643137750634513,15699279439803420144,9565070752389115391,18360595212248862193,17375205130390199792,803138139963154397,154118403318545887,155340248499946020,14839935932916505374,1948663474863399445,2170933905794658827,9934782302043311649,16069373984246865444,2166480717275605245,800266352227914208,2162257879391935243,11272058594]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_85 : List (List Nat) := [[w5,w523,w3,w14,w68],[w253,w5,w146,w0,w3,w14,w68],[w253,w5,w146,w3,w14,w68],[w5,w146,w0,w3,w14,w68],[w5,w146,w3,w14,w68],[w253,w5,w0,w500,w14,w68],[w5,w0,w500,w14,w68],[w253,w5,w0,w123,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_85 : LevelN true s14_T 7 s14_d_7_85 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 379 [7922327959032300005,2323928593872326993,1346538845792755458,8060863554859872786,18293342599368344290,1954001658629458732,16329416671181343499,17441063716167294466,1018128116584949197,15992315422932070945,15992896894649098975,16302487355402543819,14839953456384122369,18437163900551160357,804758613087284722,9940765849571888863,5273135725764610833,16096267425125626032,6967914019439057686,5818104309340049119,6609841309826987275,17453945594217279970,11380789830274238349,3003321212926364631,14618609271354154763,18221286658375622182,1071612667013106432,17366250621002378739,1244365495699790125,81647265717360351,9290345974154530527,17729791203156368095,18221286658377149613,14690161588510252801,2381877597627670306,13825472386207446046,17451093272107548127,4472602324692556765,17445549723877245410,17147141249768240589,16077394666242044576,16578349565650869812,14840595240075566577,17450812898189517476,10511983043368104173,15995939111238696415,1021962931511763695,12817277678945960417,2171963033712111793,48442389701088]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_86 : List (List Nat) := [[w5,w0,w123,w3,w14,w68],[w5,w0,w123,w14,w68],[w5,w0,w3,w127,w14,w68],[w5,w0,w3,w14,w68,w176],[w253,w269,w5,w0,w3,w14,w68],[w253,w269,w5,w0,w3,w14],[w253,w269,w5,w0,w3,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_86 : LevelN true s14_T 7 s14_d_7_86 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 409 [1023077372591485417,3468336274034865969,10608573130433180942,17537971200521834526,17357823917483596749,2369900410365489101,1844138143802982627,17376099020801259283,10597569281977717101,16111394431166963513,11280636505217694540,226293640403602931,12775815963332230623,14178089519043776528,12687239473278954260,11380795320988861616,14841642306244401238,453509524731404901,1017850906433750659,16355910505255984632,4472602324909285248,2500134676477436434,13076728313034189582,10925155325348716022,2748090920658330194,16319706049477027363,2387226514310622706,17514181340962878386,17303587254293401837,15613401432412311789,8689505068321547,3319745708671704799,13270946172255465762,153931675716603379,2444875026669629979,3016812799666101983,803327243078419423,17307331027414941151,15992770523826397421,16073718627669237532,12735769488544101918,2224506769147817456,2224510067685846522,17366173838808649261,12689480047400085805,121791467162668528,18311318472510209247,9491404453658672605,15992860684851281979,2440984128877629980,94]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_87 : List (List Nat) := [[w218,w269,w5,w0,w3,w14,w68],[w269,w195,w5,w0,w3,w14,w68],[w195,w5,w0,w3,w14,w68],[w380,w269,w5,w0,w3,w14,w68],[w269,w5,w0,w654,w3,w14,w68],[w923,w269,w5,w0,w3,w14,w68],[w269,w5,w276,w0,w3,w14,w68],[w5,w276,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_87 : LevelN true s14_T 7 s14_d_7_87 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 494 [13259644293728447249,16218286825444404724,8899529682498484352,17633989168265352415,1014205877668291309,16075734692657422216,12487909712136639774,17667303866774303105,16105696863329411821,17148351544189385006,3377667757333995458,9812461744514076191,12683242606553641439,9313126349922829492,13668952117954159023,17108603770397128631,12781758838892001403,16641432702660988407,4530432379169488607,4530400493333376501,8879478744578711400,12965285744854399787,12816978986686132556,1707281075546454814,6155841371549694843,17598061003444564193,16086468627504560013,14842258945833041690,16130994416090288501,15995165056457111036,16225587612815921557,13313746543188674481,17145354225211193347,17908277905087920355,4288604282687077293,9815786650139049695,1508130523502796619,16108121184897904120,18060481730149122471,13067462522137236205,4255413163662373091,13813066770651233177,12096452079902846451,12947999229962598530,9491665927083253508,11599165635244898338,5683319451439051144,613983645157309316,5318174590084992735,9668911373432315784,1029238879862621528,9816296811452402072,4283747826482264075,4288468679218922811,16106259798331707103,5683442596667701582,14834640822705451963,12736706496858627576,338808496394728371,4288034029677476319,9362407153594018783,4263567335497850683,16076757697992412895,16072624819588543169,4962700128498536530,15483158974994182356,12949440883173748959,12962747285732109811,9844291797097832291,4260509559676597173,16085542531942642613,12720662593589345129,12533564901236973043,10357702671157878567,16135498020012625467,17562699202027190012,15993324328164746973,2224761645702176652,953]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_88 : List (List Nat) := [[w1353,w269,w5,w0,w3,w14,w68],[w269,w5,w0,w3,w182,w14,w68],[w269,w5,w0,w182,w14,w68],[w5,w0,w182,w14,w68],[w921,w269,w5,w0,w3,w14,w68],[w269,w5,w0,w183,w3,w14,w68],[w269,w5,w0,w183,w14,w68],[w5,w0,w183,w3,w14,w68],[w5,w0,w183,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_7_88 : LevelN true s14_T 7 s14_d_7_88 := levelStep_fast (nl := 3582) (nx := s14_x_6) (decHints s14_P 488 [12698745081281185408,16115249392937463811,17147306875989003085,10676191396206722,6578367108362010675,9578580558505500507,17145286685045481224,1526144905632743477,12775327165671361355,13020952054660234740,16107189261594652147,13022241412407931356,13268313369906978948,4405345035099234052,10029199242351073341,5683326436324167391,14840309512423732409,18293428026085334796,13969951493203025795,5425542248770286515,4396197080289566525,9078579408906644984,16085533212837542010,12950166504819898345,5442017359958957955,18293512688573396152,12821167729579908594,16590491696014237407,17568866361598561777,2189838587698990445,6692153521632504287,4385931981621092168,850581172742520287,4288474224268482608,14841754274729161912,4270692479600539807,1044846516135028352,8408433731987613663,13424913388734180855,591640542378657284,21128235572682463,12683460019156437835,9575313019110579,16105118880707686475,16128214862944924462,4294344634439536430,6836390420851412703,5538858878860583011,13019908668931817951,17448879005830012676,9919141895910324225,13687488106629215152,16162016843857935346,945438223198183297,1023077372591485417,1022845362541639479,2203167559928592693,1024846950842642912,18221298217595047478,1022332767311957559,17543552005528482528,15955680850808898637,11040480469396416223,14841898161448852979,4458343169875574933,14834576027722723388,12]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_d_7 : List (List Nat) := ((((((s14_d_7_0 ++ s14_d_7_1) ++ (s14_d_7_2 ++ (s14_d_7_3 ++ s14_d_7_4))) ++ ((s14_d_7_5 ++ (s14_d_7_6 ++ s14_d_7_7)) ++ (s14_d_7_8 ++ (s14_d_7_9 ++ s14_d_7_10)))) ++ (((s14_d_7_11 ++ s14_d_7_12) ++ (s14_d_7_13 ++ (s14_d_7_14 ++ s14_d_7_15))) ++ ((s14_d_7_16 ++ (s14_d_7_17 ++ s14_d_7_18)) ++ (s14_d_7_19 ++ (s14_d_7_20 ++ s14_d_7_21))))) ++ ((((s14_d_7_22 ++ s14_d_7_23) ++ (s14_d_7_24 ++ (s14_d_7_25 ++ s14_d_7_26))) ++ ((s14_d_7_27 ++ (s14_d_7_28 ++ s14_d_7_29)) ++ (s14_d_7_30 ++ (s14_d_7_31 ++ s14_d_7_32)))) ++ (((s14_d_7_33 ++ s14_d_7_34) ++ (s14_d_7_35 ++ (s14_d_7_36 ++ s14_d_7_37))) ++ ((s14_d_7_38 ++ (s14_d_7_39 ++ s14_d_7_40)) ++ (s14_d_7_41 ++ (s14_d_7_42 ++ s14_d_7_43)))))) ++ (((((s14_d_7_44 ++ s14_d_7_45) ++ (s14_d_7_46 ++ (s14_d_7_47 ++ s14_d_7_48))) ++ ((s14_d_7_49 ++ (s14_d_7_50 ++ s14_d_7_51)) ++ (s14_d_7_52 ++ (s14_d_7_53 ++ s14_d_7_54)))) ++ (((s14_d_7_55 ++ s14_d_7_56) ++ (s14_d_7_57 ++ (s14_d_7_58 ++ s14_d_7_59))) ++ ((s14_d_7_60 ++ (s14_d_7_61 ++ s14_d_7_62)) ++ (s14_d_7_63 ++ (s14_d_7_64 ++ s14_d_7_65))))) ++ ((((s14_d_7_66 ++ s14_d_7_67) ++ (s14_d_7_68 ++ (s14_d_7_69 ++ s14_d_7_70))) ++ ((s14_d_7_71 ++ (s14_d_7_72 ++ s14_d_7_73)) ++ (s14_d_7_74 ++ (s14_d_7_75 ++ s14_d_7_76)))) ++ (((s14_d_7_77 ++ (s14_d_7_78 ++ s14_d_7_79)) ++ (s14_d_7_80 ++ (s14_d_7_81 ++ s14_d_7_82))) ++ ((s14_d_7_83 ++ (s14_d_7_84 ++ s14_d_7_85)) ++ (s14_d_7_86 ++ (s14_d_7_87 ++ s14_d_7_88)))))))
set_option maxRecDepth 16384 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_7_0 s14_l_7_1) (LevelN_append s14_l_7_2 (LevelN_append s14_l_7_3 s14_l_7_4))) (LevelN_append (LevelN_append s14_l_7_5 (LevelN_append s14_l_7_6 s14_l_7_7)) (LevelN_append s14_l_7_8 (LevelN_append s14_l_7_9 s14_l_7_10)))) (LevelN_append (LevelN_append (LevelN_append s14_l_7_11 s14_l_7_12) (LevelN_append s14_l_7_13 (LevelN_append s14_l_7_14 s14_l_7_15))) (LevelN_append (LevelN_append s14_l_7_16 (LevelN_append s14_l_7_17 s14_l_7_18)) (LevelN_append s14_l_7_19 (LevelN_append s14_l_7_20 s14_l_7_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_7_22 s14_l_7_23) (LevelN_append s14_l_7_24 (LevelN_append s14_l_7_25 s14_l_7_26))) (LevelN_append (LevelN_append s14_l_7_27 (LevelN_append s14_l_7_28 s14_l_7_29)) (LevelN_append s14_l_7_30 (LevelN_append s14_l_7_31 s14_l_7_32)))) (LevelN_append (LevelN_append (LevelN_append s14_l_7_33 s14_l_7_34) (LevelN_append s14_l_7_35 (LevelN_append s14_l_7_36 s14_l_7_37))) (LevelN_append (LevelN_append s14_l_7_38 (LevelN_append s14_l_7_39 s14_l_7_40)) (LevelN_append s14_l_7_41 (LevelN_append s14_l_7_42 s14_l_7_43)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_7_44 s14_l_7_45) (LevelN_append s14_l_7_46 (LevelN_append s14_l_7_47 s14_l_7_48))) (LevelN_append (LevelN_append s14_l_7_49 (LevelN_append s14_l_7_50 s14_l_7_51)) (LevelN_append s14_l_7_52 (LevelN_append s14_l_7_53 s14_l_7_54)))) (LevelN_append (LevelN_append (LevelN_append s14_l_7_55 s14_l_7_56) (LevelN_append s14_l_7_57 (LevelN_append s14_l_7_58 s14_l_7_59))) (LevelN_append (LevelN_append s14_l_7_60 (LevelN_append s14_l_7_61 s14_l_7_62)) (LevelN_append s14_l_7_63 (LevelN_append s14_l_7_64 s14_l_7_65))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_7_66 s14_l_7_67) (LevelN_append s14_l_7_68 (LevelN_append s14_l_7_69 s14_l_7_70))) (LevelN_append (LevelN_append s14_l_7_71 (LevelN_append s14_l_7_72 s14_l_7_73)) (LevelN_append s14_l_7_74 (LevelN_append s14_l_7_75 s14_l_7_76)))) (LevelN_append (LevelN_append (LevelN_append s14_l_7_77 (LevelN_append s14_l_7_78 s14_l_7_79)) (LevelN_append s14_l_7_80 (LevelN_append s14_l_7_81 s14_l_7_82))) (LevelN_append (LevelN_append s14_l_7_83 (LevelN_append s14_l_7_84 s14_l_7_85)) (LevelN_append s14_l_7_86 (LevelN_append s14_l_7_87 s14_l_7_88)))))))
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_7 : 628 = s14_d_7.length := by decide +kernel
def s14_d_8_0 : List (List Nat) := [[w45,w5,w0,w3,w14,w68],[w23,w5,w0,w3,w14,w68],[w24,w5,w0,w3,w14,w68],[w4,w5,w0,w3,w14,w68],[w30,w5,w0,w3,w14,w68],[w51,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_0 : LevelN true s14_T 8 s14_d_8_0 := levelStep_fast (nl := 628) (nx := s14_x_7) (decHints s14_P 362 [17774369855271777579,12656996517890991706,12634282779619562487,13141414100338573224,17717933063132631522,18392507848918151159,645511143905097077,2244187984654964981,8133473499161275133,17532304382803578367,2173922184641071117,14623440581140242661,17358319856319328485,9286245284456409101,5285360290347572827,18311410660833577289,10751670381152971586,15777322465966067935,2250497394754925903,16335469564902792961,4516941414784707429,7174236128680058799,11592093245426840255,1004310004916010804,16097383555565759354,7611328623104145568,7755443811343458062,17775192482988211982,7130581455648250381,7223525745760689140,17780182716313575214,12653722914134109051,16125998238845471734,18090383902300306864,17357635543750837494,8939074954859261842,16425396128521646191,13550751710354316843,13824940335339347499,1006431040647969786,17662938578093662013,16113050404108860685,16123724836320967376,1004549969531502288,1007767544565288734,16203808582743940958,12541947405880989432,15849801022946148111,1084793908691336895,12966108947623644662,14986838744887062754,16076999582743989744,16099853490664422384,1008508210888178928,134844234611154943,5773038586235461106,17870810469014831583,135020156639371052,5725198835321413116,1287802023159236861,8150941457231977972,623273054687]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_1 : List (List Nat) := [[w80,w5,w0,w3,w14,w68],[w336,w5,w0,w3,w14,w68],[w5,w6,w0,w3,w14,w68],[w5,w0,w3,w44,w14,w68],[w7,w5,w0,w3,w14,w68],[w11,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_1 : LevelN true s14_T 8 s14_d_8_1 := levelStep_fast (nl := 628) (nx := s14_x_7) (decHints s14_P 390 [1778835120018673451,16221399686057381109,18383437428795248927,3611312746067333661,1007085254984274543,7850533585808141244,18126802659340514415,17649921741557296998,16108522435948444015,8042568143845520433,10354652893087381242,3593846054958461631,5977106965390643805,4746520171625079392,4746687414517636593,16335628826518494707,14923223153059286786,12978804861982481916,995247267754295775,17451394743594336735,4980403072891102493,5422112201644514802,12679870128462885931,17754473100475233625,14919853596327795213,16082606119360425207,11475276550331385937,5899501458721840946,16092784672032022286,17465486370546864225,3915349858897429833,17741497653082332662,16547946797451937309,1032087058412543585,8047352952664416043,7052512042941140900,16633515198528241244,1035654051182026226,2157630899587412447,6084889999372838183,7526042029922439925,17755848210132642574,7742214487274792733,7886329675544387342,1104797040274169614,16073622768841568097,4746531196304948976,6877523717524951286,5945278277780275679,1582545235841614303,8655340030767526630,6521739579840037343,16081887661185641230,16072885832994675313,16072888032017931649,13778309092084768641,16532725843520184187,17740212234509018467,2158972621594761501,25084216553108281,430559]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_2 : List (List Nat) := [[w5,w220,w0,w3,w14,w68],[w5,w0,w3,w14,w323,w68],[w56,w5,w0,w3,w14,w68],[w39,w5,w0,w3,w14,w68],[w5,w94,w0,w3,w14,w68],[w5,w0,w3,w14,w68,w485]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_2 : LevelN true s14_T 8 s14_d_8_2 := levelStep_fast (nl := 628) (nx := s14_x_7) (decHints s14_P 422 [10511168276698468831,13067017485811260920,14699114356966947581,12754720811286117167,12186175106067420925,18271631218103259615,17796288381737469213,17483500838849546781,16526554719114443293,9952383026168733168,18132019496510661087,2158638322273083350,18055458577722697207,12817068213361031453,12817010472128733008,16098994246627565043,2159953069970683825,16502585307006361515,6494223624276886673,16513396576733737439,16549831066428068528,16567087099707661809,16092650722851233269,16093101247134912705,16094899556698067649,2158844761192920001,16540628481371755884,2158731385120759281,11093135208495386556,18127515892588593631,15122812669760891933,2158017928812945248,17713184331732673853,16108564392389340445,8213389104052566481,18136206511481115919,13496458999131781986,13145931721372533215,16091750557124140539,16092067213730511969,14780235521055390353,18239004464679604703,3323078052481474037,17717687935655207391,16108845867634486813,2160568797069441505,16005218217164334542,16093030655841362917,16072889543846420161,11948295639388803313,12268332770159559135,10706342630341343205,2158053112065946772,13243027527342661439,17489667519566257650,8961028295097079048,17901663796082492703,8990343721117514980,2160304914027118447,7922359300175142847,12937949532320223,17510803630472626911,16091412010190716973,3311783858590840322,17465486082635390848,16071409684294006089,16131082424349056929,16138361204967890641,18159322595289553393,16136448033861652525,3310729425345966098,1359894870299434801,16071086555236740598,16070039869326318098,17659213471572498384,17862730837552116013,5774182087550935085,6210003271828640479,2512765536350114527,5918538250340982608,5960159]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_3 : List (List Nat) := [[w198,w5,w0,w3,w14,w68],[w766,w5,w0,w3,w14,w68],[w5,w0,w17,w3,w14,w68],[w5,w0,w3,w14,w47,w68],[w49,w5,w0,w3,w14,w68],[w41,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_3 : LevelN true s14_T 8 s14_d_8_3 := levelStep_fast (nl := 628) (nx := s14_x_7) (decHints s14_P 416 [3615811243416348658,16079014913462108015,16079296385872432721,16079859337369877409,1033895932815342033,6850002930470548111,17372637620287364877,9358286637288596212,8025363818059259732,17339472032292609535,15145025838701916717,3314406192178192162,16511091172834222595,7198215851901407920,5993711546565259493,6062653606223278309,11731782268892760350,17718787067444439407,5280930356334497309,16105767232140691785,17544214694136248626,7145870323436664644,2159402414087659318,8070786843135827872,3313579360698834419,3314423787938511315,3557674750701687556,207044507186868703,1036249113918935051,6065771747292017395,16084398121439997424,3311135483986600258,18105278645830284948,11885533968109159633,7801043175816159228,4746790145849615915,3106904926772424655,7308571297518067188,7255912478866797838,16637473457570065910,17317149757029095410,7157028371235280173,3131777685912739598,3859689563284796083,3310500727550566293,5971500782941431413,12320532323506511673,17529125082417280921,2160885455624658882,15428758614534060000,2159822496110599990,4818632801965177150,7877604148405804641,16069113048347107171,7124521670069346402,3342342585080680033,1036781049384227551,17430845100681093855,4836299576284413197,2190545880994467789,206959844786483679,14208280569869164366,16097604454113472998,2641986958784354]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_4 : List (List Nat) := [[w5,w0,w170,w3,w14,w68],[w5,w0,w3,w14,w68,w91],[w62,w5,w0,w3,w14,w68],[w222,w5,w0,w3,w14,w68],[w5,w0,w3,w127,w14,w68],[w5,w0,w3,w14,w68,w176]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_4 : LevelN true s14_T 8 s14_d_8_4 := levelStep_fast (nl := 628) (nx := s14_x_7) (decHints s14_P 438 [8266095378476986591,16203729783857242847,14916160545101795184,6032059299876434815,11472499897269624307,3314371010083544984,14280337849682165761,16133633289133843167,16070864339860406114,16086368446221017458,7124468604473339218,17614386284618184300,2190052200078964493,17731271072274309343,17502724342607664941,5107608947139754269,17755210591626138335,9740712396394493741,16584274678382865910,16098806120672865780,7124532376149846898,3310474697817387885,3312770646468850647,16086702699418874855,16082779638743299394,1036816234188765778,2262561778092245215,2494133359427145529,17541065210722406879,10944274412104272157,2512764711715607263,6209890175488488350,16089160185763212787,7111437146739844482,17750463932116366891,17358729136879077421,4909767412626663469,16127658412755283215,17784978856102392593,2158503082146039325,16077397672015557774,13271532519860104786,14582457964741975808,3311493861798972916,16134196185493286872,1287832427220488066,17637030585219609796,17695170117907590914,17661197955306031405,17674708736756623661,16113349449545128733,3311855326326551025,3665652117791760369,17755773579919175159,17769284350406261037,16137855414113903661,3312805303936743010,18095367842756222808,18416028018863251218,10583224026159833017,1391587193593508346,17717406186892956463,1590297682926202381,3310449542962538737,2500159896568389434,195522713221722335,16117008610388475439,3310974619071935681,16103233961645253233,11109810535580117154,2452037232049184517,743902243486621440,17449810222043347446,17955285049292922663,171550122047]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8_5 : List (List Nat) := [[w253,w5,w0,w3,w14,w68],[w269,w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_8_5 : LevelN true s14_T 8 s14_d_8_5 := levelStep_fast (nl := 628) (nx := s14_x_7) (decHints s14_P 164 [16874408546395031282,805580983372488178,16084603454896156149,16857065961562830002,16108019002688351734,16118940050058901938,9286364354863639474,16203677401981263636,1287872391871860215,685074195709829400,18150033560012829151,16078422381715996445,17299784054898290994,12824724375401956909,16135040657635878898,12877957849504677810,15122937974315545271,7795156306305058805,17893610062656029407,18141307898630741037,10952648586801105965,14640622120412959455,1007595616406993951,8897439371354930008,13335685691380053951,6133330669670178295,8205459693732516319,16133853821484408312,11614214578323191489,18028717600505078495,16070582839113921581,3313086779181889890,18343970256491569000,18352977563949744073,64301]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_d_8 : List (List Nat) := ((s14_d_8_0 ++ (s14_d_8_1 ++ s14_d_8_2)) ++ (s14_d_8_3 ++ (s14_d_8_4 ++ s14_d_8_5)))
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := (LevelN_append (LevelN_append s14_l_8_0 (LevelN_append s14_l_8_1 s14_l_8_2)) (LevelN_append s14_l_8_3 (LevelN_append s14_l_8_4 s14_l_8_5)))
def s14_x_8 := toC16 s14_d_8
theorem s14_n_8 : 32 = s14_d_8.length := rfl
def s14_d_9 : List (List Nat) := [[w5,w0,w3,w14,w68]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_9 : LevelN true s14_T 9 s14_d_9 := levelStep_fast (nl := 32) (nx := s14_x_8) (decHints s14_P 40 [17489077330200671071,12622299971276712899,6905143094301422263,7349451833900763893,4541614115276717631,645439103634994687,18239337634707599759,170]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 10 := lowSearch s14_B s14_l_9 (by decide +kernel)

def stop_T : Nat := 3468049581288770696
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,2,10),(4,5,21),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,10,[3,2,5,1,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,10,[3,2,5,1,4],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,7,10,14,15,19,21,26,27,28,29,35,36,42,53,60],[1,2,4,5,6,12,13,17,18,20,23,24,30,31,38,52])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,128,1024,16384,32768,524288,2097152,67108864,134217728,268435456,536870912,34359738368,68719476736,4398046511104,9007199254740992,1152921504606846976]
def stop_QM : List Nat := [2,4,16,32,64,4096,8192,131072,262144,1048576,8388608,16777216,1073741824,2147483648,274877906944,4503599627370496]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10 : List (List Nat) := [[w5,w0,w3,w14,w68,w1362]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [266208]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3468049581288770696
def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [1]⟩, ⟨.and, [14, 12]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 36) (p1 := 38) (p2 := 39) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129673__k13

theorem PEqualNP.Outside.V_meta_129673__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3468049581288770696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3468049581288770696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129673__k13.upper, PEqualNP.Outside.V_meta_129673__k13.lower⟩
