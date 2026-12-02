import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130708__k13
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
def w6 : Nat := 12731870419501494448
def w7 : Nat := 16927600444109941482
def w8 : Nat := 4919131752989213764
def w9 : Nat := 13889313184910721216
def w10 : Nat := 3472328296227680304
def w11 : Nat := 18377781652132396810
def w12 : Nat := 17654379923751630080
def w13 : Nat := 18085043209519168250
def w14 : Nat := 18374966859414961920
def w15 : Nat := 12249977906276641280
def w16 : Nat := 47851476196393130
def w17 : Nat := 18442521884633399280
def w18 : Nat := 1080880403494997760
def w19 : Nat := 11719107999768421026
def w20 : Nat := 18420003542893920160
def w21 : Nat := 11574427654092267680
def w22 : Nat := 9838263505978427528
def w23 : Nat := 3617008641903833650
def w24 : Nat := 12297641735351828480
def w25 : Nat := 14703351238792891404
def w26 : Nat := 18422818335611355050
def w27 : Nat := 18446462603027742720
def w28 : Nat := 6148820867675914240
def w29 : Nat := 281105609588650
def w30 : Nat := 187939178982126
def w31 : Nat := 264913582878960
def w32 : Nat := 6148914326164296960
def w33 : Nat := 224351911726092
def w34 : Nat := 18446463633819894000
def w35 : Nat := 18446742978492890880
def w36 : Nat := 14757394434333920268
def w37 : Nat := 12659529495044140800
def w38 : Nat := 14699973487531969536
def w39 : Nat := 18446463479201071308
def w40 : Nat := 225176545447116
def w41 : Nat := 67555025218437360
def w42 : Nat := 57421771435671756
def w43 : Nat := 18446650250148948650
def w44 : Nat := 18446650542206724846
def w45 : Nat := 57608834441325294
def w46 : Nat := 187647121205930
def w47 : Nat := 262413911912106
def w48 : Nat := 6148895634466620416
def w49 : Nat := 12320347724212513530
def w50 : Nat := 12316969972951591662
def w51 : Nat := 6148821159733690436
def w52 : Nat := 57685860384829692
def w53 : Nat := 280375465148160
def w54 : Nat := 14757394382794312704
def w55 : Nat := 876173328588
def w56 : Nat := 12297829674530810606
def w57 : Nat := 18446537661876225092
def w58 : Nat := 5787213827046133840
def w59 : Nat := 18446727516610621680
def w60 : Nat := 18446743708637331370
def w61 : Nat := 14719114078010526788
def w62 : Nat := 18446556061516125440
def w63 : Nat := 6124988953138320640
def w64 : Nat := 18374967589559402410
def w65 : Nat := 17197820544983690922
def w66 : Nat := 18446686903399861248
def w67 : Nat := 12297904441321516782
def w68 : Nat := 12297922840961417130
def w69 : Nat := 12297642465496268970
def w70 : Nat := 868082074056920076
def w71 : Nat := 14468034567615334600
def w72 : Nat := 4222189086310570
def w73 : Nat := 17365018146037825604
def w74 : Nat := 17365019228369584332
def w75 : Nat := 18446463698244403370
def w76 : Nat := 1095216660650
def w77 : Nat := 71777214289019050
def w78 : Nat := 1085086103938990250
def w79 : Nat := 17361641477096079360
def w80 : Nat := 2814792727920810
def w81 : Nat := 71777149866737664
def w82 : Nat := 71777214291247308
def w83 : Nat := 18446727516610560000
def w84 : Nat := 18374950366743822336
def w85 : Nat := 71777149864509440
def w86 : Nat := 18374950366746050560
def w87 : Nat := 48038393170930346
def w88 : Nat := 18442521884617670400
def w89 : Nat := 47862471310486186
def w90 : Nat := 57434965570800844
def w91 : Nat := 18377765116518727680
def w92 : Nat := 18377781652142882730
def w93 : Nat := 18432388630850633676
def w94 : Nat := 18446744069414584320
def w95 : Nat := 1083695200249511850
def w96 : Nat := 18377781609193209600
def w97 : Nat := 47867990345698542
def w98 : Nat := 18446727568150167756
def w99 : Nat := 17364456269824000170
def w100 : Nat := 18446479116318067780
def w101 : Nat := 264956532490410
def w102 : Nat := 1085102595754478796
def w103 : Nat := 18398876083363840000
def w104 : Nat := 47867990343470284
def w105 : Nat := 17365863666182389930
def w106 : Nat := 17365863666184618188
def w107 : Nat := 18446463698244403404
def w108 : Nat := 1085086103938990284
def w109 : Nat := 17361641541520589004
def w110 : Nat := 1083695157299838720
def w111 : Nat := 18085032170105733120
def w112 : Nat := 1085102532188962560
def w113 : Nat := 14757245141270676548
def w114 : Nat := 1080880407521591040
def w115 : Nat := 1152657617521213440
def w116 : Nat := 12297679264776069666
def w117 : Nat := 18379189044211875840
def w118 : Nat := 67555025202708480
def w119 : Nat := 71777214277877760
def w120 : Nat := 18378328066474377216
def w121 : Nat := 18446744072850558156
def w122 : Nat := 723401731075648170
def w123 : Nat := 18374966922413386410
def w124 : Nat := 16557098969770
def w125 : Nat := 18378344610688466892
def w126 : Nat := 18374966922983820492
def w127 : Nat := 71777149870080000
def w128 : Nat := 868082077290777804
def w129 : Nat := 18374966923839471564
def w130 : Nat := 12297818344407040000
def w131 : Nat := 18374966923839471530
def w132 : Nat := 71776119072358400
def w133 : Nat := 18374686483955384320
def w134 : Nat := 17365863601757880320
def w135 : Nat := 14757394382794312772
def w136 : Nat := 17361641541520588970
def w137 : Nat := 18442505391948759040
def w138 : Nat := 1152656526593949440
def w139 : Nat := 1080881502738251690
def w140 : Nat := 67555089627218090
def w141 : Nat := 12297828652328593954
def w142 : Nat := 18374687579172044970
def w143 : Nat := 18375531991215046860
def w144 : Nat := 1073741824170
def w145 : Nat := 18443912766832312320
def w146 : Nat := 18446744009285041920
def w147 : Nat := 281470681808810
def w148 : Nat := 18446744073706209228
def w149 : Nat := 16557098991530
def w150 : Nat := 18446463698244403200
def w151 : Nat := 280418414821290
def w152 : Nat := 1083678664625356800
def w153 : Nat := 18379188984082333440
def w154 : Nat := 18389305796714496000
def w155 : Nat := 62206919054196940
def w156 : Nat := 18446744069427953868
def w157 : Nat := 1081724843912768034
def w158 : Nat := 18446727559560233130
def w159 : Nat := 1085086039514480640
def w160 : Nat := 57421990479003852
def w161 : Nat := 18432387754677305088
def w162 : Nat := 18446744072277895850
def w163 : Nat := 18422817605466914560
def w164 : Nat := 18229710308707663872
def w165 : Nat := 70369774980956160
def w166 : Nat := 14356319028904140
def w167 : Nat := 17294086451893370880
def w168 : Nat := 17294086455919964160
def w169 : Nat := 67555029245030640
def w170 : Nat := 17294086455935693040
def w171 : Nat := 67555068152381610
def w172 : Nat := 47851768254169326
def w173 : Nat := 18374967735588290508
def w174 : Nat := 71777214277877930
def w175 : Nat := 48076068626287854
def w176 : Nat := 281470681787050
def w177 : Nat := 1085102595181816490
def w178 : Nat := 13892690932950368460
def w179 : Nat := 4222124667371520
def w180 : Nat := 1152641129141698730
def w181 : Nat := 71776119077928960
def w182 : Nat := 18374687579169816780
def w183 : Nat := 70368744188805120
def w184 : Nat := 18446463676769566890
def w185 : Nat := 18376093858838937600
def w186 : Nat := 70369817930629290
def w187 : Nat := 18446744073709486080
def w188 : Nat := 16535624155050
def w189 : Nat := 18446744073709551360
def w190 : Nat := 18443929259506794240
def w191 : Nat := 18446744069431296000
def w192 : Nat := 71777214294589440
def w193 : Nat := 12297820552020238882
def w194 : Nat := 18374966902364635050
def w195 : Nat := 11038065994410
def w196 : Nat := 1085102596613472000
def w197 : Nat := 17365863666187960320
def w198 : Nat := 18446744073692839680
def w199 : Nat := 1085102592335216640
def w200 : Nat := 4222189091880960
def w201 : Nat := 47851841268613290
def w202 : Nat := 48075776568511726
def w203 : Nat := 66992066674950382
def w204 : Nat := 18413248040372076424
def w205 : Nat := 28710885717835878
def w206 : Nat := 262705969688302
def w207 : Nat := 18403677745132797798
def w208 : Nat := 18384537154654240546
def w209 : Nat := 18394107449893519172
def w210 : Nat := 2497847057451721386
def w211 : Nat := 3746770585318588620
def w212 : Nat := 18422817751495802658
def w213 : Nat := 1085102592318504960
def w214 : Nat := 3689572896070696704
def w215 : Nat := 18432201129758315844
def w216 : Nat := 18085043208171727530
def w217 : Nat := 12321755120565660330
def w218 : Nat := 12297923206033615530
def w219 : Nat := 12297641881380716578
def w220 : Nat := 18422817605466914730
def w221 : Nat := 15987178196928613580
def w222 : Nat := 18389041926808731648
def w223 : Nat := 18446744069425725610
def w224 : Nat := 18437173777613507788
def w225 : Nat := 18446742978492891084
def w226 : Nat := 3727629994842259626
def w227 : Nat := 14771750701823216844
def w228 : Nat := 48132216733696170
def w229 : Nat := 14757451553103989964
def w230 : Nat := 18398612222048010240
def w231 : Nat := 3675217672255110912
def w232 : Nat := 12321568203588894720
def w233 : Nat := 3689573772244025292
def w234 : Nat := 18374966855136706560
def w235 : Nat := 18446742978492825600
def w236 : Nat := 1080880450471264170
def w237 : Nat := 17361652515162073770
def w238 : Nat := 17361429550272098352
def w239 : Nat := 57421917464559854
def w240 : Nat := 14757432788391882478
def w241 : Nat := 71964131254643370
def w242 : Nat := 18432388046735081284
def w243 : Nat := 72001514661137646
def w244 : Nat := 71964131268012782
def w245 : Nat := 17361641481138339840
def w246 : Nat := 71964131271355050
def w247 : Nat := 18446463696812769450
def w248 : Nat := 11577242444125307050
def w249 : Nat := 17294102944567852800
def w250 : Nat := 48038393173158570
def w251 : Nat := 18442505391943188480
def w252 : Nat := 72057589754145450
def w253 : Nat := 18446463697385423052
def w254 : Nat := 17365863601763450880
def w255 : Nat := 14699974363705298124
def w256 : Nat := 280375465148330
def w257 : Nat := 57421771426758724
def w258 : Nat := 18374966859426103210
def w259 : Nat := 18374967589572771822
def w260 : Nat := 12297642465496268834
def w261 : Nat := 18374966859428331468
def w262 : Nat := 52636623814918314
def w263 : Nat := 18389322302270537472
def w264 : Nat := 18446518897164091392
def w265 : Nat := 17723336823600906240
def w266 : Nat := 17365862570971299840
def w267 : Nat := 281470681808640
def w268 : Nat := 18374967954631622400
def w269 : Nat := 14757395478010973388
def w270 : Nat := 1099511627520
def w271 : Nat := 12249977906276641450
def w272 : Nat := 12249978636421081770
def w273 : Nat := 12297679848891621922
def w274 : Nat := 186916976765610
def w275 : Nat := 7378697629483820646
def w276 : Nat := 2516987647930278638
def w277 : Nat := 2459565876494606882
def w278 : Nat := 8584554829632927522
def w279 : Nat := 18446743270550667076
def w280 : Nat := 2459808868564401954
def w281 : Nat := 3675218548428439500
def w282 : Nat := 18446743854666219468
def w283 : Nat := 730144440490
def w284 : Nat := 18432388776879521774
def w285 : Nat := 18432107379212156928
def w286 : Nat := 281251638476748
def w287 : Nat := 11574515958619894000
def w288 : Nat := 18398892232440938240
def w289 : Nat := 12288352837779914700
def w290 : Nat := 12297923203170304000
def w291 : Nat := 12288259088664297420
def w292 : Nat := 3689348813882916864
def w293 : Nat := 281470681743360
def w294 : Nat := 12321754755499010730
def w295 : Nat := 12249977906287782570
def w296 : Nat := 18374686483966525440
def w297 : Nat := 18446687779573189836
def w298 : Nat := 18441902704967994572
def w299 : Nat := 9757796331596458
def w300 : Nat := 12297923133019193326
def w301 : Nat := 18446687778714209484
def w302 : Nat := 187649984473770
def w303 : Nat := 18446742978476179200
def w304 : Nat := 281109898919850
def w305 : Nat := 12297641735351872170
def w306 : Nat := 18432107379212222412
def w307 : Nat := 17361641479790960800
def w308 : Nat := 9838263507123752140
def w309 : Nat := 6148914689804861440
def w310 : Nat := 17361641477106565280
def w311 : Nat := 38281183811513002
def w312 : Nat := 18398892593229332480
def w313 : Nat := 17361641480329937088
def w314 : Nat := 17361641477904543792
def w315 : Nat := 47851479623453934
def w316 : Nat := 18446462603027795148
def w317 : Nat := 2863311530
def w318 : Nat := 18229723554386857164
def w319 : Nat := 17361641481122672640
def w320 : Nat := 14699973487545339084
def w321 : Nat := 14757170082422246604
def w322 : Nat := 15982393049595305420
def w323 : Nat := 11596945995831746800
def w324 : Nat := 18446518678120772352
def w325 : Nat := 18446706471270866380
def w326 : Nat := 150263725852842
def w327 : Nat := 3675143635608845226
def w328 : Nat := 13902824189954408688
def w329 : Nat := 3689573990428363980
def w330 : Nat := 18422817604040785920
def w331 : Nat := 3674993371882992384
def w332 : Nat := 18374742559042843392
def w333 : Nat := 18446518892869189632
def w334 : Nat := 18446744069414636748
def w335 : Nat := 18432351247455280588
def w336 : Nat := 67730947078922480
def w337 : Nat := 14757170082422194176
def w338 : Nat := 281470681795788
def w339 : Nat := 3689498931579890346
def w340 : Nat := 14757451334060670924
def w341 : Nat := 18374967731310087372
def w342 : Nat := 18432388629994982604
def w343 : Nat := 187651399417770
def w344 : Nat := 14757395259823292364
def w345 : Nat := 17361641477111808240
def w346 : Nat := 18413248332429852620
def w347 : Nat := 18437173705455828940
def w348 : Nat := 18446742977061235200
def w349 : Nat := 18374686483949813760
def w350 : Nat := 47851476187480098
def w351 : Nat := 280378328416170
def w352 : Nat := 14757170958595522764
def w353 : Nat := 18413248040376532940
def w354 : Nat := 18446479095702224640
def w355 : Nat := 1095216660480
def w356 : Nat := 18446744069414649600
def w357 : Nat := 18446463693949501440
def w358 : Nat := 15987178124200500684
def w359 : Nat := 11574427997689651440
def w360 : Nat := 71776123356184320
def w361 : Nat := 4294967040
def w362 : Nat := 18446742974197923840
def w363 : Nat := 17361641481138401280
def w364 : Nat := 14757395259826634700
def w365 : Nat := 17361641477096079600
def w366 : Nat := 18374966859431673600
def w367 : Nat := 17361377598347673840
def w368 : Nat := 17361641477096140800
def w369 : Nat := 280379760049920
def w370 : Nat := 18422818334185269930
def w371 : Nat := 12297642465496268800
def w372 : Nat := 18446687998616521932
def w373 : Nat := 18374967735601659852
def w374 : Nat := 18432387754677305292
def w375 : Nat := 17216698429492559872
def w376 : Nat := 17207390840222969548
def w377 : Nat := 12288259087233755784
def w378 : Nat := 3684563667122271010
def w379 : Nat := 3689292520605548544
def w380 : Nat := 12297829379609722880
def w381 : Nat := 18446462598732840960
def w382 : Nat := 14766965554206919918
def w383 : Nat := 14757395255531667456
def w384 : Nat := 9847833801217706154
def w385 : Nat := 12321567108377804800
def w386 : Nat := 18374779942438196480
def w387 : Nat := 18446744069414628010
def w388 : Nat := 18446556422293422080
def w389 : Nat := 4278255360
def w390 : Nat := 4294901760
def w391 : Nat := 15987159432502824140
def w392 : Nat := 9838301035402668714
def w393 : Nat := 18389322083230547712
def w394 : Nat := 12250071364765024000
def w395 : Nat := 18446744070273564672
def w396 : Nat := 9838263506551089834
def w397 : Nat := 12297641736783462400
def w398 : Nat := 18432332555757604044
def w399 : Nat := 67818908009165040
def w400 : Nat := 18446744073692774400
def w401 : Nat := 72057589742960640
def w402 : Nat := 3689348595698578176
def w403 : Nat := 14771750482783227084
def w404 : Nat := 47851479048563370
def w405 : Nat := 12297829379620864170
def w406 : Nat := 18446462603027808000
def w407 : Nat := 280379743338240
def w408 : Nat := 14757395259826621644
def w409 : Nat := 12297829379609766570
def w410 : Nat := 17361641477096141040
def w411 : Nat := 18374966855136771840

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

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1 : List (List Nat) := [[w5,w6],[w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w5,w2,w3],[w8,w5,w3],[w5,w9,w3],[w10,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [12816]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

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
def s4_d_1 : List (List Nat) := [[w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 2 := lowSearch s4_B s4_l_1 (by decide +kernel)

def s5_T : Nat := 572528838726256626
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (14757395258967641292,4,[2,0,3],false) := mkSlice (w := 2) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (12297829382473034410,3,[3,1,2],true) := mkSlice (w := 1) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (6148914691236517205,2,[2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[2,0,3],false),(12297829382473034410,3,[3,1,2],true),(1085102592571150095,3,[3,0,1],false),(6148914691236517205,2,[2,3],false)]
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
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,16,32,64,128,256,512,1024]
def s5_QM : List Nat := [1,4,8,2048,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 5 5 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,4,2,3,1,5,6,7,8,9,10,11]]
def s5_d_3 : List (List Nat) := [[w5,w0,w3,w11],[w5,w0,w3,w12],[w4,w0,w3,w11],[w4,w0,w3,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [481]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 4 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w0,w3,w13,w14],[w4,w5,w0,w3,w14],[w4,w0,w3,w14],[w15,w5,w0,w3,w14],[w16,w5,w0,w3,w14],[w5,w0,w3,w14,w17],[w18,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 4) (nx := s5_x_3) (decHints s5_P 23 [2382986279397827123,18036850]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 7 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 7) (nx := s5_x_4) (decHints s5_P 23 [185353979372257760,48221184064]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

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

def s7_T : Nat := 9263482833078222990
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[3,2,1],true),(14757395258967641292,3,[3,2,0],true)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[0]],[1,2,3,7,15],[0,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,128,32768]
def s7_QM : List Nat := [1,16,32,64,256,512,1024,2048,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,4,2,3,6,9,8,10,5]]
def s7_d_2 : List (List Nat) := [[w19,w0,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 1 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w5,w0,w3,w20],[w21,w5,w0,w17],[w19,w0,w3,w14],[w4,w5,w0,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 1) (nx := s7_x_2) (decHints s7_P 2 [36]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 4 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w22,w5,w0,w3,w14],[w21,w5,w0,w3,w14],[w4,w5,w0,w3,w14],[w5,w0,w3,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 4) (nx := s7_x_3) (decHints s7_P 13 [9299231449153]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 4 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 4) (nx := s7_x_4) (decHints s7_P 19 [244164012115366676,918846]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 39970056587575438
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,7],[0,4,5,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,128]
def s8_QM : List Nat := [1,16,32,64,256,512,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 4095 4 12 4096 68736258049 281474976710655 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [992]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 9842767174326323352
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,4,[3,0,1],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,128,2048,32768]
def s9_QM : List Nat := [1,2,4,32,64,256,512,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [2784]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 10995706271387654296
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [8,16,128]
def s10_QM : List Nat := [1,2,4,32,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 31 3 5 32 1057 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,3,2,1]]
def s10_d_1 : List (List Nat) := [[w23,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w5,w0,w13],[w10,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 1 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 2 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 2) (nx := s10_x_2) (decHints s10_P 4 [12816]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 11067764964953987480
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,4,7,8,11,12,15],[0,1,2,5,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,128,256,2048,4096,32768]
def s11_QM : List Nat := [1,2,4,32,64,512,1024,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [2784]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 12304021926451391168
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s12_B s2_B s2_L (by decide +kernel)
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

def s13_T : Nat := 12297853202361663572
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (14757395258967641292,6,[3,2,4,0],true) := mkSlice (w := 2) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (17361641481138401520,6,[3,1,4,0],true) := mkSlice (w := 4) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (281470681808895,6,[1,2,3,0],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (3689348814741910323,5,[0,4,2,3],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (1085102592571150095,5,[0,4,1,3],false) := mkSlice (w := 0) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (71777214294589695,5,[0,4,1,2],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (868082074056920076,4,[3,0,4],true) := mkSlice (w := 2) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (3472328296227680304,4,[3,0,4],true) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (13889313184910721216,4,[4,3,0],true) := mkSlice (w := 6) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (14355442858917939,4,[0,4,2],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (4222189076152335,4,[0,4,1],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SliceProp true s13_R s13_T (264913582878960,3,[0,3,1],true) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SliceProp true s13_R s13_T (17294086455919964160,3,[0,1,4],false) := mkSlice (w := 12) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_16 : SliceProp true s13_R s13_T (225176545447116,3,[0,3,2],true) := mkSlice (w := 2) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_17 : SliceProp true s13_R s13_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(14757395258967641292,6,[3,2,4,0],true),(17361641481138401520,6,[3,1,4,0],true),(281470681808895,6,[1,2,3,0],false),(6148914691236517205,5,[1,2,3,4],false),(3689348814741910323,5,[0,4,2,3],false),(1085102592571150095,5,[0,4,1,3],false),(71777214294589695,5,[0,4,1,2],false),(93823560602965,4,[1,2,3],false),(868082074056920076,4,[3,0,4],true),(3472328296227680304,4,[3,0,4],true),(13889313184910721216,4,[4,3,0],true),(14355442858917939,4,[0,4,2],false),(4222189076152335,4,[0,4,1],false),(18374966859414961920,4,[0,1,2,4],false),(264913582878960,3,[0,3,1],true),(17294086455919964160,3,[0,1,4],false),(225176545447116,3,[0,3,2],true),(14699973487531969536,3,[0,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_17
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(12,[(3,1,2)]),(0,[(1,0,2)]),(2,[(1,2,3)]),(2,[(0,0,2),(1,2,3)]),(9,[(1,0,1)]),(2,[(2,0,2),(1,2,3)]),(1,[(2,0,3)]),(9,[(2,0,1)]),(0,[(1,2,3)]),(1,[(1,2,3)]),(0,[(3,2,3)]),(1,[(3,2,3)]),(2,[(0,0,1)]),(10,[(1,0,1)]),(2,[(0,0,2),(1,4,3)]),(2,[(0,0,2)]),(0,[(2,0,3)]),(2,[(2,1,2),(3,4,0)]),(0,[(2,0,2)]),(2,[(2,0,2)]),(2,[(2,1,2)]),(1,[(1,0,2)]),(8,[(1,0,2)]),(1,[(2,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[1]],[2,4,6,14,15,17,19,21,23,25,27,29,31],[0,1,3,5,7,8,9,10,11,12,13,16,18,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,16,64,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s13_QM : List Nat := [1,2,8,32,128,256,512,1024,2048,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456,1073741824]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 42 42 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[7,6,2,11,3,4,0,12,1,9,8,5,13,17,15,20],[19,14,16,10,37,39,48,51,45,46,47,55,50,43,44,26],[28,33,58,65,52,54,53,27,29,30,49,59,60,36,62,57],[64,66,79,42,70,72,74,31,56,67,61,69,21,22,23,71],[75,24,77,80,32,85,35,89,91,38,87,83,92,94,95,68],[63,73,18,25,34,40,97,93,96,102,105,108,109,112,113,119],[121,76,78,117,122,81,82,130,131,84,86,88,41]]
def s13_d_4 : List (List Nat) := [[w24,w25,w3,w26,w27],[w28,w25,w3,w26,w27],[w29,w5,w25,w3,w27],[w30,w31,w5,w0,w14],[w32,w5,w25,w3,w27],[w33,w5,w3,w34,w35],[w32,w5,w36,w3,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [51]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 7 = s13_d_4.length := rfl
def s13_d_5_0 : List (List Nat) := [[w5,w37,w0,w3,w27,w35],[w29,w5,w38,w0,w3,w27],[w5,w25,w3,w26,w27],[w5,w0,w3,w26,w27,w39],[w40,w41,w5,w3,w26,w27],[w29,w42,w5,w0,w3,w27],[w29,w5,w0,w3,w35],[w5,w25,w3,w14,w27,w43],[w5,w0,w3,w14,w27,w44],[w45,w5,w0,w3,w14,w27],[w46,w5,w25,w3,w14,w27],[w47,w5,w0,w3,w14,w27],[w48,w5,w0,w3,w14,w27],[w32,w5,w38,w0,w3,w27],[w30,w5,w0,w3,w14,w27],[w40,w5,w49,w3,w14,w27],[w5,w50,w0,w3,w27,w35],[w5,w25,w3,w27,w35],[w51,w5,w0,w3,w14,w27],[w33,w5,w3,w14,w27,w34],[w5,w0,w3,w39,w35],[w52,w5,w0,w14,w27],[w42,w32,w5,w0,w3,w27],[w53,w32,w5,w0,w3,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 7) (nx := s13_x_4) (decHints s13_P 82 [13203202476021592753,13119144252300542913,5988434768753198268,3164653520753272363,13377557913530495923,3081501953259451199,13580245868736473746]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w32,w5,w54,w0,w3,w27],[w55,w32,w5,w0,w3,w27],[w5,w56,w0,w3,w27,w35],[w5,w36,w3,w27,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 7) (nx := s13_x_4) (decHints s13_P 10 [231718994916257984]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := (s13_d_5_0 ++ s13_d_5_1)
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append s13_l_5_0 s13_l_5_1)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 28 = s13_d_5.length := rfl
def s13_d_6_0 : List (List Nat) := [[w5,w0,w3,w14,w27,w57],[w40,w58,w5,w3,w14,w27],[w8,w5,w0,w3,w27,w35],[w5,w38,w0,w3,w26,w27],[w42,w5,w0,w3,w26,w27],[w5,w0,w14,w26,w27,w59],[w40,w5,w3,w14,w26,w27],[w5,w0,w3,w26,w27,w35],[w53,w5,w0,w3,w26,w27],[w5,w0,w3,w14,w27,w60],[w29,w5,w0,w3,w14,w26,w27],[w29,w5,w0,w3,w14,w27],[w5,w61,w3,w14,w27],[w5,w0,w3,w14,w26,w27],[w5,w0,w3,w14,w27,w62],[w63,w5,w0,w14,w27,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 28) (nx := s13_x_5) (decHints s13_P 462 [16502655325286043141,9275175528896529984,764105128531800320,11538224695366782474,8316794876337363456,12898362784490921986,1381272687432380421,3110605338287476977,2376391160133018481,15496377330657575607,1094639777038493258,4299304552003680051,12745310575571704765,12948940372913627379,3474249728557973539,12898362323562091347,4820268606925230,8300142579080606724,12689738606014019355,4904773014815646763,135952486782562609,12804543118644878960,12682615621365531058,12844619197229566848,5908970423887534852,2595236671763035494,1099142259292823579,5769080339473477637,1217271530339061886,824440642274919444,81067062176284856,6220318809685885454,108288750327432982,12179722551785832673,8097745389253427354,506108989898094336]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := [[w63,w5,w0,w3,w27,w35],[w5,w9,w0,w3,w14,w27,w43],[w5,w38,w0,w3,w14,w27,w43],[w42,w5,w0,w3,w14,w27,w43],[w5,w0,w3,w14,w64,w27],[w46,w5,w9,w0,w3,w14,w27],[w46,w5,w38,w0,w3,w14,w27],[w46,w42,w5,w0,w3,w14,w27],[w5,w9,w0,w3,w27,w35],[w5,w0,w65,w3,w14,w27],[w5,w0,w3,w14,w27,w66],[w5,w38,w0,w3,w27,w35],[w5,w50,w0,w3,w14,w27],[w5,w25,w3,w14,w27],[w5,w0,w3,w14,w27,w39],[w40,w41,w5,w3,w14,w27],[w42,w5,w0,w3,w27,w35],[w5,w67,w0,w3,w14,w27],[w40,w5,w67,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 28) (nx := s13_x_5) (decHints s13_P 495 [81348954522988801,6392034448924409924,13069537056165029056,4691349056114379794,456642240127968292,306253620157985712,13886944372110524448,6110048973845965637,3869450594498232603,3581245625864173517,17020144621048263629,1121661366377345719,5047277389612471897,12766431233123201636,5860760657422527314,10476874852473318158,2742149776693267321,3652703733434901035,1302299442563583019,12064126471097759611,9803024006551327002,3861042634470876171,2185227274883258655,18208318152217140747,4470682836925091740,4889517423305220281,16513946729730659356,9275639424020262241,3736214731372825481,1128448944752801315,742261199817300573,1054945307129975018,3679726201714309785,4439197868224654187,3878081029301740083,1921264291900764855,6945154317474078289,5937469661942153394,10737989870585971545,16404812502649865525,503473697]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := [[w32,w5,w0,w3,w14,w27,w35],[w32,w5,w0,w3,w14,w27],[w53,w5,w0,w3,w35],[w5,w0,w3,w27,w35,w60],[w32,w5,w0,w3,w27,w35],[w5,w54,w0,w3,w27,w35],[w55,w5,w0,w3,w27,w35],[w5,w68,w0,w3,w14,w27],[w68,w0,w3,w14,w27],[w69,w0,w3,w14,w27],[w53,w5,w68,w0,w3,w27],[w53,w68,w0,w3,w27],[w53,w69,w0,w3,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := levelStep_fast (nl := 28) (nx := s13_x_5) (decHints s13_P 360 [124060211977916961,63617792310204005,419047933615411492,1021157259513627120,16396482200661405744,3098506237740850805,13194204406564893467,1945760763690904433,1164017137941707568,17297999415673040386,3653266680014118689,2390047143099591979,7796605286490552243,3473435311205916524,15687077602343480094,2175999155331865395,3463605780481784603,2162010399408418864,4630299700301092453,3534770522884800546,339089455230084894,1167359398270341603,1490991056189134622,4468099825104053262,72143424953647585,8102028712641392945,2162290916702695904,3796841447507759121,3467261863060956958,1157714777078772555,10858184761470]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (s13_d_6_0 ++ (s13_d_6_1 ++ s13_d_6_2))
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append s13_l_6_0 (LevelN_append s13_l_6_1 s13_l_6_2))
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 48 = s13_d_6.length := by decide +kernel
def s13_d_7_0 : List (List Nat) := [[w22,w5,w0,w3,w14,w27],[w8,w5,w0,w3,w14,w27],[w15,w5,w0,w3,w14,w27],[w5,w0,w3,w14,w26,w27],[w16,w5,w0,w3,w14,w27],[w63,w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := levelStep_fast (nl := 48) (nx := s13_x_6) (decHints s13_P 360 [16432307139705717222,16582504534414255152,11387819664720965187,16504382394650214886,7065682537864029488,289413676762672740,696270505272075862,16430032778203036313,4662497203356722275,16435856195027477524,4468099961763995189,8375361885793292305,5405450624665141572,13056475402675368883,13489159578552324961,1948775654467837712,15129837704134200184,12826282661470342720,7234555896989863089,811919552992167236,4759812509475819039,1383013258628055486,4504965451551712,1202832054171012113,16275184492141549592,4904776736139654176,17510331669137080385,8596650508311081969,236437776]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := [[w5,w0,w3,w14,w27,w43],[w46,w5,w0,w3,w14,w27],[w5,w9,w0,w3,w14,w27],[w5,w38,w0,w3,w14,w27],[w42,w5,w0,w3,w14,w27],[w5,w0,w14,w27,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := levelStep_fast (nl := 48) (nx := s13_x_6) (decHints s13_P 335 [4747361372495676420,15330768582485267170,3413816892140168399,9226472534219881664,75628877567230128,4991754264018829856,1027894817831012366,2237765708100674593,2722643428231726533,6476981325676031806,12891645082574621524,7525168764550913584,10039175641421636894,5973554205257244901,7868774479831965318,5973555714576371939,15120484875218561434,6968622787076646597,5901440530741798158,11104220912481096422,15367704765606762409,6365980895536746073,16549974713070448821,3548470483242575392,16596580836464983451,5979260374918764118,18088998931175035673,2934530090989397200,2290180683851838]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := [[w40,w5,w0,w3,w14,w27],[w40,w5,w3,w14,w27],[w5,w0,w3,w14,w27,w35],[w5,w0,w3,w27,w35],[w53,w5,w0,w3,w14,w27],[w53,w5,w0,w3,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := levelStep_fast (nl := 48) (nx := s13_x_6) (decHints s13_P 303 [1033055224695158085,16578002226514712664,16298580517628077649,7281868760004060513,3412007346351530510,10380343400768032854,7059728738429895360,103647675545591337,1963602593624161307,1671877193037201611,3738650815739146255,12355677349953626549,9345170704425915127,5631700833306652855,16290065944468806401,13453860510047407873,16310632630371434021,1716481400018551539,17506650748780474644,1736156010111918417,1659298299163828747,16221457754852760590,1663814065896632624,18378927169270279713,2816741064739586307,16316563372284641917,42453904689]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := (s13_d_7_0 ++ (s13_d_7_1 ++ s13_d_7_2))
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append s13_l_7_0 (LevelN_append s13_l_7_1 s13_l_7_2))
def s13_x_7 := toC16 s13_d_7
theorem s13_n_7 : 18 = s13_d_7.length := rfl
def s13_d_8 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := levelStep_fast (nl := 18) (nx := s13_x_7) (decHints s13_P 46 [15797780353955686029,13152230753388657643,17729735228058410092,9664634350515902464,141058956754]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 9 := lowSearch s13_B s13_l_8 (by decide +kernel)

def s14_T : Nat := 9259558676077776782
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
def s14_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,7,8,9,10,11,15,23,31],[0,4,5,6,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,128,256,512,1024,2048,32768,8388608,2147483648]
def s14_QM : List Nat := [1,16,32,64,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_6 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [135136]) s14_cfg (LevelN_nil true s14_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 9871478060044159230
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,11,15],[0,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,2048,32768]
def s15_QM : List Nat := [1,256,512,1024,4096,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [992]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 12948046500200494
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32]
def s16_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 4095 4 12 4096 68736258049 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 1080317444951510782
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s17_QM : List Nat := [1,256,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 40127286750384014
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (281470681808895,5,[0,1,3,2],false) := mkSlice (w := 0) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,3,4,2],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,3,4,2],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
def s18_Z : List SliceD := [(281470681808895,5,[0,1,3,2],false),(18446462603027742720,5,[0,1,2,3],false),(1095216660735,4,[0,1,2],false),(6148914691236517205,4,[1,3,4,2],false),(3689348814741910323,4,[0,3,4,2],false),(1085102592571150095,4,[0,1,3,4],false),(361700864190383365,3,[1,3,4],false),(217020518514230019,3,[0,3,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,7,8,9,10,11,15,17,18,19,23],[0,4,5,6,12,13,14,16,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,128,256,512,1024,2048,32768,131072,262144,524288,8388608]
def s18_QM : List Nat := [1,16,32,64,4096,8192,16384,65536,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 8 8 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,2,3,4,5,8,6,7,1]]
def s18_d_5 : List (List Nat) := [[w5,w0,w2,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [2]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 1 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 1) (nx := s18_x_5) (decHints s18_P 26 [8295069630656033362,602921466496934211]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 36027877904351018
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,5,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[0,2,4,6,7,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,32,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304]
def s19_QM : List Nat := [1,4,16,64,128,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_6 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [155616]) s19_cfg (LevelN_nil true s19_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 9404222468949967490
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [2,128]
def s20_QM : List Nat := [1,4,8,16,32,64]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 63 2 6 64 65 4095 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,3,2,1]]
def s20_d_1 : List (List Nat) := [[w4,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_1 : LevelN true s20_T 1 s20_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 0) rfl rfl (by decide +kernel)
def s20_x_1 := toC16 s20_d_1
theorem s20_n_1 : 1 = s20_d_1.length := rfl
def s20_d_2 : List (List Nat) := [[w22,w5,w3],[w4,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 1) (nx := s20_x_1) (decHints s20_P 2 [0]) s20_cfg s20_l_1 s20_n_1 rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 2 = s20_d_2.length := rfl
def s20_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 2) (nx := s20_x_2) (decHints s20_P 4 [12816]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 7668058320836127338
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [2,8,32,64]
def s21_QM : List Nat := [1,4,16,128]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 15 4 4 16 4369 65535 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,3,1,2,5]]
def s21_d_1 : List (List Nat) := [[w5,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_1 : LevelN true s21_T 1 s21_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 0) rfl rfl (by decide +kernel)
def s21_x_1 := toC16 s21_d_1
theorem s21_n_1 : 1 = s21_d_1.length := rfl
def s21_d_2 : List (List Nat) := [[w5,w9,w0],[w5,w9],[w70,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 1) (nx := s21_x_1) (decHints s21_P 1 [0]) s21_cfg s21_l_1 s21_n_1 rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 3 = s21_d_2.length := rfl
def s21_d_3 : List (List Nat) := [[w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 3) (nx := s21_x_2) (decHints s21_P 5 [274960]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 9764515936781633410
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s22_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (12297829382473034410,2,[1,2],true) := mkSlice (w := 1) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[2,0,1],true),(1085102592571150095,3,[3,0,1],false),(12297829382473034410,2,[1,2],true)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(2,[(0,1,2)]),(1,[(0,0,1)]),(1,[(2,0,2),(0,0,1)]),(1,[(2,0,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,7,8,9,10,15],[0,2,3,4,5,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,128,256,512,1024,32768]
def s22_QM : List Nat := [1,4,8,16,32,64,2048,4096,8192,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 9 9 1023 6 10 1024 1127000493261825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,5,2,4,9,10,6,11,3,7,8]]
def s22_d_3 : List (List Nat) := [[w22,w3,w13,w14],[w4,w22,w3,w14],[w5,w71,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 3 [2596]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 3 = s22_d_3.length := rfl
def s22_d_4 : List (List Nat) := [[w22,w5,w3,w14],[w5,w0,w3,w13,w14],[w4,w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 3) (nx := s22_x_3) (decHints s22_P 21 [600988718436020736,11932435]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 3 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 3) (nx := s22_x_4) (decHints s22_P 20 [63385855461548112,236130654]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 9765923311665514370
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,7,8,9,10,15,16,17,18,23,24,25,26,31],[0,2,3,4,5,6,11,12,13,14,19,20,21,22,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,128,256,512,1024,32768,65536,131072,262144,8388608,16777216,33554432,67108864,2147483648]
def s23_QM : List Nat := [1,4,8,16,32,64,2048,4096,8192,16384,524288,1048576,2097152,4194304,134217728,268435456,536870912,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_6 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [155616]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 9259549828445144962
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s24_B s22_B s22_L (by decide +kernel)
def s24_Z : List SliceD := [(281470681808895,6,[0,1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,7,8,9,10,15,23,31],[0,2,3,4,5,6,11,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,128,256,512,1024,32768,8388608,2147483648]
def s24_QM : List Nat := [1,4,8,16,32,64,2048,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_6 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [135136]) s24_cfg (LevelN_nil true s24_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 538049279352604920
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,6,[2,3,1,4],false) := mkSlice (w := 1) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,6,[2,3,1,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,4,5,6,7,11,15,16,17,18,20,21,22,24,25,26],[0,1,2,8,9,10,12,13,14,19,23,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,16,32,64,128,2048,32768,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864]
def s25_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,524288,8388608,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [122848]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 542692035921446792
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s26_B s1_B s1_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,128,256,512,1024]
def s26_QM : List Nat := [1,2,4,16,32,64,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [1248]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 4534631067787607790
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s27_B s21_B s21_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s27_QM : List Nat := [1,16,256,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [1248]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 9260105081817301122
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,7,15],[0,2,3,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,128,32768]
def s28_QM : List Nat := [1,4,8,16,32,64,256,512,1024,2048,4096,8192,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 8191 3 13 8192 67117057 549755813887 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [2016]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 12451517064844979404
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s29_B s2_B s2_L (by decide +kernel)
def s29_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,64,128,1024,2048,8192,32768]
def s29_QM : List Nat := [1,2,16,32,256,512,4096,16384]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 12304046115707207872
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,2,6),(3,17,25),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[6,7,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,8,9,10,11,12,13,16,17,18,19,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [64,128,16384,32768,4194304,8388608,33554432,134217728,536870912,2147483648]
def s30_QM : List Nat := [1,2,4,8,16,32,256,512,1024,2048,4096,8192,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,1073741824]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w5,w0,w3,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 3381691970726276846
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s31_B s3_B s3_L (by decide +kernel)
def s31_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s31_QM : List Nat := [1,16,256,4096,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_3 : List (List Nat) := [[w5,w0,w3,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def stop_T : Nat := 17872799070725603566
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,32,36),(3,1,9),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,9,[3,0,1,4,5],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,1,4,5,3],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,7,[0,1,4,5,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,7,[4,0,1,2,3],true) := mkSlice (w := 32) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,7,[5,2,3,0,1],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (3689348814741910323,7,[5,2,3,0,4],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148914691236517205,7,[5,2,3,1,4],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757395258967641292,7,[2,5,4,0,3],true) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (12297829382473034410,7,[2,5,4,1,3],true) := mkSlice (w := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (11574427654092267680,6,[4,1,5,3],true) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (14757395255531667456,6,[4,0,2,3],true) := mkSlice (w := 34) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (252645135,6,[0,1,4,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (56294136361779,6,[5,2,3,0],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4042322160,6,[0,1,4,3],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (13889313184910721216,6,[4,0,5,3],true) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (12297829379609722880,6,[4,1,2,3],true) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (93823560602965,6,[5,2,3,1],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (5787213827046133840,5,[3,5,1,4],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (3472328296227680304,5,[3,5,0,4],false) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (9838263505978427528,5,[2,5,4,3],true) := mkSlice (w := 3) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4919131752989213764,5,[4,3,2,5],true) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (2459565876494606882,5,[4,3,2,5],true) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (1229782938247303441,5,[5,2,3,4],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (264913582878960,5,[3,5,0,1],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4222189076152335,5,[0,1,5,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (67555025218437360,5,[0,1,4,5],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (15728880,4,[0,1,4],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (4629771061636907072,4,[4,3,5],true) := mkSlice (w := 6) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (9259542123273814144,4,[5,4,3],true) := mkSlice (w := 7) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18764712120593,4,[5,2,3],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (37529424241186,4,[3,2,5],true) := mkSlice (w := 1) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (75058848482372,4,[3,2,5],true) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (150117696964744,4,[3,2,5],true) := mkSlice (w := 3) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (1229782937960972288,4,[4,2,3],true) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (2459565875921944576,4,[4,2,3],true) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (4919131751843889152,4,[4,2,3],true) := mkSlice (w := 34) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (9838263503687778304,4,[2,4,3],true) := mkSlice (w := 35) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (88304527626320,4,[3,5,1],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (52982716575792,4,[3,5,0],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (983055,4,[0,1,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (2314885530818453536,4,[4,3,5],true) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (18446462603027742720,5,[3,0,1,2,5],false) := mkSlice (w := 16) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (18446462598732840960,4,[3,0,1,2],false) := mkSlice (w := 48) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (23925738098196565,4,[1,5,2,4],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (12297641735351828480,4,[3,1,2,5],false) := mkSlice (w := 17) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (17361376567555522560,4,[3,0,1,5],false) := mkSlice (w := 20) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (1095216660735,4,[0,1,5,2],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (1085102592318504960,4,[3,4,0,1],true) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (14355442858917939,4,[0,5,2,4],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (14757170082422194176,4,[3,0,2,5],false) := mkSlice (w := 18) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (2694881440,3,[3,4,1],true) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (723401728212336640,3,[3,4,1],true) := mkSlice (w := 33) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (365072220245,3,[1,5,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (12297641732488560640,3,[3,1,2],false) := mkSlice (w := 49) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (13889101254044418048,3,[3,0,5],false) := mkSlice (w := 22) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55 : SliceProp true stop_R stop_T (202116108,3,[3,4,0],true) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56 : SliceProp true stop_R stop_T (3233857728,3,[3,4,0],true) := mkSlice (w := 6) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57 : SliceProp true stop_R stop_T (868082073854803968,3,[3,4,0],true) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58 : SliceProp true stop_R stop_T (219043332147,3,[0,5,2],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59 : SliceProp true stop_R stop_T (14757170078986272768,3,[3,0,2],false) := mkSlice (w := 50) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60 : SliceProp true stop_R stop_T (11574251045037015040,3,[3,1,5],false) := mkSlice (w := 21) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,9,[3,0,1,4,5],false),(1085102592571150095,7,[0,1,4,5,3],false),(71777214294589695,7,[0,1,4,5,2],false),(18446744069414584320,7,[4,0,1,2,3],true),(281470681808895,7,[5,2,3,0,1],false),(3689348814741910323,7,[5,2,3,0,4],false),(6148914691236517205,7,[5,2,3,1,4],false),(14757395258967641292,7,[2,5,4,0,3],true),(12297829382473034410,7,[2,5,4,1,3],true),(11574427654092267680,6,[4,1,5,3],true),(14757395255531667456,6,[4,0,2,3],true),(252645135,6,[0,1,4,3],false),(56294136361779,6,[5,2,3,0],false),(4042322160,6,[0,1,4,3],false),(13889313184910721216,6,[4,0,5,3],true),(12297829379609722880,6,[4,1,2,3],true),(93823560602965,6,[5,2,3,1],false),(5787213827046133840,5,[3,5,1,4],false),(3472328296227680304,5,[3,5,0,4],false),(9838263505978427528,5,[2,5,4,3],true),(4919131752989213764,5,[4,3,2,5],true),(2459565876494606882,5,[4,3,2,5],true),(1229782938247303441,5,[5,2,3,4],false),(264913582878960,5,[3,5,0,1],false),(4222189076152335,5,[0,1,5,4],false),(67555025218437360,5,[0,1,4,5],false),(15728880,4,[0,1,4],false),(4629771061636907072,4,[4,3,5],true),(9259542123273814144,4,[5,4,3],true),(18764712120593,4,[5,2,3],false),(37529424241186,4,[3,2,5],true),(75058848482372,4,[3,2,5],true),(150117696964744,4,[3,2,5],true),(1229782937960972288,4,[4,2,3],true),(2459565875921944576,4,[4,2,3],true),(4919131751843889152,4,[4,2,3],true),(9838263503687778304,4,[2,4,3],true),(88304527626320,4,[3,5,1],false),(52982716575792,4,[3,5,0],false),(983055,4,[0,1,4],false),(2314885530818453536,4,[4,3,5],true),(18446462603027742720,5,[3,0,1,2,5],false),(18446462598732840960,4,[3,0,1,2],false),(23925738098196565,4,[1,5,2,4],false),(12297641735351828480,4,[3,1,2,5],false),(17361376567555522560,4,[3,0,1,5],false),(1095216660735,4,[0,1,5,2],false),(1085102592318504960,4,[3,4,0,1],true),(14355442858917939,4,[0,5,2,4],false),(14757170082422194176,4,[3,0,2,5],false),(2694881440,3,[3,4,1],true),(723401728212336640,3,[3,4,1],true),(365072220245,3,[1,5,2],false),(12297641732488560640,3,[3,1,2],false),(13889101254044418048,3,[3,0,5],false),(202116108,3,[3,4,0],true),(3233857728,3,[3,4,0],true),(868082073854803968,3,[3,4,0],true),(219043332147,3,[0,5,2],false),(14757170078986272768,3,[3,0,2],false),(11574251045037015040,3,[3,1,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(52,[]),(53,[]),(54,[]),(55,[]),(56,[]),(57,[]),(58,[]),(59,[]),(60,[]),(0,[(0,1,2)]),(1,[(0,0,1)]),(0,[(1,0,4)]),(5,[(0,0,1),(1,5,2)]),(3,[(1,3,4)]),(10,[(1,2,3)]),(6,[(0,0,1),(1,5,2)]),(15,[(1,2,3)]),(0,[(1,0,4),(1,3,4)]),(3,[(1,3,4),(1,0,3)]),(10,[(1,2,3),(1,0,2)]),(15,[(1,2,3),(1,0,2)]),(11,[(0,0,1)]),(0,[(2,0,4)]),(3,[(3,3,4)]),(10,[(3,2,3)]),(15,[(3,2,3)]),(12,[(0,0,1)]),(0,[(1,3,4)]),(36,[(1,0,1)]),(3,[(1,0,3)]),(10,[(1,0,2)]),(6,[(0,0,1),(1,5,4)]),(15,[(1,0,2)]),(12,[(0,0,1),(2,0,2)]),(12,[(2,0,2)]),(36,[(3,1,2)]),(10,[(3,0,3)]),(6,[(2,0,2),(1,5,4)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(2,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2),(3,5,1)]),(4,[(0,0,1),(1,0,3)]),(16,[(0,0,1)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,3),(1,5,3)]),(2,[(2,0,2)]),(0,[(1,0,2)]),(0,[(3,0,2),(1,5,0)]),(0,[(1,0,1),(1,0,2)]),(15,[(1,1,3),(1,0,3)]),(10,[(1,1,3),(1,0,3)]),(0,[(3,0,1),(1,0,2)]),(0,[(1,0,2),(2,1,3)]),(27,[(1,0,1)]),(35,[(1,0,2)]),(0,[(1,0,2),(1,0,3)]),(24,[(2,0,3)]),(25,[(2,0,2)]),(26,[(2,0,2)]),(0,[(2,1,3)]),(0,[(1,0,2),(1,1,3)]),(11,[(1,1,3)]),(32,[(0,1,2)]),(16,[(1,2,3),(0,0,1)]),(50,[(1,0,2)]),(59,[(2,1,2),(1,3,0)]),(35,[(1,0,1)]),(34,[(1,0,1)]),(34,[(1,0,2)]),(10,[(2,0,2),(1,4,3)]),(10,[(2,0,2)]),(0,[(2,3,4)]),(3,[(2,0,3)]),(0,[(3,0,2)]),(0,[(1,0,1),(1,0,3)]),(0,[(2,0,3),(1,0,2)]),(0,[(3,0,3),(1,0,2)]),(0,[(3,0,3)]),(3,[(2,0,4)]),(35,[(3,0,2)]),(33,[(1,0,1)]),(16,[(0,0,1),(2,0,2)]),(16,[(2,0,2)]),(0,[(3,0,1),(3,0,2)]),(15,[(3,0,3)]),(33,[(3,0,2)]),(0,[(2,1,3),(1,5,0)]),(0,[(1,0,3),(3,5,1)]),(0,[(3,0,1),(1,5,4)]),(16,[(3,2,3),(0,0,1)]),(12,[(3,2,3),(0,0,1)]),(33,[(1,0,2)]),(0,[(2,1,3),(3,0,2)]),(0,[(1,2,4)]),(0,[(3,0,2),(1,5,4)]),(30,[(0,1,2)]),(31,[(0,1,2)]),(0,[(3,0,1),(1,3,4)]),(0,[(3,0,1),(1,3,4),(2,2,4)]),(0,[(3,0,1),(2,2,4)]),(0,[(3,0,1),(1,2,4)]),(10,[(1,2,3),(3,2,3)]),(0,[(3,0,1),(2,5,4)]),(42,[(1,0,3)]),(0,[(1,1,4),(2,5,0)]),(42,[(2,1,3),(2,4,0)]),(42,[(1,0,3),(3,0,2)]),(0,[(3,0,1),(1,0,3)]),(0,[(1,3,4),(2,5,0)]),(0,[(1,1,3)]),(11,[(0,1,2),(1,4,3)]),(11,[(0,0,2),(1,4,3)]),(0,[(0,1,3),(1,5,0)]),(12,[(0,0,1),(1,4,2)]),(15,[(1,0,3),(1,2,3)]),(15,[(3,2,3),(1,0,3)]),(0,[(0,2,3),(3,5,0)]),(1,[(0,1,2),(1,1,3)]),(1,[(0,0,2),(1,0,3)]),(1,[(0,0,2)]),(11,[(0,0,2),(1,2,3)]),(0,[(0,1,3),(1,0,3)]),(0,[(0,1,3)]),(11,[(0,0,2)]),(6,[(2,0,2),(0,5,1)]),(12,[(0,0,1),(2,4,2)]),(16,[(0,0,1),(1,4,2)]),(16,[(0,0,1),(2,4,2)]),(0,[(3,0,4),(2,1,3)]),(11,[(2,1,2),(3,4,0)]),(34,[(1,1,2)]),(0,[(2,2,3),(3,5,1)]),(42,[(0,0,3)]),(0,[(3,0,4),(1,0,3)]),(1,[(1,2,4)]),(3,[(2,3,4),(1,0,4)]),(11,[(1,2,3)]),(34,[(2,1,2),(1,0,2)]),(42,[(3,0,3)]),(33,[(2,1,2)]),(1,[(2,0,2),(1,0,3)]),(0,[(2,1,3),(1,0,4)]),(1,[(2,0,2)]),(0,[(2,1,3),(2,0,4)]),(11,[(2,0,2)]),(11,[(2,0,2),(1,2,3)]),(33,[(1,1,2)]),(0,[(1,0,4),(1,0,3)]),(33,[(1,1,2),(1,0,2)]),(0,[(2,0,4),(1,0,3)]),(33,[(1,0,1),(2,3,2)]),(0,[(1,0,3),(2,5,4)]),(0,[(2,1,3),(1,0,3)]),(2,[(2,0,2),(1,5,1)]),(0,[(2,1,3),(1,5,2)]),(0,[(2,1,3),(3,5,2)]),(0,[(2,1,3),(1,5,4)]),(0,[(2,1,3),(0,2,3)]),(26,[(2,0,2),(1,3,1)]),(11,[(2,0,2),(2,1,3)]),(0,[(1,0,1),(2,5,3)]),(10,[(2,0,3)]),(0,[(2,1,4),(1,3,4)]),(0,[(2,1,4)]),(42,[(2,2,3),(1,4,0)]),(0,[(2,2,4),(1,3,4)]),(0,[(2,1,4),(2,2,4)]),(0,[(1,3,4),(3,5,1)]),(42,[(2,1,3),(1,4,0)]),(0,[(1,0,3),(1,2,4)]),(0,[(2,1,4),(1,0,3),(2,2,4)]),(0,[(2,0,3),(2,1,4),(2,2,4)]),(0,[(2,2,4),(2,5,0)]),(42,[(2,0,3)]),(15,[(2,0,2)]),(0,[(2,2,4)]),(0,[(1,0,3),(2,2,4)]),(0,[(2,0,3),(2,2,4)]),(0,[(2,0,3),(1,2,4)]),(0,[(3,0,3),(3,5,1)]),(0,[(3,0,3),(1,2,4)]),(11,[(2,0,3),(1,4,2)]),(11,[(1,2,3),(3,4,0)]),(3,[(0,0,4)]),(11,[(2,0,2),(1,1,3)]),(11,[(1,0,3),(2,4,2)]),(53,[(3,0,2)]),(33,[(1,1,2),(1,3,0)]),(10,[(2,1,2),(1,2,3)]),(29,[(0,0,1)]),(0,[(3,0,3),(1,5,4)]),(4,[(0,0,1),(1,0,2)]),(15,[(2,0,2),(1,4,3)]),(15,[(2,0,3)]),(12,[(0,0,1),(1,0,2)]),(16,[(0,0,1),(1,0,2)]),(0,[(0,0,3),(3,5,1)]),(0,[(0,0,3)]),(2,[(1,0,2)]),(0,[(2,0,3),(3,5,1)]),(0,[(2,0,3),(3,0,3)]),(3,[(0,1,4),(0,0,4)]),(4,[(1,0,2)]),(11,[(2,2,3),(3,4,0)]),(12,[(1,0,2)]),(16,[(1,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[],[0]],[1,2,5,6,23,27,31,32,33,34,44,45,46,47,51,59],[0,4,9,11,13,14,15,17,18,21,36,37,38,39,43,55])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,32,64,8388608,134217728,2147483648,4294967296,8589934592,17179869184,17592186044416,35184372088832,70368744177664,140737488355328,2251799813685248,576460752303423488]
def stop_QM : List Nat := [1,16,512,2048,8192,16384,32768,131072,262144,2097152,68719476736,137438953472,274877906944,549755813888,8796093022208,36028797018963968]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 261 261 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[26,24,12,15,42,16,10,11,2,33,20,3,30,6,9,4],[19,53,7,8,27,31,41,37,29,1,23,22,17,59,5,54],[21,117,78,38,25,49,32,35,44,96,14,28,43,18,39,0],[50,51,34,121,45,36,55,150,57,151,191,13,46,83,86,47],[84,135,100,122,113,90,85,88,109,158,199,136,189,137,71,82],[72,146,87,89,93,140,77,124,111,81,52,91,118,181,134,68],[60,67,125,76,184,120,66,73,104,139,182,80,108,178,133,107],[70,75,216,294,200,65,261,288,297,312,306,262,266,287,314,58],[62,267,269,293,305,308,311,48,368,197,114,264,274,271,376,175],[307,313,315,329,317,391,418,246,188,263,268,282,119,364,296,309],[319,328,420,340,170,95,248,183,265,280,273,375,379,166,298,299],[318,320,321,326,331,332,378,330,347,351,348,350,377,421,431,468],[469,470,474,515,101,278,193,276,277,272,40,373,284,291,292,295],[301,300,310,316,417,426,338,339,341,345,493,516,349,353,360,367],[492,374,392,502,423,428,429,467,238,174,110,141,219,355,275,283],[286,290,407,365,366,424,337,344,486,491,289,334,501,386,397,398],[399,505,506,427,652,463,485,473,475,477,645]]
def stop_d_2 : List (List Nat) := [[w72,w73,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w72,w74,w27,w75],[w76,w72,w74,w27],[w77,w78,w74,w27],[w77,w79,w73,w27],[w80,w81,w82,w83],[w80,w82,w84,w83],[w72,w42,w85,w83],[w72,w42,w86,w83],[w87,w82,w88,w83],[w89,w82,w88,w83],[w72,w90,w14,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 3 [690947881791]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 11 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w91,w92,w93,w83,w94],[w95,w0,w96,w83,w94],[w72,w77,w5,w74,w27],[w72,w42,w77,w5,w83],[w97,w0,w79,w14,w83],[w72,w42,w77,w74,w27],[w77,w79,w74,w27,w98],[w79,w99,w14,w27,w100],[w101,w82,w79,w99,w27],[w72,w77,w74,w27],[w77,w79,w74,w27,w75],[w76,w77,w79,w74,w27],[w80,w82,w83],[w72,w42,w77,w27,w83],[w16,w81,w82,w79,w27],[w16,w82,w79,w84,w27],[w16,w102,w14,w103,w83],[w16,w82,w79,w103,w83],[w16,w104,w79,w14,w83],[w72,w42,w77,w83],[w16,w81,w82,w79,w83],[w16,w82,w79,w84,w83],[w72,w42,w77,w105,w27],[w16,w79,w106,w27,w107]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 11) (nx := stop_x_3) (decHints stop_P 76 [15954389767843217711,1006994385236973583,6848636948974656969,15357083346916474334,17339104679650973398,1877427953190504973,7750006034861049520,7782463362794311821,15492206130537635789,7742002156687390400,393453]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w76,w42,w79,w105,w27],[w72,w42,w79,w27,w75],[w76,w72,w42,w79,w27],[w16,w82,w108,w79,w27],[w16,w82,w79,w109,w27],[w77,w110,w0,w79,w27],[w77,w0,w111,w88,w27],[w77,w24,w0,w88,w83],[w77,w112,w24,w0,w79],[w77,w113,w79,w88,w27],[w77,w114,w113,w79,w27],[w115,w116,w0,w79,w35],[w116,w0,w79,w117,w35],[w118,w112,w116,w0,w94],[w119,w112,w116,w0,w79],[w77,w0,w92,w83],[w5,w14,w120,w83,w121],[w122,w0,w14,w123,w83],[w124,w5,w14,w125,w83],[w122,w0,w14,w126,w83],[w124,w127,w128,w5,w14],[w122,w0,w14,w129,w83],[w77,w130,w0,w88,w83],[w5,w0,w123,w88,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 11) (nx := stop_x_3) (decHints stop_P 39 [17316178505427283099,7753911489800378893,5520867333083558032,13652056277057207183,580689299498925008]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w5,w0,w131,w88,w83],[w85,w77,w128,w14,w83],[w77,w128,w86,w14,w83],[w132,w77,w0,w88,w83],[w77,w0,w133,w88,w83],[w77,w0,w86,w88,w27],[w85,w77,w0,w88,w83],[w77,w0,w86,w88,w83],[w5,w106,w88,w27,w107],[w76,w0,w105,w88,w27],[w77,w0,w134,w88,w27],[w77,w135,w79,w88,w27],[w77,w0,w136,w88,w27],[w87,w82,w79,w88,w27],[w77,w0,w137,w88,w27],[w77,w138,w0,w79,w27],[w77,w139,w0,w79,w27],[w77,w114,w135,w79,w27],[w87,w82,w114,w79,w27],[w77,w114,w0,w137,w27],[w140,w77,w0,w14,w83],[w87,w82,w79,w14,w83],[w77,w0,w14,w137,w83],[w72,w85,w0,w14,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 11) (nx := stop_x_3) (decHints stop_P 38 [15965121031703400236,18198780080269229532,10434234475945647584,9294542946931375631,14828954236289404268,6617103]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w72,w0,w86,w14,w83],[w89,w82,w79,w14,w83],[w77,w0,w14,w137,w35],[w141,w79,w106,w14,w27],[w72,w135,w79,w14,w27],[w77,w0,w79,w142,w14],[w76,w77,w0,w14,w137],[w76,w0,w79,w14,w137],[w76,w0,w14,w137],[w76,w0,w3,w14,w137],[w5,w79,w14,w143,w94],[w144,w0,w14,w145,w94],[w122,w0,w91,w146,w94],[w147,w0,w14,w92,w83],[w5,w120,w125,w146,w94],[w5,w14,w120,w83,w148],[w149,w0,w14,w92,w83],[w147,w0,w79,w92,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 11) (nx := stop_x_3) (decHints stop_P 45 [2157346877017841629,15476282423625215200,16630910339088430796,15052943915424861393,14751202852430335196,10167995665871605238,6136560]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ stop_d_4_3))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 stop_l_4_3))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 90 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w79,w26,w93,w27,w150],[w92,w93,w27,w83,w94],[w92,w93,w83,w94],[w151,w79,w92,w93,w27,w94],[w95,w0,w79,w96,w27,w94],[w152,w95,w0,w14,w83,w94],[w5,w153,w93,w83,w94],[w5,w79,w14,w154,w83,w121],[w16,w155,w79,w27],[w5,w79,w14,w154,w83,w156],[w16,w42,w79,w27,w150],[w157,w5,w79,w74,w14,w27],[w77,w5,w79,w74,w27],[w16,w82,w0,w79,w83],[w124,w42,w5,w79,w14,w83],[w16,w82,w0,w79,w106,w27],[w72,w42,w77,w5,w79,w27],[w16,w82,w79,w99,w27],[w79,w99,w14,w27,w158,w121],[w101,w79,w99,w14,w27,w121],[w77,w79,w74,w27],[w80,w14,w83,w121],[w80,w82,w79,w27],[w16,w82,w79,w27,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 90) (nx := stop_x_4) (decHints stop_P 281 [17379288644880365024,17379288682461327522,17501143188184830114,17397144713723445266,635009126445969331,10173078297754873614,7823527913037271264,7813018605578416207,6728641763793176256,2162266275828235405,1098317454295178907,2233939384515221206,10579483756847957706,15671842673435795581,6724138165241216407,16081801011198434957,6985189608326562401,17780259667651160939,11170614136583622528,16184540337519835935,3774543217588885936,13165921708511410975,6889194741822969542,16149329785158295263,2737306618418922224,7276924059366776463,17431411524522959327,17662992416223620433,2205446563136086006,139279399011420592,16055487969262300430,1070087295364150968,7727049783826633327,482146204450066283,0]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w16,w79,w14,w103,w83,w121],[w16,w82,w79,w83],[w16,w82,w159,w79],[w16,w82,w79,w27,w35],[w16,w82,w79,w14,w27,w107],[w76,w42,w77,w79,w14,w27],[w16,w82,w79,w106,w27],[w72,w42,w77,w79,w27],[w16,w82,w79,w27,w107],[w76,w42,w77,w79,w27],[w16,w82,w79,w3,w27,w107],[w76,w42,w77,w79,w3,w27],[w16,w160,w79,w27],[w5,w79,w161,w88,w27,w121],[w114,w5,w79,w161,w27,w121],[w110,w0,w79,w14,w27,w162],[w77,w0,w79,w14,w163,w27],[w77,w0,w79,w163,w27],[w5,w164,w14,w88,w27,w121],[w165,w0,w79,w14,w27,w162],[w77,w0,w79,w111,w14,w27],[w24,w0,w14,w88,w83,w162],[w24,w0,w79,w88,w35,w162],[w77,w24,w0,w79,w88,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 90) (nx := stop_x_4) (decHints stop_P 271 [17787687840164703117,16171702031433560349,10334472023525230802,13335685173214125578,7884974933666100918,16057236890103704940,13751372992320767694,7725589632272014137,7824494389302615555,15254240598383337421,572413510141545990,7596564780584798704,7794653897519202454,1012749023516269467,17392622825796273343,4528016316226797798,16626959279709406059,14118902543282517696,3213648249404091243,16785692891792535660,14784240214126747597,274787668828409132,16149516619591204246,7849190774192335283,14040390948072444896,14703011157361815729,12734368514501622201,13168361683397558502,15622267886936037062,483788000713251954,4810067851867048811,19034292989063371]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w114,w24,w0,w79,w35,w162],[w77,w114,w24,w0,w79,w27],[w127,w24,w0,w79,w14,w162],[w77,w24,w0,w79,w14,w83],[w112,w24,w0,w79,w14,w162],[w77,w24,w0,w79,w14,w35],[w77,w24,w0,w79,w35],[w166,w82,w5,w79,w14,w27],[w77,w24,w0,w79,w14,w75],[w116,w79,w14,w88,w27,w121],[w114,w116,w79,w14,w27,w121],[w77,w113,w79,w14,w27],[w116,w0,w14,w88,w83,w94],[w116,w0,w79,w88,w35,w94],[w114,w116,w0,w79,w35,w94],[w127,w116,w0,w79,w14,w94],[w116,w0,w167,w79,w35,w94],[w118,w116,w0,w79,w35,w94],[w112,w116,w0,w79,w14,w94],[w119,w116,w0,w79,w14,w35],[w119,w116,w0,w79,w35],[w115,w116,w0,w3,w35,w94],[w116,w0,w168,w79,w35,w94],[w118,w116,w0,w3,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 90) (nx := stop_x_4) (decHints stop_P 152 [14749535385571603500,13597556903921120950,7057914949384036102,13599943731886884528,7768980621757756483,11075342094714401476,16085628575047946134,4648242447778306480,15688505474044238732,15047020866873299698,5330079490985532608,10591920468682127044,10145278112041749684,4596851868029399263,9203374879025139197,12991876981829094579,13479007930075378150,1093478567633001660,4921368951901159243,716288879]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w116,w0,w3,w117,w35,w94],[w41,w116,w0,w79,w35,w94],[w116,w0,w3,w88,w35,w94],[w119,w116,w0,w79,w3,w35],[w169,w116,w0,w3,w35,w94],[w116,w0,w170,w3,w35,w94],[w46,w77,w0,w79,w88,w27],[w46,w77,w114,w0,w79,w27],[w171,w5,w0,w14,w83,w94],[w172,w41,w3,w173,w27,w94],[w174,w113,w79,w3,w14,w27],[w175,w3,w14,w150,w94],[w5,w14,w125,w83,w121],[w77,w0,w79,w92,w27],[w127,w122,w0,w14,w83,w162],[w77,w122,w0,w14,w83],[w5,w14,w125,w83,w162],[w127,w122,w0,w14,w83,w121],[w77,w128,w5,w14,w83],[w124,w128,w5,w14,w83],[w77,w5,w0,w88,w27,w83],[w176,w5,w0,w14,w88,w83],[w130,w0,w14,w88,w83,w162],[w127,w5,w0,w88,w83,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 90) (nx := stop_x_4) (decHints stop_P 210 [14467021965389724850,18292703271085994484,10709521898610977923,36293233660030092,15051183920923917709,15492518875587157499,17343557610874976459,2234827449672146689,2440893126756297200,14628834797207711758,7782336637178842571,103307978094937359,1143278503577126927,18289364931240231158,16131258059771936795,4681509120254213921,15842398909095752159,5497773707701481483,580683828305975311,6985329866444703759,2287067760604163116,14736304973485761732,2159493067849023732,14271767532955766770,17554913651507713492,14060088568869424977,14651889709442202806,14744143]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w77,w5,w0,w88,w83],[w124,w5,w0,w14,w88,w83],[w176,w5,w0,w79,w88,w35],[w76,w5,w0,w79,w88,w27],[w77,w5,w0,w105,w88,w27],[w5,w0,w79,w88,w27,w75],[w176,w114,w5,w0,w79,w35],[w76,w114,w5,w0,w79,w27],[w114,w5,w0,w79,w27,w75],[w5,w0,w79,w14,w123,w27],[w176,w127,w5,w0,w79,w14],[w127,w130,w0,w79,w14,w162],[w77,w130,w0,w79,w14,w83],[w5,w0,w79,w14,w123,w83],[w127,w177,w5,w0,w14,w83],[w124,w127,w5,w0,w79,w14],[w72,w77,w5,w0,w14,w83],[w77,w112,w5,w0,w79,w27],[w176,w112,w5,w0,w79,w14],[w14,w92,w27,w83,w121],[w14,w92,w83,w121],[w79,w92,w27,w35,w121],[w77,w128,w14,w27,w83],[w127,w122,w14,w83,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 90) (nx := stop_x_4) (decHints stop_P 156 [2162607283827241440,2233875566796338527,14658168897203080963,13025654130845349903,14749536113756161718,2158444636725638838,13599269215455279074,16159179985690940892,14644378118544904689,18234505546070559039,15480515486766264800,1004310207392043013,15480515508076732669,18027643234717914837,18234510699267161357,14772950192239975323,1138575141325581356,6731823740345306584,1099149548618222941,483770686927406772]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w77,w128,w14,w83],[w77,w128,w79,w14,w27,w75],[w76,w77,w128,w79,w14,w27],[w77,w0,w88,w27,w83],[w127,w5,w88,w83,w121],[w77,w0,w88,w83],[w72,w0,w14,w83],[w77,w0,w105,w88,w27],[w132,w77,w0,w79,w88,w27],[w77,w0,w79,w88,w27,w75],[w76,w77,w0,w79,w88,w27],[w77,w0,w79,w133,w88,w27],[w77,w178,w79,w27],[w132,w77,w114,w0,w79,w27],[w77,w114,w0,w79,w27,w75],[w76,w77,w114,w0,w79,w27],[w77,w114,w0,w79,w133,w27],[w5,w14,w153,w83,w121],[w77,w159,w0,w14,w83],[w72,w77,w0,w14,w27,w83],[w132,w77,w0,w79,w14,w83],[w77,w0,w79,w133,w14,w83],[w85,w77,w0,w79,w14,w27],[w77,w0,w79,w86,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 90) (nx := stop_x_4) (decHints stop_P 222 [17312101404417841167,580733503061896313,996084795451335135,15188048745130175518,6908801172588645596,18217115399631134966,33598935698234673,18307098348338871823,17824998848924081457,17307881889163251680,996174977465103901,16149568569152031518,13789474309478887923,6268465190151411703,1138645170283925568,7784330565549875454,10511364013690214384,137753345952447708,17573079366468816158,2160843473946493981,14829714816679009620,30406720915873757,7786173514725223532,5215006244157025399,4682846600995979968,14685078391762938988,13708902074501480799,684491579332549820,7826122987726194271,847]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w179,w127,w5,w14,w83,w121],[w127,w177,w0,w14,w83],[w72,w77,w0,w14,w83],[w85,w77,w0,w79,w14,w83],[w77,w0,w79,w86,w14,w83],[w77,w180,w0,w79,w14,w27],[w140,w77,w0,w79,w14,w27],[w77,w159,w0,w79,w14,w75],[w76,w77,w159,w0,w79,w14],[w77,w159,w180,w0,w79,w14],[w140,w77,w159,w0,w79,w14],[w77,w0,w79,w133,w14,w35],[w181,w77,w0,w79,w14,w75],[w72,w77,w0,w105,w14,w27],[w5,w79,w106,w14,w27,w107],[w76,w0,w79,w105,w14,w27],[w72,w0,w79,w14,w27,w75],[w76,w72,w0,w79,w14,w27],[w77,w0,w79,w134,w14,w27],[w132,w77,w0,w79,w14,w75],[w77,w78,w0,w79,w14,w27],[w77,w135,w79,w14,w27],[w77,w0,w79,w136,w14,w27],[w76,w77,w0,w79,w133,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 90) (nx := stop_x_4) (decHints stop_P 168 [14645974336876361975,300701054964448556,1082006517682478596,3602279175804155588,15284650597878268943,12102416907899182848,15284644698683996063,9171332128961311988,13865623160093187849,14762197958929471174,16630911464538691270,4680398884483991024,17410718196034109645,1287934908320759957,16210073234924918781,14893649282220011723,18220668822750176502,2075398150633581654,14527415759689740491,15314480083462441362,5151862858773021132,14554744265795960940]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w76,w0,w79,w133,w14],[w87,w82,w79,w14,w27],[w77,w0,w79,w14,w137,w27],[w77,w0,w14,w137,w27],[w77,w0,w3,w142,w14,w94],[w5,w3,w182,w14,w94],[w76,w0,w79,w3,w133,w14],[w77,w0,w3,w14,w137,w27],[w183,w0,w79,w14,w184,w94],[w144,w0,w79,w14,w185,w94],[w186,w0,w14,w145,w27,w94],[w5,w0,w14,w91,w83,w94],[w122,w0,w92,w83,w146,w94],[w122,w0,w14,w91,w83,w94],[w5,w125,w83,w35,w94],[w151,w0,w14,w92,w83,w94],[w5,w14,w125,w27,w83,w148],[w5,w14,w125,w83,w187],[w5,w125,w83,w146,w94],[w5,w14,w120,w125,w83,w94],[w188,w0,w14,w92,w83,w94],[w5,w14,w125,w83,w148],[w151,w0,w79,w92,w35,w94],[w5,w79,w125,w27,w35,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 90) (nx := stop_x_4) (decHints stop_P 226 [14153772102280725188,15051811436366713542,13170440244895874268,14468299457322994105,16079009515084298680,17423508569999275841,17528537063493561478,14684864459290804070,1039445268033924204,4746631746830519757,14608444756441167567,18218965167830526651,17775915357913965853,17779280806467607325,18117319355396833227,18234495224375275743,16860552153983139487,125833408241137611,12781489314732754880,12749832342796699356,9291067819709939052,13672084645197372672,1653224704052354816,13961114795693244863,17401027048486541511,14633901141611568599,9292573303386599533,580891498766172400,855542539380052157,18234501081362987984,12161386412356]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w5,w79,w125,w27,w35,w189],[w147,w0,w79,w14,w92,w27],[w127,w122,w0,w14,w83,w187],[w122,w0,w14,w190,w83,w94],[w127,w122,w0,w14,w83,w191],[w192,w122,w0,w14,w83],[w127,w5,w0,w88,w83,w187],[w127,w130,w5,w0,w88,w94],[w193,w0,w14,w88,w83,w94],[w5,w0,w194,w88,w83,w94],[w195,w127,w5,w0,w88,w94],[w127,w5,w0,w88,w83,w191],[w196,w5,w0,w88,w27,w35],[w192,w5,w0,w197,w88,w27],[w192,w5,w0,w88,w27,w83],[w192,w5,w0,w88,w83],[w127,w5,w0,w153,w83,w94],[w5,w0,w153,w83,w198],[w5,w0,w14,w153,w83,w189],[w127,w193,w0,w79,w14,w94],[w127,w199,w5,w0,w14,w83],[w192,w112,w5,w0,w79,w27],[w200,w192,w5,w0,w14,w83],[w201,w0,w79,w14,w27,w75]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 90) (nx := stop_x_4) (decHints stop_P 62 [10350712289971272112,9294256585495807440,13672186697905082221,18208060654503789583,18307074842472451136,833087813676234720,4949701710105835294,55141732160]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w76,w201,w0,w79,w14,w27],[w202,w3,w14,w150,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 90) (nx := stop_x_4) (decHints stop_P 6 [225865542434061]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4))) ++ ((stop_d_5_5 ++ stop_d_5_6) ++ (stop_d_5_7 ++ (stop_d_5_8 ++ stop_d_5_9))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4))) (LevelN_append (LevelN_append stop_l_5_5 stop_l_5_6) (LevelN_append stop_l_5_7 (LevelN_append stop_l_5_8 stop_l_5_9))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 218 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w203,w3,w14,w204,w27,w94],[w203,w3,w204,w27,w94],[w205,w3,w14,w27,w94],[w206,w3,w14,w204,w94],[w3,w14,w207,w27,w94],[w22,w5,w0,w14,w88,w83,w94],[w3,w14,w208,w209,w27,w94],[w3,w208,w209,w27,w94],[w210,w79,w14,w27,w121],[w211,w5,w79,w14,w27],[w172,w3,w14,w93,w27,w94],[w3,w14,w212,w93,w27,w94],[w3,w212,w93,w27,w94],[w79,w26,w93,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 333 [905449689048570715,11590395230008744717,14296041163975482203,16198797776654807520,10437568060428772788,2223474586200771995,12733277808159768155,12743411069642977493,4529228809850556633,14043830989955642345,13380424126310699744,11172757296875155669,7329145891041894925,13245906404396407643,15974744781534638569,15825853648038517143,3600438771874257691,16842388735571206091,12804223787352045521,3700651637318719453,3358311627828388282,6799409986676890493,242633344167032298,9079506265589062403,16343810004271050395,13393738921584670304,6655013745986220249,1012577696636164987,13375055056496286043,14603405378922427837,9050403306183842725,2187793282331605883,2207302268115071466,1278373297602059868,3430560747735718990,10812572474839936013,15199947838274599293,235745024]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w119,w79,w26,w93,w27],[w213,w26,w93,w27,w35,w94],[w3,w26,w93,w27,w150,w94],[w3,w26,w93,w150,w94],[w214,w0,w3,w26,w35,w94],[w5,w3,w14,w215,w35,w94],[w5,w3,w215,w35,w94],[w41,w3,w64,w93,w27,w94],[w119,w3,w64,w93,w27,w94],[w79,w216,w93,w27,w35,w94],[w79,w92,w93,w27,w94],[w122,w14,w93,w27,w83,w94],[w122,w14,w93,w83,w94],[w122,w79,w93,w27,w35,w94],[w152,w95,w0,w79,w14,w27,w94],[w188,w95,w0,w79,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 402 [216225584448012769,15767119754970218254,14616391736278637767,3446081732721035996,6980462934053468605,17294125897158268889,17296845890654240947,5692580556918878449,6805484462915735044,1998621731298866144,13671747256887600520,6248389051644887473,13668914912219120053,14033731855394189745,13966438501809500596,12807588343600494994,12807588343600492989,16483953923275809213,16916049880427901361,16916867861461971409,11177097606866129392,2292878571999284254,3178163962594879149,14758855363370356396,14743880345500567069,66761250315628844,12741520612869799980,12542756893999828998,11212780014315892815,13835391232830804729,11169098378968305164,1175176921563841248,10164743849480426225,15626313333463920401,14993310065281926859,6852456699713760776,1367084224060792350,1216126932896378943,53354615860500689,3390657275551084685,3391492183380791069,11083636923843620625,1084539650962030911,15476008460775025421,5031562487249310966,27501]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w95,w0,w14,w27,w83,w94],[w95,w0,w14,w83,w94],[w95,w0,w79,w27,w35,w94],[w159,w5,w14,w93,w83,w94],[w5,w79,w153,w93,w27,w94],[w159,w5,w79,w153,w93,w94],[w119,w5,w79,w93,w27,w35],[w217,w79,w14,w93,w27],[w5,w79,w14,w93,w27,w150],[w218,w79,w14,w93,w27],[w219,w3,w14,w93,w35,w94],[w219,w3,w93,w35,w94],[w3,w220,w93,w27,w94],[w5,w79,w74,w14,w27,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 385 [12948893287398330129,7711278251620897030,482023796053640880,9291964430795277583,13101339919070019421,1098333914741605846,1082287778193389240,12745275937313070597,13506540546595777302,78445116652193462,17400902340196723473,1010143396425896292,5481316221880118289,14323629414418538560,16241378563985533958,7817136380996409600,8965677330916098156,13911756054327289073,2273328255132003334,490099671742573580,21475721315352848,9042432902739395782,6946204366338704353,7782234454009176272,12965988602837258464,5497774497321520384,16144646004959135232,5476391444795482325,15761959594762490080,15126945471975965889,12383660146490987201,12383680560354798555,12407042983421783003,15828933461939080222,2162267452440751067,13455275408563765738,12942006166949076493,16344091007347392569,14038521326013474416,130616839]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w16,w0,w79,w14,w83,w162],[w16,w77,w0,w79,w14,w27],[w16,w155,w3,w27,w94],[w16,w221,w79,w14,w27],[w5,w0,w79,w14,w154,w83,w94],[w5,w0,w3,w14,w222,w150,w94],[w16,w0,w79,w14,w83,w223],[w16,w79,w14,w224,w27],[w16,w42,w79,w27,w35,w94],[w16,w42,w119,w79,w27],[w16,w42,w213,w27,w35,w94],[w16,w42,w3,w27,w150,w94],[w16,w42,w3,w150,w94],[w175,w41,w0,w3,w14,w27,w94],[w175,w0,w3,w14,w35,w94],[w5,w79,w74,w14,w27,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 342 [17350969724004717071,16202812648952551200,16180678028036081873,13597791146008579248,5264210014635463603,17560574817918891721,12258245170511748865,713198124402432891,12961393380487024462,8426405937029951715,2375039741608454576,8424964923792129068,775480104114445484,17350977420619797007,10240609692267499552,10182902666297397728,13046647520800583904,431789115522633228,16073662196634570651,10439200437244391568,652443125558611456,13898405324930403483,1010529251403624729,10655798607372878313,16806888464518283294,4472602358515244561,35199086481087644,43799466433551516,18023180286484808161,2207309182455652146,17907965946952199083,11671855994152558386,729357714503954912,16186485921652809598,12736404388660101167,17735135387958550765,565621293703583073,10583618418174843166,14816683967111559526]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w16,w0,w79,w14,w83,w121],[w16,w82,w0,w79,w14,w27],[w16,w82,w0,w79,w27],[w16,w79,w99,w14,w27,w121],[w79,w99,w14,w27,w121],[w80,w79,w14,w27,w121],[w16,w79,w14,w27,w83,w121],[w16,w79,w14,w83,w121],[w16,w159,w79,w14,w121],[w16,w79,w14,w27,w35,w121],[w16,w82,w79,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 351 [1082791150659575437,17501094738236672213,1082767030130273120,17392709281418644981,3459302946821349200,699431154640711171,700762263577992091,12948750198431083854,11171664579578758633,2160759349125429550,16838966492309930238,11212715030784704656,698074257750884048,17121539658517373083,229854203029233307,16184586428517935980,12825091320203246000,16642790601422734080,17933529402310336493,2277585225170149297,5622156654565956363,17994379268523585517,495062313068305227,17121396725826415501,1006185540620825568,7884395684155678873,635817248441461613,16099079546414825583,6774838177108655377,17933502001414340845,15476258203346779984,15483041736825425630,14327875397011443414,10413289421749766,259864895312801899,12745304621956754286,16387247806135452662,1070096228662066689,15920752431136301886,260644590841358]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w16,w82,w79,w27],[w16,w82,w3,w27,w35,w94],[w16,w82,w3,w14,w27,w107,w94],[w76,w42,w77,w3,w14,w27,w94],[w16,w82,w3,w27,w107,w94],[w76,w42,w77,w3,w27,w94],[w16,w82,w79,w3,w27],[w16,w3,w14,w27,w225,w94],[w226,w0,w79,w14,w27],[w5,w79,w74,w14,w27,w98,w94],[w101,w0,w79,w99,w14,w27,w94],[w5,w79,w74,w14,w27,w187],[w80,w0,w14,w83,w94],[w16,w128,w14,w27,w83,w94],[w16,w128,w14,w83,w94],[w16,w0,w79,w14,w83,w158,w94],[w16,w0,w79,w14,w103,w83,w94],[w16,w0,w79,w27,w35,w198],[w16,w0,w79,w14,w27,w35,w189],[w16,w227,w79,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 383 [13806698480624665059,16080648847817022212,17077700331504996081,12340513808370833904,12946630029860289038,12322748946357542970,219188466551556932,12341761954427919459,13164561247468434190,17310996780487717098,13167037356463582025,1949604290170653366,3187704373695962204,13957134748708397083,4552073739642134962,3317381475207398088,17094870354525957787,5620742942545015967,2162266238302085181,137835031122993180,10096821857222040478,16640969725351066764,10583618111628700875,18208633608469006694,1138039600516755744,2201484035054694402,35485500952317184,10187415935807185132,9291225110245602831,6988682505553507855,17501094737496538640,17402182558427185248,17295528518854693248,15568730683340877920,1216078483400130808,2373976506483277950,17442165447224680692,17730545705612861216,7714953198948045085,15055832638754602255,7718608021481390187,5621030752060638751,3718569688337854619,3187796400]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w16,w0,w79,w14,w27,w150],[w16,w192,w0,w79,w14,w27],[w228,w0,w79,w14,w27],[w16,w229,w79,w14,w27],[w16,w0,w3,w14,w150,w75,w94],[w16,w0,w3,w14,w230,w150,w94],[w119,w5,w3,w14,w39,w187],[w192,w5,w3,w14,w39,w94],[w16,w160,w3,w27,w94],[w5,w79,w14,w161,w27,w121],[w77,w0,w3,w14,w163,w27,w94],[w77,w0,w3,w163,w27,w94],[w5,w0,w79,w163,w88,w27,w94],[w114,w5,w0,w79,w163,w27,w94],[w110,w5,w0,w79,w14,w27,w94],[w119,w5,w0,w79,w14,w163,w27],[w119,w5,w0,w79,w163,w27],[w5,w79,w161,w27,w121],[w231,w5,w79,w27,w121],[w5,w79,w164,w14,w27,w121],[w24,w0,w79,w14,w88,w27,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 365 [11669354863987288832,12683040214405031408,229694274175763379,14756325787704035646,12698758975193276572,14541166487645493507,11171659225348423180,15271877095885824030,18138282532175735216,11669723432146156449,7667354569254075306,16200565926052699658,4157079181241259990,16084594665463911323,14268212262115734944,11008139755725707204,29276556912418606,12805081281249458582,840583175230833072,1953396875609185051,1998502138973268779,17343566253828052271,11207785950046088034,14317446236590416095,13229030348129343921,12862117163616481731,4137524625148684278,10442084785038388172,1084922257799322652,16847006029204339099,15677341530889647792,5497923306864639639,10089404898263051660,16161976830576083689,9020306407561387677,3255706515733590249,5516005805085810477,3311482793149369468,3255368885335777440,13900835436361420364,14317435843723144692,13016798615471495937,115644]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w114,w24,w0,w79,w14,w27,w162],[w24,w0,w79,w14,w83,w162],[w24,w0,w79,w14,w35,w162],[w24,w0,w79,w35,w162],[w77,w24,w0,w79,w14,w27],[w77,w24,w0,w3,w14,w35,w94],[w77,w24,w0,w3,w35,w94],[w166,w82,w5,w3,w14,w27,w94],[w166,w5,w3,w14,w27,w94],[w77,w24,w0,w3,w14,w75,w94],[w24,w0,w3,w14,w75,w94],[w5,w0,w111,w14,w88,w27,w94],[w165,w5,w0,w79,w14,w27,w94],[w24,w5,w0,w14,w88,w83,w94],[w24,w5,w0,w79,w88,w35,w94],[w114,w24,w5,w0,w79,w35,w94],[w127,w24,w5,w0,w79,w14,w94],[w112,w24,w5,w0,w79,w14,w94],[w119,w24,w5,w0,w79,w14,w35],[w119,w24,w5,w0,w79,w35],[w5,w232,w0,w79,w14,w27],[w233,w5,w3,w14,w35,w94],[w233,w5,w3,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 464 [14104346705222724380,17613536421070515697,13166215699240791161,2375286722428608764,1084853242428194923,4561101431467958518,17632986922888072703,17777593171349583075,5093578586144689062,14276180111944500331,17608887576101144978,3815362655248839750,7722770952671753716,13000708413169822667,4811567466344264774,666041180238400622,13963896287722135305,10838313020073161649,16293449092561474800,3358781097246961817,17596961009732024911,17418727687471940725,13308613743781982260,6655265687501058481,1023521489828125628,15860422184833366714,13898593031346183195,13554457515405721037,1953307988034591515,10389229429379515531,17004224394878341625,17307860287691885547,4596896762323225357,13164636416175634639,11100795600044512764,17613572931990241204,12745104478581272982,17777501130401756852,7715814011940659013,7759968131276029199,17636447214915882782,13479067201012759472,1111030173524883126,4271091104915453005,13360938443316214635,8615580396246820502,1111021256433256908,12890053837384181435,12383699116492552999,12374866668986677787,18211427271801932957,12807599307329118788,2209928361843470778,2007228686802820059,11365708509539474395,5243470092212878220,7867]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w116,w79,w14,w27,w121],[w77,w113,w3,w14,w27,w94],[w116,w0,w79,w14,w88,w27,w94],[w114,w116,w0,w79,w14,w27,w94],[w116,w0,w79,w14,w83,w94],[w116,w0,w79,w14,w35,w94],[w116,w0,w79,w35,w94],[w119,w116,w0,w79,w14,w27],[w116,w0,w168,w3,w35,w94],[w41,w116,w0,w3,w14,w35,w94],[w41,w116,w0,w3,w35,w94],[w116,w0,w79,w3,w14,w35,w94],[w213,w116,w0,w14,w35,w94],[w116,w0,w3,w234,w35,w94],[w119,w116,w0,w3,w14,w35,w94],[w119,w116,w0,w3,w35,w94],[w116,w0,w79,w3,w35,w94],[w213,w116,w0,w35,w94],[w116,w0,w3,w14,w235,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 422 [10275944613906586523,16468633565628201263,10101091007515314368,11667060899896531836,14250148647214101946,7492293167747753420,1088883314824164073,8643954893658525172,9015252853462286815,17586306529268439836,13598952450709598038,16438409884520742070,14035406428798764721,2219028833100373575,13599063908706164212,3200729736510488262,17636628633182047356,4746662006828782621,8011413272081325891,14751185113350430534,13027590694833142968,5515867809601336396,4955239716053632140,11060163196211874590,10590656260226325452,14743880821359972164,9652453129837253369,12333866359912247540,9170486690607631436,12805364444331481084,13597153551116317265,14685064235089297196,12740625748378569612,18393227669923385788,14973228508128157095,5110653542843858096,5529497594969726667,2439457978579261726,14680605251045339677,3077396265425968452,1016524171391726228,17451713446872767759,11221766493539388327,9652345527515487522,4524740288376508644,1048436888369310386,14649291172359130292,16054000127022525620,2097866287031643316,2436698274740773348,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w116,w0,w3,w14,w150,w94],[w236,w5,w0,w79,w14,w27,w94],[w5,w0,w79,w14,w64,w83,w94],[w119,w5,w0,w79,w14,w64,w27],[w5,w0,w3,w14,w64,w150,w94],[w46,w0,w79,w14,w88,w27,w162],[w46,w114,w0,w79,w14,w27,w162],[w46,w77,w0,w79,w14,w27],[w5,w0,w237,w14,w83,w94],[w171,w5,w0,w79,w14,w27,w94],[w5,w0,w79,w237,w14,w35,w94],[w46,w5,w0,w14,w88,w83,w94],[w46,w5,w0,w79,w88,w35,w94],[w46,w114,w5,w0,w79,w35,w94],[w46,w127,w5,w0,w79,w14,w94],[w46,w112,w5,w0,w79,w14,w94],[w46,w119,w5,w0,w79,w14,w35],[w46,w119,w5,w0,w79,w35],[w172,w238,w3,w14,w27,w94],[w172,w3,w14,w173,w27,w94],[w172,w3,w173,w27,w94],[w46,w239,w41,w3,w14,w27,w94],[w46,w169,w240,w3,w14,w27,w94],[w119,w241,w240,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 277 [14144605454170107100,2614827472946213114,1111382286209475506,7802428999682040050,17972955266431020148,3529356184802303873,2048043141941092317,14104346912661412272,13335967586908029377,8015296768834843801,11028868633816074648,11055330551176889983,11296069866416747440,14322721134503435465,1111018015731529394,8965695081150103106,13663758868646596396,13597758107793260222,7798842534430190958,17371646302207450894,8448590934206259091,3314384695492218827,18108427973950304705,3312801919731045087,3310512691869593569,7823871027805109010,4810764447160345311,3310920763351910719,14776062347626233650,3766130564351976642,7057919401293212460,16139805546022474740,15110335081026863154,41866523892101809]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w119,w67,w3,w14,w173,w27,w94],[w46,w118,w240,w3,w14,w27,w94],[w46,w240,w170,w3,w14,w27,w94],[w46,w119,w240,w79,w3,w14,w27],[w3,w14,w64,w242,w27,w94],[w3,w64,w242,w27,w94],[w46,w169,w113,w3,w14,w27,w94],[w119,w241,w113,w3,w14,w27,w94],[w119,w116,w3,w14,w173,w27,w94],[w46,w118,w113,w3,w14,w27,w94],[w46,w113,w170,w3,w14,w27,w94],[w46,w119,w113,w79,w3,w14,w27],[w174,w113,w3,w14,w27,w94],[w46,w174,w0,w79,w3,w14,w27],[w46,w45,w41,w3,w14,w27,w94],[w175,w119,w3,w14,w27,w94],[w46,w42,w3,w14,w150,w94],[w77,w3,w14,w173,w27,w94],[w77,w243,w3,w14,w27,w94],[w244,w3,w14,w27,w94],[w241,w0,w3,w14,w187],[w5,w3,w14,w173,w150,w94],[w119,w5,w3,w14,w173,w27,w187],[w5,w245,w14,w173,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 191 [12878901144833432363,9443480893457084850,13406277239206124733,13451347862351884733,13334781480578845863,13668964036096467433,2007337292665827761,7040282681208019931,7835466973081416121,1963817587503284678,801108347161619214,1988650459943001867,1121668238227869467,12433344675777758916,18071469978526218946,12406392970194693264,11176556733833954318,1948681000680364955,13101216623264205646,11176697443123006969,1966265569357044148,17645591251004799259,132718224]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w192,w246,w0,w3,w14,w27,w94],[w192,w5,w3,w14,w173,w27,w94],[w46,w160,w3,w14,w27,w94],[w5,w79,w14,w125,w27,w121],[w122,w0,w14,w88,w27,w162],[w122,w0,w14,w83,w162],[w77,w122,w0,w79,w14,w27],[w5,w79,w14,w125,w27,w162],[w122,w0,w14,w83,w121],[w77,w128,w5,w79,w14,w27],[w5,w0,w14,w88,w27,w83,w162],[w5,w0,w14,w88,w83,w162],[w5,w0,w79,w88,w27,w35,w162],[w77,w5,w0,w79,w88,w27],[w176,w5,w0,w79,w14,w88,w27],[w114,w5,w0,w79,w27,w35,w162],[w77,w114,w5,w0,w79,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 479 [12378884353713486635,1066264987550767963,4157837307393147051,65856075314167961,14137607997898890797,8977645347219752008,16209493252276880848,17294437707707545135,12839554668761738050,17712812768431513852,15136540082330874669,10222327722696629429,15987052361906786189,7712658264731743247,17658338227015178224,4164198226422775,12948343475814822007,266760653100745203,489002359197916937,69788335417657630,9047978479017918495,15016723026575988697,648744367130942204,15480799195062451600,15506702126349211867,1111664991195105496,15839169608235831540,16624492172755925208,40258274896436177,13344974184574415887,3665766548436369654,14800532648752056730,15195304091004824013,1011015774692736256,17581120614424281037,580791681895429407,2746621002104222383,915603129580245791,5908176605796041231,17671985231943557239,6048580891313207089,18211625472704733663,916113238425460563,8511236722710988127,795740075120788399,18293018257348256223,5693588121438052530,10417353991395427066,8088470848671510752,10642620668551297839,915486495255682966,2158473040207065195,8037785004949008310,689578762034196482,2164032250902147136,135303669405054879]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w176,w114,w5,w0,w79,w14,w27],[w127,w5,w0,w79,w14,w27,w162],[w77,w5,w0,w79,w14,w27,w83],[w176,w5,w0,w79,w14,w83],[w130,w0,w79,w14,w83,w162],[w127,w5,w0,w79,w14,w83,w162],[w77,w5,w0,w79,w14,w83],[w77,w159,w5,w0,w79,w14],[w112,w5,w0,w79,w14,w27,w162],[w77,w5,w0,w79,w14,w27,w35],[w77,w5,w0,w79,w27,w35],[w176,w5,w0,w79,w14,w35],[w76,w5,w0,w79,w14,w27],[w176,w5,w0,w79,w35],[w5,w0,w79,w14,w27,w247]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 463 [10850212119274048364,12948354024896265396,5426823230470713795,2234291964905736944,13347425813455435440,8359811670930676947,17072035973200364558,5479696850391714763,17035970517228309355,5534304978400949172,14685095933786429901,13243797590504131316,2375279857411095734,1108150365081781712,16081216019680522950,8205362048912899488,2375039476692654401,5570908700373109943,248224946725597919,5497776973638037983,4754873239275085568,9152738370573557213,8205292460981997583,1044558169769047105,387836235549262320,8103946520145193998,209065817857055696,6714311575715889260,12808251429551474368,5070802541104710579,4662421917182919933,14784257182403983024,14684914899273804544,13164796541169746404,12948100123953136118,17612533143494798403,801162165898969194,14658033628482325515,5534163334530839659,8511232922350308654,14684839757580466495,4738283849061032884,16622820770846622828,1030424142210073072,4930388737561742541,16486494535513334987,13598257046527200433,5527126990459287222,7722651110620652740,4674854089725602604,3183486042036744222,12683332940057151072,71348288]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w53,w77,w5,w0,w79,w27],[w77,w5,w0,w79,w105,w14,w27],[w72,w77,w5,w0,w79,w14,w27],[w77,w5,w0,w79,w14,w27,w75],[w5,w0,w79,w14,w27,w75],[w76,w77,w5,w0,w79,w14,w27],[w79,w14,w92,w27,w121],[w122,w14,w27,w83,w121],[w122,w14,w83,w121],[w122,w79,w14,w27,w35,w121],[w122,w79,w27,w35,w121],[w53,w122,w79,w27,w121],[w77,w128,w79,w14,w27],[w5,w14,w88,w27,w83,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 384 [1011499982818838208,7722622229104307716,2018105221818893312,16135867479313023920,14127514626371402081,719889033135767553,265877264833884191,2264021211857341755,12948100076935374512,16097779379384175683,2183327412535425633,10643054046304537452,15471769377759521942,10319418966858227212,828381522186550785,11212675945303207278,3888524497461669213,13165946787467423117,15234950997738968790,64932788017512694,1082746734285743792,7714232210528339636,1099144282207686507,502381772391495348,1099149711664142544,4679458944239470292,1111110573322339599,13254354289409343732,11195275132911223103,31648371528884317,482003005472825195,3523697301233514160,483767985392969395,2165658299636559979,13033535648091779296,4469460551006579462,15987094672264716139,16133897161751805449,2085328118484885361,2157645807142690192,7877357393929691351,1012763862731511071,560912423707342143,6050437428020284446,984608732175]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w5,w14,w88,w83,w121],[w5,w79,w88,w27,w35,w121],[w77,w0,w79,w88,w27],[w248,w79,w14,w27,w121],[w114,w5,w79,w27,w35,w121],[w77,w114,w0,w79,w27],[w159,w5,w14,w83,w121],[w181,w5,w79,w14,w83,w121],[w127,w5,w79,w14,w27,w121],[w77,w0,w79,w14,w27,w83],[w127,w5,w79,w14,w83,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 379 [7877341135840082144,8562485563231753503,6049706593651712014,6049707023418544863,4557911169569739487,16068865420700618245,1013159313144871328,8390338875582582287,16208464679704463552,16069040273876528926,9358210645514650753,11015939904309304821,998444371629055216,3476180971018116926,17994379270134557104,30235470765700653,5624415993809731903,8040878108024259584,17302432776098613113,2164032250902147136,18195069951423447519,3435694019136774204,15472331890387779032,14181690623743408326,5243395859520686024,4638216054691818756,13899399474083807296,10090040868193349864,481887239127988160,14465715994945585389,34255532676357640,4661423526663741511,4818922257261179360,2157308540461379588,4915993395918226457,13835479180047061471,474740345713241858,289865641463651824,16070937401725119358,8515581317481873,17295066120094347371,32333614404343837,4468228]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w77,w0,w79,w14,w83],[w5,w79,w14,w153,w27,w121],[w5,w79,w153,w27,w121],[w5,w249,w79,w27,w121],[w159,w5,w79,w14,w35,w121],[w53,w159,w5,w79,w121],[w77,w159,w0,w79,w14,w27],[w159,w5,w79,w14,w153,w121],[w159,w5,w79,w153,w121],[w159,w5,w249,w79,w121],[w77,w159,w0,w79,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 360 [8931447585065784351,5229205850630397424,2157296732916489716,13875341894687645911,14933376502992852034,4156829906764582405,13837036205663306651,8935295629926616311,486396210451103968,8965553101879697527,10096626225501356140,1139444157285928572,8974684530436194557,2192160123239800460,14546746078595415180,310187515057784776,7745219925732229374,12817319503985640555,13837036078265297670,16175804160264932360,14162699355089713357,16099396700078334024,7783346522965277329,10838313658010603999,15478263669500710404,14323632508274744845,7817173668324495111,6731756008680898784,13874465034968522092,14143210207853330440,14395412924095514822,8974685031810076631,15014557018589937772,8974581606891977999,8974556678787726476,10132538302371232908,3417380124487704428,13853341698630737367,3449200751342902742,1309069063]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w250,w79,w14,w27,w121],[w5,w14,w251,w27,w121],[w252,w0,w79,w14,w27],[w112,w5,w79,w14,w27,w121],[w77,w0,w79,w14,w27,w35],[w69,w79,w14,w27,w121],[w5,w79,w14,w27,w253],[w53,w181,w5,w79,w121],[w5,w79,w254,w14,w27,w121],[w181,w77,w0,w79,w14,w27],[w77,w0,w79,w105,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 306 [11213406623440582112,8970199168080000992,14466354475584875660,3316552317419374791,5525928840378981579,13538043976210058420,8072633051828040505,16159109745164027760,4674811247946909361,16087988167160094784,198686197515993249,4632480435069437903,16167530137418053600,209902131003394489,16153829147515317134,16432243075922658368,7749687311562424321,136302077982327776,4157838323315902656,8974598772565507072,4063825048946880,8948098031602568060,2164373881954724972,7790671868423581188,3390652165185260752,2068824450907355576,15505326926040457244,9435048463072802671,9358199332129414640,7786161564705304068,27716]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w72,w77,w0,w79,w14,w27],[w132,w77,w0,w79,w14,w27],[w77,w0,w79,w14,w27,w75],[w76,w77,w0,w79,w14,w27],[w77,w0,w79,w133,w14,w27],[w77,w0,w3,w133,w14,w35,w94],[w77,w255,w3,w14,w27,w94],[w181,w77,w0,w3,w14,w75,w94],[w181,w5,w3,w14,w107,w94],[w132,w77,w0,w3,w14,w75,w94],[w132,w0,w3,w14,w75,w94],[w132,w77,w0,w79,w3,w14,w27],[w77,w0,w79,w3,w14,w27,w75],[w77,w135,w3,w14,w27,w94],[w76,w77,w0,w3,w133,w14,w94],[w76,w0,w3,w133,w14,w94],[w76,w77,w0,w79,w3,w14,w27],[w76,w42,w3,w14,w27,w94],[w87,w82,w3,w14,w27,w94],[w77,w0,w79,w3,w133,w14,w27],[w256,w257,w3,w14,w27,w94],[w3,w14,w258,w173,w27,w94],[w3,w258,w173,w27,w94],[w3,w14,w259,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 399 [1082006351998511360,3430506734119306948,12700414839521763083,3395165147623270652,8930798448811417355,4642255674018448384,4957279205435665422,15052944027362282175,9358295436416699612,8277383209434029562,5098326205315426557,13771428092485689132,9358314451135099359,17312058098109128182,16432228423888575005,14918912173863638720,8010826509573701704,13471580345562963447,4570011103831121708,2158570152497464008,5098607817098276057,7405779083611556527,15911471223862589129,801067628520457932,10511187089803708096,2159131599492024002,45562778772794378,17634699344858561307,4675223218143566621,1998502138662044084,15254734076890561550,4268585811380653379,868098631463091005,11497420515813633116,12804210790082976415,1953342999013028283,3322342725031621044,12816978576801668028,16109201807989518147,12817044251276981171,12397876573215930099,14033464605252740635,838577949192731810,2159928069512210955,4259836460302834666,4268573183827638518,2007231160752356157,2007213504860576539,15789087972253817627,2007227793435990811,7131]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w260,w3,w14,w261,w27,w94],[w262,w0,w79,w14,w27],[w5,w221,w79,w14,w27,w35],[w5,w221,w79,w27,w35],[w53,w5,w221,w79,w27],[w5,w0,w79,w263,w27,w35],[w5,w0,w79,w14,w264,w35],[w5,w0,w79,w264,w35],[w183,w186,w0,w79,w14,w27,w94],[w186,w0,w79,w14,w27,w184,w94],[w144,w186,w0,w79,w14,w27,w94],[w186,w0,w79,w14,w185,w27,w94],[w5,w0,w14,w92,w83,w94],[w127,w122,w5,w0,w14,w83,w94],[w122,w0,w92,w88,w27,w94],[w122,w0,w14,w92,w83,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 398 [12731902316077179660,11366439888330213776,126628686611585705,16071580017973988923,7712061281713981409,4295092208336044139,7731554987981193440,12961483370560738941,15052912449223158534,7712626450586561294,482002836601596748,7727617200437059691,12712357735441883166,13836188354511892486,6980650755858785476,11169045183296954468,16169612113495515291,10116927561810186162,4639253964763458411,10108545469354655838,64180730321717444,7740785451747784368,7817594758381285855,12817081015895812867,3565476475746049206,14636159830945767664,17374520035832307953,3310248005697756448,10127488959753871411,1292779156295569517,8096757278639591681,14653971890569938647,7713962418395613131,15015834389384618737,3413143487167663621,17713236806354532210,1013889482012843296,16070479943744999951,15623295870619747122,18208335236702131669,6749521387738733341,15523913477626748267,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w5,w14,w125,w27,w83,w94],[w5,w14,w125,w83,w94],[w5,w79,w125,w27,w35,w94],[w151,w0,w79,w14,w92,w27,w94],[w5,w79,w14,w125,w27,w148],[w5,w79,w14,w125,w27,w187],[w122,w0,w88,w27,w35,w94],[w122,w0,w14,w27,w146,w94],[w122,w0,w14,w88,w27,w187],[w122,w0,w14,w83,w35,w94],[w53,w122,w0,w83,w94],[w127,w122,w0,w14,w27,w83,w94],[w127,w122,w0,w14,w27,w94],[w122,w0,w14,w27,w83,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 433 [9293108634355439631,1153575572506920463,13771475161318166924,15461666475639636241,2157360565530074619,1733623266662342891,18148334483836887519,36299343467515776,8939959734931227055,16077305578765016849,16069052073496006849,1228935905435058881,5971505752095203196,3322444723532992516,5484806938672625600,16166829681064083520,16099530773715066048,15028516755022412977,436296743470608391,10439392443566776070,14137607989917507472,10376472622539723846,16103753377117112272,40540956668071601,157447166375234521,1635088947400027921,2517811335827024654,4268122869682337648,1635088599859925099,15254730336727296798,17830278840466748166,14374557653499052066,15903860312258043678,13262842452396541621,1635088599386674870,8100602104256717259,12713628174312861803,485463781620367052,12712254503828457136,12820599221957377542,558973117329533820,1220107260162072367,3391493021679809271,1156887103760240127,3705736186658098991,485780415098982507,12690706012954493035,460333584134]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w122,w0,w265,w14,w83,w94],[w122,w0,w14,w83,w146,w94],[w127,w122,w0,w14,w83,w94],[w122,w0,w14,w83,w198],[w122,w0,w79,w27,w35,w198],[w122,w0,w79,w14,w27,w35,w189],[w122,w0,w79,w27,w35,w189],[w192,w122,w0,w79,w14,w27],[w127,w5,w0,w88,w27,w83,w94],[w130,w5,w0,w14,w88,w83,w94],[w195,w5,w0,w14,w88,w83,w94],[w127,w5,w0,w88,w83,w94],[w112,w5,w0,w88,w27,w35,w94],[w5,w0,w79,w88,w27,w35,w187],[w5,w0,w79,w88,w27,w35,w189],[w192,w5,w0,w79,w88,w27],[w5,w0,w79,w266,w27,w35,w94],[w114,w5,w0,w79,w27,w35,w187],[w114,w5,w0,w79,w27,w35,w189],[w192,w114,w5,w0,w79,w27],[w5,w0,w14,w153,w83,w94],[w5,w0,w153,w83,w94],[w127,w159,w5,w0,w14,w83,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 470 [6758531884819431261,15052671591523380171,10186404541203273179,16074989563656197647,4680884658007038145,13174672505941308687,3391660416992747004,1226867908053612210,13649121297315328223,1635205847854788715,364517478001348622,13655191928094635888,11249419084124131261,17509765628297236720,15856608867859369343,16243094126677917839,15955564119300444417,17295747499773124973,15954964359265968208,8205873003121413888,482284343063937038,482003270939774980,13190487711884056240,2235682141338728198,7060817180856071936,18260806847591529743,8300144806530965611,48446613150892855,13555269797606916127,9291699861785148176,16082902100138128671,8448496448116225954,1129547122220077003,1657555420478095039,17313558780537740785,3312013654924244269,1153345774599462810,16208714522372988702,11592101763675463183,17315332863565001928,203189134548802845,328704468087933707,1131776656068702272,1131747899873740465,13929075361962803447,1066434680657268510,10116476178128200415,18086540699285359633,7561562848054342139,8577054773184737297,17062886418823248764,16051089432543751371,10123120528975645887,560926679161932924,13839526264665403679,4901481548285538231,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w159,w5,w0,w14,w83,w198],[w112,w5,w0,w14,w83,w94],[w127,w5,w0,w79,w14,w27,w191],[w127,w130,w5,w0,w79,w14,w94],[w193,w0,w79,w14,w83,w94],[w5,w0,w79,w14,w194,w83,w94],[w195,w127,w5,w0,w79,w14,w94],[w179,w127,w5,w0,w14,w83,w94],[w127,w5,w0,w79,w14,w83,w191],[w5,w0,w79,w153,w27,w198],[w5,w0,w79,w14,w153,w27,w189],[w5,w0,w79,w153,w27,w189],[w159,w5,w0,w79,w14,w35,w189],[w192,w159,w5,w0,w79,w14],[w159,w5,w0,w79,w153,w198],[w159,w5,w0,w79,w14,w153,w189],[w159,w5,w0,w79,w153,w189],[w112,w5,w0,w79,w14,w27,w189],[w112,w5,w0,w79,w14,w27,w187],[w69,w0,w79,w35,w94],[w267,w5,w0,w79,w35],[w5,w227,w79,w14,w27,w35],[w5,w0,w79,w14,w150,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 417 [1625549185592617835,1154051875809789809,14684831286846046273,13741040448365890700,4688251627612079230,8071854612375732288,17505875551125897007,13601398003982007631,2375281631532201660,14395695472830755300,10591835063444195266,10705888151143194315,3197824093833460921,8424947289297288381,17643992785829933791,7124430384473828268,11249420101672836607,1228584453609333471,1154821926687734879,17365998939590869489,13976673022872293304,2269548065432137840,16127514170865032700,13976577055632901631,10375568330898284541,16163379617615445979,15840802357562636741,12749885091015016379,2288382699599427808,16195489692566799868,13865476046276968720,9015633660504707078,6880110181501427456,15879624099735997948,15861515627995672079,873417685954119375,15039765490509872461,7767420503982100436,1216042288724881889,4472602471512007742,16149462987277861020,487761080255258179,980460992397918060,13836399479883828635,4469549118163542244,483767984368959564,16211637066038004782,2000699456]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w5,w227,w79,w27,w35],[w5,w0,w79,w150,w35],[w192,w5,w0,w79,w14,w27,w35],[w192,w5,w0,w79,w27,w35],[w5,w229,w79,w14,w27,w35],[w5,w0,w79,w268,w27,w35],[w5,w269,w79,w14,w27,w35],[w5,w229,w79,w27,w35],[w5,w269,w79,w27,w35],[w53,w5,w227,w79,w27],[w53,w192,w5,w0,w79,w27],[w53,w5,w229,w79,w27],[w181,w5,w0,w79,w14,w150],[w192,w5,w0,w79,w14,w27,w150],[w192,w5,w0,w79,w197,w14,w27],[w200,w192,w5,w0,w79,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 338 [13901789575379951180,630755462698767348,5477714479519137356,4682915040291369184,289888507615559774,793759730630673412,13164033871131571895,792649270098707654,1102333731054226180,12889435125870511307,12743414992283069190,5497774467939565785,8103066876361591808,7712046989898728416,5476460730167618304,16173676270257740804,15687281051584628403,343610904471984560,506441679772599488,1038926229346190398,136387881671901421,1028167342150651468,16158986433112171660,7728437606748382896,16450594509157041636,5477500865013351429,2183188097221779502,5506612912964957408,2191916767783942988,39457111927210976,13393775960664065164,18424226850550075327,995290298995911965]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w201,w0,w79,w14,w27],[w172,w3,w14,w27,w35,w94],[w213,w69,w0,w35,w94],[w270,w5,w0,w3,w14,w27],[w53,w192,w271,w0,w3,w94],[w272,w0,w3,w14,w150,w94],[w273,w0,w3,w14,w150,w94],[w274,w42,w3,w14,w150,w94],[w192,w271,w0,w3,w14,w150,w94],[w271,w0,w3,w14,w150,w94],[w201,w0,w3,w14,w27,w75,w94],[w76,w201,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 218) (nx := stop_x_5) (decHints stop_P 163 [4251892693129301373,16171560932577602574,971947925247559640,16167582973764947424,12685177543345577537,10444053147432963003,15842779613021340127,17359902321723296731,17359907750924731442,2463742840134351664,12455948780411054955,3529349087549202396,18069044554064695780,12448225118909554593,15793046664097049614,12430490292239260891,1121664871180017422,13167907138853454025,6614976351750435254,1067101442627279708]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ (stop_d_6_9 ++ (stop_d_6_10 ++ stop_d_6_11)))) ++ (((stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14)) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17))) ++ ((stop_d_6_18 ++ (stop_d_6_19 ++ stop_d_6_20)) ++ (stop_d_6_21 ++ (stop_d_6_22 ++ stop_d_6_23)))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append stop_l_6_9 (LevelN_append stop_l_6_10 stop_l_6_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14)) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17))) (LevelN_append (LevelN_append stop_l_6_18 (LevelN_append stop_l_6_19 stop_l_6_20)) (LevelN_append stop_l_6_21 (LevelN_append stop_l_6_22 stop_l_6_23)))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 409 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w2,w3,w14,w204,w27,w94],[w275,w3,w14,w27,w94],[w203,w22,w3,w14,w27,w94],[w206,w22,w3,w14,w94],[w22,w5,w0,w79,w14,w88,w27,w94],[w114,w22,w5,w0,w79,w14,w27,w94],[w22,w5,w0,w79,w14,w83,w94],[w119,w22,w5,w0,w79,w14,w27],[w22,w5,w0,w3,w14,w150,w94],[w276,w5,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 376 [358950201074654299,17463602719701818971,13893839848800104965,13092457615785513169,2021303337334219205,15680085656209341453,6585870533588298458,17707432067335434722,4278619806076119781,911387654143325806,2178526569336409691,16577201413336862331,358950256918127539,13094878976411021514,17127721231076507245,13971204953946095203,2332620782676369888,16581756173937796622,17373775876466802353,12894302395390162851,3392604902778749151,7044669684844346220,17883656644356978221,6727742041078714289,8959063414406900683,284931572766077419,15408921192687421383,18209548403212108283,17492757272406921044,5732170821177171203,13166203414542350533,1512135721445939142,13244012298180015439,4267566190849535356,14048525711184914702,12499237654099065615,11157968903528616313,10851022614234785453,16918633677794848662,1082835266457947584,17294683697011716595,14827895576564841264,12430488162737635578,15914649021158534316,7772329786947365739,107]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w206,w5,w0,w3,w14,w35,w94],[w206,w5,w0,w3,w35,w94],[w206,w53,w5,w0,w3,w14,w94],[w206,w53,w5,w0,w3,w94],[w277,w3,w14,w209,w27,w94],[w278,w0,w3,w14,w27,w94],[w5,w3,w14,w209,w27,w35,w94],[w5,w3,w209,w27,w35,w94],[w5,w3,w14,w57,w35,w94],[w5,w3,w14,w27,w279,w94],[w46,w8,w3,w14,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 353 [15801764722871510194,8866597559428111240,5887642128239157896,10020036041145785118,1970520243774524187,12962111429035106741,15904975192991693607,4766008779118075065,12847413097156797998,17129492702095615268,1969518155715763072,13178111203736663525,14680551414601265706,8866495556180298564,12849300233448618779,6751372950851665341,16540467006869805838,12951139638386076448,2473006462485539283,1031801167255654837,13452861981359977755,5528692708235480618,6188525172188502846,13065203866485502178,13599657987355577937,5887702407766535100,4675487646492203822,18061037472188157108,17359787832121450340,16407707585981602774,2175768645762693946,1047964475633906658,3106986263458843515,16407470171233707326,12962272690344945073,25285253603]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w280,w0,w3,w14,w27,w94],[w53,w5,w3,w209,w27,w94],[w210,w3,w14,w27,w94,w121],[w210,w0,w79,w14,w27,w94],[w211,w5,w3,w14,w27,w94],[w15,w0,w79,w14,w27,w162],[w16,w3,w26,w93,w27,w94],[w16,w42,w3,w26,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 373 [6142448626682236508,6632496427753977131,14115704398253284363,10361649081226876357,16549696320116251839,15193472063291647952,13448842104706653090,723772269463735200,3275507674374131757,16330850162947665152,14258970758947151361,13912114930211995875,14491478712942444817,3127058508029073,1237664357856121133,5695276913710177069,9084008696996823767,18201961542601017600,16319650297808648990,17276864473788040129,14116038413637409697,7926862490307011055,14294671629721133614,13837059622482542689,127226809971077121,16175291536311559920,4286865972888443801,208204487867775772,11810040108645228091,13951049821937642170,3451368896917720089,6674576175344606000,11594531125389581148,11665942383800928780,14250335032488344155,14490826152165619125,13670049696902126617,13668526416530703813,13]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w5,w3,w14,w161,w93,w27,w94],[w5,w3,w161,w93,w27,w94],[w281,w5,w3,w14,w27,w94],[w24,w0,w3,w14,w26,w35,w94],[w24,w0,w3,w26,w35,w94],[w67,w3,w14,w93,w27,w94],[w116,w3,w14,w93,w27,w94],[w29,w5,w0,w3,w14,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 418 [13428796260106394636,14606798371980426181,1129202980468673210,14037651851928978129,14035909207793001412,12835371121352618947,890600416346967194,16311013158587993180,6677444875644575937,12887809897280639247,14040302981583086298,11029582129773208516,5900467105005036204,6273262872883987739,2169569249165302748,13055877170650176604,7718376286350193596,3754747927462636317,6756896649024056915,1953395776081877790,15788453831363992539,15910052267929877531,16531530521028291531,3268239885286367667,6581366208179624749,12860888716045278075,6585870533586827189,6569922116652444941,15047329895407562075,12509219922349637842,2172339599600628706,16930999739793724122,12860911264590181810,3286270499636029991,3300183180691485402,11296120841149558171,2475742456753040585,12847452185687297577,13310530422016450993,1968553641077198216,13309574022077460965,1968554121204816049,6636929106438790107,4308710964202290268,3512819074107]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w29,w5,w0,w3,w35,w94],[w79,w14,w26,w93,w27,w94],[w3,w26,w93,w27,w35,w94],[w119,w3,w26,w93,w27,w94],[w3,w14,w26,w27,w282,w94],[w29,w3,w14,w93,w27,w94],[w3,w14,w26,w27,w39,w94],[w283,w3,w14,w93,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 386 [1958420084827051189,16538658308473215758,5887701916646775680,12807587413364120414,13960509848207339965,5529220481853537723,647975100436139188,1251738450299457948,12469813287841427582,985444307492995085,15123140544529698221,11248234420525665802,17409809621515508161,12329655976226561045,13554634328117091099,13599774668992748476,13959974373327745068,13594961780298922955,1009294225059113916,1269060791841127727,217791722086752416,16188467651440520496,11248234420525665921,1268955097285269953,15553981606323212444,14748451694908934106,15051094620519845037,1998502077524610570,13236560597832346556,13529065831974548919,15047864262350781537,15834885888868201904,13970641972932952272,14617226282362718923,13530427134811292082,13959711620011899957,12085322647299075019,16841890762868255355,12383668391416372897,13445473377012472747,180206269]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w16,w79,w14,w93,w27,w94],[w5,w3,w14,w163,w93,w27,w94],[w5,w3,w163,w93,w27,w94],[w24,w3,w14,w93,w43,w94],[w24,w5,w3,w14,w93,w35,w94],[w24,w5,w3,w93,w35,w94],[w46,w3,w14,w93,w43,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 306 [14743602305670366433,13839527571666422784,701657454607438105,11592489870123284912,9289390873297800138,13978067039009120938,4381045640556821711,11675124811104549755,14601763381821303450,16905133911604661931,2576655591310827041,14743039328018119694,12695615090572042722,14743481551112838693,11298039314797174427,12890906712712002761,12333249289897321914,12383699116492525810,12347669905274510251,13312991844509662299,3178730040146852281,12331587275789766429,12817819781414172386,13671435047125496253,12806757104488395194,17431940723296158141,10146875215711079440,12978999459462482988,6583887451430588666,16551267055908563502,11082266159479908789,12334896715615067084,91]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w5,w3,w14,w215,w27,w94],[w46,w5,w3,w14,w93,w35,w94],[w46,w5,w3,w93,w35,w94],[w3,w14,w64,w93,w27,w94],[w46,w3,w14,w284,w27,w94],[w46,w3,w14,w215,w27,w94],[w46,w119,w3,w14,w93,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 428 [11942035163814012346,6605121883928062555,2207302259117766074,12266866533489979035,10456779710034336572,12307380983616445211,2007374779843763035,12806141336636997049,10263610208717341117,1993928863419751259,13572542020580023259,11177173740002458715,13966438501618298011,2007213630674378946,2007227864585018331,15788368744685742875,12807588343600494619,13452742132972237245,12807599356097182397,14034555552813199805,2209875618672849380,1124616715870325428,11212586052967139063,13627782231804844970,2214678218318396617,13794803615079013659,16264673618780990404,13574337192624502193,12378913971288256950,16914424795228323004,16869092951395708864,7665383913162711472,16841874205621989818,11298882417092856997,11771184272125897929,16869107459103241651,1993436204090958259,12276420190126321898,11082473692529896098,15821635573467441868,12450971450535975707,16577411905036995611,11212786553553996992,1018758226913107231,18213069441851108396,1066399599378943185,784830593973443]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w46,w3,w14,w285,w93,w94],[w46,w286,w3,w14,w93,w94],[w287,w5,w14,w93,w27,w94],[w5,w3,w14,w288,w93,w27,w94],[w5,w3,w288,w93,w27,w94],[w289,w5,w3,w14,w27,w94],[w5,w290,w3,w14,w93,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 312 [11941898808606835690,13432656498305760123,2205538642458190313,1020384870325339362,8897721593800336826,2210075453477845851,12008319162087094875,10514412966662315675,13449355671507999659,14602282008253964777,1288625820613666236,12962008830574964782,2171264358564934117,16551258986934131547,6596286976042056370,1288269967344214542,9056015513102041596,4340380320378170749,16329589573600422018,15063797119131002289,15047056450026016976,9377553126042755290,6565732413280539266,2874899522896900955,13093568176390814734,3325269194583356848,940508687697125979,13461490057404550555,9042574109180539097,12713198861820224173,6572359032562918629,17159248615980278619]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w291,w5,w3,w14,w27,w94],[w292,w0,w79,w14,w26,w27],[w79,w216,w14,w93,w27,w94],[w122,w79,w14,w93,w27,w94],[w95,w0,w79,w14,w27,w94],[w5,w79,w14,w93,w27,w83,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 294 [16551790431393133542,6558901002372691554,281050581972007982,4251431265079528384,4265950844359148464,11172619501684203011,3473647701619415821,16270398375149464576,15049571868369551375,15064547378018123994,15767342911858536727,16189629233754066944,2094700616292092944,14699974153254902558,1319374357507629158,14730742488378708030,16154468604201127067,4286773380965600449,13102870576260964622,15699833122586669283,11488137696368909015,9579456452521703922,1364889952649621729,12699918044064996337,16213007048870834393,9507874938853126850,14402876719944962753,344011224378428370,13970238544426373124,17384954815695]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w5,w79,w14,w93,w83,w94],[w159,w5,w79,w14,w93,w27,w94],[w159,w5,w79,w14,w93,w94],[w5,w79,w14,w93,w27,w35,w94],[w5,w79,w93,w27,w35,w94],[w53,w5,w79,w93,w27,w94],[w181,w5,w79,w14,w93,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 381 [15005798323965186785,17781493388803035,2282781716000031216,1225287232783068660,53247961605215263,1009966567823180831,17400801943530311067,14970271677756334409,7817156175186628199,3178996008154332268,16225362850772555839,16171307834532419523,8965677426599200704,13898450333245632876,1216098274621774807,17324222333627231390,4474257031931486322,1013838742830476288,14776048491526298927,12387926284491186,3175814959612938977,6981368042862329873,5476460782784892009,15055990757612454118,1093297515751283775,199500616228455629,17492311132994551340,3176376032274017069,14178110926275798208,4955296925160358596,14178668693579383492,16234353800901577730,5497818302543631049,13847443144516054060,13835591085618961922,15049256306256774148,7811091962087217584,8943604464504782865,13951076392054582380,7784127567226809368,31744]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w119,w5,w79,w14,w93,w27],[w293,w5,w79,w14,w93,w27],[w119,w5,w3,w93,w27,w35,w94],[w5,w3,w14,w285,w93,w35,w94],[w29,w0,w3,w14,w26,w35,w94],[w5,w3,w285,w93,w35,w94],[w29,w0,w3,w26,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 358 [2288129740389798112,796680519079059964,17414678764981842144,12523575756005171515,4544520584896078817,477114439337119261,16574907226553121854,782723484750355968,342280195828540958,13668437795578963470,2308863024621722650,6966050613394849806,1155129129827272802,17296371426065117198,13141802092681789508,12835745737044902333,12378736949931481898,10109609268093897387,1221568974104841260,8867854483128913708,16264306193730316210,6365023919747640817,13599774779820968837,3394900189924576795,4259590625828885237,12814625304784628539,15615540496032117206,2007228687192900017,2007227865378763234,13554668416188275483,1221015023717690331,10109609385430658188,16913236154557080140,13457054393253409473,12746627423738394081,13528865927127702401,13957753322024326625,17132172498890019261,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w294,w3,w14,w93,w27,w94],[w272,w3,w14,w93,w27,w94],[w217,w3,w14,w93,w27,w94],[w295,w3,w14,w93,w27,w94],[w5,w3,w14,w93,w27,w150,w94],[w5,w3,w14,w93,w150,w94],[w5,w3,w296,w14,w93,w94],[w119,w3,w14,w26,w27,w297,w94],[w3,w14,w26,w298,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 281 [8888833591143521883,6585869806840504923,945230242209912246,2173787092249010718,4513137182972795739,16333002958884301500,16293640726123276963,16342606251120781745,7342470354555544225,16552898755975034459,2163335699605339074,14245695102262451803,12915861172107871669,16891425840315783989,11974696136049665969,724138221128376486,2164606565553670832,3673471372284069663,14581437728187956908,17298257982196308906,2164765497067888711,12834885105797868648,605317300421163815,14348219968523804478,8210601719708643818,14330643133529894880,2007266245333615082,16158391958495812523,33822998059]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w299,w3,w14,w93,w27,w94],[w300,w3,w14,w93,w27,w94],[w219,w3,w14,w93,w27,w94],[w3,w14,w26,w27,w301,w94],[w302,w3,w14,w93,w27,w94],[w5,w3,w93,w27,w303,w94],[w304,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 339 [13094139342122370026,2205539677278972583,5630037959410824634,13378606402500336076,6567928197476946469,8871628901338282782,7329061229668555611,6561000953655004507,11217637206449130782,12329548857079601933,1971360016395737886,1993717338598489691,6570381801564727979,13237688650201521019,6583033305559100069,13406268216041466298,13456229981165845181,13428516695854202298,15824168828921338789,6565775353726413739,5971824076121169950,1034556172253485886,6572359024058787254,12086107990189319603,2443833962257884130,12258272483553304606,13668952695319471011,3305710441077783217,2576870761461452830,2892017001321085966,13236562753838243870,3698217610784349709,16154608723442578315,4481615021287349847,8270821]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w218,w3,w14,w93,w27,w94],[w305,w3,w14,w93,w27,w94],[w5,w3,w14,w306,w27,w94],[w16,w0,w79,w14,w27,w162],[w16,w0,w307,w14,w27,w94],[w16,w77,w0,w3,w14,w27,w94],[w16,w221,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 336 [13237688650121117275,6582962919566958821,7634973689282168246,5623799690459198176,5666056488556379739,16896282818193268208,16869932706185243232,11880683836189343233,13460074828193309502,13459775816229178058,16888766666915434,4494643421736861756,2047371036841784843,10505141871387122102,17983370948946836336,43290637590608806,16409350795098180763,17062741852092762546,14694135965354236987,12812392273337593403,13900558040467643493,3509160848785523857,6654936794575674939,4266848058733190235,7375923720423072030,1987243084854737756,4277394194041974963,13281712481782958878,3725384013630440114,6591963236092067647,12302322253393279611,6605125043153679118,3871507596948996330,16153914493070359358,24113]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w16,w308,w3,w14,w27,w94],[w16,w309,w0,w79,w14,w27],[w5,w0,w79,w99,w14,w27,w94],[w16,w5,w0,w79,w14,w83,w94],[w16,w119,w5,w0,w79,w14,w27],[w16,w5,w0,w3,w14,w150,w94],[w283,w42,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 395 [16767433257533531578,7161621437044427936,6560719936765944755,3955202686833154908,17562133497657695803,8051846511622701,4292433042195808284,3331260625988852494,11212239167768748976,1279323293697837497,16938546937065446425,16071388975622755041,1252799135411472834,13970478425676312731,12992813129011212737,17027350549047776479,1714705802848145633,1575892697601928171,17303102362112770575,17442248882400985313,1572057601044242768,1090140555149645071,10164938859280994053,1154345393892450545,12949824815795129102,1699661569550692576,4265103430646313841,12684873991093203771,1410629438491800499,1809905624794993427,14610538109064912409,17355870273722069242,17798366202322205569,15865622039851380609,17879258600984077040,14114459285198201058,8910292357552410125,872306400226315276,16874438504833800972,1124524478136836288,13374452558550907319,33926459551161]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w283,w119,w0,w3,w14,w27,w94],[w16,w0,w79,w14,w27,w223],[w16,w0,w310,w14,w27,w94],[w16,w119,w0,w3,w14,w27,w223],[w16,w3,w14,w224,w27,w94],[w311,w42,w3,w14,w27,w94],[w16,w0,w79,w14,w312,w27],[w16,w203,w3,w14,w27,w94],[w16,w3,w14,w27,w39,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 354 [10498085012915665195,10439547661323964646,14780545750163704844,1085010467850678721,11321836831350314329,13122479658014730525,41042024036572313,282769223389921507,11082403209934576387,14042394260980472720,17006467673928807678,14043336288941325488,13912122507922092494,3718034067699937553,4159526807473795851,3328689243898110270,3508500581711552049,2448068197767747177,10416829296825983024,2207361073475170609,1056012438274182747,13094811896616512171,11942036448707141797,13428509096868973147,6974419982774131621,14555856151247477866,6674546625254039744,1054059744546834086,14249402810484132956,11176978919938982080,10502592118568779804,10511652152827316508,16157538996015708571,15432857924406]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w16,w42,w79,w14,w27,w94],[w16,w42,w3,w27,w35,w94],[w16,w42,w119,w3,w27,w94],[w5,w3,w14,w39,w43,w94],[w175,w0,w3,w14,w27,w94],[w46,w42,w3,w14,w43,w94],[w46,w42,w5,w3,w14,w35,w94],[w16,w0,w79,w14,w27,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 413 [7390409089178538473,4107316470778757216,1612026555986346755,4529229282072129662,1070550898903206337,1858228586028387760,15810971713849155291,1855936155889701083,12686226045059843679,11024830537071988157,13933017971778688662,2163423886575213001,2202713887026119481,16148159769682655488,11245743485248047600,702871343481297345,5959760601605343502,903829942907444748,13890644394112430309,6674552079420276912,1034152656591243962,5737803399770676826,11077045173834217916,6133499057206024603,14559190787131838041,909949286757305504,13803266927443162082,13356651042827925753,13972800866338249625,16081709670812992949,6561337553102710994,12844876068533995612,13093580062541590973,2261363064063505857,11170591433987113510,16839208637648458463,2164277154821123633,13334766631076302491,13868833759168575929,7786389755727396566,16371743475518796771,3794]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w16,w0,w313,w14,w27,w94],[w16,w82,w0,w3,w14,w27,w94],[w16,w82,w0,w3,w27,w94],[w16,w79,w14,w27,w121],[w16,w3,w14,w27,w35,w94,w121],[w16,w82,w3,w14,w27,w94],[w16,w82,w3,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 377 [13973116426714326458,3524818405242371247,11939511397690060979,6605560589067594331,16365539754950661091,12731872618525274805,12914770652463348392,6605192582753094570,6537737040060199296,1055443247379284792,136140132471954320,12324857063948546862,12156072122954331107,6820622171702535610,13376547622013168299,16913743431231757221,12275416916230282801,11195449889086135211,7940762994985863600,9798061758844509680,136213667713322544,9655383791782453038,16423797155751857651,13549838020231010291,13419534652724784043,900541850672169898,12334811482657000112,12696503571421413855,3509160851997897530,4230187007053335050,18064187823422648499,4170401676875980556,15284637556004192048,734283602278920416,806341398120606138,16070283807937266643,17511069209511770850,29589238713]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w16,w0,w314,w14,w27,w94],[w16,w0,w3,w14,w261,w27,w94],[w16,w315,w3,w14,w27,w94],[w16,w3,w14,w261,w27,w94],[w16,w3,w14,w27,w316,w94],[w317,w42,w3,w14,w27,w35,w94],[w226,w0,w3,w14,w27,w94],[w16,w292,w0,w79,w14,w27],[w16,w0,w79,w99,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 313 [13898985913428216924,1208586527847952864,13890720884522224732,16216439921823499712,926455308865973813,12876040977043449356,12740041998550666040,6629516080115138736,6665469013948107788,1289114766619183116,4061611025088360763,12738399663402255235,219322553250090061,4971327351729611678,986530054156434511,3313186657701399984,12325702213508642510,989068320908827611,13092163927341719771,1056299220314304160,13428513680852708011,11941958129117977509,18305003341218884187,137836841506216705,12817277739219346238,11232011125455945219,14490628776876121118,1288302232182254750,4746523188517247889,12762106359533649924,1024864403856339251,38943800092]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w5,w79,w74,w14,w27,w94],[w80,w0,w79,w14,w27,w94],[w16,w79,w318,w14,w27,w94],[w16,w128,w79,w14,w27,w94],[w16,w0,w79,w14,w27,w83,w94],[w16,w0,w79,w14,w83,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 316 [10941845041827386337,2165900326140313725,17852657467393972497,6417048960416014297,16068982077654043403,10492011209405892433,833197343533439249,13374452710054239243,14186653323033686025,35484408872029182,12811634735405141513,434153986191899849,13915211220457197840,217080635284310460,16221562203004763664,1154617402510446996,13567492482485785,1170401892114233057,13745490811821817982,17013733118756130582,1589507886272015388,13397189613525737119,16213086330478762905,17008372865560399027,12686146207060921840,3321635689419830195,2373767475100586511,17344752014258666879,5899458291331883233,39794593575685658,2217425910623045503,63201087737815297]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w16,w159,w0,w79,w14,w94],[w16,w0,w79,w14,w27,w35,w94],[w16,w0,w79,w14,w27,w198],[w16,w119,w0,w79,w14,w27],[w16,w0,w79,w14,w27,w187],[w293,w16,w0,w79,w14,w27],[w5,w3,w14,w39,w35,w94],[w16,w0,w3,w27,w35,w94,w198],[w16,w0,w3,w14,w27,w35,w94,w189]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 336 [2217145323722911435,13748559340014464000,1012958084817755852,16221412112198535649,2084300672252371203,16077305329372830779,11076992505372152208,1857419289807613339,13970477137655876382,1290578165190160398,795794849903207230,1179435031866650803,3544580412570538878,3509160680616943678,10385178571412990267,16221418849060126751,27548323978351537,14541156953450144030,11029084559955844636,11297571234246102576,12890180164868935689,17062741031548366345,3094786355222297779,5621162899277742851,1023689560904875931,916987822294827497,12881082050598979998,290116331675520582,2163624543122031024,14537620812361216219,1084810402747615241,13347470589486761217,152851637037571921,782]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w16,w0,w319,w14,w27,w94],[w119,w5,w3,w14,w27,w39,w94],[w16,w227,w3,w14,w27,w94],[w16,w320,w3,w14,w27,w94],[w16,w0,w3,w14,w27,w150,w94],[w16,w0,w3,w14,w150,w94],[w16,w119,w0,w3,w14,w27,w187],[w5,w3,w14,w39,w94,w187],[w16,w0,w245,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 289 [12746064978025255401,16365687287608717488,496273453895343635,1034471837254792634,11939300354806164394,13428383520074147258,17933434021756951461,16196564806043361511,7124920769531930049,14249606652742387212,13890720581269281840,12396437253568344261,18139287772558580908,13484325606174473089,11669354516259220411,3673282749745039856,12770823022665554780,253191002261417987,2282255152431970398,9363233158074661576,7052561708433564127,18023134537556413957,806443263878373170,11096638535329276083,5994306157363126451,1153177729473991936,10851028785914983187,12912077123607213025,16230464986002164528,2175570886763687479]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w16,w192,w0,w3,w14,w27,w94],[w228,w0,w3,w14,w27,w94],[w16,w229,w3,w14,w27,w94],[w16,w321,w3,w14,w27,w94],[w46,w322,w3,w14,w27,w94],[w5,w322,w3,w27,w35,w94],[w46,w323,w0,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 341 [10019114075512605483,835699472070161254,1419673317779659787,10416834955529029683,152844428576305934,15815423064094225166,816568461780976592,9080676683549135029,7052370942793482725,1031418039475973634,1034471837254792634,11939300354806164394,6573830551801341370,6573746220196144570,13970383536418191584,14821558308397244613,14249606652747342560,890600073535210944,16144337876058639452,12084767174852059311,1047947426077467578,3037038162736461363,16407707850280512091,2007336862363008441,15788453822482947035,12689977287745674203,15787871799670059441,12744020480052895259,13951054062434761393,16747651273828965401,16406856279975992064,12808718659001627073,18319269104670847425,6654942959481084928,16263592660896078684,32305]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w323,w5,w0,w27,w35,w94],[w5,w3,w14,w62,w297,w94],[w46,w0,w3,w14,w324,w94],[w5,w0,w3,w324,w35,w94],[w5,w3,w14,w62,w325,w94],[w326,w0,w3,w14,w324,w94],[w323,w5,w14,w27,w297,w94],[w327,w0,w3,w14,w27,w94],[w46,w328,w0,w14,w27,w94],[w5,w3,w14,w161,w27,w94,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 389 [1855936155889703361,11248240010464969116,9086858535836195691,1945810132998537648,12861051422914641947,13093566013876642343,16331924350113326520,3030399946805404324,13452793879407270670,1858228656576637754,15788453829259933147,12889876893502910491,1268917514115789348,16738122366958965148,6602483465569676032,16914498374898005946,13428514087967450544,13089067615427869349,12366492445384006565,13378975266808519595,12084767174852059370,13441853299552299870,6603889628087525032,13449361083026023866,15825256956234980261,2007423019862661915,6591962735426256313,12253831754690914939,13447356673395697318,11941958149166750629,14748069553516751707,12325433797390372523,874325786524138076,14252409350563478466,13839403391586190036,14108294088996544404,3476201577221004835,826324940239396779,3078985366699161355,246722]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w5,w0,w79,w14,w163,w27,w94],[w5,w0,w3,w234,w163,w27,w94],[w119,w5,w0,w3,w14,w163,w27,w94],[w119,w5,w0,w3,w163,w27,w94],[w5,w3,w161,w27,w94,w121],[w5,w0,w79,w163,w27,w94],[w231,w5,w3,w27,w94,w121],[w231,w5,w0,w79,w27,w94],[w329,w5,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 448 [16797418819936676761,7726929855454097856,11212217705358553321,11052631926893038796,9162277121816967579,14319687508050021362,3359604743058088391,13363219217676997807,1957827150404301024,1121908347732957981,2205120231349816977,15873814922979646493,12803928047235189533,13023777589826392738,12733806814081882262,12448559786119771826,12862029968048269582,14318263405423202484,10858435013615087853,9843132627177236843,3255271761787816733,2360416564691078236,6632778240932731916,3291055646008151132,11037503679258989026,3076761957156174125,4358968505990768958,13338707246819515406,2060709552831697350,4463323541413152441,11077057148581649568,13401474009849772443,2192016736242080185,7780828298852658171,13375610297859643060,14988196989857721247,15044239568966648530,54144402643600082,1009336676479929436,15758098188593164767,1217032799297481986,1295679976147856702,16225793452349042964,2162502496062906291,16119184803897348397,18090399856070691074,12722944985626816737,3599]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w24,w0,w79,w14,w27,w162],[w24,w0,w3,w14,w35,w94,w162],[w24,w0,w3,w35,w94,w162],[w77,w24,w0,w3,w14,w27,w94],[w5,w0,w79,w111,w14,w27,w94],[w24,w5,w0,w79,w14,w88,w27,w94],[w114,w24,w5,w0,w79,w14,w27,w94],[w24,w5,w0,w79,w14,w83,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 439 [10888747006514805020,17982904620553077727,17297923515611029565,14743540228412911677,13373924651503819673,15712489221685623193,5526092501669409247,12948345609173812911,12032690505880993612,13089418625772629563,13960509812023242321,13530438091205884875,12951425845290004705,6132525296600240883,3566599906768564708,16508875014773715379,12807588343599850819,13671734114288251325,4733773254231962033,5526865918464668875,12889779202363706548,13048017743764983387,17922274509073759729,12804225711386388253,1946086883857908402,12689766844047450591,13099781382631798968,10317997105146610097,12804154972618077105,2060709550865587761,13373085845786684395,13900853097139884278,12747944945121037980,584889341243386777,13963357557905931951,16963717367800490769,15114327435924692238,1049971584139703508,12808561690543251307,17420968098629882310,17986121329374519106,13164654171010551618,12809277209455639359,7201691157955046297,2161358049965486583,13167354020307812168,7718808880170843839,5095644157698604139,7767350822407196191,4877978299184320459,10118258706437354555,7753365180615789709,2232636368876226228,3705094660956479339,251]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w24,w5,w0,w79,w14,w35,w94],[w24,w5,w0,w79,w35,w94],[w119,w24,w5,w0,w79,w14,w27],[w214,w5,w0,w3,w14,w35,w94],[w24,w0,w3,w14,w35,w60,w94],[w24,w5,w0,w3,w234,w35,w94],[w119,w24,w5,w0,w3,w14,w35,w94],[w119,w24,w5,w0,w3,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 433 [13164579697577393220,13746871462758782655,4879297041709196988,1111052648468165691,14469238567912130509,5041714272891671239,17776976425089466847,5094815186288338973,14657865948924918367,18116728938049633092,13814427897645759339,13313428533582542518,12991959955651606204,5526865924999310156,14395981673945394027,7730064325620811970,17273191636650079372,16110008596120908864,13603419796979415425,13164654150027022569,8729092728156696822,10440207713575415697,16847012669849572243,12640379276853388272,13511050743115740855,5425571895934498946,8150935948765604901,1221079428777095653,12758455912645190316,17358197612346324175,16508877986811626512,15794754951487118786,6583166561773468699,14671913655765523292,16520395008446942109,1027308568368717378,17424942293516570397,2112665214458358544,2101687728971071925,7780889745715120818,13673833030971497835,1111127638529495476,13020782960834318141,16264386438843395526,1084993474150125808,3797765921637265955,17600579530235558843,7729852496771705648,220943635925350319]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w214,w5,w0,w3,w35,w94],[w24,w0,w3,w35,w60,w94],[w5,w0,w3,w14,w330,w27,w94],[w24,w5,w0,w3,w14,w235,w94],[w5,w232,w0,w3,w14,w27,w94],[w24,w5,w0,w3,w14,w150,w94],[w331,w67,w3,w14,w27,w94],[w172,w0,w3,w14,w27,w94],[w5,w3,w14,w242,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 417 [1021106012722741477,17358204265229782920,5324677687093773328,15051668645221376229,12881649256582070201,13487237222831553359,16076537557521904357,15788453831364203555,2007227865377790747,13482400540031441691,13027581243205336011,1964099066789946700,3139774327117389209,12954520532447829448,1142874078465171095,15980101357512919441,12733729520161197713,67571432465283952,15980880074262041048,15296682536461709537,13165908145068974545,12813939221713959860,3139775015486141620,2206253491978803595,16955293844847164220,1044206985472052120,14044981766024350684,15895903614285313501,14055469158881234718,15854642044233173709,4935326991416233742,10068794782341844423,4909540364815469499,4916729797480758075,890353021385198411,868084818846112811,4265105707802430683,14245103059987029054,4268917347441815749,15735069045040591726,12262731838323073746,13380452657668171754,2511369919673250521,4367134408177392414,12258284480179200526,8097151499]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w116,w3,w14,w27,w94,w121],[w116,w0,w79,w14,w27,w94],[w116,w0,w3,w14,w35,w94],[w116,w0,w3,w35,w94],[w116,w0,w3,w234,w14,w27,w94],[w119,w116,w0,w3,w14,w27,w94],[w5,w0,w79,w14,w64,w27,w94],[w119,w5,w0,w3,w14,w64,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 407 [12835516760843277018,6605104588446137127,2511234915434715915,11181813480898140958,3039185575238905243,18040194951158096450,2021619589131166269,14524610008541109403,2058647629350075793,11181761722824985497,10582554994407976396,11212605841777307035,10590700203726609913,10511204399061333199,2158573382885231424,16824545801557373977,16509677010666724850,16077021792580804655,10511218040635176081,8934222180042718390,2923363697398223327,10511153356634791182,16337815469689478650,18211357024613211729,16126067220565444893,15403074249270447505,13144174822279001543,12954952515856875696,10504979403611479237,2142562362730861086,2110378288468270370,10440971018998763753,4365600317236849451,17481164995651252028,2463745796376345490,14702857943743097117,16111971942798651625,10507759172829792913,2048043364499263310,10644570235811339417,3286723708658162156,7825489883999071430,11460005181623548345,13815741372254244553,10914122818396337075,12876013621139418092,14736034526163569520,3080413078]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w46,w0,w79,w14,w27,w162],[w46,w0,w307,w14,w27,w94],[w46,w77,w0,w3,w14,w27,w94],[w46,w221,w3,w14,w27,w94],[w5,w0,w79,w237,w14,w27,w94],[w46,w5,w0,w79,w14,w88,w27,w94],[w46,w114,w5,w0,w79,w14,w27,w94],[w46,w5,w0,w79,w14,w83,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 435 [17985606819977476380,14382558137701651005,13339164058604456193,11297765218186992531,1004834578702768569,5526637180832149308,16486335853370329870,4281267324809301170,13098187791124864030,1986581879582876593,2178388390308941451,6655294522424843100,13538862693877570651,12682614534020411873,13956908250404952834,1986335582208081141,6582893810671990960,13482445469627048882,6643568883457006363,4265854822711516348,6602808372241243635,11665372689290737594,3906365864346034618,13449351277414325819,13394746680225938085,7790270222924100029,13338795049398081820,14742934263521253070,16846956385476043481,16497179982178326960,13793419282824338164,16999940957583305498,2158584118766516557,18356929302356575386,7790210301577912242,8006339533805449500,18059226670603963895,14321943466992406412,4284681924107579153,2245312367779486492,15296112131501450491,5672604647077200379,1484483544965905999,17602297064145042411,14658033073375364321,4268077705852940815,14271732331873481444,5740388313661530354,3697190636831763646,203]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w46,w5,w0,w79,w14,w35,w94],[w46,w5,w0,w79,w35,w94],[w46,w119,w5,w0,w79,w14,w27],[w46,w32,w0,w3,w14,w35,w94],[w46,w5,w0,w3,w234,w35,w94],[w46,w119,w5,w0,w3,w14,w35,w94],[w46,w119,w5,w0,w3,w35,w94],[w46,w32,w0,w3,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 408 [2160078412701386420,12948153266870203546,14694237792251427603,16445812903378668395,1021274969011832497,17960157531944044063,14693589670927351692,3750124049480737822,4957071537496968003,2068501659287543596,14750499016809925812,13598263617827681970,5527126979955150006,4955682714550021227,10898219533624167582,1038523467874881295,6852120246923550617,16842557769416323483,140824415057951632,11297785501703181113,16087859532397481742,5990877237734228145,1955154991693269838,13554668413684915470,6583237206458751932,4295813498167696316,5454759529940270011,1968693023289173021,15356460363568153013,15180259589827599185,5744693147448159009,3737796045856129492,3185367935381256323,6077958558706684815,9526203017129800731,12880960203475610456,18428651881034281194,2110863570277452691,12817043600496308932,4773236941170871872,2007213568817115109,13668954493922712354,13668914915135569329,13527893752579734465,540636714153036]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w46,w5,w0,w3,w14,w235,w94],[w46,w5,w0,w3,w14,w150,w94],[w67,w3,w14,w173,w27,w94],[w67,w3,w332,w14,w27,w94],[w67,w3,w14,w27,w333,w94],[w46,w239,w3,w14,w27,w94],[w46,w240,w3,w234,w14,w27,w94],[w46,w119,w240,w3,w14,w27,w94],[w116,w3,w14,w173,w27,w94],[w116,w3,w14,w27,w94,w334],[w46,w3,w14,w242,w27,w94],[w46,w113,w3,w234,w14,w27,w94],[w46,w119,w113,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 462 [8304070704420822459,8685394951330131983,13969534777357615575,13526767882904658397,4270575855091993528,16450447997840081979,14680536092952015312,8661512441340608762,843195534515695631,13494908159100958903,14546004325904009927,13311441790849286653,2282232421740689595,13527463371119804970,2360462403138008131,12664334126185234634,16072798045554543868,1004549878384032579,7665338543275510797,14068695542936946956,13381515966762781744,17129926735630809533,1049600095690628753,15110343297297035487,15644129733133906353,14245107063894646161,3596630720720211116,4798898055609958867,10507435716967730875,12805618162266247865,1004559022249683858,15050907169603705219,13428551068370447760,17420425499922664597,2458700119006616349,16083360522678407634,2158607703107017393,2443901394356395963,2207302238451051050,14743039491122508258,16326158028751675874,13342788132839057808,12450809851986170290,17420437040680182418,2093816771484900125,17416186744938241314,7607057753967422237,16918943632291550175,2157718730117685904,15141962928095402268,15648915735540518033,282257]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w46,w119,w0,w3,w14,w64,w27,w94],[w46,w3,w14,w335,w27,w94],[w46,w336,w0,w14,w27,w94],[w46,w174,w0,w3,w14,w27,w94],[w46,w337,w3,w14,w93,w94],[w46,w40,w3,w14,w26,w94],[w46,w286,w0,w3,w14,w94],[w46,w45,w3,w14,w27,w94],[w175,w3,w14,w27,w94],[w16,w3,w14,w173,w27,w94],[w46,w42,w119,w3,w14,w27,w94],[w24,w5,w3,w14,w173,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 435 [4463159448422783787,13486903413619464581,1963192519149538501,12284512994496721386,13411327880418954843,3052074654855046581,12307380986825087963,15806291319621134939,12808714260687206683,12808722988328923585,12804228184797196737,2121461238972660145,15127839296261659419,12803857847216533727,13380671379002735561,12804221690535588273,13190794204522078649,13342773830881243569,12746908899092783538,13338414946151428529,3508498599180472545,13627648498343459778,13524789391055254451,13957547134719144369,13034345438058242491,11939582181361474337,3056362956844137339,6602815474626603646,6602814775609637467,13094136445636295082,11684504002307339703,11694487493812075582,12370013932506886370,16330301438060870323,1018355325535838883,14563247068424487114,2360478893261041856,872304201218179274,868101954734189086,13096995048670376131,2202790850687737385,12222580133517469986,8138480381683371803,14529230544931552665,15130328645057438620,18070625196264452761,5661545702432252464,783]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w46,w0,w313,w14,w27,w94],[w46,w82,w0,w3,w14,w27,w94],[w46,w338,w0,w3,w14,w94],[w3,w14,w64,w27,w94,w121],[w46,w82,w3,w14,w27,w94],[w339,w0,w3,w14,w27,w94],[w67,w3,w14,w27,w35,w94],[w5,w3,w14,w173,w27,w35,w94],[w5,w3,w173,w27,w35,w94],[w53,w67,w3,w14,w27,w94],[w53,w5,w3,w173,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 363 [13973116426714326458,12890162689303313583,13428497869919423280,11146666757163031205,2209893259058340699,11725731977941399523,12378890933330737934,12275583506491061006,5418845455362238811,12230258377720834987,13450470510288348601,13309231650259745434,12861051456572829872,3509202319390450215,16840279394077057803,3738728944327846577,17994430683374268898,11176697443129269136,12302879374670339004,4733823900472491163,1602713890581103769,800440183772355355,11578950057547467708,13554634330806819595,17418738145729227690,11654124698427401789,14168715715278387867,13173274310313979451,12991390565937314233,13335048068524090170,12991391666224609977,818259901950893626,13441853297067668970,6603889628087525032,13449361083026023866,15825256956234980261,15821635537759574811,6939]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w46,w340,w3,w14,w27,w94],[w5,w3,w14,w341,w27,w94],[w46,w3,w14,w342,w27,w94],[w46,w0,w3,w14,w235,w94],[w5,w3,w14,w173,w27,w94,w198],[w343,w0,w3,w14,w27,w94],[w46,w344,w3,w14,w27,w94],[w46,w0,w345,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 276 [14261346802866038202,13449620586895642283,12944290508185951141,13970762645631003061,12376993547545616876,13449918612831361822,6602815515560419557,12872891216603757147,13449361113491489258,12365401016447949733,13514101521035213582,15496620975190875422,2107204906681838513,16983606490430283165,13525641995804945985,13236562779393080244,4085663930510390753,14114759567798756235,8139991469767713211,9093860226727025437,14261346802866038202,6603133782442839723,11942039548572968378,16911548071223899578,1107488130994896433,4508959955715559063,8139991469767715276,2180273314062328861,16700732131]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w241,w0,w3,w14,w27,w94],[w119,w5,w3,w14,w173,w27,w94],[w46,w227,w3,w14,w27,w94],[w46,w0,w3,w14,w150,w94],[w46,w119,w0,w3,w14,w27,w187],[w46,w119,w0,w3,w14,w187],[w5,w3,w14,w173,w27,w94,w187],[w46,w0,w245,w14,w27,w94],[w46,w192,w0,w3,w14,w27,w94],[w293,w5,w3,w14,w173,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 338 [6781149021902409243,10023758357062163211,13568812461826186779,12819794367556128283,1148692366535750113,16265048681461440953,13428504704825024400,12748208809952262071,13449350383066063077,13449361083058052005,16913806842161945509,1057108664370437313,4465296748510449339,13513928897698118486,17431958517667574971,13487079885418298397,13483286814951855076,13023201465872933918,10441193010328826299,11295602958136665055,13020767733651927858,17600928461566972148,4913694645625364272,18378938949141910287,10512455488160513053,1089363036919995593,10444378662748023103,15125736710552937246,12962220195880840857,12747944858095399088,13813078628394278559,13527682012975968491,17416180500576527355,10441192982901889964,13092539209457689567,13495937458742467877,11295955076754116382,3597165607538995982,30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w46,w229,w3,w14,w27,w94],[w46,w0,w3,w14,w268,w27,w94],[w5,w3,w14,w346,w27,w94],[w5,w3,w14,w288,w347,w27,w94],[w5,w3,w288,w347,w27,w94],[w122,w0,w79,w14,w27,w162],[w122,w0,w79,w14,w27,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 357 [14261346802866038202,1055714412372037291,2098108591127636571,2171273467064869467,10533015303617650331,1133705838017097954,13486903818435345337,10446886262743440139,13458359397082908082,16984122938601624651,13020808898363569217,6605424247603813195,13452786115231801934,15398599671241822421,949605368296822194,15680078020498689325,6560437386530725418,12300427597307032034,16202462387056545371,12496962140428623810,7697181986060598653,12851899126928063190,2442556151158190565,15769039763990711582,3869536951747663831,11196448520087396955,2068909218508891065,13434124560241901577,10419584179055836019,14625292124140714395,4283963277479691239,10317249543377178304,12714635819785315253,3596599959815077369,1052435343689855923,8771245221671972873,1005215826176896382,17501952342304411869,63667640125]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w5,w0,w79,w14,w88,w27,w162],[w114,w5,w0,w79,w14,w27,w162],[w5,w0,w79,w14,w27,w83,w162],[w5,w0,w79,w14,w83,w162],[w159,w5,w0,w79,w14,w162],[w5,w0,w79,w14,w27,w35,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 456 [7129452966076865327,12698743695064156919,17614105062181241283,436288306674102082,8074526626466402454,8620998988675207024,4669421349291036111,4547540513832570032,4252440041692916986,8113517191536689211,17297775321133629454,3449156444337790819,2952988108244655736,541265655683250975,4548088968249603047,3174507730815491574,570968356302871915,6718885412702579819,4738829400904847604,3228362685028189113,17637337944094420173,13598561345329096652,16275732039808861196,5629233759269281601,14749535844475985678,15054924236399571393,8595391609739624949,12684756828434685184,16668092502725500406,2295999112714600949,15943917005797540340,10337804028106372317,11316980849761332855,18311370137304625216,14694416502113649883,17062915217686313583,14898046964477976011,14753445001437121726,15986861503522062030,17062850759917205189,15045801144935180032,4501011188278903037,9087690929413877963,14631850700387937068,486053188339154624,13349165055144651627,13836100648193243971,7584838907412532434,15123085199360181353,14684987269325515854,2158037923654798512,17001620759872664734,6250319186756]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w5,w0,w79,w27,w35,w162],[w53,w5,w0,w79,w14,w27,w162],[w53,w5,w0,w79,w27,w162],[w77,w5,w0,w79,w14,w27],[w176,w5,w0,w79,w14,w27],[w5,w0,w307,w14,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 412 [7740329636758498507,7740540742991080651,12991957809933609931,14153439568676047692,14631705686313849314,14636220176265430756,17358222126069376014,12698808445957301497,8759517080868094899,17582299991841310464,13033535160131055133,136249345254845190,16162363543327353902,4900176751272922292,19140594737476608,64209298296931531,14751178508553437252,1066428107533498034,2163077251355856048,3336239665451437612,4908584861759193164,16574904414146086091,17428921821707755267,17506018881750892993,4281897353798958877,17357910963988259766,4320063527303658328,4281267316218498846,3311525119791326779,15122806273127669693,13775981231048880140,18005918010151234573,6790140701870960157,14753456772339362415,823132837739515057,14043277820209543950,15124844824495371198,18361159140447694444,4891436190779170800,4970272958041550027,1950534594497080523,10023758348523606299,13551807629747786780,13575474750672277787,18092013807285166363,1242170861047362273,7385271]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w5,w0,w307,w27,w35,w94],[w53,w5,w0,w307,w27,w94],[w77,w5,w0,w3,w14,w27,w35,w94],[w77,w5,w0,w3,w27,w35,w94],[w176,w5,w0,w3,w14,w35,w94],[w5,w0,w3,w14,w27,w348,w94],[w76,w5,w0,w3,w14,w27,w94],[w176,w5,w0,w3,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 400 [16262870923943681563,13591330488260303691,4702111070468247067,4403987233090875709,1954018736203709764,4399483580883132702,12807042927521635856,1953222049832296705,12803932428950417536,13531269089695046400,9223620217255370225,12991512458251317682,12803932428782648241,122081342286770353,13309292601966440880,13572824648478994872,5395839316804844827,12847452198504804356,13294874282563871153,1958592726242459824,15804568535079368885,6655224155811396635,4268228950450052028,12732208676432770205,10028124504681800112,1964053990176688923,13581515601253112764,5614667033551638299,1982905125690874692,8120191891620447307,10023758825215699899,4331071391248690107,13482400606891928380,1989779713571206939,1955108565518588829,2169534470116455486,1964795341704076220,13020158428276147227,3322286653150468909,1976607132438553016,2007228686844145893,15833561017806953435,5320101067268758299,8650187418156959]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w5,w0,w3,w14,w27,w247,w94],[w53,w77,w5,w0,w3,w27,w94],[w77,w5,w0,w3,w14,w27,w75,w94],[w5,w0,w3,w14,w27,w75,w94],[w76,w77,w5,w0,w3,w14,w27,w94],[w122,w79,w14,w27,w121],[w5,w79,w14,w88,w27,w121],[w114,w5,w79,w14,w27,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 376 [12745216639568453147,626150640040575457,2163895816270388046,1072383378691149291,13260878838998768398,828664189843189760,25896697244354571,16177124138738015324,5413256044618035842,7630083897105179,17429209962522876699,13524786534554475297,13308289752053445044,11321516203092942321,2445702752804511003,13524557893359050267,10068791688806579073,2169534470116455451,11357264331633621820,4548060155168378347,12733957752307301188,13527601293475453825,7605325866604366721,1986353181170277212,15020477764388920251,11199778309143207158,9159750648960508781,17938364041225253863,5277641399103975532,698110954490982883,15480049965500401791,535997035741921526,4503021145995210983,9083463438533818943,13898179783184742975,11812942578692333063,4557911170911297759,207054532993293834,558692923036561520,16096973378896464670,2264661848634586512,1042253525762365147,16145455173043461744,17586385002073908215,409408]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w5,w79,w14,w27,w83,w121],[w5,w79,w14,w83,w121],[w159,w5,w79,w14,w27,w121],[w159,w5,w79,w14,w121],[w5,w79,w349,w14,w27,w121],[w5,w79,w14,w27,w35,w121],[w5,w79,w27,w35,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 382 [13165939777422668519,5103392477058178550,16102372267034686619,5148871704092507377,17357998924996858079,4634254542563966986,832674346173330436,17428777791011438772,12711116444431470711,2159325200441070662,1008277964836759519,1017602891360256205,15688502487382097439,8935269726825974838,8974724276754243452,8974564078934493120,15005561608748974260,5103841218703836870,5037114848898288748,13847992712423176335,14125479539112886276,1101069393688751110,14327876513221900484,1360069692587806582,1099150717695756224,17104123788506592964,16676056412197816415,1112634577974136307,3474211253071605983,10105517925602363824,17356996569897602116,1011282281164194093,49551738277445636,10123533414351894208,40283842169292996,3334550945978601067,1139443980072924315,4616240131115774431,17613653393697272836,18019337955991853,4464263698022122212,4903083773577266187,4603922670538399339,51078106608]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w53,w5,w79,w14,w27,w121],[w53,w5,w79,w27,w121],[w181,w5,w79,w14,w27,w121],[w77,w0,w79,w14,w27],[w250,w3,w14,w27,w94,w121],[w252,w0,w3,w14,w27,w94],[w77,w0,w3,w14,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 347 [9308370539204784608,12732204199391191152,13177692136239270656,15998444000196455174,16186269061746007556,306319553868989505,1038928813104358430,206954768783116239,7753945313867521869,1359942435575969987,14465808423759366347,14317062495436278599,1069260518206658246,7729421111330634892,1048349754019234528,7800411773344957440,5243452808434153152,17874220753596049004,17357067410175038175,16073960529439224109,16090917205215961634,2157227409956271330,17726976283014791423,149427891593052205,11763028473789485791,12748014480179585699,16072786190810090400,11664356174491157266,13236569377287053358,792831309525137329,13065138116297274704,16149441933890543696,5899748853154917872,12977968652705916165,800245570222289131,16069318482310446004,12889414036160169698,1963014265212254979,47432204720]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w69,w3,w14,w27,w94,w121],[w5,w3,w14,w27,w253,w94],[w53,w181,w5,w3,w94,w121],[w272,w3,w14,w27,w94,w121],[w181,w77,w0,w3,w14,w27,w94],[w132,w77,w0,w3,w14,w27,w94],[w77,w0,w3,w14,w27,w75,w94],[w5,w3,w14,w27,w107,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 293 [805769064461513962,17933510437099184314,5382048114332959021,877819162540287456,5383116205553577482,4602885848218512299,810089681140133360,5383115737402499243,3449792636561438176,12807595089322876448,725887741211622842,12376993547363068734,12820072074217513486,12817841143371505840,17503836522233635305,12804209703100013373,12708144796997365984,1945749317039621043,13813629790511296526,16144871408231862705,1958504747149372913,15254731757109758900,12685244877323387315,13268412761159627233,13529624427099410865,4607514416543575537,16076650810926445555,1016632700323880160,13525578714740892383,16076491789812425147,6657941773860337634,11686264561772778566,12705268011406339572,12141937822464]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w76,w77,w0,w3,w14,w27,w94],[w76,w0,w3,w14,w27,w94],[w77,w0,w3,w133,w14,w27,w94],[w350,w3,w14,w261,w27,w94],[w46,w3,w14,w261,w27,w94],[w5,w3,w14,w261,w27,w35,w94],[w5,w3,w261,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 393 [3311768667093211931,4903886994053742002,16076650810922021040,2169571797116771808,2512757637905103796,18393227660954902093,3311520312967048379,14391177549368648722,16983322353388861371,13959964481833119922,3310622616934527419,1998220665334512882,1954172720207150107,13527601283331767227,1953360591172877889,2000211701403464116,13098186690170528479,14042711553784692209,15110653934935585211,2462903499624412083,1953155622276627887,3615809965901525424,15045348510690919451,3736651530066742843,14194180389856129803,13672325682852256847,4448517689668068315,13564275072125754174,12736655567121540059,4669603754624807345,3665856545818417947,3509203725436272837,4969943257418363659,2441828583600086924,3612981070345265998,17775722807521116386,3765223981215654468,144645153435604192,9202960678387938,15788213859286822914,3584216874492877595,274805013212240859,275792963636699197,2453092088397488192,2170772422221103627,11799360]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w53,w5,w3,w261,w27,w94],[w5,w3,w14,w261,w27,w225,w94],[w256,w0,w3,w14,w258,w27,w94],[w5,w3,w14,w27,w225,w94],[w351,w0,w3,w14,w27,w94],[w317,w352,w3,w14,w27,w94],[w262,w0,w3,w14,w27,w94],[w5,w221,w79,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 307 [144645556457910496,13668914920006811824,2171825865445350945,17777591952355763168,2503365717992872772,2215001582951678732,2613462466226367805,49733394557182990,4466513034735412236,795818479851478044,13968670755719037157,16454672798296224210,4923783558142407120,16553917576247530581,13239096067283562048,5643209691265048077,198346735111637760,16518642568414749982,2165206737405427203,16198800113091349596,13890720581269185984,14249606652658867296,17149919267881272768,12084767166268572891,3524818405247622715,11942035361259794611,6603889332039053326,16408639701644456931,3331385970240200194,16081904699592391247,17884602295278002387,119448106210093]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w5,w221,w3,w14,w27,w35,w94],[w5,w221,w3,w27,w35,w94],[w53,w5,w221,w3,w27,w94],[w5,w3,w14,w353,w27,w94],[w5,w0,w79,w14,w263,w27],[w5,w0,w3,w263,w27,w35,w94],[w5,w0,w79,w14,w27,w264]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 354 [1945795948062972699,629003838996134430,13957130241671437070,8338166229704755125,12743865367695130683,2007228688321953293,2007438971610267867,12804208849277672411,2169568554521397949,15781416981994806235,17777044751749284272,1954006643104584493,121632240577544411,17127717268111481630,144356097553825281,3268362129041743362,6574733074929441581,15398598786431692830,202711461760521650,13092494210284785212,8207280518156628149,12948095472760119358,6939597455996072153,8207259879496616734,10583656134202156766,22993104646353120,12324865643273526955,18090968188840488968,12745383955340427185,12343042196651248308,2190842899915387003,11212566260691567591,11185549059104152333,13179382877997382413,5490696365420885600,10419367771762406111,58988]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w5,w0,w3,w14,w264,w35,w94],[w5,w0,w3,w264,w35,w94],[w53,w5,w0,w3,w264,w94],[w292,w5,w0,w79,w14,w27,w35],[w292,w5,w0,w79,w27,w35],[w53,w292,w5,w0,w79,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 339 [6536131377950208034,412831044166073003,12860913519366898208,69525380607909927,9262409647647809280,9258002837888049835,6751370889270556263,125451792924662555,2471119538399984667,4396587094281478731,12971493733742976256,845462998628739978,16149393555106832974,568084680200535473,12692465685607874786,16211555960334663158,3311271952453414384,7718613436682600643,12942022049640216256,5476531405007675449,16172553669455523148,17777052092122007747,8519861239033149,15217087324284235900,13313981920951700544,1067704321548272838,7729421110793763980,10109609228600919232,289577022555704460,16162304149331918988,2162928351423887024,14179223619653198075,16772496330307943944,15873]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w186,w0,w79,w14,w27,w94],[w5,w79,w318,w14,w27,w35,w94],[w5,w79,w318,w27,w35,w94],[w53,w5,w79,w318,w27,w94],[w181,w5,w79,w318,w14,w27,w94],[w5,w0,w79,w14,w92,w27,w94],[w122,w5,w0,w14,w88,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 407 [17357915169873571197,16070019944458216237,1166629163500450114,16405907201661697422,1360964570284941573,17704458373965087459,15686276864099160528,16951006667609998016,1237412465269087921,16213029355352624684,18230873382703600322,13940612160673565713,14178106859919970806,1021275108313055940,3200937707575200844,3176376032273968252,16483953935489492160,16234355344934718466,5497774468535962624,14546956654157807660,199500624281519298,6778692671665603264,5493833013886313664,12762842563083875040,14344294747307665358,7812755922265050727,8939927704024647360,14042553560479071340,1279269805053044999,12820405720229997337,13131916591318292755,15433011066370593248,12951984260756052834,16267303407472874430,10951422763994259137,1008453032241794571,12948096718511070980,16673160774821034771,3320330927328944880,17595391057377603899,1043902135780257634,13218384858825847265,499008617238]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w122,w5,w0,w14,w83,w94],[w122,w0,w79,w14,w92,w27,w94],[w5,w79,w14,w125,w27,w94],[w122,w0,w14,w88,w27,w94],[w122,w0,w14,w27,w83,w94],[w122,w0,w14,w83,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 413 [8961542435923234539,14632775504439932369,1084933269101436284,14650479870393134706,13046748974469730831,5833799857601585404,2373651338531835851,17931310885711071479,1114363790959890784,4818595076285730677,10441403265274935155,15640466119948615982,1288229870573215125,11212724717415569841,16938394637625722576,18357022490015522107,1157966193274999853,3725525262193253553,7723094456761620336,565621319354126817,6778446202245507312,4818680274787328278,1748204871914372631,15196235572602343486,49551740528095243,1006043304128864030,4818589488256528284,17451275877189627412,11389858316540850018,2520257531558621743,16268178267363521511,16649277045482798704,14749543746848125874,14753743862981643454,2376984489714764574,8353274864937462987,17730491382198337223,17778195644011327277,8707347822634912608,16098980115537428183,14629149502139187010,1526141742354969068,12747215741836743391,16689511152573378798,2375879766295084742,2373647551953760653,3310725516403612863,2664109039604954949,1120658471548483087,9159749333887187158,8526122327243428327,16689511131021389303,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w122,w0,w79,w14,w27,w35,w94],[w122,w0,w79,w27,w35,w94],[w53,w122,w0,w79,w27,w94],[w122,w0,w79,w14,w27,w198],[w122,w0,w79,w14,w27,w187],[w5,w0,w14,w88,w27,w83,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 366 [1282151770317656427,4678216489333746924,1594208236472426752,17360703223125638849,1280198706670374685,16938588151766651167,80697469774460593,9596590340209160929,10749519528344932369,7776814874448298211,14317203573831551758,1296208892502258766,17777606365444961823,12740954610431150945,2220392725427437270,12784429738289621867,14316958731998335478,7756656470769011902,14750381608347246544,13835599777009421502,13165918041426232334,12745501439322673164,16207344568822476278,12912358059534655122,4473172855167692979,17533321827292426729,1752708469978789165,519917886583662350,4265786878446157305,2202429321656564019,14116502443092718307,1067001490895080958,1218141433180179436,12246729039817067294,4465262913290171679,1431999652300945241,4674509859119378939,17428774924935499248,8958468204129073020,16248137593725718129,4674594295820418993,8448998291575725941,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w5,w0,w14,w88,w83,w94],[w5,w0,w79,w88,w27,w35,w94],[w5,w0,w79,w14,w27,w146,w94],[w5,w0,w79,w14,w88,w27,w187],[w248,w0,w79,w14,w27,w94],[w5,w0,w79,w14,w27,w354,w94],[w114,w5,w0,w79,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 437 [17933705295808295247,17663070656877293856,4465170559778415917,2246717306389522281,2269600851631750641,16708106090188765043,1044644757077290673,4499393410253270641,16073961770342236383,2157537267473390658,34126576890728248,5482538668723855121,4890840192129745601,1225242010509065716,12754482414307160555,2212651834243342671,16073905600806785531,12760791378459820386,4259357074099724054,16074122294569745180,316050413751178979,1449618189350473732,1011978202511298574,16442069681591080144,4826239464880746720,436294889189879671,8074526626466402454,17358935707648843632,18032164424317368227,1011903619395171885,14533619237894733744,1377040533508178193,2020721571388311836,12684873903418441739,16269219697864662793,5094100103929560592,2166235836983294748,16213029328687125548,1855798270955164145,16283642637237030420,8074403581560749312,14177644648854892823,16077764150567682322,1270279051799409762,16073014878707941855,4890857784315218579,16933552388406984181,16100463423168037355,7800418]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w114,w5,w0,w79,w14,w27,w187],[w159,w5,w0,w14,w83,w94],[w5,w0,w79,w14,w83,w35,w94],[w53,w5,w0,w79,w83,w94],[w181,w5,w0,w79,w14,w83,w94],[w127,w5,w0,w79,w14,w27,w83,w94],[w127,w5,w0,w79,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 406 [11025064778044334848,16190717715935858288,4539759674529300224,541265655689097718,4548078595903583207,18143732943275044342,14469987296087248843,7124560667512131511,13900095179464363961,17776144009522785911,7767386309396265773,3175574063787011191,8271076821639415871,3310498800221517767,16680275819534186406,1635122511783309585,1225049767303099499,4810174330920890668,2242247273922511916,14280338406119486481,17004748735483273473,16280590735750405809,3319688047425058560,288263640760316267,1865579942333455876,1243294626979250660,2375039501171966176,2283865951415680380,1017540592325159804,14684850715762956144,13946540841401970924,1153113952575078679,18152879233545924529,17588014459738046129,5360092544496873021,13851398929348686145,2212066086906737585,18091222151336356859,17372477293235416567,17690666076019225074,1157024740299366330,16073837718312521201,16071785623521721875,1161387813633000706,3804657]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w5,w0,w79,w14,w27,w83,w198],[w130,w5,w0,w79,w14,w83,w94],[w195,w5,w0,w79,w14,w83,w94],[w5,w0,w79,w14,w83,w146,w94],[w127,w5,w0,w79,w14,w83,w94],[w5,w0,w79,w14,w83,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 404 [4930053137189268343,8270702403242244461,10853064060205589471,13127416969156378694,288766242378024775,11284895731379211807,16999904882039946308,2375281478448499563,8553710032174568913,1090148971603740343,13102186226392299186,1084960052099538758,7730069864585191670,12820831901622073556,13373072128986197494,17493181755723901772,8277362883381461069,14372198207045517632,12830510133171500722,16340944991847457014,16472303707905548528,4750380957325718721,1282287083754451679,5094814800650563947,4463397157231150548,4633030024904839662,7124484883253158144,2292347689730183196,2375490534413463617,1714705802864844125,5672214629715143659,8074425281594487009,1253458585278345495,16072167393664590559,4463574371621929123,16113965190065623550,3310444823393013363,16231256345266938357,15478941204088819969,8598180332462569181,17357418350984475617,17572891948294988001,16280527858248704368,3310962763951563248,16280513645586184118,224]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w5,w0,w79,w14,w153,w27,w94],[w5,w0,w79,w153,w27,w94],[w5,w0,w249,w79,w27,w94],[w159,w5,w0,w79,w14,w35,w94],[w53,w159,w5,w0,w79,w94],[w159,w5,w0,w79,w14,w27,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 395 [13915191299681468641,16073011477508899761,10108876353723957923,3310161653514251537,8940185252373004432,9005811601023460063,77813395694268641,3312374496832172541,8992289634135182167,12820845517365939403,14752868582246104780,4196787641828249534,14465878096043109579,10123242574773521431,3314605103704145036,2238604676653943968,1829270122636234673,1476191250380815228,13976484798947982094,14662611768817205200,13599955779826011004,16221408009703571471,16071024969052114873,1243309820977482498,17271862084022624763,9001706155041389569,2166367958174078076,16073001671866495435,14688702992212821411,12758710950811913176,9209876708171311902,13913712749940536031,18143872377300516375,12717056701770824588,279659457188400655,279537665741622976,1079489576916944832,17421596216594633529,824996316766619437,7880751727076499470,8574972466874933471,13865700838721662737,1161501418491179014,517640380740657473,30]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w159,w5,w0,w79,w14,w187],[w159,w5,w0,w79,w14,w153,w94],[w159,w5,w0,w79,w153,w94],[w159,w5,w0,w249,w79,w94],[w159,w5,w0,w79,w14,w198],[w250,w0,w79,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 371 [10158868397551242235,8629173398133241799,7855376766958684942,14127733820508987615,8286007856265092286,15964271397614681228,17326179061972854652,1218169581683793778,559257772432581343,12762270894586249441,622586428049372636,10093002407521553936,67604505318755517,77106216074916321,12046557244303176415,18143732943267328752,8974824738253434059,14965709596884279054,10145339798983784391,13748559393032634049,11114316669469331148,14465878096043109579,15548607879685377047,2240470980797476351,3313557514719665937,14698566091996405687,1711675453438921979,13244155084520538363,12267225856440408268,1237909887973724640,15411563180303716832,18293013859890230998,10893628157822105458,7886630744270831841,17324222133209361885,486393025706188914,13900083066078982367,13912113006066649521,14965964159145753361,11389604221062002945,1359816264271895547,13977781397765561859,10447012066452549857,921520]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w5,w0,w14,w251,w27,w94],[w112,w5,w0,w79,w14,w27,w35,w94],[w112,w5,w0,w79,w14,w27,w94],[w53,w5,w0,w79,w35,w94],[w5,w0,w79,w14,w27,w35,w198],[w5,w0,w79,w27,w35,w198],[w119,w5,w0,w79,w14,w27,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 384 [13600793778063113419,2165567174255579068,558463640111397345,1017727621238362847,5553495853604594171,18088638613919038225,12704286083492090080,1459481865645993030,12948342365368745281,1296668643352039875,1017460237195524033,5548681840906161643,18348191995156095309,17429213107681529373,17300646100748726589,16087159074503811373,18433301530717068386,2194061620447074093,4473268598741085262,289356406046400107,2162858119598956830,7714123966088594913,10634242343824701105,3182939656262008899,317900984140377585,3321898505080803332,8133571372379018260,16623101146508091572,16430789964843003376,4692537441549118211,4702123065545712684,3963516313682241,1028808025919717604,5480327781808801600,17583197515652563679,13188522406353836077,1161695804720352784,3174496311899563505,16069474526161785841,4474070310250256451,4748942095]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w119,w5,w0,w79,w27,w35],[w5,w0,w79,w14,w27,w35,w187],[w293,w5,w0,w79,w14,w27,w35],[w5,w0,w79,w14,w27,w35,w189],[w355,w5,w0,w79,w14,w27,w35],[w112,w5,w0,w79,w27,w35,w94],[w5,w0,w79,w27,w35,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 447 [17775902677641713328,2895239308900367617,18089287354512635072,12750820305619899393,12749901462407692541,18231134064137153643,13164217283288692401,2295446015116227654,3212260553496190764,18280376957519283244,17035725545520889153,10694760404884548555,1030352880246932371,5496245958931676300,14147545856183820285,18090889048567542903,4936753531302425664,535943797257670607,9430339768003387243,33827509795229190,51517665649836036,4127179677182749454,5476531405007675449,1130411234156779156,13353981495762418446,4869398811195798246,3310960202037021803,18252041002372844671,3311383973775696607,5674781577049030775,4936753621465186368,82436343976562639,70665648872573966,810674518573417183,13000485210692169952,343610904472310854,8103066772737639616,14657927931834156000,18092361874884283532,17778539039618824977,3175586147491670801,1485418305132217060,14658033699765896206,18116834284452694924,13027590733355010923,10109539429519242316,14966741995873848444,18107928209621552200,44544444546218820]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w293,w5,w0,w79,w27,w35],[w5,w0,w79,w27,w35,w189],[w355,w5,w0,w79,w27,w35],[w69,w0,w79,w14,w27,w94],[w53,w181,w5,w0,w79,w94],[w53,w5,w0,w79,w27,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 311 [345440312505054272,20481743452589124,12988456095953386364,17062849720676562620,13027782654101471152,5547035924912980044,5743369669154475148,16623032791188962052,7759216948719988213,16450599147278376524,16090885108930593994,3624824529132343154,4659024343802580544,16072855567081603086,15052912449224065922,1139662220591281167,15277406480649569476,1233030945156369935,13912494716040778012,12808431648887086225,11169098160425275392,1016826231124995568,648657015582703841,13600783256814096686,12763123071289638079,14631649490043384095,16072995243033414507,16071024918189179827,4616155597536889362,4612218448643534865,4629702496742400064,12952249598611936]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w53,w119,w5,w0,w79,w27],[w53,w5,w0,w79,w14,w27,w187],[w53,w5,w340,w79,w27,w94],[w53,w69,w0,w79,w27,w94],[w53,w5,w0,w79,w27,w356],[w53,w5,w0,w79,w27,w357]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 273 [7714117913455497233,829470800208995551,17429001889272422686,12990267955943861168,3459856518989233686,34216863597170702,8575100738979479479,483011933709447392,16162363569130720270,4613884699226468275,16225446980486119428,136302135333871939,4612218448643113024,3315775897244655680,4476141382995634961,138683469299149771,14647055355564015680,4614436863879676928,2191846829073502944,16221407323063469025,14258710897827520067,77690383833776137,289356406046400107,2162858119598956830,3162170702049]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w53,w5,w0,w79,w27,w187],[w53,w293,w5,w0,w79,w27],[w5,w0,w79,w254,w14,w27,w94],[w181,w5,w0,w79,w14,w27,w198],[w181,w119,w5,w0,w79,w14,w27],[w267,w5,w0,w79,w14,w27],[w5,w227,w79,w14,w27]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 361 [16161378661189747776,14658032905196932673,14698358081255288972,5478264781868366795,14967934155910581324,14965537407859475528,7714107652694929335,973585988284982495,14751185110779755342,12961636580291460616,1223587184565078223,1241617162484587697,1225061828051922044,16699653277454156172,12763130631812210432,12762849224158064927,13241954755928596414,14042641542030536928,1472984487910652167,16246455145842307348,16213077434972489201,16213077434902213617,1009720011198306752,11039333619142996215,1285199011045800294,12684048666055853760,65352750908641215,18090711282770571745,4255392443806179760,703371187768767291,16365624614060033822,3341704333573153537,2166076249147977312,11185866086790623718,8207262330528665215,17329414748527177958,14664528538550339629,6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w5,w0,w79,w14,w27,w150],[w192,w5,w0,w79,w14,w27],[w5,w229,w79,w14,w27],[w5,w0,w79,w14,w268,w27],[w56,w3,w14,w27,w35,w94],[w283,w42,w3,w14,w27,w35,w94],[w5,w358,w3,w14,w27,w35,w94],[w359,w5,w0,w14,w27,w35,w94],[w5,w340,w3,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 400 [17775776408791333647,5093577904208432173,4500141337878116020,13879863132895573184,18335926797570720836,253010001547706368,4629898391355109620,12914972493529187039,6849395121897858611,18090693668841296607,16077342583789451309,17430670203006368594,209047044602875709,16070922505215684080,8277529185942893472,1125038976160423688,13097275913339870827,4494831781705427961,569474915600641639,15577371222541239007,13184076201497517948,4255342753356841959,16701030705625758815,4595349534892514819,561263098662391,15780806656369591007,12804209750701301723,3196460466680233405,12739008634393713627,17129928033102191437,2151331881804476880,16266352806033199375,10023758927331245488,2457588443376233146,13098637884745691867,17370186177376795319,15788331026987367184,17776005760700652508,2145508993233808144,12804016572452301598,1274953119937993489,6655014145858018236,15067656438276668507,15788454206569004307,15792630627981443355,773981151535291163,12704138542349666753,11245941341854646506,12690616982018563137,3003]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w69,w0,w3,w35,w94],[w5,w3,w342,w27,w35,w94],[w360,w5,w0,w3,w27,w35,w94],[w5,w0,w319,w14,w27,w35,w94],[w5,w0,w319,w27,w35,w94],[w267,w5,w0,w3,w35,w94],[w5,w344,w3,w27,w35,w94],[w5,w0,w345,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 359 [13671448189370899941,1855936115290450698,329571584292319967,12735804923497743547,13951054062586346442,1856258872621243417,192294346621144220,76468837568676072,13812868513466003893,1221807813789214751,1046032554258395364,7715065744348733696,14033546352773010324,12817526467210690834,90427005871450910,2191969547932930305,424582192097715889,3188849737449144804,4702111233411909092,4612882347739582529,2462908268106764292,138980333497385696,12538562012547824414,1291038562246947551,12374953926597909660,12324076953880236203,1268908557156287502,12322103983964176796,13771844872384544939,16430789964844538902,4638218076251865345,1855936155889700894,19141299070048708,68]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w5,w227,w3,w14,w27,w35,w94],[w5,w0,w3,w14,w150,w35,w94],[w119,w5,w0,w3,w14,w27,w35,w187],[w5,w227,w3,w27,w35,w94],[w5,w0,w3,w150,w35,w94],[w119,w5,w0,w3,w27,w35,w187],[w361,w119,w5,w0,w3,w27,w35],[w5,w0,w245,w14,w27,w35,w94],[w192,w5,w0,w3,w14,w27,w35,w94],[w192,w5,w0,w3,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 460 [12322037404607228843,412831044166072862,12322037331592743600,1112917021645568782,13033426315003301744,778497553449659146,14678844512987365596,14609866367550352317,4470609587271245834,108894532119494903,2165018365243666560,1084154132550405511,1353670797357173628,10280310774849603712,48320283588414128,12730271705871720107,3310925005047479562,12370013807258107944,14989054803889138688,16429953556372216755,3151308881527848193,15005153725863964347,15813127325105411,12718412444604281860,2263991486036052923,4953924208988176978,17344682337903096591,9430610175691502608,9871068231920302091,16984275904368700160,4687978638040830192,13898175783983189811,13915205588986239693,15247984629459774397,13457064420671493075,12820409019119605403,1220388508667982110,795854140672644049,2295833847788163511,2162997616155740466,12850214433724417291,66349066026560186,5441711791722772608,14142124980280608843,1010019968153308090,196807611]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w5,w229,w3,w14,w27,w35,w94],[w5,w0,w3,w268,w27,w35,w94],[w5,w0,w3,w14,w27,w362,w189],[w5,w0,w363,w14,w27,w35,w94],[w5,w364,w3,w14,w27,w35,w94],[w5,w0,w365,w14,w27,w35,w94],[w361,w355,w5,w0,w3,w14,w27],[w5,w269,w3,w14,w27,w35,w94],[w5,w358,w3,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 422 [2450199797818239915,6605296706657165995,2308863026926758656,2162258316900412331,469182502309134583,7422528125000614432,13836495124322638966,12016198044806077,33771635760741292,8650864819362562783,16162161545608672472,13478640412424387440,6776440437448835259,18136242793688576061,15861045538169051437,10645164879664386524,12442349287776270779,16230196155067902993,1995906053332213425,8120191412816040379,4687985468039623153,5704957648160241977,1428721449024155924,1454134575271897918,15281273449369293076,3310224288868512883,13501233643074831449,15852912640139316239,13479537613692735163,770304287443759328,13530425296385256380,770127287406996389,8911351590611364779,17293839543072579618,8349861771617536045,12807588343600494438,13668914966474633661,13668901772335100349,12807588498419933626,12745673692789194161,12963244212348891581,17132183028584268209,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w359,w5,w0,w27,w35,w94],[w5,w0,w245,w27,w35,w94],[w5,w229,w3,w27,w35,w94],[w5,w0,w363,w27,w35,w94],[w5,w0,w365,w27,w35,w94],[w5,w269,w3,w27,w35,w94],[w68,w3,w14,w27,w297,w94],[w53,w5,w0,w319,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 341 [1274829932322296241,4401097320261529883,16216929802693516139,14750377080391852464,12798609865502674109,13527898193760402895,14542472071407778748,10158919596794247960,12958136253898525883,4414014837424331711,15267127693789957883,12807588343636016051,12807589363326234637,13452441047197745597,16911767696783880202,16089619858554986017,12690616131455551874,1860248059806223291,1428173509086665915,4888072158094400925,13482565326645312798,13491955587995483457,13771794062031797691,7728724477385372150,4968808757141427684,4700946862744808513,2284399497024979265,15052223216055762190,14605330456656128835,11433232816319150779,4398522234611378864,4614644663722181584,845462915190480960,4472609556618285025,1432177958394397156,65076110]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w53,w5,w227,w3,w27,w94],[w53,w5,w0,w3,w150,w94],[w53,w119,w5,w0,w3,w27,w187],[w53,w119,w5,w0,w3,w187],[w53,w192,w5,w0,w3,w27,w94],[w53,w192,w5,w0,w3,w94],[w53,w5,w0,w3,w366,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 222 [16149533459313856480,16911545102105701041,16192742994261057537,12817278470779023551,12686605097925214699,363525723868121860,5408265360239493712,3189723275306156107,13903086901566181856,4930067231205143311,16158074080032055403,15875383006687451890,1345357090480134939,13022303322919533563,61993471458466948,16185081506182183852,3448687421835762421,12407688084076035534,1082183647685185452,16503720169523826115,13812590772356310272,568894058774022927,18090871802891739365,335270705920]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w5,w340,w367,w3,w27,w94],[w53,w213,w5,w340,w27,w94],[w53,w69,w0,w3,w94,w187],[w53,w5,w0,w368,w27,w94],[w53,w5,w0,w3,w357,w187],[w53,w5,w0,w245,w27,w94],[w53,w369,w5,w0,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 232 [13526779054667914316,11253952383624808651,1218256722330368193,13915565265660025281,11248243377727871433,16843915693683149854,10107357525999226911,361869105563223008,15816084323098232062,16509637496824126379,16221520684763905552,4468103260600802883,17131886360199674081,138406386781093377,13475049480027913518,18103934819712676833,278294999315762123,4412700496210407905,12817802052552899980,1029921199113884143,12695119644691071205,13812573188075163583,16289045130837642767,276044795929091]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w53,w5,w229,w3,w27,w94],[w119,w272,w0,w3,w14,w27,w94],[w181,w5,w0,w319,w14,w27,w94],[w181,w5,w0,w3,w14,w150,w94],[w3,w14,w370,w27,w297,w94],[w217,w3,w14,w27,w297,w94],[w5,w3,w14,w150,w297,w94],[w192,w5,w0,w3,w14,w27,w150,w94],[w371,w5,w0,w3,w14,w150,w94],[w5,w3,w14,w150,w372,w94],[w274,w5,w0,w3,w14,w150,w94],[w274,w0,w3,w14,w150,w94],[w192,w5,w0,w3,w14,w150,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 389 [13668914915713232352,2441139349562203649,153932556372336862,3110634612954673378,2025724770410998978,3311007266302958879,11033057448443449209,14702857724686733542,10507759058609631977,2213913500010614558,1011959677514239665,16213159849551075184,1450088367793337329,3448685235146014478,1114972926449352142,8074673718577253059,777652690368573627,17428968070364642128,15852812025920022573,17959154338136568351,1085010171882371117,504667107591114179,9065112790391262940,13536837506998060868,14564415744798080559,13517192206175453376,14680536092962474427,8157390758051823866,13478073082564374543,15981812498495653819,14420486982730374601,2282232421824981949,13516500682122772682,13905638918051875259,1061519015950646971,13459450448363396765,11330576935215149259,4486125853106682654,16354856936353938363,17879195060680929244,17812012275013237037,31538051078426368,2165028261108304583,197764767897]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w5,w3,w14,w373,w27,w94],[w192,w271,w0,w3,w14,w27,w94],[w218,w3,w14,w27,w297,w94],[w201,w0,w3,w14,w27,w94],[w5,w3,w14,w374,w27,w94],[w5,w3,w14,w268,w27,w297,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 409) (nx := stop_x_6) (decHints stop_P 214 [54144403684273420,16311100021331987548,202668305625235651,3242624866577089232,16293464771309339344,10030393918056607745,17420418146938694156,17446849496308981789,7574550520053872941,795898790026459406,10444445193241422284,8888799665423512095,1949648650659199835,1998429651189142239,6655227588915694387,14245171352759025755,17545526336657147317,900211814438742317,3310247276531428653,14611296521732230284,54144403180473024,3243383573355233372,2369949128480260578,49551691034648638,482]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7))) ++ (((stop_d_7_8 ++ stop_d_7_9) ++ (stop_d_7_10 ++ stop_d_7_11)) ++ ((stop_d_7_12 ++ stop_d_7_13) ++ (stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16))))) ++ ((((stop_d_7_17 ++ stop_d_7_18) ++ (stop_d_7_19 ++ stop_d_7_20)) ++ ((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ (stop_d_7_24 ++ stop_d_7_25)))) ++ (((stop_d_7_26 ++ stop_d_7_27) ++ (stop_d_7_28 ++ stop_d_7_29)) ++ ((stop_d_7_30 ++ stop_d_7_31) ++ (stop_d_7_32 ++ (stop_d_7_33 ++ stop_d_7_34)))))) ++ (((((stop_d_7_35 ++ stop_d_7_36) ++ (stop_d_7_37 ++ stop_d_7_38)) ++ ((stop_d_7_39 ++ stop_d_7_40) ++ (stop_d_7_41 ++ stop_d_7_42))) ++ (((stop_d_7_43 ++ stop_d_7_44) ++ (stop_d_7_45 ++ stop_d_7_46)) ++ ((stop_d_7_47 ++ stop_d_7_48) ++ (stop_d_7_49 ++ (stop_d_7_50 ++ stop_d_7_51))))) ++ ((((stop_d_7_52 ++ stop_d_7_53) ++ (stop_d_7_54 ++ stop_d_7_55)) ++ ((stop_d_7_56 ++ stop_d_7_57) ++ (stop_d_7_58 ++ (stop_d_7_59 ++ stop_d_7_60)))) ++ (((stop_d_7_61 ++ stop_d_7_62) ++ (stop_d_7_63 ++ stop_d_7_64)) ++ ((stop_d_7_65 ++ stop_d_7_66) ++ (stop_d_7_67 ++ (stop_d_7_68 ++ stop_d_7_69)))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_8 stop_l_7_9) (LevelN_append stop_l_7_10 stop_l_7_11)) (LevelN_append (LevelN_append stop_l_7_12 stop_l_7_13) (LevelN_append stop_l_7_14 (LevelN_append stop_l_7_15 stop_l_7_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_17 stop_l_7_18) (LevelN_append stop_l_7_19 stop_l_7_20)) (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 (LevelN_append stop_l_7_24 stop_l_7_25)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_26 stop_l_7_27) (LevelN_append stop_l_7_28 stop_l_7_29)) (LevelN_append (LevelN_append stop_l_7_30 stop_l_7_31) (LevelN_append stop_l_7_32 (LevelN_append stop_l_7_33 stop_l_7_34)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_35 stop_l_7_36) (LevelN_append stop_l_7_37 stop_l_7_38)) (LevelN_append (LevelN_append stop_l_7_39 stop_l_7_40) (LevelN_append stop_l_7_41 stop_l_7_42))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_43 stop_l_7_44) (LevelN_append stop_l_7_45 stop_l_7_46)) (LevelN_append (LevelN_append stop_l_7_47 stop_l_7_48) (LevelN_append stop_l_7_49 (LevelN_append stop_l_7_50 stop_l_7_51))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_52 stop_l_7_53) (LevelN_append stop_l_7_54 stop_l_7_55)) (LevelN_append (LevelN_append stop_l_7_56 stop_l_7_57) (LevelN_append stop_l_7_58 (LevelN_append stop_l_7_59 stop_l_7_60)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_61 stop_l_7_62) (LevelN_append stop_l_7_63 stop_l_7_64)) (LevelN_append (LevelN_append stop_l_7_65 stop_l_7_66) (LevelN_append stop_l_7_67 (LevelN_append stop_l_7_68 stop_l_7_69)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 548 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w5,w0,w3,w14,w204,w27,w94],[w22,w2,w3,w14,w27,w94],[w22,w5,w3,w14,w93,w27,w94],[w22,w5,w0,w79,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 301 [12818312436879408188,16336908278878811362,16336159910077868930,14437280243787293632,14245698994700059107,12808466939543343331,2653128935315984053,4327145659614170398,3088019753635406350,6560437843296182859,5727237580033317643,4374107685234336704,6808050914235236958,7126858858024648287,16590735339181456251,14970215608299537349,1025795130601226467,1025730977813742536,12821684428591915970,7197468392404263397,4495122523637087294,12834831358507486780,12808487706342154983,15068176896787927262,12469783201601145552,13117590564915697948,12948383545741938016,13345075214165424947,16589918951844297523,3344255227315598257,5753055294173425257,14651606308999599349,16630419570327174012,33334687218]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w22,w5,w0,w3,w234,w14,w27,w94],[w119,w22,w5,w0,w3,w14,w27,w94],[w15,w0,w2,w3,w14,w27,w94],[w16,w0,w2,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 322 [9495559370385535206,16743042645055165880,12509550095692049808,10031964652614758582,12954157072663099691,7595716268410043239,2243327231909933526,15052751729585889759,8482348872482176113,12878340600456528841,6121451586825446338,3529748049906580283,2189261981100472143,12514826546587957091,6967269480285702297,17755838516500706094,2103448273459476162,8875235028095922662,10028156532977183611,12745947467710870495,1020998675221099187,12745946768850608818,3739495175556932579,12737673480202259262,6788021668582994664,3326888175367629611,3115099147438074684,13046413047263607566,3112236614062645474,6174657902268005134,12948104787285762878,13310541582593392872,12902402867493123416,16407579069464129768,98770513]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w46,w0,w2,w3,w14,w27,w94],[w203,w5,w0,w3,w14,w27,w94],[w5,w0,w375,w3,w14,w94],[w206,w5,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 328 [2173967014071843883,4255386574636399676,1020939488198331947,16336260278514297627,12549880962295409456,10032628586060123683,5412916686045776910,4086093831242419019,2173518677695205003,13294846762032439779,14462123524032284856,8897753298364038016,15255050653823171371,12737499988678849460,6968769629849182413,10042600446716590006,10019399262146562875,868784662297381934,8902362336765283979,8866477688039045947,15789122665290643038,16767997298968356414,16695376775620758357,16409961144941181733,5425474920632957794,10033047500001938315,12876556284244505778,5565300404442870455,13956875203032862011,819849634313371872,13309799027526302566,1048020298671122611,10019422753320462517,4286172901115737646,7631267246533402235,6849449345183267707,7071037547281813282,158]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w206,w5,w0,w3,w14,w94],[w5,w0,w2,w3,w14,w27,w35,w94],[w5,w0,w2,w3,w27,w35,w94],[w53,w5,w0,w2,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 387 [4274733748799081611,17850219097780784158,4255491785768205061,1047944594895670923,8879826929560119478,7125741028522003550,1019261633297784379,1031801167255654837,13308899045697249819,13081579827168983217,3078969191711251281,8880108063495955758,10210218885994216363,5415721409801469368,14821562644056355403,13236305463990138800,13027986562478704561,13990070175572145884,6763318015097494573,5887703219863477350,13065420691171697166,12357355445111885393,13672841528641497890,15784594102481436095,17127665392852068594,2427701546586059184,14657927935534291998,17132223892592249707,10023758825215699793,2371069010062259595,13293354083169090620,7870950590041086855,2670113231971998754,12804267121088728613,2428877612535975505,3076770722385931045,1953396244233568177,17499621135586172635,5533600188854193142,12745991984505383883,2998758]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w53,w5,w0,w2,w3,w27,w94],[w5,w0,w3,w14,w208,w27,w94],[w277,w8,w3,w14,w27,w94],[w277,w0,w3,w14,w26,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 303 [15784600688524598101,14689857820597271992,5972369986856082635,13066035495060198114,12745938591128096337,12835782287756614429,13020493605482931380,7718642059537275661,16346978593817742187,17848296076934767280,18162502708801270589,4335660419639942699,3115412895822461995,13046412796939847723,13098692810338164962,4502339347038306535,18224711979021559733,16581968289910750285,16522389707268612787,4341013425817543858,8304061442887203883,4320046885155270187,4255405093337312828,12877451864066733678,12948098190084847794,12876556655602183042,3522576931018039992,13097001743562247723,14463231827540953269,12962272698984286387,3739028828165026275,10024506879451536955,6983028097286203570,31689611]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w277,w63,w0,w3,w14,w27,w94],[w16,w8,w0,w3,w14,w27,w94],[w5,w3,w14,w209,w27,w94],[w5,w3,w14,w27,w57,w94],[w16,w8,w3,w14,w27,w94],[w46,w8,w3,w14,w27,w94],[w277,w0,w3,w14,w27,w35,w94],[w53,w277,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 325 [13308896371765095211,12911304816708666338,13238252733108629730,12819693992777660344,16767150674112200643,16768606253296290641,16526904543013649200,3124990053713657395,13236328559844231979,13127477598017337570,12948104787155006434,13046518556315519880,4265164702860660968,16374619512968165950,6788020981382833075,11762831802946703954,5900475540448616933,13054629322730198315,11397138282196508242,8911633156171183071,1020841741302637506,2174320204828163871,4308727324247542956,3326684454584109900,2462392513936412447,14315934739285009068,2184368254920383178,12861009140151102251,12951431970054980135,13966414639895593916,16511651827450473162,16293565178275237364,14619436791957374291,14684915448141385258,12397895979237687778,2504777453726192098,928450]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w5,w376,w3,w14,w27,w94],[w210,w0,w3,w14,w27,w94],[w15,w0,w3,w14,w27,w94,w162],[w15,w5,w0,w79,w14,w27,w94],[w16,w0,w3,w14,w26,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 336 [12876891182016965419,9360644838278441810,16751995862032218942,16742276639135403969,12963644698462527076,3101620095393931954,4330760676263337532,2076473824624371726,3106962475137757633,12701240960851076638,12876551856904712418,12745948967872815800,16108015957828481712,12708038526732841539,11401886001952661077,3739463833098069235,13055525331567282974,7353834797052014818,2211761389273421340,13912112808313557441,3508501159461589454,3725386410005828363,4265950845697145619,4265793899139380147,1179443621759934779,3328408528641473406,13898871171340840497,16335594761126732469,1020963490787896144,14466679498013270963,11738826804877574021,9816584608618000869,16407526291345718155,1045695503117127297,10029772234484832435,129800647438]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w16,w0,w3,w26,w27,w94],[w24,w0,w3,w14,w26,w27,w94],[w46,w0,w3,w14,w26,w27,w94],[w5,w3,w14,w26,w93,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 288 [5632686686382612011,10033511879957749307,3884550270128896798,3124387820862319390,12878090667106712334,9359244477767892466,3110725369329791672,2178388594988559243,3353874520585558876,10024514958942543450,5828416459294784286,10024504682404480245,16335650460413769022,16094772341371696561,12948098190084848707,12878093897140241074,3112236625412929714,13099781325569897230,6637842056740386225,3353839816201158197,4490338082145648187,5443533535002014179,12962357582439691147,12819596788328454933,6610279690975068037,13461511830528310286,18184151800676779445,11248233880470949467,9825596604073757393,12746799748237527131,1034461993458185655,6585870532153072572,487909815071582]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w16,w0,w3,w14,w93,w27,w94],[w5,w0,w3,w14,w26,w27,w35,w94],[w5,w0,w3,w26,w27,w35,w94],[w53,w5,w0,w3,w26,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 419 [8897887697280588714,8902309331494208490,12299869529796467579,6601338462084179502,13415806866542960266,12275416916247094714,6573948248817032140,1859073622388325290,12275504571426053020,746254165531253675,1557209409452563371,16538613468045529320,13054680895278764721,9347226641617762482,13958092451647904700,3443988983530767797,7726791240827515269,13288861932544415851,13023635317591853910,12877246587024487602,229833132210435256,5886456617340350693,6798252968235244302,5887659722082571563,13668914914920831758,5886682842072296881,13668914915135789854,18094147122424036289,13676514808902127131,13066838861898233532,6103846395831014580,13021404817326295851,5829939521497708209,11421888103613127710,12746624068659730565,10254951510791949905,12887923112967988507,1946088418583622065,13916045612448209852,7754100999590928313,292200713900938421,241026384]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w29,w5,w0,w3,w14,w27,w94],[w3,w14,w26,w93,w27,w94],[w16,w5,w3,w14,w93,w27,w94],[w16,w3,w14,w93,w27,w94],[w377,w5,w3,w14,w93,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 414 [13310539025580602763,12805338777488034696,12953409939731494839,6823996681761308339,1048077759452764293,16768462113809150835,10032628586051963728,16768324779121358110,10055184369031482194,6564942845879000635,4267411008686244325,16365609902401344798,14246488191260368519,17409818578850110233,4578038823618976839,6811306894053734540,14247055746842080671,13772535134647350715,13572649002831600389,13595529119364657243,13266193484159258240,1056012438273772165,750518846601472930,6561323937829772202,11941958129122067448,12300943199587854939,9921966565378278842,14754245488679433658,5659538786881346585,12707814775990232506,12289267309319163322,18033888429957692027,11609858083987827604,1859774550982269386,16741073852525764508,13881163026145192629,13284315962795559612,6591963065669107941,2232763291806000562,11737986911090384475,17276344405577688667,2210101363692224097,7126870208596272859,124539]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w378,w0,w3,w14,w26,w27,w94],[w24,w5,w3,w14,w93,w27,w94],[w5,w3,w14,w93,w27,w43,w94],[w3,w14,w26,w27,w297,w94],[w46,w5,w3,w14,w93,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 405 [13098077793839419019,13068191969044705973,12818288952345998789,13238530909582770661,3870212647071299512,4264498985019783998,4475324211377976126,16767377401137639907,2458464812570413872,2891608034010874874,12745899558552163826,13403383622151600935,11593878062654708645,11664963991568235099,13094847703511907419,16842558468012057253,14708241052005772833,12944290508051762329,15052631761397912101,16553737881079834032,4587861092997421863,6605389065348656686,6600884030928653659,13818646036607513118,15686276898522906853,1034567539476864544,6569300328562996664,13236331881951507035,12852048161448605109,13093753458934917930,9951544158414573093,8897887709902580682,16865518147940809563,6605262621489392224,6610259141935737499,6582893375523628474,12377504357374902187,3052133932032837050,2443691847415107227,12370110521113815838,3073067022274054834,13452985127734490554,10]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w46,w3,w14,w93,w27,w94],[w379,w0,w3,w14,w26,w27,w94],[w380,w5,w3,w14,w93,w27,w94],[w292,w0,w3,w14,w26,w27,w94],[w5,w79,w14,w93,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 383 [10735044376319994298,18049204339148303036,7767081040593529687,11212630437066161258,14534311350436535210,14731541204564847036,2846182221107523532,14712359219056360140,4274958047943284140,7196564760995688789,10024547135498108407,16543478406710867339,16553653189871883060,16552898755975033269,12804267782672635824,2184779879950168277,15484797853382716685,13140196661153748954,12664379568378174309,12819075132044221180,12302191744446588855,6603889331404497422,13450763048610806432,7052670430776868453,13251294392649911374,12746789908923157344,6558851133680629171,6573201068063078414,15836263455250595315,6799087107463833015,3595481857886729648,224619106387813211,1012113663141832435,3328356984691607011,18073258114832267985,14617771684648700999,16581722093299591900,2108212012998082034,1006114467053695183,13398697007244056072,795815969609903263,58507288758]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w5,w3,w14,w93,w27,w35,w94],[w5,w3,w93,w27,w35,w94],[w53,w5,w3,w93,w27,w94],[w181,w5,w3,w14,w93,w27,w94],[w119,w5,w3,w14,w93,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 447 [9700625783023323585,13459775816228464811,12408818553484451626,12849860093184617138,3223457737384897706,9870474538880347307,14537920973977164225,1855573065229517087,9405809500806426524,2157898350734093326,17370151163976723317,5381936948224699243,13898155463020659791,13595167342779764586,2837175044230225579,12334440925251746987,14610324441340361772,5547021640034896938,3436048793856638895,18069258908349415071,4811158508005403433,14610463078603614379,9811237408548489922,2209888396474486703,201169721543539378,14672466012844857793,192435573772753945,1093266041494226091,9196881331235185164,18084248356698983983,2371333390797054914,4504053296446973454,12889895508426562523,2197945578398876202,1288764077816119519,2919318681351212191,12322599676412436712,17703661138396528398,14537919281179766810,820717838105823695,144315348176735099,3094568880947849200,11496239050006466792,7511435579610242693,7494526609699205068,16611234852571300126,9673316735839135874,4494786725468759582,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w5,w3,w14,w285,w93,w27,w94],[w29,w0,w3,w14,w26,w27,w94],[w5,w3,w14,w93,w381,w27,w94],[w293,w5,w3,w14,w93,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 329 [16310819229697449724,7052401890690016688,9163187114159354404,14050120484998342182,2892408402794230319,8880016718112433855,16350866506972800946,8889650362235690593,14250487063561876014,6583022672214603189,13106524416129112924,5959024619443225009,13971210456108062904,12806185315291874741,3845049729328198376,4264498985019783998,17416980346983134046,1968549925933226955,3524263995783033315,1018911369621375883,16301608581910622811,3440998735463595621,16077894814005607969,7472850973789530465,4496763861540693627,721225073924552203,8043435191011505584,3316902292732248322,13790136092461833832,14605805157383020136,16590702363760315066,7079216195557261345,814694334929611778,199219350374]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w16,w0,w3,w14,w27,w94,w162],[w16,w309,w0,w3,w14,w27,w94],[w16,w42,w5,w3,w14,w27,w94],[w16,w5,w0,w79,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 395 [12745949735453855275,16337004128875111091,12875985822398950224,6637808369701450416,12962237506033339483,11237464289820848328,16768220325141491259,10024506881662825394,10024517232425494712,4890780750759258293,3110733272920011442,16767658644168958645,2157437426664071073,10032628586051963687,13353710247345850552,13096999540227396072,16407707586866994181,16365609233832599351,9495214991260531877,9299085162396568078,11676721873999276124,14249611325681830924,890600415800903104,3514427039807817896,13892087919740502876,14559732698080929813,13892157188973901248,12109600951900359317,9915828831074229272,3544574640542092728,16941584905700751644,1025671833238052345,3707443915313158428,3727071160273406731,3691706169785793427,4292831716712887217,11237390620046899507,14533458074275625779,11076912919683864988,1197935708647842715,17014263770815130827,4154931681616843]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w16,w119,w5,w0,w3,w14,w27,w94],[w16,w0,w382,w3,w14,w27,w94],[w16,w61,w0,w3,w14,w27,w94],[w5,w3,w14,w27,w39,w94],[w283,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 337 [12732433369589266219,69689699254106288,3976952395283525647,13309028787618319883,6558862505056897848,9445090416524002746,4145656915616210693,10635395120907432249,12623880248192697059,16334617986048586550,16338990053141982118,3121243811782769072,16337104702735037710,12275592517618764960,6560806067740433164,9990588924465103050,14241760284011826011,11215567961224684880,11176977364558846748,12876324729088482076,13098687329959902114,910820834630390450,12748143438728018716,1054866648720103592,11810022361155771404,2184749059682208798,16797962280266484123,9091496041226378833,3101620233445748927,5737808147348466443,11584678940982505673,14880138482079645892,16509230650144792145,33335650382065]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w16,w0,w3,w14,w27,w94,w223],[w16,w0,w3,w14,w312,w27,w94],[w16,w42,w3,w14,w27,w94],[w16,w0,w3,w14,w27,w297,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 341 [12686125101628132907,13046412667285393634,12910424899434795234,14745007402089460402,11737238583841761548,4575902626798633408,16373735292592339839,2158036890947630000,3331906402212086727,12929319490096016949,3738749837681308338,13880316273634315819,14803858686883187200,873235032336957632,4259297060060176867,8205292447395945488,10031820980887487295,1021013438270472677,12737485824485774133,14482441777727979719,14822295305264692656,17875008750731970192,10434190309168010301,17409818576738595011,16107308845268835372,988826549029340033,6579292552167928037,13065702168160236005,7305372045484447671,13449361083170790309,13449360570456102333,4277040988644029885,16509804587066829403,11082474299190524065,12944289853009974732,165]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w46,w42,w5,w3,w14,w27,w94],[w16,w383,w0,w3,w14,w27,w94],[w16,w0,w3,w14,w27,w94,w121],[w16,w3,w14,w27,w94,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 363 [13970916177087308738,18207983752738382787,2885695349832851724,16285234669040738908,1971464622010917547,14563335029355036874,16331726100916975040,15111196098986511520,16328682924034357681,16319622460248537488,13889868770746441360,13447965927398942304,14559628289689418663,13885454420051537328,4277358669028138544,9277632661017706764,16884206958803993948,11584877434777675200,9082248498109598300,11530300470257311795,12085333027148506554,807004884667786046,3112181626209251507,6560238024337328907,6605560588882260138,16157330217325276074,10961184915950602673,1023359074981581795,9431622883602461499,2158271085219472259,724581130045678536,3723151201761376698,16154608723442053899,14932688277738425009,14951452341796113971,610700222261]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w317,w42,w5,w3,w14,w27,w94],[w317,w42,w3,w14,w27,w94],[w16,w292,w0,w3,w14,w27,w94],[w16,w0,w79,w14,w27,w94],[w16,w0,w3,w14,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 409 [6973370753174234054,4463382130761661470,16609528774017844827,14249611384123714992,890600415800903104,6968863875861430502,9033108835477005835,909828334154006730,6651374327063829340,15781710465712463366,7472561839598890416,7616676785231749006,15784006615893543998,12817350874488036108,12711724340905786637,13437598801730428525,8888833923176147874,806683831289393898,13093013762513019059,6176874196933915043,912635395894258602,13428338420847715770,16108816906700086181,10390648985894467729,16113514289706168606,17514158018770705297,2265837281640909751,13915438813235240908,921492522670879740,2157280558388354547,2274845479121641865,17406967946313588716,11664045639915717017,6540724808017441539,4463600597177227342,13081755749690041772,11284913343122713426,2186559320468696705,14824349195151647711,12961319376265456304,11245803077372708874,13951195007053205819,17907869391562345977,1097399466447857818,49]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w16,w0,w3,w14,w27,w94,w198],[w16,w119,w0,w3,w14,w27,w94],[w16,w0,w3,w14,w27,w94,w187],[w293,w16,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 399 [10968545246787835545,3509160676762380617,804790493986892592,2203359840171000587,1855798101356365027,2158090515171709852,9840914095748133786,3832631695336442287,12735422194235899950,7595770141288901424,16078406487899937817,8205329968437108419,11529427114561417404,11245957695511595215,17295238980886567995,1218317286786588602,9548158465285921948,13915700765777501385,13921534773388483609,232202566030911497,17430353544567154000,807001081327734077,12732435956543728435,15838222051946902832,3514184139891926281,1005162880021957166,1953985080094815113,136675837558535091,16084621703699705397,5959702895920493233,13847208888533901136,17347876779911520256,9227940523506948893,3338950930667373280,16163618283405070563,5971840935825251927,2184492329609519134,933362244005936]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w5,w322,w3,w14,w27,w94],[w384,w0,w3,w14,w27,w94],[w323,w5,w0,w14,w27,w94],[w5,w0,w3,w14,w27,w324,w94],[w5,w0,w3,w14,w324,w94],[w5,w385,w0,w3,w14,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 267 [17431380167263731323,9360653443117312797,16751995862032218942,12817112727946453937,16336722653868347015,12732488364271025796,6808103989359587506,4495137549594822582,12700131922048615816,12816996647380838579,6583237207052708024,2194634671356675047,6561221186984623739,2502626945887190514,12334137524400534202,3351214357593414443,5408395766424897659,1020342523655503483,14186284674232337148,16078387499367386815,13323510840389700785,16726083411389057888,13741009824489888675,8901278799022997093,7057080126282380894,12819019755543300158,12963662702490203108,16738622378628297192,2531654668127429808,137393028254001166]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w331,w0,w3,w14,w27,w43,w94],[w46,w331,w0,w3,w14,w27,w94],[w331,w5,w0,w3,w27,w35,w94],[w5,w0,w3,w14,w163,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 364 [12948382962522465714,4485005604598035891,16351793933172650466,10055231040872821937,12902350404626123611,8894087772930661173,15686267172741610274,980391767912098224,15553984724970103451,13140196522823133911,873118791320165221,8897883791602459322,6566506350931748786,11940237962398821026,17994875261920688910,12817009401611295773,3869623813923348011,11172914515636268234,11082265914055451166,4463544315928978124,2202171331377752253,10219757497456660475,9562463522212672030,13915598110547044392,15788453895096900041,14475143962337325083,13912994373158814243,9568391759824273689,3110581134451401230,13205644154009871026,13271593007571764962,1021030952873407460,12843208588794394082,2471106086761020455,2025628132720042603,2097582836993728735,5426024925390249195,14491523800377646878,13969917066115419633,5434751791686164116,835168465127258126,130115551417]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w5,w0,w3,w163,w27,w94],[w231,w5,w0,w3,w27,w94],[w24,w0,w3,w14,w43,w94],[w24,w0,w3,w14,w27,w94,w162],[w24,w5,w0,w79,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 323 [3131195771503913771,13538910281307933454,12836580681095979234,16479178743645933094,2058647239688588785,11055012731571118303,6810762187575806940,5964263324201066044,16085798069867527182,13969904243044501953,10715395713034687194,2178368154567310923,2531619523122196258,16407522869809920782,10030053695851522225,12745949735453855275,7943771273731039923,13683025292073624543,12732433370294301362,16411086116413451122,2185848588524172737,4171382388942583132,17677728817381949919,2175772897274354717,13069036268066647691,13122479658014159074,11032707609549020313,13969950668565322987,1025675289961599432,3997279689810588531,3727066495989658427,12950397806622356283,4265977701056854835,14743546827605915963,6791350832999406489,2161357410776559515,13245005950633114413,13082793403656155363,5635849412368381622,124]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w24,w5,w0,w3,w14,w35,w94],[w24,w5,w0,w3,w35,w94],[w24,w5,w0,w3,w234,w14,w27,w94],[w119,w24,w5,w0,w3,w14,w27,w94],[w46,w0,w3,w14,w43,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 355 [13276131364772858699,5458149394609636324,16538335276403253790,6390860258769500341,17843083744053566965,12744937417098322612,12731921385148891056,4322290417565499327,16139612416617001183,7740505723530162352,4449855348539353885,2514333826979475727,4477110949230100043,16567650058266014693,15923412102042844704,18116850285441769467,17554405440944648415,5435861247064435056,10716680270086527368,4073950898326180072,10031964678529944435,1024866029130660139,1052933783653500338,1222115689838091571,2160916371923579363,14920691454510320413,13021933047450292700,5446988361216107508,13991324568735918923,4268263397660534204,16275969625327615663,17551404382014209473,10984295987984886214,3713386582405136863,1024913300620446519,17714296916366069305,15922115358285689635,16335417101920702315,6566780084834854075,2200897603881610815,4259995259497554738,10030053695848090398]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w5,w240,w3,w14,w27,w94],[w116,w0,w3,w14,w27,w94],[w5,w0,w3,w14,w64,w27,w94],[w46,w63,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 300 [1021045041318792747,4890643302422817788,13046412863163392699,8890354935978991842,13236280411166138206,4495433537900496816,4479742683352538706,12890067062423553247,4338923450567537328,2065760182344601454,18064183425892004063,16078601696045505755,16275760739277285345,3102462422231677337,1949543083899820814,3326782566129405483,9347268628456352539,5828416272327199531,12745945268687801899,12739498126549827777,13891266978309213345,887422317957988787,13888850689426246602,15118216389301547441,17422488433141423700,6555431071881505547,12805734325833741701,12876549883618701744,351099412375944696,12878239821179904694,7718600345471822642,12988164852729126539,10019994097448890856,13021228035671296843,13096999549552767208,3844981535270095813,16361110219658246974,7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w46,w0,w3,w14,w27,w94,w162],[w46,w309,w0,w3,w14,w27,w94],[w46,w5,w0,w79,w14,w27,w94],[w46,w5,w0,w3,w14,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 398 [351100580605074987,16335594761126732473,3137649029092127152,12876555680104516366,12805365165516252088,16767617461953240661,10029019364920802210,12948667785174551355,13190914795410638168,13022356114344112872,10029001080256639720,13250353580914762719,12875987815324902065,16767167355496739504,12948104787155005985,13309465903739146472,12745948583583856984,6174916450901672419,3595453854809152542,13122476224672446862,2160016004481939865,14897785645762681887,795786328414034321,3691601190152908979,3727066495989658427,4584439792585008057,13374452622469346227,4159524753280441545,18324917214661024606,14750501669624823581,5237477250255872958,5636239399533333684,16079294213087185900,13080005714624011012,2473921084039673176,16532985699713807077,6164177873876113584,12370018920054263380,3078975258086470479,15759261313650535090,18428975741593718257,13491600987307899917,13027538231877385163,5102328850075618812,3763800646532714270,187]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w46,w5,w0,w3,w35,w94],[w46,w5,w0,w3,w234,w14,w27,w94],[w46,w119,w5,w0,w3,w14,w27,w94],[w46,w0,w240,w3,w14,w27,w94],[w46,w240,w3,w14,w27,w94],[w67,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 446 [351040119171583563,2184496366432562780,16559487301107995938,12333866977733028641,1007886835870512164,5746839188783280124,16111924988505470139,13295390264606555396,15053311628444545489,10634009218844407953,10572397535565099923,2802245655285959467,3524572875298884699,16383353531269362131,2142551367614583985,2109601357091392331,1088511506572759267,11040986920054337983,1081136453321855206,8120191560124659824,11004743101396988601,17449578998618270507,17362699535565667270,5425467541221924795,10634005407197270813,8024672584913962723,2158487505474805564,3108034474145871039,13817292911628984958,12745945268688105698,12745950067381416625,16330300858969416369,2360697991723016864,2034250497406151214,6560806065203206971,2360627873195536938,14536031052858706507,2061272707003173297,3110595537458336226,2093594258467513010,5616237994376629803,1021016267347929922,18017954062737417439,868722633915436181,2025790775597703362,2093595849249640671,12653295202465859868,89298208]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w46,w113,w3,w14,w27,w94],[w46,w0,w3,w14,w64,w27,w94],[w5,w3,w14,w173,w27,w94],[w46,w0,w3,w386,w14,w27,w94],[w46,w0,w3,w14,w27,w94,w387]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 348 [10542350457814264619,3144161194633473579,16301027822702682638,2432736405402488304,17429524920241544990,16326156691489521709,2173886555485233840,16335031811264798491,12804493166898229680,1949543083899835058,1949140137516211212,1954783648602005706,917785192249055906,13770631123241654811,2185285689672970688,15268625689995231423,16540407195501459857,1959544245470737584,16076458872916235547,1020922873329660964,16335033804063124251,17418412683945951424,14559198757079789613,14559100489093460171,1962192965403259083,14700557444588876863,17430369204225299377,16522388592514374865,1959544186051713200,10761086984920129295,17415950506972590309,1949543083899855437,3110609715296144939,3110635702089605811,12739498126549827779,2513893575733929377,16509335255385088803,4268936556650225457,16388866101281534179,10030839451536600562,63812582687586483]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w46,w0,w3,w14,w27,w388,w94],[w46,w0,w3,w14,w93,w27,w94],[w46,w42,w3,w14,w27,w94],[w46,w337,w0,w3,w14,w94],[w46,w40,w5,w3,w14,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 309 [13250352223643962923,16334752846462509745,11586103898150939440,2361306904125967548,3515800696513633194,2184748360992356894,10642508513246190363,10439821008806559503,6146104194499721499,3834123716238457115,13238909589014270777,16914463166668716583,8875288076577256113,16331924348412799531,1020666361419981472,3324559083086676703,4277183390831742506,5630037959403874907,11592911176883542476,11771227058796047858,2383212542184039859,1948962477603960031,1960737951165913868,2429142662729868786,14343698882727526206,4111207990176583160,1359974322862722201,13052077497190093348,10614408062233683895,9100407830588252901,3327600332516680883,5552375067681164841,2104460556795]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w46,w0,w3,w14,w27,w94,w121],[w46,w3,w14,w27,w94,w121],[w317,w40,w3,w14,w27,w94],[w46,w292,w0,w3,w14,w27,w94],[w46,w0,w3,w14,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 335 [2484715557211578594,3509203725227639786,12876647902313394955,1020643839341899952,9090848076690230826,11181929772053377571,17526617990058028531,16081851857725678147,16306167222247761682,13406697202247673008,13567816454090955689,3508499698425049827,12870145315584295691,3312084320851472969,16299410174897238689,3146629513880974768,8874263600829936314,12943963317608901154,12950845867264969520,11143516994330665909,16306209468736742578,2171273441288250022,3614476877606630299,5643540316187415266,6102910914152973535,5959823319507318091,16333515851758167339,15051671941874312369,12818581269581381561,13527603541775725755,13524842667996562367,5425636108157207268,12951010800852421563,3003]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w46,w53,w0,w3,w14,w27,w94],[w46,w0,w3,w234,w14,w27,w94],[w46,w0,w3,w14,w27,w94,w198],[w389,w46,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 384 [5959807180905730741,16299738654516491563,12818727016028130897,3148264690704272212,4322254680267760351,5456988683607161851,12415901609286110907,1018977121779102178,5425707234203794205,1030193259526114235,13525634265619778491,3312794890013348068,15184398486151756160,1093132557118140849,1123383251725046455,14524305659053093335,2512851339565452444,8141603970212754067,4164872859443556601,8139050228535908638,15496729026746244687,16083429527543615729,13506563885931311216,5436109800104796895,17600591189935329099,5120435481253835536,16095467690883891683,3678087065549838660,3508500591775789867,16367457009987217691,1102271363569361698,3595122599058706681,4266246811812151519,17574014360953794787,12919435575551255494,3900925535171845691,8227507191816071966,4266104270168924643,3967446430947102515,1049588624678171467,3328416795998120294,16388208459292652299,4744191321733919187,16388866101817238302,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w46,w119,w0,w3,w14,w27,w94],[w46,w0,w3,w14,w27,w94,w187],[w46,w0,w3,w14,w94,w187],[w390,w46,w0,w3,w14,w94],[w46,w293,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 416 [10533355543847826105,17983358261879960249,10446539337794938378,11404486035468044025,806341768171811215,14749902285399966361,10447347903921852314,1025817483488595771,13992116415323484943,8139329159251950516,17966825707092625678,4164872859443544365,17802607251399178526,17527006518162965552,8138865737142439878,2512784528176461583,5921968816495189821,16516192918367789670,806338607073408176,12876647903790281555,16478920403392475312,11394967032990681888,5456971092996258717,3665712199622151099,16479866427699051312,16081849270234561456,12768513283134012706,11034070545771214308,4120293765004482853,10577990783008454835,17362258587177595689,4477387056386871197,9100405837719816990,4477109498806424099,1151779047101096652,3508503476556414911,7090444998097439531,3796786709135615266,16308953929343120715,13527474226635680688,1061615564666649595,12919544136091316959,5408307223318121268,18130680810773459486,16483090197627272093,5418081860972659521,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w5,w391,w3,w14,w27,w94],[w392,w0,w3,w14,w27,w94],[w287,w5,w0,w14,w27,w94],[w5,w0,w3,w14,w393,w27,w94],[w5,w0,w3,w393,w27,w94],[w394,w5,w0,w3,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 262 [12962688716593905275,16480837480255021544,16408778070338025393,4488714694029337777,13238244117372514790,4488697033956128738,6808082588667423531,16696168419642619826,12963081885423795041,287925941540119524,5443535733981612859,2602502416374860606,16662838402888282338,16509910523718001841,3120528777788407281,3121757103099607221,12870860292965578933,13238252112128475367,8890641902718137060,18224937728970813180,6802938698454158157,12746958583040052811,18176100516158114656,4488697239033566494,13022072443427599334,16581773474481791463,9359801528250131635,10025550109192421630,16409062186090908462,12818564924953453745,130109291315]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w5,w0,w3,w14,w27,w395],[w5,w290,w0,w3,w14,w27],[w5,w0,w79,w14,w27,w162],[w5,w0,w307,w14,w27,w94],[w5,w0,w3,w14,w27,w35,w94,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 295 [16479605497398050427,2182973847122469043,4470700363086568971,16768905321464413771,4500191934642293538,4259924891670918971,4259924821720113694,4278670017823656734,1025557573495142158,16072849661079302735,809306502717488321,17502911532569594683,3312224768167959101,16123781632802813859,1004511842618080562,301177344073927597,3318005190622266079,10035196390863487711,5400353287695808030,12961562857545084555,805703033447932398,17387570140126571326,13205362344107922477,1968162875450450097,17677103656672014821,10028199933701905437,6391092423898663707,13671745126784847918,1998584237268881841,14651050392899232178,5706869166070002615,2016240121549888276,13267112905729726991,13277420399673351041,5428162784709062129,13002086426998600117,800245501125733873,1508817164286731]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w5,w0,w3,w27,w35,w94,w162],[w53,w5,w0,w3,w14,w27,w94,w162],[w53,w5,w0,w3,w27,w94,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 314 [5886456617340350693,13251257091947305742,12805230957172559441,13669862060987363773,12807599356097183153,5886682842072296881,3311362837360456734,1968901745921018628,13812788270581826271,6103867532326052081,2183474920348273422,3110613346821452827,14029475400150202544,8337208942501357061,794894614325055573,13106651331626579979,16508790942200044369,13528842968784326657,3311236558181506573,11245402486459138068,1947815763794806021,13046720171514267675,1947050725748329300,3316132695808782524,5886456783395991992,16019779847142578958,1946088418141996368,15788242801719499708,3311362817278456242,4818599889158275108,5777867611808987911,208655482665166149]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w77,w5,w0,w3,w14,w27,w94],[w176,w5,w0,w3,w14,w27,w94],[w5,w79,w14,w27,w121],[w5,w3,w349,w14,w27,w94,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 307 [4352735536940404619,15257830172288313270,12803980850277700532,2679062691586584052,3317887064052875999,12948104797315885240,5705650613945348328,16275743571405039805,4495124273391253695,16191256546309546975,3759925918478885811,667341453603646987,5429291526477791967,8891860917526891339,16950207851394479739,13266455767281257787,13321850127156900065,16767940351163796328,16768324779104580528,13308331412398443344,13035135988775761376,3310343297698083808,16094249745336109892,16072845134623825218,16191253461246112594,16101867162415849329,16106330183206565458,5971504198224755026,15361211336901340666,16081804467053155039,3616639119286908036,4477668891542024866,2430463558463370208,155135730813767463,4470476698084827678,12837262402846318763,12732206622853243056,2316685154512407328,8667280171054]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w5,w3,w14,w27,w35,w94,w121],[w5,w3,w27,w35,w94,w121],[w53,w5,w3,w14,w27,w94,w121],[w53,w5,w3,w27,w94,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 366 [13167342006956720299,12352014507918932662,12336551020915346100,12323162822228558922,15009389047020434603,67681341214444559,16087105117350725437,4659822900562365266,4629770983857717762,16089866453639708736,3077119784943372164,12990352423456801963,13594975449015562426,14605818707305479339,13530127522540014267,4674981802983825898,2514323244220961503,13453347935692792868,11530062975859745354,4222189192897247,49551720660864551,16086858625066933767,16189040641656620386,12370048981067410208,1009369429167524532,153650415945994975,12366328648525947968,12874419152733085188,4746876128294080042,13838070993273413646,12703164418543561515,17626541316618854890,770190114159650093,1020824713603204132]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w181,w5,w3,w14,w27,w94,w121],[w77,w0,w3,w14,w27,w94],[w5,w0,w314,w14,w27,w94],[w5,w0,w3,w14,w258,w27,w94],[w5,w3,w14,w261,w27,w94],[w5,w3,w14,w27,w316,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 310 [8247830319846339042,8206196385735901426,801835220294377650,15833560083990428338,13529288418544984235,1993928787994806973,17527937241821618656,13453165795060282669,7124448518180219658,14433468017493618182,7473296309922477794,7124428576958135101,14280350939614686713,13131946646700909279,5421757480295097267,12957894320389665510,16072213533469946835,16069796605353570402,3598008744184690786,12961555312624656158,6776596085587821550,16306706229557652284,6981342544352698547,12911304670679600683,9359245527061574370,7341064266049446579,7473226664218189694,126169007042049596,2083826653995941148,4470735597953213773,9430739978359297205,4482367918221635083,2338176408624259807,8133219757230931467,16191070689213562116,3310188804395163430,5617240937943052855,132166297]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w317,w0,w3,w14,w27,w35,w94],[w317,w0,w3,w27,w35,w94],[w317,w53,w0,w3,w14,w27,w94],[w317,w53,w0,w3,w27,w94],[w5,w221,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 304 [10727391028876520533,6527087755645394518,770130603534234891,16130727473132055515,12740038215531693713,5599288281856269162,2187818119881358592,16158980365283428157,289359459787072832,12973541225033716740,13671448199678547712,15828986846489353818,13027578801776604331,4748277612622427212,817248159583483166,10727304818971267253,27133748151627351,265777279407415052,8073547514790288983,16505144734663750880,4972226043099594241,18326323706241876453,4980423576641012737,12322382578078916101,6143156457724464564,8205380998234050132,13127582860874803377,814724755846719416,12046555600310176635,897025253642874427,405366731487]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w396,w0,w3,w14,w27,w94],[w5,w0,w3,w14,w263,w27,w94],[w5,w0,w3,w14,w27,w264,w94],[w5,w0,w3,w14,w264,w94],[w397,w5,w0,w3,w14,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 286 [16090845845608147755,3101623531983778468,16696695256094812939,6801531918419983206,11939218927577939579,12875839338168671019,12963149296518801589,13236281305986697191,13141076051960563632,8419456915463687799,16695660717918287390,12699694514557546496,7523372880836299012,14247733854297253436,11708556047875287979,12158233234567209618,16695941729796991787,5438953599155469093,16982642869476723579,9430369827554030807,3310752853850730081,12357915070908465720,16577322648967231497,4502258638555669446,10789036576405692903,7961121588695686042,16621388762095450038,7965497649211106485,14709352574036928693,8206604355189502178,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w292,w0,w3,w14,w27,w43,w94],[w292,w5,w0,w79,w14,w27],[w292,w5,w0,w3,w14,w27,w35,w94],[w292,w5,w0,w3,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 327 [6573948390279426610,12861451896942910221,16378267062752140068,7936808963561535665,2526000087125385819,6787455269000121614,16299127263120470498,16085466312636150577,5577178222853582484,16086417458173207766,11197904721595490690,8207310814495412703,17329414750370394854,6325168096063709180,1450252542684295600,36836940347210747,2486795274061089456,8906906730512037042,13842659952261269424,11798369078855339451,4336450427177417387,1112917019612363899,2315414244780150640,507511959241887264,12803745070498623925,18089464653672700605,3310896850169237424,13523090342809821752,1945796167795915440,12689977287734112738,5632524162032319425,7506923080745472061,4900446368390204416,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w53,w292,w5,w0,w3,w27,w94],[w5,w79,w318,w14,w27,w94],[w122,w5,w0,w79,w14,w27,w94],[w122,w0,w79,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 312 [63615706440196224,5616463746600927774,18086742114608209946,5201079236347105200,2171263121597182434,3310392352275571680,7200887338956939384,10511345275840942366,16966720805325884444,7828627442715506411,9430280749363956574,7624515201628909049,11209953079009896238,1283160575586296262,14524602586848833017,12948892175034847694,4292859864919273648,12964520887577721139,13345075624242393326,16101410693273326387,1436287038742034482,3997430222081871003,16998887365654210359,1419740813853715518,3667961430432410860,10583211407436583143,17046609602962738672,13189648591724445385,16112894081309259632,3665780342390329795,16135248606001291129,10583240518872773266,10583275703203262132,9884828881034338070,994707370727]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w5,w0,w79,w14,w88,w27,w94],[w114,w5,w0,w79,w14,w27,w94],[w5,w0,w79,w14,w27,w83,w94],[w5,w0,w79,w14,w83,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 405 [3380869591876173167,16279150555584955103,4259158259993351094,4824184092070367711,2195633321519800183,7732116178757168875,18103891683805946347,17732043592588058465,8382007590172719026,1074986740424305438,13204250338069746399,1040579768098033902,13898628716380106353,15524109173604699511,2166486409449796820,16283096475493929787,2212328306459940449,13898401117473152747,15524109173604699511,13483639811823957204,16118931524543189998,16103520827960587249,4464159316003158388,17832054888259399535,17199782804934096205,16220327521434921744,1041073543853444720,17000014282067045244,13867673328773468895,5833510578247245310,13012787251163110900,17853163888648304963,18354353136814499661,16103931028647410509,4908721231603962563,5064627917712528607,5971615209464750793,17202223217128447606,16968696891551119303,17586913486179473387,16087164232734104109,8692755946628259218,1040593957489880567,5570529705708175583,15524109173619166711,13046719162270151892,13011708478000853742,2157399143683002142,13415648312635027961,13208485768528885007,16135055295959183847,16128549099851921588,2300299208172632467,1607212720166030836,3314296047092968951,9132934606464412601,16102578883551440369,4080566272949922]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w159,w5,w0,w79,w14,w27,w94],[w159,w5,w0,w79,w14,w94],[w5,w0,w79,w349,w14,w27,w94],[w5,w0,w79,w14,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 444 [18130563835822389755,16968696537431107785,12889295733895184891,16941184938476556208,8121972596946556686,17201723866527093975,18095125419641531411,8610033582077692796,1436280940217104364,10123242141992931196,17833260003159215228,3312333679931917613,12889157134217833274,9005856948473632706,3312252658641985399,16703507758892443483,7723094928605970097,17832199395819893471,9001696163625655085,14083846054771506923,17862171087858179582,17811476967181506381,16102361824187184157,4533750956308787812,13244155112977199335,10462208357774006476,13813632129817062897,1041702668274220220,17406801104535281950,10127745906141556045,12817426156223201531,12820371219300622015,18095376312426176446,9203037647385190670,1258493364027460369,12717056717347295612,17776107042734083599,13745291258277714509,14899442345035298486,14935142488731654654,267604928318846641,17313234781713149428,16103913690683775565,368717662903146932,14033599335083002815,14035772662837362162,3913051958609732754,1293092676907118068,1886428878311337457,1347384962552356673,14640638003457684715,8940103731161969375,1139743294757925905,16069987799521014495,17582300525120967106,16088833428816149549,7795150461168825794,119]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w5,w0,w79,w27,w35,w94],[w53,w5,w0,w79,w14,w27,w94],[w53,w5,w0,w79,w27,w94],[w181,w5,w0,w79,w14,w27,w94],[w5,w0,w79,w14,w27,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 449 [11880333005181184892,5012343019356946126,17612288709366614772,16099036095424234541,16103931282870225572,16088158857288927924,16087634967110273556,3310924508157658212,3311343229508811880,16946465058608254844,4943877018161962820,12817732920031232735,2169823385953218867,2211565719581188454,797543545104886574,12882185851363176715,2216166007384010262,90880135393471246,11462442671784690911,17294601310039014427,16001818157227464269,17852584151472005532,2170386333504232493,3314881180980751856,3255529347327325873,8020333422648881857,16069301961217753569,3200788631101903826,10583438209137946987,4774624022736694039,3178315239796147423,4810331820552585951,16514124128869155524,1559053893305757764,4612513053096992636,3310357883559203551,11291579469434321773,17004352798456334843,9001314461139787644,14410131205137239932,8609757410928670663,814587214868217035,14751386510050847947,13905968634473020190,1066424595041746638,8940063678677893612,10127607079927073951,5971548770217819004,17856686629553948879,8940190308049709613,3310178448927625596,13242781626319962509,9884821616807279631,4277868989241040439,7799657202742850022,3312141440215200486,3311468298996211610,12889039050695969691,15195123349833133567,3046606027583672]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w119,w5,w0,w79,w14,w27],[w5,w0,w79,w14,w27,w187],[w293,w5,w0,w79,w14,w27],[w5,w3,w14,w398,w27,w94],[w250,w0,w3,w14,w27,w94],[w399,w5,w0,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 282 [1041378246005076199,8417763606978754166,8994496658928613197,4463933539425935134,17539536179730755463,9724984696725798685,12627519943692948447,2030544669912419830,11325989850337952479,2177377367450939878,17430684476726196079,12891145181090732877,3039357904415580896,16103886284181999095,16103759454569280946,3310377583688676290,8123881158838287453,8338168822992267019,15125171042411509262,12747435644052524404,4463915947239391456,7439598572654292119,11258427106010357991,5489307946778912710,17277997104417587935,9504352556503744129,6810540079298018078,12733848446087522379,13236838731911508151,804784504966120674,2182907171957312299,16479207658912669474,17356622351649922833,17199498461411237515,16662838403190124607,9563538837390179971,1985358]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w5,w0,w3,w14,w27,w400],[w401,w5,w0,w3,w14,w27],[w5,w0,w3,w349,w14,w94,w187],[w5,w2,w3,w14,w27,w35,w94],[w5,w3,w14,w27,w297,w35,w94],[w5,w0,w3,w14,w27,w35,w60,w94],[w5,w3,w14,w27,w35,w282,w94],[w5,w3,w14,w27,w282,w94],[w283,w0,w3,w14,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 312 [16191536546671637478,9502790809580740195,16192103388452637470,5437169326337621617,8350997418576437774,2182871987627747358,16479204566528183176,16502003795697945426,12839282180452899570,5426309983507729300,12690663267453898571,12956873380744723215,16482065249154956047,16481451542352017268,2184726423190969168,10168553264881408795,5887642155609536485,1953396467051518747,12833893025758691765,13392783749554486209,13066156044748831667,1971368403497499483,4733489037203299647,16104401701727637072,12411341015050219844,12383507355760573269,15842445968333843419,14822959487604875999,5385665973222877872,13599143252952003803,13527437566587641436,6607314789657222347,13023036126704952366,50394151835]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w402,w5,w0,w3,w14,w27,w35,w94],[w53,w5,w0,w3,w27,w35,w94],[w53,w5,w0,w3,w35,w94],[w5,w0,w3,w234,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 371 [6173057814948330165,1927463743347430059,5414651330887615967,13020485461581791819,3081213157533008420,2430463563194809778,13451026937966897842,16095349099610160069,3076207566279879700,12464856529294115087,16333466297449590012,6993827378640457968,5902108452701768390,9377031321638018693,1045976998535035662,13063624087285603876,16479201062700340404,1019078111808080672,12760022317818187339,18095379876250984383,13478711717167948980,16743870996217332750,2443285529807413028,6757012774012134876,12406205391520679236,3310598835520414786,18136055133073677547,13771844872392733888,6771191788869557270,4957602338842368160,4616458178317579983,17918431492264693790,4463365783164579373,4687984416278922463,17940949483986620660,11248234420525697041,10065801343116365777,15418222732785502990,3167366586564840]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w5,w0,w3,w14,w27,w35,w94,w198],[w5,w0,w3,w27,w35,w94,w198],[w389,w5,w0,w3,w27,w35,w94],[w119,w5,w0,w3,w14,w27,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 441 [11166793385631034475,16124562316871352,14035517168315269557,474729729778507650,17834263329107913504,1161843899749168896,9948187358988742128,9860051392524485678,8583303144051591940,13525637115541500939,7748574003739275440,5094764149702601758,5828813800892940446,6792206954304183044,297488999604297280,521581090483223979,288243767669689840,4682347107594608388,12683332881772138416,16347798024183591940,4951508808768975882,16076529639694316731,16347973319948930821,2200588939146960523,1048125852231790879,17777606720173148235,5094725432787021041,3189002205254271134,8186446539403822564,16738122366958989724,17415515434924393472,16347973198882541917,5424587932928450573,13207732799562185648,5407539407075980468,8349540359741409291,4127495489766040058,16105655120587344180,5620197526393124433,69665091102534113,3350697651426361591,16081932119203349263,795748385216794594,7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w119,w5,w0,w3,w27,w35,w94],[w5,w0,w3,w14,w27,w35,w94,w187],[w293,w5,w0,w3,w14,w27,w35,w94],[w5,w0,w3,w14,w27,w362,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 473 [1946704986922380112,18068391960789373471,17303671105116966701,4949691221461151957,15208580083697564669,18283219965807625407,3200705771420207883,17603954577953013099,2179860161251491613,4971760626516886480,16429910181616227551,17294895954508397825,17354040633792134613,18231749065916344533,2309008700557971408,13063617669193647442,16520664569185786804,16333619211104140209,13390294891848934576,69525381363775967,3313436857486668957,5425607179211242319,16347818436442436784,9289721771877130063,13182845055115589819,13221354967260246020,12734975198746426288,17655600701667543936,2878608440943817053,3310155072498807070,13296678924726239375,5425579758810348464,13063617669192766754,2473889277872419668,2316580987058662080,4345336519785218,337852757552410096,12703252395868556875,14342570336270615732,1081129952400378570,17316432933560208305,1009104609329525776,12844564106068541612,76354558227391498,69525384317612350,13260931586431927520,13821793825644890884,3166643685968772,130844554293435]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w5,w0,w3,w14,w27,w35,w94,w189],[w361,w5,w0,w3,w14,w27,w35,w94],[w355,w5,w0,w3,w14,w27,w35,w94],[w5,w0,w3,w27,w35,w60,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 364 [13676810565867842780,6071867942498439403,3363093102443871003,5086424055730193375,4396588463570463524,16121501580957534672,13477602134906092274,3310678693775469488,17346526589313071967,13002138462264729389,2689805600924218459,1511979120011160491,5423658538734777055,13506300473031296075,7714945167319149755,13496075390020550431,13911412788721597241,10668483208773636346,4439983658693314198,1221684619288773584,12745256412059333604,3310351382233156539,2688651339220321759,13812858919530134192,16347990819487023135,990981978915060494,13536710779981585628,48602858179845182,8349863631452421036,16171350870797021199,17346466588315552692,4490569665963482925,1969510464392945359,1954089163498041573,1953205104810245557,13671734114287465179,2002900942988399025,14647107926133250973,6016557682219371700,1963817601198897998,27]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w402,w5,w0,w3,w27,w35,w94],[w5,w0,w3,w27,w35,w94,w187],[w293,w5,w0,w3,w27,w35,w94],[w5,w0,w3,w27,w362,w35,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 357 [1959732080660297179,2209906987585231643,17639116223184244731,14636121180892971613,4677745648949994114,13668674093710053035,12807589363326238129,2430463563026772413,12890053229364436878,10136683072559337002,3081065539784420428,5412853836392674334,12817981574378468638,16481453096821268964,3311444591802039217,18138770544567581580,18157312738735099965,5458639501917818811,13526736008066612030,7088091572298900667,16294091564556100581,13525639884424592131,1029933136302815236,5644335374715998690,16306164141945658964,12961275966661976644,18104747150233869583,1030122609846826164,15981812517139770288,5783954235083444227,13525465290347790772,3189621675903565899,4759823993673137083,14996494503206234882,12700426931418447107,5405460863098094559,13527438925524941755,64210083212737284,187]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w5,w0,w3,w27,w35,w94,w189],[w361,w5,w0,w3,w27,w35,w94],[w355,w5,w0,w3,w27,w35,w94],[w5,w340,w3,w14,w27,w94],[w69,w0,w3,w14,w27,w94],[w53,w5,w2,w3,w14,w27,w94],[w53,w5,w3,w14,w27,w297,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 350 [12962589788434292444,16848454070172367707,12878956029424618417,11326196459137383099,3335692738293407419,13815833111109017019,1085010860335673579,13023209104241650620,6060509966328612331,18424758396693165092,4901006087715533984,16983325206796745547,15983028635214606832,13524561175947988425,12881610627135327819,13525968550825446331,5455518018580837451,4952758149170118900,6769398129784790715,13524878522496168082,3151317630699043515,16985837246323145474,15873974888912858608,6826292356950539550,13460049617325399616,4396586621687039467,4614996507443069904,4822141390470373440,16094497173197831803,16695941273585953317,8866248991700627073,3445186162651069195,2190130741285258214,16729615110116158251,804749251339006642,13971642181884841003,10000610144035200928,2022622845004277022,16743870995144569055,15045973]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w53,w181,w5,w0,w3,w94],[w53,w5,w0,w3,w27,w94,w198],[w53,w119,w5,w0,w3,w27,w94],[w53,w5,w0,w3,w14,w27,w94,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 337 [13906522669759089544,6522583619127610955,16073595998570799630,17190223147478007234,13972048994053408903,6115956745490405042,1858228587224891824,16149979366972850660,14898715713115102224,11272577968595648793,13033420555646931451,21115780451056388,12747673972307919592,875351009655791232,577551102768076062,1295801922268242462,12817403135386453168,1635588087042966708,13924574469226077340,11246579175201184201,13914380959609854401,793723193454956041,2370584514366997790,12703330118588757774,795017786742059124,15854168392572385291,13525635396927795429,153656456768278612,4476618377144623788,16068925935104757680,13905743120530669778,16144924981959124153,629302216127167987,5405133998967995144,308400]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w53,w5,w0,w3,w14,w94,w187],[w390,w53,w5,w0,w3,w14,w94],[w53,w5,w68,w0,w3,w27,w94],[w53,w5,w340,w3,w27,w94],[w53,w69,w0,w3,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 349 [148058214214197333,1029917004209782930,15863774520720679024,990885398071395756,13042512503505247791,13844630415806782395,9009458443980554,16122327963230022578,1089321421573589763,3451076927359565308,64464249665347328,71969831213998821,8133624133721264123,16502567697450423266,63618716682706464,1130420822436986800,11422685929866191099,16508804603079642757,64488067725941184,18130385087842333403,21161564603284380,2184699488348933659,7715199432303296944,16721405568618185116,16347935737791047717,12833510444449341060,14537906205885475514,2309865779379221017,17996837235087974812,9277682143053611325,16509780493443131480,12690670533051737419,14038528256416996170,1242418860341042201,229]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w53,w5,w0,w3,w27,w94,w356],[w53,w5,w0,w3,w27,w357,w94],[w53,w5,w0,w3,w27,w94,w187],[w53,w5,w0,w3,w94,w187],[w390,w53,w5,w0,w3,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 399 [7712555367871811304,13525463935232027868,361699750373023819,5621824647799282704,1855764659433417474,11245941531098485148,13916045616806297872,868926103651028921,12703260432688761646,65311557692588036,11284927523156570344,5782651629911915329,13527478046626799696,1576295192475664900,13385014450190926236,702871349988622623,337928567758980272,2162594094762811467,16337689518280102120,12683468835319970560,13526574381681848331,13063624087285603883,16479201681168290996,11395248507967392544,11314366848321982027,1429043238296956404,18092050142530363323,5425436655864495099,4464490204330255536,375451475724911121,18136049841511075646,5935113808715165888,15878483941423136080,14031844532986040834,13903698431841144586,5854102154873078736,2370550322319842891,2513285647542960370,1019007726698882334,212204418482416]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w53,w293,w5,w0,w3,w27,w94],[w5,w403,w3,w14,w27,w94],[w272,w0,w3,w14,w27,w94],[w181,w5,w0,w3,w14,w27,w94,w198],[w181,w119,w5,w0,w3,w14,w27,w94],[w5,w3,w14,w342,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 375 [2453987172974387328,337852503065366048,2586653184931980606,18091028036410351630,1030129096946552862,16501440952957555170,12817808460620701217,12686559692127601124,12745945491176311567,5408307532922009527,16297131956069149502,2471106086646773747,1004803059356230367,10505456329685671086,8159952527056325404,1161349139749477963,9543144107226325225,5437816040153118852,795812269965702327,13183363187682232176,17906400430202245124,2317859207258783603,16069126651307364480,4504883517567514643,12916124739830018176,806413401382718980,3679325928062405387,8747845437824896782,9860059848383721487,12803829879397888247,1306055688872873985,4463928168595717115,3527180011214405777,13777014661255048,15194864768104206216,3528711176580988953,16094637908889706096,16734925085413977653,16095447142645229489,827267319537239778,124539]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w404,w0,w3,w14,w27,w94],[w5,w3,w234,w14,w27,w297,w94],[w5,w0,w3,w14,w27,w235,w94],[w5,w0,w319,w14,w27,w94],[w293,w5,w0,w3,w14,w27,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 205 [12876891182016965419,16657419926258985810,9111318876043689601,12456096690670044552,15123048234758953998,2512933684050455487,13311436239920811460,16752960420276056763,5619291337630093555,13509597373884600082,5652554362320391996,16734941736072435691,16750549801039203248,16942092582019362420,16191253861417214782,3345545461261135539,5552634108400320011,278970164124200433,3343051283241188855,6969071983135262183,807321017406056254,13117629331082043571,3317869481962664928,2164906556690313696]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w267,w5,w0,w3,w14,w27,w94],[w5,w344,w3,w14,w27,w94],[w405,w0,w3,w14,w27,w94],[w5,w0,w345,w14,w27,w94],[w5,w0,w3,w14,w27,w406,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 255 [3099474044294214323,467081025099646507,16934889528197397564,9502797553963403264,16358731078542866443,12890997469836164018,12478894781411230688,16189928269471034891,4504144727032586417,16695935304911942115,13972486061393919617,16347934972434119823,3133145429953957515,796621680837650510,9502790816201041470,2164927966385136926,3310677058701407206,16590840939499533186,15055169439566913713,7052838127469983876,12915114145002677054,12910618551096937266,4345520539052531896,2198848122727983030,5592603333142255869,13478855735896559281,12747451520731821800,3040]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := [[w5,w227,w3,w14,w27,w94],[w295,w0,w3,w14,w27,w94],[w5,w0,w3,w14,w27,w150,w94],[w5,w0,w3,w14,w150,w94],[w5,w0,w3,w296,w14,w94],[w119,w5,w3,w14,w27,w297,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 255 [11638391446706798203,16118160824813861071,8866284174829796130,16679938267995339531,3310196766751549285,7689900620063629278,3101693901403794270,12875988021422205707,16072231040216625840,8351084375884275923,2197124307933663070,13887678616851840448,6772215576893726205,13992116414830328580,13526767857170264028,9113242490054556600,13843288943759981248,5619291735827959290,13239373213174049826,15558531530123559883,8994496658995145588,3313451832486592558,16082628064373833759,10067809820678293779,826411624435618783,16353111273090085047,17329649322239656423,6772903534065150493,9092506229915508532,13348089173752475774,16123153047894545375,18162736027960144965,9111384439228592320,9502407464811656162,3094573160178585173,16480895616121991394,7801]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := [[w119,w5,w0,w3,w14,w27,w187],[w5,w3,w14,w27,w301,w94],[w302,w0,w3,w14,w27,w94],[w5,w0,w3,w14,w27,w303,w94],[w5,w0,w3,w27,w303,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 257 [1011971219746338023,6969051366390920375,16090855208421287742,6801526925458013474,13251593462469612511,18315559154736368496,279117889800434399,1012044243923579131,1033402251338477751,5412891234873851467,16695939704903596830,12733848463267194402,17789983456197324983,3110648459710657629,4247494675307113227,16653831478511448290,16480724147391161523,15581874298785578528,10018456568781386725,135809995675226805,2576655245323624927,16679964962036625531,15558657808398410939,12733002052612603508,1041427419036863364,6045152206576384120,2603676844166276421,3335898976631383822,510780600]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := [[w407,w5,w0,w3,w27,w94],[w5,w0,w245,w14,w27,w94],[w192,w5,w0,w3,w14,w27,w94],[w5,w408,w3,w14,w27,w94],[w409,w0,w3,w14,w27,w94],[w5,w0,w410,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 221 [2194346270321020904,5421896228552523339,16577270243017352990,3328637171446050483,16581949529732952799,17200338460831727089,17650415170116039896,3317882170142429245,12937587406436163767,13131479133171474232,15009669298610666343,4465372841658725332,828670059997290449,12817066641523400888,16590710383214284338,2162819313632624117,17344383469756862525,17722472675521846573,15005426627024809773,13238244117472916239,4470735547176531938,4470749938916402662,801160371392073487,12819016325361715998,4470700363457901038,16190973606277553899,16480026660110397107,79093939]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_62 : List (List Nat) := [[w5,w0,w3,w14,w366,w27,w94],[w5,w0,w3,w366,w27,w94],[w5,w0,w3,w411,w27,w94],[w5,w229,w3,w14,w27,w94],[w305,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_62 : LevelN true stop_T 8 stop_d_8_62 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 230 [4085656626984268774,3667259076251923339,13899843368785759051,13123009357531216739,13821824316100305076,13741560945479770047,280550152977298655,13105673604023181131,13261776315369620196,6787459323993490144,5430888017410858571,13825980297779656222,4463881641897616575,16365628832527726816,9360237093009964673,16479207864697506622,2164910377819955377,12647197763237789307,12197400748370473439,6771135324621058783,8866316059810888612,17451007458077533671,2743781797746671405,6770848368403068390,1020922020028623796,8043642133087464203,3451761013936746690,132595280]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_63 : List (List Nat) := [[w5,w0,w3,w14,w268,w27,w94],[w293,w5,w3,w14,w27,w297,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_63 : LevelN true stop_T 8 stop_d_8_63 := levelStep_fast (nl := 548) (nx := stop_x_7) (decHints stop_P 83 [2196471419858256351,12694249529013351648,5034944054658304770,16696801167853755900,270351250593959431,2159263884802240572,16966423103455838000,26599191477122263,794889625138688735,8410339844294181040,30]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ stop_d_8_7))) ++ (((stop_d_8_8 ++ stop_d_8_9) ++ (stop_d_8_10 ++ stop_d_8_11)) ++ ((stop_d_8_12 ++ stop_d_8_13) ++ (stop_d_8_14 ++ stop_d_8_15)))) ++ ((((stop_d_8_16 ++ stop_d_8_17) ++ (stop_d_8_18 ++ stop_d_8_19)) ++ ((stop_d_8_20 ++ stop_d_8_21) ++ (stop_d_8_22 ++ stop_d_8_23))) ++ (((stop_d_8_24 ++ stop_d_8_25) ++ (stop_d_8_26 ++ stop_d_8_27)) ++ ((stop_d_8_28 ++ stop_d_8_29) ++ (stop_d_8_30 ++ stop_d_8_31))))) ++ (((((stop_d_8_32 ++ stop_d_8_33) ++ (stop_d_8_34 ++ stop_d_8_35)) ++ ((stop_d_8_36 ++ stop_d_8_37) ++ (stop_d_8_38 ++ stop_d_8_39))) ++ (((stop_d_8_40 ++ stop_d_8_41) ++ (stop_d_8_42 ++ stop_d_8_43)) ++ ((stop_d_8_44 ++ stop_d_8_45) ++ (stop_d_8_46 ++ stop_d_8_47)))) ++ ((((stop_d_8_48 ++ stop_d_8_49) ++ (stop_d_8_50 ++ stop_d_8_51)) ++ ((stop_d_8_52 ++ stop_d_8_53) ++ (stop_d_8_54 ++ stop_d_8_55))) ++ (((stop_d_8_56 ++ stop_d_8_57) ++ (stop_d_8_58 ++ stop_d_8_59)) ++ ((stop_d_8_60 ++ stop_d_8_61) ++ (stop_d_8_62 ++ stop_d_8_63))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 stop_l_8_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_8 stop_l_8_9) (LevelN_append stop_l_8_10 stop_l_8_11)) (LevelN_append (LevelN_append stop_l_8_12 stop_l_8_13) (LevelN_append stop_l_8_14 stop_l_8_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_16 stop_l_8_17) (LevelN_append stop_l_8_18 stop_l_8_19)) (LevelN_append (LevelN_append stop_l_8_20 stop_l_8_21) (LevelN_append stop_l_8_22 stop_l_8_23))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_24 stop_l_8_25) (LevelN_append stop_l_8_26 stop_l_8_27)) (LevelN_append (LevelN_append stop_l_8_28 stop_l_8_29) (LevelN_append stop_l_8_30 stop_l_8_31))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_32 stop_l_8_33) (LevelN_append stop_l_8_34 stop_l_8_35)) (LevelN_append (LevelN_append stop_l_8_36 stop_l_8_37) (LevelN_append stop_l_8_38 stop_l_8_39))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_40 stop_l_8_41) (LevelN_append stop_l_8_42 stop_l_8_43)) (LevelN_append (LevelN_append stop_l_8_44 stop_l_8_45) (LevelN_append stop_l_8_46 stop_l_8_47)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_48 stop_l_8_49) (LevelN_append stop_l_8_50 stop_l_8_51)) (LevelN_append (LevelN_append stop_l_8_52 stop_l_8_53) (LevelN_append stop_l_8_54 stop_l_8_55))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_56 stop_l_8_57) (LevelN_append stop_l_8_58 stop_l_8_59)) (LevelN_append (LevelN_append stop_l_8_60 stop_l_8_61) (LevelN_append stop_l_8_62 stop_l_8_63))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 304 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w22,w5,w0,w3,w14,w27,w94],[w5,w0,w2,w3,w14,w27,w94],[w5,w2,w3,w14,w27,w94],[w277,w5,w0,w3,w14,w27,w94],[w277,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 304) (nx := stop_x_8) (decHints stop_P 370 [4389635506915982396,17566357327585295437,4333523542895115443,4326617885200632590,3106986784899380167,3326791106874761022,3331790660008207030,13632641324282995650,16085489742498696691,15208079480699878704,14007920315894002658,8897752952567218867,4263654902345707068,17489932246045133707,17489932228267576309,7113638703985822580,4358142193532898187,3665715122749078395,4358212564108429244,15546064963393846139,1043576991862020020,6866717827345023455,13022087334935521202,4286154759612365671,10321108361942382190,3110595620073822460,3120197727286930299,13262585957279345643,1020992264758015154,12876851015475473163,8150938918175881138,1021186878327229995,1021069298311020143,6981342544347062965,4358212564106902332,6036995808291341023,13819214352495623291,4280174450372231107,1043531514174923702,4818705552989977387,14136227152344363707,804749582054161195,8897771988793900155,14391168804740849468,4358212564117892595,2189590528686802870,6486142952690]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w15,w5,w0,w3,w14,w27,w94],[w5,w0,w3,w14,w26,w27,w94],[w5,w3,w14,w93,w27,w94],[w16,w5,w0,w3,w14,w27,w94],[w16,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 304) (nx := stop_x_8) (decHints stop_P 444 [10358133039055186824,9572659952944626718,16738488405495560269,3126890890691248304,16336010687820249166,9960619923823340018,16077439582030914878,4267707359020024160,3841154351725671347,17489932249865333587,3137754651643579366,5704701193436760891,10055211899767260152,10055186361988902699,4565385462326801195,13309202019180737997,3845048614186633399,5587818747125807166,16407508699679812491,6483048162431918769,2157480084400997253,13308339997335325666,18433173416375269552,224616077392607384,3904042429648439631,4590564824710576719,7124446547409251838,18197233656656400267,18201579135187057531,3312837315122559375,10806498553858416469,8644774280446313855,13149164207607005663,17754388059099193527,13236839903568352285,15182991960256528610,13020672550324056756,3101588347480320850,1021180155474160395,2237773970661355631,3136826980703582345,17357634986300203704,12948068014419225479,6370043431223273635,2250552935855623198,6886553264936489465,9608523852417807288,8905853648213147523,2246049310871354155,17666255804732245241,4746560158344927021,16798150761265672383,13544702183919026049,11495144720548208472,9812771304575933949,17951164023695183519,2202816922311062929,17661702632594003960,15201544]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w331,w5,w0,w3,w14,w27,w94],[w24,w5,w0,w3,w14,w27,w94],[w5,w0,w3,w14,w27,w43,w94],[w5,w3,w14,w27,w297,w94],[w46,w5,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 304) (nx := stop_x_8) (decHints stop_P 431 [17488013954179969512,5586974313803384874,16728952862885075021,16089987647637761012,8880079115001955730,16094497173197831198,12953450010067838561,14390065395183104967,16752092948366346163,17907409636378709953,5704736138999425082,13020963036225135807,9565281347337245886,5451077355904650059,5407484272538679326,11488167127495953163,5415284650332447412,4260654530601626398,2442271385417998907,17560010894155653707,1029982134355041037,1005344210434502879,5464261304779492123,5415330007280115486,3137754546506609483,12878246216403040437,13054681375368067251,3110622800041523384,13309028801640340981,17704246326239900344,5413972556940964422,8902275658198760587,4268087665077986098,10082305355975199563,5412856925152033613,3106979666211682443,12734129754902579982,12953109974669111480,4331947476022440626,15182991960256651999,16336437299745043124,3101588348555963264,1021038318474177291,13785252563390620338,13020046221559394530,12877114536218505908,2418167103672607412,13459555820478544699,5738469049114567252,13059096738805380031,5709213833020896180,13068445422681281727,5469373203009888084,5458739]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w46,w0,w3,w14,w27,w94],[w379,w5,w0,w3,w14,w27,w94],[w380,w5,w0,w3,w14,w27,w94],[w5,w0,w3,w14,w27,w94,w162],[w5,w3,w14,w27,w94,w121]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 304) (nx := stop_x_8) (decHints stop_P 395 [16103473817526066987,4896172347699147186,12889082359835479851,8205371062373642932,12733507791940619763,17506884025143652530,8511233206990552954,5457005891607977803,18352976776391040498,5423459092192513884,5711689468477764671,1809867134579983359,10511182856092507979,8932487299163823604,2183006798394548043,2157982767407882123,5425688885521501113,16135072876776344909,18271630677701344450,5475301790659111197,13020105193451096910,2577158171023040356,4488697217734221564,13237143304735540198,4344632435061498823,16479216152560302971,12818566041848987233,3114154147939791328,15182991960256494622,9287182381049885364,12877111722274147115,16335521406021449906,3102429472801827634,879598360316852011,7052837563071234783,826194424827179959,13218259207403813643,7113638703984479024,4263654902345730955,17489932230207441803,13310591829902330759,6776557392894834162,16644444293506468747,16408780445506134194,16950998923524419765,13740681271567310603,16080374527062750416,1012046442905925281,3317828211624898744,67570971891573215,3733253426950118967,69525380120681995,12245485921130709239,2160513595107937803,16099817860271149034,148943330]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w317,w5,w0,w3,w14,w27,w94],[w317,w0,w3,w14,w27,w94],[w292,w5,w0,w3,w14,w27,w94],[w5,w0,w79,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 304) (nx := stop_x_8) (decHints stop_P 313 [1012037841521937163,814391817463860028,9273724034058226509,1012044243850616587,6981336851528343733,1020910775125282347,3522574731992687287,4278616135935659563,16191257001038374459,16191486551299406707,13236273598123687507,16347835798469343456,805700952524054709,17798497310884296510,12817080840932428544,6776608684803562999,13466571625956322171,8871541214255690215,8929366258903514091,13238347029507078072,13741010070277699508,8871595378356826599,16859917844268661790,820320311149720355,13237143304735540766,4358143565389231047,16648466478520876155,1036022191803557733,13969888700334349810,6872687328720107044,13969989220097013344,7124469897467010550,9167568773691966972,13462067477553919803,13970006279689564336,3314288629549837813,12118616444095821381,821531096434421238,17729277182589719263,2161368014009343005,16986484857366375324,16072869727923126751,2098097785616006849,813164404914967007,2159207091690494199,125]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w5,w0,w3,w349,w14,w27,w94],[w5,w0,w3,w14,w27,w35,w94],[w5,w0,w3,w27,w35,w94],[w53,w5,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 304) (nx := stop_x_8) (decHints stop_P 410 [279091995310183394,6045156611313904520,12747471871914356213,10393736453918154631,9287140353169995240,9768183039015573739,13745512805655767117,9236617359259597599,17806825897053815992,17632918450366631197,6774503549843688428,9176261217595236943,6189685304176110068,17675208761144216959,6102537882452750397,16073696683390787371,16072489321615806995,17711863450266285075,1092702502368799517,10807604326553219722,5420918571422328191,14000488573110817503,5628923125895871987,16347832104780690043,11599072109185998326,18355000048799584075,1102714499679341984,17907640886449122554,17861803350404480956,18077976162534919709,17635989810521157611,12750217760405974557,17470291844790164976,5713837529077458235,4548060904526050653,6760711357642980853,17483240106620334559,14568566591598840736,17460207206400913995,2159443994485939501,16865782284287953724,3439890202981375474,16107956061768244208,16752536085231171569,2157982784444823729,13972627979347552463,9572486283356421619,1045029626729130219,5963880614900567847,17739107572459771292,16095341560374290520,17090587336037937553,17359145225469763061,2643868241221965101,17503835847665853618,9236742300355300909,11249180366425670840,10214090227065223617,12931257455211704,17438746220618969320,11488136]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w53,w5,w0,w3,w27,w94],[w181,w5,w0,w3,w14,w27,w94],[w5,w0,w3,w234,w14,w27,w94],[w5,w0,w3,w14,w27,w94,w198]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 304) (nx := stop_x_8) (decHints stop_P 341 [3311700658348895736,17475658562255321200,18144724687923999549,207033653804011483,12695454038756265769,17725374258811811156,3395765954777422621,4104981441206690992,212993827166629362,212462888197337135,5453909700558932766,10024533178070074079,17306755788915487711,16954711254259928651,5425688884749749579,12731927595044633103,16093646614038884532,6103702605434015858,9162606568515972597,2157827518894932518,5441615949255991819,9286417805765304094,9821026461108010932,16104893018878893899,16659350307475861778,9419318469226860161,16082760948494045919,13200773848349144131,16107037104527602144,17719470174651580946,2164937133141662253,2199121024121367430,1359874363921314791,9087692884094422661,16604966126652273384,17866029890754580339,3120443907932888632,11308792109920382475,8894058667738603112,69525382376722296,4470747253932351243,12733031526902467563,17933860952696213694,9228683778299829789,16086307498448421048,9308363051762759442,232]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w389,w5,w0,w3,w14,w27,w94],[w119,w5,w0,w3,w14,w27,w94],[w5,w0,w3,w14,w381,w27,w94],[w5,w0,w3,w14,w27,w94,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 304) (nx := stop_x_8) (decHints stop_P 382 [17488014551448859112,16758226230287311149,15337165454690874305,4506716605052898692,16576492709415228127,17429843732411191155,7199037418672179485,8074805087521606430,16766371415948570639,4890781064293966006,4358942239057480573,4357086872902531958,13208341752865244127,18379998732712206526,16722478895360049709,3311132981022037232,17521005826750054167,8311707565958309181,16102610050060066315,17738040629154151026,8680554270378355245,17003356270301122382,9804668376920851887,3615810744811522827,16083795119708469003,16090106987218818162,5427451029928326227,16096541712165418846,16090089395035710529,5428313047062328354,13741803970351904318,8206883246801466580,2512810150481408183,3311474260201829558,1012026445567773570,13020153589391641419,17429898192596975204,8932487298674897672,13177728999619758923,12819016327370858088,8876044269229138100,67570809223708919,17347655616360936631,13340470288509176680,13029112530628293840,17438746022772731124,813937869185015688,13262550600041815854,13204003574442503664,480]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := [[w390,w5,w0,w3,w14,w27,w94],[w293,w5,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 304) (nx := stop_x_8) (decHints stop_P 210 [12817450508403547659,1012037841531842034,814391817463860028,9276609152569510733,860801048311171851,813756299596396574,2177209975908328974,5442914561469336373,5431874096556555787,5425431236971019787,17502311829490413583,13177731229281110794,8170619939072995508,8519810157896234891,16085863340855975803,9130851933751046755,12745389317660270456,3311080204195471588,6080949339329918295,815398611096015327,3310801163731236471,2369095047114438392,17358926264456345099,2158544627786546461,825492451745116142,16191765260266836703,46256]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := (((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ stop_d_9_3)) ++ ((stop_d_9_4 ++ stop_d_9_5) ++ (stop_d_9_6 ++ (stop_d_9_7 ++ stop_d_9_8))))
set_option maxRecDepth 16384 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 stop_l_9_3)) (LevelN_append (LevelN_append stop_l_9_4 stop_l_9_5) (LevelN_append stop_l_9_6 (LevelN_append stop_l_9_7 stop_l_9_8))))
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 38 = stop_d_9.length := by decide +kernel
def stop_d_10 : List (List Nat) := [[w5,w0,w3,w14,w27,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 38) (nx := stop_x_9) (decHints stop_P 63 [18261821566503680831,4568041244173656605,18342957864070378751,10337446211815882742,8039239750075358714,10732132746379753456,17843022005668282207,8040606075163402164,11488204688122140414,2663245659530978513,17554796012273138751,9210973322210721668,3]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17872799070725603566
def wit : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [10]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 17) (p2 := 19) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130708__k13

theorem PEqualNP.Outside.V_meta_130708__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17872799070725603566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17872799070725603566 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130708__k13.upper, PEqualNP.Outside.V_meta_130708__k13.lower⟩
