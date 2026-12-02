import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130520__k13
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
def w1 : Nat := 12731870419501494448
def w2 : Nat := 16927600444109941482
def w3 : Nat := 17361641481138401520
def w4 : Nat := 17216961135462248174
def w5 : Nat := 4919131752989213764
def w6 : Nat := 13889313184910721216
def w7 : Nat := 3472328296227680304
def w8 : Nat := 14757395258967641292
def w9 : Nat := 17506321826814554866
def w10 : Nat := 723401728380766730
def w11 : Nat := 18085043209519168250
def w12 : Nat := 18229723555195321596
def w13 : Nat := 868082074056920076
def w14 : Nat := 11719107999768421026
def w15 : Nat := 11574427654092267680
def w16 : Nat := 14719114078010526788
def w17 : Nat := 17348130476094714048
def w18 : Nat := 18422818335611355050
def w19 : Nat := 1102272828147502924
def w20 : Nat := 3684563667122271010
def w21 : Nat := 18374966859414961920
def w22 : Nat := 66429108131463404
def w23 : Nat := 17339123139398922400
def w24 : Nat := 18216212550151634124
def w25 : Nat := 18420566501437407138
def w26 : Nat := 66992066674950382
def w27 : Nat := 18413248040372076424
def w28 : Nat := 28710885717835878
def w29 : Nat := 18403677745132797798
def w30 : Nat := 7378697629483820646
def w31 : Nat := 3674993371882992384
def w32 : Nat := 9838263505978427528
def w33 : Nat := 18420003542893920160
def w34 : Nat := 1080880403494997760
def w35 : Nat := 1084258154755919628
def w36 : Nat := 3688504376926679856
def w37 : Nat := 18384537154654240546
def w38 : Nat := 18394107449893519172
def w39 : Nat := 18397485201154441040
def w40 : Nat := 17637491167447020740
def w41 : Nat := 14766965554206919918
def w42 : Nat := 5714029216392826700
def w43 : Nat := 12944105790396085154
def w44 : Nat := 5497853135693827148
def w45 : Nat := 18432388630850633676
def w46 : Nat := 47851476196393130
def w47 : Nat := 18389040823002136370
def w48 : Nat := 18430136796676685764
def w49 : Nat := 14178673876263027908
def w50 : Nat := 10137194492570012846
def w51 : Nat := 10127624197330734220
def w52 : Nat := 14738254668489084040
def w53 : Nat := 57421771435671756
def w54 : Nat := 1083695196212432650
def w55 : Nat := 13901135314323947754
def w56 : Nat := 18182435037542415444
def w57 : Nat := 14954993707731570570
def w58 : Nat := 17349256393181688004
def w59 : Nat := 18429010879589711808
def w60 : Nat := 4340410370284600380
def w61 : Nat := 67555025218437360
def w62 : Nat := 70932776479359228
def w63 : Nat := 17555862178641408930
def w64 : Nat := 14754017507706719424
def w65 : Nat := 1092702532908224298
def w66 : Nat := 17339686097942409378
def w67 : Nat := 886096747448503372
def w68 : Nat := 18225219886847425772
def w69 : Nat := 3720593013905437602
def w70 : Nat := 14974134298210127822
def w71 : Nat := 3508357643010846896
def w72 : Nat := 904111420840086668
def w73 : Nat := 18388477864458649392
def w74 : Nat := 18227471721021373684
def w75 : Nat := 913681716079365294
def w76 : Nat := 14748950880815336622
def w77 : Nat := 18172301783759649840
def w78 : Nat := 13522827173100698538
def w79 : Nat := 18162168529976884236
def w80 : Nat := 18351885559131995822
def w81 : Nat := 189717029155111586
def w82 : Nat := 17294086455919964160
def w83 : Nat := 9847833801217706154
def w84 : Nat := 3732415143318664140
def w85 : Nat := 3512861311358742720
def w86 : Nat := 219553831959921420
def w87 : Nat := 6153699838856156518
def w88 : Nat := 1093828449995198254
def w89 : Nat := 17357700771333992674
def w90 : Nat := 1097769159799607100
def w91 : Nat := 12659248767391674286
def w92 : Nat := 11574990612635754658
def w93 : Nat := 18442521884633399280
def w94 : Nat := 17330115802703130752
def w95 : Nat := 1083132237668945672
def w96 : Nat := 8391460049216894068
def w97 : Nat := 13310591802206107832
def w98 : Nat := 8594125124872206148
def w99 : Nat := 13513256877861419912
def w100 : Nat := 17908837185407744136
def w101 : Nat := 8606510212828919664
def w102 : Nat := 9869789184413698296
def w103 : Nat := 10342674360942759816
def w104 : Nat := 3327647950551526958
def w105 : Nat := 16348879061405328098
def w106 : Nat := 2516987647930278638
def w107 : Nat := 18226345803934399728
def w108 : Nat := 3526372316402430192
def w109 : Nat := 14699973487531969536
def w110 : Nat := 17159539364026576418
def w111 : Nat := 922126094231669964
def w112 : Nat := 1075813776603614958
def w113 : Nat := 17213020425657839328
def w114 : Nat := 17153909778591706638
def w115 : Nat := 16208139425533583598
def w116 : Nat := 5787213827046133840
def w117 : Nat := 2459565876494606882
def w118 : Nat := 17447774138291909154
def w119 : Nat := 15983518966682279376
def w120 : Nat := 2518113565017252594
def w121 : Nat := 3396328892856938274
def w122 : Nat := 17651002172490708212
def w123 : Nat := 17601461820663854148
def w124 : Nat := 13524516048731159472
def w125 : Nat := 4968672104816067828
def w126 : Nat := 5711777382218878788
def w127 : Nat := 17072280789786094828
def w128 : Nat := 18441395967546425324
def w129 : Nat := 18396359284067467084
def w130 : Nat := 3684000708578784032
def w131 : Nat := 17050888365133589664
def w132 : Nat := 6866968313454157644
def w133 : Nat := 11595820078744772844
def w134 : Nat := 12943542831852598176
def w135 : Nat := 14973571339666640844
def w136 : Nat := 14468034567615334600
def w137 : Nat := 3617008641903833650
def w138 : Nat := 70369817935872250
def w139 : Nat := 18431262713763659720
def w140 : Nat := 14073963587174450
def w141 : Nat := 3673304496252531450
def w142 : Nat := 18070969245931993800
def w143 : Nat := 18028747355170470450
def w144 : Nat := 14482108531202509050
def w145 : Nat := 14771469222554815742
def w146 : Nat := 14902075604643794638
def w147 : Nat := 18432951589394120654
def w148 : Nat := 57984729979158734
def w149 : Nat := 18377781652132396810
def w150 : Nat := 3675556330426479362
def w151 : Nat := 14846905667382070794
def w152 : Nat := 17709549861013353924
def w153 : Nat := 778571665642490574
def w154 : Nat := 4254277713131092746
def w155 : Nat := 15914838024376868060
def w156 : Nat := 18436892299198529500
def w157 : Nat := 61925439783567580
def w158 : Nat := 18414373957459050380
def w159 : Nat := 3679497040230888208
def w160 : Nat := 15875430926332779600
def w161 : Nat := 12649678472152395660
def w162 : Nat := 5826620925090222300
def w163 : Nat := 8309268101867795280
def w164 : Nat := 17207390840222969548
def w165 : Nat := 4957412933946328268
def w166 : Nat := 16915778314696714944
def w167 : Nat := 6123863036051346684
def w168 : Nat := 12541590431802895884
def w169 : Nat := 13416428008381659696
def w170 : Nat := 12249977906276641280
def w171 : Nat := 4551519824092217130
def w172 : Nat := 18206079296368868520
def w173 : Nat := 18378344610675883788
def w174 : Nat := 14770906264011328764
def w175 : Nat := 14703351238792891404
def w176 : Nat := 13890439101997695172
def w177 : Nat := 3511172435728281786
def w178 : Nat := 17316604797659443280
def w179 : Nat := 17364456273855836410
def w180 : Nat := 13891565019084669128
def w181 : Nat := 3472891254771167282
def w182 : Nat := 18220716218499529948
def w183 : Nat := 15982393049595305420
def w184 : Nat := 9857404096456984780
def w185 : Nat := 15402545749803718080
def w186 : Nat := 6124988953138320640
def w187 : Nat := 12176793295623334140
def w188 : Nat := 6704836252929907980
def w189 : Nat := 8444378152304670000
def w190 : Nat := 4543075445939912460
def w191 : Nat := 17564306556793713600
def w192 : Nat := 14970193588405718976
def w193 : Nat := 17197820544983690922
def w194 : Nat := 2497847057451721386
def w195 : Nat := 3529750067663352060
def w196 : Nat := 48977393283367086
def w197 : Nat := 12587190073825341102
def w198 : Nat := 18423944252698329006
def w199 : Nat := 45599642022445218
def w200 : Nat := 12288259087233755784
def w201 : Nat := 18441958926089912302
def w202 : Nat := 17357137812790505696
def w203 : Nat := 1084821113299406606
def w204 : Nat := 17362204439681888498
def w205 : Nat := 17352634144442609872
def w206 : Nat := 9570295239278626
def w207 : Nat := 6144129543616877892
def w208 : Nat := 18445899635894321148
def w209 : Nat := 13511005043687472
def w210 : Nat := 12144141700101089416
def w211 : Nat := 18369900232523579118
def w212 : Nat := 153687682371944994
def w213 : Nat := 6072070850050544708
def w214 : Nat := 12605204747216924398
def w215 : Nat := 11683078652985254434
def w216 : Nat := 12316969972951591662
def w217 : Nat := 12259548201515919906
def w218 : Nat := 17365019232399323388
def w219 : Nat := 17307597460963651632
def w220 : Nat := 18062524867779689130
def w221 : Nat := 768438411859724970
def w222 : Nat := 12658122850304700330
def w223 : Nat := 11577242446809702570
def w224 : Nat := 13892690936171643084
def w225 : Nat := 18446462603027742720
def w226 : Nat := 1085090450698601476
def w227 : Nat := 18374873400926579200
def w228 : Nat := 18442516387075259120
def w229 : Nat := 18446650250148948650
def w230 : Nat := 18446612720724707464
def w231 : Nat := 18446537661876225092
def w232 : Nat := 187647121205930
def w233 : Nat := 18082228416801733360
def w234 : Nat := 14757320200119158920
def w235 : Nat := 17361652519204354810
def w236 : Nat := 14757245141270676548
def w237 : Nat := 18446687779573189836
def w238 : Nat := 225176545447116
def w239 : Nat := 18084767257870336000
def w240 : Nat := 275951648832250
def w241 : Nat := 6148820867675914240
def w242 : Nat := 3689292520605548544
def w243 : Nat := 6148895926524396612
def w244 : Nat := 12297791853048793224
def w245 : Nat := 17578658688232845552
def w246 : Nat := 13889366167627297008
def w247 : Nat := 6147507294877799760
def w248 : Nat := 18446727516610621680
def w249 : Nat := 1085086035472220160
def w250 : Nat := 18446686903399861248
def w251 : Nat := 18446725016934084266
def w252 : Nat := 18446744073456906480
def w253 : Nat := 18446744073709547760
def w254 : Nat := 18422799643913678506
def w255 : Nat := 18446687775278288076
def w256 : Nat := 18446725308991860394
def w257 : Nat := 18446742978492887040
def w258 : Nat := 18446743708631759530
def w259 : Nat := 71776995502918860
def w260 : Nat := 225180840345792
def w261 : Nat := 281470681805040
def w262 : Nat := 12297904441321516782
def w263 : Nat := 56298431262768
def w264 : Nat := 281474976706800
def w265 : Nat := 18374910784321933056
def w266 : Nat := 18766143754256
def w267 : Nat := 243942689201372
def w268 : Nat := 14757395259826618560
def w269 : Nat := 17216961134316941038
def w270 : Nat := 57421771637001420
def w271 : Nat := 6148839632388034576
def w272 : Nat := 18446744073692839680
def w273 : Nat := 18446463479201074380
def w274 : Nat := 18446518897164103728
def w275 : Nat := 18446686903383149568
def w276 : Nat := 18446744069414584320
def w277 : Nat := 18446744073709486080
def w278 : Nat := 18446668941846625194
def w279 : Nat := 18446744072563112874
def w280 : Nat := 18446744072277895850
def w281 : Nat := 18446744069414636748
def w282 : Nat := 4294954188
def w283 : Nat := 4294901760
def w284 : Nat := 18374910784321932288
def w285 : Nat := 18446687779320545472
def w286 : Nat := 56294136361008
def w287 : Nat := 12297904441321515754
def w288 : Nat := 71776995251257548
def w289 : Nat := 4294914096
def w290 : Nat := 18374966859163299840
def w291 : Nat := 3689348814691381296
def w292 : Nat := 18446725307565797102
def w293 : Nat := 71776995251260620
def w294 : Nat := 6148914691236515920
def w295 : Nat := 3689348814741909552
def w296 : Nat := 4294963440
def w297 : Nat := 18374910784338643968
def w298 : Nat := 18446744073692826624
def w299 : Nat := 18446462603022172160
def w300 : Nat := 18398855214112230400
def w301 : Nat := 18422762114495007948
def w302 : Nat := 225180840348876
def w303 : Nat := 18446687779556477952
def w304 : Nat := 18446742978476175360
def w305 : Nat := 18446725308991860650
def w306 : Nat := 18374948167717285376
def w307 : Nat := 262705969688234
def w308 : Nat := 6148914691152302160
def w309 : Nat := 18446556426588344400
def w310 : Nat := 17361641481391042800
def w311 : Nat := 18374910784321929216
def w312 : Nat := 71833289387618544
def w313 : Nat := 18374966859414958080
def w314 : Nat := 18422818335611353770
def w315 : Nat := 18446743197519511296
def w316 : Nat := 18446687779573186752
def w317 : Nat := 14757395258765525184
def w318 : Nat := 18398892305449811712
def w319 : Nat := 18446742978476179200
def w320 : Nat := 225176545444032
def w321 : Nat := 93824992235600
def w322 : Nat := 18446725308997431022
def w323 : Nat := 18446744072277913326
def w324 : Nat := 4294962926
def w325 : Nat := 71777141280145646
def w326 : Nat := 18446518896911462448
def w327 : Nat := 281474724065520
def w328 : Nat := 224304650308608
def w329 : Nat := 12297904442753150702
def w330 : Nat := 14757395259826621644
def w331 : Nat := 17197820545268903594
def w332 : Nat := 14757395255531719884
def w333 : Nat := 243941257567452
def w334 : Nat := 1248923236651307024
def w335 : Nat := 16711680
def w336 : Nat := 71776119077928960
def w337 : Nat := 1229782939392610320
def w338 : Nat := 18446744069414646000
def w339 : Nat := 18446650250143378090
def w340 : Nat := 4919150517701334100
def w341 : Nat := 14699973488387607552
def w342 : Nat := 14699973488404319232
def w343 : Nat := 14757395255531716800
def w344 : Nat := 17216961134316940010
def w345 : Nat := 18446744073418763946
def w346 : Nat := 18446725016939654826
def w347 : Nat := 4294962858
def w348 : Nat := 71777214293606640
def w349 : Nat := 17197820545274474154
def w350 : Nat := 4294953984
def w351 : Nat := 12297829383904685738
def w352 : Nat := 6148914690945729536
def w353 : Nat := 18446744072837188608
def w354 : Nat := 3746770586126266608
def w355 : Nat := 4294949802
def w356 : Nat := 281470681791402
def w357 : Nat := 13522827174247119786
def w358 : Nat := 4294914816
def w359 : Nat := 18446518678120772352
def w360 : Nat := 6148839559373590784
def w361 : Nat := 12297829383904672682
def w362 : Nat := 6148914690090078464
def w363 : Nat := 18446744070270235392
def w364 : Nat := 3689517697150995660
def w365 : Nat := 13527668614856699630
def w366 : Nat := 18446744070273617100
def w367 : Nat := 859032780
def w368 : Nat := 12297829382759378670
def w369 : Nat := 18446744073709538508
def w370 : Nat := 17365863657329651964
def w371 : Nat := 18446742978492890880
def w372 : Nat := 12297829383904685806
def w373 : Nat := 18422818335527467690
def w374 : Nat := 12297829382473051886
def w375 : Nat := 52428
def w376 : Nat := 14757395258967638208
def w377 : Nat := 18446744073709538304
def w378 : Nat := 18446744073703976618
def w379 : Nat := 6148914691230942208
def w380 : Nat := 71833289386635504
def w381 : Nat := 23944429790298112
def w382 : Nat := 18446462598732840960
def w383 : Nat := 18446687775278235648
def w384 : Nat := 47888859591746218
def w385 : Nat := 18446687779556478720
def w386 : Nat := 281470681804458
def w387 : Nat := 17363048856022282480
def w388 : Nat := 18398836157347908608
def w389 : Nat := 17363048873202151668
def w390 : Nat := 17363049977008419056
def w391 : Nat := 18446481659797635072
def w392 : Nat := 18422537230007336960
def w393 : Nat := 18446727516357980400
def w394 : Nat := 17361658038237327600
def w395 : Nat := 18446740762037121264
def w396 : Nat := 17723336826295808240
def w397 : Nat := 12297848075596774314
def w398 : Nat := 18446518892869189632
def w399 : Nat := 6148839632303820816
def w400 : Nat := 6148839630956396544
def w401 : Nat := 71777214277877760
def w402 : Nat := 12297679264776069666
def w403 : Nat := 6148914689804878916
def w404 : Nat := 71776995251257536
def w405 : Nat := 4294951104
def w406 : Nat := 18446744073709547246
def w407 : Nat := 17365863665919586558
def w408 : Nat := 18446519773084791024
def w409 : Nat := 15987178197214944476
def w410 : Nat := 9838338564826909900
def w411 : Nat := 1431638032
def w412 : Nat := 12297904441153085664
def w413 : Nat := 14757394382844841728
def w414 : Nat := 3746769709953921072
def w415 : Nat := 17197820837041467118
def w416 : Nat := 18374966859431669760
def w417 : Nat := 3689348818177830960
def w418 : Nat := 3746769709952938032
def w419 : Nat := 18446462603011031040
def w420 : Nat := 18446650250143379370
def w421 : Nat := 14757170958595525836
def w422 : Nat := 18446743708637330090
def w423 : Nat := 18422818335616924330
def w424 : Nat := 14757451553104002300
def w425 : Nat := 14757395259573977280
def w426 : Nat := 14699973488387608320
def w427 : Nat := 17216961135748574958
def w428 : Nat := 3689348817925189680
def w429 : Nat := 14757226376558558268
def w430 : Nat := 280375465144320
def w431 : Nat := 93823560601680
def w432 : Nat := 18427584718518873770
def w433 : Nat := 18446744072850558156
def w434 : Nat := 71776849222369450
def w435 : Nat := 18446744073709547178
def w436 : Nat := 17435106450076987632
def w437 : Nat := 71777149870080240
def w438 : Nat := 6148895634466620416
def w439 : Nat := 18446744073709529770
def w440 : Nat := 6148914691236512768
def w441 : Nat := 18389266008137518080
def w442 : Nat := 14771750482783227084
def w443 : Nat := 18374967954379960560
def w444 : Nat := 14699974363705298124
def w445 : Nat := 14771749606609898496
def w446 : Nat := 17365863605790044400
def w447 : Nat := 18446744069414646012
def w448 : Nat := 14771750701624246512
def w449 : Nat := 18389322302022021168
def w450 : Nat := 18446744073709534122
def w451 : Nat := 17651279232241103088
def w452 : Nat := 18446744073709499136
def w453 : Nat := 6148914691236499712
def w454 : Nat := 3674993375322256128
def w455 : Nat := 18229710309516177648
def w456 : Nat := 18446744072850505728
def w457 : Nat := 18446687776137268428
def w458 : Nat := 14757170082422194176
def w459 : Nat := 264913582878960
def w460 : Nat := 72001295623376076
def w461 : Nat := 281470681795788
def w462 : Nat := 3435973836
def w463 : Nat := 14757394382794312704
def w464 : Nat := 17216961135457791658
def w465 : Nat := 3689292520605600972
def w466 : Nat := 18374911660495260876
def w467 : Nat := 12297848074170710954
def w468 : Nat := 18374966859414948864
def w469 : Nat := 18446744069414597376
def w470 : Nat := 18446687998363877616
def w471 : Nat := 18422799935971454702
def w472 : Nat := 23925373025976320
def w473 : Nat := 23925665083752516
def w474 : Nat := 281470681743360
def w475 : Nat := 281470681795584
def w476 : Nat := 61680
def w477 : Nat := 17361641477096141040
def w478 : Nat := 56079387931392
def w479 : Nat := 18446740762037124348
def w480 : Nat := 56079371219712
def w481 : Nat := 18446462603027795148
def w482 : Nat := 18446518897147392768
def w483 : Nat := 12297904149263740586
def w484 : Nat := 18446744069414636544
def w485 : Nat := 224300372118528
def w486 : Nat := 72000419450047488
def w487 : Nat := 18422743568820648874
def w488 : Nat := 18446744073692787456
def w489 : Nat := 72001514665722096
def w490 : Nat := 18422724877122972330
def w491 : Nat := 13527593556008217258
def w492 : Nat := 18422818335326138026
def w493 : Nat := 18446742978492877824
def w494 : Nat := 18446742977633897472
def w495 : Nat := 18446743707492006826
def w496 : Nat := 13527612247705893802
def w497 : Nat := 18422812838053214890
def w498 : Nat := 18432385332315749580
def w499 : Nat := 57434965575208140
def w500 : Nat := 3689348814738567168
def w501 : Nat := 18446744073692835840
def w502 : Nat := 17197820562163560110
def w503 : Nat := 18446687779573189632
def w504 : Nat := 3689348595900694272
def w505 : Nat := 4294967040
def w506 : Nat := 14771750482581897408
def w507 : Nat := 18374966859431673600
def w508 : Nat := 18446742978240245760
def w509 : Nat := 3439316172
def w510 : Nat := 14771750482580914368
def w511 : Nat := 18446744072837188812
def w512 : Nat := 14699973487532755980
def w513 : Nat := 18446462603011034880
def w514 : Nat := 18432388630800301260
def w515 : Nat := 4923916900608787540
def w516 : Nat := 3689348813882929200
def w517 : Nat := 18374910784271600640
def w518 : Nat := 18446687779522661580
def w519 : Nat := 4244425932
def w520 : Nat := 225176747560140
def w521 : Nat := 18446744069616749772
def w522 : Nat := 14757170082422197260
def w523 : Nat := 17216886076613766830
def w524 : Nat := 12297922840961415850
def w525 : Nat := 14757451334060670156
def w526 : Nat := 18422724877122973610
def w527 : Nat := 18374686483949817600
def w528 : Nat := 18432332555757604812
def w529 : Nat := 57646071807787212
def w530 : Nat := 18446650250148966126
def w531 : Nat := 18422593451123684130
def w532 : Nat := 1248904471955963904
def w533 : Nat := 3746713415867891712
def w534 : Nat := 18446744069431296000
def w535 : Nat := 71777214294589440
def w536 : Nat := 18432107379212156928
def w537 : Nat := 281251638476748
def w538 : Nat := 18432388630598185152
def w539 : Nat := 12302614457078229674
def w540 : Nat := 264965122486524
def w541 : Nat := 4043108604
def w542 : Nat := 4278255360
def w543 : Nat := 18446463479201071308
def w544 : Nat := 12297829674530810606
def w545 : Nat := 18446744069414584524
def w546 : Nat := 18427509951728167594
def w547 : Nat := 18389305796714557488
def w548 : Nat := 18432332555757604044
def w549 : Nat := 18446744073692774400
def w550 : Nat := 4923841768745926656
def w551 : Nat := 14771525306237779968
def w552 : Nat := 281470681756416
def w553 : Nat := 4244435184
def w554 : Nat := 3435921408
def w555 : Nat := 3689573991236825328
def w556 : Nat := 18446462602168762368
def w557 : Nat := 57646071807790284
def w558 : Nat := 18442505391958978800
def w559 : Nat := 14757395258954271744
def w560 : Nat := 14757395258967588864
def w561 : Nat := 71777214294589644
def w562 : Nat := 56075093029632
def w563 : Nat := 3689348595698578176
def w564 : Nat := 3689348814738567936
def w565 : Nat := 18374967735588290508
def w566 : Nat := 876173328588
def w567 : Nat := 17361641532678009084
def w568 : Nat := 18374742559042843392
def w569 : Nat := 18374686483949813760
def w570 : Nat := 280375465148160
def w571 : Nat := 4092850416
def w572 : Nat := 12297829382759361194
def w573 : Nat := 14757451552901886192
def w574 : Nat := 18374966858559310848
def w575 : Nat := 72057589756382412
def w576 : Nat := 18374967953775971532
def w577 : Nat := 17365863670214357244
def w578 : Nat := 18446727516560093424
def w579 : Nat := 18446650249003641514
def w580 : Nat := 18446727516408508656
def w581 : Nat := 18446742975056917248
def w582 : Nat := 71776122500533452
def w583 : Nat := 18446744072850555072
def w584 : Nat := 14757382013288497344
def w585 : Nat := 18446744070273577008
def w586 : Nat := 3689345503322124336
def w587 : Nat := 18374950366740541440
def w588 : Nat := 14771750688941657340
def w589 : Nat := 14699973539071577100
def w590 : Nat := 3689292520807661568
def w591 : Nat := 14757170082472722432
def w592 : Nat := 72057589758750960
def w593 : Nat := 18446744069414649600
def w594 : Nat := 14771750701826362620
def w595 : Nat := 18446462602775101440
def w596 : Nat := 18446744069428006092
def w597 : Nat := 18446744073706196172
def w598 : Nat := 18446744073708564720
def w599 : Nat := 72056494543077120
def w600 : Nat := 18446744072850557952
def w601 : Nat := 18446744070273577728
def w602 : Nat := 4043305200
def w603 : Nat := 14757395258970983628
def w604 : Nat := 14757395258954271948
def w605 : Nat := 18446518897164104448
def w606 : Nat := 18446687779569847500
def w607 : Nat := 225176558816460
def w608 : Nat := 18446687778717551820
def w609 : Nat := 225179967999180
def w610 : Nat := 57421771439014092
def w611 : Nat := 18446743854666219468
def w612 : Nat := 14355223815585792
def w613 : Nat := 18446744073706209228
def w614 : Nat := 4291624908
def w615 : Nat := 57420895262343168
def w616 : Nat := 18389041707765399552
def w617 : Nat := 18446744069427953868
def w618 : Nat := 13369548
def w619 : Nat := 18432387754677305088
def w620 : Nat := 18389322083230547712
def w621 : Nat := 18446744070273564672
def w622 : Nat := 858980352
def w623 : Nat := 71777214291247308
def w624 : Nat := 18374966859428331468
def w625 : Nat := 18446462599591821312
def w626 : Nat := 18446744073709551360
def w627 : Nat := 12297922840961417130
def w628 : Nat := 14757451334060670924
def w629 : Nat := 14757170958595522764
def w630 : Nat := 281470681808640
def w631 : Nat := 12297829383899119530
def w632 : Nat := 14757395259823292364
def w633 : Nat := 14757395255545037004
def w634 : Nat := 18446462603027808000
def w635 : Nat := 18446462598749552640
def w636 : Nat := 3689348814741897216

def s0_T : Nat := 1880844493789993498
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,8,16]
def s0_QM : List Nat := [1,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 31 3 5 32 1057 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[w0,w1],[w2,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w4,w3],[w5,w0,w3],[w0,w6,w3],[w7,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 16782920098433788136
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64,128]
def s1_QM : List Nat := [1,2,4,16]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 4485090715960753726
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[1,0,3,2]]
def s2_d_1 : List (List Nat) := [[w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w8,w4,w3],[w10,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [801]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 434041037028460038
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4]
def s3_QM : List Nat := [1,8,16,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 63 2 6 64 65 4095 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w11,w12],[w10,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w3,w12],[w10,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12306]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 7957419012188434030
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32,64]
def s4_QM : List Nat := [1,16,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[1,0,2,3]]
def s4_d_1 : List (List Nat) := [[w14,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w15,w0,w8],[w10,w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12801]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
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
def s5_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 247138800590783342
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_5 : SliceProp true s6_R s6_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],true),(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(3689348814741910323,3,[0,3,2],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_5
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(1,0,1)]),(2,[(1,0,2)]),(3,[(1,0,2)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(0,1,2),(1,3,0)]),(2,[(2,0,2)]),(3,[(2,0,2)]),(4,[(2,1,2)]),(3,[(1,1,2)]),(2,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,0,1)]),(4,[(0,1,2)]),(4,[(0,0,2)]),(3,[(1,0,2),(1,1,2)]),(4,[(2,0,2)]),(3,[(2,1,2)]),(4,[(2,1,2),(3,3,0)]),(4,[(2,0,2),(3,3,1)]),(2,[(2,0,2),(1,3,1)]),(3,[(2,0,2),(2,1,2)]),(2,[(2,0,1),(1,3,2)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32,64,256,512]
def s6_QM : List Nat := [1,16,128,1024,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 29 29 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,4,3,5,7,8,12,13,14,15,19,20,9,11],[22,17,16,30,23,24,10,6,18,29,31,32,55,80,126,21],[33,36,41,44,52,60,61,62,63,74,107,108,35,37,39,42],[43,46,47,48,51,59,78,87,127,131,38,40,45,53,54,57],[64,65,66,69,79,92,97,105,109,132,142,160,180,199,200,203],[204,207,208,209,210,34,49,50,56,58,70,71,72,81,88,89],[90,96,104,106,111,116,117,118,120,123,124,128,129,133,221,222],[249,67,68,73,75,76,77,82,86,91,93,94,95,98,99,101],[102,103,110,112,114,115,119,122,125,130,145,175,201,202,206,337],[368,83,84,85,100,121,134,140,141,154,156,158,159,161,162,163],[165,170,171,172,173,174,179,181,182,184,189,190,191,197,198,205],[213,218,223,224,229,231,232,233,238,241,242,243,247,252,264,275],[297,430,432,433,27,26,28,113,136,137,139,143,144,148,149,151],[152,153,157,168,169,176,178,185,186,187,188,192,193,194,196,211],[216,217,219,220,225,226,227,230,234,235,236,237,239,240,244,245],[248,250,251,253,254,255,256,261,286,321,323,324,325,330,331,332],[336,342,358,364,369,370,374,391,394,395,396]]
def s6_d_2 : List (List Nat) := [[w16,w17,w18],[w19,w20,w21],[w22,w20,w23],[w8,w24,w25],[w24,w25]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [75]) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 5 = s6_d_2.length := rfl
def s6_d_3_0 : List (List Nat) := [[w26,w8,w3,w27],[w28,w8,w3,w21],[w8,w3,w21,w29],[w30,w3,w12,w21],[w26,w31,w32,w3],[w26,w8,w3,w33],[w26,w34,w15,w8],[w26,w35,w0,w8],[w26,w36,w0,w3],[w1,w8,w21,w37],[w8,w3,w37,w38],[w8,w3,w37,w39],[w8,w23,w21,w37],[w0,w8,w17,w37],[w0,w3,w24,w37],[w0,w8,w40,w21],[w1,w8,w41,w21],[w42,w0,w8,w21],[w22,w8,w3,w18],[w43,w8,w3,w21],[w20,w44,w3,w21],[w0,w12,w33,w45],[w46,w8,w3,w47],[w8,w3,w18,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_0 : LevelN true s6_T 3 s6_d_3_0 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 4 [79833931]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_1 : List (List Nat) := [[w0,w49,w24,w21],[w0,w40,w24,w21],[w50,w8,w3,w21],[w51,w41,w3,w21],[w52,w41,w3,w21],[w8,w41,w23,w21],[w16,w3,w18,w45],[w46,w8,w17,w18],[w46,w35,w8,w18],[w46,w53,w20,w3],[w46,w53,w54,w8],[w55,w8,w3,w18],[w8,w3,w56,w18],[w46,w8,w57,w3],[w19,w0,w8,w21],[w0,w8,w58,w21],[w8,w12,w18,w59],[w54,w8,w18,w59],[w60,w8,w21,w18],[w53,w61,w12,w18],[w62,w8,w23,w18],[w8,w23,w63,w21],[w7,w8,w63,w21],[w3,w63,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_1 : LevelN true s6_T 3 s6_d_3_1 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 7 [84087338167116]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_2 : List (List Nat) := [[w53,w3,w63,w21],[w53,w8,w17,w18],[w20,w23,w21,w45],[w64,w3,w18,w45],[w19,w8,w21,w18],[w8,w58,w21,w18],[w65,w8,w21,w18],[w8,w66,w21,w45],[w8,w66,w21,w18],[w8,w66,w21],[w53,w20,w23,w21],[w67,w20,w3,w21],[w20,w23,w68,w21],[w67,w20,w23,w21],[w69,w8,w3,w21],[w8,w70,w23,w21],[w22,w8,w23,w18],[w54,w8,w18,w48],[w0,w41,w17,w21],[w0,w16,w17,w21],[w71,w8,w41,w21],[w72,w41,w3,w21],[w46,w41,w3,w73],[w46,w41,w17,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_2 : LevelN true s6_T 3 s6_d_3_2 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 13 [13454803914049424299,326070238079]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_3 : List (List Nat) := [[w46,w74,w21,w45],[w46,w53,w74,w21],[w46,w16,w3,w73],[w46,w16,w17,w21],[w46,w60,w8,w21],[w75,w3,w21,w45],[w53,w75,w3,w21],[w46,w53,w35,w8],[w46,w53,w36,w3],[w76,w8,w3,w21],[w0,w3,w77,w45],[w62,w78,w8,w3],[w8,w79,w80,w21],[w81,w8,w79,w21],[w7,w8,w21,w25],[w8,w3,w25,w45],[w31,w8,w3,w25],[w8,w82,w25],[w8,w23,w21,w25],[w14,w8,w24,w21],[w14,w24,w21],[w83,w8,w3,w73],[w84,w0,w8,w17],[w35,w84,w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_3 : LevelN true s6_T 3 s6_d_3_3 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 26 [13234096605022341964,6677444804188883636,6677513389494348715,19275]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3_4 : List (List Nat) := [[w85,w84,w0,w8],[w86,w84,w0,w8],[w87,w8,w3,w21],[w88,w0,w8,w21],[w0,w8,w89,w21],[w90,w0,w8,w21],[w91,w8,w17,w21],[w92,w8,w17,w21],[w35,w8,w25,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3_4 : LevelN true s6_T 3 s6_d_3_4 := levelStep_fast (nl := 5) (nx := s6_x_2) (decHints s6_P 4 [794380516239]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
def s6_d_3 : List (List Nat) := ((s6_d_3_0 ++ s6_d_3_1) ++ (s6_d_3_2 ++ (s6_d_3_3 ++ s6_d_3_4)))
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := (LevelN_append (LevelN_append s6_l_3_0 s6_l_3_1) (LevelN_append s6_l_3_2 (LevelN_append s6_l_3_3 s6_l_3_4)))
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 105 = s6_d_3.length := by decide +kernel
def s6_d_4_0 : List (List Nat) := [[w8,w4,w3,w21,w27],[w8,w3,w21,w27,w18],[w0,w8,w3,w27,w93],[w34,w0,w8,w3,w27],[w0,w8,w94,w21,w27],[w95,w0,w8,w21,w27],[w30,w8,w3,w21],[w32,w4,w3,w12,w21],[w31,w32,w4,w3,w21],[w26,w32,w8,w3,w21],[w20,w32,w8,w3,w21],[w96,w0,w8,w3,w21],[w0,w97,w8,w3,w21],[w98,w0,w8,w3,w21],[w32,w0,w8,w17,w21],[w35,w32,w0,w8,w21],[w0,w99,w8,w3,w21],[w0,w8,w3,w100,w21],[w32,w0,w3,w24,w21],[w101,w0,w8,w3,w21],[w102,w0,w8,w3,w21],[w103,w0,w8,w3,w21],[w8,w4,w3,w21,w33],[w15,w8,w4,w12,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_0 : LevelN true s6_T 4 s6_d_4_0 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 46 [4260652048318196501,14198877637420663734,63434034293096528,13411530663176311841,1308]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_1 : List (List Nat) := [[w26,w15,w8,w3,w21],[w34,w15,w8,w4,w21],[w46,w26,w8,w3,w21],[w104,w0,w8,w3,w21],[w0,w6,w4,w12,w21],[w0,w8,w105,w3,w21],[w106,w0,w8,w3,w21],[w0,w8,w4,w107,w21],[w108,w0,w8,w4,w21],[w0,w109,w4,w3,w45],[w26,w0,w8,w3,w45],[w0,w8,w4,w17,w21],[w35,w0,w8,w4,w21],[w0,w8,w110,w3,w21],[w26,w31,w0,w8,w3],[w26,w0,w8,w3,w93],[w26,w34,w0,w8,w3],[w0,w4,w3,w24,w21],[w111,w0,w4,w3,w21],[w112,w0,w8,w3,w21],[w0,w64,w4,w3,w21],[w36,w0,w4,w3,w21],[w0,w8,w113,w3,w21],[w0,w8,w114,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_1 : LevelN true s6_T 4 s6_d_4_1 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 30 [13857581624479308319,14635875054426090662,80801169586]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_2 : List (List Nat) := [[w0,w8,w115,w3,w21],[w5,w8,w3,w21,w37],[w116,w8,w3,w21,w37],[w8,w3,w21,w37,w18],[w0,w8,w3,w37,w45],[w31,w0,w8,w3,w37],[w0,w8,w82,w3,w37],[w61,w0,w8,w3,w37],[w117,w1,w8,w21],[w117,w8,w3,w21,w38],[w117,w5,w3,w12,w21],[w117,w8,w3,w21,w39],[w117,w8,w23,w21],[w117,w0,w8,w107,w21],[w117,w108,w0,w8,w21],[w117,w0,w8,w17,w21],[w35,w117,w0,w8,w21],[w53,w117,w31,w0,w3],[w0,w8,w3,w118,w21],[w117,w0,w3,w24,w21],[w111,w117,w0,w3,w21],[w0,w8,w119,w3,w21],[w120,w0,w8,w3,w21],[w121,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_2 : LevelN true s6_T 4 s6_d_4_2 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 46 [346913515039350736,8893480138635557646,8867870205092541397,12831235651948230599,205678655688992]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_3 : List (List Nat) := [[w46,w8,w122,w21],[w0,w8,w122,w21,w45],[w31,w0,w8,w122,w21],[w46,w1,w8,w21],[w0,w1,w8,w21,w45],[w31,w0,w1,w8,w21],[w46,w8,w3,w21,w38],[w5,w8,w41,w3,w21],[w5,w0,w8,w17,w21],[w35,w5,w0,w8,w21],[w0,w8,w3,w123,w21],[w5,w0,w3,w24,w21],[w0,w124,w8,w3,w21],[w36,w5,w0,w3,w21],[w125,w0,w8,w3,w21],[w126,w0,w8,w3,w21],[w8,w127,w3,w21,w18],[w0,w127,w3,w21,w45],[w53,w0,w127,w3,w21],[w0,w8,w3,w21,w128],[w22,w0,w8,w3,w21],[w0,w8,w3,w21,w129],[w44,w8,w3,w21,w18],[w44,w0,w3,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_3 : LevelN true s6_T 4 s6_d_4_3 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 50 [9301816762038520849,1080888861490572056,1446230602350930113,17929182498246393104,8369]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_4 : List (List Nat) := [[w34,w44,w0,w8,w21],[w8,w3,w21,w33,w18],[w0,w8,w12,w21,w33],[w0,w8,w3,w33,w45],[w31,w0,w8,w3,w33],[w130,w0,w8,w3,w21],[w15,w8,w12,w21,w18],[w20,w15,w8,w3,w21],[w15,w0,w12,w21,w45],[w53,w15,w0,w12,w21],[w0,w8,w131,w3,w21],[w132,w0,w8,w3,w21],[w133,w0,w8,w3,w21],[w0,w134,w8,w3,w21],[w15,w0,w8,w135,w21],[w46,w136,w8,w3,w21],[w46,w137,w8,w3,w21],[w46,w138,w8,w3,w21],[w0,w8,w3,w21,w139],[w0,w8,w3,w21,w47],[w140,w0,w8,w3,w21],[w141,w0,w8,w3,w21],[w0,w8,w3,w142,w21],[w0,w8,w3,w143,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_4 : LevelN true s6_T 4 s6_d_4_4 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 44 [3153080148395013229,10178892858854076459,1243065114595144180,153158247121539437]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_5 : List (List Nat) := [[w0,w144,w8,w3,w21],[w0,w8,w145,w3,w21],[w8,w146,w3,w21,w18],[w0,w109,w146,w3,w21],[w31,w0,w146,w3,w21],[w0,w8,w3,w21,w147],[w148,w0,w8,w3,w21],[w49,w8,w3,w21,w18],[w0,w8,w3,w21,w48],[w31,w0,w49,w3,w21],[w0,w49,w8,w82,w21],[w8,w3,w21,w149,w18],[w7,w0,w8,w21,w149],[w0,w109,w8,w3,w149],[w53,w0,w8,w3,w149],[w150,w0,w8,w3,w21],[w10,w7,w8,w21,w18],[w0,w8,w151,w3,w21],[w0,w8,w3,w152,w21],[w153,w0,w8,w3,w21],[w154,w0,w8,w3,w21],[w10,w0,w8,w24,w21],[w10,w0,w24,w21],[w46,w8,w155,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_5 : LevelN true s6_T 4 s6_d_4_5 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 48 [11275255352678992640,6558949765298528267,1234182080119717995,6571020902358716235,4938571]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_6 : List (List Nat) := [[w0,w155,w3,w21,w45],[w53,w0,w155,w3,w21],[w0,w8,w3,w21,w156],[w157,w0,w8,w3,w21],[w0,w8,w3,w21,w158],[w46,w51,w8,w3,w21],[w51,w0,w3,w21,w45],[w46,w8,w3,w21,w39],[w0,w109,w8,w3,w39],[w53,w0,w8,w3,w39],[w159,w0,w8,w3,w21],[w116,w8,w41,w3,w21],[w0,w8,w160,w3,w21],[w0,w161,w8,w3,w21],[w162,w0,w8,w3,w21],[w163,w0,w8,w3,w21],[w0,w164,w3,w12,w21],[w13,w0,w164,w3,w21],[w165,w0,w3,w12,w21],[w0,w8,w166,w3,w21],[w167,w0,w8,w3,w21],[w0,w168,w8,w3,w21],[w0,w169,w8,w3,w21],[w170,w0,w8,w3,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_6 : LevelN true s6_T 4 s6_d_4_6 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 28 [1234498609184063507,1009954214406721554,2049]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_7 : List (List Nat) := [[w8,w41,w3,w21,w18],[w16,w8,w3,w21,w18],[w46,w8,w3,w18,w45],[w46,w53,w8,w3,w18],[w46,w52,w8,w3,w21],[w46,w20,w8,w3,w21],[w46,w8,w3,w18,w93],[w46,w61,w8,w3,w18],[w46,w8,w23,w21],[w46,w54,w8,w21],[w46,w6,w8,w3,w18],[w46,w8,w3,w12,w18],[w46,w13,w8,w3,w18],[w46,w7,w8,w3,w18],[w0,w8,w3,w18,w59],[w171,w0,w8,w3,w21],[w62,w0,w8,w3,w18],[w0,w8,w3,w172,w21],[w0,w8,w3,w63,w21],[w0,w8,w57,w3,w21],[w0,w52,w3,w21,w45],[w20,w0,w3,w21,w45],[w0,w8,w23,w21,w45],[w54,w0,w8,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_7 : LevelN true s6_T 4 s6_d_4_7 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 76 [12514713261774672911,4680327206517066433,9493059153722916912,14247624579622351127,1154908416859197693,1661653307025211393,522213318777352449]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_8 : List (List Nat) := [[w0,w8,w17,w21,w18],[w35,w0,w8,w21,w18],[w53,w20,w0,w3,w21],[w53,w0,w8,w23,w21],[w53,w54,w0,w8,w21],[w8,w3,w21,w18,w59],[w8,w3,w18,w59],[w171,w8,w3,w21,w18],[w6,w8,w12,w21,w18],[w54,w6,w8,w21,w18],[w3,w12,w21,w18,w45],[w53,w3,w12,w21,w18],[w61,w8,w12,w21,w18],[w8,w23,w12,w21,w18],[w62,w8,w3,w21,w18],[w62,w8,w3,w18],[w8,w3,w172,w21,w18],[w8,w3,w21,w173,w18],[w8,w3,w63,w21,w18],[w8,w3,w63,w21],[w13,w7,w8,w21,w18],[w13,w3,w21,w18,w45],[w53,w13,w3,w21,w18],[w13,w8,w23,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_8 : LevelN true s6_T 4 s6_d_4_8 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 76 [14101277017094468268,13182583556598537069,17417688064247140353,1367459515654233073,3969786663491859123,18032294124207538544,10660071997091343539,66457454689035251]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_9 : List (List Nat) := [[w8,w3,w21,w73,w18],[w8,w57,w3,w21,w18],[w7,w8,w21,w18,w93],[w54,w7,w8,w21,w18],[w53,w8,w3,w18,w45],[w52,w3,w21,w18,w45],[w20,w3,w21,w18,w45],[w8,w3,w18,w45,w93],[w8,w23,w21,w18,w45],[w54,w8,w21,w18,w45],[w8,w17,w21,w18,w45],[w8,w17,w21,w18],[w35,w8,w21,w18,w45],[w35,w8,w21,w18],[w53,w52,w3,w21,w18],[w53,w20,w3,w21,w18],[w53,w61,w8,w3,w18],[w53,w8,w23,w21,w18],[w53,w54,w8,w21,w18],[w20,w52,w8,w3,w21],[w20,w8,w23,w3,w21],[w20,w8,w23,w21],[w64,w8,w3,w21,w18],[w36,w8,w3,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_9 : LevelN true s6_T 4 s6_d_4_9 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 77 [3547658043366897176,7570317216462967024,15500083439750287919,12431728336945919595,14543240708857947999,14806728570542280971,8970819795913478364,14284530777951842107,434]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_10 : List (List Nat) := [[w8,w23,w21,w18,w93],[w8,w174,w3,w21,w18],[w175,w8,w3,w21,w18],[w61,w54,w8,w21,w18],[w8,w3,w68,w21,w18],[w67,w8,w3,w21,w18],[w54,w8,w23,w21],[w8,w23,w68,w21,w18],[w67,w8,w23,w21,w18],[w8,w23,w21,w33,w18],[w8,w70,w3,w21,w18],[w176,w8,w3,w21,w18],[w54,w8,w70,w21,w18],[w54,w176,w8,w21,w18],[w54,w8,w21,w149,w18],[w0,w6,w41,w3,w21],[w7,w0,w41,w3,w21],[w0,w41,w3,w21,w45],[w53,w0,w41,w3,w21],[w7,w0,w16,w3,w21],[w0,w16,w3,w21,w45],[w0,w55,w8,w3,w21],[w0,w8,w3,w56,w21],[w75,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_10 : LevelN true s6_T 4 s6_d_4_10 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 66 [8177746816355350387,3415548626299056943,8526157151359726260,8795375711567157051,30133244584636495,5832270303510921551,17064176]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_11 : List (List Nat) := [[w177,w0,w8,w3,w21],[w46,w0,w8,w3,w73],[w46,w0,w8,w17,w21],[w46,w35,w0,w8,w21],[w16,w8,w41,w3,w21],[w8,w41,w178,w3,w21],[w46,w6,w41,w3,w21],[w46,w7,w41,w3,w21],[w46,w41,w3,w21,w45],[w46,w53,w41,w3,w21],[w46,w16,w8,w74,w21],[w46,w8,w74,w21],[w46,w71,w16,w8,w21],[w46,w71,w8,w21],[w46,w6,w16,w3,w21],[w46,w7,w16,w3,w21],[w46,w16,w3,w21,w45],[w46,w53,w16,w3,w21],[w46,w6,w8,w179,w21],[w46,w180,w8,w3,w21],[w46,w181,w8,w3,w21],[w46,w61,w8,w179,w21],[w46,w8,w3,w182,w21],[w46,w72,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_11 : LevelN true s6_T 4 s6_d_4_11 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 58 [53106836576866592,12729688893379902223,9059044070990761734,13479162699895295897,5741410366022772406,12942508271426630388,2423043]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_12 : List (List Nat) := [[w46,w13,w8,w178,w21],[w46,w8,w178,w21,w93],[w46,w55,w8,w3,w21],[w46,w8,w3,w21,w59],[w46,w6,w8,w12,w21],[w46,w8,w3,w56,w21],[w46,w3,w12,w21,w45],[w46,w53,w3,w12,w21],[w46,w61,w8,w12,w21],[w46,w62,w8,w3,w21],[w46,w75,w8,w3,w21],[w75,w8,w3,w21],[w46,w8,w3,w21,w173],[w46,w13,w7,w8,w21],[w46,w13,w3,w21,w45],[w46,w53,w13,w3,w21],[w46,w177,w8,w3,w21],[w46,w8,w3,w21,w73],[w46,w8,w3,w73],[w46,w7,w8,w21,w93],[w46,w53,w8,w3,w45],[w46,w8,w17,w21,w45],[w46,w8,w17,w21],[w46,w35,w8,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_12 : LevelN true s6_T 4 s6_d_4_12 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 56 [1135180219036691888,3429791807868711830,9813251295292694472,1253394117774947324,8284758065144771464,219055788]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_13 : List (List Nat) := [[w46,w35,w8,w21],[w46,w53,w8,w3,w93],[w46,w64,w8,w3,w21],[w46,w36,w8,w3,w21],[w46,w8,w174,w3,w21],[w46,w175,w8,w3,w21],[w0,w183,w3,w12,w21],[w13,w0,w183,w3,w21],[w184,w0,w3,w12,w21],[w0,w8,w185,w3,w21],[w186,w0,w8,w3,w59],[w187,w0,w8,w3,w21],[w62,w186,w0,w8,w3],[w188,w0,w8,w3,w21],[w189,w0,w8,w3,w21],[w0,w8,w12,w21,w59],[w60,w0,w8,w21],[w0,w6,w12,w21,w45],[w190,w0,w8,w3,w21],[w78,w6,w8,w3,w21],[w83,w6,w8,w3,w21],[w0,w8,w3,w191,w21],[w0,w8,w192,w21],[w0,w6,w8,w135,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_13 : LevelN true s6_T 4 s6_d_4_13 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 37 [4399903552112671897,105292613737763064,1999862319661406223,282154123282]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_14 : List (List Nat) := [[w8,w193,w3,w12,w21],[w194,w8,w3,w12,w21],[w195,w0,w8,w3,w21],[w53,w0,w3,w12,w45],[w62,w0,w8,w3,w45],[w61,w0,w12,w21,w45],[w0,w17,w12,w21,w45],[w0,w8,w3,w77,w21],[w53,w0,w3,w77,w21],[w53,w61,w0,w12,w21],[w78,w8,w3,w12,w21],[w83,w8,w3,w12,w21],[w62,w31,w0,w8,w3],[w0,w8,w79,w21],[w196,w8,w3,w21],[w197,w8,w3,w21,w45],[w31,w197,w8,w3,w21],[w8,w3,w21,w25],[w7,w14,w8,w21],[w14,w8,w3,w21,w45],[w31,w14,w8,w3,w21],[w14,w8,w82,w21],[w8,w3,w21,w173,w198],[w199,w8,w3,w21,w173]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_14 : LevelN true s6_T 4 s6_d_4_14 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 80 [17623414490229936882,10341663663360811922,1498310723454539004,18066105217830942492,12356544771480582082,636268737275017807,3434904267464569979,13238999040033797052,10149394216007]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_15 : List (List Nat) := [[w7,w0,w8,w21,w173],[w0,w3,w191,w21,w45],[w13,w0,w17,w21,w45],[w13,w78,w8,w3,w21],[w13,w83,w8,w3,w21],[w13,w0,w8,w24,w21],[w13,w0,w24,w21],[w0,w8,w3,w73,w45],[w31,w0,w8,w3,w73],[w7,w8,w193,w3,w21],[w194,w7,w8,w3,w21],[w7,w0,w109,w3,w45],[w7,w78,w8,w3,w21],[w7,w83,w8,w3,w21],[w84,w0,w8,w3,w45],[w84,w0,w8,w3],[w0,w109,w8,w17,w45],[w35,w0,w109,w8,w45],[w200,w8,w3,w21,w201],[w200,w0,w8,w17,w21],[w35,w200,w0,w8,w21],[w0,w8,w17,w21,w201],[w35,w0,w8,w21,w201],[w0,w8,w202,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_15 : LevelN true s6_T 4 s6_d_4_15 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 37 [3255823017624431530,16871229624438273202,18315924522005188353,18293392863201677298,17830067971]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_16 : List (List Nat) := [[w203,w0,w8,w21,w45],[w0,w8,w204,w21,w45],[w0,w8,w205,w21,w45],[w206,w207,w8,w3,w21],[w206,w0,w8,w17,w21],[w206,w35,w0,w8,w21],[w207,w0,w8,w17,w21],[w35,w207,w0,w8,w21],[w53,w0,w8,w17,w21],[w53,w35,w0,w8,w21],[w53,w0,w8,w17,w45],[w53,w35,w0,w8,w45],[w0,w64,w3,w21,w45],[w36,w0,w3,w21,w45],[w0,w174,w3,w21,w45],[w0,w175,w3,w21,w45],[w0,w8,w17,w21,w208],[w35,w0,w8,w17,w21],[w0,w17,w24,w21,w45],[w35,w0,w8,w21,w45],[w0,w8,w17,w21,w45],[w209,w35,w0,w8,w21],[w91,w8,w3,w21,w45],[w92,w8,w3,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_16 : LevelN true s6_T 4 s6_d_4_16 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 37 [5554048090794770980,2307024727066791999,17591546828208135759,21971590836448740]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_d_4_17 : List (List Nat) := [[w35,w91,w8,w21,w45],[w35,w92,w8,w21,w45],[w53,w36,w0,w3,w21],[w53,w0,w174,w3,w21],[w210,w0,w3,w24,w21],[w0,w3,w24,w211,w21],[w212,w0,w3,w24,w21],[w213,w0,w3,w24,w21],[w111,w0,w214,w3,w21],[w111,w215,w0,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4_17 : LevelN true s6_T 4 s6_d_4_17 := levelStep_fast (nl := 105) (nx := s6_x_3) (decHints s6_P 17 [5417002574057245677,2356705717583393483]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_d_4 : List (List Nat) := ((((s6_d_4_0 ++ s6_d_4_1) ++ (s6_d_4_2 ++ s6_d_4_3)) ++ ((s6_d_4_4 ++ s6_d_4_5) ++ (s6_d_4_6 ++ (s6_d_4_7 ++ s6_d_4_8)))) ++ (((s6_d_4_9 ++ s6_d_4_10) ++ (s6_d_4_11 ++ s6_d_4_12)) ++ ((s6_d_4_13 ++ s6_d_4_14) ++ (s6_d_4_15 ++ (s6_d_4_16 ++ s6_d_4_17)))))
set_option maxRecDepth 16384 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s6_l_4_0 s6_l_4_1) (LevelN_append s6_l_4_2 s6_l_4_3)) (LevelN_append (LevelN_append s6_l_4_4 s6_l_4_5) (LevelN_append s6_l_4_6 (LevelN_append s6_l_4_7 s6_l_4_8)))) (LevelN_append (LevelN_append (LevelN_append s6_l_4_9 s6_l_4_10) (LevelN_append s6_l_4_11 s6_l_4_12)) (LevelN_append (LevelN_append s6_l_4_13 s6_l_4_14) (LevelN_append s6_l_4_15 (LevelN_append s6_l_4_16 s6_l_4_17)))))
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 418 = s6_d_4.length := by decide +kernel
def s6_d_5_0 : List (List Nat) := [[w0,w8,w3,w21,w27],[w32,w8,w4,w3,w21],[w32,w8,w3,w21,w18],[w32,w0,w8,w3,w12,w21],[w7,w32,w0,w8,w3,w21],[w32,w0,w8,w3,w21,w45],[w31,w32,w0,w8,w3,w21],[w32,w0,w8,w82,w3,w21],[w32,w0,w8,w3,w21,w93],[w61,w32,w0,w8,w3,w21],[w34,w32,w0,w8,w3,w21],[w15,w8,w4,w3,w21],[w46,w8,w4,w3,w21],[w0,w6,w8,w4,w3,w21],[w0,w8,w4,w3,w12,w21],[w13,w0,w8,w4,w3,w21],[w7,w0,w8,w4,w3,w21],[w0,w109,w8,w4,w3,w21],[w0,w8,w4,w3,w21,w45],[w53,w0,w8,w4,w3,w21],[w31,w0,w8,w4,w3,w21],[w26,w0,w8,w3,w21],[w0,w8,w4,w82,w3,w21],[w0,w8,w4,w3,w21,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_0 : LevelN true s6_T 5 s6_d_5_0 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 255 [5827685074367873259,4774479850959475477,13596399229871344159,76509711325466126,77635486059529735,93804269400028192,490983412976290909,289350934592492578,342819084111573133,707347737511477761,14636963857454308366,1729400720991781647,14127741389120475929,76579070408722886,90858147924762143,15869771447649618645,1661564796137312272,1153420954321293568,2292633769162584078,4567773452926063119,1297880154651066615,4557300046126780719,21074935]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_1 : List (List Nat) := [[w61,w0,w8,w4,w3,w21],[w34,w0,w8,w4,w3,w21],[w0,w8,w3,w21,w37],[w117,w5,w8,w3,w21],[w117,w116,w8,w3,w21],[w117,w8,w3,w21,w18],[w117,w0,w6,w8,w3,w21],[w117,w0,w8,w3,w12,w21],[w13,w117,w0,w8,w3,w21],[w117,w7,w0,w8,w3,w21],[w117,w0,w109,w8,w3,w21],[w117,w0,w8,w3,w21,w45],[w53,w117,w0,w8,w3,w21],[w117,w31,w0,w8,w3,w21],[w117,w0,w8,w82,w3,w21],[w117,w0,w8,w3,w21,w93],[w61,w117,w0,w8,w3,w21],[w34,w117,w0,w8,w3,w21],[w0,w8,w122,w21],[w0,w1,w8,w21],[w0,w8,w3,w21,w38],[w46,w5,w8,w3,w21],[w5,w0,w8,w3,w12,w21],[w7,w5,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_1 : LevelN true s6_T 5 s6_d_5_1 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 261 [12966166799454376464,10444055378184643343,17451182479282930368,4774508255983637443,1013557018782142688,1157527160508407675,1158321207570403076,1707234807123042416,1163073166348719151,1175471522007731472,5976302060776268816,11597051619314957887,4544149637426765631,17456516544460685628,291343518565143397,8498574123474158159,11392895670584696579,5066361904979776591,2410255801025683742,16272615423390840158,3482708561376583616,72071956698120752,18165039853460230416,10134154876036145]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_2 : List (List Nat) := [[w5,w0,w8,w3,w21,w45],[w31,w5,w0,w8,w3,w21],[w5,w0,w8,w82,w3,w21],[w5,w0,w8,w3,w21,w93],[w61,w5,w0,w8,w3,w21],[w34,w5,w0,w8,w3,w21],[w0,w8,w127,w3,w21],[w44,w0,w8,w3,w21],[w0,w8,w3,w21,w33],[w15,w8,w3,w21,w18],[w15,w0,w8,w12,w21],[w15,w0,w109,w8,w3,w21],[w15,w0,w8,w3,w21,w45],[w53,w15,w0,w8,w3,w21],[w31,w15,w0,w8,w3,w21],[w34,w15,w0,w8,w21],[w46,w8,w3,w11,w21],[w0,w136,w8,w3,w21],[w137,w0,w8,w3,w21],[w0,w109,w8,w3,w11,w21],[w0,w8,w3,w11,w21,w45],[w53,w0,w8,w3,w11,w21],[w31,w0,w8,w3,w11,w21],[w138,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_2 : LevelN true s6_T 5 s6_d_5_2 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 332 [18234881450455397711,10588388193323797876,17384215998328022049,17376033761939224008,16191271754352628898,3400536694339072544,1216624244876879357,1022051055130398513,2350268718001365586,3301384902341049344,16349462833665404991,3390650533287170737,17082206420890169099,2306990973096169238,1459689218075010340,300533852196232173,3441579422275567839,17302142630213387263,5702684153052414499,2310410934013353819,5732872186889442292,13488547154044797154,17373865985083226923,2166249146348142805,4850551835777375327,17410689660573716740,1462929968035927028,1005466622423544384,3464005960139600185,17654357933451091729,1445972149923703053,1142886174]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_3 : List (List Nat) := [[w0,w8,w146,w3,w21],[w0,w49,w8,w3,w21],[w0,w8,w3,w21,w149],[w10,w8,w3,w21,w18],[w10,w7,w0,w8,w21],[w10,w0,w109,w8,w3,w21],[w10,w0,w8,w3,w21,w45],[w53,w10,w0,w8,w3,w21],[w10,w31,w0,w8,w3,w21],[w10,w0,w8,w82,w21],[w0,w8,w155,w3,w21],[w51,w0,w8,w3,w21],[w0,w8,w3,w21,w39],[w46,w116,w8,w3,w21],[w116,w0,w109,w8,w3,w21],[w116,w0,w8,w3,w21,w45],[w53,w116,w0,w8,w3,w21],[w31,w116,w0,w8,w3,w21],[w46,w8,w3,w21],[w0,w8,w164,w3,w21],[w165,w0,w8,w3,w21],[w170,w0,w6,w8,w3,w21],[w170,w0,w8,w3,w12,w21],[w13,w170,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_3 : LevelN true s6_T 5 s6_d_5_3 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 362 [17698939887587116256,4292176623603618409,2670093760523006944,8000351520140130803,72606112933756993,16570228415335429134,2403550991288503797,76384192141590849,1330168755199868959,1452117588896121106,11591991342202037281,162150713350812422,11458319324987461215,693283533232423000,8017010006806194675,17561137077851370049,1157444074609242726,751985629475663646,5900001015249186850,1392088232465924368,17391616580960457998,17298608820274143538,17655788217882841105,8002915367513127693,52338432563741710,4354754108095271409,17367553306195338241,7998698507705909721,10232481792577597274,17356930002632350081,86432901707628534,9152158950175818302,18406090733720712017,300316323664110615,84408577]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_4 : List (List Nat) := [[w7,w170,w0,w8,w3,w21],[w46,w8,w3,w21,w18],[w46,w8,w3,w18],[w0,w6,w8,w3,w21,w18],[w0,w8,w3,w12,w21,w18],[w13,w0,w8,w3,w21,w18],[w7,w0,w8,w3,w21,w18],[w0,w8,w3,w21,w18,w45],[w53,w0,w8,w3,w21,w18],[w0,w52,w8,w3,w21],[w20,w0,w8,w3,w21],[w0,w8,w3,w21,w18,w93],[w61,w0,w8,w3,w21,w18],[w0,w8,w23,w21],[w54,w0,w8,w21],[w6,w8,w3,w21,w18],[w8,w3,w12,w21,w18],[w13,w8,w3,w21,w18],[w7,w8,w3,w21,w18],[w8,w3,w21,w18,w45],[w53,w8,w3,w21,w18],[w52,w8,w3,w21,w18],[w20,w8,w3,w21,w18],[w8,w3,w21,w18,w93]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_4 : LevelN true s6_T 5 s6_d_5_4 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 449 [164438213148806640,17446722885207917183,17590834053422379825,242940466913444689,1810308473609646462,1234913143773204606,2238307151714242783,293135357476549671,4792383954966626321,2258263133624860944,9181418040663864361,73252986392902390,8643869966954664193,5900085008170416255,17510050619410439953,2612669441932068202,6850503833382891523,2526537266466088946,5904237803465670916,17501307977824592194,3136747997201572167,1395937861918659042,7162542393193443163,1004608601903004335,17927411863036460878,13257048152959713121,17830656362649481447,8212719712228847594,8133913483737790310,18410555295436370367,7383231547509275144,7381133643394468851,10518258043480665727,7778653275480914559,7619962971014510527,16073380018519800511,1159876187076375041,17492280248566773299,3467194698164113335,16095898039598973407,10031336478830704385,16226502403020787504,7455161700930631921,134962789817189059,2157664154756921588,3643158073010229664,6981635082293019103,14282074464225074675,4115]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_5 : List (List Nat) := [[w61,w8,w3,w21,w18],[w8,w23,w3,w21,w18],[w8,w23,w21,w18],[w54,w8,w3,w21,w18],[w54,w8,w21,w18],[w0,w8,w41,w3,w21],[w0,w16,w8,w3,w21],[w46,w0,w6,w8,w3,w21],[w46,w0,w8,w3,w12,w21],[w46,w13,w0,w8,w3,w21],[w46,w7,w0,w8,w3,w21],[w46,w0,w8,w3,w21,w45],[w46,w53,w0,w8,w3,w21],[w46,w0,w8,w3,w21,w93],[w46,w61,w0,w8,w3,w21],[w46,w8,w41,w3,w21],[w46,w16,w8,w3,w21],[w46,w8,w3,w179,w21],[w46,w8,w178,w3,w21],[w8,w3,w21,w18],[w46,w6,w8,w3,w21],[w46,w8,w3,w12,w21],[w46,w13,w8,w3,w21],[w46,w7,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_5 : LevelN true s6_T 5 s6_d_5_5 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 475 [3905729313346952694,7191108877339980048,2159003175508375091,7187704282048749329,7017456780721528305,5256088760330551775,3126925166846539288,2158034747876309183,1481423376950884000,1287878937098143729,8631977043315077400,10310551618977117631,2159354104233135636,1481426681122912161,17501370164035829595,7998625897456206133,1287960352790685694,1239127816434342909,1009790380828282883,2158685554643887186,2315446076412387074,2746931959234826719,1157598496927187972,1225616833137018655,1287783555512959472,2440670692396637693,1305478466236758070,8222993481281245200,428156360518541791,4751580191081492497,2234084637226831888,2440675634889825797,2440865364708589322,4078447213700849148,17356970753193423297,224610374718586935,2288711647257370105,5989211574507871731,2159203377035489759,662556470622943603,2158333565294731152,3593738422487351458,3462478524659736059,3924720924946010399,16077291985168359710,17524033581175279409,16084757279416021789,11363058948781604929,10286071049571135632,2085422869512130185,17975024930282135443,2293209592971166749,10968961223799441528,2157393876809122511,13277489095155613908,16437567136681333238,17882941462854713823,2140]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_6 : List (List Nat) := [[w46,w8,w3,w21,w45],[w46,w53,w8,w3,w21],[w46,w8,w3,w21,w93],[w46,w61,w8,w3,w21],[w0,w8,w183,w3,w21],[w184,w0,w8,w3,w21],[w186,w0,w6,w8,w3,w21],[w186,w0,w8,w3,w12,w21],[w13,w186,w0,w8,w3,w21],[w7,w186,w0,w8,w3,w21],[w0,w8,w3,w21,w59],[w0,w6,w8,w12,w21],[w0,w6,w8,w3,w21,w45],[w31,w0,w6,w8,w3,w21],[w34,w0,w6,w8,w21],[w0,w109,w8,w3,w12,w21],[w0,w8,w3,w12,w21,w45],[w0,w3,w12,w21,w45],[w53,w0,w8,w3,w12,w21],[w53,w0,w3,w12,w21],[w31,w0,w8,w3,w12,w21],[w61,w0,w8,w12,w21],[w62,w0,w8,w3,w21],[w197,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_6 : LevelN true s6_T 5 s6_d_5_6 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 365 [1167029695288254943,16376763023860957120,17980961389989191552,2018843215580316957,3683772000681189136,5544158965141182478,3593753123772122611,3877477366536290814,4058270589425415887,3593609654678184835,2159639977274974090,1239478916007605157,2160410464762269712,76564698966930373,16082601673148875281,17446472025071902033,15356706633463100701,1593697050756727076,14203780383801482737,17631351065802825493,1103908592458379178,4847369506703405313,15784590800456453667,16087494400191452175,13077592272606721377,17592604921333484353,4802559009563313693,12745829952362770974,18258119700185723323,9007025390784079389,17592232014325833483,14919875792392358691,807000900696661802,2158391213973185315,6277439891057890631,18122374631291969435,8583283903049717004,16082992133198868959,8205349961263163761,14964601888879146026,4774980134661850171,17744710275924187124,16232265111951054365,14347893498172612089,8134270453]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_7 : List (List Nat) := [[w14,w8,w3,w21],[w0,w8,w3,w21,w173],[w13,w7,w0,w8,w21],[w13,w0,w8,w3,w21,w45],[w13,w0,w3,w21,w45],[w53,w13,w0,w3,w21],[w13,w31,w0,w8,w3,w21],[w13,w0,w8,w82,w21],[w0,w8,w3,w21,w73],[w7,w0,w109,w8,w3,w21],[w7,w0,w8,w3,w21,w45],[w53,w7,w0,w8,w3,w21],[w7,w31,w0,w8,w3,w21],[w7,w0,w8,w21,w93],[w8,w193,w3,w21],[w194,w8,w3,w21],[w53,w0,w8,w3,w21],[w0,w8,w107,w21],[w108,w0,w8,w21],[w0,w109,w8,w3,w45],[w200,w0,w8,w3,w21,w45],[w0,w8,w3,w21,w45,w201],[w206,w0,w8,w3,w21,w45],[w207,w0,w8,w3,w21,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_7 : LevelN true s6_T 5 s6_d_5_7 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 307 [16081862654080972768,4720299421330268017,10672965414348292575,1173220619886649104,1029690656569171444,1028335700931781794,2618876109331226475,16124889919530727972,16191607292265623681,4395371846492533553,1018751447032722090,6141134064680326435,16102090480053848307,2159618816506461553,2486513914288933784,14963810415918576194,13779594473840234285,17590495278453104116,4888690380039655440,18339184654167695939,18226261832528885789,7052428148410164259,17570826880601928751,2532186559799564573,6083057914261937652,2158867020548805156,9079787983192843240,17878716464424619521,16380229712620881379,4995330661583903152,16293535144617435934,6006897981381393497,16092647756423622883,1626326514305020049,11033247967523344863,16116445686053442015,994611483056667537,2521894707225558463,11664070275806387969,2158246625760112898,74]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_8 : List (List Nat) := [[w53,w0,w8,w3,w21,w45],[w53,w0,w8,w3,w45],[w0,w8,w3,w21,w45,w93],[w61,w0,w8,w3,w21,w45],[w0,w8,w17,w3,w21,w45],[w0,w8,w17,w21,w45],[w0,w8,w17,w21],[w0,w8,w3,w21,w45,w208],[w209,w0,w8,w3,w21,w45],[w35,w0,w8,w3,w21,w45],[w35,w0,w8,w21,w45],[w35,w0,w8,w21],[w53,w0,w216,w8,w3,w21],[w53,w217,w0,w8,w3,w21],[w53,w0,w8,w3,w218,w21],[w53,w0,w8,w219,w3,w21],[w0,w8,w3,w21,w45],[w53,w31,w0,w8,w3],[w53,w0,w8,w3,w21,w93],[w53,w61,w0,w8,w3,w21],[w78,w8,w3,w21],[w83,w8,w3,w21],[w8,w3,w220,w21],[w221,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_8 : LevelN true s6_T 5 s6_d_5_8 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 255 [17699673262643958771,16083292560812108317,2157420551077754785,2157862093588651930,2570697923526516666,2158575467376872244,16079291007386579674,2157683678474270865,13083484464043122490,8716311419575475697,5833805982565277172,13777621431373330959,4477056668805504507,17429523581741076251,11310666552755333661,16079254714112941554,3509625581956100785,16080979830026318002,10333784271950312881,10511196050205826856,5340691510188383737,16072969533327315423,6987559004295526049,17438464715213045567,16102896055613358621,11192084234138658465,797154946676642371,4774529128167977739,3329446412392023951,11199592747809918805,12817002802672508405,2157518760653406040,10511269717592891270,10817066725277720113,3643939417950286303,16302487368287511134,2170981413540601361,1974755]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_d_5_9 : List (List Nat) := [[w0,w8,w3,w24,w21],[w0,w3,w24,w21],[w111,w0,w8,w3,w21],[w111,w0,w3,w21],[w0,w64,w8,w3,w21],[w36,w0,w8,w3,w21],[w0,w8,w174,w3,w21],[w0,w175,w8,w3,w21],[w222,w8,w3,w21],[w223,w8,w3,w21],[w0,w8,w135,w3,w21],[w0,w224,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5_9 : LevelN true s6_T 5 s6_d_5_9 := levelStep_fast (nl := 418) (nx := s6_x_4) (decHints s6_P 242 [463633608070864765,3372965013510893825,3693582604707160846,2159953068298280484,2586133940678025131,1161419501970837294,12749742583769719297,6751422859200832309,16365555355258630623,134923541720079907,2532463635430972923,295928752294126642,18357554105379209233,16088130132702781332,134844176815487649,16121230740851858942,5770536314195552433,5828402416021790480,14564063011305435874,16437630545552087589,16437630545506172417,10156816954421215489,3684540716323909860,2469138366709433154,53756467]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_d_5 : List (List Nat) := (((s6_d_5_0 ++ s6_d_5_1) ++ (s6_d_5_2 ++ (s6_d_5_3 ++ s6_d_5_4))) ++ ((s6_d_5_5 ++ s6_d_5_6) ++ (s6_d_5_7 ++ (s6_d_5_8 ++ s6_d_5_9))))
set_option maxRecDepth 16384 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := (LevelN_append (LevelN_append (LevelN_append s6_l_5_0 s6_l_5_1) (LevelN_append s6_l_5_2 (LevelN_append s6_l_5_3 s6_l_5_4))) (LevelN_append (LevelN_append s6_l_5_5 s6_l_5_6) (LevelN_append s6_l_5_7 (LevelN_append s6_l_5_8 s6_l_5_9))))
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 228 = s6_d_5.length := by decide +kernel
def s6_d_6_0 : List (List Nat) := [[w32,w0,w8,w3,w21],[w0,w8,w4,w3,w21],[w117,w0,w8,w3,w21],[w5,w0,w8,w3,w21],[w15,w0,w8,w3,w21],[w0,w8,w3,w11,w21],[w10,w0,w8,w3,w21],[w116,w0,w8,w3,w21],[w170,w0,w8,w3,w21],[w0,w8,w3,w21,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6_0 : LevelN true s6_T 6 s6_d_6_0 := levelStep_fast (nl := 228) (nx := s6_x_5) (decHints s6_P 408 [12745223092991693536,16211689859428060686,7790482021050289232,207447654840270125,16147586168225009679,10195425051097289936,1014169820386695967,220431163969313823,2021555541956755758,4680050155135709408,14752856338624028416,4567766092507058140,2166477772021530871,4543587968192938740,1212013662093643288,4564749318401101840,2518296211092094810,531158701583502399,1080917651446882320,2453913412237929984,4562977856035021517,9008303230103086,1316214322687443681,18090787016725631055,16226823783862980388,17356948778112882160,220120368394862676,2370055452276818558,5705232855693720591,5696518269365928519,1166680556639948296,1225542121613954817,3432581083724616944,1011989462854583035,1009947654145051951,3442141960530300930,80977237118022398,1670555211900460575,284538066788429825,3620859963702047039,15632970732837910001,4819317854096670351,14743793]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_1 : List (List Nat) := [[w8,w3,w21,w18],[w46,w0,w8,w3,w21],[w46,w8,w3,w21],[w186,w0,w8,w3,w21],[w0,w6,w8,w3,w21],[w0,w8,w3,w12,w21],[w13,w0,w8,w3,w21],[w7,w0,w8,w3,w21],[w0,w109,w8,w3,w21],[w0,w8,w3,w21,w45],[w53,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6_1 : LevelN true s6_T 6 s6_d_6_1 := levelStep_fast (nl := 228) (nx := s6_x_5) (decHints s6_P 468 [1869849261375880287,4111207096901386063,5329606497357736435,998478863287033617,1012061828962737982,1010988709941743108,16182824210005025004,8032732194685178817,3959563949744264944,17318293617951913071,11519429916801133069,8014278093637130744,1014341190942959353,11461117553058650271,72372063189601819,1295751569766088961,2315167030553541743,287191467144596817,2603844717820378207,3345931591861985086,16857785780960621870,2370244880949337356,6851098936313385988,4820806610109561341,1725019356110204452,3094610802013565103,4615701163756372804,1018516121990704916,6613752866571547620,504139159497024578,5918277759796705135,2243952762223457055,4764844831914869317,13911439138995303394,17137589392557384700,17501787464419176607,2891154787694670369,3796307093944963570,17716155229714571056,9177837203801648946,2536712760843252277,3888288684205134047,17658470798528305907,1097242221565194163,17323926746233248254,8055234987571212647,12625312784513435647,9185078122468556597,16203875570145668920,13257048420451450692,5892942882068230975,4994121610487192305,10182849056049409967,4264641824526652943,9174860426074452543,3743396322195344113,3656672153970881599]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6_2 : List (List Nat) := [[w31,w0,w8,w3,w21],[w0,w8,w82,w3,w21],[w0,w8,w3,w21,w93],[w61,w0,w8,w3,w21],[w34,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_6_2 : LevelN true s6_T 6 s6_d_6_2 := levelStep_fast (nl := 228) (nx := s6_x_5) (decHints s6_P 221 [17865835882367496963,1022937464151523123,3818559616933633821,17415377925586484495,7795235621470478145,644597498898694045,3635796752465654274,17469196813900767806,2175891677889950232,4583588128218039010,8010212203720614599,16438490763874207219,4558517997634395936,2514172090773352005,2864023419188486174,1090152396595826446,8014716902853190392,9165073915777886708,13768700618327927800,5386039389258531144,3527392602482261774,16366332425783213855,4909519744124493603,802]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_d_6 : List (List Nat) := (s6_d_6_0 ++ (s6_d_6_1 ++ s6_d_6_2))
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := (LevelN_append s6_l_6_0 (LevelN_append s6_l_6_1 s6_l_6_2))
def s6_x_6 := toC16 s6_d_6
theorem s6_n_6 : 26 = s6_d_6.length := rfl
def s6_d_7 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_7 : LevelN true s6_T 7 s6_d_7 := levelStep_fast (nl := 26) (nx := s6_x_6) (decHints s6_P 26 [13968511674458278891,6723166162267394774,2283880091959234444,3363512633820]) s6_cfg s6_l_6 s6_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 8 := lowSearch s6_B s6_l_7 (by decide +kernel)

def s7_T : Nat := 4282589201250046
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,8,[1,2,3,4],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,8,[1,2,3,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4,5,6,7,9,10,12,13,16,17,18,19],[0,8,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,8,16,32,64,128,512,1024,4096,8192,65536,131072,262144,524288]
def s7_QM : List Nat := [1,256,2048,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_8 : List (List Nat) := [[w0,w8,w3,w21,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelN true s7_T 8 s7_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [118752]) s7_cfg (LevelN_nil true s7_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 9 := lowSearch s7_B s7_l_8 (by decide +kernel)

def s8_T : Nat := 873811096574650
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,8,[0,2,3,4],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,8,[0,2,3,4],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,5,7,9,11,12,16,17],[0,2,6,8,10,13,14,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,32,128,512,2048,4096,65536,131072]
def s8_QM : List Nat := [1,4,64,256,1024,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_8 : List (List Nat) := [[w0,w8,w3,w21,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [102368]) s8_cfg (LevelN_nil true s8_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 503847896420845310
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[1,2,3],false),(3689348814741910323,3,[0,2,3],false)]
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
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s9_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,4,3]]
def s9_d_4 : List (List Nat) := [[w0,w8,w4,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [2]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 1 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 1) (nx := s9_x_4) (decHints s9_P 14 [2167322265482445362,480]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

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
def s10_d_2 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 16928163402653428460
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,32,64,128,512,2048,8192,16384,32768]
def s11_QM : List Nat := [1,2,16,256,1024,4096]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 7318461065330714
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16]
def s12_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 8191 3 13 8192 67117057 549755813887 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [2016]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 1925881177268951738
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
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
def s13_d_4 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1504]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 12948046500200494
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32]
def s14_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 16918030148870662856
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s15_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 264027556895392682
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,128,256,512]
def s16_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 792082670686178046
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s17_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 4264653417817774
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (14757395258967641292,5,[3,2,4,0],true) := mkSlice (w := 2) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (18374966859414961920,5,[0,2,1,4],false) := mkSlice (w := 8) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s18_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (280375465148160,4,[0,2,1],false) := mkSlice (w := 8) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,4,3,2],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (71777214294589695,4,[0,1,4,2],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_12 : SliceProp true s18_R s18_T (217020518514230019,3,[0,4,3],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_13 : SliceProp true s18_R s18_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_14 : SliceProp true s18_R s18_T (225176545447116,3,[3,2,0],true) := mkSlice (w := 2) s18_B s10_B s10_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,6,[0,1,4,3],false),(14757395258967641292,5,[3,2,4,0],true),(18374966859414961920,5,[0,2,1,4],false),(281470681808895,5,[0,2,1,3],false),(1080880403494997760,4,[0,1,4],false),(16557098929935,4,[0,1,3],false),(280375465148160,4,[0,2,1],false),(6148914691236517205,4,[1,4,3,2],false),(12297829382473034410,4,[3,4,2,1],true),(3689348814741910323,4,[0,2,3,4],false),(71777214294589695,4,[0,1,4,2],false),(361700864190383365,3,[1,4,3],false),(217020518514230019,3,[0,4,3],false),(14355442858917939,3,[0,4,2],false),(225176545447116,3,[3,2,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_14
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(6,[(1,0,1)]),(5,[(0,0,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,7,9,10,13,16,17,18,19],[0,4,6,8,11,12,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,128,512,1024,8192,65536,131072,262144,524288]
def s18_QM : List Nat := [1,16,64,256,2048,4096,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 17 17 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[3,5,6,1,2,0,7,8,9,4,14,10,22,18,17,20],[15,11,19,21,23,24,25,26,27,28,13,16,12]]
def s18_d_4 : List (List Nat) := [[w226,w0,w8,w21,w225],[w8,w227,w228,w225,w229]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 2 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w0,w8,w3,w21,w225,w230],[w32,w8,w3,w21,w225,w229],[w0,w8,w3,w21,w225,w231],[w232,w5,w8,w3,w21,w225],[w0,w8,w233,w21,w225],[w232,w8,w3,w21,w229],[w0,w8,w3,w227,w225],[w234,w8,w3,w21,w225,w229],[w8,w3,w227,w225,w229],[w0,w8,w235,w21,w225],[w232,w236,w8,w3,w21,w225],[w232,w8,w235,w21,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 2) (nx := s18_x_4) (decHints s18_P 41 [6573939892245182470,13034104585121150390,6779903297897767088,23793174]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 12 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w32,w0,w8,w3,w21,w225],[w5,w0,w8,w3,w21,w225],[w170,w0,w8,w3,w21,w225],[w186,w0,w8,w3,w21,w225],[w0,w8,w3,w21,w225,w229],[w8,w3,w21,w225,w229],[w232,w0,w8,w3,w21,w225],[w232,w8,w3,w21,w225],[w0,w109,w8,w3,w21,w225],[w0,w3,w21,w225,w237],[w238,w0,w8,w3,w21,w225],[w238,w0,w3,w21,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 12) (nx := s18_x_5) (decHints s18_P 325 [12685307977724671539,3711954977867837539,8624405675070571830,3910394654271529824,2451195532685174147,3967181525688389184,1028511902543222147,8481501607014882,2400791831947254534,2171264298914040247,16221404976524211168,7599953953299969,4910420152394548022,6926010528459022434,12762557743137423792,16293478210054786590,7450326042933280257,2450861554862794807,2167402684976675120,3593905564817424866,3487886386264137790,36935014251909397,12153014378994741553,135703996653248993,1577181502]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 12 = s18_d_6.length := rfl
def s18_d_7 : List (List Nat) := [[w0,w8,w3,w21,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 12) (nx := s18_x_6) (decHints s18_P 34 [338974701339226939,4880527953011350411,2595732817882952451,4]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 265153473982366638
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(1085102592571150095,4,[0,1,3],false),(3689348814741910323,3,[0,3,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,32,128,256,512]
def s19_QM : List Nat := [1,16,64,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,3,4,5,2,6]]
def s19_d_3 : List (List Nat) := [[w35,w0,w8,w21],[w78,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 2 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w8,w3,w21,w18],[w0,w8,w3,w21,w45],[w31,w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 8 [70320162]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 3 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 3) (nx := s19_x_4) (decHints s19_P 13 [16241463764054980576,1]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 4410132550101758
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s20_B s19_B s19_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,4,5,6,7,9,11,13,15,16,17,18,19],[0,8,10,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,16,32,64,128,512,2048,8192,32768,65536,131072,262144,524288]
def s20_QM : List Nat := [1,256,1024,4096,16384,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_6 : List (List Nat) := [[w0,w8,w3,w21,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [143328]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 12172289627275438316
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s21_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 17220338886723170042
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s22_QM : List Nat := [1,4,256,4096]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 15 12 4 16 18764998447377 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 17215850671667608824
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (71777214294589695,5,[0,2,1,4],false) := mkSlice (w := 0) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (18374966859414961920,4,[1,0,2,4],false) := mkSlice (w := 8) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (3689348814741910323,3,[0,2,4],false) := mkSlice (w := 0) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s23_B s10_B s10_L (by decide +kernel)
def s23_Z : List SliceD := [(71777214294589695,5,[0,2,1,4],false),(6148914691236517205,4,[1,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(18374966859414961920,4,[1,0,2,4],false),(3689348814741910323,3,[0,2,4],false),(14355442858917939,3,[0,2,4],false),(3674993371882992384,3,[0,2,4],false)]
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
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,8,9,16,18,20,24,28])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,32,64,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s23_QM : List Nat := [1,2,4,256,512,65536,262144,1048576,16777216,268435456]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 7 7 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,6,5,3,1,4,2,16,7,10,12,8,9,11,13,14],[15,17,18,19,20,23,21,22]]
def s23_d_4 : List (List Nat) := [[w0,w4,w3,w21,w237],[w0,w8,w3,w239,w21],[w240,w0,w8,w3,w21],[w241,w8,w3,w18,w225],[w54,w0,w8,w3,w225],[w242,w0,w3,w12,w21],[w0,w216,w8,w3,w225],[w0,w8,w3,w218,w225],[w243,w8,w3,w21,w225],[w242,w0,w3,w21,w237],[w244,w8,w3,w21,w237],[w243,w8,w3,w21,w237],[w0,w8,w245,w21,w225],[w242,w0,w8,w245,w21],[w242,w0,w246,w8,w21],[w247,w0,w8,w3,w225],[w0,w8,w93,w225,w248]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [17]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 17 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[w0,w8,w4,w3,w21,w225],[w0,w8,w3,w11,w21,w225],[w0,w8,w3,w18,w225],[w0,w8,w3,w21,w225,w229],[w241,w0,w8,w3,w21,w225],[w0,w8,w3,w12,w21,w225],[w53,w0,w8,w3,w225],[w0,w8,w3,w21,w225,w237],[w0,w8,w3,w21,w237],[w242,w0,w8,w3,w21,w225],[w242,w0,w8,w3,w21],[w0,w8,w3,w93,w225],[w0,w8,w3,w21,w225,w248],[w249,w0,w8,w3,w21,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 17) (nx := s23_x_4) (decHints s23_P 85 [10664595502018015361,232832696428204341,2895943977780786352,10021108895796914977,3035744713470079030,12682439286221644117,43882]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 14 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w0,w8,w3,w21,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 14) (nx := s23_x_5) (decHints s23_P 42 [1009281332409541764,2322483044669371540,6980714664157141835,503953035]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 168510044010621694
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s24_B s13_B s13_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,5,[0,3,2,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,5,6,7,9,11,13,15,17,18,20,22,25],[0,8,10,12,14,16,19,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,32,64,128,512,2048,8192,32768,131072,262144,1048576,4194304,33554432]
def s24_QM : List Nat := [1,256,1024,4096,16384,65536,524288,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5 : List (List Nat) := [[w0,w8,w3,w21,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1760]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 2568390443606
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s25_B s12_B s12_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,5,[0,3,2,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,16,64,512]
def s25_QM : List Nat := [1,8,32,128,256,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808]) (ofL [1152921504606846975,1152921504606846975,32767]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[w0,w8,w3,w21,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [3296]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 4320737100782
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s26_B s12_B s12_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,64,128,256,512]
def s26_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w0,w8,w3,w21,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [3552]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 16927037485566454504
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
def s27_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s27_QM : List Nat := [1,2,4,16,256,1024,4096]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [992]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 17215833010762083560
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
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
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,5,6,7,10,11,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,4,8,9,12,16,18,20,24,28])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,32,64,128,1024,2048,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s28_QM : List Nat := [1,2,4,16,256,512,4096,65536,262144,1048576,16777216,268435456]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_5 : List (List Nat) := [[w0,w8,w3,w21,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [2528]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 17451714848096318
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,16,32]
def s29_QM : List Nat := [1,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [2016]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 168324604502606422
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s30_B s0_B s0_L (by decide +kernel)
def s30_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,16,64,512]
def s30_QM : List Nat := [1,8,32,128,256,1024,2048,4096,8192,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [1248]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 2233256542012841726
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s31_B s4_B s4_L (by decide +kernel)
def s31_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096]
def s31_QM : List Nat := [1,256,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [1248]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 8444378152304670
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s32_B s3_B s3_L (by decide +kernel)
def s32_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,4,8,16]
def s32_QM : List Nat := [1,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 4095 4 12 4096 68736258049 281474976710655 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [2272]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 1152376138517843966
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s33_B s2_B s2_L (by decide +kernel)
def s33_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s33_QM : List Nat := [1,4096,8192,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [2784]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 283168147373949934
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s34_B s0_B s0_L (by decide +kernel)
def s34_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,8,32,64,128,256,512]
def s34_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w0,w8,w3,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [1504]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 2170205185142300190
def s35_R : List Nat := [0,1,2]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
def s35_Z : List SliceD := []
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := fun _ h => by cases h
def s35_C : List (Nat × List (Nat × Nat × Nat)) := []
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide)) (by decide +kernel)
def s35_PM : List Nat := [2,4,8,16]
def s35_QM : List Nat := [1,32,64,128]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 0 0 15 4 4 16 4369 65535 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0,3,1,2,5]]
def s35_d_1 : List (List Nat) := [[w4,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_1 : LevelN true s35_T 1 s35_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 0 []) s35_cfg (LevelN_nil true s35_T 0) rfl rfl (by decide +kernel)
def s35_x_1 := toC16 s35_d_1
theorem s35_n_1 : 1 = s35_d_1.length := rfl
def s35_d_2 : List (List Nat) := [[w0,w4,w3],[w4,w3],[w117,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_2 : LevelN true s35_T 2 s35_d_2 := levelStep_fast (nl := 1) (nx := s35_x_1) (decHints s35_P 1 [0]) s35_cfg s35_l_1 s35_n_1 rfl (by decide +kernel)
def s35_x_2 := toC16 s35_d_2
theorem s35_n_2 : 3 = s35_d_2.length := rfl
def s35_d_3 : List (List Nat) := [[w0,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 3) (nx := s35_x_2) (decHints s35_P 5 [274960]) s35_cfg s35_l_2 s35_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def stop_T : Nat := 19640891022556
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,6,14),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[2,1,5,3,4],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,9,[1,0,5,3,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (361700864190383365,8,[1,5,3,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,8,[1,2,0,3,4],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (71777214294589695,7,[1,2,5,0,4],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (17361641481138401520,7,[3,4,0,5,1],true) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1431655765,6,[1,2,4,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4222189076152335,6,[1,5,0,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (281470681808895,6,[1,2,5,0,3],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18374966859414961920,6,[1,2,5,0,4],false) := mkSlice (w := 8) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689348814741910323,6,[2,5,3,4,0],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14757395258967641292,6,[3,4,5,0,2],true) := mkSlice (w := 2) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (14355442858917939,5,[2,4,5,0],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (16557098929935,5,[1,0,5,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1080880403494997760,5,[1,0,5,4],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4042322160,5,[3,0,4,1],true) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (280375465148160,5,[1,2,5,0],false) := mkSlice (w := 8) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4278255360,5,[1,0,2,4],false) := mkSlice (w := 8) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (65535,5,[1,0,2,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (217020518514230019,5,[5,3,4,0],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (868082074056920076,5,[4,3,5,0],true) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (93823560602965,5,[2,5,1,3],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (6124988953138320640,5,[2,5,1,4],false) := mkSlice (w := 8) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (23925738098196565,5,[1,2,4,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (1229782938247303441,5,[2,5,3,4],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4919131752989213764,5,[3,4,5,2],true) := mkSlice (w := 2) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (4785147619639313,4,[2,4,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (65280,4,[1,0,2],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (1407396358717445,4,[1,4,5],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (360293467831665920,4,[1,5,4],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (5519032976645,4,[1,5,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (93458488382720,4,[2,5,1],false) := mkSlice (w := 8) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (1426085120,4,[1,2,4],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (21845,4,[1,2,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (844437815230467,4,[4,5,0],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (16492674420480,4,[1,0,5],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (72340172838076673,4,[5,3,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (289360691352306692,4,[3,4,5],true) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (858993459,4,[2,4,3,0],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (3435973836,4,[3,4,0,2],true) := mkSlice (w := 2) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (67555025218437360,4,[4,0,5,1],true) := mkSlice (w := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (252645135,4,[1,0,3,4],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (5787213827046133840,4,[3,4,5,1],true) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (1085102592318504960,4,[4,3,0,1],true) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (17361641477096079360,4,[4,3,0,1],true) := mkSlice (w := 36) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (16711935,4,[1,2,4,0],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (84215045,3,[1,4,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (983055,3,[1,4,0],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (61680,3,[3,0,1],true) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (16557098926080,3,[3,0,1],true) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (264913582817280,3,[3,0,1],true) := mkSlice (w := 36) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (286331153,3,[2,4,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[2,1,5,3,4],false),(1085102592571150095,9,[1,0,5,3,4],false),(361700864190383365,8,[1,5,3,4],false),(4294967295,8,[1,2,0,3,4],false),(71777214294589695,7,[1,2,5,0,4],false),(17361641481138401520,7,[3,4,0,5,1],true),(1431655765,6,[1,2,4,3],false),(4222189076152335,6,[1,5,0,4],false),(281470681808895,6,[1,2,5,0,3],false),(18374966859414961920,6,[1,2,5,0,4],false),(3689348814741910323,6,[2,5,3,4,0],false),(14757395258967641292,6,[3,4,5,0,2],true),(14355442858917939,5,[2,4,5,0],false),(16557098929935,5,[1,0,5,3],false),(1080880403494997760,5,[1,0,5,4],false),(4042322160,5,[3,0,4,1],true),(280375465148160,5,[1,2,5,0],false),(4278255360,5,[1,0,2,4],false),(65535,5,[1,0,2,3],false),(217020518514230019,5,[5,3,4,0],false),(868082074056920076,5,[4,3,5,0],true),(93823560602965,5,[2,5,1,3],false),(6124988953138320640,5,[2,5,1,4],false),(23925738098196565,5,[1,2,4,5],false),(1229782938247303441,5,[2,5,3,4],false),(4919131752989213764,5,[3,4,5,2],true),(4785147619639313,4,[2,4,5],false),(65280,4,[1,0,2],false),(1407396358717445,4,[1,4,5],false),(360293467831665920,4,[1,5,4],false),(5519032976645,4,[1,5,3],false),(93458488382720,4,[2,5,1],false),(1426085120,4,[1,2,4],false),(21845,4,[1,2,3],false),(844437815230467,4,[4,5,0],false),(16492674420480,4,[1,0,5],false),(72340172838076673,4,[5,3,4],false),(289360691352306692,4,[3,4,5],true),(858993459,4,[2,4,3,0],false),(3435973836,4,[3,4,0,2],true),(67555025218437360,4,[4,0,5,1],true),(252645135,4,[1,0,3,4],false),(5787213827046133840,4,[3,4,5,1],true),(1085102592318504960,4,[4,3,0,1],true),(17361641477096079360,4,[4,3,0,1],true),(16711935,4,[1,2,4,0],false),(84215045,3,[1,4,3],false),(983055,3,[1,4,0],false),(61680,3,[3,0,1],true),(16557098926080,3,[3,0,1],true),(264913582817280,3,[3,0,1],true),(286331153,3,[2,4,3],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(1,[(2,0,4)]),(1,[(1,1,3),(1,0,2)]),(27,[(0,0,2)]),(5,[(1,0,2)]),(27,[(3,0,2)]),(0,[(0,1,3)]),(0,[(0,1,3),(1,0,2)]),(2,[(0,0,2)]),(27,[(1,0,1)]),(2,[(0,0,2),(1,0,3)]),(4,[(1,1,4),(1,0,4)]),(4,[(1,1,2),(1,0,4)]),(4,[(1,0,4)]),(4,[(1,2,4),(1,0,4)]),(7,[(3,1,3),(1,0,3)]),(3,[(0,0,3),(1,5,2)]),(0,[(0,1,3),(3,3,4)]),(35,[(1,0,1)]),(4,[(3,2,4),(1,1,2)]),(2,[(0,0,2),(1,1,3)]),(0,[(2,1,3)]),(0,[(0,1,3),(1,5,4)]),(2,[(0,0,2),(1,4,3)]),(7,[(1,1,3)]),(31,[(1,0,1)]),(4,[(3,2,4)]),(4,[(1,1,4),(2,5,2)]),(3,[(1,0,4),(0,5,3)]),(0,[(1,2,4)]),(1,[(1,2,4)]),(1,[(2,2,4),(1,5,4)]),(2,[(1,1,3)]),(0,[(3,3,4),(3,5,1)]),(0,[(0,1,3),(1,5,2)]),(0,[(1,1,4)]),(0,[(2,1,4),(1,5,4)]),(1,[(1,0,4)]),(1,[(2,0,4),(1,5,4)]),(2,[(1,0,3)]),(2,[(2,0,3),(1,4,3)]),(3,[(1,0,4)]),(5,[(1,1,4)]),(2,[(0,0,2),(1,4,1)]),(3,[(1,1,4)]),(3,[(0,0,3)]),(1,[(1,0,4),(2,5,2)]),(1,[(1,0,4),(2,5,3)]),(1,[(1,0,4),(1,2,4)]),(0,[(1,1,4),(1,2,4)]),(1,[(3,2,4),(1,0,4)]),(7,[(1,0,3)]),(0,[(1,1,4),(1,2,4),(0,1,3)]),(0,[(2,1,4)]),(2,[(2,0,3)]),(3,[(2,0,4)]),(1,[(2,0,4),(3,3,4)]),(1,[(3,0,4)]),(1,[(1,0,2)]),(0,[(1,1,2)]),(2,[(1,0,1)]),(1,[(3,3,4)]),(2,[(3,2,3)]),(1,[(1,2,3)]),(2,[(1,1,2)]),(0,[(0,1,3),(1,2,3)]),(5,[(1,0,3)]),(4,[(1,1,4),(3,2,4)]),(1,[(3,2,4)]),(0,[(1,0,4),(2,5,2)]),(2,[(3,1,3)]),(2,[(3,1,3),(0,0,2)]),(0,[(0,1,3),(1,0,2),(1,2,3)]),(3,[(3,0,3)]),(0,[(1,0,2),(2,5,4)]),(1,[(2,2,4)]),(2,[(2,1,3),(0,0,2)]),(3,[(2,1,4)]),(1,[(3,3,4),(3,5,0)]),(4,[(3,2,4),(1,5,0)]),(1,[(3,2,4),(1,5,0)]),(0,[(1,1,3)]),(1,[(1,0,3)]),(0,[(3,3,4),(1,5,1)]),(1,[(2,0,3)]),(1,[(2,0,3),(1,5,4)]),(1,[(2,0,3),(3,5,4)]),(1,[(2,0,3),(1,5,2)]),(5,[(3,0,4)]),(5,[(3,0,4),(1,0,3)]),(0,[(3,2,3)]),(0,[(3,1,3)]),(0,[(3,1,3),(1,0,2)]),(2,[(3,0,2)]),(3,[(3,0,3),(1,5,2)]),(27,[(2,0,1)]),(26,[(1,0,2)]),(35,[(2,0,1)]),(0,[(3,1,3),(1,5,4)]),(2,[(3,0,2),(1,4,3)]),(7,[(3,1,3)]),(0,[(3,1,3),(1,5,2)]),(2,[(3,0,2),(1,4,1)]),(0,[(1,1,4),(1,2,4),(3,1,3)]),(0,[(1,0,4),(1,2,4),(3,1,3)]),(2,[(1,1,3),(3,0,2)]),(2,[(3,1,3),(3,0,2)]),(2,[(2,1,3),(3,0,2)]),(0,[(0,1,4)]),(0,[(0,1,4),(1,1,4)]),(1,[(0,0,4)]),(1,[(0,0,4),(1,5,2)]),(0,[(1,1,4),(0,5,3)]),(1,[(1,0,4),(0,5,3)]),(2,[(1,0,3),(0,4,2)]),(1,[(1,0,4),(0,0,4)]),(0,[(1,1,4),(2,5,3)]),(2,[(1,0,3),(2,4,2)]),(5,[(3,1,4)]),(1,[(2,0,4),(2,2,4)]),(2,[(2,0,3),(2,1,3)]),(3,[(2,0,4),(1,5,2)]),(5,[(3,1,4),(1,1,4)]),(3,[(2,0,4),(1,5,4)]),(2,[(3,1,3),(1,0,3)]),(3,[(1,0,4),(0,5,1)]),(1,[(2,0,4),(1,0,4),(2,2,4)]),(25,[(2,1,2)]),(20,[(2,0,2)]),(0,[(2,1,2)]),(1,[(2,0,2)]),(2,[(2,0,1)]),(0,[(1,1,4),(2,1,2)]),(1,[(2,0,2),(1,0,4)]),(25,[(1,1,2)]),(33,[(0,0,2)]),(0,[(1,1,4),(2,5,2)]),(2,[(0,0,1)]),(3,[(0,0,1)]),(2,[(1,0,3),(0,0,1)]),(3,[(0,0,1),(1,0,4)]),(25,[(1,0,2)]),(37,[(1,0,2)]),(2,[(3,0,1),(1,1,2)]),(3,[(3,0,1)]),(2,[(0,1,2),(1,0,3)]),(5,[(1,0,1)]),(0,[(1,0,2),(2,5,1)]),(3,[(3,0,1),(2,0,4)]),(1,[(2,2,4),(1,0,4)]),(5,[(1,1,4),(0,5,0)]),(5,[(1,1,4),(2,5,0)]),(2,[(0,1,2)]),(5,[(1,1,4),(1,0,1)]),(2,[(0,1,2),(1,4,3)]),(2,[(1,0,3),(2,4,1)]),(3,[(3,0,1),(1,5,4)]),(25,[(1,0,2),(1,1,2)]),(20,[(1,0,2)]),(27,[(3,1,2)]),(3,[(0,0,1),(1,5,4)]),(23,[(1,0,2),(1,1,2)]),(7,[(2,1,3),(1,0,3)]),(27,[(1,1,2)]),(2,[(1,0,3),(0,4,1)]),(7,[(1,0,3),(1,1,3)]),(37,[(1,1,2)]),(30,[(0,0,2)]),(0,[(3,2,3),(1,1,4)]),(33,[(0,1,2)]),(5,[(3,1,4),(1,5,2)]),(2,[(3,0,1),(2,0,3)]),(2,[(2,0,3),(1,0,1)]),(2,[(2,0,3),(1,1,3)]),(0,[(2,1,4),(1,5,2)]),(2,[(2,0,3),(1,4,1)]),(0,[(3,1,4)]),(2,[(3,0,3)]),(5,[(2,1,3)]),(1,[(3,2,4),(0,0,2)]),(1,[(3,2,4),(3,0,2)]),(28,[(2,0,1)]),(1,[(1,3,4)]),(1,[(3,3,4),(1,5,0)]),(26,[(1,0,1)]),(36,[(3,1,2)]),(1,[(2,0,4),(3,5,2)]),(2,[(2,0,3),(3,4,1)]),(3,[(2,0,4),(3,5,1)]),(1,[(2,0,4),(1,3,4)]),(1,[(3,0,4),(1,5,2)]),(1,[(1,3,4),(1,0,2)]),(0,[(1,1,2),(2,5,4)]),(1,[(1,0,2),(2,5,4)]),(0,[(2,1,2),(1,5,4)]),(1,[(2,0,2),(1,5,4)]),(34,[(1,0,2)]),(5,[(1,0,4)]),(30,[(3,0,1)]),(0,[(3,2,3),(1,0,4)]),(1,[(0,2,4)]),(2,[(0,0,1),(1,4,3)]),(2,[(3,0,1),(1,4,3)]),(2,[(1,2,3)]),(5,[(2,1,3),(1,0,1)]),(2,[(0,0,1),(1,1,2)]),(2,[(0,0,1),(3,1,3)]),(1,[(3,2,4),(3,5,0)]),(2,[(3,1,3),(3,4,0)]),(5,[(2,1,3),(1,5,0)]),(2,[(3,1,3),(2,1,3)]),(2,[(0,1,2),(1,1,2)]),(3,[(0,1,3)]),(27,[(2,0,2)]),(2,[(3,1,3),(3,0,1)]),(0,[(2,3,4),(1,0,2)]),(1,[(3,3,4),(3,5,2)]),(3,[(0,1,3),(1,5,2)]),(2,[(0,1,2),(3,1,3)]),(27,[(1,0,2)]),(2,[(2,1,3),(1,4,0)]),(0,[(0,3,4)]),(1,[(1,3,4),(1,2,4)]),(1,[(1,3,4),(2,5,2)]),(0,[(2,3,4)]),(1,[(3,3,4),(1,5,2)]),(5,[(1,1,2),(2,1,3)]),(5,[(1,0,2),(1,0,1),(2,1,3)]),(5,[(1,0,2),(2,1,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,4,6,7,10,11,12,16,18,20,22,32,35,39,40,44],[0,5,8,14,15,19,23,26,28,33,37,42,43,46,48,50])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,16,64,128,1024,2048,4096,65536,262144,1048576,4194304,4294967296,34359738368,549755813888,1099511627776,17592186044416]
def stop_QM : List Nat := [1,32,256,16384,32768,524288,8388608,67108864,268435456,8589934592,137438953472,4398046511104,8796093022208,70368744177664,281474976710656,1125899906842624]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 280 280 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[16,27,8,13,12,18,7,10,11,9,19,17,20,21,4,14],[31,33,15,5,34,3,30,25,24,60,39,26,1,41,48,32],[6,35,49,2,22,36,47,0,29,28,43,40,37,38,23,76],[92,46,64,61,45,63,106,79,52,93,186,146,169,70,75,221],[105,65,102,44,51,56,87,66,147,62,99,229,95,88,174,185],[71,104,209,172,179,54,86,77,90,289,89,117,372,173,98,125],[280,363,78,291,121,287,296,298,326,369,371,373,201,226,128,282],[283,290,294,299,311,368,375,379,50,503,214,517,281,284,285,286],[292,295,300,343,348,352,355,356,364,370,374,378,396,69,499,501],[504,145,91,165,163,288,293,297,314,316,323,324,327,328,340,345],[347,349,359,361,366,376,383,389,390,409,424,426,500,502,238,301],[303,306,307,315,317,332,338,341,342,350,354,360,365,367,377,381],[382,397,399,413,422,423,432,439,494,511,548,549,569,579,124,96],[308,313,325,329,331,334,337,339,346,353,357,358,362,384,388,391],[393,394,395,398,400,401,415,420,425,465,490,491,505,509,527,539],[544,545,547,101,115,302,304,312,319,330,333,351,216,380,385,387],[392,402,404,410,411,412,414,418,421,427,428]]
def stop_d_3 : List (List Nat) := [[w238,w250,w251,w252],[w8,w250,w251,w253],[w254,w250,w255,w252],[w237,w256,w257,w252],[w237,w257,w258,w252],[w259,w225,w256,w252],[w260,w261,w262,w21],[w263,w261,w262,w21],[w238,w264,w0,w265],[w266,w238,w261,w21],[w238,w267,w261,w21],[w261,w268,w269,w21],[w270,w271,w225,w272],[w0,w273,w274,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [3819]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 14 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w238,w0,w275,w250,w252],[w238,w3,w250,w251,w276],[w8,w250,w251,w248,w276],[w0,w8,w275,w250,w253],[w8,w225,w250,w251,w252],[w8,w3,w250,w251,w277],[w109,w225,w237,w256,w252],[w261,w8,w21,w278,w279],[w261,w8,w21,w278,w280],[w262,w21,w237,w281,w253],[w261,w262,w21,w237,w281],[w282,w238,w261,w262,w21],[w283,w262,w284,w237,w252],[w283,w262,w21,w285,w252],[w283,w286,w262,w21,w252],[w283,w287,w21,w237,w252],[w282,w238,w261,w0,w284],[w288,w262,w237,w281,w252],[w282,w288,w262,w3,w281],[w282,w238,w288,w262,w252],[w238,w21,w237,w256,w252],[w283,w271,w21,w237,w252],[w289,w271,w21,w237,w252],[w0,w290,w274,w237,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 16 [17371774985811719471,4533740495352884050,125883]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w291,w0,w237,w257,w272],[w259,w291,w0,w225,w272],[w282,w291,w0,w21,w257],[w8,w284,w225,w292,w252],[w293,w294,w8,w276,w277],[w293,w295,w0,w276,w277],[w296,w293,w0,w8,w277],[w254,w250,w237,w276,w253],[w296,w254,w250,w237,w276],[w296,w284,w254,w237,w277],[w297,w254,w237,w248,w276],[w284,w254,w255,w248,w276],[w0,w250,w237,w298,w253],[w283,w254,w250,w237,w252],[w284,w254,w299,w237,w252],[w300,w254,w225,w237,w252],[w284,w301,w254,w225,w252],[w254,w225,w275,w237,w252],[w284,w225,w237,w251,w252],[w302,w284,w254,w225,w252],[w297,w254,w225,w237,w252],[w284,w254,w225,w255,w252],[w284,w225,w237,w256,w252],[w0,w284,w250,w255,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 11 [4561842149690556081,1140768436]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w284,w225,w237,w292,w252],[w284,w225,w255,w292,w252],[w286,w0,w237,w257,w272],[w0,w303,w237,w257,w252],[w0,w237,w304,w257,w252],[w286,w259,w0,w225,w272],[w259,w0,w225,w303,w252],[w290,w225,w237,w256,w252],[w21,w225,w237,w305,w252],[w306,w225,w237,w256,w252],[w307,w21,w237,w256,w252],[w308,w21,w237,w257,w280],[w282,w286,w0,w21,w257],[w21,w225,w285,w292,w252],[w286,w21,w225,w292,w252],[w0,w265,w225,w255,w252],[w266,w21,w225,w237,w252],[w282,w0,w21,w309,w285],[w310,w254,w250,w237,w276],[w3,w254,w250,w255,w276],[w3,w297,w254,w237,w277],[w3,w284,w254,w255,w277],[w310,w297,w254,w237,w276],[w310,w284,w254,w255,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 15 [17671901678142747115,6576379946076990260,30]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w3,w297,w254,w255,w276],[w294,w311,w237,w276,w277],[w296,w294,w284,w237,w277],[w296,w0,w311,w237,w277],[w296,w312,w0,w237,w277],[w293,w294,w237,w276,w277],[w296,w313,w314,w237,w277],[w286,w293,w0,w276,w277],[w296,w293,w0,w237,w277],[w296,w0,w265,w237,w277],[w291,w262,w225,w315,w252],[w283,w262,w21,w316,w252],[w261,w262,w21,w316,w276],[w283,w261,w262,w317,w21],[w291,w262,w318,w225,w252],[w291,w21,w225,w292,w252],[w291,w262,w225,w319,w252],[w283,w261,w291,w262,w21],[w261,w264,w262,w8,w21],[w283,w320,w261,w262,w21],[w283,w286,w261,w262,w21],[w286,w238,w264,w0,w21],[w321,w238,w261,w8,w21],[w238,w260,w261,w0,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 12 [16979402169237876410,5451795039]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w283,w238,w261,w287,w21],[w263,w238,w261,w0,w21],[w283,w238,w261,w0,w265],[w238,w21,w322,w323,w253],[w238,w261,w21,w322,w323],[w324,w238,w261,w262,w21],[w238,w325,w322,w323,w252],[w324,w238,w325,w3,w323],[w324,w238,w325,w262,w252],[w260,w262,w21,w225,w252],[w21,w225,w326,w292,w252],[w262,w225,w326,w319,w252],[w327,w262,w21,w225,w326],[w283,w261,w262,w21,w326],[w238,w302,w261,w262,w21],[w328,w302,w262,w225,w252],[w238,w261,w262,w329,w21],[w238,w261,w264,w262,w21],[w302,w287,w21,w225,w252],[w328,w238,w302,w261,w0],[w321,w238,w261,w21],[w330,w331,w250,w248,w276],[w268,w269,w21,w225,w252],[w261,w0,w332,w268,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 27 [12762839305599254047,18027887025736860926,14182149821736020961,103876329139]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w283,w261,w317,w269,w21],[w289,w261,w271,w8,w21],[w271,w8,w225,w315,w252],[w333,w271,w21,w276,w252],[w271,w8,w318,w225,w252],[w271,w8,w290,w225,w272],[w270,w271,w21,w225,w276],[w266,w8,w21,w225,w252],[w271,w8,w225,w319,w252],[w283,w261,w271,w8,w21],[w270,w0,w225,w274,w272],[w0,w21,w273,w274,w276],[w334,w8,w290,w225,w276],[w335,w270,w291,w0,w225],[w283,w270,w336,w291,w0],[w291,w0,w225,w273,w272],[w337,w330,w21,w225,w252],[w337,w8,w21,w225,w338],[w270,w8,w225,w339,w252],[w8,w225,w257,w258,w252],[w340,w8,w21,w257,w276],[w341,w330,w269,w225,w252],[w342,w330,w331,w225,w252],[w283,w330,w331,w250,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 15 [6123592936837814319,13557237587692445628,60284]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w283,w261,w343,w269,w21],[w283,w261,w332,w344,w21],[w264,w287,w8,w21,w225],[w321,w320,w8,w21,w225],[w264,w0,w8,w265,w225],[w321,w261,w8,w21,w309],[w266,w261,w8,w21,w225],[w296,w8,w314,w257,w277],[w330,w331,w310,w250,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 4 [15529091512367]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2)) ++ ((stop_d_4_3 ++ stop_d_4_4) ++ (stop_d_4_5 ++ stop_d_4_6)))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2)) (LevelN_append (LevelN_append stop_l_4_3 stop_l_4_4) (LevelN_append stop_l_4_5 stop_l_4_6)))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 153 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w282,w8,w193,w21,w225,w252],[w193,w21,w225,w237,w345,w252],[w282,w193,w21,w225,w237,w252],[w282,w193,w3,w21,w237,w277],[w8,w21,w225,w346,w345,w252],[w283,w8,w193,w21,w346,w252],[w347,w8,w193,w21,w225,w252],[w8,w193,w21,w225,w345,w253],[w348,w8,w193,w225,w345,w252],[w261,w8,w193,w21,w225,w345],[w8,w193,w349,w21,w225,w252],[w238,w0,w250,w252,w272],[w350,w238,w0,w21,w250,w252],[w238,w0,w3,w275,w250,w276],[w0,w8,w275,w250,w248,w276],[w0,w8,w250,w272,w253],[w350,w0,w8,w21,w250,w253],[w0,w8,w21,w250,w280,w253],[w0,w8,w225,w275,w250,w252],[w0,w351,w8,w21,w225,w252],[w350,w0,w8,w21,w229,w252],[w0,w8,w3,w275,w250,w277],[w8,w3,w225,w250,w251,w276],[w352,w0,w21,w225,w237,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 49 [16486216704487017644,3427504964882775488,6048409019894526229,16199821629462729937,17671862510775373328,5711678894324838452,341234]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w352,w0,w8,w21,w225,w253],[w261,w0,w8,w21,w229,w353],[w354,w0,w225,w237,w252,w272],[w0,w109,w225,w303,w237,w252],[w0,w109,w3,w303,w237,w277],[w109,w3,w225,w237,w256,w276],[w238,w354,w0,w225,w252,w272],[w335,w354,w0,w8,w225,w252],[w283,w336,w354,w0,w8,w252],[w109,w8,w225,w339,w252],[w8,w21,w225,w278,w279,w252],[w283,w78,w8,w21,w278,w252],[w261,w78,w8,w21,w278,w276],[w355,w78,w8,w21,w225,w252],[w356,w78,w8,w21,w248,w276],[w78,w8,w21,w225,w279,w253],[w261,w78,w8,w21,w225,w279],[w78,w357,w8,w21,w225,w252],[w358,w0,w21,w359,w237,w252],[w261,w0,w8,w21,w278,w276],[w261,w360,w0,w8,w21,w276],[w261,w0,w8,w21,w359,w280],[w358,w261,w0,w8,w21,w359],[w0,w361,w8,w21,w225,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 27 [4969071669102464379,14568896424116343265,18359538841422843588,442494117]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w358,w0,w8,w21,w229,w252],[w362,w0,w8,w21,w225,w253],[w261,w0,w8,w21,w229,w363],[w364,w365,w8,w21,w248,w276],[w365,w8,w3,w21,w276,w366],[w367,w365,w8,w3,w21,w276],[w364,w365,w8,w21,w276,w252],[w364,w368,w8,w3,w21,w276],[w364,w365,w3,w284,w225,w276],[w364,w368,w3,w21,w237,w276],[w283,w262,w8,w21,w237,w252],[w282,w262,w8,w21,w225,w252],[w282,w238,w261,w0,w8,w21],[w262,w21,w237,w248,w276,w281],[w262,w21,w225,w237,w281,w252],[w262,w3,w21,w237,w281,w277],[w238,w288,w262,w237,w248,w276],[w238,w262,w21,w248,w276,w369],[w282,w238,w262,w21,w248,w276],[w238,w262,w21,w237,w276,w253],[w296,w238,w262,w21,w237,w276],[w283,w238,w262,w21,w237,w252],[w238,w261,w262,w21,w237,w276],[w282,w238,w262,w21,w225,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 23 [18140145393406278779,11194800654582693857,13272085726153649695,33531]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w238,w262,w310,w21,w237,w276],[w262,w21,w225,w237,w323,w252],[w262,w284,w225,w237,w248,w276],[w262,w284,w225,w237,w276,w252],[w283,w262,w21,w237,w252],[w282,w262,w21,w225,w237,w252],[w262,w21,w225,w285,w276,w252],[w286,w262,w21,w225,w276,w252],[w262,w3,w284,w237,w276,w277],[w283,w262,w3,w284,w237,w276],[w282,w262,w3,w21,w237,w277],[w238,w0,w21,w237,w281,w253],[w238,w261,w0,w21,w237,w281],[w0,w284,w237,w248,w276,w281],[w0,w284,w225,w237,w281,w252],[w0,w3,w284,w237,w281,w277],[w238,w0,w284,w237,w276,w253],[w296,w238,w0,w284,w237,w276],[w282,w238,w0,w21,w237,w253],[w287,w21,w225,w237,w276,w252],[w283,w320,w0,w21,w237,w252],[w283,w0,w21,w326,w237,w252],[w283,w238,w0,w284,w237,w252],[w238,w261,w0,w284,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 46 [13064919823249304492,6120703861546793918,6911824159943106283,18353775208859696827,17748423352534843361,50367644478413668]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w282,w238,w0,w284,w225,w252],[w283,w238,w0,w21,w285,w252],[w283,w286,w238,w0,w21,w252],[w282,w238,w261,w0,w21,w237],[w282,w238,w261,w0,w21],[w238,w0,w310,w284,w237,w276],[w238,w288,w0,w338],[w262,w21,w237,w281,w252],[w288,w262,w3,w237,w276,w281],[w282,w262,w3,w21,w237,w281],[w238,w288,w262,w237,w276,w252],[w282,w238,w262,w21,w237,w252],[w238,w288,w262,w370,w237,w276],[w282,w238,w288,w262,w3,w276],[w0,w21,w326,w237,w281,w252],[w238,w288,w0,w237,w281,w252],[w282,w238,w288,w0,w3,w281],[w282,w238,w288,w0,w252],[w238,w288,w0,w285,w276,w252],[w238,w0,w21,w303,w237,w252],[w282,w238,w0,w21,w285,w252],[w238,w3,w21,w237,w256,w276],[w8,w254,w237,w248,w371,w276],[w8,w254,w250,w237,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 73 [12895845444800934353,9435347668273709873,1578988655202263403,13383677312250027358,14048341526023221977,13094285991185506283,1279851076702421749,12759216984866626845,7328965519268597521,91]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w296,w0,w8,w284,w237,w277],[w0,w8,w284,w255,w248,w276],[w282,w0,w8,w284,w225,w253],[w282,w0,w317,w284,w225,w252],[w282,w288,w0,w317,w225,w252],[w0,w372,w317,w21,w225,w252],[w282,w308,w0,w317,w21,w225],[w271,w21,w225,w237,w276,w252],[w283,w0,w21,w274,w237,w252],[w261,w0,w21,w274,w237,w276],[w271,w21,w274,w237,w276,w252],[w0,w21,w274,w237,w252,w272],[w0,w290,w21,w274,w237,w276],[w289,w0,w21,w274,w237,w252],[w320,w0,w21,w274,w237,w276],[w291,w0,w290,w225,w237,w272],[w291,w0,w21,w237,w257,w276],[w259,w291,w0,w21,w225,w276],[w282,w291,w0,w290,w21,w225],[w282,w8,w21,w254,w225,w252],[w282,w8,w284,w254,w225,w252],[w0,w8,w284,w225,w255,w252],[w282,w261,w0,w8,w284,w225],[w270,w0,w225,w237,w252,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 37 [12391585880703977457,9158942919373617679,18140314517134635445,1974823762082730781,9217719894012932575,10800795988727]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w0,w8,w237,w257,w252,w272],[w259,w0,w8,w225,w252,w272],[w8,w21,w225,w237,w256,w252],[w8,w21,w225,w256,w252],[w282,w8,w21,w373,w225,w252],[w282,w0,w8,w21,w257,w252],[w8,w21,w225,w237,w292,w252],[w261,w287,w21,w225,w237,w276],[w261,w0,w265,w225,w237,w276],[w0,w8,w3,w284,w255,w277],[w374,w3,w284,w237,w276,w277],[w375,w0,w284,w237,w276,w253],[w8,w3,w284,w225,w292,w276],[w0,w332,w310,w284,w237,w276],[w0,w8,w310,w284,w255,w276],[w294,w376,w21,w237,w276,w277],[w294,w8,w313,w237,w276,w277],[w294,w8,w21,w316,w276,w277],[w296,w294,w8,w21,w237,w277],[w296,w0,w376,w21,w237,w277],[w295,w0,w313,w237,w276,w277],[w296,w295,w0,w21,w237,w277],[w293,w0,w8,w276,w277,w253],[w296,w0,w8,w313,w237,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 57 [5448559965473905563,13391259888902025695,15695588658435971550,7768352882959959497,18238363219102885873,13242752925894998001,3593727896143656902,7142134178628890933,405983]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w296,w0,w8,w21,w316,w277],[w296,w286,w0,w8,w21,w277],[w254,w237,w248,w371,w276],[w254,w225,w250,w237,w248,w276],[w254,w250,w237,w248,w276],[w284,w254,w237,w248,w276,w277],[w283,w284,w254,w237,w248,w276],[w284,w254,w225,w237,w276,w253],[w296,w284,w254,w225,w237,w276],[w0,w254,w250,w237,w248,w276],[w0,w250,w237,w248,w276,w298],[w0,w284,w237,w248,w276,w377],[w350,w0,w284,w237,w248,w276],[w0,w284,w250,w237,w276,w253],[w296,w0,w284,w250,w237,w276],[w0,w284,w237,w248,w298,w277],[w0,w284,w225,w237,w298,w253],[w282,w0,w284,w237,w248,w277],[w296,w0,w284,w237,w277],[w0,w284,w297,w237,w248,w276],[w0,w284,w255,w237,w248,w276],[w0,w284,w255,w248,w276],[w282,w0,w284,w225,w237,w253],[w21,w254,w225,w237,w252,w378]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 56 [16959396167649050899,17960089623474183147,17706042491949505483,17319553334792678291,18238663585265086949,963508625383251965,1085063018495838192,3773]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w282,w21,w254,w225,w237,w252],[w379,w0,w21,w225,w237,w252],[w380,w0,w225,w237,w252,w272],[w254,w225,w250,w237,w276,w252],[w380,w254,w225,w237,w276,w252],[w284,w254,w225,w237,w252,w378],[w381,w284,w254,w225,w237,w252],[w284,w254,w382,w225,w237,w252],[w284,w254,w237,w276,w252,w277],[w283,w284,w254,w225,w237,w252],[w283,w284,w254,w237,w276,w252],[w261,w284,w254,w225,w237,w276],[w284,w254,w225,w383,w237,w252],[w282,w284,w254,w225,w237,w252],[w0,w225,w250,w237,w252,w298],[w283,w0,w284,w250,w237,w252],[w350,w0,w284,w225,w237,w252],[w384,w225,w237,w252,w298],[w0,w284,w225,w237,w252,w378],[w379,w0,w284,w225,w237,w252],[w380,w0,w225,w237,w252,w298],[w261,w0,w284,w225,w237,w298],[w0,w284,w297,w225,w237,w252],[w0,w284,w225,w255,w237,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 58 [13824284213974250987,16130765980519432158,4746771003906895937,9195077137783846386,16999783533046054585,9157772862344314159,16131851781841867033,6705296709731210452,79172798193]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w0,w284,w225,w255,w252],[w283,w261,w0,w284,w237,w252],[w261,w0,w284,w225,w237,w338],[w282,w261,w0,w284,w225,w237],[w282,w0,w284,w225,w285,w252],[w282,w288,w0,w225,w285,w252],[w0,w237,w257,w252,w272],[w259,w0,w225,w237,w252,w272],[w286,w0,w290,w225,w237,w272],[w0,w290,w225,w303,w237,w252],[w0,w21,w225,w385,w237,w252],[w21,w225,w303,w237,w256,w252],[w21,w225,w237,w256,w252],[w282,w21,w373,w225,w237,w252],[w0,w21,w237,w257,w280,w252],[w308,w0,w21,w237,w257,w276],[w282,w0,w21,w237,w257,w252],[w286,w0,w21,w237,w257,w276],[w286,w259,w0,w21,w225,w276],[w282,w286,w0,w290,w21,w225],[w21,w225,w255,w237,w292,w252],[w21,w225,w237,w292,w252],[w261,w0,w21,w255,w237,w252],[w0,w21,w225,w255,w285,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 98 [1654185140912707487,13462615316852044513,1909260270248392649,17002635720537141659,12247996532434198463,16942186857861347855,16938524122260778987,9217589699814572511,3246516011634966203,17992222397638696095,17419852007300054944,2809048468045733686,13335082826753711851,900459193038270955]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w286,w0,w21,w225,w255,w252],[w283,w261,w0,w21,w285,w237],[w263,w0,w21,w225,w237,w252],[w283,w0,w265,w225,w237,w252],[w0,w372,w21,w225,w285,w252],[w282,w308,w0,w21,w225,w285],[w386,w3,w21,w254,w237,w276],[w282,w3,w21,w254,w237,w277],[w3,w21,w254,w255,w237,w276],[w3,w254,w250,w237,w276,w277],[w283,w3,w254,w250,w237,w276],[w387,w284,w254,w225,w237,w276],[w3,w388,w254,w225,w237,w276],[w389,w284,w254,w225,w237,w276],[w3,w284,w254,w299,w237,w276],[w386,w3,w284,w254,w237,w276],[w390,w284,w254,w225,w237,w276],[w3,w300,w254,w225,w237,w276],[w3,w284,w254,w391,w237,w276],[w3,w284,w392,w254,w237,w276],[w3,w284,w301,w254,w225,w276],[w284,w254,w225,w237,w393,w276],[w3,w254,w225,w275,w237,w276],[w3,w284,w225,w237,w251,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 34 [9580147196200715505,11498804473199095579,17703862090646640381,13095834311450157853,4746612978741015998,391447967153]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w302,w3,w284,w254,w225,w276],[w283,w3,w284,w254,w237,w277],[w284,w254,w237,w276,w277,w253],[w3,w284,w254,w383,w237,w277],[w282,w3,w284,w254,w237,w277],[w310,w284,w254,w225,w237,w276],[w3,w297,w254,w225,w237,w276],[w3,w284,w254,w225,w255,w276],[w283,w310,w284,w254,w237,w276],[w283,w3,w297,w254,w237,w276],[w283,w3,w284,w254,w255,w276],[w3,w284,w254,w255,w237,w276],[w394,w284,w254,w225,w237,w276],[w284,w254,w225,w237,w395,w276],[w3,w284,w225,w237,w256,w276],[w0,w396,w284,w250,w237,w276],[w0,w3,w250,w237,w298,w277],[w350,w0,w3,w284,w237,w277],[w0,w310,w284,w250,w237,w276],[w0,w3,w284,w250,w255,w276],[w384,w3,w237,w298,w277],[w386,w0,w3,w284,w237,w276],[w0,w284,w237,w298,w277,w253],[w0,w284,w237,w338,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 57 [18353776446775713627,8058617303030033257,13073802351479158192,18338476319043446517,7420330253127077796,6847086822005889883,2232966233631596318,18301816286365375323,635361]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w0,w3,w284,w297,w237,w277],[w0,w3,w284,w255,w237,w277],[w0,w3,w284,w255,w277],[w294,w3,w284,w237,w276,w277],[w312,w0,w3,w237,w276,w277],[w294,w284,w237,w276,w277,w253],[w0,w284,w237,w276,w377,w253],[w0,w311,w237,w276,w277,w253],[w312,w0,w237,w276,w277,w253],[w282,w0,w284,w237,w277,w253],[w296,w0,w284,w237,w277,w253],[w3,w284,w225,w237,w292,w276],[w3,w284,w225,w255,w292,w276],[w0,w310,w284,w297,w237,w276],[w0,w310,w284,w255,w237,w276],[w0,w310,w284,w255,w276],[w0,w3,w284,w297,w255,w276],[w3,w306,w225,w237,w256,w276],[w307,w3,w21,w237,w256,w276],[w294,w313,w237,w276,w277],[w294,w21,w316,w237,w276,w277],[w296,w294,w21,w237,w277],[w313,w314,w237,w276,w277,w253],[w293,w0,w237,w276,w277,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 74 [63451009584728399,14194026517020797424,12857712044823543761,7807848604151810549,13255707372576309473,9005508889772036443,4358425043672005692,1426435775737536316,14317735825720982449,40381761927032599]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w286,w0,w313,w237,w276,w277],[w296,w0,w313,w237,w277],[w296,w0,w21,w316,w237,w277],[w0,w265,w237,w276,w277,w253],[w296,w286,w0,w21,w237,w277],[w397,w3,w21,w255,w237,w276],[w262,w8,w21,w248,w281,w277],[w262,w8,w21,w225,w281,w253],[w291,w262,w21,w225,w281,w252],[w261,w262,w8,w21,w225,w281],[w238,w262,w330,w21,w248,w276],[w291,w262,w21,w225,w398,w252],[w302,w262,w8,w21,w225,w252],[w283,w238,w261,w262,w8,w21],[w8,w21,w225,w322,w323,w252],[w283,w262,w8,w21,w322,w252],[w324,w262,w8,w21,w225,w252],[w262,w8,w21,w225,w323,w253],[w399,w8,w21,w225,w323,w252],[w291,w262,w21,w225,w323,w252],[w261,w262,w8,w21,w225,w323],[w262,w21,w225,w316,w276,w252],[w283,w262,w317,w21,w225,w252],[w261,w262,w317,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 43 [17343099916296636353,13038321182046145805,12546883668701185777,13541106830389524031,12488309137914784699,439619868489263]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w291,w400,w262,w21,w225,w252],[w291,w262,w21,w225,w252,w272],[w401,w291,w262,w21,w225,w252],[w291,w262,w21,w382,w225,w252],[w283,w291,w262,w21,w225,w252],[w261,w291,w262,w21,w225,w276],[w262,w329,w8,w21,w225,w252],[w283,w261,w262,w8,w21,w252],[w283,w261,w262,w8,w21],[w320,w261,w262,w21,w225,w276],[w286,w261,w262,w21,w225,w276],[w291,w402,w21,w225,w281,w252],[w291,w0,w21,w229,w281,w252],[w291,w403,w0,w21,w225,w252],[w283,w287,w8,w21,w225,w252],[w283,w238,w0,w21,w316,w252],[w238,w261,w0,w21,w316,w276],[w238,w404,w0,w316,w276,w252],[w405,w238,w0,w21,w316,w252],[w286,w238,w0,w21,w316,w276],[w283,w238,w261,w0,w317,w21],[w283,w238,w261,w291,w0,w21],[w238,w302,w261,w0,w8,w21],[w238,w261,w264,w0,w8,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 63 [18060545629527914863,16986419957420928883,13539223174035076927,13527426792964221883,18356443027602139921,1598679253676662080,14324380525329731388,16498851348168539043,32829503]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w283,w320,w238,w261,w0,w21],[w283,w286,w238,w261,w0,w21],[w238,w261,w287,w21,w225,w276],[w238,w261,w0,w265,w225,w276],[w238,w262,w21,w248,w281,w277],[w238,w262,w21,w225,w281,w253],[w262,w21,w225,w326,w281,w252],[w238,w261,w262,w21,w225,w281],[w238,w21,w322,w248,w276,w323],[w238,w21,w225,w322,w323,w252],[w238,w3,w21,w322,w323,w277],[w238,w325,w262,w322,w248,w276],[w238,w262,w21,w248,w276,w406],[w324,w238,w262,w21,w248,w276],[w238,w262,w21,w322,w276,w253],[w296,w238,w262,w21,w322,w276],[w283,w238,w262,w21,w322,w252],[w238,w261,w262,w21,w322,w276],[w324,w238,w262,w21,w225,w252],[w238,w262,w310,w21,w322,w276],[w238,w21,w322,w323,w252],[w238,w325,w3,w322,w276,w323],[w324,w238,w3,w21,w322,w323],[w238,w325,w262,w322,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 66 [4107053323078007615,1992554844407140415,4569952284982767711,13525101071596172988,13382077251356181494,13541123055177942011,12877074778232639404,18353733983992724174,8001611590924832656,184508421339]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w324,w238,w262,w21,w322,w252],[w238,w325,w262,w407,w322,w276],[w324,w238,w325,w262,w3,w276],[w238,w262,w21,w248,w323,w277],[w238,w262,w21,w225,w323,w253],[w262,w21,w225,w326,w323,w252],[w238,w399,w21,w225,w323,w252],[w238,w261,w262,w21,w225,w323],[w238,w302,w262,w21,w248,w276],[w238,w262,w329,w21,w248,w276],[w283,w320,w262,w21,w225,w252],[w262,w21,w225,w326,w252,w272],[w401,w262,w21,w225,w326,w252],[w262,w21,w382,w225,w326,w252],[w283,w262,w21,w225,w326,w252],[w261,w262,w21,w225,w326,w276],[w238,w302,w262,w21,w225,w252],[w302,w262,w21,w225,w252],[w238,w262,w329,w21,w225,w252],[w283,w238,w261,w262,w21,w252],[w283,w238,w261,w262,w21],[w328,w302,w262,w3,w225,w276],[w238,w0,w225,w408,w252,w272],[w402,w21,w225,w326,w281,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 74 [12661571309662071739,14946227447357945522,3414566607146630066,5544636888635784895,1129400150480105245,16954642404327802612,14982137562201696798,13650335458942481397,17508797689751362299,17703965414712389935,74]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w0,w21,w326,w229,w281,w252],[w403,w0,w21,w225,w326,w252],[w283,w238,w287,w21,w225,w252],[w238,w260,w0,w21,w225,w252],[w320,w302,w0,w21,w225,w252],[w302,w0,w21,w225,w326,w252],[w283,w238,w261,w0,w21,w326],[w328,w238,w302,w0,w225,w252],[w238,w302,w261,w0,w21,w252],[w238,w302,w261,w0,w21],[w238,w261,w264,w0,w21],[w341,w330,w331,w225,w248,w276],[w0,w341,w330,w250,w248,w276],[w0,w8,w21,w274,w316,w276],[w0,w8,w316,w371,w252,w272],[w261,w404,w0,w8,w316,w276],[w283,w261,w0,w8,w21,w316],[w405,w261,w0,w8,w21,w316],[w271,w317,w8,w21,w225,w276],[w0,w332,w268,w21,w225,w252],[w0,w8,w268,w21,w225,w338],[w283,w261,w0,w8,w268,w21],[w283,w261,w0,w317,w330,w21],[w283,w317,w269,w21,w225,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 76 [4392037638444855164,17421888970579767612,4337832648948796746,12953409231666376508,4324568089832913851,1277820750150693775,4473131471816407995,13937629022897213275,1697658475144907510,162506927]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w283,w261,w0,w332,w317,w21],[w261,w271,w8,w21,w274,w276],[w271,w8,w21,w225,w398,w252],[w289,w271,w8,w21,w225,w252],[w320,w271,w8,w21,w225,w276],[w271,w409,w21,w225,w276,w252],[w271,w410,w21,w225,w276,w252],[w400,w271,w8,w21,w225,w252],[w411,w271,w8,w21,w225,w252],[w271,w412,w8,w21,w225,w276],[w271,w8,w21,w225,w252,w272],[w401,w271,w8,w21,w225,w252],[w271,w8,w290,w21,w225,w276],[w271,w8,w21,w382,w225,w252],[w283,w271,w8,w21,w225,w252],[w261,w271,w8,w21,w225,w276],[w0,w8,w290,w225,w274,w272],[w270,w0,w21,w225,w274,w276],[w283,w261,w0,w8,w21,w274],[w289,w261,w0,w8,w21,w274],[w0,w413,w8,w225,w252,w272],[w334,w8,w21,w225,w276,w252],[w414,w0,w8,w290,w225,w276],[w291,w415,w21,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 45 [15478778409506240399,4115711560518708209,2114754436819703759,17695169728326005937,8018643574019029277,14941006217403757022,17767227870284961784,12464502769656426380,155]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w335,w291,w0,w8,w290,w225],[w270,w336,w291,w0,w225,w276],[w283,w336,w291,w0,w8,w290],[w270,w291,w0,w225,w272],[w291,w0,w8,w225,w257,w272],[w291,w0,w21,w225,w273,w276],[w283,w270,w291,w0,w21,w225],[w283,w291,w0,w8,w21,w257],[w291,w0,w8,w21,w416,w225],[w417,w0,w330,w21,w225,w252],[w417,w0,w8,w21,w225,w338],[w283,w337,w8,w21,w225,w252],[w283,w291,w269,w21,w225,w252],[w418,w415,w21,w225,w276,w252],[w335,w270,w0,w8,w225,w252],[w283,w270,w336,w0,w8,w252],[w0,w8,w225,w273,w252,w272],[w261,w270,w0,w8,w225,w272],[w270,w0,w8,w419,w225,w252],[w261,w0,w8,w257,w272],[w0,w8,w225,w304,w257,w252],[w8,w290,w225,w339,w252],[w8,w21,w225,w420,w252],[w261,w0,w421,w8,w225,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 94 [13614588173571624779,10156398748132904347,13768287530492194092,9867874621472618939,10090910874918255567,1881924797335708127,11222109046969179050,7907420397098834863,17418917386079992876,14960139632518314525,11357249339522269468,15052090819576316385,3178349220865623497]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w261,w8,w21,w225,w420],[w283,w8,w21,w373,w422,w252],[w8,w21,w373,w423,w225,w252],[w0,w8,w424,w21,w257,w276],[w340,w8,w290,w21,w225,w276],[w8,w330,w269,w21,w225,w252],[w332,w330,w269,w21,w225,w252],[w330,w269,w21,w225,w252],[w0,w341,w332,w330,w225,w252],[w261,w0,w332,w330,w21,w252],[w0,w341,w342,w330,w225,w252],[w283,w341,w330,w331,w225,w252],[w283,w0,w341,w330,w250,w252],[w283,w261,w0,w341,w330,w252],[w283,w261,w0,w425,w330,w21],[w283,w0,w426,w330,w225,w252],[w8,w269,w427,w21,w225,w252],[w283,w261,w8,w269,w21,w252],[w332,w269,w427,w21,w225,w252],[w283,w343,w269,w21,w225,w252],[w283,w428,w269,w21,w225,w252],[w283,w261,w332,w269,w21,w252],[w283,w332,w344,w21,w225,w252],[w283,w261,w0,w343,w332,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 62 [1025780286001802605,2160795281949200828,13742665804083330272,13540936126980414718,2132720062742515470,18355460082880909291,18063779400702999450,8060026680359132662,15]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w320,w264,w0,w8,w21,w225],[w286,w264,w0,w8,w21,w225],[w321,w261,w8,w21,w225],[w260,w261,w0,w8,w21,w225],[w283,w261,w287,w8,w21,w225],[w263,w261,w0,w8,w21,w225],[w283,w261,w0,w8,w265,w225],[w0,w429,w8,w21,w225,w276],[w320,w340,w8,w21,w225,w276],[w430,w340,w8,w21,w225,w276],[w431,w294,w8,w313,w276,w277],[w296,w431,w294,w8,w21,w277],[w294,w8,w313,w257,w276,w277],[w8,w314,w257,w276,w277,w253],[w296,w8,w313,w314,w225,w277],[w296,w0,w8,w313,w257,w277],[w341,w330,w269,w3,w225,w276],[w341,w330,w331,w310,w225,w276],[w0,w341,w330,w310,w250,w276],[w342,w330,w331,w3,w225,w276],[w283,w330,w331,w3,w250,w276],[w330,w331,w3,w225,w250,w276],[w341,w330,w331,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 153) (nx := stop_x_4) (decHints stop_P 68 [12700147590201323647,14902336237471865787,17652909562144212179,12966920214310641595,17550503687248867455,8898017522229469180,2301585129358037471,16071929774329958879,17707537303835901857,10356296280905060280,3949524042]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ (stop_d_5_3 ++ stop_d_5_4))) ++ ((stop_d_5_5 ++ (stop_d_5_6 ++ stop_d_5_7)) ++ (stop_d_5_8 ++ (stop_d_5_9 ++ stop_d_5_10)))) ++ (((stop_d_5_11 ++ stop_d_5_12) ++ (stop_d_5_13 ++ (stop_d_5_14 ++ stop_d_5_15))) ++ ((stop_d_5_16 ++ (stop_d_5_17 ++ stop_d_5_18)) ++ (stop_d_5_19 ++ (stop_d_5_20 ++ stop_d_5_21)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 (LevelN_append stop_l_5_3 stop_l_5_4))) (LevelN_append (LevelN_append stop_l_5_5 (LevelN_append stop_l_5_6 stop_l_5_7)) (LevelN_append stop_l_5_8 (LevelN_append stop_l_5_9 stop_l_5_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_11 stop_l_5_12) (LevelN_append stop_l_5_13 (LevelN_append stop_l_5_14 stop_l_5_15))) (LevelN_append (LevelN_append stop_l_5_16 (LevelN_append stop_l_5_17 stop_l_5_18)) (LevelN_append stop_l_5_19 (LevelN_append stop_l_5_20 stop_l_5_21)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 527 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w291,w8,w290,w18,w225,w276],[w8,w193,w21,w225,w237,w248,w276],[w8,w193,w21,w225,w237,w276,w252],[w288,w8,w193,w3,w225,w276],[w8,w193,w3,w21,w237,w276,w277],[w283,w8,w193,w3,w21,w237,w276],[w282,w8,w193,w3,w21,w225,w276],[w193,w3,w21,w225,w237,w346,w276],[w193,w3,w21,w225,w237,w276,w345],[w193,w21,w225,w237,w248,w276],[w193,w21,w225,w237,w276,w252],[w288,w193,w3,w225,w237,w276],[w288,w193,w3,w225,w276],[w193,w3,w21,w237,w276,w277],[w283,w193,w3,w21,w237,w276],[w282,w193,w3,w21,w225,w237,w276],[w238,w193,w21,w225,w248,w276],[w238,w193,w21,w225,w276,w252],[w8,w3,w21,w432,w225,w276],[w8,w193,w245,w21,w225,w276],[w8,w193,w21,w225,w248,w276,w433],[w8,w3,w21,w225,w346,w276,w345],[w8,w193,w21,w225,w346,w248,w276],[w8,w193,w21,w225,w346,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 295 [13143432320995007245,1124663427023829433,17786643536550797562,3408183038943079072,14167279658736589893,14649282473187658569,14829725536200539316,3443946457701774772,13024778591279990197,1106578929268855029,6623421374045998542,16046694550337612779,13465409619656297930,6583042489180928686,1034592937721990212,2098091511710993372,11298383348581002052,15856290332675949726,5479838462553905932,2223736148882873564,15842256175867124571,13028550564077575915,15806327885255325109,1081122687399386075,4897434091402620604,13836670685757652971,12591701438954005946,12820271609608318410,13599358971862233321,11293562004830533053,14676305116525345977,18281727933302595594,18070049931276340260,1213088631408164]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w434,w8,w193,w3,w225,w346,w276],[w8,w193,w3,w21,w346,w276,w277],[w283,w8,w193,w3,w21,w346,w276],[w8,w193,w3,w21,w225,w276,w435],[w347,w8,w193,w3,w21,w225,w276],[w8,w193,w436,w21,w225,w276],[w8,w193,w21,w225,w248,w276,w345],[w8,w193,w21,w225,w345,w252],[w8,w193,w3,w21,w225,w345,w277],[w8,w193,w21,w248,w276,w277],[w283,w8,w193,w21,w248,w276],[w8,w193,w21,w225,w276,w253],[w296,w8,w193,w21,w225,w276],[w348,w8,w193,w225,w276,w252],[w283,w8,w193,w21,w225,w252],[w261,w8,w193,w21,w225,w276],[w330,w193,w3,w21,w225,w276],[w8,w193,w349,w3,w21,w225,w276],[w8,w193,w310,w21,w225,w276],[w0,w8,w21,w250,w237,w248,w276],[w0,w21,w250,w237,w248,w276],[w238,w0,w21,w250,w248,w276],[w238,w336,w0,w3,w250,w276],[w238,w0,w21,w250,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 262 [13092896344740990011,25715296015022531,14569123199111073126,5759238247329885898,17361037702485429954,15451322156473454501,6911618445502948083,13096104584473327202,11741199507890688005,16937401495060352491,16938353668402275853,5497951758652139243,14829991008634889963,5497882408565130445,14181469430069652459,989925415834034420,2215402593313012749,11298331808476488177,2115384507545459915,16552487420686048747,13092208967765352449,16209214502302932997,4511029398663202,144161427872145715,1155648335052167950,4903857887144698163,16260867810239027969,9435289275461192112,2857693409]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w238,w0,w3,w250,w276,w272],[w238,w0,w3,w21,w250,w276,w377],[w350,w238,w0,w3,w21,w250,w276],[w0,w8,w21,w250,w248,w276,w433],[w336,w0,w8,w250,w248,w276],[w437,w0,w8,w250,w248,w276],[w0,w8,w250,w248,w276,w272],[w0,w8,w21,w250,w248,w276,w377],[w350,w0,w8,w21,w250,w248,w276],[w0,w8,w21,w250,w276,w253],[w296,w0,w8,w21,w250,w276],[w0,w8,w225,w250,w252,w272],[w283,w0,w8,w21,w250,w252],[w350,w0,w8,w21,w225,w250,w252],[w350,w0,w8,w21,w225,w252],[w0,w8,w3,w250,w272,w277],[w0,w8,w3,w225,w275,w250,w276],[w0,w8,w3,w21,w346,w276,w277],[w438,w0,w8,w3,w21,w276,w277],[w0,w8,w3,w21,w250,w280,w277],[w0,w8,w3,w21,w250,w276,w439],[w350,w0,w8,w3,w21,w250,w277],[w0,w8,w310,w21,w250,w276],[w0,w8,w3,w21,w229,w276,w377]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 214 [6850400482407219684,16166538716490294283,2188849547709587040,13867691584823299585,13862473307218398998,940719265073359375,1013540680675171423,940604645629302351,16245312756362168001,15086034096257856241,7010720026229059860,3399140463931755798,3319948839939591452,1383184657429090831,17442183313745849388,14608185364897611698,25617390233522625,12325794173958812012,51222669092273067,891478205968611135,16166530728573549483,14704253680499820225]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w440,w0,w8,w3,w21,w225,w276],[w0,w351,w8,w3,w21,w225,w276],[w350,w0,w8,w3,w21,w229,w276],[w0,w8,w21,w225,w237,w353,w252],[w0,w8,w3,w21,w237,w353,w277],[w352,w0,w3,w21,w225,w237,w276],[w0,w21,w225,w237,w353,w252],[w0,w3,w21,w237,w353,w277],[w238,w0,w21,w225,w353,w252],[w0,w8,w21,w225,w353,w253],[w348,w0,w8,w225,w353,w252],[w261,w0,w8,w21,w225,w353],[w0,w8,w3,w21,w229,w353,w277],[w352,w0,w8,w3,w21,w225,w277],[w84,w0,w8,w225,w248,w276],[w84,w0,w8,w225,w276,w252],[w336,w0,w109,w8,w237,w248,w276],[w0,w109,w8,w225,w237,w252,w272],[w282,w0,w109,w8,w21,w225,w252],[w0,w109,w8,w3,w237,w272,w277],[w354,w0,w21,w225,w237,w276,w252],[w0,w109,w225,w237,w252,w272],[w282,w0,w109,w21,w225,w237,w252],[w0,w109,w3,w237,w272,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 196 [1202661943731044155,6338747298616904567,3594210783254630829,8574872382581186067,14610147856608193058,18163354921126704474,1213640595718855615,2167573677018763571,13912496595268256013,13811144998001908679,11651111399439702795,12684870352674425676,3407840957546827286,7739422051727161013,12474430907550100397,1693105080609257087,6986685471194682794,1536003452170931803,1071601]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w0,w109,w3,w225,w303,w237,w276],[w282,w0,w109,w3,w21,w237,w277],[w238,w354,w0,w21,w225,w276,w252],[w238,w0,w109,w225,w252,w272],[w8,w3,w21,w441,w432,w225,w276],[w0,w109,w442,w225,w248,w276],[w0,w109,w8,w225,w272,w253],[w0,w342,w8,w21,w248,w276],[w336,w354,w0,w8,w225,w276,w252],[w354,w0,w8,w225,w252,w272],[w283,w354,w0,w8,w21,w225,w252],[w0,w109,w442,w225,w276,w252],[w335,w0,w109,w8,w225,w252],[w0,w109,w8,w443,w225,w276],[w283,w336,w0,w109,w8,w252],[w261,w0,w109,w8,w225,w272],[w0,w109,w8,w419,w225,w252],[w0,w342,w8,w21,w225,w252],[w0,w444,w445,w3,w225,w276],[w0,w8,w445,w446,w225,w276],[w0,w109,w8,w442,w446,w225,w276],[w0,w109,w442,w446,w225,w276],[w0,w109,w442,w3,w276,w277],[w283,w0,w109,w442,w3,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 326 [16166224462343167835,11196826029453431792,7753810542125691291,10444156564869442459,13128520245868425627,16212044740423200281,93250741049445211,15335155911548037905,1211774303579738320,12745205434535709965,17960081260698349573,16585646144736746699,13381938178369705681,17734162218448240857,14180378153551935123,12803928057093337268,5466326833501507760,7256625083273318219,17371708338682470646,13928592118392635168,7764505631208550580,5626333701119625998,18141309304362961740,3227939704364813344,13577152672541248812,3322462325382925675,5425449322815528349,13591034754519323037,5553426584187482593,2373644725005640013,11260228418705994515,13838237065710095104,17982885729025431817,13020105194503511264,1012009125263314688,7782321040326320145,3595]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w109,w8,w3,w225,w339,w276],[w0,w218,w284,w225,w237,w276],[w0,w8,w21,w225,w447],[w53,w0,w8,w225,w363,w252],[w53,w0,w8,w448,w225,w276,w252],[w3,w21,w441,w432,w225,w237,w276],[w53,w3,w254,w225,w237,w276],[w0,w8,w449,w225,w252,w272],[w0,w8,w449,w225,w272],[w53,w291,w0,w8,w225,w252,w272],[w8,w3,w21,w225,w278,w276,w279],[w78,w8,w21,w225,w278,w248,w276],[w78,w8,w21,w225,w278,w276,w252],[w78,w8,w3,w21,w278,w276,w277],[w283,w78,w8,w3,w21,w278,w276],[w78,w8,w3,w21,w225,w276,w450],[w355,w78,w8,w3,w21,w225,w276],[w78,w8,w451,w21,w225,w276],[w78,w8,w21,w225,w248,w276,w279],[w78,w8,w21,w225,w279,w252],[w78,w8,w3,w21,w225,w279,w277],[w356,w78,w8,w3,w21,w225,w276],[w78,w21,w225,w237,w248,w276],[w78,w21,w225,w237,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 234 [7634001719570584032,1253689662439161873,1433466200008835332,12258317831662083521,7354795436265918113,1036356840794557195,4925753879753307568,16977334111521430475,882084565090081691,15910069368367344452,7411881682663136476,12759482505747208977,16248666596987245028,11225237437502645425,3335828195570344236,13645811981160146097,5541108144484044485,9189593681715186047,17036771824770138121,17707808144824004822,15416084053522113309,14776061599681408236,6936071036925697742,12686132035226164214,6557505909577593301,18135183285167386639,17298321006111955867,1972992]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w78,w3,w21,w237,w276,w277],[w283,w78,w3,w21,w237,w276],[w238,w78,w21,w225,w248,w276],[w238,w78,w21,w225,w276,w252],[w78,w8,w21,w248,w276,w277],[w283,w78,w8,w21,w248,w276],[w78,w8,w21,w225,w276,w253],[w296,w78,w8,w21,w225,w276],[w283,w78,w8,w21,w225,w252],[w261,w78,w8,w21,w225,w276],[w78,w357,w8,w3,w21,w225,w276],[w78,w8,w310,w21,w225,w276],[w0,w21,w359,w237,w248,w276],[w0,w21,w359,w237,w276,w252],[w0,w3,w21,w359,w237,w276,w452],[w0,w3,w21,w237,w276,w452],[w358,w0,w3,w21,w359,w237,w276],[w358,w0,w3,w21,w237,w276],[w283,w0,w8,w21,w359,w252],[w261,w0,w8,w21,w359,w276],[w358,w0,w8,w21,w225,w359,w252],[w358,w0,w8,w21,w225,w252],[w0,w8,w3,w21,w278,w276,w277],[w360,w0,w8,w3,w21,w276,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 260 [6582856311392434944,18112346502918896635,122072182984281856,68030863382795696,11176556660094144347,5592233790858531227,17005621995744792397,6582967744284594156,220495770017328364,67783586448404752,17355682007335620623,16145141936903556466,5538543595739684337,9796954020300248652,13568586723466415693,16569055019391520013,67571294607896591,12682490454844710588,6561026610770109877,3611916734718214235,1527021203533676051,2168414920685919729,2864924741076480507,5557354947693909954,5570127444204040673,7766660635311682017,16247281494374015246,3391845898266989302,2065933089912919805,12388554018516832540,60587]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w0,w8,w3,w21,w359,w280,w277],[w0,w8,w3,w21,w359,w276,w439],[w358,w0,w8,w3,w21,w359,w277],[w0,w8,w3,w21,w229,w276,w452],[w453,w0,w8,w3,w21,w225,w276],[w0,w361,w8,w3,w21,w225,w276],[w358,w0,w8,w3,w21,w229,w276],[w0,w21,w225,w237,w363,w252],[w0,w3,w21,w237,w363,w277],[w238,w0,w21,w225,w363,w252],[w0,w8,w21,w225,w363,w253],[w261,w0,w8,w21,w225,w363],[w0,w8,w3,w21,w229,w363,w277],[w362,w0,w8,w3,w21,w225,w277],[w0,w448,w21,w225,w237,w276,w252],[w454,w0,w3,w21,w237,w276],[w238,w0,w448,w21,w225,w276,w252],[w283,w0,w8,w448,w21,w225,w252],[w454,w0,w8,w21,w225,w252],[w364,w0,w455,w21,w237,w276],[w0,w455,w284,w225,w237,w276],[w0,w3,w284,w237,w276,w456],[w282,w0,w3,w21,w237,w456],[w367,w0,w3,w21,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 210 [15065225892907989852,4590042223599530449,5765165104600797409,1089327614893077029,1382907680494943261,13236326755314827201,13551563485379498199,16266083195433193916,9942455601722522448,1130651360443834933,1501056309764955189,6779273233309545265,4923879443911093180,4923842747744594715,4900167156272988352,12824866630083363841,2284821524337656911,13065247617731755093,31]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w0,w3,w21,w457,w237,w276],[w364,w365,w8,w3,w21,w225,w276],[w365,w8,w3,w21,w225,w276],[w364,w0,w8,w21,w248,w276],[w364,w365,w8,w3,w21,w276],[w364,w0,w8,w3,w21,w276,w366],[w367,w364,w0,w8,w3,w21,w276],[w364,w0,w8,w21,w276,w252],[w364,w365,w3,w21,w225,w237,w276],[w364,w0,w21,w237,w248,w276],[w364,w0,w3,w284,w225,w276],[w364,w365,w3,w21,w225,w276],[w0,w458,w284,w237,w248,w276],[w364,w0,w3,w21,w237,w276,w366],[w0,w3,w21,w237,w276,w366],[w367,w364,w0,w3,w21,w237,w276],[w364,w0,w21,w237,w276,w252],[w288,w364,w0,w3,w276],[w0,w458,w284,w237,w276,w252],[w282,w0,w458,w21,w237,w252],[w0,w458,w21,w285,w237,w276,w252],[w262,w8,w21,w225,w237,w248,w276],[w262,w8,w21,w225,w237,w276,w252],[w288,w262,w8,w3,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 309 [64232717191686980,12878827772580876832,12876562902939777426,17489362675341964987,2164572623648992153,9154705522085127475,12455773339287354362,17590485821394963103,12922721374455165483,3112921522418422177,3611889867726803423,3674966994319312211,2198966838235181285,12804044962562886468,13524315958938874945,195268573759516898,1274548383966272347,12746730720311972064,5961533888058602783,6248376907148243324,230164415766403867,16221432726916301888,1950306792947966385,12889613368836201246,2284850493771159985,1953248439207933265,6601056713866287996,13027214682311334826,12991966507869883580,14649282473187658572,6623558770953509723]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w262,w8,w3,w21,w237,w276,w277],[w283,w262,w8,w3,w21,w237,w276],[w282,w262,w8,w3,w21,w225,w276],[w0,w8,w21,w237,w248,w276,w281],[w0,w8,w21,w225,w237,w281,w252],[w0,w8,w3,w21,w237,w281,w277],[w282,w238,w0,w8,w21,w248,w276],[w238,w0,w8,w21,w237,w276,w253],[w296,w238,w0,w8,w21,w237,w276],[w283,w238,w0,w8,w21,w237,w252],[w238,w261,w0,w8,w21,w237,w276],[w282,w238,w0,w8,w21,w225,w252],[w238,w0,w8,w310,w21,w237,w276],[w262,w3,w21,w225,w237,w276,w281],[w238,w262,w21,w225,w237,w248,w276],[w238,w262,w21,w237,w248,w276],[w238,w262,w21,w225,w237,w276,w252],[w238,w288,w262,w3,w225,w237,w276],[w238,w288,w262,w3,w225,w276],[w238,w262,w3,w21,w237,w276,w277],[w283,w238,w262,w3,w21,w237,w276],[w238,w262,w3,w21,w225,w276,w369],[w282,w238,w262,w3,w21,w225,w276],[w262,w3,w21,w225,w237,w276,w323]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 157 [11469361721607973751,1705511428413989548,9198799649320714791,11505346225327774395,18070685474157082300,12879365515575815127,11725866766866692530,1052482955666816955,6268341383571460575,3308909238721165647,14631340587460523631,12996057791713320436,16955688432304429900,11194641409267489627,6623558770953526107,11887228837245450319,17810429500850923258,16999397259677323225,3408644907]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w262,w21,w225,w237,w248,w276],[w262,w21,w225,w237,w276,w252],[w262,w3,w21,w237,w371,w276],[w336,w262,w3,w21,w237,w276],[w262,w3,w284,w225,w237,w276],[w288,w262,w3,w225,w237,w276],[w288,w262,w3,w225,w276],[w262,w3,w21,w237,w276,w277],[w283,w262,w3,w21,w237,w276],[w282,w262,w3,w21,w225,w237,w276],[w238,w0,w21,w237,w248,w276,w281],[w238,w0,w21,w225,w237,w281,w252],[w238,w0,w3,w21,w237,w281,w277],[w0,w21,w237,w248,w276,w281],[w459,w0,w21,w237,w276,w281],[w0,w21,w225,w237,w281,w252],[w0,w3,w284,w225,w237,w276,w281],[w0,w3,w21,w237,w281,w277],[w374,w3,w21,w225,w237,w276],[w375,w0,w21,w237,w248,w276],[w238,w0,w284,w225,w237,w248,w276],[w238,w0,w284,w225,w248,w276],[w238,w0,w284,w237,w248,w276],[w238,w288,w0,w237,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 420 [9163518107789830912,13504935646675985855,13168137987792071441,13522738680400508606,18010148606315314027,16977404956807458991,13219291047650433947,7714174554321632949,6578558074212107307,13384557127638174532,5025085780148335865,14631703594759293172,14671335998513417419,16952706911665200587,6582869350306016091,6848882510661573388,12737781514473418946,2737829805792604366,6623488123628919787,12722420920943837198,1942935889562744245,3124138233870297975,5722873361976732971,17810362529822260156,17462649040254528505,7130097178302578530,1328952180277984591,2484949060045419185,7715134615289410389,1271460387130284907,5828105372186359147,5995759780531877178,10346731734937336956,83581461526022146,12989070124097283360,16937557328543530429,5765366945904552823,13798841352120017717,13380224181268585221,6561199415285712309,17415895712744053659,1989183785422199576,2158825171369324977,12686951428063452037,1013786789693992961]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w238,w0,w21,w248,w276,w369],[w282,w238,w0,w21,w237,w248,w276],[w282,w238,w0,w21,w248,w276],[w238,w0,w21,w237,w276,w253],[w296,w238,w0,w21,w237,w276],[w320,w0,w21,w225,w237,w276,w252],[w0,w21,w225,w326,w237,w276,w252],[w238,w0,w284,w225,w237,w276,w252],[w238,w0,w284,w225,w276,w252],[w283,w238,w0,w21,w237,w252],[w238,w261,w0,w21,w237,w276,w252],[w238,w261,w0,w21,w237,w276],[w282,w238,w0,w21,w225,w237,w252],[w282,w238,w0,w21,w225,w252],[w238,w0,w21,w225,w285,w276,w252],[w286,w238,w0,w21,w225,w276,w252],[w238,w0,w446,w21,w237,w276],[w238,w0,w3,w284,w237,w276,w277],[w283,w238,w0,w3,w284,w237,w276],[w282,w238,w0,w3,w284,w225,w276],[w238,w459,w288,w0,w276],[w238,w0,w3,w21,w237,w252,w277],[w282,w238,w0,w3,w21,w237,w277],[w238,w0,w310,w21,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 357 [1951942862637020271,1712020647042554779,12912126580577160987,13072561412067139409,6210238562419037947,13046482891883818766,17659229114252337910,5745276885138550756,13524614603020680121,17379201553745961723,8950112882066750498,18397199055797214031,12761435229510123427,1089043845890027953,12905939041973803805,8046259295705185215,3401081641601661878,2170541213131801585,1417011536488428431,3535579413335653500,1949482235801752819,16263612121639629733,17662610654780919378,3874219720168139769,1024000678549697806,7715084510051086543,8948845067255276821,8571820899034528316,6134513587738140540,5767334540362853120,1160701615641921781,12970636274680154356,13093054961619281660,16263589099135678901,3594257339793116948,9359878720176936245,5917733426646634283,20533608132554757]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w262,w3,w21,w237,w276,w281],[w238,w262,w21,w237,w276,w252],[w238,w288,w262,w3,w237,w276],[w282,w238,w262,w3,w21,w237,w276],[w238,w0,w21,w237,w281,w252],[w238,w288,w0,w3,w237,w276,w281],[w282,w238,w0,w3,w21,w237,w281],[w0,w3,w21,w237,w281,w252],[w0,w3,w284,w237,w276,w281],[w288,w0,w3,w237,w276,w281],[w282,w0,w3,w21,w237,w281],[w375,w288,w0,w3,w237,w276],[w238,w0,w21,w326,w237,w276,w252],[w238,w0,w284,w237,w276,w252],[w238,w288,w0,w237,w276,w252],[w238,w0,w21,w237,w252,w272],[w282,w238,w0,w21,w237,w252],[w238,w0,w21,w285,w237,w276,w252],[w238,w0,w370,w21,w237,w276],[w238,w288,w460,w0,w3,w237,w276],[w238,w288,w0,w370,w237,w276],[w282,w238,w288,w0,w3,w276],[w238,w0,w3,w21,w303,w237,w276],[w461,w0,w21,w237,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 369 [12301286451048274756,3111209931184024308,8011242632803433079,17994918215997790891,5378651649778329629,12628849113887978587,17995462380065409459,3133502361022703645,8046996559525376975,12398927618867075755,12626460378863213342,17568303588268355394,15768222289242015836,8631464467185120594,17271667108076958791,17487723623351403520,6327474188713058705,1217188920244115317,6732618711385247252,2205633086121163187,16265235702056099099,16234053549811047921,16262811740257784241,1052450448842534672,1501055341924390225,4186007158702316365,11769332017944460283,12804245774088131791,6246240989316324113,1945573732258616819,16148502064508443483,1154526444831972112,13170128055083997953,2002917952215691537,1950442354191075355,1953254854995200785,194411830736283888,1968549886262719008,85]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w462,w0,w284,w225,w237,w248,w276],[w0,w463,w21,w237,w248,w276],[w0,w8,w284,w237,w248,w371,w276],[w0,w444,w21,w237,w248,w276],[w336,w0,w8,w284,w237,w248,w276],[w8,w21,w254,w225,w237,w248,w276],[w8,w284,w254,w225,w237,w248,w276],[w0,w8,w284,w250,w237,w248,w276],[w0,w8,w284,w237,w248,w276,w277],[w283,w0,w8,w284,w237,w248,w276],[w282,w0,w8,w284,w225,w248,w276],[w0,w8,w284,w225,w237,w276,w253],[w296,w0,w8,w284,w225,w237,w276],[w0,w8,w284,w225,w276,w253],[w296,w0,w8,w284,w225,w276],[w282,w0,w8,w21,w237,w248,w277],[w296,w0,w8,w21,w237,w277],[w0,w332,w21,w237,w248,w276],[w0,w8,w21,w255,w237,w248,w276],[w282,w0,w8,w21,w225,w237,w253],[w282,w0,w8,w21,w225,w253],[w288,w0,w317,w8,w225,w276,w252],[w282,w0,w317,w8,w21,w225,w252],[w0,w317,w284,w225,w237,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 202 [3459368905379391920,10011749364361968147,194411291659100315,16515544924307010080,13093580463446536240,11194788661859617529,12754365088534073243,17296830399287070985,2174982223653237100,16216632263529519535,940707861213548753,16245318587496425153,1233629223745319665,1850731314540559291,194411259695430430,16515544924307010080,14980368169887015472,12759228882904378134,14204288490170310598,478914071436207]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w288,w0,w317,w225,w237,w276,w252],[w0,w317,w21,w225,w237,w252,w272],[w283,w0,w317,w21,w225,w237,w252],[w261,w0,w317,w21,w225,w237,w276],[w282,w0,w317,w21,w225,w237,w252],[w282,w0,w317,w21,w225,w252],[w0,w21,w225,w274,w237,w276,w252],[w0,w21,w274,w237,w276,w252],[w291,w0,w21,w225,w237,w252,w272],[w291,w0,w290,w21,w225,w237,w276],[w283,w291,w0,w21,w225,w237,w252],[w261,w291,w0,w21,w225,w237,w276],[w282,w291,w0,w21,w225,w252],[w8,w21,w254,w225,w237,w276,w252],[w0,w8,w21,w225,w237,w252,w298],[w0,w8,w284,w225,w237,w252,w272],[w282,w0,w8,w284,w21,w225,w252],[w8,w284,w254,w225,w237,w276,w252],[w0,w8,w284,w225,w237,w252,w298],[w283,w0,w8,w284,w225,w237,w252],[w261,w0,w8,w284,w225,w237,w276],[w282,w0,w8,w284,w225,w252],[w283,w0,w8,w284,w225,w252],[w261,w0,w8,w284,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 226 [3432543024131995599,2160175580673947569,18183597894391025465,16139953260239461205,13245017998156613265,2519924382696545787,2098009987416931951,11309015512565004495,10375162501065789435,18073295068469538616,14920913403449423260,1952906307763675386,2157707735503535023,13814731102215680905,13957138762735669713,15550876516888715519,11664215194329530042,1636127275291356435,16073711358965422862,11235263986970047393,12473860446838713243,5700392683648432561,15121274530069328063,17415936945614950833,10511303612294700490,1084827484889608627,15136353115178405394,13910981661355355668,16284206856518307435,3021762]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w282,w288,w0,w8,w225,w252],[w288,w0,w8,w225,w285,w276,w252],[w0,w8,w290,w225,w237,w252,w272],[w0,w8,w21,w225,w303,w237,w252],[w0,w8,w21,w225,w303,w252],[w8,w21,w373,w225,w237,w276,w252],[w270,w0,w21,w225,w237,w276,w252],[w0,w8,w21,w237,w257,w276,w252],[w259,w0,w8,w21,w225,w276,w252],[w282,w0,w8,w290,w21,w225,w252],[w0,w8,w21,w225,w255,w237,w252],[w283,w261,w0,w8,w21,w237,w252],[w283,w0,w8,w21,w225,w285,w252],[w283,w286,w0,w8,w21,w225,w252],[w320,w261,w0,w21,w225,w237,w276],[w286,w261,w0,w21,w225,w237,w276],[w282,w261,w0,w8,w21,w225,w237],[w282,w261,w0,w8,w21,w225],[w282,w0,w8,w21,w225,w285,w252],[w8,w3,w254,w225,w237,w371,w276],[w415,w3,w21,w225,w237,w276],[w0,w8,w446,w284,w225,w237,w276],[w288,w8,w3,w254,w225,w276],[w8,w3,w21,w254,w237,w276,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 266 [18089571136413977419,12813216895717821195,12614894254753255649,12801757740862058934,14392852877296728009,12614995906049391058,18002244377443506647,1926056127499247084,14535844649053139357,12255080253195812084,16100209282116272351,12487104814329810337,17747309525107581407,16095198625880173564,12767611613137264289,1953186178741814215,2016502069463888783,15834552794107481867,18126733182549292350,11023755787491824614,1249022579985561329,7715052948317010997,12329753162670338277,16436761363098860571,16338411495983123185,8618863903820397216,13597409288215604075,12746380179100351308,5526168304600009548,11194642227482905358,1106736570433248235,317268971190]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w283,w8,w3,w21,w254,w237,w276],[w282,w8,w3,w21,w254,w225,w276],[w0,w8,w3,w21,w237,w298,w277],[w0,w8,w370,w284,w225,w276],[w0,w8,w3,w284,w237,w272,w277],[w8,w3,w254,w225,w250,w237,w276],[w8,w3,w284,w254,w237,w276,w277],[w283,w8,w3,w284,w254,w237,w276],[w282,w8,w3,w284,w254,w225,w276],[w0,w8,w3,w284,w237,w298,w277],[w282,w0,w8,w3,w284,w225,w298],[w283,w0,w8,w3,w284,w237,w277],[w282,w0,w8,w3,w284,w225,w277],[w375,w0,w3,w284,w237,w276,w277],[w0,w8,w284,w237,w276,w277,w253],[w0,w8,w310,w284,w225,w237,w276],[w0,w8,w3,w284,w225,w255,w276],[w283,w0,w332,w3,w284,w237,w276],[w283,w0,w8,w310,w284,w237,w276],[w283,w0,w8,w3,w284,w255,w276],[w0,w8,w310,w284,w225,w276],[w282,w288,w0,w8,w3,w277],[w288,w0,w332,w3,w237,w276],[w464,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 152 [2161372359808520004,12805339045867614522,21193215503349177,5156373400733987297,17358172497591886068,1007873843888085952,1005345729378914061,17784709684359454476,12948375770654255901,697791945017070617,17892717570664891535,13092490899303026602,18088340526244687881,410056380976116191,1228920645453899294,4612215166983069952,3319409884948119748,16477241303606483780,125420976]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w0,w8,w3,w21,w303,w237,w277],[w0,w8,w3,w21,w303,w277],[w8,w3,w21,w225,w237,w256,w276],[w8,w3,w21,w225,w256,w276],[w0,w8,w3,w21,w255,w237,w277],[w465,w0,w3,w21,w237,w276],[w374,w8,w3,w21,w237,w276,w277],[w375,w0,w8,w21,w237,w276,w253],[w374,w3,w21,w237,w276,w277],[w375,w0,w21,w237,w276,w253],[w294,w8,w21,w237,w276,w277,w253],[w0,w376,w21,w237,w276,w277,w253],[w295,w0,w21,w237,w276,w277,w253],[w0,w8,w313,w237,w276,w277,w253],[w282,w0,w8,w21,w237,w277,w253],[w0,w8,w21,w316,w276,w277,w253],[w286,w0,w8,w21,w276,w277,w253],[w296,w0,w8,w21,w237,w277,w253],[w269,w3,w21,w225,w237,w276],[w8,w3,w21,w225,w237,w292,w276],[w0,w332,w8,w310,w21,w237,w276],[w0,w332,w310,w21,w237,w276],[w0,w8,w310,w21,w255,w237,w276],[w0,w284,w237,w248,w371,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 234 [707593298085173744,792925803028418878,15023842286447484683,17075921105161147833,6583238586221174173,4996600539773001486,555468321037829460,16945670947707141552,7743794885093518204,6129799020534348651,12817099863816418684,13242006206458646803,2158016828679976902,10352401126709492619,14636124280088032092,17566221674829689311,2160540068096232221,14395082336927991291,14395670037918612243,8960669983082028539,17427556115839431135,13969897891975789341,12014091851669877825,11664091550569934410,12150850559090174,3698393323521911595,17705534556960305631,3678878932154834912,76590940861566479,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w0,w466,w21,w237,w248,w276],[w0,w466,w21,w248,w276],[w336,w0,w284,w237,w248,w276],[w21,w254,w225,w237,w248,w276],[w284,w254,w225,w237,w248,w276],[w0,w284,w225,w250,w237,w248,w276],[w0,w284,w250,w237,w248,w276],[w0,w284,w225,w237,w248,w276,w298],[w0,w284,w237,w248,w276,w277],[w283,w0,w284,w237,w248,w276],[w282,w0,w284,w225,w237,w248,w276],[w0,w284,w225,w237,w276,w253],[w296,w0,w284,w225,w237,w276],[w467,w21,w225,w237,w248,w276],[w282,w0,w21,w237,w248,w277],[w296,w0,w21,w237,w277],[w0,w21,w255,w237,w248,w276],[w0,w468,w225,w237,w248,w276],[w282,w0,w21,w225,w237,w253],[w21,w254,w225,w237,w276,w252],[w0,w21,w225,w237,w252,w298],[w380,w0,w21,w225,w237,w276,w252],[w0,w284,w225,w237,w252,w272],[w282,w0,w284,w21,w225,w237,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 411 [11177418604904422187,3666100543852519648,1021080350240204062,5900592930273244128,17319438866956018462,13695166759689629920,16072884179463901189,16081892341139747521,13743215547187049680,13970131915047354037,1034667921194622451,16077458475008184543,2159407711683212737,13969895220708499340,13695412333686284537,18068968836751558069,2160533610230907104,16140316253121273804,16072152862953437889,17295425645716566225,2211005441716124701,12761843575712125339,16068910669343285265,2157513119752910033,16134983149603019628,2296785221621511889,2157472557021872125,3322037018444427533,13957055565464015167,18239535343056896438,2157538884204806623,1949595870336913709,1081134047085403035,5902795321824858112,1289470657861378846,16334562330082988511,26210110164372993,16001061762037527330,13380670581956877585,8950078987525034417,5871686122850170195,8961687519906681311,16982489164921548046,9015640273890028862,13317671103164554219,1860513845254740409,1851284388478458577,12474394075110380337,2167587581073272171,2168959445392023469,10168548384201355725,1159531]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w284,w254,w225,w237,w276,w252],[w0,w284,w225,w250,w237,w276,w252],[w0,w284,w225,w237,w252,w298],[w380,w0,w284,w225,w237,w276,w252],[w283,w0,w284,w225,w237,w252],[w261,w0,w284,w225,w237,w276,w252],[w261,w0,w284,w225,w237,w276],[w282,w0,w284,w225,w237,w252],[w0,w284,w225,w285,w237,w276,w252],[w467,w21,w225,w237,w276,w252],[w0,w21,w225,w237,w469,w252],[w0,w21,w225,w237,w470,w276,w252],[w282,w288,w0,w225,w237,w252],[w288,w0,w225,w285,w237,w276,w252],[w0,w290,w225,w237,w252,w272],[w0,w21,w225,w285,w237,w252,w272],[w286,w0,w21,w225,w237,w252,w272],[w0,w21,w225,w303,w237,w252],[w21,w373,w225,w237,w276,w252],[w0,w21,w237,w257,w276,w252],[w259,w0,w21,w225,w237,w276,w252],[w282,w0,w290,w21,w225,w237,w252],[w286,w0,w290,w21,w225,w237,w276],[w0,w21,w225,w255,w237,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 378 [15055176057627811101,16127668509921374442,15122977167733816785,3323078052481474047,17645630272898056671,16076674053147680285,2144240630366844641,16117817563811814897,12496958935849957857,17994608523742260497,1953666264645700893,15916248630167712027,2161694694560337684,15123614331198053135,2256055026258482388,17433960899620757262,1216450126266056467,16073906858403029471,1963307608239576528,12824879212457582382,2097936484112904479,17785241713320767771,1232605246362058549,18157136679430593821,1233453038787623757,18100443356463832349,2097851921616670227,12759173893459147537,1965241887851483601,7758975681181103791,9158866787624577965,11173778198019887378,15717300738025046497,16076108687210650394,2167587897595722481,5570336041815105357,1278773928316488977,15065017606081278259,5592234118601374426,13380967582534000447,13897860999277256217,1332799523074730236,14703672253558205726,13380442118201344735,207134774271892017,16075232455955693490,17994922941671755778,6853106639663456160,3313439566889758197,16072805096411385664,3246588323583360993,12804637551504536275,577269152061861361]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w283,w261,w0,w21,w237,w252],[w283,w0,w21,w225,w285,w237,w252],[w283,w286,w0,w21,w225,w237,w252],[w261,w0,w21,w225,w285,w237,w276],[w282,w261,w0,w21,w225,w237],[w375,w282,w0,w21,w237,w252],[w282,w0,w21,w225,w285,w237,w252],[w282,w0,w21,w225,w285,w252],[w282,w286,w0,w21,w225,w252],[w0,w265,w225,w237,w276,w252],[w3,w254,w225,w237,w371,w276],[w0,w446,w284,w225,w237,w276],[w3,w21,w471,w225,w237,w276],[w288,w3,w254,w225,w237,w276],[w288,w3,w254,w225,w276],[w3,w21,w254,w225,w237,w346,w276],[w3,w21,w254,w225,w237,w276,w378],[w3,w21,w254,w237,w276,w277],[w283,w3,w21,w254,w237,w276],[w282,w3,w21,w254,w225,w237,w276],[w379,w0,w3,w21,w225,w237,w276],[w0,w3,w21,w237,w298,w277],[w0,w370,w284,w225,w237,w276],[w0,w3,w284,w237,w272,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 384 [13489231059375338435,13524612268975657403,4364038551514324475,10309569796176212403,3312963633701465587,17911343140807187328,14235928994581164805,4018144450540979143,1537611038487575637,14395002836258984799,18157125745943580247,6865158735217818492,6128973307744203185,207021143010310939,15119076193970808781,17852752445512335281,15767357120176922016,12806477824507621601,13326503122591154111,6569658897523482139,13596579209902448475,17358099457763909196,12689367901497482208,868715047725806258,12876005420345451563,13599944766744081474,2147033515485236805,14684846455162530589,13744069850625533019,16550946044997002684,14533783453131542080,11235115471373329840,6560632342355644139,6623488127322090252,16968751890865435678,16153837577945068779,6584542687185018603,16936925885157337947,17703862082798371775,17361020390118981933,16087673414795067584,1125088399548397777,34927151085792790,6582979465624682721,1224997908118507035,7786261277767111088,75669837543641452]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w0,w3,w21,w254,w237,w276,w277],[w282,w0,w3,w284,w21,w237,w277],[w0,w3,w284,w21,w255,w237,w276],[w3,w254,w225,w250,w237,w276],[w3,w284,w254,w225,w237,w346,w276],[w472,w3,w284,w254,w225,w237,w276],[w473,w3,w284,w254,w225,w237,w276],[w3,w284,w254,w225,w237,w276,w378],[w381,w3,w284,w254,w225,w237,w276],[w3,w284,w254,w382,w225,w237,w276],[w3,w284,w254,w225,w237,w276,w277],[w3,w284,w254,w237,w276,w277],[w283,w3,w284,w254,w225,w237,w276],[w283,w3,w284,w254,w237,w276],[w474,w3,w284,w254,w225,w237,w276],[w3,w284,w254,w225,w383,w237,w276],[w282,w3,w284,w254,w225,w237,w276],[w0,w3,w254,w225,w250,w237,w276],[w0,w3,w284,w229,w250,w237,w276],[w241,w0,w3,w284,w250,w237,w276],[w0,w3,w284,w225,w237,w346,w276],[w438,w0,w3,w284,w225,w237,w276],[w0,w3,w225,w250,w237,w276,w298],[w0,w3,w284,w250,w237,w276,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 181 [12952104097566948331,17802448036722241814,16072908316658842653,13596579236221615057,16438470628306005580,11182769861787235760,3310363089056305887,12737794588489259857,936163773131911372,13263909529754931935,14649077171919859193,1360065016132014815,6579216858868480445,2158842431788749535,1359976569869815644,14919895561134629105,12979199242783567345,8930850017969762542,11171731654105649039,7790654659567690463,13903195749138430991,3313540477629153115,16114492928735055762,16275939741393484578,13992106685826580722,16112703186685792155,13903752115173373153,10370486049704048575,16069974045908401343,12745404305176055586,16088795069609275589,17355779985219977266,280026350381]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w283,w0,w3,w284,w250,w237,w276],[w0,w3,w284,w225,w237,w276,w377],[w350,w0,w3,w284,w225,w237,w276],[w384,w3,w225,w237,w276,w298],[w0,w3,w284,w225,w237,w276,w378],[w379,w0,w3,w284,w225,w237,w276],[w0,w3,w284,w225,w237,w298,w277],[w0,w3,w284,w237,w298,w277],[w475,w0,w3,w284,w225,w237,w276],[w282,w0,w3,w284,w225,w237,w298],[w0,w3,w284,w237,w248,w276,w277],[w459,w0,w284,w237,w276,w277],[w0,w3,w284,w225,w237,w252,w277],[w283,w0,w3,w284,w237,w277],[w282,w0,w3,w284,w225,w237,w277],[w0,w3,w284,w254,w237,w276,w277],[w384,w3,w284,w237,w276,w277],[w0,w3,w284,w237,w276,w277,w253],[w0,w284,w237,w276,w277,w253],[w476,w0,w284,w237,w276,w277],[w0,w3,w284,w237,w276,w277,w377],[w282,w0,w3,w284,w237,w277],[w0,w310,w284,w225,w237,w276],[w0,w3,w284,w297,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 232 [17443249717666525919,13969902969268764189,8142456667738349052,16276006239963393789,3314613953586229497,5023115301824167235,6593642786228731860,2157734378229190847,17730461043071835917,18248378079809371488,924329863046946771,868623281893081412,1671643702107008027,143549063887918065,698464699721784560,17296130302510439184,7807953061979283225,2159229640391917793,1027366900758486893,18257863050083161615,2252351834573517535,18100775326743639108,16099362353488203633,2103990257901883938,3310676987556867569,16073702070879969267,3251020875055371185,8212088379280421361,1233125251412204785,16370005313215132059,18414955066805007071,716601695223865153,17357273215109804123,16068861375939617581,16072799028988737058,2098]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w0,w3,w284,w225,w255,w237,w276],[w0,w3,w284,w225,w255,w276],[w283,w459,w0,w284,w237,w276],[w283,w0,w310,w284,w237,w276],[w283,w0,w477,w284,w237,w276],[w283,w0,w3,w284,w297,w237,w276],[w283,w0,w3,w284,w255,w237,w276],[w283,w0,w3,w284,w255,w276],[w0,w3,w284,w255,w237,w276],[w283,w0,w3,w284,w254,w237,w276],[w283,w384,w3,w284,w237,w276],[w283,w0,w3,w284,w237,w252],[w467,w3,w21,w237,w276,w277],[w283,w467,w3,w21,w237,w276],[w0,w3,w21,w237,w469,w277],[w478,w0,w3,w21,w237,w276],[w288,w0,w3,w322,w276,w277],[w288,w243,w0,w3,w276,w277],[w282,w288,w0,w3,w237,w277],[w288,w0,w3,w255,w237,w276],[w0,w3,w21,w303,w237,w277],[w3,w21,w225,w303,w237,w256,w276],[w3,w21,w225,w237,w256,w276],[w0,w3,w21,w255,w237,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 323 [2159791912376906399,13093972783211741438,15122813519936020229,3310445832109998085,3665666767864258611,10516075555746221578,12745287829691657232,7218689683132214277,7807977512805810911,17337458612291764449,3965688193421457,17884602829041386207,11498242090723217965,17295866421296782081,18028717522341102637,3310146694302900781,18098574919384227762,12988909155268032799,12876036724841254847,17705264282928374005,18256286398897192384,16099362142010395663,2264303523283258064,67571569332854297,18099504304292059995,2166495011749821275,7782238977268908539,1034696715926483169,18152862190542740475,16145224324861332494,18090414349943682481,13096380718040489979,6562097600547317445,16198618882931868384,16122638112291610641,12853092308660633122,16094558762170260990,6557403982504246818,6583035797634977627,1869240356402047744,33338073690847]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w282,w459,w0,w21,w237,w277],[w294,w21,w237,w276,w277,w253],[w0,w313,w237,w276,w277,w253],[w282,w0,w21,w237,w277,w253],[w0,w21,w316,w237,w276,w277,w253],[w286,w0,w21,w237,w276,w277,w253],[w296,w0,w21,w237,w277,w253],[w282,w186,w0,w3,w21,w237,w277],[w476,w282,w0,w21,w237,w277],[w3,w21,w225,w255,w237,w292,w276],[w3,w21,w225,w237,w292,w276],[w459,w0,w21,w255,w237,w276],[w0,w310,w21,w255,w237,w276],[w0,w477,w21,w255,w237,w276],[w0,w3,w21,w255,w322,w276],[w243,w0,w3,w21,w255,w276],[w0,w3,w21,w255,w237,w479,w276],[w0,w3,w21,w255,w237,w252],[w480,w0,w3,w21,w255,w237,w276],[w262,w8,w21,w225,w248,w276,w281],[w262,w8,w21,w225,w281,w252],[w262,w8,w3,w21,w225,w281,w277],[w364,w262,w3,w21,w225,w276],[w238,w262,w245,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 372 [1217515761170398268,7745084516328232625,7745114997276204814,12983301318832515964,4818706927400467516,7769885782057595852,14394011344036880188,18105278904214090691,16247887734593549101,1013401034904311745,3523241233173634876,17854158661555598716,6323305767081415725,3665864323412360316,5971558136274040095,16093548930690576802,14065099174987677778,4345616647381650995,4329385463874667231,2679069779608818399,1564353482891148348,12759600791639825980,3311274784252698454,5722873421032676164,2187388166426311600,3594638927395105536,10515907203037345070,16365565375419654624,4818680274787251026,16365565375419654151,16510792208417305426,13526204962865067441,13814429785624264635,3139275802545664546,1998385555078605755,3947720992158330163,5971681293104393715,16915826665465967286,1057061510962591408,13527576997994035819,17892707402264302303,4908408435371894061,12748049673193013735,12290732549491366,804965198795]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w238,w262,w21,w225,w248,w276,w433],[w238,w262,w8,w21,w248,w276,w277],[w283,w238,w262,w8,w21,w248,w276],[w238,w262,w8,w21,w225,w276,w253],[w296,w238,w262,w8,w21,w225,w276],[w262,w8,w21,w225,w326,w276,w252],[w238,w291,w262,w21,w225,w276,w252],[w283,w238,w262,w8,w21,w225,w252],[w238,w261,w262,w8,w21,w225,w276],[w302,w262,w8,w3,w21,w225,w276],[w238,w262,w330,w3,w21,w225,w276],[w238,w262,w8,w310,w21,w225,w276],[w8,w3,w21,w225,w322,w276,w323],[w262,w8,w21,w225,w322,w248,w276],[w262,w8,w21,w225,w322,w276,w252],[w325,w262,w8,w3,w225,w276],[w262,w8,w3,w21,w322,w276,w277],[w283,w262,w8,w3,w21,w322,w276],[w324,w262,w8,w3,w21,w225,w276],[w262,w8,w21,w225,w248,w276,w323],[w262,w8,w21,w225,w323,w252],[w262,w8,w3,w21,w225,w323,w277],[w262,w8,w245,w21,w225,w276],[w262,w8,w21,w225,w248,w276,w433]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 143 [3311394133073851503,13499248200319482789,17893609592190904655,9177399612614030637,10749524676161005307,12982608145722899051,5971621047605472757,13714269194758189754,13094693906756581054,16135161320346824182,14631237541239897938,14893651130198023003,15122720130191117488,17491345154583674545,7757081346892887341,14895293730956337887,16117375276658535930,7758766378987729506,13527565329343111084,16130673708752790239,11725907781405028706,186491038478]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w262,w8,w21,w248,w276,w277],[w283,w262,w8,w21,w248,w276],[w262,w8,w21,w225,w276,w253],[w296,w262,w8,w21,w225,w276],[w399,w262,w8,w21,w225,w276,w252],[w262,w317,w21,w225,w276,w252],[w291,w262,w8,w21,w225,w276,w252],[w291,w262,w21,w225,w276,w252],[w262,w8,w21,w225,w252,w272],[w283,w262,w8,w21,w225,w252],[w261,w262,w8,w21,w225,w276,w252],[w261,w262,w8,w21,w225,w276],[w262,w442,w3,w21,w225,w276],[w262,w8,w446,w21,w225,w276],[w262,w329,w8,w3,w21,w225,w276],[w262,w330,w3,w21,w225,w276],[w262,w8,w310,w21,w225,w276],[w238,w0,w8,w21,w248,w281,w277],[w238,w0,w8,w21,w225,w281,w253],[w0,w8,w21,w225,w326,w281,w252],[w238,w291,w0,w21,w225,w281,w252],[w238,w261,w0,w8,w21,w225,w281],[w0,w8,w21,w225,w281,w253],[w0,w317,w21,w225,w281,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 325 [12302632808135797611,12151163293740587,12782023959682702171,17777606305365573878,13540988133125132096,13527313253428849595,17432236508892085174,2751122676976909581,18060950593403415242,4681037573380610880,16999799669857411807,3311098863824598031,11974501187302763654,1136646513676491675,5448066490565012980,2205586234900003087,13743124450425695211,13528460022626826681,13540932904802974379,12734978781739727374,13510776804838026736,3311943289044452603,3314476561200835526,16102108076898187783,1670259386216217954,12367130228503507679,12998196741796510478,13742381004926926518,3100497406202395574,12877891078854056235,10440107803622685618,13167042760243787193,3311751199701776059,6582871545376091110,6610082949472398199,12261942081815055915,5971539097749777339,15489620175517724150,17893610155480362949,8893365913721124653,6899768295991360847,18181931079328136222,3290579086373264179,45765087178]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w291,w0,w8,w21,w225,w281,w252],[w291,w0,w21,w225,w281,w252],[w261,w0,w8,w21,w225,w281],[w374,w8,w21,w225,w248,w276],[w238,w364,w365,w3,w21,w225,w276],[w238,w0,w21,w481,w248,w276],[w238,w302,w0,w8,w21,w248,w276],[w238,w0,w330,w21,w248,w276],[w287,w8,w21,w225,w276,w252],[w283,w320,w0,w8,w21,w225,w252],[w283,w0,w8,w21,w225,w326,w252],[w238,w0,w21,w225,w316,w276,w252],[w238,w0,w21,w316,w276,w252],[w283,w238,w0,w317,w21,w225,w252],[w238,w261,w0,w317,w21,w225,w276],[w238,w291,w0,w21,w225,w252,w272],[w283,w238,w291,w0,w21,w225,w252],[w238,w261,w291,w0,w21,w225,w276],[w0,w8,w21,w225,w482,w252],[w238,w302,w0,w8,w21,w225,w252],[w283,w238,w261,w0,w8,w21,w252],[w283,w238,w261,w0,w8,w21],[w320,w238,w261,w0,w21,w225,w276],[w286,w238,w261,w0,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 269 [1126175494891880682,13074758943719763450,18193553633517226425,16531424877276017605,1055729850858411281,1250349960812764779,2500094085798628971,9617615663002290,13065841782797587763,15688776329674278068,1007296429626437106,14105607581815667261,3846882412655278753,3420252962933128316,3288571809934814706,3312876821895819754,2520453244335659927,3313236513343107807,13579161529440777062,8277514395441311224,1124520444410932728,17320780592676841914,1223351604051171117,7933576542282412767,1239362612227649963,18424573230579690410,14392307465569691437,3311205433915409906,13544344929918907351,13534774797027971811,3310448348366926559,1291323361877507080,6018829986058919742,1189759163177295676,14011506938562708191,1661600473847]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w238,w262,w21,w225,w248,w276,w281],[w238,w262,w21,w225,w281,w252],[w238,w262,w3,w21,w225,w281,w277],[w238,w3,w21,w225,w322,w276,w323],[w238,w262,w21,w225,w322,w248,w276],[w238,w262,w21,w322,w248,w276],[w238,w262,w21,w225,w322,w276,w252],[w238,w325,w262,w3,w225,w322,w276],[w238,w325,w262,w3,w225,w276],[w238,w262,w3,w21,w322,w276,w277],[w283,w238,w262,w3,w21,w322,w276],[w238,w262,w3,w21,w225,w276,w406],[w324,w238,w262,w3,w21,w225,w276],[w238,w3,w21,w322,w276,w323],[w238,w262,w21,w322,w276,w252],[w238,w325,w262,w3,w322,w276],[w324,w238,w262,w3,w21,w322,w276],[w238,w262,w21,w225,w248,w276,w323],[w238,w262,w21,w225,w323,w252],[w238,w262,w3,w21,w225,w323,w277],[w238,w262,w21,w248,w276,w277],[w283,w238,w262,w21,w248,w276],[w238,w262,w21,w225,w276,w253],[w296,w238,w262,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 338 [3310907066116078719,12353329774489680472,7714292402494503531,3311696998439820187,9430335507013806712,10965696406813109109,3128642267817107435,6582902746907384606,13527453370953698859,11222422687685575391,9430476244541735647,13527616474560605693,3312696505509883382,16098988978300182281,13271528432769741458,6582855412592872477,12740313913358289932,12853218420890654133,16126167806029181422,4120216130876526210,3312034345960549292,10583415341385626824,1070567928447668466,12442400332318747755,16109641814793969420,7740522118941570706,12460242649026899179,12414504395556547435,10447523723706437548,6560808614207813903,16094471281726770123,16072415563363768722,8731901182719608210,12879655649332108573,12190673076058926582,13343592543298743243,7740501583749481183,18068695411407498475,17979178595144948013,16117375276654807341,10583384063609847442,13439549891549933052,12745957234416627197,483133566598641077,13167543306621103600,3310395017490315702,12877395190089965322,12683743704665993915,9430374166122380219,16730293259208816309,12974660479947562859,1111188148857140926,13527606823144373172,13799837475471163070,235]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w320,w262,w21,w225,w276,w252],[w238,w262,w21,w225,w326,w276,w252],[w262,w21,w225,w326,w276,w252],[w238,w399,w262,w21,w225,w276,w252],[w238,w262,w21,w225,w252,w272],[w283,w238,w262,w21,w225,w252],[w238,w261,w262,w21,w225,w276,w252],[w238,w261,w262,w21,w225,w276],[w460,w262,w3,w21,w225,w276],[w238,w262,w446,w21,w225,w276],[w238,w302,w262,w3,w21,w225,w276],[w302,w262,w3,w21,w225,w276],[w238,w262,w329,w3,w21,w225,w276],[w238,w262,w310,w21,w225,w276],[w238,w483,w21,w225,w248,w276],[w238,w483,w21,w225,w276,w252],[w238,w0,w21,w225,w484,w252],[w238,w0,w21,w225,w408,w276,w252],[w485,w238,w0,w225,w252,w272],[w238,w486,w0,w3,w225,w276],[w238,w21,w487,w225,w248,w276],[w238,w21,w487,w225,w276,w252],[w238,w3,w487,w225,w371,w276],[w238,w0,w21,w225,w252,w488]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 413 [17359782469131942602,11736149300305767488,7506931725220397298,18271912291989365631,17555840501807885367,16102325865582119469,8803961193622271394,17545925957753152383,11235107348276832557,1085624467937270763,13744159143752691993,13528460022626826681,17988185646241135275,13527140631037323821,13503760627863894699,17372251691997330511,11736132946413422893,17398214012592336379,17586479776564673069,13743785062956996397,4681130635420231678,16073834216745394027,7776427899547464082,11736217606661303275,4933512271742808764,13527524357364712460,13381801639123792939,12374250393026031618,12982518090916674411,3111294847498248053,12684232107055308587,13527575427941118642,1886442775792986971,6582902746448044767,12261957279909329487,6605139270325463995,16981401131844393898,12316125191538994011,1075003082403654673,6542254353478390506,1240154755484947253,9435493579987065707,1229090283193556891,16429660928260771739,11212566352546776065,2187342437461918177,70287074852297627,11217792744182255451,1081129896552370587,11169191024390897917,13381806037220254875,1100017457275011321,15056344560372921776,3536822808830080961,30]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w238,w489,w0,w21,w225,w276,w252],[w238,w0,w21,w248,w281,w277],[w238,w0,w21,w225,w281,w253],[w320,w0,w21,w225,w281,w252],[w238,w0,w21,w225,w326,w281,w252],[w0,w21,w225,w326,w281,w252],[w238,w261,w0,w21,w225,w281],[w238,w374,w21,w225,w248,w276],[w238,w21,w490,w248,w276],[w238,w302,w0,w21,w248,w276],[w238,w287,w21,w225,w276,w252],[w283,w320,w238,w0,w21,w225,w252],[w238,w0,w21,w225,w326,w252,w272],[w283,w238,w0,w21,w225,w326,w252],[w238,w261,w0,w21,w225,w326,w276],[w238,w0,w21,w225,w482,w252],[w238,w0,w290,w225,w252,w272],[w238,w21,w373,w225,w276,w252],[w238,w302,w0,w21,w225,w252],[w283,w238,w261,w0,w21,w252],[w283,w238,w261,w0,w21],[w328,w238,w302,w0,w3,w225,w276],[w491,w317,w8,w21,w225,w276,w252],[w8,w21,w492,w225,w248,w276,w433]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 379 [7714980994406866741,17777258998977992043,7734564125749077346,3709931665046469646,14535851351292231914,16098167422615798762,1126175015249051554,12804542416317787642,8980981010508794297,13899749981054754684,1636694986051042391,30133917151146261,16149463694293298092,16509687034323055281,2184777012271586817,1020920932991115747,6139250902446715648,2210160943050058240,16087124719029820315,11867793413342143106,11736230193330827999,4192271273033470706,6570182561029102095,17320615740812688035,1223351579355081517,1851226899701215967,11191815698904075566,12767313148377242037,7753909498717870521,1851508643004399949,11173883243408562990,13781001600734400411,16121631221203810745,3311266257615698338,18139291704018877515,1272886998652255021,12889173688005628859,16362627738490822457,3313448259061937090,1998391739034647560,16083231756587701041,16409766477557873074,16085797974888735506,1061664436021604738,15721486298477474273,1080103400539]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w0,w8,w21,w248,w493,w276,w433],[w0,w8,w3,w21,w225,w494,w252],[w8,w3,w21,w225,w495,w276],[w496,w8,w21,w225,w248,w276],[w8,w415,w21,w225,w248,w276],[w444,w415,w21,w225,w248,w276],[w8,w21,w497,w248,w276,w277],[w0,w8,w21,w498,w248,w276,w277],[w499,w0,w8,w21,w248,w276,w277],[w500,w0,w8,w21,w225,w248,w501],[w8,w502,w21,w225,w248,w276],[w8,w464,w21,w225,w248,w276],[w0,w8,w21,w503,w248,w276],[w0,w341,w330,w225,w248,w276],[w8,w269,w21,w225,w248,w276],[w332,w269,w21,w225,w248,w276],[w0,w332,w8,w330,w21,w248,w276],[w0,w332,w330,w21,w248,w276],[w291,w0,w8,w21,w225,w316,w276],[w404,w0,w317,w8,w225,w276,w252],[w0,w8,w21,w316,w371,w276,w252],[w336,w0,w8,w21,w316,w276,w252],[w0,w8,w311,w225,w316,w276,w252],[w404,w0,w8,w225,w316,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 191 [16485409801597095819,17415896765436311952,12520774427233704704,13164785573500860971,5425617280624765867,7722384365475015596,7364490317174717371,1005282827159567155,11868316233265695391,13428517804292423354,11214312780179612852,413120462186463680,3143813470559612400,13505075147968789083,13167012426113462970,5994293440523973163,10077699116182482949,16946478878180899258,14175882141598140982,3312041342029134299,400273691242903]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w0,w8,w21,w225,w316,w252,w272],[w283,w0,w8,w21,w225,w316,w252],[w261,w0,w8,w21,w225,w316,w276],[w261,w0,w8,w21,w316,w276],[w405,w0,w8,w21,w225,w316,w252],[w286,w0,w8,w21,w225,w316,w276],[w0,w317,w8,w21,w225,w274,w276],[w283,w291,w0,w317,w8,w21,w225],[w504,w0,w8,w21,w225,w276,w252],[w0,w317,w8,w225,w371,w252,w272],[w283,w0,w317,w8,w21,w371,w252],[w505,w0,w317,w8,w21,w225,w252],[w0,w8,w506,w21,w225,w276,w252],[w0,w317,w442,w21,w225,w276,w252],[w335,w0,w317,w8,w21,w225,w252],[w283,w336,w0,w317,w8,w21,w252],[w283,w0,w8,w268,w21,w225,w252],[w283,w0,w317,w330,w21,w225,w252],[w283,w0,w332,w317,w21,w225,w252],[w0,w317,w8,w21,w507,w225,w252],[w283,w261,w0,w317,w8,w21,w225],[w283,w261,w0,w317,w8,w21],[w0,w317,w424,w21,w225,w276],[w291,w271,w8,w21,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 179 [5435478473216473631,3995501705027222460,12953210344698941244,17492469378315185576,14463506752873368621,13972096541017688738,18099399291381731026,18062585443535170748,16099375868841010989,16116339842492412354,13669233199865908082,13108621682404798904,17442172672102876345,10032529804101484301,1093526209150225404,3801846485016101042,12805355379348344828,16114938156510214065,5449910539951749058,16083413628394271247,7885094294148477122,14042061107766870751,15188058527293949656,12804041293405341398,13957430271461667281,13902537053804475075,741212083]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w271,w8,w21,w225,w274,w276,w252],[w271,w8,w21,w225,w276,w252],[w0,w8,w21,w225,w274,w252,w272],[w0,w8,w290,w21,w225,w274,w276],[w283,w0,w8,w21,w225,w274,w252],[w261,w0,w8,w21,w225,w274,w276],[w261,w0,w8,w21,w274,w276],[w289,w0,w8,w21,w225,w274,w252],[w320,w0,w8,w21,w225,w274,w276],[w0,w413,w8,w21,w225,w276,w252],[w291,w0,w8,w225,w371,w252,w272],[w283,w291,w0,w8,w21,w371,w252],[w505,w291,w0,w8,w21,w225,w252],[w414,w0,w8,w21,w225,w276,w252],[w291,w0,w444,w21,w225,w276,w252],[w335,w291,w0,w8,w21,w225,w252],[w336,w291,w0,w8,w290,w225,w276],[w283,w336,w291,w0,w8,w21,w252],[w291,w0,w8,w290,w225,w272],[w270,w291,w0,w21,w225,w276],[w291,w0,w8,w21,w225,w257,w276],[w283,w291,w0,w8,w290,w21,w225],[w283,w417,w0,w8,w21,w225,w252],[w283,w291,w0,w330,w21,w225,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 212 [3312893265031253900,18213365313234460588,3311470357430393901,17425235378261123068,17586323645784881437,1102588009013783853,16087129254518402548,15194965514092926930,14684218441950665970,5561376057660651451,3311467002693538527,10511240099470097037,16121509575904124728,15194912257003157458,3183072466501908410,15691349373495307629,3223500001065026246,16121509713359855374,3311198156104465346,4376650851794258907,8875694562903642847,4229967664547809807,11240137144000503691,17090581018137654458,16077338248722177947,14326762812577198818,3312873497206175666,11199727757844884621,16347956399636143902,15712546709352987060,16117446977068609008,13459782546443389394,12962168064494677497,11597099367184652729,3311521075772301791,1083975725924671358,3327588253479874042,16347887075543605983,3417152811835]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w283,w291,w0,w332,w21,w225,w252],[w291,w0,w8,w21,w507,w225,w252],[w283,w261,w291,w0,w8,w21,w225],[w0,w463,w8,w225,w252,w272],[w496,w8,w21,w225,w276,w252],[w0,w8,w225,w508,w252,w272],[w283,w0,w8,w21,w508,w252],[w509,w0,w8,w21,w225,w252],[w509,w0,w442,w21,w225,w252],[w0,w510,w442,w21,w225,w276,w252],[w8,w415,w21,w225,w276,w252],[w0,w8,w21,w225,w511,w252],[w444,w415,w21,w225,w276,w252],[w0,w444,w21,w225,w511,w252],[w418,w0,w444,w21,w225,w276,w252],[w0,w444,w290,w225,w276,w252],[w335,w0,w8,w290,w225,w252],[w283,w0,w8,w21,w443,w252],[w270,w336,w0,w8,w225,w276,w252],[w283,w336,w0,w8,w290,w252],[w8,w464,w21,w225,w252,w272],[w270,w0,w8,w225,w252,w272],[w0,w8,w225,w257,w252,w272],[w261,w0,w8,w290,w225,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 410 [3311126082415157162,12816220193406448557,13020691257892322756,5498012082803256852,15860300203556817997,12762573238518007233,3335775438307314105,1005117188206813516,814109324567850239,795760666606258955,5497862823798442779,12731871736355293963,8948851822165315761,15195051047225510427,14537001417321002175,13884802876376333236,13819870549843397716,11655814271701988532,13682743940644265180,13027152088613438644,5479485597900258235,5439399130773636293,17513148016981941067,5520089999484968493,12734408178506449228,5425445640947937513,5425452931088272348,17442402719780160015,12758947195975233069,13477878740473156788,3683393898300554270,16347818355276832587,12830506897275491535,3310725230151921840,14533310279881538814,14252126720575320557,14535857947021788621,14252395053255143661,11212638826615666277,10446584286809901899,4480504118967439134,16077619757253107099,14251009136336433906,12759400467282072791,13898502411006757305,17631896770352983538,14035142446027591469,3177210048829657799,7859183131812375659,17500727297424154412,4692881683]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w0,w8,w290,w419,w225,w252],[w0,w512,w8,w225,w252,w272],[w0,w8,w21,w513,w225,w252],[w430,w261,w0,w8,w225,w272],[w261,w0,w8,w21,w513,w225],[w8,w21,w225,w339,w252],[w8,w21,w373,w225,w422,w276,w252],[w283,w8,w21,w373,w225,w252],[w261,w8,w21,w373,w225,w276],[w283,w0,w8,w21,w514,w225,w252],[w261,w0,w8,w21,w514,w225,w276],[w0,w8,w21,w225,w273,w276,w252],[w283,w270,w0,w8,w21,w225,w252],[w261,w270,w0,w8,w21,w225,w276],[w283,w0,w8,w21,w257,w252],[w261,w0,w8,w21,w257,w276],[w0,w8,w21,w416,w225,w252],[w0,w8,w424,w290,w21,w225,w276],[w515,w8,w21,w225,w276,w252],[w0,w332,w8,w330,w21,w225,w252],[w0,w332,w330,w21,w225,w252],[w283,w0,w341,w8,w330,w225,w252],[w283,w0,w341,w8,w225,w252],[w283,w261,w0,w8,w330,w21,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 386 [4328345367806320029,13563749244466077116,16478919103039910267,15874024150597901841,1214196264985512779,15488687935176395534,13563731681957104089,1014085186524721579,12881076351522640099,3310476125837379254,1212250889089264703,13563749261079139009,5552405914409811004,13552698846960869308,11462559435003605217,14108583475747692054,17391794948121967555,14276054019488177965,17638024627804179956,17500949515732897821,5577230183343375578,15704860369385970765,7115917014909375172,3223471172947487758,7473209341129789037,1093799346553436811,3310346860206562219,2246722458501701486,17429324257757880653,9092204632731438368,7857392714056413711,10055179052277489452,1999913163802338860,2167194722134843150,16073713538453262863,3320052392693462017,3310920750299786155,1999367288758853583,15860917348947729276,12803750290416094428,17234708089528069617,1025608030684705503,2166235677532566289,4463352962520033843,7125012306228615936,17357239242757989905,14041960021567463712,529020997574]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w283,w0,w341,w330,w225,w252],[w283,w0,w425,w330,w21,w225,w252],[w283,w516,w0,w330,w21,w225,w252],[w283,w261,w0,w330,w21,w252],[w283,w332,w8,w269,w21,w225,w252],[w283,w8,w269,w21,w225,w252],[w283,w261,w0,w332,w8,w21,w252],[w283,w332,w269,w21,w225,w252],[w283,w0,w343,w332,w21,w225,w252],[w283,w428,w0,w332,w21,w225,w252],[w283,w261,w0,w332,w21,w252],[w261,w264,w0,w8,w21,w225],[w283,w320,w261,w0,w8,w21,w225],[w283,w286,w261,w0,w8,w21,w225],[w0,w517,w225,w518,w276,w252],[w519,w0,w21,w225,w518,w252],[w520,w0,w21,w225,w521,w252],[w340,w8,w21,w225,w276,w252],[w261,w287,w8,w21,w225,w276],[w320,w0,w8,w424,w21,w225,w276],[w320,w0,w424,w21,w225,w276],[w430,w0,w8,w424,w21,w225,w276],[w261,w340,w8,w21,w225,w276],[w261,w0,w8,w265,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 352 [1154011194185347405,5562013648080146865,4464159321687646541,17727258832148738896,4338941022604795437,1998387882768675771,17388466312672514865,3314071940707934269,17500952065574554351,13541122864089643967,13743785098270718478,13610686748307471294,16109443976355819696,16103514076683825411,17500969657761253570,13406859761868094975,13528460044185283515,13740794741047442939,11651870927464821227,16139968944852042719,4340348399904243459,13524559343212508091,13479761662763544859,16983972632431157179,1423440806731136497,2395347314051087134,4301240249063902843,17517510372522909454,13493134059913556285,1431872199983153887,15194970586436681205,1950372127175093754,7740313487189062076,16508818619746300689,6246794817440953025,5425486617119910763,12955997271848917787,13957134373782540223,16632095518627741938,14682441633666822848,13192133114664448226,4335906572824821233,2192615559725394988,4335889730072493100,134986209079063263,14489169877140371406,16413299657559618019,7907243486053716178,3223513203435580446,11913125646]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w286,w0,w522,w8,w21,w225,w276],[w431,w0,w522,w8,w21,w225,w276],[w261,w0,w8,w523,w21,w225,w276],[w261,w0,w522,w8,w21,w229,w276],[w261,w524,w8,w21,w225,w276],[w261,w0,w8,w525,w21,w225,w276],[w261,w0,w421,w8,w21,w225,w276],[w261,w0,w8,w21,w526,w225,w276],[w261,w8,w21,w526,w225,w276],[w261,w0,w8,w527,w21,w229,w276],[w261,w0,w8,w21,w528,w225,w276],[w261,w529,w0,w8,w21,w225,w276],[w496,w8,w3,w21,w276,w277],[w283,w496,w8,w3,w21,w276],[w442,w415,w3,w21,w225,w276],[w8,w415,w446,w21,w225,w276],[w444,w415,w446,w21,w225,w276],[w0,w8,w468,w225,w276,w253],[w374,w8,w3,w21,w530,w276,w277],[w374,w8,w21,w225,w276,w253],[w431,w294,w8,w21,w276,w277,w253],[w294,w376,w8,w21,w225,w276,w277],[w294,w8,w313,w225,w276,w277],[w261,w294,w8,w21,w276,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 242 [12410931733227574239,13899845734498057403,14933923113327841554,16096640648128553675,7889018729063540722,18143807621022158189,1061789656875281677,7817383346413943932,14177335945078058085,17295162760766619892,11260172432256551181,15864822051849599428,13898870154661256268,14827198702869985737,12219025250033132212,15047288083646891210,1211764141623943104,15846774079708294157,18188750253286226961,7781110113158064910,2160060821578415100,13545872332292349777,16085750669345016975,18204127984599153171,4818636694510772447,13924553696768746443,8879987941476924476,13817078824476343419,11677270641976326327,8893479498628754283,8043]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w296,w294,w8,w21,w225,w277],[w261,w0,w376,w8,w21,w276,w277],[w296,w0,w376,w8,w21,w225,w277],[w295,w0,w8,w313,w225,w276,w277],[w261,w295,w0,w8,w21,w276,w277],[w296,w295,w0,w8,w21,w225,w277],[w8,w313,w314,w225,w276,w277,w253],[w0,w8,w313,w257,w276,w277,w253],[w261,w0,w8,w313,w276,w277],[w296,w0,w8,w313,w225,w277],[w296,w261,w0,w8,w21,w277],[w8,w330,w269,w3,w21,w225,w276],[w332,w330,w269,w3,w21,w225,w276],[w330,w269,w3,w21,w225,w276],[w0,w341,w332,w330,w3,w225,w276],[w0,w341,w8,w330,w310,w225,w276],[w0,w341,w8,w310,w225,w276],[w0,w341,w330,w310,w225,w276],[w0,w341,w342,w330,w3,w225,w276],[w283,w341,w330,w331,w3,w225,w276],[w283,w0,w341,w330,w3,w250,w276],[w330,w331,w3,w21,w225,w276],[w341,w330,w331,w3,w225,w276],[w0,w341,w330,w3,w225,w250,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 253 [1432068890557119355,4818776469926558651,13487451851246517181,140389791349542251,13617965110570041823,13844061942229890812,18432584422067920690,1287954851524764717,1432093270592273911,8003987249311087388,10050904146510134332,18193412729144654987,13238244773337962417,1007910076599367864,5971526479729639885,12784627612406235409,12913987798234249143,2026043463739881656,18182644753218712337,17704824272649040977,16550768071995551533,3312040952154031985,2584800290519366655,6560900248779099312,3965690958580992,16150539314800960479,17582936810870150850,17593327282252881981,13903777391812874813,4773237415966082015,5023115490080579328,16046841923629681844,18211630815205765585,13487705025511641661,4463579423355903261,13962389766226]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w332,w8,w269,w310,w21,w225,w276],[w8,w269,w310,w21,w225,w276],[w8,w269,w427,w3,w21,w225,w276],[w332,w269,w310,w21,w225,w276],[w332,w269,w427,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 527) (nx := stop_x_5) (decHints stop_P 38 [12249838451664031275,17704809208282311611,3110680414753882173,2174037658777135616,2688415156]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ stop_d_6_6) ++ (stop_d_6_7 ++ (stop_d_6_8 ++ stop_d_6_9)))) ++ (((stop_d_6_10 ++ stop_d_6_11) ++ (stop_d_6_12 ++ (stop_d_6_13 ++ stop_d_6_14))) ++ ((stop_d_6_15 ++ stop_d_6_16) ++ (stop_d_6_17 ++ (stop_d_6_18 ++ stop_d_6_19))))) ++ ((((stop_d_6_20 ++ stop_d_6_21) ++ (stop_d_6_22 ++ (stop_d_6_23 ++ stop_d_6_24))) ++ ((stop_d_6_25 ++ stop_d_6_26) ++ (stop_d_6_27 ++ (stop_d_6_28 ++ stop_d_6_29)))) ++ (((stop_d_6_30 ++ stop_d_6_31) ++ (stop_d_6_32 ++ (stop_d_6_33 ++ stop_d_6_34))) ++ ((stop_d_6_35 ++ stop_d_6_36) ++ (stop_d_6_37 ++ (stop_d_6_38 ++ stop_d_6_39))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 stop_l_6_6) (LevelN_append stop_l_6_7 (LevelN_append stop_l_6_8 stop_l_6_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_10 stop_l_6_11) (LevelN_append stop_l_6_12 (LevelN_append stop_l_6_13 stop_l_6_14))) (LevelN_append (LevelN_append stop_l_6_15 stop_l_6_16) (LevelN_append stop_l_6_17 (LevelN_append stop_l_6_18 stop_l_6_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_20 stop_l_6_21) (LevelN_append stop_l_6_22 (LevelN_append stop_l_6_23 stop_l_6_24))) (LevelN_append (LevelN_append stop_l_6_25 stop_l_6_26) (LevelN_append stop_l_6_27 (LevelN_append stop_l_6_28 stop_l_6_29)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_30 stop_l_6_31) (LevelN_append stop_l_6_32 (LevelN_append stop_l_6_33 stop_l_6_34))) (LevelN_append (LevelN_append stop_l_6_35 stop_l_6_36) (LevelN_append stop_l_6_37 (LevelN_append stop_l_6_38 stop_l_6_39))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 941 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w238,w3,w21,w18,w237,w276],[w8,w3,w21,w531,w225,w276],[w238,w3,w21,w531,w225,w276],[w317,w8,w21,w18,w225,w276,w252],[w291,w8,w21,w18,w225,w276,w252],[w8,w290,w18,w225,w276,w252],[w8,w193,w3,w21,w225,w237,w276],[w193,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 376 [2163104496673361124,4819303576193715099,4957087362963596292,16434448691295216876,4819392635062051796,2163104428163615940,4651736503668448829,1432177719705158660,2163104434998876593,5425546422372015628,1853828413626040006,13411645590791294044,11201312026296695753,11670746286157442062,11212763101141122236,5425690093370608909,14468031238811742700,13532131673838827957,13592129558858543321,11598697262547311374,16114156299668667580,5407449217024902960,17355098217697577803,6968868727779193613,13020105193767364118,13020105210879849648,16216074540079689908,5163280058952388195,14662796571409901383,5754365414345530180,12987161159397713569,17460305482944363331,15829216680733264948,11744751984273525834,15806468985791962075,17931726622352587359,10205678798791826145,5022795527258259341,3430717388674815067,13092218495963518200,18212203637384132094,52068]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w238,w193,w3,w21,w225,w276],[w242,w8,w193,w3,w21,w225,w276],[w8,w193,w3,w21,w225,w276,w433],[w8,w193,w3,w21,w225,w346,w276],[w532,w8,w193,w3,w21,w225,w276],[w8,w193,w3,w21,w225,w276,w345],[w8,w193,w21,w225,w248,w276],[w8,w193,w21,w225,w276,w252],[w8,w193,w3,w21,w225,w276,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 413 [4749642261298891239,16911855123959831358,6623488137369404915,14050593918590372653,12123598620616154075,13744061870401369706,15842331395511239884,5600045729401514587,15403943190249503927,12262644779849469363,14684931356316378790,3448417275562784557,12890390340194856378,7983403559388820437,4318086005422737132,1007609619383335741,5505634265984744772,13321003071696402303,16135372049307106749,13387446555646018865,12877134657442010067,14988240924716553170,14897571965909063091,11957307552045121230,1026236717561482971,2158565439987504255,17072182985378032739,4295373278822559430,17705760491281629084,11810387291107310992,11590677415262810447,14306923278559584863,13897762923347962984,7980033507259590142,16993758933668289486,11591807107585740267,11979368275897141932,14559474358615456863,17030360644637476459,16090495688970857707,9209416823762502464,3593850423088116937,13815932634378519758,13114115218854317677,16094841197355854827,15528198123145834801,18356309929172795059,13152761272217824081,11257692141222890862,6561265662132198459,91]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w283,w8,w193,w3,w21,w225,w276],[w0,w8,w3,w21,w225,w250,w237,w276],[w0,w3,w21,w225,w250,w237,w276],[w238,w0,w3,w21,w225,w250,w276],[w238,w0,w3,w21,w250,w276],[w0,w8,w3,w21,w225,w250,w276,w433],[w0,w8,w21,w225,w250,w248,w276],[w0,w8,w21,w250,w248,w276],[w0,w8,w21,w225,w250,w276,w252],[w336,w0,w8,w3,w225,w250,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 417 [8600691131937502647,962472714826800957,14538664570038403551,3816156089882620857,7491111008148602715,6871186630992093019,3340522946985590450,680109030695364428,14245648350393883406,1641213983652343558,9007905724650750990,8435619715906736864,16431227120280040462,987059843516586752,11649187366675390218,11295166232018506,287796143432206196,15793646379830222450,16437753189381563518,9939741531080807154,14605965831021469375,1064450462730364943,17363048260810070924,2326988954405898758,16573352449914372838,1707366429331882242,1006109131504949169,16135451944977360548,4674480015488764480,16142870700592864970,3342138901648772512,16621086859596819071,1149576726281347521,13398438792688639480,1891757096347336556,16115020728834776972,5814550751814752832,1590868053647772497,17352711251727117471,9159335494942777785,411625030182685373,289362529847850526,1217845400104377647,20659046]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w8,w3,w225,w250,w276,w272],[w0,w8,w3,w21,w250,w276,w277],[w283,w0,w8,w3,w21,w250,w276],[w0,w8,w3,w21,w225,w250,w276,w377],[w0,w8,w3,w21,w225,w276,w377],[w350,w0,w8,w3,w21,w225,w250,w276],[w350,w0,w8,w3,w21,w225,w276],[w238,w533,w0,w3,w21,w276],[w533,w0,w8,w21,w248,w276],[w0,w8,w3,w21,w225,w237,w276,w353],[w0,w3,w21,w225,w237,w276,w353],[w238,w0,w3,w21,w225,w276,w353],[w0,w8,w21,w225,w248,w276,w353]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 432 [7999523627102224475,11462477619168055442,12961505898256381548,12947863018416241338,6268341383443972115,8896615122500424945,1277317007709245307,1418660610472805135,13453301804606099771,535936076666811322,3243629924322279276,2314885396694097936,3179278789623184251,4746539606330773506,1273388477395448063,10455757226727182543,1017744349886138520,13347539253309770524,12683182253898797459,18194266645771057843,14974081510108721089,2056890609096860028,18206711046037250619,13978062873012203745,2170030369822740255,4531231600133698162,3823047989515248670,16308137773039215646,2184777151460092832,3833511482371224038,17344412540184225550,14029023659616373700,1228059363591713463,8106624746075730883,558747697582371095,15842331149183383560,11569495250207234859,1302122243706993210,16505121747520743031,1251551772329159185,1302245078208681999,7389061955375788301]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w0,w8,w21,w225,w353,w252],[w0,w8,w3,w21,w225,w353,w277],[w475,w0,w8,w3,w21,w225,w276],[w84,w0,w8,w3,w225,w276],[w0,w109,w8,w45,w225,w248,w276],[w0,w109,w8,w45,w225,w276,w252],[w0,w109,w8,w21,w225,w237,w248,w276],[w0,w109,w8,w21,w225,w237,w276,w252],[w336,w0,w109,w8,w3,w225,w237,w276],[w288,w0,w109,w8,w3,w225,w276],[w0,w109,w8,w3,w225,w237,w276,w272],[w0,w109,w8,w3,w21,w237,w276,w277],[w283,w0,w109,w8,w3,w21,w237,w276],[w282,w0,w109,w8,w3,w21,w225,w276],[w0,w109,w21,w225,w237,w248,w276],[w0,w109,w21,w225,w237,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 471 [14866627646517594826,17500652048758926366,11666219606781781261,805476968296020815,13144516266022722059,1356462835444428394,16581240283276537613,1801371496286826944,1089808923385338959,12761071662283600152,2387254233406288048,14709798385998301997,10024021812985998716,12766926127163448459,4819340051185120186,8680510443906546462,14821540561412023822,16615738792759681209,1974277585603274995,12819099348582685450,1225372792689647777,5431539907748830054,797331412161720502,1510501244698598158,7656013929427365931,12257491205971723248,20985618429571254,7608982858947666932,17626043354208495257,13013512331274263635,9514769779655985988,13021226505840395396,17889424010676319408,17295707473916669922,17359110404407539140,9993491631795350324,3162923304411789627,6569444725483245403,1013063743044956384,6011298556082651247,13836382683579417873,10212775278680215558,1015797805420527533,5842032046761938317,4340534721748070829,1228098089849524527,17650980960282415167,170]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w336,w0,w109,w3,w225,w237,w276],[w288,w0,w109,w3,w225,w237,w276],[w288,w0,w109,w3,w225,w276],[w0,w109,w3,w225,w237,w276,w272],[w0,w109,w3,w21,w237,w276,w277],[w283,w0,w109,w3,w21,w237,w276],[w282,w0,w109,w3,w21,w225,w237,w276],[w238,w0,w109,w21,w225,w248,w276],[w238,w0,w109,w21,w225,w276,w252],[w238,w336,w0,w109,w3,w225,w276],[w238,w0,w109,w3,w225,w276,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 454 [85087497788129371,4903882079086533501,9529803788764891905,13973746257937287937,2168533806195980425,4733759413327252224,5470048261341491224,11261754192496008348,12991549983393062475,13020104483139747908,792666842077219588,7807835365608632544,17396294921254723692,2164893384975192323,6987159858508466799,6209403350072159,17654145393962530319,1103681959709045088,4544144187465870870,2314858401371131931,4593941767740642272,14076860477912494775,487815173709182662,8072441613603889516,2256118475079512068,5404964974794285967,13415012703401978443,17339432534969213090,16166257153067319417,5830491366262573489,1919858053008198411,1903804093041393898,17411789286565255950,6172756073218550294,12762144842417415114,10705307539859975705,91384869627628548,11169002748643380292,5280767706614315440,12736180595333013056,12745262873004934217,1199432449933081]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w491,w109,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w441,w225,w276],[w0,w109,w8,w245,w21,w225,w276],[w0,w109,w8,w21,w225,w248,w276,w433],[w336,w0,w109,w8,w3,w225,w276,w433],[w336,w0,w109,w8,w225,w248,w276],[w437,w0,w109,w8,w225,w248,w276],[w0,w109,w8,w225,w248,w276,w272],[w0,w109,w8,w21,w248,w276,w277],[w283,w0,w109,w8,w21,w248,w276],[w0,w109,w8,w21,w225,w276,w253],[w296,w0,w109,w8,w21,w225,w276],[w354,w0,w8,w21,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 494 [12879647030676015915,9447174570832338109,1981733772031295528,1207211107158175968,14713027975947805696,2892357113835474364,2056768460335556411,4261452238819033227,1273150574358955138,3144278073478349227,9815798468953443850,612639613893943298,5692849958686187547,11000147759295231671,6918812273775500043,9153086169899467054,12758722349682128490,15881382365941686277,13309948614975122358,15881399833672579944,7397708178279564726,16169641327892063867,3127194417615541953,7733228901340607775,3544596811526182175,1261273088280198011,6129822341224823675,7380306956561477633,144879307601150464,17757938913379380254,410074248264756181,1707844452726803952,13476677123033663409,966881644091856159,15064770350995788001,15543383683641692944,13308374082829971216,1250017044507529432,8878762467104252173,18046169701507555692,1670760089301966706,1670608356518604558,1015474956344040319,5443774486285260591,13894564417905593227,12329761086172214834,6850804918906154342,2189821633373366944,1797430165233452]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w336,w0,w109,w8,w225,w276,w252],[w0,w109,w8,w225,w252,w272],[w348,w0,w109,w8,w225,w276,w252],[w283,w0,w109,w8,w21,w225,w252],[w261,w0,w109,w8,w21,w225,w276],[w336,w0,w8,w445,w3,w225,w276],[w336,w0,w109,w8,w442,w3,w225,w276],[w336,w0,w109,w442,w3,w225,w276],[w0,w109,w442,w3,w225,w276],[w336,w0,w109,w444,w3,w225,w276],[w336,w0,w109,w8,w446,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 455 [814291373917932364,12947579870653408779,13024775601640947936,12731978164891372384,16599158136849238800,11235514594306581952,17058769033112765649,13190477905038204747,7192070950557731686,14121511895033788918,15327079648042473905,14921744687735704857,814094219969082549,7261181458586383883,13120757443112364415,6992702137459677936,1374542306959627478,1588375641419500318,14857901978311575137,1083972307507749109,2374261284373468370,17849931426457270001,12745504638563854365,14682263792011645104,7764502334134209474,13672854762997657870,8133426220835978187,1238978141346651935,16237641690345359283,16833397765764422592,7384485653263068993,12682674253888961339,5300749294320878515,9050486598274232671,10499220687607798089,11027567022630833044,13021226712806998240,12819580700115907584,12731848542347440564,15297392800888306124,1966839937898463303,14923551799187387535,17332931105450472628,10973419565846629240,703094327002942222,13020105210872217753,1583431943555121332,704365888474289807,3178737071841430]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w0,w109,w8,w3,w225,w276,w534],[w335,w0,w109,w8,w3,w225,w276],[w336,w0,w109,w8,w3,w276,w277],[w283,w336,w0,w109,w8,w3,w276],[w0,w109,w8,w3,w225,w272,w277],[w0,w109,w8,w3,w419,w225,w276],[w535,w0,w109,w8,w3,w225,w276],[w0,w342,w8,w3,w21,w225,w276],[w0,w109,w330,w3,w21,w225,w276],[w0,w109,w8,w310,w21,w225,w276],[w0,w3,w21,w536,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 416 [814038054041076495,1228129133742985625,13117684857839751560,2277023268550148192,833331311305918620,13020716420580363295,814025956031918260,3317898381274320651,17294187655487828209,6573912952549542704,18424439312204477920,823033225997967480,6583190587366751599,1115620574161296220,17506987297588399875,78125896453633008,6601436699102481198,923411204076662875,434034963978783184,16406781742363536398,7602937748353191936,11254769295432574617,49733130159493276,6614744738384530190,16287555805276822476,4305988563137317120,13453294126345880123,51492792912490778,3098495098180792684,14639799540367024075,1953216490553527083,11063520269049014403,16148530651662916471,12876426710863260432,13308981714887226037,2450213215487921464,486389656875372923,2175239779675892838,2442110235077125092,9359076188849563710,16721343296615605310,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w537,w0,w3,w21,w237,w276],[w262,w3,w21,w45,w225,w276],[w0,w8,w21,w536,w248,w276],[w537,w0,w8,w21,w248,w276],[w0,w8,w21,w538,w225,w276,w252],[w539,w8,w3,w21,w225,w276],[w0,w8,w218,w21,w225,w237,w276],[w0,w218,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 367 [12746317527123463140,2180565422745469409,4893194096734220776,3125017496111933470,14821572532925939124,13428427481211887168,9097525297215879609,12804211692723823707,2184777012778781442,2442391581102486704,2464072285716341534,12703330384656666149,15852985156186190276,136427795144989467,13019908590148541404,12761813458332790788,2167551156919749377,5515867809064373324,13153619898293553996,5443527635434672488,5452482683318899502,16365664007507479371,9880477434554498705,3738584252684313065,12835796728609442574,1989540390494473760,281271874814991131,7545233636508940039,8593027065463611787,5394005754495335169,13092441020033941984,11653695172679686941,12318475296287300204,1153175497161834560,7266308320]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w238,w0,w218,w21,w225,w276],[w0,w8,w218,w21,w225,w276,w433],[w540,w0,w8,w21,w225,w276],[w541,w0,w8,w21,w225,w276],[w0,w8,w218,w225,w276,w272],[w542,w0,w8,w218,w225,w276],[w238,w0,w3,w21,w543,w276],[w544,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 287 [12683231795821874663,12267244514285653517,4908361623198240417,8624928868217330588,7545353996730872955,8579387017377643403,7850071341012852299,990796198793846347,12961393037108411150,34703979539053223,1047947055655177083,5412899171258905066,6794557976693811742,16149428094086946427,19813973139515313,5425463813014765572,8897739112913455995,7255316480723576752,13856304448006932798,16577322571938859456,1492863788253451329,4604700251091848059,13018510244570912,11808471491474940123,1026895494248309006,2162828562386547168,5652148505530539531,5407484269510832617,503703838]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w0,w8,w3,w21,w225,w545],[w8,w3,w21,w546,w225,w276],[w53,w0,w8,w3,w225,w276,w363],[w53,w31,w0,w8,w225,w248,w276],[w53,w31,w0,w8,w225,w276,w252],[w0,w3,w21,w441,w225,w237,w276],[w53,w0,w3,w284,w225,w237,w276],[w53,w262,w3,w21,w225,w276],[w0,w8,w21,w547,w225,w276],[w0,w8,w21,w449,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 405 [16184811429598376423,16647399793650426032,13308951294661828244,2175766791889937584,6787458031004332512,10378826945991160802,2442396520316535266,5196668276623598162,13141954000457501643,4251410219742600688,16598966432259072059,1615133521609778352,6967269157970686224,10511132568235075148,795814016618270307,16126031041843847393,12905975895527962001,2891566163887763457,8585833482482647048,4957140150853783829,4632094816984543003,5085090974762354752,1953269625134810068,1159751774995853745,6590813441797027864,17127441013281826023,2210902286227086917,2187357736558506724,1577106376238156730,3576324172587249694,3585740734944555102,814109256485581070,5497923505511746379,10045479410079685643,13022354906282850833,13227598820160509112,12903152340943549616,3319351613691380170,19275]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w0,w8,w21,w449,w225,w276],[w53,w291,w0,w8,w21,w225,w276,w252],[w53,w0,w8,w225,w252,w272],[w53,w0,w8,w290,w225,w276,w252],[w53,w8,w3,w490,w225,w276],[w53,w0,w3,w548,w225,w276],[w53,w0,w8,w3,w225,w549],[w78,w8,w3,w21,w225,w278,w276],[w550,w78,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 358 [813756581631280330,5538386150811176523,13020435064636355041,11608640104614043828,12757372881335094033,17344686735882498228,12961723988228933917,1288228169030156464,13722367691959504139,5408372081663788217,10511253224925999435,1436026717301552312,12961883293935918110,1433479967974886905,13899880462919224126,12745381607883825332,814041441964699880,820052853503249484,16408408812044357226,16595272313027839584,280998064318104641,4398958135124300774,4255449087668772876,15123161113419965454,7007143891463036083,6981619440668764190,1027039397666678342,16576691451218231782,16578566093441074241,4421178302131936768,14431856253843591003,17072142084387675390,15691589777059924687,16121466972323509203,13900583742087676065,14898367025433502784,12957933347782506094,15398882312193769717,17433088630666867667,6253739568128]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w78,w8,w3,w21,w225,w276,w279],[w78,w3,w21,w225,w237,w276],[w238,w78,w3,w21,w225,w276],[w78,w8,w21,w225,w248,w276],[w78,w8,w21,w225,w276,w252],[w78,w8,w3,w21,w225,w276,w277],[w283,w78,w8,w3,w21,w225,w276],[w0,w3,w21,w225,w359,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 394 [16418100101654527435,17890620767679534273,17021950685608733900,11257659029711668972,13524128699606080571,915389726603468021,4750367317476196555,1016574304738089755,12978841588538126824,9549236888949775173,10357627527541821275,12736656814235182110,14631292545229799868,574685805059820300,13749379277866638107,17703667020291172785,14306922932610001920,14249053637218987112,14758274302427971806,11211977035014865150,13380680140870234239,18226084578947348913,17352385861188181851,1007150402910546461,7549876197650013164,17753167745136644076,13897763612726671901,17994852609841589198,1989214013406059500,10308288699164924827,13550744268143576267,17910635793523782111,17571831049355046656,5742107078161332992,16361574079237519432,67789500135204336,5497783964224365023,5502163149601332059,12817030527098702939,7225375689195902386,13143110870938619227,6643074319724956099,6618872806110908252,6618635543507951451,7348624885042700123,14684846423584126559,2157253962862736048,1953209508292467531,613178119557329329,5918871757502562536,1297]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w0,w3,w21,w359,w237,w276],[w238,w0,w3,w21,w225,w359,w276],[w0,w8,w21,w225,w359,w248,w276],[w0,w8,w21,w225,w359,w276,w252],[w0,w8,w3,w21,w359,w276,w277],[w283,w0,w8,w3,w21,w359,w276],[w0,w8,w3,w21,w225,w359,w276,w452],[w0,w8,w3,w21,w225,w276,w452],[w358,w0,w8,w3,w21,w225,w359,w276],[w358,w0,w8,w3,w21,w225,w276],[w0,w551,w3,w21,w237,w276],[w0,w3,w21,w225,w237,w276,w363]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 415 [2198298351475367451,12819529441697078987,289389378900193505,16075333348582507496,11177363293050828465,12685589216934239873,12941939809617883330,9399703194287446841,6596653835128754200,21143540342348684,12808264716396922034,17753497255445383352,16108365475926337805,16073829074552616592,6968499177074136497,18140747424106406270,2067679009834122013,7118142289104187871,2161641921441558534,9273226097848086796,4260512318361155512,12338643810081485115,65302585450118059,4779592945917958,16075255511756331867,7718601016142273201,2157535107382718705,13970109955255025980,13914286050455265204,13347414875351813663,18064976357827260819,18208580479453596445,18184442366838713373,14463505650644685516,14606215630952735665,2157781771647651359,2170086167331070363,16509778548439790050,9526028977603911201,289425003643986718,14640018399490150888,3580845222035304881,1747519862068065051,3211061114360831473,6193441]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w238,w0,w3,w21,w225,w276,w363],[w0,w8,w21,w225,w248,w276,w363],[w0,w8,w21,w225,w363,w252],[w0,w8,w3,w21,w225,w363,w277],[w552,w0,w8,w3,w21,w225,w276],[w31,w0,w21,w225,w237,w248,w276],[w31,w0,w21,w225,w237,w276,w252],[w31,w0,w3,w21,w237,w276,w277],[w283,w31,w0,w3,w21,w237,w276],[w238,w31,w0,w21,w225,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 448 [2165121220159506500,2157676194008075307,5136149333517996444,10094835497794933265,1949520535318218767,2441336241489935131,10029827265104236833,4497321079874152627,1008752173847743985,13897767124182232217,17415810712183139278,12732161863884438557,4495078076068247984,12907249538718983851,13970091392234360095,2157418499002473579,3526878005534114252,12761091487486123953,13452562981905815479,4254507446202250170,12379545989154059186,12338486989771549576,1924079080248654763,12804211898185553857,2313490297723263221,338018462940917787,367911097824649742,1945637824971692814,12173741828869198256,17373533981353122587,12805056810039597853,13241109646590824625,17014020721626927537,1013790079303359761,1008721318619898139,4338851827643543465,5815566657201878011,2283576874604818939,70683273311886479,16139495890598170625,12876090066272792513,14063381932777600447,1248097293244774086,13381004811748950021,9177099274712036533,1946118687760430512,22822810737125808,73041829979]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w238,w31,w0,w21,w225,w276,w252],[w31,w0,w8,w21,w248,w276,w277],[w283,w31,w0,w8,w21,w248,w276],[w31,w0,w8,w21,w225,w276,w253],[w296,w31,w0,w8,w21,w225,w276],[w0,w8,w448,w21,w225,w276,w252],[w283,w31,w0,w8,w21,w225,w252],[w261,w31,w0,w8,w21,w225,w276],[w454,w0,w8,w3,w21,w225,w276],[w31,w0,w8,w310,w21,w225,w276],[w238,w0,w455,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 452 [11176556910455003921,13382937567481674673,2157676477560825531,15122976758339801500,13449122674761593104,17514495633264685298,13236944684924480304,1080953063269825335,16149943475616416003,16094571002942523073,1004305683479641505,554250288781537383,1004544269629197808,1638097300614143945,2157520519242649809,976026634278343084,15339557255277240081,7472451681835097616,16129938895713015494,17373686382961295265,17372548802951590258,15448130402430280050,7257745106827006662,12803964500283619279,12349763038441343841,3188102897917631659,16078115885600005807,5425445658669691601,5557712172556356363,12733300958728092559,1923563784521195760,12735809741131936561,797430775356003536,15835443277290594571,10439269972896562192,1255303340436954622,5985771117036188092,1547850396585802875,2000135955631640049,2348911757379751054,12948451125127328194,12685146028802028474,13970443249630514693,12741439814441754390,12151095371177461,1707427346387613875,16243470303786698673,4747671909078822912,2442110230682346046,16293532941029815102,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w0,w458,w455,w21,w237,w276],[w0,w8,w455,w21,w225,w237,w276],[w0,w455,w21,w225,w237,w276],[w0,w8,w455,w21,w225,w276,w433],[w553,w0,w8,w21,w225,w276],[w0,w8,w3,w21,w237,w276,w456],[w0,w3,w21,w237,w276,w456],[w554,w0,w3,w21,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 334 [1957726915727110626,3324820023618644763,16365589436695826911,8206999156955341651,1953202327687469851,8246339713480734507,12937489545510088930,8873623986173526872,12817879920883759957,3693485142721637154,2453957388208909860,288301076110904864,4908449576851546628,13221194622612216619,16468318805932332983,3585741331616834849,16695375149367168651,8871583187191668385,13669629022667137822,16669918046633294461,4905596819126413136,302510503047684021,314784349531845662,6004764309777789763,292804744457770293,7862706490375929920,16069404382401000165,2173899697844005073,3333195152958046693,31792704]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w364,w0,w8,w3,w21,w225,w276],[w0,w458,w8,w21,w237,w248,w276],[w364,w0,w8,w3,w21,w276],[w0,w458,w8,w21,w237,w276,w252],[w364,w0,w3,w21,w225,w237,w276],[w364,w0,w3,w21,w225,w276],[w0,w458,w21,w237,w248,w276],[w0,w458,w3,w284,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 424 [3147204642938675148,14463505675362028587,12745875729963127729,3110619857280480602,8657904375625709682,4310471660466106594,2676583229585437346,11685463347669613099,5993114485309706015,121630526990851586,14780248496049902384,4225236442375990235,8497481047902999012,13669900704292071303,3595084680631187282,13411238491834146730,18038441990262202801,1991125385566336497,1016583961646936506,3102450121530520913,16317229898865435438,9811974364042632786,9813945150252134955,3323085063496873267,13283460718987870344,4747654011067167410,4747671773514966016,3755528071590068704,2441884359626793539,156322104684372482,2184777068529265470,2464069200120782882,2175766721111002661,4675672311903171040,12988605398090304459,9359635729506704881,121619266844620872,1953174311035789791,68996596452]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w364,w0,w458,w3,w21,w237,w276],[w364,w0,w458,w3,w21,w276],[w364,w0,w3,w21,w237,w276],[w0,w458,w21,w237,w276,w252],[w0,w458,w3,w284,w237,w276],[w288,w0,w458,w3,w237,w276],[w282,w0,w458,w3,w21,w237,w276],[w555,w0,w8,w21,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 389 [3108017135979535915,16082955395155640875,5931876510891910097,596872653958232195,16437631224382195077,16437629437893287505,4963604378077503059,14639828282033365790,16303035262562413515,16275848653298589520,16159789691610930679,3478234439647160385,10240606873226784388,11393535327979917747,13492242790279021572,13524561930150943515,10240605994941332406,18082327666388972883,5900012729314384667,12952841681594531614,16734885702963301937,2158429597610405041,13812274091807532125,4746827550482006497,4612844939254825984,288303960532983323,9224515846269796480,3107063599270337310,2158907926623538123,16741006003060552317,15122900090127895312,16742278196603499862,7677383546787772608,13964171006533061451,13525835075959339697,1518498386198051766,220441142046]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w555,w0,w8,w21,w225,w276],[w291,w0,w458,w8,w21,w225,w276,w252],[w262,w8,w3,w21,w225,w237,w276],[w0,w8,w3,w21,w225,w237,w276,w281],[w238,w0,w8,w21,w225,w237,w248,w276],[w238,w0,w8,w21,w237,w248,w276],[w238,w0,w8,w21,w225,w237,w276,w252],[w238,w288,w0,w8,w3,w225,w276],[w238,w0,w8,w3,w21,w237,w276,w277],[w283,w238,w0,w8,w3,w21,w237,w276],[w282,w238,w0,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w237,w276,w281],[w238,w0,w8,w21,w237,w276,w252],[w238,w262,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 426 [16258772880256101307,2031621869531608369,3849261832719788963,2185118943416856805,3678967372016983635,1958092842879374133,3110613894724500919,3130762496890611623,10321878581613657271,17834221400716364461,2160802796614389533,3888902428174043951,9438515832298936314,11177409524113845163,3585463441506901664,13956666356765701619,1969095252834451626,17473714985314786138,16507930603676852195,2161234260454906672,14646994657697723823,1965902368278045151,20411382197945524,16737707458248081636,12761823663146682435,5042538510791217585,8251282460500264839,13811170004985246175,2159320061056853761,2157926871818095407,15842331421050351039,16658101813455071143,12262638947906152272,16549170772391944116,1270491943296410050,12746624701767265307,13382922251244643745,5163279301658452401,12965217118083348295,7975470247282647730,17366688846604927711,4624619586039128109,30223572929571629]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w262,w3,w21,w225,w237,w276],[w238,w0,w3,w21,w225,w237,w276,w281],[w0,w3,w21,w225,w237,w276,w281],[w375,w0,w3,w21,w225,w237,w276],[w238,w0,w21,w225,w237,w248,w276],[w238,w0,w21,w237,w248,w276],[w238,w0,w21,w225,w237,w276,w252],[w238,w0,w3,w21,w237,w371,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 460 [3116731738486586058,14689575591017696219,5097431576226762283,8501248181600406107,17825095567255845419,6577330695943393325,16089957251238462175,206984555452480514,12747257625240940029,13164042460516316850,8553109521217486006,17384759738286399319,2893498449929257261,12877676678652580120,1359904917199092822,3729918860983630934,64202764025336892,2370460405381560068,6324558204194978693,1360046536356168274,8391458975445596026,6752544951370085749,16433171434430002597,3165781991302199058,5900592930232992479,152606865404067870,3318329252669943840,13417038157793536562,732809049756203714,17668643554095962910,3122331157381718317,2097399732416917984,13054645949823661919,16071572118498572729,1959911384790613778,2512845820313424698,13501667677472748370,7740438911652987615,16092226643885648827,3311205383118149394,13505093888707465570,17808041158154480491,6004177170965037613,6159783199277392607,3310679754532332255,4387119520828749250,206897590843924284,610315961639744586,12116670818812952,16433100375684342540,5842443631692096000,16]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w238,w336,w0,w3,w21,w237,w276],[w238,w0,w3,w284,w225,w237,w276],[w238,w0,w3,w284,w225,w276],[w238,w288,w0,w3,w225,w237,w276],[w238,w288,w0,w3,w225,w276],[w238,w0,w3,w21,w237,w276,w277],[w283,w238,w0,w3,w21,w237,w276],[w238,w0,w3,w21,w225,w276,w369],[w282,w238,w0,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 448 [3333583672660112420,3311027719708493090,4923087787208679939,6125427877252115243,5529492681062861636,4704030560551547931,3310622625201581236,12806129446496165825,12718979102723419633,17879204977244843519,1954070657231237933,14631082500271360780,12690652047860347072,13380365036693617081,12797853012034435505,3313719001738149449,16263040025952766736,13596446501103476241,1359807471329790732,1275003036667412927,4612954309654485787,206984301650166784,16725042680153463630,1954000270497235264,2067398910411524955,12701045883386331595,1009087851934084113,7740346315317632811,17663698285849985835,9615437616140075309,13065196162730456437,1032787623921078966,3665747936311321331,3311641337882808321,3436495385289651555,3613913160188342827,206931739826987050,135967991617417908,1023076534382305822,2162346705315573237,14634462762620702549,6178747084766885323,5207588028294255029,2819948636279963784,13787713845115966071,16074247431632318902,143636018]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w282,w238,w0,w3,w21,w225,w276],[w238,w262,w3,w21,w237,w276],[w238,w0,w3,w21,w237,w276,w281],[w0,w3,w21,w237,w276,w281],[w375,w0,w3,w21,w237,w276],[w238,w0,w21,w237,w276,w252],[w238,w0,w3,w284,w237,w276],[w238,w288,w0,w3,w21,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 408 [3654309026353701463,5829904374696197180,6324611246468233346,2512823622517043477,16507202413553763666,17503033139897250290,4749624666427979696,11646113618633612094,12885331398385394718,3665889929267981820,8463517669125896056,13669196441493796142,4195855337341693362,3665698367309274954,14172188981156020958,12745147345243593488,4818209270503533394,3312333565193856161,8981056523780431859,4818592186383680218,13813418915923312961,2736836117585473023,4749663695905357429,11665552004165327678,3022729377853973790,11646216990300525028,17497018483905879915,11754204947806143277,11177396288652026415,13075622976167025515,13213397986101130742,1274999468346537462,2256712628960641759,18424704497643887027,12839511385896748077,4818645462383070881,14640784454408932928,4818603228402934830,5124676244469834165,228290157265347623,596878889561808667,21594684325381377,16737700246558835124,25182272]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w238,w288,w0,w3,w237,w276],[w238,w0,w3,w21,w237,w276,w272],[w282,w238,w0,w3,w21,w237,w276],[w0,w245,w21,w225,w237,w276],[w0,w21,w225,w237,w248,w276,w433],[w0,w3,w21,w556,w237,w276],[w461,w0,w3,w21,w225,w237,w276],[w461,w0,w3,w21,w237,w276],[w462,w0,w8,w21,w225,w237,w248,w276],[w462,w288,w0,w8,w3,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 428 [11758332052237463028,17618224352825490612,12687378202899764013,12803949442221787916,12891587034930513025,3310393880336892652,5247869982798125924,865818009568284718,3310597900475575052,4615697353381450100,13222485252462882288,1959836306497806943,12911240587373462299,2607020951679763915,12806001807829629947,9333740032721026993,2585099385811321567,16734850524705318942,2162827462166401841,13047243134370719778,1274999278597681846,5931897235023659440,8870819540110351186,14058889312584673202,2198286849081023315,5828535894530732517,2891906912853303779,3155839349958959698,9378051607598576051,6182258512465711630,1968553643803014427,9620222640720515557,9782120558269426872,13074744799067770503,5901983577192313313,12805174658684275659,1530803538196378097,1851465798784378961,1965902346920214713,9273109607130154164,1953173453162986676,11787]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w462,w0,w21,w225,w237,w248,w276],[w462,w0,w3,w284,w225,w237,w276],[w462,w288,w0,w3,w225,w237,w276],[w0,w8,w21,w237,w248,w371,w276],[w336,w0,w8,w21,w237,w248,w276],[w0,w8,w284,w21,w225,w237,w248,w276],[w0,w8,w284,w225,w237,w248,w276],[w0,w8,w284,w225,w248,w276],[w288,w0,w8,w225,w237,w248,w276],[w288,w0,w8,w225,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 434 [5919154882457856811,1960125506550808410,373223816486932757,14647209809625635409,16499867703903472820,18211634176339117056,9519233002683172141,14627991215140471012,188891768393964318,12758358580465307265,13261712786810671537,3102517377807594930,3310325412184335072,7084970788982546453,6946509913803858736,18031888106207130385,6463555767738971437,16187048334970708658,7229085963431850531,195153277412009478,6889101910655049760,6937001319829818159,7290749254714636720,13695196994126745117,3310626083296096257,4547347056382107585,3310621071070925233,1016576625406566261,7616069196697850591,18109782361438548401,281082567492158765,6851891210857016411,13015648230223257288,1277247380429811193,941534960598883099,5621025795512029919,6558843809150535195,16069319423082306524,12761912834117209874,1975955552012868369,12703265981887236972,337852436683180804,15853990424424939595,13673456626648701723,13958559462426262981,1153172956438532534,4067552]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w0,w8,w21,w237,w248,w276,w277],[w283,w0,w8,w21,w237,w248,w276],[w0,w8,w21,w225,w248,w276,w369],[w282,w0,w8,w21,w225,w237,w248,w276],[w282,w0,w8,w21,w225,w248,w276],[w0,w8,w21,w225,w237,w276,w253],[w296,w0,w8,w21,w225,w237,w276],[w0,w317,w8,w21,w225,w237,w276,w252],[w0,w317,w21,w225,w237,w276,w252],[w291,w0,w21,w225,w237,w276,w252],[w0,w8,w284,w21,w225,w237,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 459 [3128641646936943403,4340399258194851179,9596591727286312531,13058107624514457616,8887774765802250071,445281547096270203,3313028794601853779,3121612631282163734,2175838816435896350,12818139582006493669,1985079531724584279,1289537976595213196,1968103047787060069,6391110012060676325,1975942772885169435,13786326771985362421,13314530253035724625,2694477172920345175,1520871665098423378,3311597016595524433,1104819335833171234,13498772621319271768,13167318824345385835,6003828188085925563,14902944491173273151,3313333068946658243,3836573553672839637,6008610420702965077,4528572555123253983,16226112326890927566,16505199568667741745,16277466989945885457,8877446084934590258,11176557318219004757,1984792408402256607,2299947409589985211,1008474189677437434,14054044297281514987,7124442939702137795,18090389481269374455,7124689173066342314,1007507655557320186,15433272751365815547,1953748230760991515,7124443074963512251,13309072699708288510,15111054173671043505,1953170381567009022,1147598966380065503,17148343084661060017,5129036685810823903,8277364445242166043,1274830600193250997,16075065978053938075,9289462691698]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w0,w8,w284,w225,w237,w276,w252],[w0,w8,w284,w225,w276,w252],[w288,w0,w8,w225,w237,w276,w252],[w288,w0,w8,w225,w276,w252],[w0,w8,w21,w225,w237,w252,w272],[w0,w8,w290,w21,w225,w237,w276,w252],[w283,w0,w8,w21,w225,w237,w252],[w261,w0,w8,w21,w225,w237,w276,w252],[w261,w0,w8,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 456 [13968322021857893149,1950545519932715454,3312154392596771099,3310637970994633556,16071969458003843958,3314578620814441074,2001619116839926711,2006122735237971153,1953414408722783164,18217375813627799195,7768358470412266629,1982197336634405182,7041854903479284145,941787981601886654,1040176344205185759,12813270224544575921,1284037930100314545,1016516289383567643,1004786926669730225,795759712559766444,9430268274495527707,813759669684007345,795812269967215435,5407498563272510283,795812269967215435,12817609904232340444,14827202101497872560,3310674254875400980,1360282503123770198,13030797068160011019,5574415496814965974,12777803974839563473,14511406202027695897,8277444458269505479,1333873953218120551,14391177581302493525,12775384130124262907,15090251930810389684,15686509310331711930,7040911287040552446,2895234801314857695,3331452924546178939,1949561498382573105,14678853768697527067,2512781814362151861,3311205425057041977,13723276992394113319,3310395435298917136,15577379054658183096,10023758931088748703,4374734640387150619,15817450151614799676,16081381799296269150,14262122631572737666,3581923070278027442,13499171644286352307,16083794721568963435,1361510109500365553,6142381520021040625,16092904449373827551,8459254714514]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w282,w0,w8,w21,w225,w237,w252],[w282,w0,w8,w21,w225,w252],[w0,w8,w21,w225,w285,w237,w276,w252],[w0,w8,w21,w225,w285,w276,w252],[w286,w0,w8,w21,w225,w276,w252],[w8,w3,w21,w490,w225,w237,w276],[w557,w0,w3,w21,w225,w237,w276],[w0,w8,w21,w558,w225,w237,w276],[w460,w0,w8,w3,w21,w225,w237,w276],[w460,w0,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 498 [12968978609182809373,15110059099144541503,2014500816273453329,13992105358736339377,13960141655099589343,13651218729838440887,13771427680448352689,10583187742305476379,17009532527779496370,6183934554961666044,13453935761727552526,18157417605188247503,17429329805653535516,7781212276366109709,1968549245501751519,3311784195943161693,3310638039920992102,5907624861086324039,17407221234825093116,12915302118614617629,3185605247401443761,15836581335812707039,14326731973232875718,10039303723948048082,12884467313323197228,13751938050424195937,14903198979384421544,12808731784573006530,12806198510017962426,1974295495774509921,13452728045596750095,12745710045928538554,3174505552662375921,9430533203349535676,4846789855445704637,16297193018506495956,7161327336844051008,12987048382844581171,2184901278037049411,2470091591854551735,16335193940339599143,2608520101487587874,5933246236630168635,4819610325558146078,6056818286134510382,2307034071093158996,6062748041067848242,9023938349277468594,14711900762986456096,10055161633805939634,12836300972511966236,3595045867485485747,6061321734739280948,2675757562789569108]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w0,w8,w3,w21,w225,w237,w549],[w0,w463,w3,w21,w225,w237,w276],[w0,w8,w3,w284,w225,w237,w371,w276],[w0,w444,w3,w21,w225,w237,w276],[w0,w8,w446,w21,w225,w237,w276],[w336,w0,w8,w3,w284,w225,w237,w276],[w8,w3,w21,w254,w225,w237,w276],[w0,w8,w3,w21,w225,w237,w276,w298],[w288,w0,w8,w3,w284,w225,w276],[w0,w8,w3,w284,w225,w237,w276,w272],[w0,w8,w3,w284,w21,w237,w276,w277],[w283,w0,w8,w3,w284,w21,w237,w276],[w282,w0,w8,w3,w284,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 476 [4846685403375383220,4774064369758098499,7163452610752889058,12987048377442317619,15812332789916893251,2825910968442423083,11921433325551626114,64363323337289200,4120213217635535252,5204914678991716580,3130763233882978107,5131630903124210759,2546599832599339655,16439041537358385887,816571162901386385,2162259014824500779,16505165087223951586,10583286882014814753,6159558263697926501,18495515902116987,5527266138097114948,5527120235016898516,14649282473187599563,17994614770903634655,3313717921747523373,16126057332097659961,4666816303745517202,18210824693575396852,8678968747874818349,1914838537726275064,4270486442154230012,10583207362921949243,73100221919682571,11270590071876913217,5264295963291568580,13007667327440011496,4652695264270763185,9287548722404344137,9933976367088721796,1089960267834646400,17391374397592285462,13299937901908052269,9227787727345295362,10583242521531093051,6901892731460435129]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w8,w3,w284,w254,w225,w237,w276],[w0,w8,w3,w284,w225,w250,w237,w276],[w0,w8,w3,w284,w225,w237,w276,w298],[w0,w8,w3,w284,w225,w237,w276,w277],[w0,w8,w3,w284,w237,w276,w277],[w283,w0,w8,w3,w284,w225,w237,w276],[w283,w0,w8,w3,w284,w237,w276],[w282,w0,w8,w3,w284,w225,w276],[w0,w8,w3,w284,w225,w276,w277],[w283,w0,w8,w3,w284,w225,w276],[w0,w8,w370,w21,w225,w237,w276],[w288,w0,w8,w370,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 448 [2157475448186686644,13027574846270948457,13158221984480676684,5312481138489138028,7578991599260196811,16087997228416568332,11736323033301646994,5971634450812763312,9431689704977155079,18001348264681725828,1239298141797034541,5971616942272775300,4945760616236122555,3311306793136814152,18426230768733003753,18157157036407651185,18092184756484260161,1666167132947199775,13605933005157560497,9527978537869644831,17332716632080047944,3312713726489010989,16073263783055585463,3312713816683596194,13814158210281503674,3102416724602588661,7823315188134764539,18095392595232406543,15064787108509120799,12805564627255344307,13294700882642549601,16105295496517705612,1953336480129094450,3039351069234880507,15208428341458821115,18086759430549011743,17357208281784851665,1645271752208605488,12902596410483085078,4397115087552253971,11736217928117315588,1009845088525115404,14776223380077789681,2194061257301060608,6564870959778546161,7789939119020022784,1011694591871868955,13309457275360580017,10420083649780193460,8868071108108095632,12689897861974962912,14245362507793412533,3310175473089561014,13019908382903034052,1948652479261885617,177]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w288,w0,w8,w3,w237,w276,w277],[w283,w288,w0,w8,w3,w237,w276],[w282,w288,w0,w8,w3,w225,w276],[w288,w0,w442,w3,w225,w276],[w288,w0,w8,w370,w225,w276],[w288,w0,w8,w3,w276,w277],[w283,w288,w0,w8,w3,w276],[w0,w559,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 314 [6627991336376995856,18116927924743812127,1445114649782961951,3321157803144123039,797345641270325515,17590501652743405835,18108412318607010349,16627818689855250011,11282670501791206930,12805062031872674763,1229060828079068337,3310443147984113947,9430275599614509524,16794444376294142384,16149428447965079939,5425481304974155953,49541677629826224,13900654088266836238,136438164917699001,16191531506040965918,1029929233239291057,12731688244188547840,795730518028782336,5502003467344609456,5502075324769000268,7814307988866407947,16158374368829840907,828199449892270207,3317864564218817566,5128318768088317367,8102661998647671412,8615554632978008177,4353]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w0,w8,w3,w21,w237,w272,w277],[w0,w8,w3,w21,w225,w303,w237,w276],[w0,w8,w3,w21,w225,w303,w276],[w283,w0,w8,w3,w21,w237,w277],[w282,w0,w8,w3,w21,w225,w237,w277],[w282,w0,w8,w3,w21,w225,w277],[w0,w560,w3,w21,w237,w276],[w375,w0,w8,w3,w21,w237,w276,w277],[w375,w0,w3,w21,w237,w276,w277],[w0,w8,w21,w237,w276,w277,w253],[w282,w0,w8,w3,w21,w237,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 390 [17430836791948095067,7783646604404453618,12889026216456281873,169653201085325056,4818570843346088671,16071614481048957566,18002502626362233010,16185193569110997805,13836958084935844499,1477988916680313009,771165242290057217,12682614696775414273,3310744127447217082,16369224550114349643,17524929132442557953,5956901913464158765,8214375365365609183,13166415666216133343,12348793968479679830,6248017782238841003,1107821221503161851,16507192792827544920,16509874344427134576,5127162863808388721,5900862183269591582,8385609420107865886,13241347178786321915,14081396400269766134,3311689805783446467,13971814672955210641,6498119929230974807,13211124517906236689,13072660064641949279,16104399347204880054,14678039711899932594,3321020857302512579,12889156250057438485,17849932321025382334,14041957903194127149,6195822724699794929,1449996332618110208,18427955599623978929,18111172785173369144,12763121216708802575,1440361983]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w0,w332,w3,w21,w225,w237,w276],[w0,w8,w310,w21,w225,w237,w276],[w0,w8,w3,w21,w225,w255,w237,w276],[w283,w0,w332,w8,w3,w21,w237,w276],[w283,w0,w332,w3,w21,w237,w276],[w0,w332,w3,w21,w237,w276],[w283,w0,w8,w310,w21,w237,w276],[w283,w0,w8,w3,w21,w255,w237,w276],[w0,w8,w3,w21,w255,w237,w276],[w561,w0,w8,w3,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 343 [5128318712790610615,8319118155149159204,2915362650700522612,3832056005133524771,5931929004570461219,2176050824107404078,3665698039043858912,12937489545450294823,3312295129649460536,12836715730231812298,2509115479868028247,18051236074384187198,12874466620560411181,3107530689642422063,2475904417434116786,135870099935593123,2184846015691141808,6133350337659228387,15842303660629045735,2731242673776876331,4193383478770759438,16081873070651845178,2500166020126101154,2320018110498922302,3098509715046149618,1022850525084902187,2861951666703168309,3312713550395527931,13813297320780030539,3665846057049260754,6044443621157699629,18157121911559367981,2197844481060730658,9249973486722489931,16478868831340284718,7681]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w0,w21,w237,w248,w371,w276],[w336,w0,w21,w237,w248,w276],[w0,w284,w21,w225,w237,w248,w276],[w0,w284,w225,w237,w248,w276],[w562,w0,w21,w225,w237,w248,w276],[w288,w0,w225,w237,w248,w276],[w0,w21,w237,w248,w276,w277],[w283,w0,w21,w237,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 416 [13489884752315266528,17317098482404361003,1018710730995694637,31247486621323744,3536173637970236702,2315460635528388689,1094983576355352050,16365565641213760039,2175767125106368081,12746122844151099872,13092733512373564850,123198470483195314,14051268220907741426,8948072880878728902,13898138139767992544,12725935596637285382,13601679591057985553,2115384630328657397,6594947373430060464,18285422634001101164,1011835329567517741,18171445521442488172,16127722301262077455,17297532256925105682,12761815897958587693,15194885594035334641,17704126985232316099,17301469857612258605,14051313429350402573,25629637972668854,1225290302071365659,6558855004324493792,17294351702012156699,7786161905734840621,12961670965348756507,13490166231586643458,59355027124146987,22523497088561409,15194897010613039109,17668559442058096214,6783919902197906733,3614370556958220843,2184777012965410082,3593905702203895280,976353355038]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w0,w21,w225,w237,w248,w276,w369],[w282,w0,w21,w225,w237,w248,w276],[w0,w21,w225,w237,w276,w253],[w296,w0,w21,w225,w237,w276],[w0,w284,w21,w225,w237,w276,w252],[w0,w284,w225,w237,w276,w252],[w562,w0,w21,w225,w237,w276,w252],[w288,w0,w225,w237,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 384 [13048812347118236945,12689747176337379761,1949585528071501057,3581257057159824095,5267445379085628,14075196614646243921,1543445293295154115,2462895872802631157,5886456970058486197,5998255233533171653,13066837762369612558,17107973679540276822,5900064254363652435,8932135466746045717,16077391975345771827,9215470105506175698,5903009352846139728,16234682745088979742,3311568767149088337,18075302361723691901,16221312110846262573,1373934000582032082,12489908714518719825,1953205569022016572,1935651608627901409,2016818737912156589,6853649798531063067,1953186825877002968,17428034582749171997,1932575162933124485,12523695631838989614,17808041334728741183,2076666394394460717,15194885594063102687,13605777092940848915,13322455956889403313,13394513558442284017,17373705463475712433,16347804641919720221,3310624845646115258,16220577937783329214,2078377272477094320,17424911434350534110,2093637955990161933,16073780337558724831,2003589397804357186,2169516821399331551]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w0,w21,w225,w237,w252,w272],[w0,w290,w21,w225,w237,w276,w252],[w283,w0,w21,w225,w237,w252],[w261,w0,w21,w225,w237,w276,w252],[w261,w0,w21,w225,w237,w276],[w282,w0,w21,w225,w237,w252],[w0,w21,w225,w285,w237,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 401 [7731954131258971825,6112195366927231821,3310957084865024481,6287833294110319086,18315560469845316881,1293341306895957116,15330499126140964142,16261772223418674682,5480316496457366225,5985634846312837436,15108825726999796653,3310393859767619896,16090826766972740078,12914548497532769778,4312182209402449467,1025610375565774158,5633423752167644859,3311521842999801313,12623013352821677967,11480733050353707963,4483567884127285680,7762916835060968209,16091890681947283221,4346975492892867106,4340554345029653485,1996984402067817183,3311217212536050974,16396859403729714424,13167317176586288657,3534854078581790395,17502418968263929329,3311242159682990637,16104005912438945231,3879282760716041920,1949587351669800187,16077312703042404787,15110059115112259264,5842835636301055665,17373510216263389919,3310563634804936237,17853821630835515330,17500934473322442029,278971921779863038,13509969831991943664,16135565194459336927,16108863433165428688,17091355061959654882,16110552336541092339,1007103031471108272,1005362422554291467,17415900465127511307,3312343593481145101,3970598166076415]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w286,w0,w21,w225,w237,w276,w252],[w3,w21,w490,w225,w237,w276],[w0,w21,w558,w225,w237,w276],[w460,w0,w3,w21,w225,w237,w276],[w460,w0,w3,w21,w225,w276],[w0,w3,w21,w225,w237,w549],[w0,w3,w284,w225,w237,w371,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 357 [1950369919545318683,16586178745251900699,10230801016190624479,1953894829649121715,18424493115619085853,13813031688628694829,13799838421439426047,4327425979803742433,16374562555134483227,15293696586153059156,12838388286615454727,5828311182915555810,2500027887518614558,16285617974300450347,3666497461863611712,2675773841926841122,9762992766814643470,136530924977408128,3330147093035494176,16159053439918277429,4747671602719773728,4747671777805656189,16303932380838773216,16293518836965110322,296728374051618883,2184776549106852894,5634690269331997492,290433995561377333,16505170513427972160,12686177394385999281,12684321138659405836,10172742091849729,16431520684217274493,65920]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w0,w446,w21,w225,w237,w276],[w0,w3,w466,w21,w225,w237,w276],[w0,w3,w466,w21,w225,w276],[w336,w0,w3,w284,w225,w237,w276],[w3,w21,w254,w225,w237,w276],[w0,w3,w21,w225,w237,w276,w298],[w288,w0,w3,w284,w225,w237,w276],[w288,w0,w3,w284,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 416 [2184776547884204515,2170984969826869731,229105400554733040,4464240692646782242,16335166138674850624,16366798124782728001,8233187548684628818,17524300416631010,12838043031133562178,16078732882870603298,4486116640385018306,135704215679812578,13578928875417691,9011720645327723291,13838087068196035419,4616440366902808086,6560789666550012763,13093951603154481759,17802572069752061113,15308015195626650925,4464673389792198855,12996204888608724000,6576948563480016309,868192239510144436,278955290320899163,279200478234849480,16126242287968449977,3133426848992377603,3310563615632524255,4718946934818279885,17371581165432766785,578643360497127485,4463542274253063240,1157499871479660768,9434114347673439179,12806128133373803704,1478339639807515409,16433073088868390928,12737336206331420160,411054395048720341,16159401121208716062,4612827387488113075,15397459072000]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w0,w3,w284,w225,w237,w276,w272],[w0,w3,w284,w21,w237,w276,w277],[w283,w0,w3,w284,w21,w237,w276],[w282,w0,w3,w284,w21,w225,w237,w276],[w3,w284,w254,w225,w237,w276],[w0,w3,w284,w225,w250,w237,w276],[w0,w3,w284,w225,w237,w276,w298],[w0,w3,w284,w225,w237,w276,w277],[w0,w3,w284,w237,w276,w277],[w283,w0,w3,w284,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 499 [7807835251096124763,1950600895207833708,1172079074460331008,12990642802752685023,3139077067300224498,1157449359541319183,1085755585241822735,16075052756250598934,1130690552259484931,2076443034537492705,144711141649801006,13904215897890086718,411431434431628255,7782339368127257390,22822623250538860,19140573563773179,15195087743466992644,11212627250872080335,17802618330468643012,14671444417510624301,16347909378799246795,17857914687714294192,16091429577780638013,4463279195220166147,13596583964168686657,17349857938174459388,1432022901747646781,15077484289793801722,2585008948121572319,15209746094830255280,18208937159648212951,16100638202276823613,1977351884174654914,2174665840781276943,2584852898109257487,9384928931950249942,15105704240412037348,16126178869951584215,15275435683326245923,3313759887158133471,8138487277154061614,4675089636015875039,15915479052289457652,18217117525737725708,11618711203908227901,18287745695483941373,17353177583484604875,16231885588129509745,12761861236611871152,16068867726054912273,3310449819431214627,16077311032289136659,15050820978882385459,17812826558736318969,17730534560092893501,1282906955190106945,17806983294786740221,17064545806330568544,8212933905804554513,18384784176191321055,1252277996125737312,13605688057901349837,5998228253647187455,1023407195306001840,1009948931901206960,1431880885651653599,3310264474905806268,16075247181836086301,16195217092973237474,1176352032972549617]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w283,w0,w3,w284,w237,w276],[w282,w0,w3,w284,w225,w237,w276],[w467,w3,w21,w225,w237,w276],[w0,w3,w21,w225,w237,w276,w469],[w562,w0,w3,w21,w237,w276,w277],[w283,w562,w0,w3,w21,w237,w276],[w0,w370,w21,w225,w237,w276],[w288,w0,w370,w225,w237,w276],[w288,w0,w3,w237,w276,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 414 [13849762884069557680,13902704674693463542,1748486770698634207,6605951577508623327,6616137468378831724,16094734064836821983,7836534661953950384,18217502456923212815,1012414696475440189,17055690319582002385,13605650730798145969,12692233428247269311,12804528549206396092,16105183547348615089,7151144682032967987,12747473653645697019,9362055691995136481,1953227094882175774,1016439679793615583,9634425841370391263,69163990202561566,16788245398534505439,12811381716586253073,1959542729111179697,17372706206443405747,2390443810729616445,14140726823208312449,18104386678950722555,1289223502847544529,1154418062592553189,16160317409067072286,12758610749580771248,3124191733642280882,5768215000129127211,12745462983388300561,16238602685727506917,1639787137935088385,16147059292723404862,1274815566991076848,1009896198870655003,1971202255402098704,7799673672064244571,14136218704843381531,1157454867033096448,72075241284763920,6587741085038391553,6043621748435574779,16003294353819459089,63070869665240031]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w283,w288,w0,w3,w237,w276],[w282,w288,w0,w3,w225,w237,w276],[w0,w3,w21,w237,w272,w277],[w0,w3,w21,w225,w303,w237,w276],[w283,w0,w3,w21,w237,w277],[w282,w0,w3,w21,w225,w237,w277],[w0,w21,w237,w276,w277,w253],[w282,w0,w3,w21,w237,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 357 [14816280924500393440,1233542224451842528,16263039970355634540,1045119470981414929,12804031482798018993,3312416981006868241,12747454217151517140,2162261861135483365,1521656914233020693,3316160119210706206,16163508213772473311,6142335614640479008,7783824024436888543,2246717237102035712,16198603986840322065,17369894338479267857,11394415201854965053,136042742615584288,2176802339852004158,7740313738750934512,5933439398115818556,7734570298848217125,4464611413972057173,1229019610055427461,1033069099252661749,6248151976857441672,1888097968672681579,4463364447533094174,3340355766376849829,17565107632276615903,15195115722002257213,8965396902500693335,16571840359743323387,14320672120336349985,13814439273952057015,4544550210867905014,4465255069880661965,17371473724064103605,1248152264509608765,22948065509]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w0,w310,w21,w225,w237,w276],[w0,w3,w21,w225,w255,w237,w276],[w283,w0,w310,w21,w237,w276],[w283,w0,w3,w21,w255,w237,w276],[w0,w3,w21,w255,w237,w276],[w0,w3,w468,w225,w237,w276],[w561,w0,w3,w225,w237,w276],[w375,w282,w0,w3,w21,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 366 [2173869392536666595,6116770320836604389,1023406735228019171,2172157956796129886,17488236201509913061,2532679621273392701,7940468732692320991,289391469884550645,16297965492516437488,2833854134410703571,3111461662261518930,2469729559042466594,16365608130033229365,16527651272535434072,2622184814483221281,4464509928046059314,16155351822845542517,16514144871706279410,3124123763456326453,7367325708417415439,13165559094124273451,3258464140750160722,10826076394696425395,16069638551903351583,12719359357525887587,15352243434242170639,18100529531695477234,13598580266025833247,1964111161357945676,1016578961556223003,9025743329301737960,15066871806189365268,16158506307752676636,138681299035611569,584934760924702782,14394160948529074184,13669061348787228247,6057704874448893903,18426424788535721909,26950907417321261]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w262,w8,w3,w21,w225,w276,w281],[w238,w242,w262,w3,w21,w225,w276],[w238,w262,w3,w21,w225,w276,w433],[w238,w262,w8,w21,w225,w248,w276],[w238,w262,w8,w21,w225,w276,w252],[w238,w262,w8,w3,w21,w225,w276,w277],[w283,w238,w262,w8,w3,w21,w225,w276],[w262,w8,w3,w21,w225,w322,w276],[w262,w8,w3,w21,w225,w276,w323],[w242,w262,w8,w3,w21,w225,w276],[w262,w8,w3,w21,w225,w276,w433]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 421 [8596723749577051575,4500981585011405503,14284840614081322859,12876597705622569962,9107368247492268732,12876562852021236779,4749879503066213821,15799871226948319006,13205867384140905003,15799871550356420429,11734868198604614430,8587567364717012030,16116617641772761786,13131927772300553697,12306860081658242746,12578535196307602011,11561830597047417387,4463476110178098027,14319836296580947751,15757408630382202536,1128186253943389682,13914552387968950180,12941980839158250,4682173109798412703,8349442380518604282,17711153700207541751,13243809685009534749,4464957312539307510,16103029346997100311,16094927682473736819,4463757583369236977,14029481465999994231,4463316535099637168,1070673481576471495,14612961215322721835,868258686789614282,17815673537093651636,7716986064713276379,13457298556264374219,7723352059771990221,17129162868202957787,16099079883417181040,14160407467158848387,882917504180857546,13597133700541051076,16130533957729751282,1113160680358460113,2180281428061334443,12989145946207759223,7758061098929442226,13669636218079102122,13243712650213175997,2180844126431886844,511858953003]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w262,w8,w21,w225,w248,w276],[w262,w8,w21,w225,w276,w252],[w262,w8,w3,w21,w225,w371,w276],[w336,w262,w8,w3,w21,w225,w276],[w262,w8,w3,w21,w225,w276,w272],[w262,w8,w3,w21,w225,w276,w277],[w283,w262,w8,w3,w21,w225,w276],[w238,w0,w8,w21,w225,w248,w276,w281],[w238,w0,w8,w21,w225,w281,w252],[w238,w0,w8,w3,w21,w225,w281,w277],[w242,w0,w8,w3,w21,w276,w281]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 515 [13094702086135501050,12454491407223403956,4464962491412101931,11194723498694782008,13046831375814893050,13436557635359084450,13381808244028453558,7722282091004933819,13505055299433169887,13511889304116130831,16977346524050952102,14876479647394802763,13458026582722918074,14428964501148434934,16129917613008402874,12013965149989742850,16134213810096276447,18354058240279887747,13743218182986598717,10655353352867987129,17778667473889310385,14029854834889271613,14824932640242798224,13003099400323141184,13094697183577666997,5312486940354436009,6623403369492130574,15792729898670054251,3145610702629061303,4808334440605671355,14502352122469362446,17488703438512507280,11181236293961297965,13165220954721971131,15784232244414254146,6577304145524548620,12230000412264733531,16551954716070361691,195541845281190576,13165574081284161008,1089296845697301693,18210247329027702635,17777599455620173325,16099032735693868557,13093862658647239299,16623550053246851909,13248230459851203248,13436255479000857778,13018265138853968818,12151162797769397,2242218350236238815,17490770058351402795,10655353695009216573,9364868062433229745,16103646543784666079,1988688833560597010,12422018129908547058,9199088336141285050,14607775014543078737,6465508934081947322,3289224437356899834,17523819046513396309,15437763024531728701,8593200104938430315,16562922941427848159,6494884747608792944,30478]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w0,w8,w21,w225,w248,w276,w281],[w0,w8,w21,w225,w281,w252],[w0,w8,w3,w21,w225,w281,w277],[w374,w8,w3,w21,w225,w276],[w375,w0,w8,w21,w225,w248,w276],[w238,w491,w8,w3,w21,w225,w276],[w238,w0,w8,w245,w21,w225,w276],[w238,w242,w0,w8,w21,w248,w276],[w238,w242,w0,w8,w21,w276,w252],[w238,w364,w0,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 464 [3888498491923983121,8873540018070695413,11910724372711954354,17664577637212229461,10031965351534523776,6463194792728382117,18430614510167539563,17780148322748427043,8155440029506345507,4465897729529895898,5882790773358525689,1852300627294139665,18181835120811135387,14038463168726864863,7740375703074025409,6293532372191106143,17725178003069138428,13090631510037752125,2196269857974342362,9112450780896707050,4466059982432506591,7736693685327489594,10135977949157559326,10023986259194959244,6509589782867877003,15792749891562656959,2175838827654012715,3107492724170981856,5988418759933723144,11998679210876280883,2162725676025819834,3098661856359054120,5920025862577076274,17483624816038783064,5994293452050447645,5989839317292428069,17700006710978060722,16531340229956271389,13072561729603313568,7196518520236233121,8391458945380824958,16335861927279810434,2184851818253917746,163032495585110852]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w238,w0,w245,w21,w225,w276],[w238,w0,w8,w21,w225,w248,w276,w433],[w238,w0,w21,w225,w248,w276,w433],[w238,w0,w3,w21,w225,w481,w276],[w238,w0,w3,w21,w481,w276],[w462,w238,w0,w21,w225,w248,w276],[w238,w0,w8,w21,w248,w276,w277],[w283,w238,w0,w8,w21,w248,w276],[w238,w0,w8,w21,w225,w276,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 375 [2175998086038287034,2585099385757508064,3738583840316072626,16077324966221112147,16078331865422280579,1249040241247301747,1157801904780260715,2184909862912481872,2677197459334902723,15792819587676132071,11935629016542468907,8601383693471856037,4499661170048246245,5831516374085550570,12263858847397045467,16319732215448986789,11677845016368797616,6501575198940741109,13072561564869677290,1674761482327627094,1306807737786818411,11042254211625201920,12746624537506185461,6246500047801989047,3338077978029462891,1018344656764400923,11808186495514616799,2827683000850849319,2162326929238384427,4468101583977558499,17776679558915707363,16227432335051302973,4464660689221706737,17922269397175195113,13072561497776569104,17718272669466454870,1097818452647032187,229981905952503057]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w296,w238,w0,w8,w21,w225,w276],[w320,w0,w8,w21,w225,w276,w252],[w238,w0,w8,w21,w225,w326,w276,w252],[w0,w8,w21,w225,w326,w276,w252],[w238,w0,w317,w21,w225,w276,w252],[w238,w291,w0,w8,w21,w225,w276,w252],[w238,w291,w0,w21,w225,w276,w252],[w238,w0,w8,w21,w225,w252,w272],[w283,w238,w0,w8,w21,w225,w252],[w238,w261,w0,w8,w21,w225,w276,w252],[w238,w261,w0,w8,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 482 [4466361865235814627,12922500655337094072,16229760372686959959,3683473077686329137,10127657172771457676,2065673224304506538,13383198550527752718,17494974759827663561,17988466723625085456,17921746460817894416,4338165869464828221,7907315361574949109,16081348407535176718,13054900441791395362,13135701358627963592,10020782647467494340,3182937705321278491,3362695517663177643,12157666268731924396,16931632387340477323,11212744516020791472,13420157590476308140,1127363173119992799,17370342247393507761,17428512602789177917,14601149141615315517,4467237538326508483,1953415507760701432,16139804018175939551,17081585732508428224,1097102708323569887,1128806450059161073,8939065743897501946,16112643048961188831,1962990059518818240,13380357080206761130,5410149617508926921,1278032165079725643,5578600108474961483,13029218088622201707,4818598392263098137,16283395545451050263,4463975646662826419,14601764087134903611,13524753745102454261,2013402650606159307,13448838633706110451,3584638671849066987,4340584100486783711,16090022202817164255,12867873869725935027,4369275284101773254,4465920322648875743,5421755281270652138,4466360030629904655,13526199413250157447,16103564887470248758,16093531159973027219,5840953741740852915,13526204909306421471,2158101723784589590,1518246568185951663,391881504053]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w238,w563,w0,w3,w21,w225,w276],[w238,w0,w442,w3,w21,w225,w276],[w238,w0,w8,w446,w21,w225,w276],[w0,w8,w3,w21,w225,w482,w276],[w238,w564,w0,w3,w21,w225,w276],[w238,w302,w0,w8,w3,w21,w225,w276],[w238,w0,w330,w3,w21,w225,w276],[w238,w0,w8,w310,w21,w225,w276],[w262,w3,w21,w565,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 412 [12878197830205392004,1740714314030390146,1953174314778575960,2500258949775698756,812128445084681026,9815650549262682155,9621134054156945543,3108963905974248226,7071182159446223771,6159562779593706379,16149400474064137083,2184494322558343969,922186949445624610,10538996128255577292,17409661739239997505,13452440357921958717,4299530829786557251,13277043368325851963,8683019742505085836,12745410440394647554,2502158472466602769,12961195067111310382,10655283240680731347,5945279403400487607,4049346294689835806,8225587396688233608,3698337627421947736,4463836287017374240,16156866742702713737,16336725561576463857,2157820164918390785,3612420312251888335,15789139648277783349,926347397712491236,6603935172474493708,13469030203383986779,5023453515013320937,1989454]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w566,w262,w3,w21,w225,w276],[w238,w262,w3,w21,w225,w276,w281],[w238,w262,w3,w21,w225,w322,w276],[w238,w262,w3,w21,w322,w276],[w238,w262,w3,w21,w225,w276,w323],[w238,w262,w21,w225,w248,w276],[w238,w262,w21,w225,w276,w252],[w238,w262,w3,w21,w225,w371,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 410 [11810509115634473847,2181973888493896734,12890461769132825514,5599978038088807493,8552590242974187383,12961319231380210795,4486687606271302312,3254700596134589407,3155857697749740407,3160360544949177358,12455755069162437391,2210382576411205548,14613815614119914186,16072292380941869258,17946804773944426419,16099120665308634173,895894629780419523,900398528693481179,6646747616397700827,12451269534894788315,12736392960304996126,1089321887624907964,926575815632485561,13164283081086983131,13492219049828793030,17779567787832099807,12411349993819774013,14126680066893720748,16081106305453853760,1021151476605694915,18370710213371475386,18067214717277102056,12707757068748753725,13460612635049194169,17779009305215455474,6583025891124485181,6587565155892800411,14717190404649409435,16087134631253761835,13411275471471754947,1868997004775632569,7757929604247519967,4465953383582246943,12802641623625490205,13458659902935135929,12442388010432680182,15267110656894574443,4467208776314697395,13384339343043959629,13102061393409078974,4464965829057902262,12989142250328153965,13093224169428684357,12736395526447330421,13094697183516405965,5312486940354436009,6623403369492130574,1542151019]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w238,w336,w262,w3,w21,w225,w276],[w238,w262,w3,w21,w225,w276,w272],[w238,w262,w3,w21,w225,w276,w277],[w283,w238,w262,w3,w21,w225,w276],[w238,w483,w3,w21,w225,w276],[w238,w0,w3,w21,w225,w276,w484],[w485,w238,w0,w21,w225,w248,w276],[w485,w238,w0,w21,w225,w276,w252],[w485,w238,w336,w0,w3,w225,w276],[w485,w238,w0,w3,w225,w276,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 416 [6565758649983955636,15792729900083704500,12261942364796072634,14143188177555350571,13380963811263037504,3128669318883817147,16461911955429277892,14821572532708065472,11190668813332231600,5022046141599300251,3117717083818495579,4320837717427182379,30241309104714719,15810937891132130271,7714118565128029151,7714118565011178463,7759354572350487054,12996057796465047226,17357630418726597301,14789243639882034493,3160750664728632107,7714150777248590379,17488606411320142635,13525069185276707117,16099167087059811826,17776238474374657491,16870053001883674497,4466059983244181057,6791968086438439661,4892898105245821787,12258150288589700532,1433450504738717169,4464679802090103073,4007933232173263597,765858958913387116,11533729309568752414,12321072302760005889,16076251357473565627,2179172933096349923,14533364118069055722,11808770541544909850,3386957875760860746,4903857869126357069,16256757745848421377,7999599882820314113,13835273834678207810,2162030066024427520,68]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w238,w544,w3,w21,w225,w276],[w238,w0,w567,w21,w225,w276],[w238,w0,w3,w21,w225,w545],[w238,w3,w21,w487,w225,w276],[w238,w0,w568,w21,w225,w248,w276],[w238,w0,w568,w21,w225,w276,w252],[w238,w0,w3,w21,w225,w276,w488],[w238,w0,w3,w568,w225,w371,w276],[w238,w0,w21,w225,w248,w276,w281]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 343 [12683231795821874663,16878930532713041421,8133063185545685520,12745427739549493790,2207061389390791149,16649217513508570084,15784568793610854049,4749627355264312350,16196602864158761054,6601040439191123377,6791966680472817307,1106581540395475935,1011621459740652976,3120499734518870171,2450134509997992795,1248512410719553968,11212574395956141573,1133527981815896593,11199216127429179837,3536357174200307473,14534612535457290677,3321881782474635699,868710149539423402,17409527528490281758,1027272862136892989,505779824436004679,16144354004492880967,4774449892688595376,12961079413331344880,6147745497184335544,12877676676767616602,4464573905521168726,14205802103964849566,6035734125462413143,10]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w238,w0,w21,w225,w281,w252],[w238,w0,w3,w21,w225,w281,w277],[w238,w374,w3,w21,w225,w276],[w375,w238,w0,w21,w225,w248,w276],[w238,w0,w569,w21,w248,w276],[w238,w570,w0,w21,w248,w276],[w238,w0,w21,w248,w276,w277],[w283,w238,w0,w21,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 396 [1883620350499879626,3313579360022034874,16116073971138487665,6463194793659727075,17854153757864116075,17777896522934741795,11173882650405442851,17853726005520570801,15937656606251396669,1359923995712137852,12760234266090200916,6169436664107854678,5860782071227366460,2819945315263726592,16437753706162552295,12674219698096172467,5901604353087119166,3110767976567454373,4196287930745622538,12760204439257672282,3110613340889901910,703369861997144987,4463677606215148318,2458492483030606351,2172157974747755040,3142155750661292515,4157632088190458715,25682414367120283,7926649818188034274,231138325924918107,7722357327145075504,3530847064684282847,17502569515791367228,3151166369239721307,1166684551990654291,3698352585842905171,2446544411877921589,12877236308222550706,2175766446466678258,135985750804922853,123678]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w238,w0,w21,w225,w276,w253],[w296,w238,w0,w21,w225,w276],[w320,w238,w0,w21,w225,w276,w252],[w238,w0,w21,w225,w326,w276,w252],[w238,w0,w21,w225,w252,w272],[w238,w0,w290,w21,w225,w276,w252],[w283,w238,w0,w21,w225,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 358 [1638103819925547963,16550233785484703006,5998250510836830448,7762814148200969579,1536665567063948139,5995754683141918949,18139290961508896526,4579934188743687229,2184496212432785893,16117290855691080163,18058204868358349555,4454863072844036669,11588852198683944282,1057189085231226638,12964396276876644156,4463365469997554105,15266982773590567531,2512802081245444082,16419979991660610502,1097932500875737037,12934262503814177018,17572792521624270843,17514766800506457588,1107672202555159085,12089171995148631537,13030003670515623219,16081812089296180921,1509796159002711874,15083928902050242350,15195511741768996116,5900154483036512596,15929571714067140894,12798009385043038993,15058833986243205561,1852872512639328155,18234825366995704606,4454512287519185872,11177398760881657169,3701307149376926689,13528212787873113019,16082883197705993723,4464126902031825186,2214379291355111775,17572850247159132467,13581819]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w238,w261,w0,w21,w225,w276,w252],[w238,w261,w0,w21,w225,w276],[w238,w3,w21,w490,w225,w276],[w238,w0,w21,w558,w225,w276],[w238,w0,w3,w21,w225,w549],[w238,w460,w0,w3,w21,w225,w276],[w238,w0,w446,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 335 [7740911500530787274,4353641589346280159,1996984402129968956,1242498533250382878,5866989010959119723,6034610149068497233,4353641579562471228,9024640514421677884,6567056749426883435,7740486054962257678,11591999707187110331,3849261832571444570,1032258156762673381,14933361540251979345,3612418370105957957,2176661602312338930,3108079965451723748,4774587745141936354,4748216924312298366,3823050179947389470,16365590950875095582,16437664622265384513,16446620149401992737,12990866080607256097,4615705645088457394,9746320787321934884,12988914736421826624,2603699968751636002,3522582178190535461,3595315280389201950,3595295419705581598,16289015395979026974,15552648970753]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w238,w0,w3,w21,w225,w482,w276],[w238,w302,w0,w3,w21,w225,w276],[w238,w0,w310,w21,w225,w276],[w491,w8,w245,w21,w225,w276],[w462,w491,w8,w3,w21,w225,w276],[w491,w8,w21,w225,w248,w276],[w491,w8,w21,w225,w276,w252],[w491,w8,w3,w21,w276,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 365 [14028726094618952932,1853710200746328752,16460661534320227295,17488083477923897377,3594641971251752253,3594631050500890654,18096622206518026014,17452058786985878130,232766471261003581,15942165105284698594,8299555899008290347,16297157326285250130,16379841700742504016,2175775448550612513,9359146887617061856,16289015396447675166,15837799854331010561,864932134936347947,1046339292894864722,194131640017296213,2175848978364171440,2442391572514210277,2464069192587993602,1953360533091716645,16516198556790100331,3580672963188800433,12952843957923894101,3683400121326982449,12746125057908355925,194547291983623858,1153259946744107294,6139905292352108005,1017901820397227603]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w283,w491,w8,w3,w21,w276],[w462,w0,w8,w245,w21,w225,w276],[w571,w0,w8,w21,w225,w276],[w0,w8,w245,w21,w276,w277],[w283,w0,w8,w245,w21,w276],[w572,w8,w3,w21,w225,w276],[w0,w8,w573,w21,w225,w276,w252],[w0,w8,w573,w21,w225,w276],[w242,w0,w317,w8,w21,w225,w276,w252],[w462,w0,w8,w21,w225,w248,w433],[w0,w8,w574,w21,w225,w248,w276,w433]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 327 [4468102024043442146,6116766055900525029,4069894709116273123,1766067604115655563,6318805893663935435,16767776837830123131,12819410453890458032,16695375013695336929,13237041563997773361,3595313391454923575,2184782041647905659,4013687172081858483,13236219913565449851,2175774854741897698,16725941710595011040,2184775822684986929,3738583840367453672,13970761987494130958,7762893701293590200,3194489794965760955,13309092051122076699,16235814941651413816,12807027006465455409,5998256749184530097,12952830544846738741,1289491728762477329,14059205838796182302,6139266459520815921,13753670894425691443,13956956244711420616,13831644803894059450,107428758703606]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w461,w0,w8,w21,w225,w248,w276],[w8,w3,w21,w490,w225,w276,w433],[w557,w0,w3,w21,w225,w276,w433],[w0,w8,w21,w558,w225,w276,w433],[w0,w8,w3,w21,w225,w433,w549],[w575,w0,w8,w3,w21,w225,w276],[w505,w0,w8,w3,w21,w225,w433],[w0,w8,w3,w21,w225,w494,w276],[w0,w444,w3,w21,w225,w276,w433],[w0,w8,w446,w21,w225,w276,w433],[w0,w8,w3,w21,w576,w225,w276],[w8,w3,w21,w492,w225,w276,w433],[w0,w8,w3,w21,w225,w493,w276,w433],[w0,w8,w577,w21,w225,w276,w433]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 484 [8887768263978347404,10055161730311080802,16091842415025279516,6071385678161010498,11196201127766151652,12987048392265157046,5931817038227636547,3117713236057094212,12008301237580278747,3117748037498418235,13237340574686391052,7545251740807084867,14028926908554695307,13118518727220155456,4270631235345947497,4284371440221504436,5530632328100213819,13308633580535757627,12340575615967277512,1031856840326465451,8626564869315945883,1496533508540831641,12761406733777154225,5533882481536975072,2056768517043829009,4254512830210170763,809279805639566258,13104142821533133579,827178779094990258,2974990642643515989,14030052803300783397,8886138324615935316,8897871062125556603,5533810186612593234,12333866290447666380,10024039823180518667,4292978533104057429,12973475982645869448,18392134306683047100,11199527152803224475,4452720017581759580,5616239620674759948,13341927075916617728,13024887008692058039,13236429478281575185,10428005466133542071,30215365134603]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w0,w8,w21,w225,w578,w276,w433],[w0,w8,w21,w225,w481,w248,w276],[w462,w8,w3,w21,w225,w579,w276],[w462,w0,w8,w21,w225,w580,w276],[w8,w3,w21,w225,w579,w276],[w0,w8,w3,w21,w225,w581,w276],[w582,w0,w8,w3,w21,w225,w276],[w462,w0,w442,w3,w21,w225,w276],[w462,w0,w8,w446,w21,w225,w276],[w0,w8,w21,w225,w248,w276,w583],[w0,w584,w8,w21,w248,w276,w277],[w0,w8,w21,w225,w248,w276,w585]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 443 [8897799407305173777,8887766019667295003,10031965512899121787,13314532511948282747,2861373317947741878,5432667510952786725,5916757440050079141,13838914986047563045,6751667383761524000,795745542123936542,5913237836201174714,13164329274363654949,3596041901287388503,3595313048063172638,135704153068659230,4908455073535295632,13892692276724567244,5308506683951071436,16193177008903143700,4261445663360492464,868293865280047883,10024075165778553804,4284958697626213515,4991126434352957611,13027579880055066804,2617235234333870146,12370112227700327560,3119952390200695637,5938442754025814907,6159600525680286501,13169061550226119547,13514382793877698491,8902344928172145459,4012957180938845036,13238526695238214435,13169417817758937912,12746150324737357755,7813243655132773175,16409864404398226363,4086938286062417840,12746114266318990459,13308668492134949687,13836171447]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w586,w0,w8,w21,w248,w276,w277],[w8,w21,w490,w225,w248,w276],[w0,w8,w21,w548,w225,w248,w276],[w0,w21,w548,w225,w248,w276],[w557,w0,w8,w21,w225,w248,w276],[w557,w0,w21,w225,w248,w276],[w0,w8,w21,w225,w248,w549],[w0,w463,w8,w21,w225,w248,w276],[w563,w0,w8,w21,w225,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 355 [16387526159881681843,4302843371652331440,4013238861318797235,11181912182407423518,14294958610102304242,12817981633435584104,16308133373385237282,7111660667624706864,64786672772036806,16368810150194112006,2427970601909362257,6226144398142049074,16297149480073847634,16574062596574094001,16581780914004766251,13312890444949115424,4087213603871427746,2586933924487452027,13417671785345835806,2184777150247611298,3235306719363867622,7053394456815395410,6926080913624392254,3163257990171997154,760083094210687774,2478304364500568907,8879049744837405222,95383777434106785,13911642015243737918,10095692883961426360,12909113555592891276,136435862542694584,4564759728]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w0,w8,w442,w21,w225,w248,w276],[w0,w442,w21,w225,w248,w276],[w0,w444,w8,w21,w225,w248,w276],[w0,w444,w21,w225,w248,w276],[w8,w21,w497,w225,w248,w276],[w0,w8,w21,w498,w225,w248,w276],[w499,w0,w8,w21,w225,w248,w276],[w0,w8,w21,w225,w248,w276,w501]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 406 [3137913329202961195,12703327370013199179,5431818223197741572,13153760407445701808,12804493856731542871,5900593060081500849,3738550964056551454,12703249248903357726,1023780626142212644,12162687951481482124,6981189974769185466,13308389847395093323,11674654804127611752,2442391572515728882,13043795799288468256,16297157068097364658,17447027741959724592,2171268413234754861,2464072285716341536,13745520486407933477,4583394053059431355,7162618469069622895,17058487696961430414,17501938464800695995,13314447759288529677,12818104777261693121,1959667388487469928,13380677949662638755,14091497098277942887,3642117472566160312,9293090847447556899,1024115621805930426,13262524210065335098,13748284268970645091,4013606031648864455,3583206860715986811,7545371588171817830,3611385194049156747,8902259872917818930,1720398731]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w0,w8,w21,w225,w248,w501],[w0,w8,w587,w21,w248,w276,w277],[w0,w8,w588,w21,w225,w248,w276],[w0,w589,w8,w21,w225,w248,w276],[w0,w559,w8,w21,w225,w248,w276],[w564,w0,w8,w21,w225,w248,w276],[w0,w8,w21,w225,w272,w253],[w283,w0,w8,w21,w248,w277],[w296,w0,w8,w21,w225,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 381 [13505084611665640428,13748292023142268470,1022369197099589227,7162570921955823515,2175290564174838718,13490166732715586491,5617964416855904272,1024484492027425664,8867085967693427579,10095905102997164411,5411975775701928987,10055140171266798768,1276689729838265190,18067188473033589627,13023788523726872653,3682601332407755572,5439118526389989606,16115489989593391947,5431874115460451076,3611900116212524619,339097866011380619,13094428191390743056,13022075517261887681,7384558379934417505,12683456287209114491,7731953856045337361,15195515769671037261,17366712320431281844,212198399251964248,1043517766821182331,1391952109036569329,2528691683123539726,16374527368421843934,2175772012845211217,13513951779066098144,1289452517883896094,4022522816105493278,3683470481445479710,123]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w296,w0,w8,w21,w248,w277],[w0,w8,w330,w21,w225,w248,w276],[w0,w330,w21,w225,w248,w276],[w0,w332,w8,w21,w225,w248,w276],[w0,w332,w21,w225,w248,w276],[w283,w0,w8,w21,w225,w253],[w283,w0,w8,w330,w21,w248,w276],[w283,w0,w330,w21,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 365 [2167053544897850851,14248187802204976059,14971388168655782166,3329586538621907807,10095817106447346555,12817840483970711595,1954089324389850913,2457591170296990566,3612022508220889267,2585113581530592549,351001379523930910,16366778402304302605,2162258945922702929,13899044344416052002,12289383085985735352,13021610914733501227,6319548132101366372,16291259222184560565,11768560173745249840,2585245074703310635,2440984335085347506,2442391576808664562,5918611847570989086,3570857194055479522,3692408448487858014,18138168041193661371,17849929296340181249,8897707623637398273,5616800360134816529,2449981145854828289,16365520432471913763,8887144809301548625,2315432184894370530,2176329465130525486,135985750802825701,123678]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w283,w0,w332,w8,w21,w248,w276],[w283,w0,w332,w21,w248,w276],[w0,w317,w8,w21,w225,w316,w276,w252],[w0,w8,w21,w225,w316,w276,w252],[w590,w0,w317,w8,w21,w225,w276,w252],[w291,w0,w317,w8,w21,w225,w276],[w0,w317,w8,w21,w225,w371,w276,w252],[w336,w0,w317,w8,w21,w225,w276,w252],[w0,w317,w8,w21,w225,w252,w272],[w283,w0,w317,w8,w21,w225,w252],[w261,w0,w317,w8,w21,w225,w276],[w291,w0,w8,w21,w225,w274,w276,w252],[w0,w8,w21,w225,w274,w276,w252],[w291,w0,w591,w8,w21,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 489 [93997386847691307,16336001843939316959,13067108432857931781,16297157190188473863,5918611731073027570,2162261213996654123,13971043462487626211,17117036089142360739,7930266866018475931,2292066115378944907,14767548973433266682,4399450522488081912,13420158363349606381,3731432322277090271,1503987790192147580,1504031940884385266,16072064274833754982,17568788068634064916,3187719474696371469,16118750246503505901,3729347727452713936,13624760026272705707,12264085431085095585,10024040300200864828,11214449750970785550,5618727118627974299,11212733517968554529,5617760744332648237,1004343258363176257,16103502610746892124,5930671386180662052,17633330368177108922,1106885287554011469,11199623910729037261,13532489755495760351,7256629085406345143,7618904976462532085,11212720821476374998,11174079360383594363,18143806833959840923,1161349269281202765,2656963311370915315,7083593924713008633,14602606090210933627,17357156497696497141,17366406898432745377,801913101992713985,11114313323459514123,11974494993964420595,17847799936444113887,3202707987409924429,15935106764875100191,3184522971449574086,14463506748488867611,7866868729075469986,3209812181036940397,1504098156722502673,16103520725913223883,3223500004710546274,4382651092587306766,2656875158684506907,16203805413495845311,1143648214694471863,10150847469435461882,16108495218299236575,1004642324318125552,16133633231428837343,1104447005214703458,17568002146517683025,17452819970872720400,1953173500145433613,17370150955374330079,18162443579198034765,14606078716728355755,1992900967737790706,14461356968594444059,180658]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w291,w0,w8,w21,w225,w371,w276,w252],[w336,w291,w0,w8,w21,w225,w276,w252],[w291,w0,w8,w21,w225,w252,w272],[w291,w0,w8,w290,w21,w225,w276],[w283,w291,w0,w8,w21,w225,w252],[w261,w291,w0,w8,w21,w225,w276],[w8,w21,w490,w225,w276,w252],[w0,w8,w21,w548,w225,w276,w252],[w0,w21,w548,w225,w276,w252],[w557,w0,w8,w21,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 450 [16114153472211503899,14714631604908456500,16076473244523116722,5416858328921259572,1005922593330712054,16481985494945414188,11194754831100570560,1005077733474475419,17492226953094917420,517349288078748685,5618163258914481119,14533754672794811555,3809971325468391346,10028510985448047039,13020691896338164875,11199720188365633972,14328687877294877966,11212613206775864226,17922278894660055775,13383039048073561165,12845637419839802873,7227700520410073529,10384730102226095603,17961726973197108447,16203672159627506509,134984972195967415,1083972371535607241,5617070852143374130,134984972329082865,134984972268183801,17387818391681052153,4962882461834944379,16069391852407901681,11791203568567110212,12882749841917750316,10068690241720197553,6002720800842525835,12910829689710720223,3310921873344616151,16342369814573211447,13746694592884133360,15686570979570402998,6226444638147561904,13899633838659935206,6139870099483313854,7380022221115123027,1949607200738253708,1989217003674592790,12922294499067435931,5994775682536355162,3842532671253929573,7403573360026020693,11177462714899259694,3842506395032984347,3739831188269885013,3209812724734931797,5989336066407974586,3534881273088697653,419155]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w557,w0,w21,w225,w276,w252],[w0,w8,w21,w225,w252,w549],[w592,w0,w8,w21,w225,w276,w252],[w592,w0,w8,w21,w225,w276],[w0,w463,w8,w21,w225,w276,w252],[w563,w0,w8,w21,w225,w276,w252],[w0,w8,w225,w371,w252,w272],[w283,w0,w8,w21,w371,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 418 [16515233311034746554,6139905194551020961,13719863075643909483,13899890987445204275,17020601894193514174,2189001668059458667,6614011976829784929,13144518991746000414,14270556276723504442,10118299238570659425,13309096466357268922,12329761086172214840,1615644839613215206,1023414619597544277,11235473281648583989,10040974595149474829,14321101690359254627,16531400544711763646,4027940259069369952,5407601340723835731,7256619189984316491,12324957635209290571,799974650137852090,1203781318775606091,4962768995587148558,5432665756250780092,1993699404786590563,5407499663855881099,797331424216685387,5898612834237631249,17133018738874238129,16090044122093774001,8970064683795266372,5842591905195111647,16072866793499347729,3797865696824966468,1390507715021482827,1202657961157267761,5529097333858439947,5529096728169176587,1004906208631147707,12746228517976465407,33036423787232]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w505,w0,w8,w21,w225,w252],[w0,w8,w21,w225,w508,w276,w252],[w0,w8,w21,w225,w593,w252],[w570,w0,w8,w225,w252,w272],[w0,w8,w442,w21,w225,w276,w252],[w0,w442,w21,w225,w276,w252],[w0,w444,w8,w21,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 433 [12902332712312643083,12809568508995874992,13028285685050683572,15858604483370149040,1516388485224520780,3810041969884656926,12732996336588468412,14173026698313142612,814109798110598340,13897857356514020428,13020904104229802693,13153622852149464560,1289241089492585320,12329760988762712843,6045690989013376587,13613271082192475409,12743412201921008102,12819121846806801353,6995516638654151344,14250205455405082140,6224307170094165605,1003265970248895980,16236832676977425644,1492012800179805009,16578677439665885461,14466046633293495745,17343840661753083060,807643016151649100,7039605337105948446,12733458893201148747,12390614170971716282,3509231320608508716,814055439119635723,5479485695280750155,14919102699660905995,806677805561853108,1951551709680819998,5425442479915866940,3696060336127560459,6139904973887179531,12160375263372820707,6108205709274163852,7302134573141527372,12324957128798288555,13021226704553163435,5618870151055365424,3698918793897790435]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w0,w444,w21,w225,w276,w252],[w335,w0,w8,w21,w225,w252],[w0,w8,w21,w443,w225,w276,w252],[w0,w8,w21,w443,w225,w276],[w336,w0,w8,w290,w225,w276,w252],[w283,w336,w0,w8,w21,w252],[w0,w559,w8,w21,w225,w252,w272],[w564,w0,w8,w21,w225,w252,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 416 [12734575405282751690,795821382711685604,814267855314750284,17343559107827419979,6115786907206767949,12733000717494340406,5407498744779289780,6139904974555656971,3585396692012090083,3692471340404317230,5420914146529043420,16140052663733838622,16481016154379140916,5515867809064369713,14181207189639972172,14106053937683210427,12731927628533510851,14036231899108913332,806338825183506657,14181205434953192671,14181202671938090189,5479485824158741709,13884796339531750923,3317800410957464514,5407469330248698699,4086325426770348875,2031617984574720779,13024604406017995235,12746888393766056416,10019248365813149876,14177530369265765134,310171960054439780,5616183396323237473,3723126327346598325,16360326458366747579,13492233760272633332,8236505241083644702,13064362738227035196,14723638942290943499,13673742922502491589,7690658027705840820,11190208932609741077,12775475253657804363,14250719952428393657,1057021433449139661,11212668523125237405,2183012013386226763,1217302107104451345,1260079886]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w0,w8,w290,w225,w252,w272],[w348,w0,w8,w225,w252,w272],[w261,w0,w8,w21,w225,w252,w272],[w261,w0,w8,w21,w225,w272],[w0,w8,w21,w419,w225,w252],[w8,w21,w373,w225,w276,w252],[w0,w8,w21,w514,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 400 [13899898909168046060,17851919193592978533,17635750902170942210,2190440329747587101,16347829350167303391,213843679586941374,15327079607159434363,13142826317333263977,17676051051967380247,1753271669428211185,16480290499966841318,6981900259271527922,2223840771858713358,14043558203526857185,2182887353250233885,7270130634456766385,13581901398844136462,8891430237903400091,7268558838906836347,14319132005053109938,14395698763194481691,8876066364975746587,3185024945805268347,13581848297825701361,3913049169295359083,7729951520275493601,5554431574802262861,1521676466299068753,5850990783273768222,1289350813755104275,13674585803394890547,3536650300349464011,12946498437364104350,16074159932167622202,5827515193018855524,17049450606934507058,16112523966287110043,14536495755825510899,14296895144680544692,17581708131856858728,2158577495926861292,134910407105965248,3192056313265779708,9677658084347010829,13313125135800185062,11176542713084498393,7040968349295778715,840943578684005174,1006946904850533259,27554799503]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w270,w0,w8,w21,w225,w276,w252],[w0,w8,w21,w225,w257,w276,w252],[w283,w0,w8,w290,w21,w225,w252],[w261,w0,w8,w290,w21,w225,w276],[w0,w8,w594,w21,w225,w276,w252],[w0,w512,w8,w21,w225,w276,w252],[w283,w0,w8,w330,w21,w225,w252],[w283,w0,w330,w21,w225,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 457 [4086568844536753292,5452629597112460511,7695152076756138170,2208596563274411022,3272521397657984812,16124661221221553375,17753578300381199232,16108491919763561485,16094754500745493952,1242762537304194496,4921860176511476154,1591612800177475814,16595186151647499487,1926047462082134241,5409078999574590316,8421486048485395814,9605602622556942640,2374757951540198267,1301360113965556959,17641955769512407307,17442377920028139296,13237562404326400288,12912135025235988279,843666202869567664,17493901528418450299,3796828104084428621,1036611559847408817,3223317627657444273,13937821533681560683,2000387017638563314,2262178184529939214,12768356812571784497,13674021337317892439,17416766393302497473,5425442598406530893,12803963655767673627,3538481905190800225,7690471524476365579,1013556982888958859,854745548849957707,13135675250052975435,12803938985190844600,13021748803495702704,5616187406308715028,13021226903238544150,17530065782596120123,2214393445604210509,1217022009152420700,16140052869892137758,821711155965589316,7930270166560084145,5616519902004214651,3695007724878902135,13490548023278677553,2214379291355111710,8421518212164177393,1022655384050978761,12596590555617]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_70 : List (List Nat) := [[w283,w0,w332,w8,w21,w225,w252],[w283,w0,w332,w21,w225,w252],[w0,w8,w21,w507,w225,w252],[w283,w0,w8,w21,w595,w252],[w283,w261,w0,w8,w21,w225,w252],[w283,w261,w0,w8,w21,w225],[w283,w261,w0,w8,w21,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 365 [3985108647622423483,13099462661835617503,14678864462338280955,12731973271089769397,13238015405956770576,2656875504757247479,16077342164073304010,3779891376933781108,12826778542762812179,3738285366164978619,4481610626313894835,3681778456472880351,14016573467221102129,4450370885515522541,1395635530444774849,2158352181698097950,3696130581089017664,5452509724693175883,13489144211380954294,2214432063618727139,8897911158606083041,3205290989756473787,17523923393569819443,6787221763072176947,17711456348888162092,798207520949443133,4304230754716987659,10317170293746114235,2656908223779746783,16226772528795993036,9574404524848389681,12962231518879748595,14232746172401709547,4472615059019996691,4463879898949466931,12746049941009199963,134884796009230567,17561590997167586229,8876930433571350349,2159154634276220959,14106060961158736976,1025625206784443330,13497321050140172219,3205157723322434017,5616775715539452383,1707641339144534994,4475]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_71 : List (List Nat) := [[w0,w8,w21,w225,w518,w276,w252],[w0,w21,w225,w518,w276,w252],[w520,w0,w8,w21,w225,w276,w252],[w520,w0,w21,w225,w276,w252],[w0,w8,w424,w21,w225,w276,w252],[w0,w522,w8,w21,w225,w276,w252],[w320,w261,w0,w8,w21,w225,w276],[w261,w0,w8,w424,w21,w225,w276],[w286,w261,w0,w8,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 484 [10095816996120370107,16381053856363408235,7040845012408213072,10040974452528035403,11897202598524302645,3738325359092509867,6247995379237499733,17380890059077303054,1031699321602140237,5995789967410147809,3195168555000878389,10134991150027324443,12361067659426838067,14463515449777003354,11919716157423840162,3216636790468587937,1926316584286368593,16539555347574969114,3849261832586542240,7762916833846800613,5994820030617171283,1984977157957694771,17979740919922695052,1962459046990438429,5425537592125087532,1993865083289832246,5620412910462012245,4340620380222471191,14535854385668037403,10055190290050491370,6524462020251728563,4336293106990097349,16099573425331022350,14106055492338109060,1504098156723028242,12881180101047404475,5619231054128508247,3174653737407753416,9430304653938814317,1021398113416068606,16120720571217773791,4384339934253862020,4353640239647824670,16134231374600200123,14109498218624450049,13914930719244862407,8949712146993482555,13487275634735197756,18141274322343050284,7155644990392957005,8875524288563391611,3223499851764392645,13577628487574564077,8880534977799528045,14232745974370675756,2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_72 : List (List Nat) := [[w261,w0,w522,w8,w21,w225,w276],[w430,w261,w0,w8,w21,w225,w276],[w261,w0,w8,w527,w21,w225,w276],[w8,w3,w490,w225,w371,w276],[w0,w8,w3,w21,w225,w276,w596],[w557,w0,w3,w21,w225,w276,w596],[w0,w8,w3,w21,w225,w549,w597],[w0,w8,w21,w225,w549,w598],[w0,w8,w3,w225,w371,w549]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 379 [14106052228411612988,12952609875175230962,17870810248313916923,14107459602545082397,3714215406456259266,3331674422501915708,14034506026123574033,16081326560753662898,8932412609157842580,14327493111705366828,1212243323068632562,1644215654658663980,4376439175208296270,16626182413662032316,9893840791017601808,1843343414769990843,14669595804503359868,3714215361005886411,2190404560535077228,4630831006447518388,16293572095361574213,16149381476111425025,5901788902179259457,6489223841065449275,10644604662932249614,12989917473900298882,7665379064188943794,12990480452555588538,6075888422814396610,12995618978216123150,4923087508053703491,6004762742914575340,16603624399497483957,12743412218564261393,5995754673835240393,7217910385533597011,16293568138551878174,16584054025943778371,135141115428922966]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_73 : List (List Nat) := [[w599,w0,w8,w3,w225,w276],[w336,w0,w463,w8,w3,w225,w276],[w0,w8,w3,w21,w225,w276,w600],[w0,w463,w8,w3,w225,w276,w272],[w563,w496,w8,w3,w21,w225,w371,w276],[w496,w8,w3,w21,w225,w371,w276],[w496,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w225,w276,w601],[w563,w0,w8,w3,w21,w276,w277],[w283,w563,w0,w8,w3,w21,w276],[w0,w444,w442,w3,w21,w225,w276],[w0,w8,w442,w446,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 373 [16149410315509973472,5814677214069467969,7353046974471233717,4294676896591199842,4294474478756489531,13021226712806998075,15838275662463583232,16193433168571338353,2971130800646959552,11081399103153205537,4654940441785615545,5425628422941750448,13373940523049717984,14247309497990760908,14827202156812681661,14537835938576710093,1954150766617085364,16748547925610384158,16086324813294199229,14537841426875661380,10727293892803217856,14630800239134373308,12360156440911662091,12808484394036730553,9304763640982319560,21476525710036920,12817338735295232891,16094733719847375024,12837431229480811924,4806482144532499130,10512162578132538591,2204674969530409657,4509262321432609250,2464325731046437346,2175847293703555881,16190970825096008031,7358483862244789089,3508910699507594786,133922]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_74 : List (List Nat) := [[w0,w442,w446,w21,w225,w276],[w509,w0,w8,w3,w21,w225,w276],[w0,w8,w442,w3,w21,w276,w277],[w283,w0,w8,w442,w3,w21,w276],[w509,w0,w442,w3,w21,w225,w276],[w0,w442,w3,w21,w276,w277],[w283,w0,w442,w3,w21,w276],[w0,w444,w8,w446,w21,w225,w276],[w336,w8,w415,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 359 [16190970893737074219,810122269345521201,2369750143640660254,14685128018538654014,2065757009519299787,2842399844131965835,815406669902842760,861399124903547112,64390376306291979,10011712748187759136,13238245227556962480,12733183279334689551,2450026551887930704,2164857063695430115,3678098094200781619,1953216484025813803,12731879016221677891,1969496358000689340,1011991261077626635,806913662004186155,3733399558934278624,224709255906242315,6138600575136903347,2308939990056351059,4468102024038909950,801086094511906315,12876319229899760414,3141645758026873266,2478837310620917986,2443517497361610678,2357954410629171998,14030811044950000311,13804904894516015792,3119915982109975218,14502764649562420300,5606353499159968153,726418475]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_75 : List (List Nat) := [[w0,w444,w446,w21,w225,w276],[w336,w444,w415,w3,w21,w225,w276],[w8,w415,w3,w21,w225,w276],[w0,w8,w3,w21,w225,w276,w511],[w444,w415,w3,w21,w225,w276],[w0,w444,w3,w21,w225,w276,w511],[w602,w0,w8,w21,w225,w276],[w0,w8,w446,w21,w276,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 331 [2175487868328160043,16365530251250508777,16293620896149675665,2202983567824302899,13732846641287924514,11880456422182531266,5488496250642936496,4912191472359722027,14827202109316372937,8264922439327427405,16883560227216979006,12879659084580951105,4513738085210407405,13164784652128507103,15838275660347098306,840812701340606069,2020721181374593621,13084005006645599371,16664417218581768224,5279378356788866546,16437816671367539529,4993915749518932641,8596293528032526826,16671677923412269892,6146833749511991473,13084242129090448139,3585741331616834848,12818157456787771019,16365653602966221287,5488564319491843249,16695039394481420211,792645868350283345,12913987798207635067,50357303906906935,925707]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_76 : List (List Nat) := [[w283,w0,w8,w446,w21,w276],[w0,w603,w3,w21,w225,w276],[w0,w604,w3,w21,w225,w276],[w8,w464,w3,w21,w225,w276,w272],[w8,w464,w3,w21,w225,w276],[w0,w8,w3,w21,w225,w503,w276],[w0,w8,w3,w21,w225,w605,w276],[w8,w3,w21,w225,w339,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 300 [16149400163611332578,3596038403616008115,2587632660597603166,16293628254304996126,3508553965718019715,16374650511155126814,8205753006501805713,16293620924238915870,2443517403717111347,14143351519575139358,12738934906349275589,15914812121830772165,11261745530845047242,5181185056573230683,4908541960122135271,18059967076789240924,4749665991547072589,13896776169932151646,2958425662936632764,54128891518941472,4270725377633848092,1273112930429932468,10141205571991961771,110655024475934336,1953174348349616576,16405225496055626043,5900476245556702977,7268621658575987486,414337487975095861,509075998]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_77 : List (List Nat) := [[w0,w3,w21,w225,w606,w276],[w607,w0,w3,w21,w225,w276],[w0,w3,w21,w225,w608,w276],[w609,w0,w3,w21,w225,w276],[w0,w8,w21,w225,w276,w369,w253],[w0,w8,w3,w468,w225,w276,w277],[w374,w8,w3,w21,w225,w276,w277],[w375,w0,w8,w21,w225,w276,w253],[w294,w8,w21,w225,w276,w277,w253]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 357 [3595313420720538083,2441884359364698654,9287079811245926430,16437630559199029022,1023410159925665315,2175768714578894389,4746989617744715268,16360185678866031667,819127642617290273,3595911185760682210,2164839588062028830,16293514038157910500,7762893701212413505,2292266127904697275,18171480946316678421,7124690623797136977,1094642490125646932,18092050160211992531,1733639326627077329,7035993781263278017,4322394749940068705,7781212085629748961,17777593251748642011,18188772014543309613,11594165150901866347,13166954811161013244,13179420355158066878,13505005805760856011,4464752093812577643,7734564160125055977,11181863359232329397,13899550756451631589,14390307988836580447,8893320621967931071,1039088232404005599,1006472761468255484,7714099275327367981,2196466126373966047,13232947326291442539,13305004920596985527,5371830]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_78 : List (List Nat) := [[w0,w376,w8,w21,w225,w276,w277,w253],[w295,w0,w8,w21,w225,w276,w277,w253],[w0,w8,w313,w225,w276,w277,w253],[w261,w0,w8,w21,w276,w277,w253],[w296,w0,w8,w21,w225,w277,w253],[w0,w8,w310,w21,w225,w277],[w0,w332,w8,w330,w3,w21,w225,w276],[w0,w332,w330,w3,w21,w225,w276],[w0,w8,w330,w310,w21,w225,w276],[w283,w0,w341,w8,w330,w3,w225,w276],[w283,w0,w341,w8,w3,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_78 : LevelN true stop_T 7 stop_d_7_78 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 403 [6051806536575329503,11118815458244670175,5819459249013387295,5620439338062926844,13665292368975552442,14775743926512537073,8870438562438823873,16098765544409325435,18229460897927994802,18167420702646204337,8867842413970833787,140028351908131086,13165845876643429243,8934151073945220038,13164329254277319470,13237970150057798487,6903953882867021495,12811137816343454943,13236278176777572695,17849929296767974167,13178512413851724621,13498338191915661240,13526482022699873723,6043603937998294519,8911020531612668734,8869014089853362043,8877011682320299231,16365565594680817587,2162259015476854273,10030393925977396194,16103502404869327667,8089304007029470132,16080994410987263199,3098580083939341492,9431376692579807458,2162931463696037973,17453512824221530916,230937983424008525,135989798726488546,16084809148601066014,12817858104378984372,63616871746221399,12689871949789875704,4397114500213439247,4900171499447263035,1010600756901800966,12736726067576553969,16075247990062763279,4529919604]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_79 : List (List Nat) := [[w0,w330,w310,w21,w225,w276],[w283,w0,w341,w330,w3,w225,w276],[w610,w0,w8,w3,w225,w276],[w0,w341,w330,w3,w21,w225,w276],[w0,w341,w330,w3,w225,w276],[w610,w0,w330,w3,w225,w276],[w0,w332,w8,w310,w21,w225,w276],[w283,w332,w8,w269,w3,w21,w225,w276],[w283,w8,w269,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_79 : LevelN true stop_T 7 stop_d_7_79 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 338 [2184776050198912555,6044426676922679779,2441884359895147294,12707755043256852994,16069548115857039116,12684868697148376756,6583061223763214769,57719622225228000,78941494987251820,16481418613144588558,12891560427842641409,16149427825459004596,13669796132102648497,9280562089367354546,5842611286830068147,7599941551653096,14627974293065150747,1954141042625535947,13260882960233312286,1164195895577608673,17415470905097833933,13605622620771569741,13693203591978877409,2218900234841141992,12758164747537876456,17349237041037967841,3522425139137027149,16306458868710607755,16078378565077653426,2442373928264344770,5618024266128897330,8421551673773599563,3124176475618487164,12516262873043531563,5378057381615745835,12876555155439627099,12745956260045829557,3124297181957060283,27422]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_80 : List (List Nat) := [[w0,w332,w310,w21,w225,w276],[w283,w332,w269,w3,w21,w225,w276],[w8,w269,w3,w21,w225,w276],[w332,w269,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_80 : LevelN true stop_T 7 stop_d_7_80 := levelStep_fast (nl := 941) (nx := stop_x_6) (decHints stop_P 162 [2175487881749932843,2175771943871063008,2185057654763823584,2171266431918678499,5617313505834050016,3147368204068662107,6578249094131933115,13092723564440892459,13524558976733328053,2173932107006954998,16081919130947741547,13012188234205000386,12258307724910902706,16437760542097933535,4499860698128888501,4749695011818253940,16437816671367539518,16898055467250350753,117834225770049]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)))) ++ (((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14))) ++ ((stop_d_7_15 ++ stop_d_7_16) ++ (stop_d_7_17 ++ (stop_d_7_18 ++ stop_d_7_19))))) ++ ((((stop_d_7_20 ++ stop_d_7_21) ++ (stop_d_7_22 ++ (stop_d_7_23 ++ stop_d_7_24))) ++ ((stop_d_7_25 ++ stop_d_7_26) ++ (stop_d_7_27 ++ (stop_d_7_28 ++ stop_d_7_29)))) ++ (((stop_d_7_30 ++ stop_d_7_31) ++ (stop_d_7_32 ++ (stop_d_7_33 ++ stop_d_7_34))) ++ ((stop_d_7_35 ++ stop_d_7_36) ++ (stop_d_7_37 ++ (stop_d_7_38 ++ stop_d_7_39)))))) ++ (((((stop_d_7_40 ++ stop_d_7_41) ++ (stop_d_7_42 ++ (stop_d_7_43 ++ stop_d_7_44))) ++ ((stop_d_7_45 ++ stop_d_7_46) ++ (stop_d_7_47 ++ (stop_d_7_48 ++ stop_d_7_49)))) ++ (((stop_d_7_50 ++ stop_d_7_51) ++ (stop_d_7_52 ++ (stop_d_7_53 ++ stop_d_7_54))) ++ ((stop_d_7_55 ++ stop_d_7_56) ++ (stop_d_7_57 ++ (stop_d_7_58 ++ stop_d_7_59))))) ++ ((((stop_d_7_60 ++ stop_d_7_61) ++ (stop_d_7_62 ++ (stop_d_7_63 ++ stop_d_7_64))) ++ ((stop_d_7_65 ++ stop_d_7_66) ++ (stop_d_7_67 ++ (stop_d_7_68 ++ stop_d_7_69)))) ++ (((stop_d_7_70 ++ stop_d_7_71) ++ (stop_d_7_72 ++ (stop_d_7_73 ++ stop_d_7_74))) ++ ((stop_d_7_75 ++ (stop_d_7_76 ++ stop_d_7_77)) ++ (stop_d_7_78 ++ (stop_d_7_79 ++ stop_d_7_80)))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14))) (LevelN_append (LevelN_append stop_l_7_15 stop_l_7_16) (LevelN_append stop_l_7_17 (LevelN_append stop_l_7_18 stop_l_7_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_20 stop_l_7_21) (LevelN_append stop_l_7_22 (LevelN_append stop_l_7_23 stop_l_7_24))) (LevelN_append (LevelN_append stop_l_7_25 stop_l_7_26) (LevelN_append stop_l_7_27 (LevelN_append stop_l_7_28 stop_l_7_29)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_30 stop_l_7_31) (LevelN_append stop_l_7_32 (LevelN_append stop_l_7_33 stop_l_7_34))) (LevelN_append (LevelN_append stop_l_7_35 stop_l_7_36) (LevelN_append stop_l_7_37 (LevelN_append stop_l_7_38 stop_l_7_39)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_40 stop_l_7_41) (LevelN_append stop_l_7_42 (LevelN_append stop_l_7_43 stop_l_7_44))) (LevelN_append (LevelN_append stop_l_7_45 stop_l_7_46) (LevelN_append stop_l_7_47 (LevelN_append stop_l_7_48 stop_l_7_49)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_50 stop_l_7_51) (LevelN_append stop_l_7_52 (LevelN_append stop_l_7_53 stop_l_7_54))) (LevelN_append (LevelN_append stop_l_7_55 stop_l_7_56) (LevelN_append stop_l_7_57 (LevelN_append stop_l_7_58 stop_l_7_59))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_60 stop_l_7_61) (LevelN_append stop_l_7_62 (LevelN_append stop_l_7_63 stop_l_7_64))) (LevelN_append (LevelN_append stop_l_7_65 stop_l_7_66) (LevelN_append stop_l_7_67 (LevelN_append stop_l_7_68 stop_l_7_69)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_70 stop_l_7_71) (LevelN_append stop_l_7_72 (LevelN_append stop_l_7_73 stop_l_7_74))) (LevelN_append (LevelN_append stop_l_7_75 (LevelN_append stop_l_7_76 stop_l_7_77)) (LevelN_append stop_l_7_78 (LevelN_append stop_l_7_79 stop_l_7_80)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 764 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w52,w8,w3,w21,w18,w225,w276],[w20,w8,w3,w21,w18,w225,w276],[w8,w3,w21,w18,w225,w237,w276],[w3,w21,w18,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 257 [13370077082005815529,1029434510213237907,6633310444549312064,16429382810334415684,5405644146143543474,498005001827453758,16481139100466676457,10644764168029968578,5026827205325742228,3356394022891703115,795800886839361540,5407484269510833641,10427496715249838366,14751193601047020000,16159162029565820998,1454105429180154944,13249660490129424843,1641219895788878025,4612812196973254337,10943817776849260603,1009087852742480096,14690844011667436993,17365845176718791142,2066114216018]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w238,w8,w3,w21,w18,w225,w276],[w238,w3,w21,w18,w225,w276],[w8,w3,w21,w18,w225,w276,w433],[w462,w8,w3,w21,w18,w225,w276],[w8,w21,w18,w225,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 349 [4271876334651228644,4941743046396253332,13899256736419943664,4651736489218739781,1026895838046994446,1851287173173677633,13014845350517687342,17312945550259428169,1260449344851624018,288300762310828396,12732490658346216964,6686460185273895744,12973475533521438148,13056180559632273888,1007883593016787168,16556693339929103187,14126485858828356416,16192986284443777861,833413002290050497,2067176146305665294,5243331654705025227,13012188205724787867,16433885777400237635,16434832111615820800,12818471894118680000,1012073014369325536,13899246736898788188,13884797495486563397,453539087877453253,10096527097454414667,5432667483855435278,12703247496056104118,4094903503047428,65080833]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w8,w21,w18,w225,w276,w252],[w8,w3,w18,w225,w371,w276],[w570,w8,w3,w18,w225,w276],[w8,w193,w3,w21,w225,w276],[w0,w8,w3,w21,w225,w250,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 305 [16216137668963382454,3521625748591916483,5431597071863057911,13098239353296721419,5407428196028338020,5430227668716768011,13911068790017968907,16817765602529394197,7595709864222473729,13021760944840859723,14527703003236622516,10439356031111474844,2178497244733258526,4701762410105094630,649052794455844363,16590554827739171081,11959206505694356401,2189665172337950239,3403942641724570427,1005388343931106264,5710114899546225460,12894721486194679398,16605860029967236191,12695149906679280561,4437186858343206389,14717081945053913036,4674522644332757215,14048824984384967641,3420207387480913983,12391408124787441548,7764020974774532887,1038279947241004078,13150315452764860895,16408723659724158947,12326725043141341443,12784026917019202015,10]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w533,w0,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w225,w276,w353],[w0,w109,w8,w3,w45,w225,w276],[w0,w109,w8,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 324 [15572933768433577154,12853772811381448232,10248816285316769976,8264870211482888882,16505167832861094374,15416510789937995361,9795907953079186802,16308141059557709030,4413029686636829552,809887118457655519,15907792852134710333,6877528459184508402,8275208060590856190,13452456023593283767,16089659316616192483,13122478545616920641,1205470342411903928,18429315298471526879,8566886912175710611,12702570528110602119,4268017840181414349,2190407204866352057,8024958133487472187,9910531750430195296,17859992648762558616,16490906983855500100,9743439969455212992,8466309286411617010,8680756969146447992,8046358492266252408,10644604631087270561,12103880808306018808,150730763]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w0,w109,w3,w21,w225,w237,w276],[w238,w0,w109,w3,w21,w225,w276],[w242,w0,w109,w8,w3,w21,w225,w276],[w0,w109,w8,w3,w21,w225,w276,w433]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 370 [3160298748909564599,15009050242779155853,10209901539285536264,8708333430269394104,15529528423313062541,9041397903231156743,15756396077068100689,4746668171714923016,2157295128347250095,13257365371226674181,8002912414138670852,17935459619792781059,8753113604342367501,3132921484300225822,3336521094150992119,16690594407463841200,8394556836567873328,16709231962993586718,11577212001463690320,5112399347343023886,15818911352284356420,8688841726771103087,12950213464533141133,13189778352446675091,8134634710128009085,8462671000846432782,5377756315189251704,8486540356979004416,15819065276386277212,13076974992195301607,9761700675916100314,11734883642311672295,9888570871420446826,33545584522265528]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w0,w109,w8,w21,w225,w248,w276],[w0,w109,w8,w21,w225,w276,w252],[w336,w0,w109,w8,w3,w225,w276],[w0,w109,w8,w3,w225,w276,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 369 [10117124817525106886,1006109131505297606,13897757621483660979,6946273333312689870,7529774376866381646,7908055290807225102,18243803802483718926,9198261448827271849,7971140899598918062,14191041373090019318,10115378293212384529,10117554699824729590,7651861399014656614,17636291770688860462,16053697556251452173,3593659612763246272,2158525384728317537,13153622988227208708,1655686835602943848,3245714696374796767,6957830989796974778,800223353778773774,18010124756689425567,4674627084395805633,4258421426865889172,3407142715669845753,13334660617295826542,14140804798738985712,14141548411910244800,12734425753303703305,7269854881127306163,319544818946995230,17574915973951261940,861577328453608968,13890292418036379195,14177525812550559305,16112916779333435577,16408367419438118000,12325854836292286450,11523572482915121979,10994424971971632972,8019208784838027421,332997040379297384,250345372097135]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w0,w109,w8,w3,w21,w225,w276,w277],[w283,w0,w109,w8,w3,w21,w225,w276],[w53,w0,w8,w3,w45,w225,w276],[w0,w3,w21,w45,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 371 [5905849889911545692,17388949149748371292,8876596636449096017,1557984951795774331,1230641519925048609,10660355616238447531,11470932139425640763,17388952832431058713,15424288996975767889,17368988557161504528,13347283567734886403,16144853811754234259,18167243492166469040,14121044582594642437,459370251885639432,1216036852063615803,6655014879778265948,13236939147457912923,5989207795252862775,13974916669071106560,17324229288500595327,17428949674578673860,1025446946948518132,8496546533512449686,301343475211757447,8578859655736724254,13115808771939389048,10440669995775780020,16159445092075331220,3351206761003661377,122415468182253259,584934760924702782,5225214504157069384,6408655824434528320,2919371494943602728,16145413738987579480,7808]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w238,w0,w3,w21,w45,w225,w276],[w0,w8,w21,w45,w225,w248,w276],[w0,w8,w21,w45,w225,w276,w252],[w0,w8,w3,w21,w536,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 381 [5136089601214039111,5120171544102257591,4647862032659434055,926348283327070212,11176313613306594276,4902210955329462689,2007530146936407080,13862612599890975579,15861121193471575224,5431463616792222811,1277247380481125984,7257070725321830683,12619091336887580235,5417870706419303602,1154249371940335755,4472320789318105931,16480443776168106972,832122543040891745,13898307189756518732,813858091959174349,12817439912745439974,5431535440731156921,5432665745555940534,13020200140840940726,13453572466013810864,5443457267496656368,9818100341910089227,2500285198647959092,816571062777144012,2571804446363518084,10315532584059302459,2432587650960727588,2489120336632132235,2441884359358328611,10668509776711946811,16333164026382115476,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w0,w8,w3,w21,w225,w611,w276],[w537,w0,w8,w3,w21,w225,w276],[w612,w0,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w225,w276,w613]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 329 [10511470326611297000,16725818833373293004,10513821108730871441,13338695508249234206,16478865532946816152,792796462175964817,14171579741960376544,15511748193623737420,10034517104650632077,10643165439114102964,902033903077471246,4749402846632653896,4663970822952586240,6408772097695565896,12703328076155881540,1851343445406502665,10706350755462295883,2172088704473768416,2432621157940382924,2457870431326615730,16765509571416104489,16725818290180005425,2443517824608409745,2202790312054678334,16797946254521928482,14703862221017652739,9231959126183938505,4488686627747105070,10505081064079117067,657781908402923915,2377]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w614,w0,w8,w3,w21,w225,w276],[w53,w0,w8,w218,w21,w225,w276],[w0,w8,w218,w21,w225,w276],[w615,w0,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 315 [13306813915339640004,10036469803200560003,12980688325570150852,885881483725770304,12726059858874616732,10684869559421288624,5225451311618082889,12732995649399993497,11045440104099524793,16833345521795664276,65587969309698496,16689345689537261801,801082606587339952,8104059757593523998,16478753823669175886,11054532324382519474,2200986767348074822,14179496137387810454,17559383873285568441,10050755290268628934,10847864126784786302,106845795771192982,8227162696918549115,12865529739131244767,3076489137730208296,4508634422021513739,16797988869992753954,1023410161267981857,8481534417953547]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w0,w8,w3,w21,w225,w543,w276],[w566,w0,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w616,w225,w276],[w0,w8,w3,w21,w225,w276,w617]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 448 [11302992021050211767,11249435190114686027,13910212750332709888,8576147847030403257,15024073709498431232,5301875243193744248,9803756170026961739,127429757859120304,798458111713652764,5300801910050754625,2202612698014849339,11146655439936946432,14757203710989605324,11004980596142020505,835887841598882249,16689345898322237615,1011550716051973296,5652148642969493003,5407484269510832617,12877794684665678110,3111075030948242290,2500591584672905458,12846965675453535499,8422359277641738275,12834173278733424418,3326104158708337448,2441884359549050659,10668509776711946811,2498105971099951764,11302992151307554341,795740483763475531,14702929022033988428,1257798922519644939,809364491215532055,1491985922637674411,839936657979348145,831770772326189899,10703661154449509259,12342566354242081940,75189050399195289,244363442]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w618,w0,w8,w3,w21,w225,w276],[w53,w31,w0,w8,w3,w225,w276],[w53,w0,w8,w3,w21,w225,w237,w276],[w53,w0,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 336 [14517807226172513481,2025662757251627409,16648568814132863465,8205754097749583025,5412927522129176862,6814479158771757131,13229217661792268768,10923366069808029923,3331418955719959479,16409339386229089206,706414361088329584,7376458472530696971,12686673577215158959,12657218144486022000,5730591942662371187,9926184299729875321,4501480350793891256,12279170900430452856,10994334780605090465,6557373102110635840,560406508206206983,2307813501798241038,11889627263010987776,12817344882285402971,4745419298757434253,1639769553304945664,9003737993210760730,16645656083666012219,8899455356928]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w238,w53,w0,w3,w21,w225,w276],[w53,w0,w8,w3,w21,w225,w276,w433],[w53,w0,w8,w21,w225,w248,w276],[w53,w0,w8,w21,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 376 [1041021695633371623,12891337803976269787,16657423579828651891,2830369236528754593,16650061955185635447,986291496741366352,1218854827000257294,2161978528045613546,8408074400079272796,13189824324229864359,9926184316638460026,13008508880103046584,12732985141174708752,9802431500888128320,10088146019671127921,21110780825219302,39208084467365042,21128744985501171,339559623817542267,15878526932727762507,480466810368549211,5406037103499201086,5431424046544061622,16216900407960842592,13884796339603686579,795812269967216232,795918099125679281,10019958640566012747,17839284837522557835,13136065273759697181,12732205339712467124,7263678162001769664,1270325598763398326,1650281981893287435,14919100977711986251,13135765319795280744,4050467878527156]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w53,w0,w8,w3,w569,w225,w276],[w53,w336,w0,w8,w3,w225,w276],[w53,w0,w8,w3,w225,w276,w272],[w542,w53,w0,w8,w3,w225,w276],[w78,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 386 [4255449087399905609,13899397714573300660,17559750123668770368,13384909962746936236,4289946617663659616,12949588610801222686,10643045946141050467,10511434772204555835,1051043211190152990,16826549491133849238,11028818124145071713,5434089992429299979,13122938519125231179,6968206893021939268,6968393218489278539,16815474400626216523,10857980348741170624,12334966518323407209,4677485929591380665,10511597107603093148,4612812220134759470,13115808779810681867,5433820597837325492,2202422810589619726,9503633912462847547,11041483795025255995,17745977912823419996,10712819180229486202,865225552322382516,2188996468653731996,16576411441516396868,4259952833902676737,15829938542269418555,17569001601522867699,17639746802380039781,17753721586697386525,17718200964113229514,7007926587237]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w0,w8,w3,w21,w225,w359,w276],[w0,w8,w551,w3,w21,w225,w276],[w0,w8,w3,w21,w225,w276,w363],[w31,w0,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 367 [16094461969815718020,18213636136209995152,1007895738650155277,4420579850152107865,12679595047771643489,9183975995282063181,1036359769898126800,13122478545617972943,287732428109188712,12762816373393055504,16076476261118647802,3111075059325407921,3108115116472806594,7497915590005117154,12690645801658864242,5206691387750384163,14296877727538879592,12745840790490821057,2190260569026716602,16593658023334018619,12771514811310924721,15248919222220092608,18143944657623567555,13379946257203106015,5213793928680962115,13297639417566495880,4175934627241157091,13122478545616923791,1205470342411903928,18429314198960386527,9287471030186222008,16757097198726925086,17907025531871592880,2898943710874939382,2157479755118799000,296679152806848587,4612845776073182155,2197786423805735344,4630230088172899867,9547701890566393472,16725720162672697104,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w238,w31,w0,w3,w21,w225,w276],[w31,w0,w8,w21,w225,w248,w276],[w31,w0,w8,w21,w225,w276,w252],[w31,w0,w8,w3,w21,w225,w276,w277],[w283,w31,w0,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 459 [10697303057672466660,868711249101096087,5237953208193884639,573127095111420340,6073204281719661640,15784004004887769290,12690652052155379904,17994618337088970233,73716323724229405,16630369079032974433,16639942892502698177,17358621786130933280,12804224980466690845,17009510915838590569,12623134471958163820,12817134223763812458,13380670700018965262,13969885401797676641,13970003505863250193,7912815809165575699,18227165053538044958,7822534808280912102,17765408264086596382,1434004072098974749,9286224567306518751,13613271081869688527,13524836463403660006,836291890335391225,4175043451552471963,13969898934546587409,1106775442928417810,14055506810463915507,2391679113807005125,18065381891420132111,4299718361092059440,1418981023104955317,2058390343490928725,72918622448705436,1119011542916788731,6980914709327372051,795754043646275853,1011903299667442432,8943581645163966976,548319509098463746,631031077863358696,17708450618958657120,415955924911348673,873452870118898480,770426363601396191,2157500259261941168,7782251071009456347,196675433668081]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w238,w0,w458,w3,w21,w225,w276],[w0,w458,w8,w455,w21,w225,w276],[w0,w8,w455,w21,w225,w276],[w0,w8,w3,w21,w619,w225,w276],[w242,w0,w458,w8,w3,w21,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 327 [16079862672042435559,2462099764391342240,2184494494160667107,3302016116487827938,4975955587114083342,4747390170422305310,3595880396139848222,2442373915098735646,4675330364938510194,6807103847910228194,16437700908313080434,2180272245274000929,16159452811394511330,8875305667270980161,16121793692494667403,15861105221387123905,16767403553498642359,12971532420089912818,3797857697777001767,164887224507778537,10922483028730060956,5117254319333938990,11004858587218736242,13020791298928982300,10532110703182688436,13340290551877112862,12745752105903722138,16287846357430717986,2442426825622581263,3595172610219565682,8122152206]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w0,w8,w3,w21,w225,w276,w456],[w554,w0,w8,w3,w21,w225,w276],[w0,w458,w8,w3,w21,w225,w237,w276],[w0,w458,w8,w3,w21,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 371 [2162909502795595191,13971691128241960228,8391185175207570268,6272702798330983716,6303550152631482194,16092246803931661483,13081639440828551840,298366272708877368,2490555778716663872,16333238816970265125,13651022627453217985,2027335789283779010,5972400987852485148,1018572332959936999,2174868252681728485,2176661610903257575,9737541825695990242,3136804568490460280,3615196290258505586,2509032212066877979,16317236858729297189,11687916214254336114,5206799037200828466,2907167177526248584,4875770537131799159,1041787109975975998,9288435806852557583,3347014678720336351,1020081224401030776,11753974895898755303,2180842442685488634,488]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w0,w458,w3,w21,w225,w237,w276],[w0,w458,w3,w21,w237,w276],[w0,w458,w8,w3,w21,w225,w276,w433],[w0,w458,w8,w21,w225,w248,w276],[w0,w458,w8,w21,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 413 [16159446673874137314,9811973781817713217,16342470077840483627,17501552072592624945,1019236454856879389,2941377373303747397,16293518905786437155,38453348808147456,6128876885614134276,4840168048686737496,5960151042638954976,4785652892080135986,15123014010193174338,3478444612536628524,11592100574020732980,1005826699945647606,18238998536804758634,15806650499769631748,8636646430250125148,1992699631766304701,13657072916901611335,3523404082879297671,10099169504673680008,16186696523236254386,2458492482227450403,3666599570451914205,16175538038945636575,2173217576515133217,16149400297467171299,2176702130749059617,12373281894246561164,16531322608293327841,4457953774659877808,6535661176015227734,12937587248201422133,11647119934732760408,3845460413992001361,3842483205550416613,3833499181516738901,238375765]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w238,w0,w8,w3,w21,w225,w237,w276],[w238,w0,w8,w3,w21,w237,w276],[w238,w0,w3,w21,w225,w237,w276],[w238,w0,w3,w21,w237,w276],[w242,w0,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 425 [3220838396156959607,6781848499399403278,9811970140252178263,9401026210207074267,16099838680301596898,10240616729371650017,11393535622661727402,16275874006861590317,14738002335963211660,12067527411334504311,9288444275388048414,8680548538568376551,1054379004536977422,8207843597888695695,17428843695999802155,4002903682788822896,8090671873697247738,3395135715243687232,2162909502793659895,1093726801004059428,1138051207101854395,2250150753562487643,3395698700983408639,17433913059818290975,17722213361789170163,4924108145295377137,16068922672592843199,3598943470923676657,6138958174431095797,6345622383828658424,12083436763195768247,16102864400587114407,11754119012440470274,12753548933457435564,18283224479126490548,13297522880604527536,2280513422170726305,9236311669559214319,17518802451691012831,16297152836673599537,16339109970306454193,17357436884516769073,1019236476168309261,2184782510399954485,2176661602416075235,2675844210619220450,124942]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w0,w3,w21,w225,w237,w276,w433],[w462,w0,w8,w3,w21,w225,w237,w276],[w462,w0,w3,w21,w225,w237,w276],[w0,w8,w21,w225,w237,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 422 [14650469836208676379,9419380586207675851,15000911694037502766,13101448182456720155,1247975282201809329,9236469248926498437,16105581853348812989,1359950471033163266,12370131070036392064,9058856341116297448,8247344856946800427,5154502219699120123,9765922814855775684,16106992639269922695,9559729856821502226,18157237307063158916,12745146450271254699,17123656367348965239,8634534101442080471,5707740188399021863,5394094785794298448,10211308984151683340,6727735388651871416,1007171540170918420,10019937171911779723,3311364072466143837,16668970459700758593,10356215726264931664,15182123760140102571,3106680763855917553,2004649084999310635,7733573068309601676,16076476325809026347,17929356936476568241,2620839861566795293,5998476747750454062,3310447953573704117,3310715354191385905,3312699751640784753,1359889106755846305,15483902189351911484,3311590148105182717,10023636413379900113,1359835828955876333,3314318902481083391,92009250]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w0,w8,w21,w225,w237,w276,w252],[w0,w8,w3,w569,w21,w225,w237,w276],[w0,w8,w3,w21,w225,w237,w371,w276],[w570,w0,w8,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 440 [17426311233985538923,6248381446334016465,17426891776125013099,7769260675623728593,17590481182145297695,2158837333677367579,15634494458020361565,13101451688251617919,17208729852282492383,2512816269379367344,800394084922613607,12839193140381029915,15145031417565732629,15409345232992411345,17101678386024373589,229119681306436319,3314567763153565141,3665836991232040211,1984941242500460019,2606224367028613855,4912497192971661867,8658185828234879666,1029024415019642354,2685624093314703936,2525993490332180259,17357508702046140059,3112795836454723353,4292973035547549010,12875990692846116873,12875891781556089525,7812678483656946357,8134314497992302083,6343320590694428144,7809248431981380881,4774063460800542406,10417874029635302322,4268219408211775522,12758895328818198936,15510401789659713616,2464599325406431303,4879715722755259140,4629773743907144704,5310883239603932164,378655183590272579,16256758158261422512,16182481550262289440,12167826968128]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w336,w0,w8,w3,w21,w225,w237,w276],[w0,w8,w3,w284,w21,w225,w237,w276],[w0,w8,w3,w284,w225,w237,w276],[w0,w8,w3,w284,w225,w276],[w288,w0,w8,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 449 [17806714514979889842,12908146860675490605,2173921758418968609,175392110096296704,6193083777766412767,7072642489384849634,3311186148175721315,803121297276615428,4818654463504157525,14649282473054913201,9859637736140997588,4749183555926509326,9515688508595800015,3311301429946332292,8227497839849511809,5297402779940690715,16090572978185716447,3024241608323137602,6065777294348398068,14666099927316579039,4818793610130273000,3351760174465203384,15053311503605706443,18001414507797089927,16748937530514664733,1965966453933771987,1016565767416689691,9380419550645905512,301165667367001627,13016579349857970680,14136231070030070927,10149138717722100447,2190025164031450894,4437721122774793787,9529118863423428959,4288698477461850463,2512795742400112158,17317149590335200873,9254944567752201517,5971521332988355102,4288595636990455810,12889526208568184848,17332133409966295500,16071095401268242617,1945585282053998594,122073394899864320,1157680846226818078,556209805376]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w288,w0,w8,w3,w21,w225,w276],[w288,w0,w8,w3,w225,w237,w276],[w288,w0,w8,w3,w225,w276],[w0,w8,w3,w21,w225,w237,w276,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 387 [11041591263795911881,10504993134829112824,16797332155982723257,836184344129213361,16481420407388942569,2164857073205615761,9433273176893785220,16810697470303799369,2182850806565364914,796733273588951305,633614130683248793,12697105240516326120,73104509363945905,14628221265247783809,1982407039147344075,9871078875407167720,16722965547301204447,1966931402780913136,3310675359611715611,17368305814508280738,16720600244386022701,9915969570418798064,17634328094403154655,13333198286265877805,18210439293696740240,14244968758455794189,9347303539846417161,10156144504897482624,3312050871087265803,3671330120459570113,229414419501359839,6560518898923679217,195262019623051310,16197742430981113264,1517161131918229570,9225483697570907985,1641481230208123008,4251517002475905759,4992531813402690271,144331989183643872,16072593765756414722,19281626741182034]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w542,w0,w8,w3,w21,w225,w237,w276],[w0,w8,w3,w21,w225,w237,w276,w277],[w0,w8,w3,w21,w237,w276,w277],[w283,w0,w8,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 442 [5176690627097726020,1316234251993646216,4879715652693408548,4665979954352111793,13014066882351777217,4629786458256299081,1853150412712187201,4661669513077699614,12878800812617516302,13097993199925244598,14074512675446371782,17724748823001117635,9621191966685734187,3311818038298500951,8878762411245375441,3612695449465413391,16119559480736567733,17655240837530976338,12330397639325668090,12328091560367224235,12370129611475565237,13165254125822896930,17363263741529296374,12997633844914884459,17609320194848456630,6248380917060290061,18424488927503122191,2161641927009214448,1032977661786514891,3904046793119424343,1292802818331520503,13767499095821319951,6209899902531427671,4818662682686193423,16088315755652385564,1539476554951776594,7362822164756944209,7124689850256415413,3111796986833712499,7124538353283637938,151770161485918759,3121765944434680386,6641503379584581662,17441298835879093035,3310763781891747613,2512818252690695137,3313878426393256766,5971581931515731989,45992293679]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w283,w0,w8,w3,w21,w237,w276],[w0,w8,w3,w21,w225,w276,w369],[w282,w0,w8,w3,w21,w225,w237,w276],[w282,w0,w8,w3,w21,w225,w276],[w0,w21,w225,w237,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 490 [6772264811832746674,3312316359544856354,183507586096509638,17723403943354228482,11592260128704689453,4584910685731992255,18098659711970913211,11592258903689109727,1048212483450039135,2161641925147000627,6187864385454662363,13312420320018968629,17714167195182783799,17298238269051331629,12344384558745998637,14636165656990841851,14651841036816265675,16774655997238871499,13050898794228017401,1953248438316510705,9851655528287771485,4288853277201184796,517342864935060408,13597132936850538981,6292128911274783420,13101810518341038515,9857122479685205951,9345229504173093323,1017239055736764443,9587753501165891064,9807462695227161358,17415896066082675483,16105304324778259501,18088195500013385298,14750388702504444639,13524555957556608956,5946396779283987660,13312579749177047733,6034745543056409025,12747627139656711083,2067641175853807756,6182152955049745585,13266299780217233259,16275830406325976961,6381522079854898684,13168385627373285659,15087305026543422961,1249139067529145845,6725306005118587221,10172272068569194539,3151179568364253874,2312367443117042515,320563951583785695,3945213140572402399,15623908488722186501,3857102125270955304,8277500863774118431,14352395555575878490,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w0,w21,w225,w237,w276,w252],[w0,w3,w569,w21,w225,w237,w276],[w0,w3,w21,w225,w237,w371,w276],[w570,w0,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 377 [7734570302083031403,7769262092962938143,1572309037065425397,3310681385805733713,1261816127041696247,15167875953678218709,3311655724234321405,16094583999423667512,3310398430587516034,9430517748916417896,16078608104881711320,4746866750340671874,1018346908497916386,3756720221357006627,3841062992874758723,3313385845924307486,15356761819495654088,4629704848607944741,13488814207866651168,12691243815611007787,6175244514462184882,3310264688172028593,14474206267966231,150047151038578739,16293476457123028994,148071501730487808,1549485114389487649,2162488683467395153,2537430945223280052,6052983586578030606,4468752512001774592,3124138186186433972,3472315102440133979,13922530167532613787,9025778802798957334,1162179397881692224,85020674]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w336,w0,w3,w21,w225,w237,w276],[w0,w3,w284,w21,w225,w237,w276],[w0,w3,w284,w225,w237,w276],[w0,w3,w21,w225,w237,w611,w276],[w562,w0,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 405 [16082884418865377506,17501553476279086978,1019236428030085421,3102455341806263861,8277373269572707614,2318828118407847458,2474149814798462448,4736856422277778981,14643786205898935339,10804359015430978859,14653314422210087680,4741047945468087472,17301501370167122355,3976105352633626736,1088494006323056411,17397671156510585079,564220953735784560,9026501041735339522,17329093265186083921,6426056130011081005,15310318919139889887,17332435154037427463,15112014564542224685,13516111266974907569,10807717026869384700,13608955995098941643,17627334250684182769,5336190105278957357,1005605496903403547,14792651257985294154,16104249041815380191,3672284034138763922,16076721298894675837,18343970305676802801,14779175638717692205,9079786504853518541,210739992812368616,1950588272144214142,229543111951507486,16145410778018088990,16126051614745517696,9345224919805232034,18406080379776172814,1968328442457090266,2197980690964677662,6281942794542259915,8277350149768878875,324310301539426751,3310244879481194500,1999210]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w288,w0,w3,w21,w225,w237,w276],[w288,w0,w3,w225,w237,w276],[w0,w3,w21,w225,w237,w276,w272],[w542,w0,w3,w21,w225,w237,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 355 [7782273117573198048,2309934099210937055,5827676474173301472,6583713655782333211,2068767103842562528,1963013921633403339,63361654302907272,65417840711360382,577269022216552712,914330814677835792,2162624039223484268,74695774175597279,12739376033966444977,13231821770461339532,8277453395094801916,17415904101164839350,1382353332570631986,3313789369124254511,1919341623693480080,409860944624279425,3315406137991256974,1521772737755013211,16154435026542260588,4469702642972934192,3310442637254684165,5842576232782422218,4616331319777570288,1346871495659424811,1235205944457302324,1009114489424191508,1216089863633059596,14686483627500438544,5821976599867493872,11169455997867528257,1015296827420425535,4684878119507657749,1536010391258471941,81]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w0,w3,w21,w225,w237,w276,w277],[w0,w3,w21,w237,w276,w277],[w283,w0,w3,w21,w225,w237,w276],[w283,w0,w3,w21,w237,w276],[w0,w3,w21,w225,w237,w276,w369]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 417 [13065525123450321843,6155061055020231510,1370032356277347691,17362352027726836562,1104292526653894901,8277438909907882847,5913244256546149179,22523564698185201,5918503232112754773,18027336350770787618,17775956790995157477,6980331030491130864,6080105148779984564,1292802934766398315,18379002193225379599,9884827172568238893,11736122943223075551,5842678697448829273,6727626993584629205,11736201773687530207,17518477743621869102,16285265348626885421,3828830695089955328,12836017785949904926,16078710633349927394,17676120738062608498,153157632400767021,3382730133830935263,3108298630959592734,2936120780543697586,6247301637487849504,194547291969725151,1005076364516875038,13778414529026635258,6716512735707316024,16069304026665973205,6723892225129776802,1065977333567042909,9641022979967859893,16076533324804450347,1953244921640106354,1958647481065216861,17905614002963632405,17909458886392838957,9493453175438792936,37671365796434655]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w282,w0,w3,w21,w225,w237,w276],[w238,w262,w8,w3,w21,w225,w276],[w262,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w565,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 360 [1006497002273057739,15550612523704896443,9077850579807252926,12889157401648637397,12747454491969664505,16076919506604962257,6681244759633910704,12761896621951737707,16076627110701421553,1006489763778875744,6725512200357633302,9811705292409229589,17294631058405993969,18027334654672965677,9607819976844173149,1043214969437910302,5628927187113741946,16681879372557054183,15798137018151304624,16663573299537700734,8215374952794285888,16702494155736821239,16923170579255951856,16081613481617075699,15808187939897081778,10431653654669496283,7060995241324267995,12080767452070469595,2159271039169425223,4336392631126974286,11865213163577028087,11893814177127331087,16505594515236648207,16089323933018545984,18069250404270426562,5424385384368815149,11297785640806312222,5136106932868333572,10644615120588958073,10697302863278324626,13022361855014280238,4965533371812694788,11149007859618132969,8064308238]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w238,w0,w8,w3,w21,w225,w276,w281],[w0,w8,w3,w21,w225,w276,w281],[w375,w0,w8,w3,w21,w225,w276],[w238,w242,w0,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 394 [1008163629215767415,2159272919428032286,8842102354672213854,13669196441493953499,2159322589967318450,16657986494316863263,17678641931440219984,4228249888970427437,2892118839275702842,12518540755631925037,2165658254189465796,15806991156149876187,17500088415920585932,2159272919428439565,206935913742327646,8274651815349697908,5943259315624703319,949687841173095851,3313473123119342586,12159650595428096541,6071208900584746268,15194957750024606644,3290821794954204498,4408458574779508669,8698452122557792743,8338299910892930955,4486124120485361111,15803392457767447989,2181271023175203047,12383391934139522981,3251021077024754266,2500262450962574199,2699189396173976434,8276256166815593138,3040535385558100751,2614208145426097188,1020197774411574059,4022522759291107367,370740220371743394]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w238,w242,w0,w8,w3,w21,w276],[w238,w242,w0,w3,w21,w225,w276],[w238,w0,w8,w3,w21,w225,w276,w433],[w238,w0,w3,w21,w225,w276,w433],[w462,w238,w0,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 424 [16649284348773529719,9429279919742660087,9405812363543152398,4225236785967563394,9432656881867510756,11785126354400199911,15122852059396826277,3975318906366536567,2172271529948563255,16082884993930617387,1017829105764018898,2162886934264102436,2608501061218120228,2315446371642171954,16130615965938615310,12068255525461521602,6375609629275539271,15818941914415396999,16683453391573583751,12262645089896335234,1041125920880240771,9210107371755593691,8276128538226358906,1208281617807596213,17716031795607454171,17882627940948507917,1512380428847742221,18234506225439458634,15401655278447328341,1445921233652646827,16501549710005507156,12963538054066796578,16706980755068660602,8362748064088093360,15195106857266082830,13212961505251827326,17128665210604433018,5901082552394177360,12303177041963724282,508945573]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w238,w0,w8,w21,w225,w248,w276],[w238,w0,w8,w21,w225,w276,w252],[w238,w0,w8,w3,w21,w225,w371,w276],[w238,w336,w0,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 468 [3311570535044532426,2938815425801157212,17789745648139004430,12155513483024104989,3313737690940294027,12406193995647941133,2162489849850017039,12921093598781551195,16178330994581254843,17789745344156662193,9020132010911301149,6139494400848360242,18243513424694465247,6024412404120138325,16078100118505140240,16083166666983428578,1147061085229700066,14199686145665412597,11172199984471627976,15759539843971816950,13664434602823658994,1221850849194195925,12025419550623840907,13046829949167578219,17684317382339403286,7732950401463792976,1262448231484667151,10240610919065295642,15194958238105206159,16115387836650032728,3310444385510946786,3310520734104870798,6617223478103593390,3327580747861994997,4904048234182094325,7073398769315929868,4878440796081841307,12949143576121129840,4629773743907619139,4848604437476475076,609235153347166750,378670579987281008,1016047369459534256,73466129637319716,10100996395414773540,12949085012261284676,12829424114401383571,2175206594627906338,4801719076297843319,3102490528601755874,2594324378762298178,2531678660526956324,40837122839451]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w238,w0,w8,w3,w21,w225,w276,w272],[w238,w0,w8,w3,w21,w225,w276,w277],[w283,w238,w0,w8,w3,w21,w225,w276],[w238,w262,w3,w21,w225,w276],[w485,w238,w0,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 451 [6655269786923091036,11045424686871066180,11044875412016137275,4665944852149586327,12973744811243749390,1026836441587817289,9747852363420413424,18066272864913152,698905741644132763,6648441157754028516,7740469697979593439,1153264241707474012,16095516384177250223,6389389039961985746,12877676699578627448,3831273922625974278,13789933140301790268,6334582837527597650,5828466406233953671,16091659646247243253,2323927798305338082,2725789239317947685,16307303319412585003,3040534423485425521,3101904776947704864,3613511716047667935,13067957182517075998,2162259034235855546,3595318287920139250,4315256941122039282,12752804206278205955,17500837462485215143,17428684464885718855,15829211643427086192,11470102775748103242,18281834243086283487,18035398391833018157,18037185955293749072,1031600151123529552,4464473703478930932,16073415205975094272,3476213440819884547,3523962150407287271,16072912210903921783,9024778927214588931,15781427674651468263,279117753752596494,4749714576166750885,16465228357039284014,65792]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w238,w0,w3,w21,w565,w225,w276],[w566,w238,w0,w3,w21,w225,w276],[w238,w0,w3,w568,w21,w225,w276],[w238,w0,w3,w21,w225,w276,w281]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 368 [5120108369204528199,11850220001027192647,4629771062409353996,926348283327070212,1851441105438246116,298895657209892378,16658253050957537508,12750449103154838964,9066623984226771431,278961386123458375,17500947532238626427,4908538657515028087,4750647661739126336,208325159850074142,8378740887627120708,9011218469155366004,4665980648602355527,424658827624580063,14821572532709821452,16112476370518085184,279112794637053187,573122697172720558,5829047966549418212,13191061236836720452,12042077836992785917,3471696908907923367,6302074371107385823,4745405069279283758,2165657317285951157,16203806512108123829,5337924503598185905,8959106590661539781,13644739332357739071,1445922471140097082,91199285437219924,17852932844630040405,995311298024]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w375,w238,w0,w3,w21,w225,w276],[w238,w0,w21,w225,w248,w276],[w238,w0,w21,w225,w276,w252],[w238,w0,w3,w569,w21,w225,w276],[w238,w0,w3,w21,w225,w371,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 397 [17488013095455274215,16663572818501363632,8641613828181686080,11907077950324729789,15806989342554186782,11895096941086618894,16527729435787044186,3121272661826663089,18231660908965131535,6043004911433834263,2162490131627447263,12921093598781551195,7007023032324928187,1176402688470146816,16080124319415262512,16085190867890166035,1143683360924326675,4463372911588210357,13642000719206842336,18164107726497649631,17429330579332075280,13065212360270460240,13046764640974622966,2167321128342999286,13641703377602477013,1431881852324667221,1071049935818055514,4773324754124023780,4463677520375651906,2467482398550569522,4463683928406942251,2531619210121065026,2441884359358551007,15356752615380935234,17349024795448976427,4914723817021304621,522668176727471168,3151170918647007040,9107264933978179,4829075622048489515,3684209335920165634,1518582518457053952,16429483302322455106,296889849352224]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w238,w570,w0,w3,w21,w225,w276],[w238,w336,w0,w3,w21,w225,w276],[w238,w0,w3,w21,w225,w276,w272],[w542,w238,w0,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 356 [424464470575735924,16298777743930170944,12737025150401381440,2309223037884449842,17337506296083713104,5850627896871448893,148126499158114849,13026712441222722050,4846790959289019890,6063357081619465183,3594482792306631252,16285629587292365791,2468500644366967379,3666566937758982699,16293518836969639410,882954369320895042,11189673052319253471,11542145578838277620,2584792682715234624,4891009550200975560,193743575192722176,1530668362471070510,16154435029915529580,4923630678551478320,16461188802218568160,16434393583320163442,2370041439698609168,2165173969768824900,864938244788241124,1156933914801004741,4702907061186416670,84215150]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w238,w0,w3,w21,w225,w276,w277],[w283,w238,w0,w3,w21,w225,w276],[w242,w491,w8,w3,w21,w225,w276],[w491,w8,w3,w21,w225,w276],[w242,w0,w8,w245,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 388 [3941413495293045547,6724647548232088636,6813760548989296469,2386347821109032279,6247589356057548469,5827903323977766187,1012735099834733535,1431952332789179701,383370027822043962,2675701424968761424,16311354220171374162,2584839558588670640,2598049280309796394,1020945190966441262,6184268150228255203,5828268293840036638,16325898234627220254,153653461076217393,3108254860812615906,16335186912818504396,2309818904007991089,4468102025549063486,16728671556210676194,16293518836989304369,14666019526284549633,12852024910506277811,17878027537053196978,17893466721514686550,2584840151380836925,16090813856588291901,17676080928599700704,16091925540071689741,17488007662151872291,2471928581490651709,2309820780873002488,3596259603139928078,16311617721435676702,3833476023087694466,3981478136504846]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w0,w8,w245,w21,w225,w276],[w0,w8,w3,w21,w620,w225,w276],[w0,w8,w3,w21,w225,w276,w621],[w622,w0,w8,w3,w21,w225,w276],[w462,w242,w0,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 414 [12817291949690816555,13236843154879752997,13847997280057487848,16107039049184105183,10024039824044556595,554505878908428078,4845295076017252273,14260987645752018043,3011162799530953881,10965869578804048384,4756936076779645243,2060600360213649480,13021229392838469817,2202868878572145456,12362983205560789259,12682711606724964585,2162487771497543810,13099878773872022817,2884582067777424470,9848062340716695128,3626333526971419317,13050359581209726453,11458132303907672,267278337318387794,13052183039371792937,2680731579575967274,2457881106864458782,4260899762119805835,16365664529124745874,4478240621410270721,2176661610903253480,15813783650217886178,2482737333905814199,2585026078774005365,17850164283791755404,12355423579650134845,6354148571851565957,189861]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w242,w0,w8,w21,w225,w248,w276],[w242,w0,w8,w21,w225,w276,w252],[w242,w0,w8,w3,w21,w276,w277],[w283,w242,w0,w8,w3,w21,w276],[w462,w0,w8,w3,w21,w225,w433]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 384 [13970960157563300034,2316576575437547720,5828249514987628046,4468329157070663906,2440984335086694882,2458492482658426670,5918611847570984480,17777212693880713442,2257865321359860285,6009221581625303538,12746658870803671861,4464813114890336440,6139498567168670579,7762916833846801747,6400423341783191985,6138885411683163950,3698918873180214611,7734124095837918037,5991429981051233247,793288272707313531,12746782690539339954,194547291983623858,1153259946744107294,3842435812148212453,360375934965338965,3076207770277700101,3737753555501459342,3737759964527935008,13453064261481807396,16365610317955326650,16149403923757997569,16692434697246438849,11945618197639654072,14822969552484551260,9793037282381778357,3737893262655664359,26601466796445353]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w0,w8,w21,w225,w248,w276,w433],[w0,w8,w3,w569,w21,w225,w276,w433],[w0,w8,w3,w21,w225,w371,w276,w433],[w570,w0,w8,w3,w21,w225,w276,w433],[w336,w0,w8,w3,w21,w225,w276,w433],[w0,w8,w3,w574,w21,w225,w276,w433]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 494 [1004832042046397291,8969898783785006582,16076597688089144187,9220572619462524768,16127440781762564542,13238251689857645522,10609909042527729585,12788951340715159163,1946037326236332311,1105650577823608854,8945821414472177592,2268426592948270047,8877079439654057905,14251979528962838411,12746414300213796672,4464325383155790018,12973534284354963667,11192924693171789639,12324960514988531941,4880418429795032916,4463863532755649595,1818209276871857156,1496534147035112736,5488564319729486684,1228932120853317393,1011954278311442362,12994112039908281846,2355580831739917024,4463314323324842273,10993924266177309460,1208192049597745163,5352445111913176132,4878589903076264718,4905559093683960712,12973496416296700971,16472876292679250192,4905003369837052240,796715709102771292,4890763007710477815,12341001021238065076,9405780056827693835,5479485828070822066,6128005963345871541,1012039246024491188,13241626618905781190,5931815803500968851,14149294346554006596,12356954353882680133,12084317254641945271,12885275422175992644,8376119747391545777,15547719260258020180,3280894574384441410,132]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w623,w0,w8,w3,w21,w225,w276,w433],[w623,w0,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w556,w225,w276,w433],[w0,w8,w3,w21,w556,w225,w276],[w461,w0,w8,w3,w21,w225,w276,w433]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 392 [827178778261965660,1990793037338344203,5383784709965810568,10140006073258521528,1950254016311820558,16190752407562357531,14520758036828096832,11149007896969845916,13369933408505149867,1049499373169396120,5225489546702597010,2164857073188806219,9547702147901654148,16478753822556338564,651718546101153971,13099658278848999710,13534859188701542530,17688822019787132554,16508882846284944445,612783396826613808,16741495571624602504,2176004441551218720,12818031938850530272,2884564598779088418,3076764655737285390,4060085098940068482,13987099290009453086,12834754323168791329,12817840491479116067,6633280131992266026,12360898660125166539,9514711052277491627,2218887606726482616,5902064630542945160,1983851145740360572,9427133887438489645]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w461,w0,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w624,w225,w276],[w462,w0,w8,w3,w21,w225,w481,w276],[w0,w8,w3,w21,w225,w481,w276],[w462,w0,w8,w3,w21,w625,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 462 [1005098698352151755,12361773759719066431,3281853213625920344,8976115215672023947,6281885059097094203,2002726464512379819,17777184433238643147,13165498414878375693,9824629170837658460,6163384091047490495,8961388219030930136,8959153955032216543,1566509201752387807,5141938407539283281,14703862202949847924,10922483028730175561,320804145042402094,11004858150841250887,810167466557225244,10668625754338172491,13194995749016415122,8391466672073464701,14822969595214001470,18120990561081028021,13449935546863823709,18119984931873127335,12095502544482642939,7733839106354633644,15807368609129149915,17356709505766751436,8594917199252905397,17090595243075001851,6173160574105135989,17853757748974433650,18094519299262293053,17356728209391078027,4270891589819016662,6128965066157175953,6772164496750663005,8320979147394087605,4980547028784608372,6653447516880483780,8842724810756414901,12413010565760542551,13218597131605343141,89831514]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w0,w8,w3,w21,w625,w225,w276],[w462,w0,w8,w21,w225,w248,w276],[w462,w0,w8,w3,w21,w225,w371,w276],[w462,w336,w0,w8,w3,w21,w225,w276],[w0,w584,w8,w21,w225,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 448 [13997715690437653175,14712348299540704044,12846314764571136994,8422482453008820266,10025507839400171298,3738703617777739954,16301668509486560526,12745840790310240323,12745095190476378666,11594438929296711590,4890764220476465174,13310304733505970090,17956941884190423223,6463194792728381969,13238269221537147755,11646624726300429814,16114744640936998299,17849937716515069906,1547850652593676160,12083465326260099921,1043569530585316110,3116706975001850143,4693799280719803972,4463265801986929778,868143643296314596,9746083214981335900,8866316223108932743,795800887645571995,8840760384403058916,2470022034972783650,10643775816513306820,796112437563958201,13219331903959643996,12253022542355738800,14144311852803351563,6128025000810843216,3508502299713342363,12374689131689390988,16767432540090579899,7137795822975679282,2529951804857312003,1022972282847933323,3740437280681736827,8871681277866703995,4463973999444728684,153046473564981]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w586,w0,w8,w21,w225,w248,w276],[w0,w8,w569,w21,w225,w248,w276],[w0,w8,w21,w225,w248,w371,w276],[w570,w0,w8,w21,w225,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 372 [3524269847011342531,3585740730297888822,16376563724821674162,13168784458854938544,13527541276850663659,4085858993872530555,12818224737393782411,10050746206585260856,16767151367951431859,17738386757447813937,2172395886003774781,6043565038573072939,16098490562005688167,16080580629850122835,7359697758974060051,7733770527969840627,5921360662597958430,12877395182333669602,2717442210737965925,13312696280250713520,13137758044585478916,8277341318250914996,6043552989160939521,1251248488726594748,2537298135947290213,1163026338958063118,10043526945575809026,5408828339455602963,10127503059822626427,7045321853948526822,12746876783637870219,16574942512443404983,1527489601889951777,4463237783911032107,4496018853786825329,148658258559839842,85135664]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w336,w0,w8,w21,w225,w248,w276],[w0,w8,w587,w21,w225,w248,w276],[w437,w0,w8,w21,w225,w248,w276],[w0,w8,w21,w225,w248,w276,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 381 [16077332528652560578,449781494886301267,2670112199374103519,2477512740871830286,13425056650896663083,3310833118220780724,7072447901513933351,2370665149782963750,14681383917860217426,7089755892128443326,16387392584708310668,16608128340828809393,14116047313977097712,11203965431573635942,2746177353910487931,4464584415546750603,1036784566581454438,3714177455903620747,4085642869542970335,4463317421397881740,2526109918401979270,1024769625056633283,13167360634963824177,16767432890391782587,339105463808366513,3925750720674610742,5439049726614516579,1022655264240153782,7331233187335708299,15861121554848828251,13312775813521439611,13024268722109172484,8893619134177084932,337853149428611857,13135599355471216112,5433165679752341428,1155086333404466043,12682781984167066368,8869765128260077495,16612507116853572353,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w542,w0,w8,w21,w225,w248,w276],[w0,w8,w21,w225,w248,w276,w277],[w0,w8,w21,w248,w276,w277],[w283,w0,w8,w21,w225,w248,w276],[w283,w0,w8,w21,w248,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 437 [16612807187568683206,16582506801116800528,1008454911811872944,1226692218939239614,17356617562711375552,12690598809284213530,1614453706844518329,6318803695008461542,12877956801611936001,7734124347856958134,7734848227961546421,1538196337588524981,8277436975767953664,3830333332934287191,16072880556503956347,73506015166816018,8885610532254201121,2473027257016256080,3688021304955708027,2033303092938880379,13236577504819776379,1006188726690975272,8893260223182105397,6320440027164761979,17348392506751282027,17849264917467313469,17690412081091186560,6318857803225855549,7196606498073982225,6319051720993036223,16297164493853421855,1674759016906893504,2748167599899406818,13052051789617434144,2462099764393411042,17357468932295340515,2174660857495216429,13067108432934419954,34654622771580455,2510261965287531131,12834753660324995963,2770803761557416738,17510561081053377503,1008071702572228403,16153166059681032981,12877682166011213233,8897760197540365559,8897766752474167219,2167666633672627]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w0,w8,w21,w225,w276,w253],[w296,w0,w8,w21,w225,w248,w276],[w296,w0,w8,w21,w225,w276],[w0,w317,w8,w21,w225,w276,w252],[w291,w0,w8,w21,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 419 [7725096089045491563,8887491804057694689,3822984022771949419,17666528359722466955,16081841877373887021,10050646720720362003,12809994297467278622,17676944626596647415,17922272833417463613,4089518580025232145,16391754881563851534,13962057983668138848,16226112247321637425,8877413673331473329,10031965959319809054,16767898799433036590,8867087060123417394,3812494494658421727,12932991998930432891,18136251555390800695,2169530440438482701,13166189654522228959,13777568848864278459,12771632274035125751,12903155641263191987,17848862901980868887,10136700122206620177,12451060965591158266,12417546841070702074,12451060965573439711,12451060948628451551,14631617845808652155,7615791528898334347,3313144360504385370,2030467553317609294,10072087230131188170,16114055358436846010,12744955478987896802,4464449006490148781,16662748788428872647,1006477273674529915,17360726612472925147,12791312757663926333,13168770628428991400,1949649122603306481,17661828839022574534,5993712432413878333,1953713052299068383,15617485011772209948,13897858978702815665,1004815430437433814,1004820315745664108,17848282922116545388,13722217084401433613,3311872917607685617,1004786165836078990,4465521013200780092,18142051670890023879,13530928602421094461,16769298208650956279,13367773371195848625,10023758950353266871]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w0,w8,w569,w21,w225,w276,w252],[w0,w8,w21,w225,w371,w276,w252],[w570,w0,w8,w21,w225,w276,w252],[w336,w0,w8,w21,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 431 [17756401157261781996,6140067157717203005,17035969846844281011,15581881625664874091,1434106476383190518,980389803771159862,17683009418723507355,10024567170654406973,10655262997299639947,3509207028296210018,5538386149776905045,5504723315592311990,12733005184231361557,16191778425483081924,6218146606836141504,12732999494166860257,16077300128958951604,4464686671162375539,12732996336683935320,821225093241457504,16190693871883537227,1518083294495705874,17429129272012878001,13300219365766691133,10096613743920199860,6993642482808787302,16075153250049745166,7543783000830273939,1615031729333737099,134844883710109206,2192072971412114202,12743410895157534229,12195168410119597001,1518083271967159782,795787761499180641,10655438919067284364,16806868195960818492,13455263859322063691,12325218849656090800,795882834894053555,15874304791840596959,13057426615638996556,14827202101497872560,2185196573446672228,16085798932934942899,13021690345937069699,13135639183769684836,4463264252428497076,253253641243450]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w0,w8,w21,w225,w252,w272],[w0,w8,w290,w21,w225,w276,w252],[w348,w0,w8,w21,w225,w276,w252],[w283,w0,w8,w21,w225,w252],[w0,w8,w21,w595,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 474 [5430317075615301468,5574446709101845579,13099211395658269020,13289957298150349812,3313561767389230260,4463596362019299096,4465182549411377143,16090065848211557194,11808267500496315795,1218988563610952886,16107755125866360879,4464391844337228195,7045401251354112505,1006145952564449260,16612768328200353468,16073881660214218225,14681980304803941312,13897878152779003838,7900403829036748395,9430487239502712638,8078885650201180594,16769298207095880603,12350293421491949152,13455267367774592102,17358608259302722408,4506729278299140125,13809126148436522934,13309978629140310199,13312834788680317124,795812339536408756,1202659772419191775,13455265524947290955,13153795573016846784,5407498673909452232,827288031127620363,1942773871798848332,795865265749052235,6968394957058902907,5407529731107801931,1216173878426372939,13500819064715381627,17560624794149271855,3941739681853688637,16911572120226184689,1005225473180900400,10589583136850501495,6650996143734468444,10589591303434612667,3873622420283273052,18150314880639312607,139645708708020797,16082751459077751775,16082637883113862051,12961135924862908595,13167324316773858809,4090793865512883899,8887490455946048821,14645131300614301877,4464733256958033397,13237583106544980987,6138603538669253096,12913201897733707699,12356500910063246010,17668559441759876491,10031967450200509245]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w261,w0,w8,w21,w225,w276,w252],[w261,w0,w8,w21,w225,w276],[w8,w3,w21,w490,w225,w276],[w0,w8,w3,w21,w548,w225,w276],[w0,w3,w21,w548,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 376 [7729006834944412779,882129128979901580,3178483554211520300,8867178011249675030,14033711006264274091,13309697843191347121,13555296891577254646,7744857606027671221,10046276513520071727,2512828002048683822,1314484717600910847,1746825698435647413,1708290714114141835,4465516115767370719,3743955804150991627,8915788002263514613,7749328325711541643,4463845545022256175,14114101178371661628,1005726084034851094,2670055968795058151,4825242166529094940,7729011168893854059,4824880511148442357,229109000773377359,5918820480641762015,16074843597001667573,3743955793460140451,16407148162712288757,3310756233240882417,17591944011357282147,4464164673173111613,12948384082654652005,4464109278972853443,13165467236578507660,12819006954769896018,3108764402959811555,4484281642596913707,4677025794986931128,14275913325201606690,6043661973781384033,9095897323822595687,12358483270724608952,4259953507843981544,13165467236578133054,16610750918373030738,9868200086743825907,9548807500862742075,21074]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w557,w0,w8,w3,w21,w225,w276],[w557,w0,w3,w21,w225,w276],[w0,w8,w21,w558,w225,w276],[w0,w8,w3,w21,w225,w276,w549],[w0,w8,w3,w21,w225,w549]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 337 [6981631384064064711,2730221265417188892,11258426959222765682,7454222484720234727,13669870394842954526,3665774128762578514,1044047721732908919,17574898689219093429,8441194736448366653,3310741915332425691,6317492509129280883,7733290974434275814,16619758128294245675,2676795906765372915,2443400588410162245,16408780265183390507,12118615069699467441,8885096148830928372,10024039825336409659,12737441045637805630,5814803681521034818,6248124723678107317,5925349404375930316,812041280266970437,6224506540880582469,13122449590955496678,16409065475340143448,2498106067755350864,802392052922524245,12819006716327639979,7290038422485017571,3665687911243594526,16087511244975123963,13059865394736876483,13308390663767241446,5931889678205449139]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w0,w8,w3,w569,w225,w371,w276],[w0,w463,w8,w3,w21,w225,w371,w276],[w0,w463,w8,w3,w21,w225,w276],[w563,w0,w8,w3,w21,w225,w371,w276],[w563,w0,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 405 [12876833336236094132,11025341982255627763,16302532702785327280,4484190246036673603,12842923764114940518,16091611877064246195,14163979287222533571,14526853850413482681,12842904097439574425,689248703542993843,5425598724758060692,18175949655396535051,14733820371976033353,4952451832842321335,706429281320738233,2049394066539088859,2371492038652426423,12354063958644257719,16802502159975136759,5301948956658306673,12270912930249046603,10706263628034839519,667690796770640863,4465814720752585473,13021764268613999677,10674573119876316004,11079027277673128119,5425434476434528713,16792035471311719321,14452254661139841202,14754329272692553868,2056096139211968156,9491380450733495224,1046475445492000827,16808755086052419755,836766879053557825,16784403382556070632,5464341831212112194,5424935334422294555,1194743167020895003,202120607749087]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w336,w0,w8,w3,w225,w371,w276],[w0,w8,w3,w225,w371,w276,w272],[w542,w0,w8,w3,w225,w371,w276],[w0,w8,w3,w21,w371,w276,w277],[w283,w0,w8,w3,w21,w371,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 408 [16407282917969111842,3899601667027512515,2164857653500256867,2206697707461042998,3933496398974426635,2355981717365547187,453539071386577166,834794951107545536,4469342467480807710,2202788747485724153,5446709457158800566,16480458008975160502,16801028058423847264,12365102399855126816,795798185163528619,10643044630267096635,703899655679361220,13024657193731211441,11043953565241336032,13395418746253426868,795730515314024032,5502075326367316395,792827096989387867,5479474127730117376,5858080365365431051,13168826435170596545,4463260792026869760,792645977291754349,1530673546446483467,4254495029131412766,795642763260136197,795653565111250955,2306506023550758971,2322485432012505600,6569444721879286704,6570195185088773043,4465002606451957259,250797515721280381,12927932309411246971,12325800993539104992]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w0,w8,w3,w21,w225,w276,w626],[w505,w0,w8,w3,w21,w225,w276],[w627,w8,w3,w21,w225,w276],[w0,w8,w628,w3,w21,w225,w276],[w0,w629,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 371 [702565841640300188,14541013363424365326,10511599305449661625,16478753822556565143,2060600361879908531,10428525368365193401,850066850947255307,800597781261287607,16837563848009124747,12732714887380929312,13027159767949880067,1156051336206863812,1011986151588797516,835711624768130891,798331137917197840,93187232379783950,8736403499763305291,835711921373973323,7205830531405099161,16157732645323356958,1441222267189796453,2189099477629811476,16774928047330590267,15123155972344024256,4259948828778814643,7545249436834850878,9550307996378187403,7053686741918067586,2163385549230171654,16706980763938815175,2162541117138738784,7045334317311843133,4259310574336784567,8177049454109992798,16647401969377782542,12818955268027179956,2161978167185310435]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w0,w8,w3,w21,w225,w276,w593],[w570,w336,w0,w8,w3,w225,w276],[w570,w0,w8,w3,w225,w276,w272],[w336,w0,w8,w442,w3,w21,w225,w276],[w336,w0,w442,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 356 [2162822599279890628,918981490773315851,4612812201327191643,2178476082623417153,14044080979320922214,12379897895514966881,12324393627255770683,10249045127811971840,16297157189806842800,16308133362959525478,16297157190495185728,4991081432156033200,2675734548798662155,12695149667475667726,13453294119811769267,5314463080476488163,648722585107694054,4701762410126924553,4463417289450558475,16406659150861690537,10177559349353917216,1959674777819031362,11051317862406873746,10560828353734042155,10877938445434610222,12948451133334567739,804211611088855520,15266958830125363682,3086055575021489656,810130211899044638,2587632660506521826,10345299537220739762,16293620896149675666,16801010607960297011,237023777]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w0,w8,w442,w3,w21,w225,w276],[w0,w442,w3,w21,w225,w276],[w336,w0,w444,w8,w3,w21,w225,w276],[w336,w0,w444,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 359 [14703844627441418936,12844804086664215736,9286997664309387954,16835572312955358851,3450565517925452160,13900366013471918978,16806176090597395329,8135817751445043584,13311864178482054066,2428536678317857098,12732155229742674355,14789246309026122017,14108519976132230642,3110625880446808765,9043712046032797874,17931126400123247167,10291815317321416237,1005416788254833043,16117835487571292846,12541945222724009107,15267012043342553234,2500108162550718255,17522988090594026116,2355631724544794173,3117250583866815499,3895088908172208964,2466630223428564068,3428422614467523643,3612084861594119838,2500027805729960715,7497922543507090190,1005180281329496546,4661474152243864088,10512319290519314219,4846401724340707902,12973537790026198931,2441807578592845456,3976599119145262]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w0,w444,w8,w3,w21,w225,w276],[w0,w444,w3,w21,w225,w276],[w336,w0,w8,w446,w21,w225,w276],[w0,w8,w446,w21,w225,w276],[w0,w8,w3,w21,w225,w276,w534]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 452 [8991258801312857287,4225351904079833036,13669036039344496276,10048031107132341680,2573559331846650039,4465226068964902715,8290698166642206574,8638799049682001559,4661479825891976994,12264043982487757977,10674818235791938527,13250680662235697812,16808326459096894962,1004913242443788865,10896361489859087173,17811129105721979465,4463951896288661053,17402154366404522774,12790468401594046477,5950543892454051312,2171492455777444018,4463597939397874655,7575648371321593630,2173966545744617998,12745797322083492323,16312295019926925792,3523519317408866483,7593744219627204787,12785964718118449705,2746797880669310450,16769068227051531051,17883230289315404129,4465233759296352991,12809337640823545668,10847938116357501384,16080915967782589990,15867521468749822947,2687613285344260907,13888188521753129141,9293194532877025460,2184820913683493043,4038445426636153010,2157421193898118041,10019132792269638465,2932038798592412427,835711957798813881,2453092465428371883,12325009859768726027,226]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := [[w335,w0,w8,w3,w21,w225,w276],[w336,w0,w8,w3,w21,w276,w277],[w283,w336,w0,w8,w3,w21,w276],[w0,w559,w8,w3,w21,w225,w276,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 304 [17878776777647271106,2030529555841863229,2432438753806748450,16797918509835412114,10512278988043498019,2202788755958305071,2179623330843079650,802978516699091938,15267146927724081675,16419978054430755631,13452827178793401130,13025172131353922336,801078553251361986,3523306211678833678,4470667072018529340,806338616332661221,792827097137894155,12950860362251546683,4313923641683360554,4477336833057075938,16083728720044348383,13453064261517323235,2175767158160503266,814643423727383792,5315868103504274399,13972774481992541151,12949085103654029721,12322979134722251443,12970904899744906043,17344686734147053888,5280835158810511933,10173050388969]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := [[w0,w559,w8,w3,w21,w225,w276],[w564,w0,w8,w3,w21,w225,w276,w272],[w564,w0,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w225,w272,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 365 [8991434723173301447,4749402850456758220,16792688100177989040,4283424122445700208,17572890112351247033,13203273965259329136,8886410267889053306,18035590032981794606,13015308687396021821,74671447939353508,13021763995631901707,266761109887335268,11080988871322479390,12682674888798477342,813826641257644208,10418155869978338271,14738382281655838987,13266620343965879480,12370131690176678792,9364073801882045113,9995804809873818126,296837675751263006,4503803916159327435,3351508113089462505,7196500739732308895,12943093658122564795,669146598624768436,6583237207536700161,16166897918972549980,6629399808108594624,4540163634694047152,910535318705225227,7822197036845962590,16146831582147210261,1009844277972363955,13059032552466157058,33796099]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := [[w0,w8,w3,w21,w419,w225,w276],[w630,w0,w8,w3,w21,w225,w276],[w631,w8,w3,w21,w225,w276],[w0,w8,w632,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 352 [3225142383421365803,16342486360348553771,11071800746393817267,17470095439817662976,11038522044938604349,2027115210232437795,4225466413906536626,2466612167779267102,12817966438373991083,16333186110986629674,14701351038162690640,626031458540093552,772837461873937291,12698747631619336507,13388573552027220426,12734421675127466244,1203833948228470468,337775146306941105,11025105546283586736,810894292402375056,6646130036608754699,6632407366502136780,13096771255722553830,6633346392385084480,12732718167322135398,9524697324580095203,4484211271184476364,1025446376160217917,4749110933847257574,14306643772642444008,4287677236392473521,9995783632186813243,4494986183128614025,528546790499851]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_62 : List (List Nat) := [[w0,w633,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w225,w634,w276],[w0,w8,w3,w21,w635,w225,w276],[w0,w560,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_62 : LevelN true stop_T 8 stop_d_8_62 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 342 [16706980763938815175,15798024123969117792,14271409200698166027,2025606681353303905,16651821763394251579,2191766028029703968,12747169564395519547,4259948623314706915,12819007953279257438,13601065504671335395,13024604412729671904,90375587597541600,810846397850454900,7545249142514523707,16407147852648199708,795135725202029236,1012061605400195083,2586106213560399019,1018572053384704716,16301625353651494411,8015829484827439744,2045166053877302754,7545249431974258870,4299595270912730662,2514058298097119803,3076207083082911291,8991396510030504114,12890950667581123134,8698904379478445661,8753154581059106699,2844788062581892923,16093867991954193079,6796464063426490978,130290036314]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_63 : List (List Nat) := [[w0,w8,w3,w21,w225,w276,w277,w369],[w375,w0,w8,w3,w21,w225,w276,w277],[w636,w0,w8,w3,w21,w225,w276],[w0,w8,w21,w225,w276,w277,w253],[w535,w0,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_63 : LevelN true stop_T 8 stop_d_8_63 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 394 [6655395239306816273,18180563123275783275,6901018827069675608,5887642321171119134,13929938561437218739,18180557875180420607,9206789400049018301,14318836522347658332,13907137070389089733,9654641376599235935,16095221533252086545,14363982884306375522,16572214741187694175,1519302602961936321,1048416001846493509,10054489270695094476,4290111318869679240,9622706038646683688,2070725511594158978,9596754771870813899,2192107678357331483,6248035359560913889,7740374304070690171,6133370476764560251,8871617045147771615,4464614509619018581,4465239577734370735,6319981270349731295,13240288093976744222,6137978949224345879,5133524017482822623,17680678996537111931,11295284724299799633,10055298941107214350,13347295532012902585,10561145272752778138,13836158796530883755,4105345843300339209,2203589656379785705,10512721716871973707,33024191139870]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_64 : List (List Nat) := [[w283,w0,w8,w3,w21,w225,w277],[w283,w0,w8,w330,w3,w21,w225,w276],[w283,w0,w330,w3,w21,w225,w276],[w0,w8,w330,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_64 : LevelN true stop_T 8 stop_d_8_64 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 360 [5616954268711039580,14754894849622925840,415276976617931445,6638970141084222912,5971529143192606149,2175772012790865711,5828535523045483298,16144877045077537759,16090836667264461489,2819339069321769476,144708040195890994,3124419916131422434,18095991198025132800,351032495604377042,15202933181277069061,4463694731098632741,16285917525140775511,16078460959377646161,16316627156541887236,2309818903984922417,12836349783226627374,9245309622538276386,2184776183945765344,3594548968349114851,16285616462628779278,14640783166820982272,1953221627790396616,13052191151054783155,16724977599136289468,17359162731225727984,1046472184763141933,12950243426838296604,12843009416401291651,6705449420951326346,3491379542439770808,1968551724605714971,90512157908994]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_65 : List (List Nat) := [[w0,w330,w3,w21,w225,w276],[w283,w0,w332,w8,w3,w21,w225,w276],[w283,w0,w332,w3,w21,w225,w276],[w0,w332,w8,w3,w21,w225,w276],[w0,w332,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_65 : LevelN true stop_T 8 stop_d_8_65 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 430 [16153060270251149355,3831273908664477105,626086084423418296,15344572679278298335,16083036173653345581,1005942241226600819,369297769339510072,5616599113305051649,3480704189764347936,2317720127172195042,16131979570068131364,12682948770912390916,7124601280892440098,16405299589116222762,13127415284404198913,3613984628192203234,1019254014318689781,6714952746768851499,2158101769578557922,3121806260018668064,16149399063988854571,16149400173651604003,16509674870916641313,2173114222410604081,2315446378716680419,9058933979404689422,15793698140805272799,12876422744945160887,8134154851737871037,10897428825205421852,13197649688400213911,16693452368840981178,2468226861741696928,8248279143278632823,17519535061584383602,11935591976153589565,16130615292700402754,3151173044076196628,3112020270722965571,4010264937874071026,15880500934731777863,4829081171785866616,15213724549363523378,197414923643395579,353563313188]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_66 : List (List Nat) := [[w283,w0,w8,w310,w21,w225,w276],[w0,w8,w310,w21,w225,w276],[w0,w8,w3,w21,w507,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_66 : LevelN true stop_T 8 stop_d_8_66 := levelStep_fast (nl := 764) (nx := stop_x_7) (decHints stop_P 239 [5616518884856344802,18231942512099254080,1017829053956227405,16365565444938346016,13067107329271545345,17498223920168312375,2177408333108103981,16091611187138994978,34636953309557875,3398971914942931579,12876454469058029753,14924519576278104866,16106611637093265410,8874945457968509618,10023955639406031135,11462069941340956,12830841053706782642,13020922658775831031,11295284930407688500,5418358873769378460,2440995178604827467,10505081063974968843,813826837052404363,2995705253174162399,4292979014593355410,192406498602359474,32]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := ((((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ stop_d_8_7))) ++ (((stop_d_8_8 ++ stop_d_8_9) ++ (stop_d_8_10 ++ stop_d_8_11)) ++ ((stop_d_8_12 ++ stop_d_8_13) ++ (stop_d_8_14 ++ stop_d_8_15)))) ++ ((((stop_d_8_16 ++ stop_d_8_17) ++ (stop_d_8_18 ++ stop_d_8_19)) ++ ((stop_d_8_20 ++ stop_d_8_21) ++ (stop_d_8_22 ++ stop_d_8_23))) ++ (((stop_d_8_24 ++ stop_d_8_25) ++ (stop_d_8_26 ++ stop_d_8_27)) ++ ((stop_d_8_28 ++ stop_d_8_29) ++ (stop_d_8_30 ++ (stop_d_8_31 ++ stop_d_8_32)))))) ++ (((((stop_d_8_33 ++ stop_d_8_34) ++ (stop_d_8_35 ++ stop_d_8_36)) ++ ((stop_d_8_37 ++ stop_d_8_38) ++ (stop_d_8_39 ++ stop_d_8_40))) ++ (((stop_d_8_41 ++ stop_d_8_42) ++ (stop_d_8_43 ++ stop_d_8_44)) ++ ((stop_d_8_45 ++ stop_d_8_46) ++ (stop_d_8_47 ++ (stop_d_8_48 ++ stop_d_8_49))))) ++ ((((stop_d_8_50 ++ stop_d_8_51) ++ (stop_d_8_52 ++ stop_d_8_53)) ++ ((stop_d_8_54 ++ stop_d_8_55) ++ (stop_d_8_56 ++ stop_d_8_57))) ++ (((stop_d_8_58 ++ stop_d_8_59) ++ (stop_d_8_60 ++ stop_d_8_61)) ++ ((stop_d_8_62 ++ stop_d_8_63) ++ (stop_d_8_64 ++ (stop_d_8_65 ++ stop_d_8_66)))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 stop_l_8_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_8 stop_l_8_9) (LevelN_append stop_l_8_10 stop_l_8_11)) (LevelN_append (LevelN_append stop_l_8_12 stop_l_8_13) (LevelN_append stop_l_8_14 stop_l_8_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_16 stop_l_8_17) (LevelN_append stop_l_8_18 stop_l_8_19)) (LevelN_append (LevelN_append stop_l_8_20 stop_l_8_21) (LevelN_append stop_l_8_22 stop_l_8_23))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_24 stop_l_8_25) (LevelN_append stop_l_8_26 stop_l_8_27)) (LevelN_append (LevelN_append stop_l_8_28 stop_l_8_29) (LevelN_append stop_l_8_30 (LevelN_append stop_l_8_31 stop_l_8_32)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_33 stop_l_8_34) (LevelN_append stop_l_8_35 stop_l_8_36)) (LevelN_append (LevelN_append stop_l_8_37 stop_l_8_38) (LevelN_append stop_l_8_39 stop_l_8_40))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_41 stop_l_8_42) (LevelN_append stop_l_8_43 stop_l_8_44)) (LevelN_append (LevelN_append stop_l_8_45 stop_l_8_46) (LevelN_append stop_l_8_47 (LevelN_append stop_l_8_48 stop_l_8_49))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_50 stop_l_8_51) (LevelN_append stop_l_8_52 stop_l_8_53)) (LevelN_append (LevelN_append stop_l_8_54 stop_l_8_55) (LevelN_append stop_l_8_56 stop_l_8_57))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_58 stop_l_8_59) (LevelN_append stop_l_8_60 stop_l_8_61)) (LevelN_append (LevelN_append stop_l_8_62 stop_l_8_63) (LevelN_append stop_l_8_64 (LevelN_append stop_l_8_65 stop_l_8_66)))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 301 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w8,w3,w21,w18,w225,w276],[w0,w109,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w45,w225,w276],[w53,w0,w8,w3,w21,w225,w276],[w31,w0,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 301) (nx := stop_x_8) (decHints stop_P 458 [17984332619994308236,238449941020930068,6881091262275145483,1066260802215078090,13347429249269889339,12686799274740060307,5709318640755327920,15813180339947094965,13344411141386692413,3521601135430587107,13344411151451943897,10032643636842066867,16409814388138839611,16408389410065445872,8278666351566809776,9184897393261476959,13791776200486854516,13776013311910821482,11461163054997418939,9286286409881053172,4281179172288459908,14503857966471688681,13884769565914750796,4301768558316140996,4986012021280168441,4280173936207344095,17782053293339152838,17690384941198472851,17344911236977874957,10643588683878979597,6887867816990718267,10950972322027700045,14486673771947302388,11278154732156090828,10077917635540827084,2051404982821863903,4746675813495732508,10407554167026605825,8840774080633179051,7512249892597719003,1051661841991113948,13884769565977665339,11498731869925587396,8691708649138484149,7395949315681095359,540677603781796794,17797090485361708534,12246333575876278285,5899596486531847097,14716368306449281968,2178537148475456315,14102038029463702732,17574085612942177201,17562547280128392137,12819013123999415239,9286209023537042403,2189768932067242974,17642843034870558267,2159020702047946884,17718200961596647045,3982894145337]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w0,w458,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w225,w237,w276],[w0,w3,w21,w225,w237,w276],[w238,w0,w8,w3,w21,w225,w276],[w238,w0,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 301) (nx := stop_x_8) (decHints stop_P 504 [17495407001108397250,3655712827931883789,2503879206017179140,15658863258735972575,3350549922068573661,4877992253417452427,11885627518048215247,17866599913080250591,5743484205795015349,8813308416957086204,17512514487784404847,1877422292925028877,2423182141209655407,9861956455094043200,12813228160079203103,12825324024506397116,14752419964107143967,18211184478373224332,12835127897398168497,16108302494527398385,13041720320697234737,17739427078282542159,18185781076696338388,16355454441947487638,17416016910389196248,13957252425824751393,2445939145970322305,1364839310334030367,10321026569089642559,14971077561498994163,15181554035855411442,16086002269335395061,9995130053174555265,3354525883835022447,10210217943159274271,17931961034742487839,2273669069278252465,10186282674530941138,2447937430429495839,2447941345641373581,12639617746602471182,2159141404611148024,5718825087076883769,2159073459896384989,14942202385279344505,2282478098410478840,14755516256227920118,10061542915017625468,6880320745480431799,12356504512443136847,13626236569426721711,12753549967729162155,2661843630218174967,15808186783730376667,7061000038727677471,9509312876936801751,17835649718598966772,14922955882696388500,18289044954988289532,11865213420308068248,18293017907890712541,5678828570431838938,2161061378540785615,18420249562838973930,18126740961369984865,5709189880825715485,16089987061261474045,17735088410732516785,2283595625725103924,12751413900630516214,2158330150351074847,2157767228039028075,12817151209751306123,15843014638902836187,3342179802750459]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w242,w0,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w225,w276,w433],[w462,w0,w8,w3,w21,w225,w276],[w0,w8,w21,w225,w248,w276],[w0,w8,w21,w225,w276,w252]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 301) (nx := stop_x_8) (decHints stop_P 410 [17573290989134724290,16203717529824271389,3107397952785403075,2576586250666242844,266306237875745675,11885627299495985631,17463866396012155103,13491861455312874525,2500256847559308075,609384646652901045,11664266931603132200,14052224529074604787,3658627086964093734,4161853572398211295,5908771505685946591,13555257274505961488,1971483021267469765,6980399398842851164,17712200896947293694,1006779212740945421,9349016390780869862,17903770708837136411,2157763775048830760,17419185445088963532,15861112055170586125,12370216157077102363,10052528817454276831,13970144182597169608,2157763801188736511,4403943984787372845,16095053568154063327,2159126237248718545,14708187637933531005,12745033773500583004,8699296901519689156,17842450233518312075,16117571624621028562,16126578764323716049,15806697685328248273,3390186486644459356,5408248950963434954,5408254407344185180,11814990520510779051,1057075005748117039,18035398360877023711,17703896077131799309,16912618450364095245,16911264950009323330,18068387333508688069,16496843236954505107,10096497183461668303,2246766218192216543,16073908722419375601,2158879945598563297,10240614599953080174,2022678837403185439,2160850269325303566,2159670768328085470,10127222400529588222,18212372170448707390,12635692284134060027,2157763780029696253,17608819402089401135,1057033072911728423,2210052585417126335,16108196219888333279,16271208444553904097,0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w0,w8,w3,w569,w21,w225,w276],[w0,w8,w3,w21,w225,w371,w276],[w570,w0,w8,w3,w21,w225,w276],[w336,w0,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 301) (nx := stop_x_8) (decHints stop_P 424 [17563127815677849796,14104363356231762205,3128684711499916220,17559538104157281893,3311185876452315181,17379148771488578352,5675062482358367338,4624620366993671093,16097622341680045115,3331289753466069985,356826409952375007,12950868951649616607,11264156182684642803,14827801666468638943,11052952715624266601,14911663948409397051,17356763879483432713,14177541568715345054,13158970528093921465,17329705063412906387,11025620579375946525,207060227300760927,12736129031164784827,16097239317841426019,13020406300453243360,7232673309444333416,4268178854574153951,11241793445338481375,3312744697498202335,1156927704119851984,11146603348019315647,13454821842941448927,1359859617201634499,3310396126145930163,12809280857828113217,1005116019441907891,16408323042359065502,4268038487733455536,12690646233597022687,16578826726994150357,2158374307707872177,7053676333349421227,12818977317852159478,1359870738977125347,16081171336579310520,16081442436791869808,5474709048444973377,16127722311132123871,17517988525623868946,1006144545494109035,16203881287987764231,10315423528352015289,16080972243130822847,4260004708168262000,1661250104453886642,16070829145695407115,17590490166902612080,12817223608236765755,4254509794971290411,8133332572352953190,16424751944218572320,12947973031955205622,8155442453516836755,2512762985753327931,182]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w0,w8,w3,w21,w225,w276,w272],[w542,w0,w8,w3,w21,w225,w276],[w0,w8,w3,w21,w225,w276,w277],[w283,w0,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 301) (nx := stop_x_8) (decHints stop_P 436 [6691324971279040348,13384581294291534774,14725678601479763395,16098609023176973305,1377525024710062704,9005913941491179417,3310685246136909775,18243969388793487218,8133329103154549293,16275846748396534626,8133408203023114089,10057037277920885426,13619694048673837510,16912056647399058931,13992103563110788596,15145026074038054393,16085516242436991915,14757203321532841344,3310396136180616763,2021618751914130179,16406950851085274795,890775099075145200,13097281038720549980,14808081162028191219,6983602533397408533,17487270351210429214,12820254843922045213,1040242891806172083,3311187732070837163,5668689490161318880,6630721375517597532,17391794949207737631,6179027609261442317,12323271325894332639,14249478141516733454,17388643704294661980,6746129905016050957,2159073459007517647,2158890110435843961,3665704894181845932,17661461827644540660,17660036842895926061,16275740709412082957,12776957683192254972,17421382045880154810,18311063457829164301,6392046122876126495,3313165743634332657,1230290923960576946,12798982387999307067,2967638836178973930,11758335123811322159,3256911509925343967,18389006395328872927,3311021080228856877,8578780644117547812,10314442572192422940,17711163781560351503,6644440806879878290,6670660860608797696,16102354330529272562,5544589680164419440,16869919534195012527,3596893693756289503,16005220714897632304,13218310266822802831,13542851482009598650,2512762306533794282,16128037677750]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ (stop_d_9_3 ++ stop_d_9_4)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 (LevelN_append stop_l_9_3 stop_l_9_4)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 23 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w8,w3,w21,w225,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 23) (nx := stop_x_9) (decHints stop_P 41 [17429432952146591436,5707453050310115092,18065697195044086516,2068827754940682114,18099796417463140158,13454309840058593221,46082770938]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18446724432818529059
def wit : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 4]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [13, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 5) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130520__k13

theorem PEqualNP.Outside.V_meta_130520__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446724432818529059 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446724432818529059 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130520__k13.upper, PEqualNP.Outside.V_meta_130520__k13.lower⟩
