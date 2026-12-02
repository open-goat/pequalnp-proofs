import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130319__k13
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
def w6 : Nat := 9982943851654580874
def w7 : Nat := 723401728380766730
def w8 : Nat := 18374966859414961920
def w9 : Nat := 12297791853048793224
def w10 : Nat := 17361377598347673840
def w11 : Nat := 18446687779573189836
def w12 : Nat := 72057370716405708
def w13 : Nat := 17361376567555522560
def w14 : Nat := 264913582878960
def w15 : Nat := 281406257299440
def w16 : Nat := 18446740762289765628
def w17 : Nat := 1085099281151364108
def w18 : Nat := 12297827174859843752
def w19 : Nat := 18446462603027742720
def w20 : Nat := 18379189035606212364
def w21 : Nat := 18442521884633399280
def w22 : Nat := 71776995251257548
def w23 : Nat := 17294086455919964160
def w24 : Nat := 18229670572478745804
def w25 : Nat := 18374967890207113200
def w26 : Nat := 14771750482783227084
def w27 : Nat := 18379188984066604800
def w28 : Nat := 17294087486712115440
def w29 : Nat := 67555025218437360
def w30 : Nat := 18446727516610621680
def w31 : Nat := 71776119077928960
def w32 : Nat := 17293822573129236480
def w33 : Nat := 18446744009285042160
def w34 : Nat := 17294103979386535920
def w35 : Nat := 12321848213987393450
def w36 : Nat := 18374686483949813760
def w37 : Nat := 18446480126494314480
def w38 : Nat := 17293823603921387760
def w39 : Nat := 18446742978492890880
def w40 : Nat := 12297923184558800890
def w41 : Nat := 12297917687000660730
def w42 : Nat := 17365598692207165440
def w43 : Nat := 17294102948594384640
def w44 : Nat := 18446479095702163200
def w45 : Nat := 12297917343403276970
def w46 : Nat := 12320435685142756090
def w47 : Nat := 67818908009165040
def w48 : Nat := 72056494543077120
def w49 : Nat := 67835400683585520
def w50 : Nat := 17361657973812822000
def w51 : Nat := 12297829726070418170
def w52 : Nat := 18374702976624234240
def w53 : Nat := 12321754755499010730
def w54 : Nat := 12659524727630441130
def w55 : Nat := 17365863605790044400
def w56 : Nat := 18442505391958978800
def w57 : Nat := 263882790727680
def w58 : Nat := 17361640450346250240
def w59 : Nat := 1030792151280
def w60 : Nat := 18446463633819894000
def w61 : Nat := 1085086035472220160
def w62 : Nat := 18446586229366419568
def w63 : Nat := 18374967589559402410
def w64 : Nat := 187647121205930
def w65 : Nat := 8608472841084956784
def w66 : Nat := 18374779942438196480
def w67 : Nat := 9838265713591618186
def w68 : Nat := 17940362863843014904
def w69 : Nat := 8102099357864587376
def w70 : Nat := 47851476196393130
def w71 : Nat := 2459565876494606882
def w72 : Nat := 17365019232399323388
def w73 : Nat := 18446463479201071308
def w74 : Nat := 225176545447116
def w75 : Nat := 11577242446809702570
def w76 : Nat := 13892690936171643084
def w77 : Nat := 14757382013288497344
def w78 : Nat := 3689345503322124336
def w79 : Nat := 280375465148160
def w80 : Nat := 12249977906276641280
def w81 : Nat := 14699973487531969536
def w82 : Nat := 57421771435671756
def w83 : Nat := 1080880403494997760
def w84 : Nat := 18446476670119382220
def w85 : Nat := 18446744060824649724
def w86 : Nat := 18446744072277895850
def w87 : Nat := 267390705267504
def w88 : Nat := 18446519550871548876
def w89 : Nat := 264917625139440
def w90 : Nat := 3746770367134249932
def w91 : Nat := 225180840348876
def w92 : Nat := 212140261687536
def w93 : Nat := 18446687778141538440
def w94 : Nat := 14916149568230969088
def w95 : Nat := 13902824189954408688
def w96 : Nat := 1152654100211371212
def w97 : Nat := 18442521881198211888
def w98 : Nat := 18446743854666219468
def w99 : Nat := 281409693220860
def w100 : Nat := 922126094231669964
def w101 : Nat := 15372408703015044164
def w102 : Nat := 18446476673340607692
def w103 : Nat := 18446744069414584320
def w104 : Nat := 13835325445987431216
def w105 : Nat := 4611474908615682730
def w106 : Nat := 18446744070130379434
def w107 : Nat := 4293984240
def w108 : Nat := 18446462598732840960
def w109 : Nat := 211934100111552
def w110 : Nat := 13889313184910721216
def w111 : Nat := 278163556924668
def w112 : Nat := 3689348814455579170
def w113 : Nat := 17523773541662651184
def w114 : Nat := 4080071472
def w115 : Nat := 4294901760
def w116 : Nat := 17307597460963651632
def w117 : Nat := 18446518678120772352
def w118 : Nat := 3472328296227680304
def w119 : Nat := 17510262536618963712
def w120 : Nat := 3472328299714129968
def w121 : Nat := 18446475845473078284
def w122 : Nat := 18446743030019915532
def w123 : Nat := 18446463475778519244
def w124 : Nat := 17294089754454848256
def w125 : Nat := 18446475844664626188
def w126 : Nat := 18446518674681508608
def w127 : Nat := 3674993371882992384
def w128 : Nat := 18446515582257868848
def w129 : Nat := 17294089960613278512
def w130 : Nat := 3688504376926679856
def w131 : Nat := 3435973836
def w132 : Nat := 18446518880843084592
def w133 : Nat := 225179981368524
def w134 : Nat := 18446740760858110120
def w135 : Nat := 18446743853234563720
def w136 : Nat := 264969165730044
def w137 : Nat := 18374742555620291328
def w138 : Nat := 72041088226947324
def w139 : Nat := 18446462599591821312
def w140 : Nat := 1148435428713435120
def w141 : Nat := 17524617978117792290
def w142 : Nat := 18446476671908972680
def w143 : Nat := 4042322160
def w144 : Nat := 4294905036
def w145 : Nat := 14754017507992985040
def w146 : Nat := 14757451540219101180
def w147 : Nat := 18442521880339480560
def w148 : Nat := 18446744070273381168
def w149 : Nat := 18446518884279202608
def w150 : Nat := 1152657617700129450
def w151 : Nat := 3688504380362797872
def w152 : Nat := 18446476670477337668
def w153 : Nat := 2863311530
def w154 : Nat := 4607252719897427952
def w155 : Nat := 6148825557780202564
def w156 : Nat := 13835269164735971328
def w157 : Nat := 4611418614837218508
def w158 : Nat := 267387484042032
def w159 : Nat := 4611682703786376444
def w160 : Nat := 72041084200415484
def w161 : Nat := 6148895926524396612
def w162 : Nat := 4294954188
def w163 : Nat := 11682604823603114800
def w164 : Nat := 12297918511634381754
def w165 : Nat := 18446744069414646576
def w166 : Nat := 3689517697150995660
def w167 : Nat := 18389098659031757772
def w168 : Nat := 3689292520605548544
def w169 : Nat := 14754073788958179312
def w170 : Nat := 17524350579108937728
def w171 : Nat := 922393481715711996
def w172 : Nat := 18446462603027795148
def w173 : Nat := 3746770585886794410
def w174 : Nat := 17577817561837401072
def w175 : Nat := 3732415143318664140
def w176 : Nat := 3742548397101429744
def w177 : Nat := 18446744070285964272
def w178 : Nat := 18229723555195321596
def w179 : Nat := 18432388630850633676
def w180 : Nat := 18445899635894321148
def w181 : Nat := 935637099275357436
def w182 : Nat := 1138302174930669516
def w183 : Nat := 18378344610675883788
def w184 : Nat := 18374966855388368640
def w185 : Nat := 18374966855992357632
def w186 : Nat := 18374966855136771840
def w187 : Nat := 18446727568150229244
def w188 : Nat := 71776170617536524
def w189 : Nat := 18446475848706886668
def w190 : Nat := 18446743030032498444
def w191 : Nat := 18446463475158810636
def w192 : Nat := 18389322300846680610
def w193 : Nat := 3674993375322256128
def w194 : Nat := 1080880407538241280
def w195 : Nat := 18446744070270235392
def w196 : Nat := 18388477864458649392
def w197 : Nat := 3472328299700617008
def w198 : Nat := 14757395255531719884
def w199 : Nat := 67611100311466992
def w200 : Nat := 17577817558616126448
def w201 : Nat := 17577817558600446960
def w202 : Nat := 18446740554699679880
def w203 : Nat := 56281251459888
def w204 : Nat := 14754017507706719424
def w205 : Nat := 18446687791026440330
def w206 : Nat := 18446687984299968680
def w207 : Nat := 71833070344287180
def w208 : Nat := 17361644779673285616
def w209 : Nat := 18374967065573392176
def w210 : Nat := 17361588704580255984
def w211 : Nat := 52982716575792
def w212 : Nat := 17294086662078394416
def w213 : Nat := 18446463474922881228
def w214 : Nat := 18374967065578635120
def w215 : Nat := 17361588703238062320
def w216 : Nat := 18379189035605884680
def w217 : Nat := 17294086662083637360
def w218 : Nat := 18446463479201071240
def w219 : Nat := 17361641477904543792
def w220 : Nat := 18216212550151634124
def w221 : Nat := 1431635012
def w222 : Nat := 922126098311875788
def w223 : Nat := 18442521880606806000
def w224 : Nat := 18446744069681975280
def w225 : Nat := 922126097452895436
def w226 : Nat := 3688504380361814832
def w227 : Nat := 3746714292041220300
def w228 : Nat := 16909585770718358186
def w229 : Nat := 3074316605982386858
def w230 : Nat := 13848780169779658800
def w231 : Nat := 18446519554294100940
def w232 : Nat := 8637116613643809740
def w233 : Nat := 13835325239829000960
def w234 : Nat := 4557374594662468620
def w235 : Nat := 281470681743360
def w236 : Nat := 8643872167705261040
def w237 : Nat := 6148825626499679316
def w238 : Nat := 4294905084
def w239 : Nat := 6772583692683250940
def w240 : Nat := 14757451334060670924
def w241 : Nat := 18446462603027808000
def w242 : Nat := 278159262022908
def w243 : Nat := 18446515585744318512
def w244 : Nat := 14771525306237779968
def w245 : Nat := 18446744070223048752
def w246 : Nat := 14771750698387243008
def w247 : Nat := 18446650250148948650
def w248 : Nat := 6148820867675914240
def w249 : Nat := 17523506154178609152
def w250 : Nat := 18446744073709486080
def w251 : Nat := 8463724059399893040
def w252 : Nat := 17822418285863760640
def w253 : Nat := 4395284745076813872
def w254 : Nat := 72056546082684684
def w255 : Nat := 72043300403540736
def w256 : Nat := 264088949157936
def w257 : Nat := 72043351943148300
def w258 : Nat := 6187102340690804940
def w259 : Nat := 11718634445264188400
def w260 : Nat := 6193857894752256240
def w261 : Nat := 4394454390459350268
def w262 : Nat := 14771539376550644940
def w263 : Nat := 3689306590918413516
def w264 : Nat := 71988101483839692
def w265 : Nat := 263887085632716
def w266 : Nat := 14757170133961801740
def w267 : Nat := 14757170958595522764
def w268 : Nat := 14757183328101338124
def w269 : Nat := 211930866303168
def w270 : Nat := 17578671933911989500
def w271 : Nat := 14356099988914380
def w272 : Nat := 18374742559042843392
def w273 : Nat := 18375811335884898060
def w274 : Nat := 18442296759627559728
def w275 : Nat := 13889366167627297008
def w276 : Nat := 17524614461899665408
def w277 : Nat := 18446744072850558156
def w278 : Nat := 18446466107721057072
def w279 : Nat := 3458817291183992832
def w280 : Nat := 14987712158714760396
def w281 : Nat := 15987159432502824140
def w282 : Nat := 12297651115560405128
def w283 : Nat := 18446476669045702656
def w284 : Nat := 18446744072277854344
def w285 : Nat := 4294946542
def w286 : Nat := 9838333874722621576
def w287 : Nat := 18398892524498714436
def w288 : Nat := 11574515683741986992
def w289 : Nat := 18446744070846219332
def w290 : Nat := 6148914691236496452
def w291 : Nat := 2863270024
def w292 : Nat := 919015730454790128
def w293 : Nat := 6763576287267982540
def w294 : Nat := 12295108391841366000
def w295 : Nat := 14987923264947342540
def w296 : Nat := 4611460825775813424
def w297 : Nat := 13527330841448594362
def w298 : Nat := 14758014507352522752
def w299 : Nat := 14758239693346701312
def w300 : Nat := 8607842546044187440
def w301 : Nat := 17678299799219466240
def w302 : Nat := 228681238761468
def w303 : Nat := 922129598924984316
def w304 : Nat := 4919131752989213764
def w305 : Nat := 14757226415213261628
def w306 : Nat := 4539697694678990592
def w307 : Nat := 14757395255733783564
def w308 : Nat := 18446462599793934336
def w309 : Nat := 13889313181689446592
def w310 : Nat := 17361641477111808240
def w311 : Nat := 13889313181676912832
def w312 : Nat := 17361641477096141040
def w313 : Nat := 17348130476094714048
def w314 : Nat := 14757448241684217084
def w315 : Nat := 18229723550967398652
def w316 : Nat := 18229723550950948092
def w317 : Nat := 4029739056
def w318 : Nat := 4294901964
def w319 : Nat := 57421775465410812
def w320 : Nat := 57421775717204172
def w321 : Nat := 4092654576
def w322 : Nat := 3237003504
def w323 : Nat := 18446687997184870570
def w324 : Nat := 4553208699722678064
def w325 : Nat := 3472555895134682928
def w326 : Nat := 18446740556131335372
def w327 : Nat := 17361588498421825728
def w328 : Nat := 18442465603381939392
def w329 : Nat := 14770906264011328764
def w330 : Nat := 18446687985731620092
def w331 : Nat := 17365810674613076172
def w332 : Nat := 225176545429640
def w333 : Nat := 17361588497074389120
def w334 : Nat := 18446740762205550840
def w335 : Nat := 52984064012400
def w336 : Nat := 71776995245686920
def w337 : Nat := 17294086452698689536
def w338 : Nat := 18442521884620816176
def w339 : Nat := 67555028439711984
def w340 : Nat := 67555028641828092
def w341 : Nat := 14757448035525786828
def w342 : Nat := 14757184152735059148
def w343 : Nat := 18446480189487188650
def w344 : Nat := 4026593280
def w345 : Nat := 17294086451893432320
def w346 : Nat := 18446687728033582272
def w347 : Nat := 18446674585433653452
def w348 : Nat := 67555029497610480
def w349 : Nat := 13889313391069151472
def w350 : Nat := 3472328299448954928
def w351 : Nat := 57421774656946380
def w352 : Nat := 3472328299461488688
def w353 : Nat := 57421774858223820
def w354 : Nat := 18442521884617670640
def w355 : Nat := 67555029244969200
def w356 : Nat := 14974415773995368448
def w357 : Nat := 3526372316402430192
def w358 : Nat := 4391076639198428400
def w359 : Nat := 3526599915309432816
def w360 : Nat := 18446531872260308736
def w361 : Nat := 3472540227093983472
def w362 : Nat := 3746937716240010240
def w363 : Nat := 3746938592413338828
def w364 : Nat := 18446674533894045888
def w365 : Nat := 3689504451471851712
def w366 : Nat := 17361429550272098352
def w367 : Nat := 18446528831423462460
def w368 : Nat := 17581195313098322940
def w369 : Nat := 14714104410975436800
def w370 : Nat := 18446516461917647100
def w371 : Nat := 4543075445939912460
def w372 : Nat := 3746713467407499276
def w373 : Nat := 17564306556793713600
def w374 : Nat := 13835322147452547120
def w375 : Nat := 18374910784321932288
def w376 : Nat := 18446687775278235648
def w377 : Nat := 72001295623376076
def w378 : Nat := 17578605705516269760
def w379 : Nat := 18446532078418738992
def w380 : Nat := 13545345514840177658
def w381 : Nat := 18446519708912923632
def w382 : Nat := 14703971311811493888
def w383 : Nat := 57477846528701388
def w384 : Nat := 4539697900837420848
def w385 : Nat := 13889382454143287232
def w386 : Nat := 3472553472773127420
def w387 : Nat := 18446479971875491788
def w388 : Nat := 18446476879499037948
def w389 : Nat := 17510839780223680512
def w390 : Nat := 6124988953138320640
def w391 : Nat := 281251638476748
def w392 : Nat := 3674993578041422640
def w393 : Nat := 13892743918888218876
def w394 : Nat := 17578393774649966592
def w395 : Nat := 13889326430589865164
def w396 : Nat := 17510263567411114992
def w397 : Nat := 14051445245434970880
def w398 : Nat := 14974187289516638208
def w399 : Nat := 18446729784353354496
def w400 : Nat := 936467247734390784
def w401 : Nat := 17524617760434549504
def w402 : Nat := 18446744069414645808
def w403 : Nat := 13835283235048836300
def w404 : Nat := 17307613953638072112
def w405 : Nat := 14757395259776105724
def w406 : Nat := 17307597461215313712
def w407 : Nat := 18389322083230547712
def w408 : Nat := 17361377392189243584
def w409 : Nat := 1085086087011827724
def w410 : Nat := 13889326379050257600
def w411 : Nat := 17578394599283687616
def w412 : Nat := 14771538551916923916
def w413 : Nat := 18446463479201123532
def w414 : Nat := 18446463479201132796
def w415 : Nat := 17581772350544609484
def w416 : Nat := 868349255382531852
def w417 : Nat := 868082074056920076
def w418 : Nat := 57702146900819916
def w419 : Nat := 18446744070219902976
def w420 : Nat := 14119000270653408240
def w421 : Nat := 14987926779039055920
def w422 : Nat := 18230567989571235840
def w423 : Nat := 3459042467729439948
def w424 : Nat := 212137024733424
def w425 : Nat := 268212117763056
def w426 : Nat := 3459029428208726256
def w427 : Nat := 13522827173100698538
def w428 : Nat := 13902880265047438320
def w429 : Nat := 18446744070223036416
def w430 : Nat := 18388424881742073600
def w431 : Nat := 18446744069414596656
def w432 : Nat := 17361641480329937088
def w433 : Nat := 13889369466162181104
def w434 : Nat := 18446744069464916736
def w435 : Nat := 18432332555757604044
def w436 : Nat := 18446744070270222336
def w437 : Nat := 18446744069414597376
def w438 : Nat := 57646071807790284
def w439 : Nat := 14974412466062085324
def w440 : Nat := 13902612052929675264
def w441 : Nat := 18433176980687932620
def w442 : Nat := 13835322972086268144
def w443 : Nat := 14757170082422194176
def w444 : Nat := 18389269306672402176
def w445 : Nat := 14757395259826621644
def w446 : Nat := 14771581381330809600
def w447 : Nat := 12297847043378559674
def w448 : Nat := 18374914082856816384
def w449 : Nat := 12297791999077681322
def w450 : Nat := 18446687994321567744
def w451 : Nat := 18446691086698020864
def w452 : Nat := 3675205508907725808
def w453 : Nat := 18374967735588290508
def w454 : Nat := 18446744073692839680
def w455 : Nat := 3742759503334011888
def w456 : Nat := 17577606455604818928
def w457 : Nat := 57434965575208140
def w458 : Nat := 13902824190759715056
def w459 : Nat := 3688729501932519408
def w460 : Nat := 6148948909240972404
def w461 : Nat := 12297844835765369016
def w462 : Nat := 17294033679361818624
def w463 : Nat := 1081145317077876720
def w464 : Nat := 17365599568380494028
def w465 : Nat := 3675204478115574528
def w466 : Nat := 1085364194734243068
def w467 : Nat := 52987011529980
def w468 : Nat := 18446740757994811440
def w469 : Nat := 17361442795951242300
def w470 : Nat := 18374966910954569484
def w471 : Nat := 18374953665275425536
def w472 : Nat := 17361640656504680496
def w473 : Nat := 3689293396778877132
def w474 : Nat := 18442309953767096112
def w475 : Nat := 3688729553472126972
def w476 : Nat := 1081092385900908492
def w477 : Nat := 13835321941294116864
def w478 : Nat := 18226349102469283824
def w479 : Nat := 277953103592652
def w480 : Nat := 17294086455114645504
def w481 : Nat := 1152657617735912652
def w482 : Nat := 4380943385415662796
def w483 : Nat := 229687085742687024
def w484 : Nat := 18446654940253236974
def w485 : Nat := 18446744073709489356
def w486 : Nat := 3689348814691381296
def w487 : Nat := 14983704593449406448
def w488 : Nat := 1152903912689233920
def w489 : Nat := 1148699311504162800
def w490 : Nat := 18446726485818470400
def w491 : Nat := 17523466571760
def w492 : Nat := 18446744069414645760
def w493 : Nat := 18442258001842671600
def w494 : Nat := 12297653460612549290
def w495 : Nat := 18446480186623918080
def w496 : Nat := 1152640029898506240
def w497 : Nat := 14987082344710328316
def w498 : Nat := 225125005839552
def w499 : Nat := 18216212549346327756
def w500 : Nat := 9838826464521914506
def w501 : Nat := 1081092334361300928
def w502 : Nat := 1080933386211573552
def w503 : Nat := 57632877668253900
def w504 : Nat := 14757227033688552396
def w505 : Nat := 17361433673440703472
def w506 : Nat := 3472539402460262448
def w507 : Nat := 3472331594762564400
def w508 : Nat := 17361394091022094320
def w509 : Nat := 18446463479201074380
def w510 : Nat := 18446463479201120460
def w511 : Nat := 3233857728
def w512 : Nat := 14757395255545037004
def w513 : Nat := 18429010879589711808
def w514 : Nat := 18446673709260324864
def w515 : Nat := 211106232582144
def w516 : Nat := 14703351238792891404
def w517 : Nat := 18446463427661463744
def w518 : Nat := 18392419407486713856
def w519 : Nat := 54044020174749888
def w520 : Nat := 18446516410378039536
def w521 : Nat := 53807350296816
def w522 : Nat := 13889101254044418048
def w523 : Nat := 18446686903399861248
def w524 : Nat := 17361587673788104704
def w525 : Nat := 4557361348983324672
def w526 : Nat := 17361430374905819376
def w527 : Nat := 18392699782951862016
def w528 : Nat := 3746713415867891712
def w529 : Nat := 18446462603027792064
def w530 : Nat := 3529750067663352060
def w531 : Nat := 18389041707765399552
def w532 : Nat := 17361654726817545468
def w533 : Nat := 14700029562624999168
def w534 : Nat := 3746769490960921344
def w535 : Nat := 3746770586160870144
def w536 : Nat := 18226291996584102912
def w537 : Nat := 54255126407332032
def w538 : Nat := 13889312360277000192
def w539 : Nat := 3746767223218188528
def w540 : Nat := 13889102078678139072
def w541 : Nat := 13907046108447621312
def w542 : Nat := 13835269989369692352
def w543 : Nat := 14699974363705298124
def w544 : Nat := 13889313184898138112
def w545 : Nat := 3746770586126266608
def w546 : Nat := 13889313185967701952
def w547 : Nat := 13889313185971814592
def w548 : Nat := 18229498378649874480
def w549 : Nat := 18446727310452191424
def w550 : Nat := 264707424448704
def w551 : Nat := 18446744073456906480
def w552 : Nat := 18374967941746720764
def w553 : Nat := 18374689782484697856
def w554 : Nat := 17361376773713952816
def w555 : Nat := 71209853409623292
def w556 : Nat := 18229722472863562752
def w557 : Nat := 18432123923426184972
def w558 : Nat := 18229446478265057532
def w559 : Nat := 17348147020308742092
def w560 : Nat := 17361641481122672640
def w561 : Nat := 18229723555178806272
def w562 : Nat := 18446726691976900656
def w563 : Nat := 17307333372014493696
def w564 : Nat := 18446744073444323376
def w565 : Nat := 18446744073709486284
def w566 : Nat := 4340410370284600380
def w567 : Nat := 3675217672255110912
def w568 : Nat := 17578658688232845552
def w569 : Nat := 14973571339666640844
def w570 : Nat := 17364755143450165452
def w571 : Nat := 1081144286285725440
def w572 : Nat := 17578660955975578368
def w573 : Nat := 57685860384829692
def w574 : Nat := 936480493413534732
def w575 : Nat := 17578661999636706048
def w576 : Nat := 868346987639799036
def w577 : Nat := 14757395259823292364
def w578 : Nat := 18446515379585888256
def w579 : Nat := 52776558145536
def w580 : Nat := 14987926779035910144
def w581 : Nat := 3472275313511104512
def w582 : Nat := 808464432
def w583 : Nat := 18446744069417730096
def w584 : Nat := 13511005043687472
def w585 : Nat := 18446674740052476144
def w586 : Nat := 3530540633703776256
def w587 : Nat := 18446744072651587824
def w588 : Nat := 18388477658300219136
def w589 : Nat := 14916202344789114624
def w590 : Nat := 17361429344113668096
def w591 : Nat := 18446743184651321136
def w592 : Nat := 12297794060661983882
def w593 : Nat := 18374966859418107696
def w594 : Nat := 18374966858609643264
def w595 : Nat := 17577605424812667648
def w596 : Nat := 13563781601833008
def w597 : Nat := 3472328090069250048
def w598 : Nat := 14771737443262513392
def w599 : Nat := 3674940595324846848
def w600 : Nat := 3472275519669534768
def w601 : Nat := 3530593616420352048
def w602 : Nat := 3458817497342423088
def w603 : Nat := 3472328296224534528
def w604 : Nat := 14771750701624246512
def w605 : Nat := 3472328295422361648
def w606 : Nat := 3472328295419228208
def w607 : Nat := 3459028397416574976
def w608 : Nat := 18388478689092370416
def w609 : Nat := 14915938461998386944
def w610 : Nat := 13902613083721826544
def w611 : Nat := 18216198479838769152
def w612 : Nat := 14770681912099602672
def w613 : Nat := 67607801776582896
def w614 : Nat := 876173328588
def w615 : Nat := 17293875349687382016
def w616 : Nat := 18442521059999678256
def w617 : Nat := 67766131451019504
def w618 : Nat := 17294100526232829132
def w619 : Nat := 14070312864972
def w620 : Nat := 67779377130163452
def w621 : Nat := 211982405910732
def w622 : Nat := 3526319539844284656
def w623 : Nat := 18429011085748142064
def w624 : Nat := 54044226333180144
def w625 : Nat := 3743336746938728688
def w626 : Nat := 3689557434188427504
def w627 : Nat := 18442521883774602432
def w628 : Nat := 17365863669405892812
def w629 : Nat := 67555026023756016
def w630 : Nat := 17294086456134663372
def w631 : Nat := 14757381188654776320
def w632 : Nat := 3689345297163694080
def w633 : Nat := 18446744073441177600
def w634 : Nat := 1152641060690657520
def w635 : Nat := 1152657617536942320
def w636 : Nat := 17294086456188334080
def w637 : Nat := 225382703877372
def w638 : Nat := 14757170907055915200
def w639 : Nat := 3689292726763978800
def w640 : Nat := 17348077699536568512
def w641 : Nat := 17307386354731069488
def w642 : Nat := 14770959040569474300
def w643 : Nat := 13892479829939060940
def w644 : Nat := 3472329120861401328
def w645 : Nat := 18389322289388977968
def w646 : Nat := 14699976786066853632
def w647 : Nat := 3689348595698578176
def w648 : Nat := 18229723349036891340
def w649 : Nat := 18374755753182379776
def w650 : Nat := 13889365961468866752
def w651 : Nat := 18432335854292488140
def w652 : Nat := 18229670778637176060
def w653 : Nat := 13902823983795978432
def w654 : Nat := 18230567980125650172
def w655 : Nat := 58266196366000332
def w656 : Nat := 3526371491768709168
def w657 : Nat := 18429010931129319372
def w658 : Nat := 54044071714357452
def w659 : Nat := 18216212756310064380
def w660 : Nat := 922112900092133580
def w661 : Nat := 3472328296240263408
def w662 : Nat := 18389322302273683248
def w663 : Nat := 14699973487582301952
def w664 : Nat := 13889313184913866992
def w665 : Nat := 18229723555192175820
def w666 : Nat := 57421771637001420
def w667 : Nat := 13889313185716039872
def w668 : Nat := 18229723554390002940
def w669 : Nat := 13889313185719173312
def w670 : Nat := 18229723554386869500
def w671 : Nat := 18446744072648442048
def w672 : Nat := 14757395258765525184

def s0_T : Nat := 9114861777597660798
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1],[0],[1,0],[0,1],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,4,14,1,5,3,2,17,12,13,8,11]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w6,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w7,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 4 [8448]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 3 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 12 [205163978892336]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 4611193429701836798
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13],[0,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192]
def s1_QM : List Nat := [1,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 7 13 3 8 78536544841 549755813887 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [53216]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 3097397906265352956
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,4,5,6,7,9,11,13],[0,1,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,16,32,64,128,512,2048,8192]
def s2_QM : List Nat := [1,2,256,1024,4096,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [36832]) s2_cfg (LevelN_nil true s2_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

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
def s3_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 12298392341016521388
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s4_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 9870352142957185274
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s5_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_3 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 12320910682756000508
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
def s6_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s6_QM : List Nat := [1,2,256,1024,4096,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_3 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 768633085547428792
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (281470681808895,4,[0,2,3,1],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_8 : SliceProp true s7_R s7_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_9 : SliceProp true s7_R s7_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_10 : SliceProp true s7_R s7_T (16557098929935,3,[0,3,1],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_11 : SliceProp true s7_R s7_T (1095216660735,3,[0,2,1],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(2459565876494606882,5,[2,3,4],false),(1085102592571150095,4,[0,3,1,4],false),(17361641481138401520,4,[4,3,1,0],true),(71777214294589695,4,[0,2,1,4],false),(18374966859414961920,4,[4,2,1,0],true),(281470681808895,4,[0,2,3,1],false),(217020518514230019,3,[0,3,4],false),(14355442858917939,3,[0,2,4],false),(16557098929935,3,[0,3,1],false),(1095216660735,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_11
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(0,[(1,0,3),(0,1,3)]),(1,[(3,1,3)]),(2,[(0,0,2),(1,0,2)]),(0,[(1,0,3),(2,1,3)]),(2,[(2,1,2),(3,3,0)]),(0,[(1,1,3),(1,4,0)]),(2,[(3,0,2),(1,3,1)]),(0,[(1,0,3),(2,4,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(1,1,2),(0,1,2)]),(1,[(1,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(0,[(2,1,3),(1,4,2)]),(0,[(3,2,3)]),(1,[(3,2,3)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[2]],[3,4,5,7,8,9,11,12,13,15,17,19,21,23,25,27],[0,1,2,6,10,14,16,18,20,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,32,128,256,512,2048,4096,8192,32768,131072,524288,2097152,8388608,33554432,134217728]
def s7_QM : List Nat := [1,2,4,64,1024,16384,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 30 30 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[3,1,10,8,0,7,4,2,6,11,5,33,32,30,31,36],[15,35,43,34,21,38,39,12,9,42,45,23,37,24,26,41],[14,16,18,13,17,19,22,27,49,46,47,48,20,25,54,28],[29,56,44]]
def s7_d_3 : List (List Nat) := [[w9,w10,w8,w11],[w12,w3,w2,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w9,w13,w2,w8,w11],[w14,w9,w2,w8,w11],[w15,w3,w2,w8,w11],[w3,w13,w8,w11,w16],[w3,w10,w8,w11],[w14,w17,w3,w8,w11],[w18,w2,w8,w19,w11],[w3,w2,w20,w19,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 9 [8975875004654010907]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 8 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w9,w2,w8,w19,w11],[w3,w2,w8,w21,w19,w11],[w3,w13,w2,w8,w11],[w14,w3,w2,w8,w11],[w3,w2,w8,w19,w11,w16],[w22,w3,w2,w8,w19,w11],[w3,w4,w23,w21,w19],[w15,w3,w4,w2,w8,w19],[w3,w2,w24,w8,w19],[w3,w4,w2,w25,w19],[w3,w4,w10,w8,w19],[w3,w26,w2,w8,w19],[w3,w4,w2,w27,w19],[w3,w4,w28,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 8) (nx := s7_x_4) (decHints s7_P 101 [2965474921455727079,6752362363041305013,12746125220575394188,12939786464856710845,12416758093675018694,7089235373983514747,3605134992445874608,383797008425760946,1408]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 14 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w3,w2,w8,w19,w11],[w3,w4,w23,w2,w8,w19],[w3,w4,w2,w8,w21,w19],[w29,w3,w4,w2,w8,w19],[w3,w4,w13,w2,w8,w19],[w3,w4,w2,w8,w19,w30],[w14,w3,w4,w2,w8,w19],[w31,w3,w4,w2,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 14) (nx := s7_x_5) (decHints s7_P 239 [1970645559873289447,11091343072446188322,2107700116366136828,436289693633483540,7618437041540957442,14100983056832247963,6350082693996526080,1009091170644550086,11592320657689739782,120193200248858656,11565490499222700801,2469734434338769248,9685569755441930593,13267042665008218336,3508923961016426507,6737751474208377091,8865448937936488524,25484653743352456]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 8 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[w3,w4,w2,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 8) (nx := s7_x_6) (decHints s7_P 19 [12804772646688267748,15546073746610107584,455]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 13834706206192484350
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,15],[0,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,32768]
def s8_QM : List Nat := [1,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 3 14 2 4 89478485 268435455 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [53216]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 646839366466537722
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,8,16,32,64,128,2048]
def s9_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_3 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 3327647950551526958
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32]
def s10_QM : List Nat := [1,16,64,128]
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

def s11_T : Nat := 9992005124549688248
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_6 : SliceProp true s11_R s11_T (281470681808895,4,[0,2,3,1],false) := mkSlice (w := 0) s11_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_7 : SliceProp true s11_R s11_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_8 : SliceProp true s11_R s11_T (17294086455919964160,3,[4,1,0],true) := mkSlice (w := 12) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_9 : SliceProp true s11_R s11_T (16557098929935,3,[0,3,1],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_10 : SliceProp true s11_R s11_T (1095216660735,3,[0,2,1],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(1085102592571150095,4,[0,3,1,4],false),(17361641481138401520,4,[4,3,1,0],true),(71777214294589695,4,[0,2,1,4],false),(18374966859414961920,4,[4,2,1,0],true),(281470681808895,4,[0,2,3,1],false),(217020518514230019,3,[0,3,4],false),(17294086455919964160,3,[4,1,0],true),(16557098929935,3,[0,3,1],false),(1095216660735,3,[0,2,1],false)]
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
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(1,1,2)]),(1,[(1,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)]),(1,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,2,3)]),(1,[(3,2,3)]),(1,[(3,1,3),(1,4,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[2]],[3,4,5,7,8,9,11,12,13,15,17,19,21,23,25,27,31],[0,1,2,6,10,14,16,18,20,22,24,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,16,32,128,256,512,2048,4096,8192,32768,131072,524288,2097152,8388608,33554432,134217728,2147483648]
def s11_QM : List Nat := [1,2,4,64,1024,16384,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 20 20 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[2,7,1,3,0,5,8,6,9,4,10,12,18,20,11,21],[15,16,22,30,24,32,26,19,13,14,17,29,23,25,33,31]]
def s11_d_5 : List (List Nat) := [[w3,w4,w23,w21,w19],[w15,w3,w4,w2,w8,w19],[w3,w4,w2,w25,w19],[w3,w4,w10,w8,w19],[w3,w26,w2,w8,w19],[w3,w4,w2,w27,w19],[w3,w4,w28,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 60 [253151763573703008,1159119455432742408,8135019841046733081,5766596883565487491,7]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
theorem s11_n_5 : 7 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[w3,w4,w23,w2,w8,w19],[w3,w4,w2,w8,w21,w19],[w29,w3,w4,w2,w8,w19],[w3,w4,w13,w2,w8,w19],[w3,w4,w2,w8,w19,w30],[w14,w3,w4,w2,w8,w19],[w31,w3,w4,w2,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 7) (nx := s11_x_5) (decHints s11_P 211 [16145845572615685696,10810328142656331824,13045578144547058491,1022365013123998496,15799757014308487226,99202887680270354,16951695647216504341,364236376844017956,3761776174657741577,505362083405847400,1327229342198239459,218627993647570976,4924420153696911723,12920865081995776763,1992146403307750714,127243863]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
theorem s11_n_6 : 7 = s11_d_6.length := rfl
def s11_d_7 : List (List Nat) := [[w3,w4,w2,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 7) (nx := s11_x_6) (decHints s11_P 16 [899395198662880740,13522986467003767580]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 10376293518107738106
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,29,31),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1229782938247303441,5,[2,3,4],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(1229782938247303441,5,[2,3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(1,[(0,1,2)]),(2,[(0,0,1)]),(0,[(0,1,3)]),(0,[(0,1,3),(1,1,3)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(2,2,3),(3,4,1)]),(0,[(2,1,3),(3,4,2)]),(0,[(2,1,2),(3,4,3)]),(0,[(0,1,2),(1,1,2)]),(1,[(0,1,2),(1,1,2)]),(2,[(0,0,1),(1,0,1)]),(0,[(1,1,2)]),(1,[(1,1,2)]),(2,[(1,0,1)]),(0,[(3,2,3),(3,4,1)]),(0,[(1,1,3)]),(0,[(3,1,2),(1,4,3)]),(0,[(2,2,3),(1,4,1)]),(0,[(2,1,3),(1,4,2)]),(0,[(2,1,2),(1,4,3)]),(1,[(2,1,3),(1,4,0)]),(0,[(2,1,3),(1,4,0)]),(2,[(2,0,2)]),(1,[(2,1,3)]),(2,[(2,0,2),(1,3,1)]),(1,[(2,1,3),(1,4,2)]),(1,[(2,2,3),(1,4,1)]),(0,[(3,1,3),(3,4,2)]),(1,[(2,1,2),(1,4,3)]),(2,[(2,0,2),(3,3,1)]),(1,[(2,1,3),(3,4,2)]),(1,[(3,2,3),(3,4,1)]),(2,[(3,1,2),(3,3,0)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[],[3],[2],[3,2],[2,3],[2,3,2]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,31],[0,2,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,2147483648]
def s12_QM : List Nat := [1,4,268435456,536870912,1073741824]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 38 38 31 27 5 32 (ofL [37191016277640225,37191016277640225,1057]) (ofL [1152921504606846975,1152921504606846975,32767]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,1,27,38,43,19,5,13,14,47,50,23,24,25,26],[36,3,4,16,17,40,39,41,11,51,33,28,75,42,44,123],[124,48,55,58,52,63,46,77,82,45,7,96,15,127,165,159],[22,57,95,54,176,37,53,61,62,8,138,9,93,18,72,147],[71,90,73,10,12,128,129,130,189,108,166,21,56,171,200,29],[30,31,89,32,174,91,201,34,35,121,148,59,100,205,60,115],[117,120,173,170,6,106,160,20,161,187,49]]
def s12_d_3 : List (List Nat) := [[w3,w4,w32,w33],[w3,w4,w34,w19],[w35,w4,w2,w36],[w3,w4,w23,w37],[w3,w4,w38,w39],[w40,w4,w23,w19],[w41,w4,w42,w8],[w41,w4,w43,w19],[w3,w4,w28,w44]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 9 = s12_d_3.length := rfl
def s12_d_4_0 : List (List Nat) := [[w41,w4,w13,w8,w19],[w3,w4,w23,w2,w44],[w3,w4,w32,w2,w39],[w45,w4,w2,w8,w19],[w46,w4,w2,w8,w19],[w47,w3,w4,w2,w39],[w48,w3,w4,w2,w8],[w48,w3,w4,w2,w36],[w48,w3,w4,w2,w39],[w3,w4,w23,w19,w33],[w15,w3,w4,w23,w19],[w49,w3,w4,w2,w19],[w14,w3,w4,w23,w39],[w41,w4,w23,w8,w19],[w3,w4,w23,w50,w19],[w3,w4,w28,w19,w39],[w3,w4,w28,w21,w19],[w40,w4,w2,w8,w19],[w51,w4,w2,w8,w19],[w41,w4,w2,w25,w19],[w41,w4,w2,w52,w19],[w14,w53,w4,w2,w8],[w14,w54,w4,w2,w8],[w14,w3,w4,w55,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_0 : LevelN true s12_T 4 s12_d_4_0 := levelStep_fast (nl := 9) (nx := s12_x_3) (decHints s12_P 12 [1106677431957893572,14442741]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_1 : List (List Nat) := [[w14,w3,w4,w2,w27],[w3,w4,w28,w25,w19],[w14,w3,w4,w42,w8],[w14,w3,w4,w43,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4_1 : LevelN true s12_T 4 s12_d_4_1 := levelStep_fast (nl := 9) (nx := s12_x_3) (decHints s12_P 5 [12914011356188]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4 : List (List Nat) := (s12_d_4_0 ++ s12_d_4_1)
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := (LevelN_append s12_l_4_0 s12_l_4_1)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 28 = s12_d_4.length := rfl
def s12_d_5_0 : List (List Nat) := [[w14,w3,w4,w13,w8,w19],[w3,w4,w32,w2,w8,w19],[w3,w4,w2,w8,w56,w19],[w57,w3,w4,w2,w8,w19],[w47,w3,w4,w2,w8,w19],[w3,w4,w23,w2,w21,w19],[w3,w4,w23,w21,w19],[w3,w4,w23,w2,w19,w39],[w14,w3,w4,w23,w8,w19],[w14,w3,w4,w2,w8,w30],[w14,w3,w4,w2,w8,w39],[w3,w4,w58,w2,w8,w19],[w3,w4,w2,w8,w19,w33],[w15,w3,w4,w2,w8,w19],[w59,w3,w4,w2,w8,w19],[w14,w41,w4,w2,w8,w19],[w41,w4,w2,w8,w19],[w14,w3,w4,w2,w25,w19],[w3,w4,w2,w50,w8,w19],[w3,w4,w2,w8,w60],[w14,w3,w4,w2,w52,w19],[w3,w4,w28,w2,w8,w19],[w3,w4,w28,w8,w19],[w14,w31,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_0 : LevelN true s12_T 5 s12_d_5_0 := levelStep_fast (nl := 28) (nx := s12_x_4) (decHints s12_P 151 [2353989919572773892,12691474546179449291,2098000818572988669,3268699614095120536,1112030717920589514,793195449348505790,6701945329581432864,12766327264402959387,4272573867155604659,2252397858811231051,15975606761847650003,3135058530761990645,9077897831670033403,2288383636973680927,10167821060248026557,7329145958088160925,17437038492992253019,839727]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_1 : List (List Nat) := [[w14,w61,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5_1 : LevelN true s12_T 5 s12_d_5_1 := levelStep_fast (nl := 28) (nx := s12_x_4) (decHints s12_P 4 [15200680079663]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5 : List (List Nat) := (s12_d_5_0 ++ s12_d_5_1)
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := (LevelN_append s12_l_5_0 s12_l_5_1)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 25 = s12_d_5.length := rfl
def s12_d_6 : List (List Nat) := [[w3,w4,w23,w2,w8,w19],[w3,w4,w2,w8,w21,w19],[w14,w3,w4,w2,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 25) (nx := s12_x_5) (decHints s12_P 117 [145997751454366571,8893337590735513522,14646545671763389868,14402470667646620975,1085947063296909003,2315003082338580658,3527375204835177115,15505720842423170063,16046525329097830654,16288395134361648402,14569000533352513584,16411955638610479565,11876831972654067906,55143444445]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
theorem s12_n_6 : 3 = s12_d_6.length := rfl
def s12_d_7 : List (List Nat) := [[w3,w4,w2,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 3) (nx := s12_x_6) (decHints s12_P 27 [2513046940192612832,12334457351874814688,16697707400060]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 1076078767495905264
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,25,26,27],[0,1,2,3,16,20,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728]
def s13_QM : List Nat := [1,2,4,8,65536,1048576,16777216,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_6 : List (List Nat) := [[w3,w4,w2,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [131040]) s13_cfg (LevelN_nil true s13_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 772942080207620794
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,128,512,2048]
def s14_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 38438419709857674
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (281470681808895,4,[0,1,3,2],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s15_B s10_B s10_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[4,3,2,1],true),(14757395258967641292,4,[0,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(281470681808895,4,[0,1,3,2],false),(868082074056920076,3,[0,3,4],false)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,3,7,8,9,10,11,15,19,23],[0,2,4,5,6,12,13,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,8,128,256,512,1024,2048,32768,524288,8388608]
def s15_QM : List Nat := [1,4,16,32,64,4096,8192,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 5 5 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,1,0,3,7,9,6,8,10,5,11,12,13,4,16,19],[14,15,17,18,20,21,25,22,23,24]]
def s15_d_3 : List (List Nat) := [[w0,w3,w8,w62],[w0,w2,w63,w19],[w64,w0,w8,w30],[w65,w3,w8,w19],[w3,w4,w66,w30],[w67,w8,w19,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 6 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w3,w4,w68,w8,w19],[w0,w3,w68,w8,w19],[w69,w0,w3,w8,w19],[w7,w0,w2,w8,w19],[w70,w0,w2,w8,w19],[w64,w0,w2,w8,w19],[w0,w3,w8,w19,w30],[w14,w0,w3,w8,w19],[w71,w3,w8,w19,w30],[w3,w4,w2,w63,w19],[w3,w4,w2,w66,w19],[w64,w3,w4,w8,w30],[w3,w4,w72,w8,w19],[w3,w4,w2,w8,w73],[w74,w3,w4,w8,w30],[w75,w4,w2,w8,w19],[w3,w76,w2,w8,w19],[w3,w77,w2,w8,w19],[w3,w77,w8,w19,w30],[w78,w3,w8,w19,w30],[w79,w3,w4,w8,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 6) (nx := s15_x_3) (decHints s15_P 10 [568368329833]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 21 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w3,w4,w2,w8,w19],[w0,w3,w2,w8,w19],[w71,w3,w2,w8,w19],[w7,w3,w4,w2,w8,w19],[w80,w3,w4,w2,w8,w19],[w70,w3,w4,w2,w8,w19],[w64,w3,w4,w2,w8,w19],[w3,w81,w4,w2,w8,w19],[w82,w3,w4,w2,w8,w19],[w74,w3,w4,w2,w8,w19],[w3,w4,w2,w8,w21,w19],[w83,w3,w4,w2,w8,w19],[w3,w4,w2,w8,w19,w30],[w3,w4,w8,w19,w30],[w14,w3,w4,w8,w19],[w3,w4,w2,w8,w19,w39],[w79,w3,w4,w2,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 21) (nx := s15_x_4) (decHints s15_P 55 [839962180548956425,13288815555430256929,13452704143865743283,16995260304233046044,3292696733944755]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 17 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w3,w4,w2,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 17) (nx := s15_x_5) (decHints s15_P 44 [2533315640369091177,12768016177077882922,5406773320190701589,61578035]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 9870477487282780922
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,17,25),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s16_B s5_B s5_L (by decide +kernel)
def s16_Z : List SliceD := [(18374966859414961920,4,[0,1,2,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,2,8,10,16,18,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,134217728,2147483648]
def s16_QM : List Nat := [1,4,256,1024,65536,262144,16777216,33554432,67108864,268435456,536870912,1073741824]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w3,w4,w2,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 17216979835749859312
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,16,20,24,28])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s17_QM : List Nat := [1,2,4,8,65536,1048576,16777216,268435456]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 255 24 8 256 (ofL [72340172838076673,4521260802379792,72340172838076673,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w3,w4,w2,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 17216961144052182768
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,8,12,16,20,24,28])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s18_QM : List Nat := [1,2,4,8,256,4096,65536,1048576,16777216,268435456]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w3,w4,w2,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 17213583384201326306
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s19_QM : List Nat := [1,4,8,16,256,4096]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def stop_T : Nat := 18446532951012948920
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,1,17),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294967295,8,[0,4,2,3,1],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,8,[5,4,2,3,1],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,8,[4,5,1,2,3],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,7,[0,5,2,3,1],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,7,[1,3,0,4,5],true) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,7,[1,2,0,4,5],true) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446744069414584320,6,[4,1,2,3],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (12297829379609722880,6,[4,1,2,3],false) := mkSlice (w := 33) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148914689804861440,6,[4,1,2,3],false) := mkSlice (w := 32) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (2863311530,6,[4,1,2,3],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (93823560602965,6,[5,2,3,1],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (65535,6,[0,2,3,1],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (43690,5,[1,2,3],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (281470681743360,5,[1,2,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (93823560581120,5,[1,2,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (187647121162240,5,[1,2,3],false) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14757395258967641292,5,[5,4,0,2,3],false) := mkSlice (w := 2) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3689348814741910323,5,[0,5,2,3,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (71777214294589695,5,[0,5,2,1,4],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1085102592571150095,5,[0,5,3,1,4],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (14355442858917939,4,[2,4,0,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (4278255360,4,[1,2,4,0],true) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (16711935,4,[0,2,1,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (1095216660735,4,[2,1,0,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (4042322160,4,[1,3,4,0],true) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (252645135,4,[0,3,1,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,0,4,5],true) := mkSlice (w := 12) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (14699973487531969536,4,[5,4,0,2],false) := mkSlice (w := 10) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (13889313184910721216,4,[5,4,0,3],false) := mkSlice (w := 6) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (217020518514230019,4,[3,4,0,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (6124988953138320640,4,[1,2,4,5],true) := mkSlice (w := 8) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (23925738098196565,4,[5,2,1,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (16557098929935,4,[3,1,0,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (1229782938247303441,4,[5,2,3,4],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (5787213827046133840,4,[1,3,4,5],true) := mkSlice (w := 4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (361700864190383365,4,[5,3,1,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (255,3,[0,2,1],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (3855,3,[0,3,1],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (50529027,3,[0,3,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (365072220245,3,[5,2,1],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (5519032976645,3,[5,3,1],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (5764695485306654720,3,[1,4,5],true) := mkSlice (w := 12) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (4785147619639313,3,[5,2,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (72340172838076673,3,[5,3,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
def stop_Z : List SliceD := [(4294967295,8,[0,4,2,3,1],false),(6148914691236517205,8,[5,4,2,3,1],false),(12297829382473034410,8,[4,5,1,2,3],false),(281470681808895,7,[0,5,2,3,1],false),(17361641481138401520,7,[1,3,0,4,5],true),(18374966859414961920,7,[1,2,0,4,5],true),(18446744069414584320,6,[4,1,2,3],false),(12297829379609722880,6,[4,1,2,3],false),(6148914689804861440,6,[4,1,2,3],false),(2863311530,6,[4,1,2,3],false),(93823560602965,6,[5,2,3,1],false),(65535,6,[0,2,3,1],false),(43690,5,[1,2,3],false),(281470681743360,5,[1,2,3],false),(93823560581120,5,[1,2,3],false),(187647121162240,5,[1,2,3],false),(14757395258967641292,5,[5,4,0,2,3],false),(3689348814741910323,5,[0,5,2,3,4],false),(71777214294589695,5,[0,5,2,1,4],false),(1085102592571150095,5,[0,5,3,1,4],false),(14355442858917939,4,[2,4,0,5],false),(4278255360,4,[1,2,4,0],true),(16711935,4,[0,2,1,4],false),(1095216660735,4,[2,1,0,5],false),(4042322160,4,[1,3,4,0],true),(252645135,4,[0,3,1,4],false),(17294086455919964160,4,[1,0,4,5],true),(858993459,4,[0,2,3,4],false),(14699973487531969536,4,[5,4,0,2],false),(13889313184910721216,4,[5,4,0,3],false),(217020518514230019,4,[3,4,0,5],false),(6124988953138320640,4,[1,2,4,5],true),(23925738098196565,4,[5,2,1,4],false),(16557098929935,4,[3,1,0,5],false),(1229782938247303441,4,[5,2,3,4],false),(5787213827046133840,4,[1,3,4,5],true),(361700864190383365,4,[5,3,1,4],false),(255,3,[0,2,1],false),(3855,3,[0,3,1],false),(3342387,3,[0,2,4],false),(50529027,3,[0,3,4],false),(365072220245,3,[5,2,1],false),(5519032976645,3,[5,3,1],false),(5764695485306654720,3,[1,4,5],true),(4785147619639313,3,[5,2,4],false),(72340172838076673,3,[5,3,4],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(45,[]),(4,[(1,2,4)]),(0,[(0,2,4)]),(2,[(0,2,3)]),(0,[(2,2,4),(1,5,3)]),(2,[(3,2,3),(1,5,4)]),(5,[(1,2,4)]),(5,[(1,2,4),(0,0,1)]),(2,[(0,2,4),(0,5,3)]),(6,[(0,1,2)]),(0,[(2,2,4)]),(2,[(3,2,3)]),(2,[(3,2,3),(0,2,3)]),(6,[(0,2,3),(0,4,1)]),(2,[(0,3,4),(0,5,2)]),(9,[(0,2,3),(0,4,1)]),(0,[(1,2,3)]),(1,[(1,2,3)]),(2,[(1,3,4)]),(2,[(3,3,4),(1,5,3)]),(2,[(2,3,4),(1,5,4)]),(6,[(1,2,3)]),(7,[(1,2,3)]),(8,[(1,2,3)]),(9,[(1,2,3)]),(11,[(1,1,2)]),(12,[(1,1,2)]),(13,[(1,1,2)]),(14,[(1,1,2)]),(5,[(2,1,4)]),(0,[(2,2,4),(3,5,3)]),(2,[(0,2,4),(3,5,3)]),(6,[(0,1,2),(3,4,3)]),(13,[(0,0,1)]),(0,[(0,2,4),(1,5,1)]),(4,[(2,0,4),(1,2,4)]),(0,[(1,2,4)]),(2,[(1,2,3)]),(2,[(1,2,3),(0,2,3)]),(0,[(1,1,4)]),(6,[(0,1,2),(1,1,2)]),(11,[(3,1,3)]),(0,[(0,2,4),(1,1,4)]),(2,[(0,2,3),(1,0,2)]),(12,[(0,0,1),(1,0,1)]),(12,[(0,0,2),(1,0,2)]),(13,[(0,0,1),(1,0,1)]),(4,[(1,2,4),(0,0,1)]),(2,[(1,3,4),(0,2,3)]),(1,[(0,2,4)]),(2,[(2,2,3),(3,5,2)]),(0,[(2,3,4),(3,5,2)]),(0,[(2,2,3)]),(2,[(2,3,4)]),(2,[(2,3,4),(0,2,3)]),(0,[(3,2,3)]),(2,[(3,1,3),(3,3,4)]),(2,[(3,1,3),(3,3,4),(0,2,4)]),(5,[(2,1,4),(1,2,4)]),(2,[(0,2,4)]),(1,[(0,3,4)]),(0,[(2,3,4)]),(13,[(0,0,2)]),(5,[(2,3,4),(1,2,4)]),(2,[(1,2,3),(1,2,4)]),(6,[(1,1,3)]),(6,[(1,1,2)]),(6,[(3,1,2)]),(13,[(1,0,1)]),(5,[(2,0,4),(2,0,1),(1,2,4)]),(0,[(1,3,4)]),(2,[(3,1,2),(1,2,4),(0,3,4)]),(13,[(0,1,2),(1,0,2)]),(5,[(2,0,4),(1,2,4)]),(5,[(2,0,1),(1,2,4)]),(2,[(1,2,4),(0,3,4)]),(13,[(0,1,2),(1,0,1)]),(2,[(0,3,4)]),(6,[(0,2,3)]),(2,[(1,2,4),(0,5,3)]),(6,[(1,1,3),(0,4,2)]),(13,[(1,0,2)]),(4,[(2,3,4),(1,2,4)]),(13,[(2,0,1),(1,3,2)]),(0,[(3,2,4),(1,5,3)]),(2,[(2,2,3),(1,5,4)]),(2,[(2,2,4),(3,5,3)]),(2,[(2,2,3),(3,5,4)]),(6,[(2,1,2),(3,4,3)]),(0,[(3,3,4),(3,5,2)]),(1,[(3,3,4),(3,5,2)]),(6,[(2,1,3),(3,4,2)]),(0,[(3,2,4),(3,5,3)]),(13,[(2,0,1),(3,3,2)]),(7,[(2,1,2),(3,4,3)]),(13,[(2,0,2),(3,3,1)]),(13,[(2,0,2)]),(0,[(3,3,4),(1,5,1)]),(2,[(2,2,4),(1,5,0)]),(11,[(3,2,3)]),(2,[(2,2,3),(1,5,0)]),(6,[(2,1,2),(1,4,0)]),(13,[(2,0,1)]),(2,[(2,2,4)]),(2,[(3,2,4)]),(2,[(3,2,4),(2,2,4)]),(0,[(3,3,4)]),(0,[(2,3,4),(1,5,2)]),(2,[(3,2,4),(1,5,3)]),(4,[(1,2,4),(2,0,1)]),(12,[(3,0,2)]),(13,[(3,0,2)]),(14,[(3,0,2)]),(1,[(3,3,4)]),(2,[(2,0,1),(2,2,4)]),(7,[(2,1,3)]),(10,[(3,2,3)]),(12,[(2,0,2)]),(14,[(2,0,2)]),(15,[(2,0,2)]),(0,[(1,1,4),(0,5,0)]),(2,[(3,1,2),(3,3,4),(2,2,4)]),(13,[(2,0,2),(3,1,2)]),(2,[(3,3,4),(2,2,4)]),(2,[(3,2,4),(0,5,3)]),(6,[(3,1,3),(1,4,2)]),(2,[(3,2,4),(3,5,3)]),(6,[(3,1,3),(3,4,2)]),(6,[(3,1,2),(1,4,3)]),(13,[(3,0,1),(1,3,2)]),(4,[(2,0,1)]),(2,[(3,2,3),(3,5,4)]),(13,[(3,0,2),(3,3,1)]),(5,[(0,0,1)]),(12,[(3,0,1),(3,3,2)]),(13,[(3,0,1)]),(1,[(2,2,3)]),(6,[(2,2,3)]),(7,[(2,2,3)]),(13,[(2,1,2)]),(14,[(2,1,2)]),(15,[(2,1,2)]),(0,[(2,2,4),(1,1,4)]),(2,[(3,2,3),(1,0,2)]),(2,[(0,3,4),(3,5,2)]),(6,[(0,2,3),(3,4,1)]),(2,[(3,2,3),(0,3,4)]),(0,[(0,2,3)]),(1,[(0,2,3)]),(6,[(3,1,2),(0,2,3)]),(2,[(3,1,3),(3,2,4),(0,3,4)]),(2,[(3,2,4),(2,3,4)]),(13,[(0,1,2)]),(13,[(0,1,2),(1,3,0)]),(13,[(0,1,2),(3,3,0)]),(12,[(0,1,2),(3,3,0)]),(14,[(0,1,2),(3,3,0)]),(15,[(0,1,2),(3,3,0)]),(2,[(0,3,4),(1,0,2)]),(12,[(0,1,2)]),(14,[(0,1,2)]),(15,[(0,1,2)]),(0,[(1,2,3),(2,5,4)]),(1,[(1,2,3),(2,5,4)]),(2,[(1,3,4),(2,5,2)]),(13,[(0,1,2),(1,1,2)]),(0,[(0,2,3),(1,2,3)]),(0,[(1,2,3),(1,1,4)]),(2,[(2,3,4),(1,5,2)]),(6,[(2,2,3),(1,4,1)]),(13,[(3,1,2),(3,3,0)]),(13,[(2,1,2),(1,3,0)]),(13,[(3,1,2)]),(2,[(1,2,3),(1,5,0)]),(0,[(1,1,4),(2,5,2)]),(2,[(1,0,2),(2,5,3)]),(12,[(2,0,1)]),(14,[(2,0,1)]),(2,[(3,2,3),(2,5,0)]),(12,[(3,0,1)]),(14,[(3,0,1)]),(15,[(3,0,1)]),(3,[(3,3,4),(1,5,2)]),(12,[(2,0,2),(1,3,1)]),(7,[(3,2,3),(1,4,2)]),(8,[(3,2,3),(1,4,2)]),(9,[(2,2,3),(1,4,3)]),(2,[(0,3,4),(1,5,2)]),(2,[(0,3,4),(1,3,4)]),(4,[(2,3,4)]),(5,[(2,3,4)]),(12,[(1,1,2),(1,3,0)]),(13,[(1,1,2),(1,3,0)]),(14,[(1,1,2),(1,3,0)]),(14,[(1,0,2),(1,3,1)]),(14,[(1,0,1),(1,3,2)]),(15,[(1,0,2),(1,3,1)]),(15,[(1,0,1),(1,3,2)]),(2,[(1,3,4),(0,5,2)]),(2,[(3,3,4),(3,5,2)]),(13,[(2,1,2),(1,0,2)]),(4,[(2,1,4),(1,2,4)]),(4,[(2,2,4)]),(1,[(2,2,4),(1,5,3)]),(5,[(2,2,4)]),(5,[(2,2,4),(0,0,1)]),(9,[(0,1,2)]),(12,[(0,0,1)]),(4,[(2,2,4),(0,0,1)]),(9,[(1,1,2)]),(9,[(2,1,2),(1,4,3)]),(9,[(2,1,3),(3,4,2)]),(9,[(3,1,2),(1,4,3)]),(9,[(3,1,3),(3,4,2)]),(12,[(3,0,2),(3,3,1)]),(1,[(2,2,4)]),(9,[(0,2,3),(1,2,3)]),(9,[(2,2,3)]),(9,[(2,2,3),(1,4,1)]),(9,[(3,2,3),(3,4,1)]),(4,[(2,1,3)]),(9,[(2,2,3),(1,4,0)]),(12,[(1,0,1)]),(12,[(3,0,1),(1,3,2)]),(12,[(2,0,1),(1,3,2)]),(12,[(2,0,2),(3,3,1)]),(4,[(2,0,4)]),(5,[(2,0,3)]),(5,[(2,0,3),(0,0,1)]),(4,[(2,0,3)]),(7,[(0,1,2)]),(4,[(0,0,1)]),(15,[(0,1,2),(0,3,0)]),(5,[(2,1,3)]),(2,[(0,2,3),(3,5,4)]),(7,[(0,1,2),(3,4,3)]),(12,[(0,0,2)]),(14,[(0,0,1)]),(0,[(0,3,4)]),(14,[(1,0,1),(0,0,1)]),(1,[(3,3,4),(1,5,1)]),(2,[(2,2,4),(0,2,3)]),(5,[(2,0,1)]),(15,[(0,0,1)]),(15,[(0,0,1),(2,1,2)]),(7,[(0,1,3)]),(7,[(3,0,2),(0,1,3)]),(4,[(0,1,3)]),(14,[(0,0,2),(1,0,2)]),(4,[(2,0,3),(0,0,1)]),(0,[(3,2,4)]),(5,[(0,1,3)]),(14,[(0,0,2)]),(5,[(1,3,4)]),(1,[(1,2,4)]),(3,[(1,3,4)]),(7,[(1,1,3)]),(7,[(1,1,2)]),(14,[(1,0,1)]),(2,[(3,2,3),(1,2,4)]),(5,[(0,0,3)]),(4,[(1,0,4)]),(5,[(1,0,4)]),(4,[(2,0,4),(1,5,3)]),(4,[(2,0,4),(3,5,3)]),(5,[(2,0,4),(2,0,1)]),(14,[(0,1,2),(1,0,2)]),(5,[(2,0,4)]),(14,[(0,1,2),(1,0,1)]),(4,[(2,1,3),(3,5,0)]),(1,[(3,1,2),(1,3,4)]),(14,[(1,0,2)]),(4,[(1,3,4)]),(1,[(3,2,4),(1,5,3)]),(10,[(3,1,3),(1,4,2)]),(14,[(2,0,1),(1,3,2)]),(7,[(2,1,3),(3,4,2)]),(2,[(3,2,3),(1,5,0)]),(1,[(2,2,4),(3,5,0)]),(14,[(2,0,1),(3,3,2)]),(14,[(2,0,2),(3,3,1)]),(12,[(2,0,1),(3,3,2)]),(0,[(3,2,4),(1,5,1)]),(1,[(3,2,4),(1,5,1)]),(5,[(2,1,3),(1,5,4)]),(14,[(2,0,2),(3,1,2)]),(5,[(2,0,4),(3,5,3)]),(5,[(2,1,3),(3,5,0)]),(7,[(3,1,3),(1,4,2)]),(7,[(3,1,3),(3,4,2)]),(9,[(3,1,3),(1,4,2)]),(4,[(0,0,3),(2,0,1)]),(5,[(2,0,1),(0,0,3)]),(7,[(3,1,2),(1,4,3)]),(14,[(3,0,1),(1,3,2)]),(1,[(2,2,4),(3,5,3)]),(5,[(0,0,1),(2,0,4)]),(4,[(0,0,1),(2,0,4)]),(1,[(2,3,4),(3,5,2)]),(14,[(3,0,2),(3,3,1)]),(14,[(3,0,1),(3,3,2)]),(4,[(0,0,4)]),(4,[(0,0,3)]),(5,[(2,0,4),(1,5,3)]),(14,[(3,1,2)]),(1,[(0,2,3),(1,2,3)]),(14,[(0,1,2),(1,3,0)]),(14,[(0,1,2),(1,1,2)]),(12,[(1,1,2),(0,1,2)]),(7,[(2,2,3),(1,4,1)]),(12,[(3,1,2),(3,3,0)]),(14,[(3,1,2),(3,3,0)]),(2,[(2,3,4),(1,5,0)]),(14,[(2,1,2),(1,3,0)]),(2,[(3,0,3),(3,3,4)]),(0,[(1,1,4),(1,5,3)]),(14,[(2,0,2),(1,3,1)]),(0,[(3,3,4),(1,5,2)]),(12,[(2,1,2),(1,0,2)]),(14,[(2,1,2),(1,0,2)]),(2,[(3,0,3),(3,5,4)]),(4,[(2,1,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[],[2]],[3,4,7,8,11,12,17,23,27,29,34,38,42,48,62,63],[0,1,2,6,10,15,16,18,20,24,28,31,32,33,46,47])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,16,128,256,2048,4096,131072,8388608,134217728,536870912,17179869184,274877906944,4398046511104,281474976710656,4611686018427387904,9223372036854775808]
def stop_QM : List Nat := [1,2,4,64,1024,32768,65536,262144,1048576,16777216,268435456,2147483648,4294967296,8589934592,70368744177664,140737488355328]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 367 367 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[16,20,28,19,17,4,25,3,30,29,5,23,10,27,26,22],[7,11,38,39,18,33,40,21,0,37,14,12,24,6,1,2],[36,34,32,42,41,31,45,8,43,13,141,46,144,9,178,51],[44,70,163,205,272,282,175,278,78,247,142,128,267,201,81,86],[225,66,113,252,55,274,249,131,58,180,48,160,54,50,67,47],[59,271,140,287,61,80,222,303,276,108,75,96,73,123,143,35],[185,118,49,224,275,210,192,112,171,182,162,269,197,89,129,63],[103,199,111,82,122,53,177,136,184,593,161,74,320,352,378,202],[183,56,139,204,134,302,298,234,646,151,367,147,259,156,240,349],[300,312,235,189,587,305,233,157,97,370,132,344,265,334,207,71],[381,190,284,135,215,356,373,374,380,596,621,728,193,368,369,174],[440,705,211,306,148,98,94,383,372,375,377,379,133,392,405,72],[172,221,325,679,130,62,386,389,382,173,393,423,437,52,91,110],[546,595,65,101,343,15,260,1581,371,376,390,501,403,425,427,428],[439,443,391,85,551,579,321,686,704,88,307,385,388,394,399,410],[416,424,426,429,438,441,442,444,458,468,119,127,545,553,296,597],[601,602,715,718,292,181,209,285,384,400,117]]
def stop_d_2 : List (List Nat) := [[w84,w85,w86],[w87,w84,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [1599]) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 2 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w2,w88,w11,w86],[w89,w90,w11,w86],[w91,w90,w2,w86],[w92,w8,w93,w11],[w89,w94,w93,w11],[w91,w95,w8,w93],[w96,w97,w19,w86],[w21,w84,w86],[w2,w84,w98,w86],[w99,w100,w19,w86],[w101,w21,w102,w103],[w3,w104,w102,w103],[w3,w84,w85,w103],[w87,w3,w84,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 2) (nx := stop_x_2) (decHints stop_P 9 [18397032912104456015,702729652505613]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 14 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w105,w4,w21,w19,w106],[w107,w105,w4,w21,w19],[w90,w2,w108,w11,w86],[w109,w8,w11,w16,w86],[w89,w81,w11,w98,w86],[w91,w110,w8,w16,w86],[w111,w110,w8,w11,w86],[w109,w2,w8,w93,w11],[w89,w110,w8,w93,w11],[w89,w81,w8,w93,w11],[w91,w110,w2,w8,w93],[w112,w113,w19,w103,w86],[w114,w4,w113,w19,w86],[w115,w4,w113,w19,w86],[w115,w4,w116,w117,w86],[w118,w119,w19,w93,w103],[w120,w4,w119,w19,w86],[w4,w2,w121,w122,w86],[w4,w2,w123,w98,w86],[w92,w8,w11,w86],[w89,w94,w11,w86],[w91,w95,w8,w11,w86],[w95,w8,w108,w93,w11],[w118,w124,w19,w93,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 20 [17685415776375602447,5827557922162335011,15707218382310852602,9154690355159085279,13]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w118,w8,w125,w11,w86],[w22,w2,w126,w11,w86],[w89,w22,w127,w11,w86],[w91,w22,w127,w2,w86],[w2,w8,w128,w93,w11],[w89,w118,w8,w93,w11],[w89,w127,w8,w93,w11],[w91,w118,w2,w8,w93],[w4,w129,w19,w103,w86],[w96,w130,w19,w103,w86],[w131,w96,w21,w19,w86],[w130,w23,w19,w93,w103],[w15,w4,w23,w93,w103],[w2,w8,w132,w11,w86],[w89,w130,w8,w11,w86],[w133,w2,w8,w11,w134],[w89,w4,w8,w11,w134],[w91,w4,w2,w8,w134],[w89,w4,w8,w11,w135],[w133,w2,w20,w11,w86],[w89,w4,w20,w11,w86],[w136,w4,w8,w11,w86],[w91,w4,w2,w20,w86],[w22,w2,w137,w11,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 21 [17473891740090414447,4591699507736858423,70008904031647478,4110135311]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w138,w4,w8,w11,w86],[w2,w8,w84,w86],[w100,w21,w139,w86],[w140,w4,w21,w139,w86],[w131,w141,w21,w19,w86],[w131,w15,w100,w19,w86],[w115,w4,w2,w8,w142],[w143,w4,w8,w142,w102],[w144,w4,w2,w8,w142],[w100,w145,w19,w103,w86],[w100,w146,w19,w103,w86],[w100,w4,w147,w19,w86],[w4,w113,w19,w148,w86],[w115,w4,w23,w149,w86],[w150,w130,w112,w19,w103],[w151,w4,w23,w19,w86],[w131,w146,w23,w19,w86],[w144,w4,w2,w8,w152],[w153,w100,w146,w19,w103],[w153,w4,w113,w19,w148],[w154,w4,w21,w19,w106],[w101,w2,w8,w102,w103],[w155,w156,w21,w102,w103],[w157,w3,w21,w102,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 29 [16999900015746146527,18356249299143605391,17202747732000500579,8060576823180748529,227624876022]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w158,w3,w156,w102,w103],[w144,w3,w156,w21,w102],[w157,w3,w104,w19,w103],[w157,w159,w3,w8,w103],[w160,w161,w110,w8,w103],[w162,w160,w3,w110,w8],[w3,w2,w88,w11,w103],[w89,w90,w3,w11,w103],[w91,w90,w3,w2,w103],[w163,w3,w4,w19,w103],[w164,w4,w113,w19,w103],[w3,w4,w113,w19,w165],[w155,w95,w8,w102,w103],[w144,w3,w95,w8,w102],[w96,w3,w97,w19,w103],[w161,w4,w23,w37,w103],[w162,w3,w4,w23,w37],[w166,w3,w2,w167,w103],[w157,w3,w113,w19,w103],[w100,w3,w104,w19,w103],[w168,w3,w113,w102,w103],[w100,w3,w169,w102,w103],[w3,w21,w84,w103],[w3,w2,w84,w98,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 20 [17545786650757755727,14339092781604229046,9217720370735344619,2302]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w99,w100,w3,w19,w103],[w3,w146,w23,w102,w103],[w130,w155,w23,w102,w103],[w130,w3,w23,w102,w148],[w144,w130,w3,w23,w102],[w158,w3,w4,w170,w103],[w155,w4,w113,w19,w103],[w144,w3,w4,w113,w19],[w171,w3,w4,w102,w103],[w100,w3,w146,w102,w103],[w155,w4,w113,w102,w103],[w144,w3,w4,w113,w102],[w100,w3,w146,w170,w103],[w3,w146,w23,w172,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 2 [3473055]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ (stop_d_4_3 ++ stop_d_4_4)))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 (LevelN_append stop_l_4_3 stop_l_4_4)))
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 110 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w173,w4,w174,w19,w103,w86],[w105,w4,w2,w8,w19,w106],[w105,w4,w21,w19,w103],[w143,w105,w4,w8,w19],[w105,w4,w21,w19,w103,w86],[w175,w2,w19,w11,w103,w86],[w115,w175,w4,w2,w19,w86],[w176,w2,w19,w11,w103,w86],[w15,w110,w8,w11,w103,w86],[w14,w110,w8,w93,w11,w103],[w90,w2,w19,w11,w103,w86],[w110,w8,w108,w11,w16,w86],[w110,w2,w8,w108,w93,w11],[w176,w4,w2,w19,w177,w86],[w115,w176,w4,w2,w19,w86],[w110,w4,w8,w147,w19,w86],[w2,w178,w8,w179,w139,w86],[w4,w2,w8,w180,w139,w86],[w131,w181,w8,w19,w86],[w143,w182,w4,w19,w86],[w115,w181,w4,w8,w19,w86],[w4,w2,w183,w19,w93,w103],[w4,w2,w183,w139,w86],[w4,w116,w184,w19,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 78 [18032214374458550847,13744626216227262371,5415566134067771572,15056860029999115083,8981297233902845771,17545986682895674155,18266351727832850405,2161305363823083446,13742943976321679214,16108011433181168360,1081137382892810864,70843798346855088,139]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w4,w113,w19,w103,w86],[w4,w116,w19,w117,w103,w86],[w118,w119,w19,w11,w103,w86],[w118,w112,w119,w19,w103,w86],[w115,w118,w4,w119,w19,w86],[w4,w116,w8,w19,w93,w103],[w4,w116,w185,w19,w86],[w4,w116,w8,w139,w86],[w4,w116,w186,w19,w86],[w4,w2,w8,w73,w93,w103],[w131,w2,w8,w73,w187,w86],[w131,w188,w2,w8,w189,w86],[w143,w4,w8,w73,w187,w86],[w143,w4,w8,w189,w190,w86],[w143,w188,w4,w8,w189,w86],[w4,w2,w8,w191,w73,w86],[w4,w174,w192,w19,w103,w86],[w82,w112,w174,w19,w103,w86],[w115,w82,w4,w174,w19,w86],[w115,w82,w4,w2,w117,w86],[w82,w127,w2,w19,w93,w103],[w82,w193,w4,w2,w19,w86],[w4,w2,w8,w123,w86],[w115,w82,w4,w2,w44,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 76 [8037527824225996427,12109612322041743549,14407454140492779307,18222091574957666091,8210832546489376625,13236328583607036715,1152073281918199730,3116767683185590964,17685590602207185707,12818013913662606877,16108174287490432974,13310141905778753249,7]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w82,w194,w4,w2,w19,w86],[w29,w4,w174,w19,w195,w86],[w4,w2,w196,w19,w93,w103],[w4,w2,w196,w139,w86],[w197,w4,w94,w2,w19,w86],[w95,w4,w8,w19,w93,w103],[w95,w8,w108,w11,w86],[w95,w8,w19,w93,w11,w103],[w95,w4,w8,w139,w86],[w95,w198,w8,w19,w86],[w115,w29,w4,w2,w117,w86],[w199,w4,w2,w19,w103,w86],[w176,w4,w2,w19,w195,w86],[w118,w124,w19,w11,w103,w86],[w22,w127,w2,w108,w11,w86],[w22,w127,w2,w19,w93,w103],[w118,w2,w8,w108,w93,w11],[w4,w2,w174,w8,w139,w86],[w143,w100,w127,w19,w86],[w197,w4,w23,w19,w86],[w29,w193,w4,w2,w19,w86],[w4,w2,w200,w8,w19,w86],[w4,w2,w201,w8,w19,w86],[w4,w2,w8,w19,w202,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 65 [12819417963533991803,12967687949179217848,17433077434403253227,10354900007637425949,16086554077282939900,791423521769699968,16091112922058125967,2160744719097656305,12745956323326287807,17765401674768364724,1900917818076173]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w96,w4,w21,w19,w103,w86],[w130,w23,w19,w11,w103,w86],[w15,w4,w23,w11,w103,w86],[w203,w4,w23,w19,w103,w86],[w4,w23,w21,w19,w93,w103],[w204,w2,w8,w19,w93,w103],[w130,w2,w8,w108,w11,w86],[w130,w2,w8,w19,w93,w103],[w15,w4,w2,w8,w93,w103],[w4,w2,w8,w19,w205,w103],[w4,w2,w8,w19,w206,w103],[w14,w4,w124,w11,w103,w86],[w207,w4,w2,w19,w103,w86],[w133,w2,w8,w11,w16,w86],[w89,w4,w8,w11,w16,w86],[w89,w4,w8,w11,w98,w86],[w91,w4,w2,w8,w16,w86],[w111,w4,w2,w8,w11,w86],[w4,w2,w8,w108,w11,w134],[w22,w4,w208,w19,w103,w86],[w4,w2,w209,w19,w93,w103],[w4,w210,w8,w19,w93,w103],[w211,w4,w124,w19,w103,w86],[w4,w2,w20,w108,w11,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 63 [14944053597374837695,11745021217819323647,3398280366547268015,10036586224817216250,17478997834315199375,18050673103418273608,6848964710743636965,2157443650843375550,902441753986984838,8006023038308433279,8083389112090435067,13813653309379613151,16120949278174088691,68067129858]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w4,w2,w20,w19,w93,w103],[w4,w212,w8,w19,w93,w103],[w4,w2,w8,w213,w11,w86],[w133,w22,w2,w8,w11,w86],[w89,w22,w4,w8,w11,w86],[w89,w17,w4,w8,w11,w86],[w91,w22,w4,w2,w8,w86],[w4,w2,w214,w19,w93,w103],[w4,w215,w8,w19,w93,w103],[w4,w2,w216,w19,w93,w103],[w4,w217,w8,w19,w93,w103],[w4,w2,w8,w218,w93,w103],[w100,w219,w8,w19,w86],[w2,w220,w8,w139,w86],[w100,w2,w8,w139,w86],[w4,w23,w21,w139,w86],[w130,w4,w2,w8,w139,w86],[w131,w2,w8,w102,w86],[w131,w100,w21,w19,w86],[w4,w23,w97,w19,w86],[w115,w4,w2,w8,w102,w86],[w4,w2,w8,w19,w142,w103],[w112,w2,w8,w102,w103,w86],[w143,w4,w8,w102,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 141 [12642157342849101839,2157982608611062448,17950784940199305193,17487969726237449147,3310622572169379085,2234061664384368560,16334808925075173879,6628932388287067745,17199706435005131563,17201058885846918897,16972812564964489392,16979398453130026766,3137737818147459051,3164741271200410491,12858022189702286300,15887602301586159806,16079836334593617547,12819696927822967969,17922689943463983292,17744010963496938402,7203014872101771805,4551990422249634603,26833722870]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w144,w4,w2,w8,w102,w86],[w4,w2,w8,w142,w102,w103],[w221,w4,w2,w8,w102,w103],[w4,w141,w21,w19,w103,w86],[w100,w112,w21,w19,w103,w86],[w15,w100,w4,w19,w103,w86],[w115,w100,w4,w21,w19,w86],[w222,w4,w2,w8,w19,w86],[w4,w23,w223,w19,w86],[w130,w4,w113,w19,w103,w86],[w4,w23,w19,w149,w103,w86],[w130,w4,w23,w19,w148,w86],[w130,w112,w23,w19,w103,w86],[w150,w130,w4,w19,w103,w86],[w115,w130,w4,w23,w19,w86],[w140,w4,w23,w19,w224,w86],[w4,w146,w23,w19,w103,w86],[w4,w23,w147,w19,w86],[w225,w2,w8,w19,w86],[w115,w4,w2,w8,w149,w86],[w151,w4,w2,w8,w19,w86],[w130,w198,w2,w8,w19,w86],[w226,w4,w2,w8,w19,w86],[w153,w175,w2,w19,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 55 [17587365141697044267,7418450992036200201,8010485847531713359,5464827601518992886,13623189829845994475,13821814780442917628,13736506130795832312,18420249326508824312,3453032754197818320,13312255528960963258,8]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w153,w176,w2,w19,w11,w103],[w153,w15,w110,w8,w11,w103],[w153,w90,w2,w19,w11,w103],[w153,w4,w113,w19,w103],[w153,w4,w116,w19,w117,w103],[w153,w118,w119,w19,w11,w103],[w153,w29,w4,w174,w19,w195],[w153,w199,w4,w2,w19,w103],[w153,w176,w4,w2,w19,w195],[w153,w118,w124,w19,w11,w103],[w153,w130,w23,w19,w11,w103],[w153,w15,w4,w23,w11,w103],[w153,w203,w4,w23,w19,w103],[w153,w14,w4,w124,w11,w103],[w153,w207,w4,w2,w19,w103],[w153,w211,w4,w124,w19,w103],[w4,w2,w8,w152,w102,w103],[w153,w144,w4,w2,w8,w102],[w153,w15,w100,w4,w19,w103],[w153,w130,w4,w113,w19,w103],[w153,w4,w23,w19,w149,w103],[w153,w130,w4,w23,w19,w148],[w153,w4,w146,w23,w19,w103],[w155,w110,w2,w8,w102,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 16 [15919059801129868523,12816975287739867100,2157982745134570993,27]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w227,w3,w2,w8,w102,w103],[w144,w3,w110,w2,w8,w102],[w154,w4,w228,w21,w19,w103],[w156,w4,w21,w19,w106],[w229,w154,w4,w21,w19,w103],[w155,w156,w2,w8,w102,w103],[w157,w3,w2,w8,w102,w103],[w3,w156,w21,w102,w103],[w144,w3,w156,w2,w8,w102],[w155,w4,w2,w8,w102,w103],[w144,w3,w4,w2,w8,w102],[w14,w161,w156,w8,w11,w103],[w14,w157,w3,w8,w11,w103],[w157,w3,w21,w19,w103],[w14,w157,w3,w8,w103],[w15,w3,w156,w11,w103],[w162,w14,w3,w156,w8,w11],[w105,w3,w4,w21,w19,w103],[w3,w156,w4,w19,w149,w103],[w3,w230,w4,w19,w231,w103],[w232,w3,w4,w2,w19,w103],[w161,w110,w2,w8,w73,w103],[w227,w3,w2,w8,w189,w103],[w162,w3,w110,w2,w8,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 95 [13741522460640758552,1089567144451306676,11478301007782334717,14101223492630081921,13768544112621517257,18356306724119060153,12805160767417843543,13986420863011625408,13741057648092954297,13740685922297183920,1018023242027282622,2864546921812451323,2]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w14,w161,w110,w8,w189,w103],[w14,w22,w161,w110,w8,w103],[w161,w110,w10,w8,w11,w103],[w14,w3,w233,w11,w103],[w227,w3,w2,w52,w11,w103],[w14,w17,w227,w3,w8,w103],[w14,w22,w234,w3,w8,w103],[w162,w14,w3,w110,w8,w189],[w160,w3,w110,w8,w11,w103],[w162,w14,w22,w3,w110,w8],[w90,w3,w2,w108,w11,w103],[w235,w90,w3,w2,w11,w103],[w109,w3,w8,w11,w16,w103],[w89,w3,w81,w11,w98,w103],[w91,w3,w110,w8,w16,w103],[w111,w3,w110,w8,w11,w103],[w162,w3,w110,w10,w8,w11],[w162,w14,w17,w3,w81,w8],[w236,w3,w4,w2,w19,w103],[w181,w3,w4,w19,w117,w103],[w181,w237,w4,w8,w19,w103],[w238,w181,w3,w4,w8,w19],[w239,w3,w4,w8,w19,w103],[w181,w3,w240,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 48 [13371381568487003823,12613187866847133374,4034576415159471094,18096272522361090527,1007354342269927203,18352696083811983269,18266358149380264477,17375414814213394989,1274409340917]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w181,w3,w4,w19,w241,w103],[w242,w3,w240,w23,w19,w103],[w118,w3,w119,w19,w102,w103],[w155,w4,w116,w8,w102,w103],[w118,w3,w119,w102,w103],[w144,w3,w4,w116,w8,w102],[w3,w4,w116,w113,w19,w195],[w3,w4,w113,w19,w243,w103],[w3,w4,w244,w113,w19,w103],[w3,w4,w113,w19,w245],[w3,w4,w246,w113,w19],[w158,w3,w4,w116,w19,w103],[w3,w4,w113,w19,w247,w103],[w248,w3,w4,w113,w19,w103],[w3,w4,w113,w19,w103,w86],[w3,w4,w249,w113,w19,w103],[w158,w3,w4,w113,w19,w103],[w114,w3,w4,w113,w19,w103],[w3,w4,w113,w19,w103,w250],[w115,w3,w4,w113,w19,w103],[w3,w230,w4,w19,w117,w103],[w3,w4,w246,w116,w19,w117],[w3,w4,w116,w117,w247,w103],[w248,w3,w4,w116,w117,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 28 [13309176191545737531,17446312470409581080,17920599031098907677,36531976]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w3,w4,w116,w117,w103,w250],[w115,w3,w4,w116,w117,w103],[w251,w3,w4,w119,w19,w103],[w118,w3,w4,w252,w19,w103],[w253,w3,w4,w119,w19,w103],[w120,w3,w4,w119,w19,w103],[w254,w3,w4,w2,w189,w103],[w255,w3,w4,w2,w189,w103],[w256,w3,w4,w43,w73,w103],[w257,w3,w4,w2,w19,w103],[w257,w3,w4,w2,w189,w103],[w258,w3,w4,w174,w19,w103],[w82,w259,w3,w4,w19,w103],[w3,w4,w174,w192,w19,w103],[w258,w3,w4,w2,w117,w103],[w3,w4,w2,w121,w122,w103],[w258,w3,w4,w2,w44,w103],[w3,w95,w8,w102,w103],[w166,w3,w95,w8,w103],[w92,w3,w8,w11,w103],[w89,w3,w94,w11,w103],[w91,w3,w95,w8,w11,w103],[w260,w3,w4,w2,w117,w103],[w74,w176,w3,w2,w19,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 39 [17348393289487988079,16950456056252664861,17997723178345150478,18354914372723927829,4255331827827272632,2157486676255959964,1009786118037]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w261,w3,w8,w19,w245],[w118,w3,w8,w125,w11,w103],[w22,w3,w2,w126,w11,w103],[w89,w22,w127,w3,w11,w103],[w91,w22,w127,w3,w2,w103],[w3,w262,w2,w8,w102,w103],[w118,w155,w2,w8,w102,w103],[w144,w118,w3,w2,w8,w102],[w118,w155,w23,w8,w102,w103],[w144,w118,w3,w23,w8,w102],[w261,w3,w8,w19,w102,w103],[w261,w3,w8,w102,w103],[w263,w3,w2,w8,w102,w103],[w161,w4,w2,w8,w102,w103],[w14,w96,w161,w4,w8,w103],[w264,w161,w4,w2,w8,w103],[w22,w161,w4,w2,w52,w103],[w160,w161,w4,w2,w8,w103],[w162,w3,w4,w2,w8,w102],[w265,w3,w4,w2,w8,w11],[w162,w14,w96,w3,w4,w8],[w3,w4,w129,w19,w103],[w96,w130,w3,w19,w103],[w131,w96,w3,w21,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 43 [18136412393438144130,17941973539016923933,3310483135191298527,12616856010811849507,4261458320858811894,16131028490031931662,107876496833]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w15,w96,w3,w4,w19,w103],[w3,w4,w23,w37,w11,w103],[w140,w161,w4,w23,w19,w103],[w162,w140,w3,w4,w23,w19],[w15,w3,w266,w23,w11,w103],[w3,w2,w8,w132,w11,w103],[w89,w130,w3,w8,w11,w103],[w49,w3,w267,w2,w11,w103],[w12,w3,w267,w2,w11,w103],[w14,w3,w268,w124,w11,w103],[w162,w264,w3,w4,w2,w8],[w162,w22,w3,w4,w2,w52],[w162,w160,w3,w4,w2,w8],[w133,w3,w2,w20,w11,w103],[w89,w3,w4,w20,w11,w103],[w136,w3,w4,w8,w11,w103],[w91,w3,w4,w2,w20,w103],[w22,w3,w2,w137,w11,w103],[w138,w3,w4,w8,w11,w103],[w269,w166,w3,w270,w8,w103],[w271,w166,w3,w2,w272,w103],[w74,w166,w3,w2,w273,w103],[w166,w3,w2,w8,w274,w103],[w74,w130,w3,w113,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 33 [13969928282757144050,17405085577962970918,4545527025166499640,16090813848717172208,16130519444989279377,2161606734434401937,1783952714807566230,20959]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w74,w130,w3,w23,w19,w148],[w74,w3,w146,w23,w19,w103],[w3,w275,w8,w102,w103],[w15,w3,w4,w276,w103],[w100,w157,w3,w21,w19,w103],[w100,w168,w3,w21,w102,w103],[w100,w168,w3,w113,w19,w103],[w100,w3,w169,w19,w103],[w15,w100,w3,w19,w103,w277],[w3,w2,w8,w84,w103],[w100,w3,w21,w139,w103],[w131,w15,w100,w3,w19,w103],[w3,w4,w23,w19,w278,w103],[w130,w3,w23,w19,w102,w103],[w15,w3,w4,w23,w102,w103],[w158,w3,w4,w23,w19,w103],[w279,w155,w2,w8,w102,w103],[w155,w4,w23,w21,w102,w103],[w3,w280,w2,w8,w102,w103],[w144,w279,w3,w2,w8,w102],[w130,w3,w23,w102,w103],[w158,w3,w4,w23,w102,w103],[w144,w3,w4,w23,w21,w102],[w100,w130,w3,w23,w19,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 102 [16082000985709874923,16112751088823433665,2159970663247248321,850087405337558972,7788632972549352427,15861099006315052843,13969932035162300177,1286936513134799646,13744618421585907356,16072216900959908016,17559729362557408417,15122834597464718365,16074387426579848689,15123048219978281681,2159670889276815537,17689957864024694589,12699313429757213]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w171,w3,w4,w23,w19,w103],[w100,w3,w146,w23,w19,w103],[w3,w4,w170,w21,w102,w103],[w3,w4,w113,w19,w102,w103],[w100,w155,w4,w21,w19,w103],[w15,w100,w3,w4,w102,w103],[w158,w100,w3,w4,w19,w103],[w144,w100,w3,w4,w21,w19],[w100,w155,w4,w21,w102,w103],[w3,w4,w113,w102,w103],[w158,w100,w3,w4,w102,w103],[w144,w100,w3,w4,w21,w102],[w3,w281,w2,w8,w102,w103],[w282,w4,w2,w8,w19,w283],[w4,w2,w8,w102,w103,w284],[w282,w4,w2,w8,w283,w102],[w144,w282,w4,w2,w8,w102],[w285,w3,w4,w2,w8,w102],[w155,w281,w2,w8,w102,w103],[w155,w286,w2,w8,w102,w103],[w155,w4,w2,w287,w102,w103],[w155,w288,w4,w8,w102,w103],[w4,w2,w8,w102,w103,w289],[w155,w4,w2,w8,w283,w102]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 46 [15123048979653251551,17785242192021937941,832354456348613917,15122834621607177202,1781377963680128025,13309176537524597051,10168556014445338104,7830948267317523887,72310204]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w144,w155,w4,w2,w8,w102],[w112,w3,w2,w8,w102,w103],[w290,w4,w2,w8,w102,w103],[w291,w144,w4,w2,w8,w102],[w221,w144,w4,w2,w8,w102],[w3,w4,w113,w170,w19,w103],[w292,w100,w3,w4,w19,w103],[w15,w100,w3,w4,w170,w103],[w3,w4,w113,w170,w103],[w292,w100,w3,w4,w170,w103],[w293,w3,w4,w21,w19,w103],[w100,w294,w3,w4,w19,w103],[w3,w4,w141,w21,w19,w103],[w100,w3,w4,w19,w149,w103],[w100,w171,w3,w4,w19,w103],[w15,w100,w3,w146,w19,w103],[w100,w3,w146,w19,w103],[w15,w100,w3,w266,w19,w103],[w100,w3,w4,w147,w19,w103],[w14,w100,w3,w240,w19,w103],[w15,w3,w295,w23,w103],[w296,w3,w4,w23,w19,w103],[w3,w297,w4,w113,w19,w103],[w3,w4,w23,w113,w19,w148]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 40 [13779618414251174936,4290676714368843566,873130781603266239,2869319882657357724,12663310681745862079,2484845842739699186,992144363]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w3,w4,w113,w19,w149,w103],[w3,w4,w298,w113,w19,w103],[w3,w4,w113,w19,w103,w148],[w3,w4,w113,w19,w148],[w3,w4,w299,w113,w19],[w3,w4,w299,w23,w19,w149],[w3,w4,w23,w149,w247,w103],[w248,w3,w4,w23,w149,w103],[w3,w4,w23,w149,w103,w250],[w115,w3,w4,w23,w149,w103],[w300,w3,w4,w23,w19,w103],[w130,w3,w4,w301,w19,w103],[w150,w130,w3,w4,w19,w103],[w151,w3,w4,w23,w19,w103],[w302,w3,w4,w23,w19,w103],[w15,w303,w3,w4,w19,w103],[w304,w3,w146,w23,w19,w103],[w131,w3,w146,w23,w19,w103],[w15,w3,w4,w129,w19,w103],[w3,w305,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 110) (nx := stop_x_4) (decHints stop_P 15 [17477215796243705659,11664077819087633226,52372291001854]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3)) ++ ((stop_d_5_4 ++ stop_d_5_5) ++ (stop_d_5_6 ++ stop_d_5_7))) ++ (((stop_d_5_8 ++ stop_d_5_9) ++ (stop_d_5_10 ++ stop_d_5_11)) ++ ((stop_d_5_12 ++ stop_d_5_13) ++ (stop_d_5_14 ++ (stop_d_5_15 ++ stop_d_5_16)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3)) (LevelN_append (LevelN_append stop_l_5_4 stop_l_5_5) (LevelN_append stop_l_5_6 stop_l_5_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_8 stop_l_5_9) (LevelN_append stop_l_5_10 stop_l_5_11)) (LevelN_append (LevelN_append stop_l_5_12 stop_l_5_13) (LevelN_append stop_l_5_14 (LevelN_append stop_l_5_15 stop_l_5_16)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 404 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w110,w4,w196,w19,w103,w86],[w105,w4,w2,w8,w19,w103],[w156,w4,w21,w19,w103,w86],[w143,w156,w4,w8,w19,w86],[w143,w306,w4,w2,w8,w19,w86],[w143,w306,w4,w8,w19,w86],[w110,w307,w2,w8,w19,w86],[w110,w4,w219,w8,w19,w86],[w110,w4,w2,w8,w308,w86],[w175,w4,w2,w19,w103,w86],[w110,w178,w8,w19,w11,w103,w86],[w131,w110,w178,w8,w19,w86],[w115,w110,w4,w178,w8,w19,w86],[w110,w4,w2,w8,w19,w93,w103],[w110,w8,w21,w19,w11,w103,w86],[w14,w110,w8,w11,w103,w86],[w110,w8,w19,w11,w16,w103,w86],[w110,w2,w8,w19,w93,w11,w103],[w110,w4,w2,w8,w139,w86],[w176,w4,w2,w19,w103,w86],[w15,w110,w4,w8,w19,w103,w86],[w115,w110,w4,w8,w21,w19,w86],[w143,w83,w81,w4,w19,w86],[w309,w4,w2,w8,w19,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 319 [12899399010596382902,6658490865436813239,1025738747183852095,13020679155983199051,5435480488481344354,16081874795934037579,3023244336305583619,16972812693270376011,11478351551925013483,16954825484625048754,12877115932024732747,13717912727337219252,5463135447880217778,12818577923741789387,15280138167868765362,14790066693458307915,7357863394753143490,13141819722237226027,2011816767536194231,7111499561178347131,6998426379673631502,16338354846074370939,279060636929014705,7156465595762727864,10012267999390655158,4466359974819236747,279201040063794320,8870995171137677306,13747154366168296206,15545818699121217223,13619975492565068285,17068041309284939003,8867072944677707423,1957793822862445355,12877958133291166763,8868134019296049074,10068877738536656654,13530235996787732363,13726948651719964015,16481961960211732728,7353802840708791986,13672285027496094699,136112110350769]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w110,w4,w310,w8,w19,w86],[w311,w4,w2,w8,w19,w86],[w110,w198,w2,w8,w19,w86],[w110,w4,w312,w8,w19,w86],[w131,w2,w178,w8,w179,w19,w86],[w131,w118,w2,w8,w179,w19,w86],[w4,w2,w178,w8,w19,w93,w103],[w4,w219,w2,w8,w179,w19,w86],[w4,w2,w178,w8,w139,w86],[w131,w23,w2,w179,w19,w86],[w181,w4,w8,w19,w103,w86],[w4,w23,w178,w19,w39,w103,w86],[w143,w4,w23,w179,w19,w86],[w115,w4,w23,w2,w179,w19,w86],[w143,w4,w313,w8,w19,w86],[w314,w2,w8,w179,w19,w103,w86],[w4,w2,w315,w8,w19,w86],[w4,w2,w316,w8,w19,w86],[w4,w312,w2,w8,w179,w19,w86],[w4,w2,w183,w19,w11,w103,w86],[w131,w4,w2,w183,w19,w86],[w131,w2,w183,w19,w86],[w115,w4,w2,w183,w19,w86],[w29,w4,w119,w19,w103,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 330 [6998423073213040822,15801806619746101174,3133145434484242139,12876549032030968811,14036513303328516024,8891814263004064610,13598814550496149371,8140459447164910776,13153760293249870860,13531048483384439480,10028157079761172239,14982196110401408907,13482576003230251965,13310124201575656492,13311722100159198392,12809487345565908472,1007609837909680636,13526756956576922439,4463886090919212264,10031801124056448865,18433176082932883420,5425477640253118221,13060435589626563467,17803819543165653240,7472796357353004001,4178131675581451766,4592488318279388043,14646546778283687351,12818027098505197327,13669749468117535995,14946242882519104445,1088727685563875568,16337004167513816240,2029717099606114544,1093121041970739996,68310523556459184,10073368380227460139,67570671784300331,14684983846159519531,13482857116513123100,10073298697884240668,13527602386295590859,10019947298122676408,10325553192616270987,5443527845264798897,2085350158]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w143,w4,w116,w8,w19,w86],[w143,w4,w119,w8,w19,w86],[w118,w4,w119,w19,w103,w86],[w4,w116,w8,w19,w11,w103,w86],[w131,w4,w116,w8,w19,w86],[w317,w4,w116,w8,w19,w86],[w14,w4,w119,w19,w103,w86],[w143,w4,w119,w19,w86],[w115,w4,w116,w8,w19,w86],[w4,w2,w8,w73,w11,w103,w86],[w4,w2,w8,w73,w30,w103,w86],[w115,w4,w2,w8,w73,w86],[w131,w4,w2,w8,w73,w86],[w131,w2,w8,w73,w86],[w4,w2,w8,w73,w187,w103,w86],[w188,w4,w2,w8,w189,w103,w86],[w143,w4,w2,w8,w73,w86],[w143,w4,w8,w189,w86],[w318,w4,w2,w8,w73,w86],[w82,w4,w174,w19,w103,w86],[w82,w4,w2,w19,w117,w103,w86],[w82,w127,w2,w19,w11,w103,w86],[w115,w82,w127,w4,w2,w19,w86],[w82,w4,w2,w8,w19,w93,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 458 [17920076680548541110,13525071335183070969,8918242612397630651,2038805843234078587,5416576131808316347,13741803592015932174,13961597872529260212,1432016637706943409,6857622243753311164,13771493058769632191,7794526018860528306,2273134236711850975,13906132547479057079,9358351443673140171,8010751577615819453,3155724801372502968,3426038391810209567,7835333948810131638,13152470771796249358,4568474709186558898,13527612885915121596,16940570080448728766,13528460044185591787,14173333466648265454,14677736625114758065,17488799759361756081,17487916246848219149,12794528540345977624,3105511981649172724,13597422303925986859,8930987697712331468,14973412661901795102,14636413933834778303,10055337005592345803,18229704790477949899,7722419005996911563,3151160726335987051,3169456117181524923,13487150772616607519,17923408107689196331,3128871629564423010,10073368791316870943,13502422784035381179,13598826576523015967,14348312281290947768,14664351444905827839,2958297271146647548,14639842537285738268,14611526431160372171,12649357171221508799,12811529014985079729,12811529053404901832,13308902926459843019,3098743398793414130,10343441362261807327,1005024956641245363,12876513572073508649,14613262392469732274,13021243321872278015,17503441916858855656,17922235104328644893,18287070323109767437,15077485852696559400,13587887536917886751,13806099114068260594,931396857689619956,4450597883284716]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w82,w4,w2,w185,w19,w86],[w82,w4,w2,w8,w139,w86],[w131,w82,w83,w2,w19,w86],[w82,w4,w2,w19,w44,w103,w86],[w143,w82,w83,w4,w19,w86],[w115,w82,w83,w4,w2,w19,w86],[w319,w4,w2,w8,w19,w86],[w82,w4,w2,w184,w19,w86],[w320,w4,w2,w8,w19,w86],[w82,w4,w2,w186,w19,w86],[w95,w4,w174,w8,w19,w103,w86],[w4,w2,w174,w8,w19,w195,w86],[w29,w127,w4,w174,w19,w103,w86],[w143,w127,w4,w174,w8,w19,w86],[w4,w2,w196,w19,w245,w86],[w321,w127,w4,w174,w8,w19,w86],[w4,w2,w196,w19,w11,w103,w86],[w131,w4,w2,w196,w19,w86],[w143,w4,w2,w196,w19,w86],[w115,w4,w2,w196,w19,w86],[w95,w4,w2,w8,w19,w195,w86],[w143,w127,w95,w4,w8,w19,w86],[w95,w4,w8,w19,w195,w86],[w322,w127,w95,w4,w8,w19,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 314 [13655441539653651275,13597136657234180274,18136526487630823362,13727498859300229437,3159589597897406642,13545750347436989227,12879238492532186667,10071166694371346619,16768330637668731787,13231821771598597618,13526175413637352952,16797854455477964279,17922282235859876927,17843506977201408952,4466374088709601805,14822668805144017777,14610154047497157809,14680522856198161073,10086363919672456369,3199327236502912046,13820084617067092780,13310305912121970366,10055160879185131448,16089985206396328731,13096269086851381920,16081311637233602036,7683386276121934928,13598539595324476347,10335355486835302251,10352102025604791150,16097131135657905653,17411443826156616336,13237820636632173345,13731383085767310267,13495032695972477880,13180061080342138811,1006127241549888699,1006105594914649769,13600342539570477993,17851463940730059468,13496136859097463777,8304064093066308827,5425540933451297222,1030070097981164427,8304065712326227343,79339743]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w143,w95,w4,w8,w19,w86],[w143,w4,w94,w2,w8,w19,w86],[w322,w95,w4,w8,w19,w86],[w95,w4,w8,w19,w11,w103,w86],[w95,w8,w19,w11,w103,w86],[w74,w95,w8,w19,w103,w86],[w131,w95,w4,w8,w19,w86],[w143,w4,w94,w2,w19,w86],[w115,w95,w4,w8,w19,w86],[w4,w2,w8,w243,w11,w103,w86],[w29,w4,w2,w19,w117,w103,w86],[w115,w4,w2,w8,w243,w86],[w4,w210,w8,w19,w103,w86],[w4,w2,w8,w19,w323,w103],[w211,w83,w4,w8,w19,w103,w86],[w29,w127,w4,w2,w19,w195,w86],[w118,w4,w2,w8,w19,w93,w103],[w29,w127,w2,w19,w11,w103,w86],[w22,w127,w2,w19,w11,w103,w86],[w14,w127,w2,w8,w11,w103,w86],[w118,w2,w8,w19,w93,w11,w103],[w118,w4,w2,w185,w8,w19,w86],[w118,w4,w2,w8,w139,w86],[w100,w118,w8,w19,w103,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 252 [13135675800218877366,7384578799975108462,10044967475402487183,5443556241319545675,13742654778367179595,2158789151023169208,17201426998153260874,1075052020932458674,12967730159229516607,8929489672376917227,10082185499991879403,10068739213028748171,13309923574014492430,13310042412507947492,14199276125442848695,13971492877798140774,16210625009778645239,16353326577805650907,3737842427373269478,13309471772498786237,10037252860033256292,14106609599791652683,17843507790425748423,16076194786775649082,18307117358131365939,17312927648715718598,17040473005844119409,16135285460220141547,5432183445136470595,3110786106923464239,8874938950634929131,13238245047266175867,3133146082062813105,13239508743811178107,16602224146778907319,488213284476905649]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w143,w127,w4,w23,w19,w86],[w118,w324,w4,w8,w19,w103,w86],[w115,w29,w127,w4,w2,w19,w86],[w118,w307,w2,w8,w19,w86],[w118,w4,w2,w184,w8,w19,w86],[w325,w4,w2,w8,w19,w103,w86],[w118,w197,w4,w2,w8,w19,w86],[w197,w4,w2,w8,w19,w86],[w120,w4,w2,w8,w19,w86],[w118,w198,w2,w8,w19,w86],[w118,w4,w2,w186,w8,w19,w86],[w74,w4,w2,w8,w93,w11,w103],[w4,w2,w8,w19,w326,w103,w86],[w96,w4,w2,w8,w19,w103,w86],[w4,w23,w21,w19,w11,w103,w86],[w4,w23,w2,w8,w19,w93,w103],[w204,w2,w8,w19,w11,w103,w86],[w130,w2,w8,w19,w11,w103,w86],[w4,w327,w8,w21,w19,w103,w86],[w15,w4,w2,w8,w11,w103,w86],[w4,w2,w8,w328,w19,w103,w86],[w203,w4,w2,w8,w19,w103,w86],[w4,w2,w8,w21,w19,w93,w103],[w329,w2,w8,w19,w11,w103,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 207 [13308388370353703708,15056869137541289140,13740959510681030219,4465515427514938558,14940405563050134515,14294925091098995440,13060240475744749153,12881561004121312100,14655490294051372216,14653617094022384603,3106917179987823499,18307075048599440331,15801806619759397826,8863996625818705115,3151248441585648607,13561429105424722731,3421481705586274737,14390335750976847356,3232295964933800160,12881056606761306559,4567764580729534397,13788602289643585206,11744465062238878906,7709811548333733551,13960243140306923839,5470499147819735038,16134135480577831903,2160797405581736707,5538069418433371131,16941975273659744735,13893518947005428879,16099539617807711934,1488]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w76,w2,w8,w19,w11,w103,w86],[w4,w2,w8,w60,w11,w103,w86],[w4,w2,w8,w19,w330,w103,w86],[w4,w2,w331,w8,w19,w103,w86],[w14,w83,w4,w8,w11,w103,w86],[w29,w4,w2,w8,w19,w93,w103],[w14,w17,w4,w8,w11,w103,w86],[w14,w4,w2,w8,w93,w11,w103],[w4,w327,w8,w19,w16,w103,w86],[w4,w327,w2,w8,w19,w93,w103],[w4,w2,w8,w108,w11,w16,w86],[w4,w2,w8,w19,w93,w16,w103],[w4,w2,w8,w19,w11,w134,w103],[w4,w2,w209,w19,w11,w103,w86],[w4,w210,w8,w19,w11,w103,w86],[w4,w2,w8,w19,w11,w323,w103],[w211,w17,w4,w8,w19,w103,w86],[w211,w4,w2,w8,w19,w93,w103],[w4,w2,w20,w19,w11,w103,w86],[w4,w212,w8,w19,w11,w103,w86],[w22,w4,w2,w8,w108,w11,w86],[w22,w4,w2,w8,w19,w93,w103],[w332,w4,w2,w8,w93,w11,w103],[w4,w333,w2,w8,w19,w93,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 146 [13362064588668910572,4599290934964769783,13969933889503563261,12884157998785033409,4543266283398807243,431996752208057341,1075491631326813966,17008986236989076383,13970020135976783837,10096498351687417333,16210441930576623375,5479926499116051468,16518629797223927580,17618007104138759099,4597082284574346163,17464760669966116347,13969885661455414589,17037381702088662525,18212207106671382284,17312926587926208256,2240046020263403377,8210292878316714935,2098109745022839579,17569069006218379035,4463295679260755517,16072481672575180598,16054981655975153313,232702157]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w4,w2,w8,w19,w93,w334,w103],[w335,w4,w2,w8,w19,w93,w103],[w336,w4,w2,w8,w19,w93,w103],[w4,w2,w8,w274,w19,w103,w86],[w74,w130,w2,w8,w19,w103,w86],[w4,w337,w2,w8,w19,w86],[w4,w219,w2,w8,w338,w19,w86],[w339,w4,w2,w185,w8,w19,w86],[w339,w4,w2,w8,w19,w86],[w4,w23,w219,w8,w19,w86],[w29,w4,w2,w185,w19,w86],[w4,w23,w2,w8,w139,w86],[w4,w2,w8,w21,w139,w86],[w29,w4,w2,w8,w139,w86],[w131,w2,w220,w8,w19,w86],[w131,w100,w2,w8,w19,w86],[w131,w4,w23,w21,w19,w86],[w4,w2,w8,w97,w19,w86],[w131,w130,w4,w2,w8,w19,w86],[w340,w4,w2,w8,w19,w86],[w131,w329,w2,w8,w19,w86],[w131,w76,w2,w8,w19,w86],[w115,w4,w2,w220,w8,w19,w86],[w4,w2,w8,w19,w102,w103,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 428 [7196590705156867855,18113722947690614475,913419258231244349,17018218486217575660,16999922337288280971,13674249745402738251,13021801172576265404,1953203432148638820,13021234422340838134,13627318713763165799,13126915922743495526,10074824734838763368,18137701846377769771,13528038931497192418,13605902152008196859,10050780838550699698,16999711918522048235,18354334722046094107,13742660660585295133,3151318572298129662,8893885773023198671,15479134392220245995,17786640962379800822,6985565530785976160,12877968035722243116,1980311818680647358,13526763508270378107,16698986468142987195,7413767416493892336,15123065058313838155,1007887888270870476,12879651448849927020,13627318712765625533,16338887783813425995,2029958138011975344,4551780002674977564,13526120637496434166,18137754417848262136,14666929829857704806,2160073118604544971,14902938844697193262,13308666722262950650,17922279430492496380,18023303422918232994,2056769041657040802,2295652579951758267,13118810843045756346,3183072672692959419,6986788554309432847,18239011945037372187,14174758613183859659,10055380159654113986,18138450615708142539,10023903068666186722,18139295131412187932,13173274906651749645,13898870088203943357,13362122692905116145,18138845133390934706,5470514049125694369,3232245455915116095,80011743]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w4,w2,w8,w102,w103,w86],[w100,w4,w21,w19,w103,w86],[w100,w4,w2,w19,w39,w103,w86],[w143,w100,w4,w8,w19,w86],[w115,w100,w4,w2,w8,w19,w86],[w341,w2,w8,w19,w103,w86],[w342,w2,w8,w19,w103,w86],[w4,w2,w8,w19,w343,w103],[w4,w23,w310,w8,w19,w86],[w344,w4,w23,w21,w19,w86],[w130,w4,w23,w19,w103,w86],[w140,w4,w23,w19,w103,w86],[w15,w4,w23,w19,w103,w86],[w115,w4,w23,w21,w19,w86],[w4,w345,w2,w8,w19,w86],[w4,w23,w312,w8,w19,w86],[w4,w2,w8,w19,w346,w103,w86],[w115,w204,w4,w2,w8,w19,w86],[w4,w2,w8,w19,w149,w103,w86],[w130,w4,w2,w8,w19,w148,w86],[w115,w130,w4,w2,w8,w19,w86],[w4,w146,w2,w8,w19,w103,w86],[w198,w4,w2,w8,w21,w19,w86],[w4,w2,w8,w147,w19,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 393 [2174089818998012715,3110683450348200415,13308896347376528315,2159442894973779442,13021233370093445006,2158043047093072104,16771051793127738286,18157354672902249969,8037795005642629599,10078525970184141814,18155769230315473884,7357803355376645695,957906809669782459,8002381339833024299,3106109304809370806,13145879098770271211,8902414882539707896,2161366845039435755,13740733934709984222,7256621388762625988,16954755112741781323,5425583334288489547,13020257397045982390,13598817759088854206,14637530830230176452,14684984165482056462,5470549727167987531,16957166062635629103,1139690800845638475,13235950726909050045,3395146492386605240,13623337164488904587,12966390124456178152,15614172920956186856,2161374589013768373,1139679762827922287,14176964273019335869,13600517638286417399,15059683923198714620,13743508104861891855,17361018325373264638,16954728286491831202,12451269410339823374,792105623310219823,1147269615387025387,12877115946319991037,13669749464022064628,16986376499835757757,7074980955659054124,3232225449392127670,12618507752095558444,13502628111091182811,16081438504784093147,12617871324253961457,16081469278911335920,3151266154672207857,4463295761517179359,2161366849315282721,6986788554318510991,1142748139960085548,26027817670]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w115,w4,w329,w2,w8,w19,w86],[w4,w2,w8,w19,w347,w103,w86],[w143,w76,w4,w8,w19,w86],[w115,w76,w4,w2,w8,w19,w86],[w115,w4,w2,w8,w60,w86],[w29,w4,w2,w184,w19,w86],[w29,w4,w240,w2,w19,w103,w86],[w348,w4,w2,w8,w19,w86],[w29,w4,w2,w186,w19,w86],[w349,w4,w8,w19,w103,w86],[w350,w4,w2,w8,w19,w86],[w351,w4,w2,w8,w19,w86],[w352,w4,w2,w8,w19,w86],[w353,w4,w2,w8,w19,w86],[w4,w312,w2,w8,w354,w19,w86],[w355,w4,w2,w186,w8,w19,w86],[w355,w4,w2,w8,w19,w86],[w153,w110,w4,w196,w19,w103],[w153,w156,w4,w21,w19,w103],[w153,w175,w4,w2,w19,w103],[w153,w110,w178,w8,w19,w11,w103],[w153,w110,w8,w21,w19,w11,w103],[w153,w14,w110,w8,w11,w103],[w153,w110,w8,w19,w11,w16,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 275 [3140972049229098171,2182869354383420635,8019586673152276847,13486920977800950457,2539458154898812447,13174145727174798315,13122612960916976824,7111955872238926008,13704362251386629195,13704308444305243639,1953261480400173239,7413760309333995387,6660462021168262123,1966778138005023788,7384649270093346331,3110690694968622127,12804211696146236102,17491915758085722050,5433078571113130947,10043791067458509643,14035016016160843387,13817801983491486130,3153631069542331067,1030052372638622902,7039604242150372022,3415552930727292463,13239158896934151630,13309461470682330295,16972812776184417780,16108121510837439262,18136721235964509937,10088113689491139466,13238551073756224379,4681420064009863601,16078961450755550444,950160569747]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w153,w176,w4,w2,w19,w103],[w153,w15,w110,w4,w8,w19,w103],[w153,w181,w4,w8,w19,w103],[w153,w314,w2,w8,w179,w19,w103],[w153,w4,w2,w183,w19,w11,w103],[w153,w29,w4,w119,w19,w103],[w153,w118,w4,w119,w19,w103],[w153,w4,w116,w8,w19,w11,w103],[w153,w14,w4,w119,w19,w103],[w153,w4,w2,w8,w73,w11,w103],[w153,w82,w4,w174,w19,w103],[w153,w82,w4,w2,w19,w117,w103],[w153,w82,w127,w2,w19,w11,w103],[w153,w82,w4,w2,w19,w44,w103],[w153,w95,w4,w174,w8,w19,w103],[w153,w4,w2,w174,w8,w19,w195],[w153,w29,w127,w4,w174,w19,w103],[w153,w4,w2,w196,w19,w245],[w153,w4,w2,w196,w19,w11,w103],[w153,w95,w4,w2,w8,w19,w195],[w153,w95,w4,w8,w19,w195],[w153,w95,w4,w8,w19,w11,w103],[w153,w95,w8,w19,w11,w103],[w153,w74,w95,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 150 [17922273445003901884,13672931629452754717,16770774892068519368,1138283766348494000,13020408693335844800,13961916299943919294,16108121462547200945,17489923640752060307,135015816862842925,4596921550997372400,13743785115686517196,13902255527656800718,5425583957348184826,17922270442536308363,8901714303663419437,17633003074103221323,13143124139451604749,8867620629253447531,16937558248443919814,17634054012714056939,13743228354296519768,12966125804209485758,3951815580]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w153,w4,w2,w8,w243,w11,w103],[w153,w29,w4,w2,w19,w117,w103],[w153,w4,w210,w8,w19,w103],[w153,w211,w83,w4,w8,w19,w103],[w153,w29,w127,w4,w2,w19,w195],[w153,w29,w127,w2,w19,w11,w103],[w153,w22,w127,w2,w19,w11,w103],[w153,w14,w127,w2,w8,w11,w103],[w153,w100,w118,w8,w19,w103],[w153,w118,w324,w4,w8,w19,w103],[w153,w325,w4,w2,w8,w19,w103],[w153,w4,w23,w21,w19,w11,w103],[w153,w204,w2,w8,w19,w11,w103],[w153,w130,w2,w8,w19,w11,w103],[w153,w4,w327,w8,w21,w19,w103],[w153,w15,w4,w2,w8,w11,w103],[w153,w4,w2,w8,w328,w19,w103],[w153,w203,w4,w2,w8,w19,w103],[w153,w329,w2,w8,w19,w11,w103],[w153,w76,w2,w8,w19,w11,w103],[w153,w4,w2,w8,w60,w11,w103],[w153,w4,w2,w8,w19,w330,w103],[w153,w4,w2,w331,w8,w19,w103],[w153,w14,w83,w4,w8,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 76 [16090091399482423343,17654919162146634387,8919728642328624925,17718882955624344811,13598825318630272781,13331464048724540103,13475579100704669124,4464396552615207676,16089459244807474089,14750612329052883458,13742454848189496754,10879491643026509297,3259713312677036511,259191800126283]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w153,w14,w17,w4,w8,w11,w103],[w153,w4,w327,w8,w19,w16,w103],[w153,w4,w2,w209,w19,w11,w103],[w153,w4,w210,w8,w19,w11,w103],[w153,w211,w17,w4,w8,w19,w103],[w153,w4,w2,w20,w19,w11,w103],[w153,w4,w212,w8,w19,w11,w103],[w153,w4,w2,w8,w274,w19,w103],[w153,w74,w130,w2,w8,w19,w103],[w153,w4,w2,w8,w19,w102,w103],[w153,w4,w2,w8,w102,w103],[w153,w100,w4,w21,w19,w103],[w153,w341,w2,w8,w19,w103],[w153,w342,w2,w8,w19,w103],[w153,w130,w4,w23,w19,w103],[w153,w140,w4,w23,w19,w103],[w153,w15,w4,w23,w19,w103],[w153,w4,w2,w8,w19,w346,w103],[w153,w4,w2,w8,w19,w149,w103],[w153,w130,w4,w2,w8,w19,w148],[w153,w4,w146,w2,w8,w19,w103],[w153,w4,w2,w8,w19,w347,w103],[w153,w29,w4,w240,w2,w19,w103],[w153,w349,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 150 [2589675064747603599,8917160225225679839,17631979003520531910,12457007137205510067,18303156290454335551,3043866758766119229,15260655912914198475,14322206361562034866,3133145431277579766,13840370131700231147,16768226017942554567,16995510268864626112,13308439126543666155,16479430475749046216,2390844864686253521,3543761953954652043,16090951630701920991,13309457308207069442,13741807094351051960,16091693515484545252,17361021132399885058,3310971158750236973,1360047406172921649,6668576854031577524,966326]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w3,w110,w4,w196,w19,w245],[w3,w110,w4,w356,w196,w19],[w3,w110,w4,w196,w19,w103,w86],[w3,w110,w196,w19,w11,w103],[w74,w3,w110,w196,w19,w103],[w357,w3,w4,w2,w19,w117,w103],[w3,w110,w8,w243,w11,w103],[w100,w118,w3,w8,w19,w103],[w3,w4,w2,w196,w19,w245],[w3,w95,w4,w8,w19,w195],[w3,w95,w8,w19,w11,w103],[w74,w3,w95,w8,w19,w103],[w3,w4,w210,w8,w19,w103],[w325,w3,w4,w2,w8,w19,w103],[w3,w110,w2,w8,w102,w103],[w100,w357,w3,w8,w19,w103],[w358,w3,w4,w8,w19,w103],[w154,w3,w110,w4,w19,w103],[w176,w3,w156,w4,w19,w103],[w156,w4,w228,w21,w19,w103],[w156,w4,w2,w8,w19,w106],[w229,w156,w4,w21,w19,w103],[w3,w156,w2,w8,w102,w103],[w100,w3,w156,w21,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 302 [6665365946019881731,2452510311878164627,8897705561823095553,2861949611139997169,3702208612815397010,12682428677758128358,16207059782435126974,4281869521385340593,4878571761663080136,13275223304918261569,4487857778384417459,13380927928564758963,3920861329581192372,12731985874514973585,1852304056533693616,1359976571969581323,5439358861089289401,13135640078544735051,14034537728644854964,7115323140945422322,1112024846316003147,14535302638646061933,11190120854764957927,5448118648754272689,14142627400821836561,13552139883991546694,3157355340098126514,4288466012910588852,2239097340863527723,11173959737910813083,11190120696080202907,5407428539195300667,75]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w3,w4,w2,w8,w19,w102,w103],[w3,w4,w2,w8,w102,w103],[w3,w342,w2,w8,w19,w103],[w261,w3,w4,w8,w19,w103],[w157,w3,w4,w2,w8,w19,w103],[w162,w3,w156,w4,w2,w8,w19],[w161,w156,w2,w8,w19,w11,w103],[w157,w3,w2,w8,w19,w11,w103],[w157,w3,w2,w8,w19,w103],[w3,w156,w21,w19,w11,w103],[w14,w3,w156,w8,w11,w103],[w162,w3,w156,w2,w8,w19,w11],[w74,w3,w156,w21,w19,w103],[w3,w156,w4,w21,w19,w103,w86],[w154,w3,w156,w4,w19,w103],[w130,w3,w156,w4,w19,w103],[w15,w3,w156,w4,w19,w103],[w357,w3,w4,w119,w19,w103],[w359,w3,w81,w4,w2,w19,w103],[w82,w3,w4,w2,w19,w360,w103],[w242,w306,w3,w4,w8,w19,w103],[w14,w306,w3,w8,w11,w103],[w361,w3,w110,w8,w11,w103],[w362,w3,w4,w2,w8,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 331 [14322673712186543164,4702800533403086326,14928047048089676555,3790706201097188529,3117128844290703890,2470703010596172068,12867571776970047673,1287913717738348321,2464082466148393397,13378838468857672671,12734432320586591728,9358678087539859134,12757319775842131723,804749104241130992,1234196024141660683,17343937257940054539,3364383667020522029,1948680998280202098,16194590997347044252,11511118333960400368,2161650511374969611,3321892074900091473,2157765093664493835,17482951673210671377,5845100720060857507,12731985875936519154,1852304056533693616,1350255416911305483,1781368344175321807,796610127494496545,13622240892647369707,795837708612274955,5407428539364758140,15180272814548884254,18127235553961238710,12803989978026318331,13816965871738993041,2601405330]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w363,w3,w81,w2,w8,w103],[w14,w3,w110,w8,w11,w103],[w3,w4,w2,w8,w73,w364,w103],[w365,w3,w4,w2,w8,w103],[w3,w110,w366,w8,w11,w103],[w269,w234,w3,w2,w8,w103],[w3,w110,w4,w8,w19,w367,w103],[w175,w3,w4,w368,w19,w103],[w175,w3,w230,w4,w19,w103],[w175,w3,w4,w2,w19,w231,w103],[w175,w3,w369,w4,w2,w19,w103],[w175,w3,w4,w2,w19,w247,w103],[w175,w248,w3,w4,w2,w19,w103],[w175,w3,w4,w2,w19,w103,w86],[w175,w3,w2,w19,w11,w103],[w74,w175,w3,w2,w19,w103],[w175,w3,w4,w2,w19,w103,w250],[w115,w175,w3,w4,w2,w19,w103],[w242,w3,w110,w8,w19,w11,w103],[w242,w3,w110,w8,w11,w103],[w162,w3,w110,w178,w8,w19],[w3,w110,w178,w8,w172,w103],[w176,w3,w110,w4,w19,w103],[w15,w3,w110,w81,w4,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 181 [2427916434942320492,12767634236660429489,8897873830502299410,13302113756929133323,10572553354951102946,12876093368314008724,1572082518772816210,13295060519344869777,2639850649795242168,135790275516375775,12875872281663887344,18117770380085108226,16182044496207769379,195747683031288560,9711853175864070719,17357233890165759852,13308464220333062262,548479256]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w3,w4,w2,w8,w19,w370,w103],[w14,w371,w3,w4,w8,w19,w103],[w3,w110,w2,w8,w73,w11,w103],[w3,w110,w4,w8,w73,w30,w103],[w3,w4,w2,w8,w73,w347,w103],[w372,w3,w4,w2,w8,w189,w103],[w3,w110,w4,w8,w73,w187,w103],[w82,w234,w3,w2,w8,w19,w103],[w162,w82,w3,w110,w2,w8,w19],[w14,w3,w4,w373,w8,w19,w103],[w29,w3,w110,w4,w19,w117,w103],[w325,w3,w81,w4,w2,w19,w103],[w166,w3,w110,w2,w8,w103],[w3,w374,w4,w8,w19,w103],[w74,w227,w3,w2,w8,w103],[w14,w234,w3,w4,w8,w103],[w14,w9,w110,w8,w11,w103],[w14,w161,w110,w8,w11,w103],[w161,w110,w8,w19,w16,w103],[w14,w161,w81,w2,w8,w11,w103],[w22,w161,w110,w2,w8,w19,w103],[w14,w234,w3,w110,w8,w103],[w3,w374,w8,w19,w11,w103],[w14,w227,w3,w2,w8,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 199 [2512869795368676857,10484973934828684622,17780792029960351225,3110730717148583040,3687088076174857216,7688349222532703682,12876075150625686134,9924732012635271458,11007274371476298633,13375620184868162781,11007274398752149937,18013267174656826845,13844592474404225837,2450214530130788104,17356912487232061216,17348955776831008547,13992114027633809753,9906647245380595186,2861951976351705993,7799665767299623049,3310752358883373282,302549966988173107]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w22,w234,w3,w2,w8,w19,w103],[w14,w234,w3,w8,w11,w103],[w176,w3,w2,w19,w11,w103],[w15,w3,w110,w8,w19,w11,w103],[w15,w3,w110,w8,w11,w103],[w3,w110,w8,w60,w11,w103],[w14,w83,w3,w81,w11,w103],[w14,w3,w81,w2,w11,w39,w103],[w14,w3,w110,w8,w11,w39,w103],[w14,w79,w3,w110,w8,w11,w103],[w14,w3,w110,w8,w25,w11,w103],[w14,w3,w110,w52,w8,w11,w103],[w14,w3,w110,w8,w189,w11,w103],[w14,w3,w110,w375,w8,w11,w103],[w14,w22,w3,w110,w8,w11,w103],[w14,w3,w110,w8,w376,w11],[w162,w14,w3,w110,w8,w11],[w90,w3,w2,w19,w11,w103],[w3,w110,w8,w108,w11,w16,w103],[w235,w3,w110,w8,w11,w16,w103],[w162,w3,w110,w8,w19,w16],[w3,w110,w209,w19,w11,w103],[w47,w3,w110,w8,w11,w103],[w377,w3,w110,w2,w8,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 239 [4464530539533295371,835711416908451724,4681948933429277407,2598311543982494735,2999381820269781515,16713457116735320706,803367924899250911,2498102562251296297,13371396960556687995,13290753667533684414,10777308208517645232,7146640559780847500,3310349716442517003,13166329445372262659,13373359652683100614,15770156170078845854,17972577037453344221,16111644820949918509,16321939991550423073,709757857821093889,17455671381562307295,18285704872717405987,8062338323426774333,16078961449949919959,8014704879018114755,9290965548730644215,1010898825168087330,12324137767606057851,13262973475682189435,15546355218773841847,744119340938]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w3,w110,w10,w8,w11,w103],[w14,w17,w3,w81,w8,w11,w103],[w162,w14,w3,w81,w2,w8,w11],[w162,w22,w3,w110,w2,w8,w19],[w74,w176,w3,w2,w19,w103],[w74,w15,w3,w110,w8,w19,w103],[w14,w3,w4,w378,w8,w103],[w3,w110,w4,w8,w19,w379,w103],[w176,w3,w380,w4,w2,w19,w103],[w176,w3,w4,w2,w19,w381,w103],[w176,w3,w382,w4,w2,w19,w103],[w176,w3,w4,w2,w19,w103,w177],[w176,w3,w4,w2,w19,w247,w103],[w176,w248,w3,w4,w2,w19,w103],[w176,w3,w4,w2,w19,w103,w86],[w176,w3,w4,w2,w19,w103,w250],[w115,w176,w3,w4,w2,w19,w103],[w3,w110,w4,w8,w19,w149,w103],[w3,w110,w4,w8,w147,w19,w103],[w383,w3,w4,w2,w19,w103],[w3,w110,w268,w8,w25,w19,w103],[w14,w384,w3,w4,w8,w19,w103],[w14,w3,w385,w4,w8,w19,w103],[w386,w3,w2,w8,w179,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 77 [16072810197851234188,12735954206651299779,4412947379897183728,16112101771680334815,3665699349008912450,13480999776817069560,6536895382781211323,16129348163132766153,8035152620710666562,13308665814857034997,18322360]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w3,w2,w178,w8,w179,w139,w103],[w118,w3,w119,w179,w19,w103],[w14,w3,w4,w119,w179,w19,w103],[w3,w4,w23,w178,w19,w117,w103],[w118,w3,w2,w8,w179,w172,w103],[w100,w118,w3,w179,w19,w103],[w181,w127,w3,w4,w19,w103],[w181,w3,w8,w19,w103,w277],[w131,w181,w3,w8,w19,w103],[w3,w4,w23,w2,w19,w387,w103],[w181,w3,w4,w8,w19,w388,w103],[w181,w3,w4,w389,w8,w19,w103],[w181,w390,w3,w4,w19,w103],[w181,w3,w4,w8,w19,w247,w103],[w181,w248,w3,w4,w8,w19,w103],[w181,w3,w4,w8,w19,w103,w86],[w14,w182,w3,w4,w19,w103],[w143,w182,w3,w4,w19,w103],[w181,w3,w4,w8,w19,w103,w250],[w115,w181,w3,w4,w8,w19,w103],[w242,w3,w4,w23,w19,w39,w103],[w3,w314,w23,w179,w19,w103],[w14,w391,w3,w4,w23,w19,w103],[w3,w341,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 191 [12837706816291937407,17344404167350044856,4270560491741717549,1572831047856302881,13308445522651176718,2932422298217595176,1574150027643789963,7142138056202488669,8007669773986896049,16107991835932818881,1241605101524702274,12758287732566659548,13768543252724768531,9497831810845755583,4268148752443934908,14468811857155831995,13563500174497489547,1418980782444875659,1021116155623080415,12884022221474755208,5174308626267]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w242,w392,w3,w2,w8,w19,w103],[w242,w3,w240,w2,w8,w19,w103],[w162,w3,w4,w2,w183,w19],[w3,w275,w4,w183,w19,w103],[w3,w393,w4,w8,w19,w103],[w3,w4,w2,w183,w172,w103],[w3,w4,w2,w183,w139,w103],[w3,w4,w116,w119,w19,w103],[w3,w4,w116,w8,w19,w189,w103],[w3,w4,w116,w8,w189,w103],[w3,w4,w116,w394,w8,w103],[w3,w95,w4,w119,w19,w103],[w3,w4,w116,w8,w19,w245],[w3,w4,w116,w2,w19,w117,w103],[w14,w3,w4,w119,w8,w11,w103],[w162,w3,w4,w116,w2,w8,w19],[w3,w4,w329,w119,w19,w103],[w3,w4,w116,w19,w44,w103],[w29,w3,w4,w119,w19,w103,w86],[w47,w3,w4,w119,w19,w103],[w3,w314,w116,w8,w19,w103],[w3,w4,w116,w52,w19,w103],[w3,w26,w2,w119,w19,w103],[w3,w395,w116,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 252 [12776431698925858296,9404222714719363730,69461391576316859,12982474697676696363,3155038405766419698,285982923570560811,13449246789642978225,1419394436421500179,4806098619756425531,4256940940481729460,1418980794449441457,12733172670833135931,2720755514755822768,1011967667586409266,1241613303912933664,10136349878487683602,12266463029863611276,18140322808032099089,16506123401341919092,1018770486593709233,11664716753575522867,4317803724003482298,1418949114730690962,12770945965565946667,19]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w3,w4,w28,w119,w19,w103],[w3,w4,w116,w184,w19,w103],[w14,w3,w4,w396,w8,w19,w103],[w14,w3,w4,w119,w25,w19,w103],[w3,w4,w116,w8,w19,w102,w103],[w3,w4,w116,w8,w102,w103],[w3,w4,w116,w170,w8,w103],[w100,w118,w3,w119,w19,w103],[w118,w3,w4,w119,w113,w19,w103],[w118,w3,w4,w113,w19,w103],[w3,w4,w116,w113,w19,w103],[w3,w4,w113,w19,w103],[w118,w3,w397,w4,w19,w103],[w118,w3,w4,w119,w19,w243,w103],[w3,w4,w116,w19,w117,w103],[w211,w3,w4,w119,w19,w103],[w118,w3,w4,w398,w119,w19,w103],[w118,w3,w4,w119,w19,w245],[w118,w3,w4,w356,w119,w19],[w118,w3,w4,w119,w19,w247,w103],[w118,w248,w3,w4,w119,w19,w103],[w118,w3,w4,w119,w19,w103,w86],[w118,w3,w119,w19,w11,w103],[w74,w118,w3,w119,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 359 [6128003966119622715,18011685008211753019,12732065009487188326,5383170712906214483,1420539039864430907,16445811799670054764,1419807797307236112,4818617489887537979,1420950846403449788,10677458660517720379,1419446112807569759,6031367400150995889,16078153807393111076,3313437818077785666,13527605896050057733,13673975458168316851,9491355637082954683,12849578132335999035,14826892025804233651,12631744551671589373,1302579928338660807,16085561742093062674,4288884744939353938,15069710156544987019,1234702230263558443,4467081406246390667,15361202537310843646,16080379614118957791,3310448863745286914,13559124320560799733,3030678713222279906,4485015749411939003,3310677748517421637,14032234034561229317,2476484983450706369,3108242591315981279,7124465221115967135,7124485906194394913,17723722050599608082,2612614610248943298,4268024039210979102,1739587391836597060,189112]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w118,w3,w4,w119,w19,w399,w103],[w400,w118,w3,w4,w119,w19,w103],[w118,w3,w4,w119,w19,w103,w250],[w115,w118,w3,w4,w119,w19,w103],[w361,w3,w4,w119,w19,w103],[w14,w3,w4,w119,w19,w11,w103],[w14,w3,w4,w119,w11,w103],[w162,w3,w4,w116,w8,w19],[w3,w4,w116,w272,w19,w103],[w3,w4,w2,w401,w19,w103],[w3,w275,w4,w119,w19,w103],[w14,w168,w3,w4,w119,w103],[w3,w4,w116,w185,w19,w103],[w3,w4,w116,w8,w172,w103],[w3,w4,w116,w8,w139,w103],[w3,w342,w116,w8,w19,w103],[w3,w4,w116,w8,w19,w402],[w3,w403,w116,w8,w19,w103],[w3,w4,w314,w119,w19,w103],[w14,w3,w4,w119,w396,w19,w103],[w3,w4,w116,w404,w19,w103],[w3,w4,w405,w119,w19,w103],[w3,w4,w116,w406,w19,w103],[w3,w4,w116,w186,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 308 [17560698463118958139,5056964540729909084,13267029405566039074,4904950737560492140,820813990632506379,16826952976523324171,14121485858904980400,2157835253550361663,12876192076350415584,4256659886017104546,12948377459781004188,795768155825311934,833360235888085333,13168925580108491531,11824843121871035890,12760825486192101263,4806105097943040274,14676997069910634884,9417799235789351958,12334102272912568548,3905498589491368625,12914219703152501163,4270585810668382906,13511504853154366385,6141567948571075259,1259736362999548802,14390050476700799547,2034252763019091073,1282342668079949144,1786424580532933323,1418941435360541580,6369749931]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w3,w4,w2,w8,w73,w189,w103],[w82,w127,w3,w2,w19,w189,w103],[w82,w168,w3,w2,w8,w189,w103],[w3,w95,w4,w8,w19,w189,w103],[w3,w4,w2,w8,w73,w243,w103],[w3,w267,w2,w8,w73,w11,w103],[w162,w3,w4,w2,w8,w73],[w3,w4,w366,w8,w19,w189,w103],[w3,w4,w366,w8,w189,w103],[w3,w4,w2,w407,w189,w103],[w3,w275,w4,w8,w73,w103],[w3,w275,w4,w8,w189,w103],[w3,w4,w13,w8,w73,w187,w103],[w3,w4,w408,w8,w73,w30,w103],[w3,w314,w2,w8,w19,w73,w103],[w3,w267,w2,w8,w19,w189,w103],[w3,w4,w10,w8,w19,w189,w103],[w3,w314,w2,w8,w73,w103],[w3,w267,w2,w8,w189,w103],[w3,w4,w10,w8,w189,w103],[w14,w409,w3,w4,w8,w73,w103],[w3,w26,w2,w8,w189,w103],[w3,w395,w2,w8,w73,w103],[w3,w4,w28,w8,w189,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 127 [113013015483204932,2512845228646075355,12951723672597106222,13267898350804668307,12862855720755276731,10995705678734801051,3151317920867368440,9523753919401435410,9334707557294680900,15609262941126832523,4679496453454577905,4805695612623523643,13491442786202007611,13142050177976]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w256,w61,w3,w4,w8,w73,w103],[w3,w4,w408,w8,w19,w187,w103],[w3,w342,w2,w8,w19,w73,w103],[w256,w409,w3,w4,w8,w19,w103],[w3,w410,w2,w8,w19,w73,w103],[w3,w4,w2,w8,w73,w102,w103],[w3,w4,w2,w411,w8,w73,w103],[w3,w4,w2,w411,w8,w103],[w82,w127,w3,w2,w189,w103],[w3,w95,w4,w8,w189,w103],[w3,w4,w2,w8,w73,w370,w103],[w3,w4,w412,w2,w8,w189,w103],[w3,w4,w2,w8,w73,w245],[w3,w2,w8,w73,w187,w103,w277],[w188,w3,w2,w8,w189,w103,w277],[w3,w4,w2,w8,w73,w413,w103],[w131,w3,w2,w8,w73,w187,w103],[w131,w188,w3,w2,w8,w189,w103],[w3,w4,w408,w8,w73,w187,w103],[w143,w3,w4,w8,w73,w187,w103],[w143,w3,w4,w8,w189,w190,w103],[w3,w342,w2,w8,w73,w103],[w3,w4,w2,w8,w73,w402],[w256,w409,w3,w4,w8,w73,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 101 [14933363943459714015,4841277806220211167,4263549316961711115,1014510243085030328,10023089978817057067,2571996914573881739,3673462549038021416,17860345462316774507,16086280152371283008,12878921765742309807,13524606734935802178,16086290227722837899,7745016]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w3,w410,w2,w8,w73,w103],[w143,w188,w3,w4,w8,w189,w103],[w3,w4,w2,w8,w73,w414,w103],[w3,w4,w2,w8,w191,w73,w103],[w3,w4,w2,w415,w8,w103],[w3,w95,w4,w394,w8,w103],[w82,w83,w3,w4,w19,w243,w103],[w82,w325,w3,w4,w2,w19,w103],[w175,w3,w4,w174,w19,w103],[w175,w3,w95,w4,w19,w103],[w175,w3,w4,w2,w19,w117,w103],[w175,w3,w4,w244,w2,w19,w103],[w175,w3,w4,w2,w19,w195],[w175,w3,w4,w246,w2,w19],[w82,w3,w4,w174,w19,w117,w103],[w82,w3,w4,w244,w174,w19,w103],[w82,w3,w4,w174,w19,w195],[w82,w3,w4,w246,w174,w19],[w82,w3,w4,w174,w19,w247,w103],[w82,w248,w3,w4,w174,w19,w103],[w82,w3,w4,w174,w19,w103,w86],[w82,w3,w4,w174,w19,w103,w250],[w115,w82,w3,w4,w174,w19,w103],[w82,w3,w95,w4,w19,w117,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 114 [13923867482786114347,2779247880747356033,4270170296724597940,4463364150066353080,10055289889088056173,5971509294163234320,16213241343349400587,4818620969881088688,1247002286720326415,10055150263868461211,4256155573414655647,15908453248134767327,3312839389699493633,181]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w82,w3,w4,w246,w2,w19,w117],[w82,w3,w4,w2,w117,w247,w103],[w82,w248,w3,w4,w2,w117,w103],[w82,w3,w4,w2,w117,w103,w250],[w115,w82,w3,w4,w2,w117,w103],[w82,w193,w3,w4,w2,w19,w103],[w3,w4,w2,w8,w123,w103],[w82,w3,w4,w2,w44,w247,w103],[w82,w248,w3,w4,w2,w44,w103],[w82,w3,w4,w2,w44,w103,w250],[w115,w82,w3,w4,w2,w44,w103],[w82,w83,w3,w314,w19,w103],[w82,w194,w3,w4,w2,w19,w103],[w14,w416,w3,w4,w8,w19,w103],[w14,w417,w3,w240,w8,w19,w103],[w418,w3,w4,w10,w2,w19,w103],[w14,w417,w392,w3,w8,w19,w103],[w3,w95,w4,w8,w19,w245],[w3,w4,w2,w196,w19,w419],[w3,w95,w4,w8,w19,w419],[w3,w420,w4,w8,w19,w103],[w3,w4,w421,w2,w8,w19],[w3,w4,w2,w422,w8,w19],[w423,w3,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 74 [3314490812158202591,5471982261285810405,1640555775316784095,16465919714885839724,9368858420128783633,17739108015817834975,10586025361772100011,12358646739797464031,1369235230560326111,16999905291452238608]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w424,w3,w4,w174,w8,w19,w103],[w74,w3,w95,w174,w8,w19,w103],[w425,w3,w95,w4,w8,w19,w103],[w29,w3,w4,w174,w19,w117,w103],[w425,w3,w4,w2,w8,w117,w103],[w426,w3,w4,w174,w8,w19,w103],[w29,w3,w4,w244,w174,w19,w103],[w425,w3,w4,w244,w2,w8,w103],[w29,w3,w4,w174,w19,w103,w195],[w3,w4,w23,w174,w19,w195],[w29,w3,w4,w174,w19,w195],[w14,w3,w4,w174,w8,w19,w195],[w425,w3,w4,w2,w8,w19,w195],[w3,w4,w246,w23,w174,w19],[w29,w3,w4,w246,w174,w19],[w14,w3,w4,w246,w174,w8,w19],[w425,w3,w4,w246,w2,w8,w19],[w386,w3,w2,w8,w196,w19,w103],[w74,w29,w127,w3,w174,w19,w103],[w100,w118,w3,w196,w19,w103],[w29,w3,w427,w4,w174,w19,w103],[w325,w3,w4,w2,w196,w19,w103],[w3,w275,w4,w196,w19,w103],[w3,w428,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 89 [4254507310634766603,13243204337586342715,52277040863972889,13020154580646513483,14535843957557021108,16104962285881045441,3594913995202359633,12330401914351194972,11190120712847425638,278597122]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w3,w4,w2,w196,w19,w429],[w425,w3,w4,w174,w8,w117,w103],[w3,w314,w2,w196,w19,w103],[w3,w4,w327,w196,w19,w103],[w3,w4,w2,w430,w19,w103],[w3,w4,w2,w196,w19,w431],[w425,w3,w4,w244,w174,w8,w103],[w3,w4,w116,w196,w19,w245],[w425,w3,w4,w174,w8,w19,w195],[w3,w4,w432,w196,w19,w103],[w3,w4,w246,w119,w174,w19],[w425,w3,w4,w246,w174,w8,w19],[w386,w3,w2,w196,w19,w103],[w162,w3,w4,w2,w196,w19],[w74,w168,w3,w2,w196,w103],[w3,w433,w4,w8,w19,w103],[w3,w4,w2,w196,w172,w103],[w3,w4,w2,w196,w139,w103],[w3,w267,w174,w8,w19,w103],[w3,w329,w2,w8,w19,w245],[w3,w95,w4,w8,w19,w434],[w29,w3,w95,w4,w19,w117,w103],[w424,w3,w4,w2,w8,w19,w195],[w74,w3,w95,w2,w8,w19,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 126 [459982915895632640,13982334489613722160,7353083701811536437,8943105746141196512,16190943913336431003,10369802376453797808,3316938512093486590,796576434317130619,1734373744555311280,3034854096823771067,9993919318305373051,5414171251307162539,135243]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w14,w3,w95,w4,w8,w19,w195],[w100,w118,w3,w94,w19,w103],[w176,w3,w95,w4,w19,w103],[w325,w3,w4,w94,w2,w19,w103],[w197,w3,w4,w94,w2,w19,w103],[w3,w95,w8,w435,w19,w103],[w3,w275,w4,w94,w19,w103],[w3,w95,w4,w8,w19,w436],[w3,w95,w8,w117,w11,w103],[w3,w95,w4,w8,w19,w437],[w3,w95,w244,w8,w11,w103],[w424,w3,w95,w4,w8,w19,w195],[w3,w95,w8,w19,w11,w195],[w74,w3,w95,w8,w19,w195],[w3,w95,w246,w8,w19,w11],[w74,w3,w95,w246,w8,w19],[w3,w95,w13,w8,w11,w103],[w14,w3,w95,w8,w11,w103],[w14,w3,w94,w2,w8,w11,w103],[w100,w3,w95,w8,w19,w103],[w3,w95,w24,w8,w19,w103],[w438,w3,w94,w2,w19,w103],[w3,w95,w439,w8,w19,w103],[w3,w395,w95,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 191 [3723090638558802427,1277821194238583606,13020251897970371202,16999681287344513284,1058541488357552651,16999681289760322736,1233439499976841483,12682435680931942576,16213217093438410430,859039200264785408,13218322102053024025,8906179544831561232,1268321828104506235,8277346845105131019,5448006125049065744,1157713630284329139,13740483625948066993,11579662]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w3,w95,w4,w43,w19,w103],[w3,w440,w95,w8,w11,w103],[w424,w3,w95,w8,w11,w103],[w3,w95,w8,w441,w19,w103],[w3,w442,w4,w94,w19,w103],[w3,w95,w443,w8,w11,w103],[w74,w3,w95,w8,w19,w11,w103],[w74,w3,w95,w8,w11,w103],[w162,w3,w95,w4,w8,w19],[w9,w95,w8,w19,w11,w103],[w161,w95,w8,w19,w11,w103],[w3,w95,w36,w8,w11,w103],[w14,w3,w94,w2,w11,w103],[w3,w95,w8,w108,w11,w103],[w235,w3,w95,w8,w11,w103],[w3,w95,w8,w19,w376,w11],[w162,w3,w95,w8,w19,w11],[w74,w168,w3,w95,w8,w103],[w3,w4,w2,w444,w19,w103],[w3,w95,w4,w8,w172,w103],[w3,w95,w4,w8,w139,w103],[w438,w3,w95,w8,w19,w103],[w3,w95,w445,w8,w19,w103],[w3,w95,w198,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 297 [13744627145438350155,12734383903222731152,8897721538749992464,16999681877732821771,77089742541359371,1670254980165975728,1184423706638683825,39277857822739993,17332990466187654543,12966034880812060693,1963455508814236,155666224514330780,6849413591178679794,2369317729235773169,16972115021793472177,9288967850372566680,18354914372709190553,17345626110648080925,13187910847465334573,12713639667829255664,17343556156028128958,16999688850306588422,4543762652184353024,17357131378922075131,8007438141904842773,2227907432235860224,9851830065692004619,14010570807492145377,12758147902275714745,43641039400010000,16977703127758203883,4542346943]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w3,w275,w4,w8,w243,w103],[w3,w4,w2,w8,w243,w429],[w3,w4,w446,w2,w8,w103],[w3,w314,w2,w8,w243,w103],[w3,w4,w2,w8,w243,w431],[w29,w3,w4,w246,w2,w19,w117],[w176,w3,w4,w2,w19,w117,w103],[w118,w3,w4,w23,w19,w117,w103],[w162,w3,w4,w2,w8,w243],[w100,w3,w4,w2,w19,w117,w103],[w3,w76,w4,w8,w19,w243,w103],[w29,w3,w4,w2,w117,w247,w103],[w29,w248,w3,w4,w2,w117,w103],[w29,w3,w4,w2,w117,w103,w250],[w115,w29,w3,w4,w2,w117,w103],[w3,w4,w2,w209,w19,w245],[w3,w4,w246,w208,w8,w19],[w3,w4,w210,w8,w19,w195],[w3,w4,w246,w210,w8,w19],[w447,w4,w2,w209,w19,w103],[w447,w4,w2,w448,w19,w103],[w449,w4,w208,w8,w19,w103],[w449,w4,w210,w8,w19,w103],[w449,w4,w2,w8,w19,w450]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 65 [28728363199770726,16209191308678594662,836862492298771983,5416407958113368843,28793233599037515,16479404412067604003,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w3,w314,w2,w209,w19,w103],[w3,w4,w327,w209,w19,w103],[w3,w4,w2,w209,w19,w431],[w3,w4,w2,w209,w19,w451],[w3,w4,w210,w8,w19,w437],[w3,w4,w210,w8,w19,w450],[w199,w3,w4,w2,w19,w103],[w176,w3,w4,w244,w2,w19,w103],[w176,w3,w4,w2,w19,w103,w195],[w74,w29,w127,w3,w2,w19,w195],[w100,w118,w3,w8,w19,w245],[w176,w3,w4,w2,w19,w195],[w325,w3,w4,w2,w8,w19,w245],[w3,w76,w2,w8,w19,w195],[w100,w118,w3,w356,w8,w19],[w176,w3,w4,w246,w2,w19],[w325,w3,w4,w356,w2,w8,w19],[w118,w166,w3,w2,w8,w103],[w96,w118,w3,w8,w19,w103],[w14,w127,w3,w23,w11,w103],[w47,w127,w3,w2,w8,w11,w103],[w118,w3,w2,w52,w8,w11,w103],[w118,w3,w124,w19,w11,w103],[w22,w127,w3,w2,w108,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 170 [28748932245028966,2442284374940175139,17476800408750374811,16084719516269076282,2370615470075684722,8978682764315464091,3119669677695671057,13380790854330999475,12805838964923636667,13812628352832242689,4261451672119643151,13313680806999470382,830830270691874743,859039196492065598,17461896256770074894,1730190719842403357,3310753449780687793,13805553743164324755,12588006452728]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w235,w22,w127,w3,w2,w11,w103],[w325,w3,w2,w8,w19,w11,w103],[w14,w452,w3,w2,w8,w11,w103],[w386,w3,w2,w8,w453,w19,w103],[w74,w118,w324,w3,w8,w19,w103],[w74,w325,w3,w2,w8,w19,w103],[w118,w3,w2,w8,w102,w103],[w118,w3,w23,w8,w102,w103],[w100,w261,w3,w8,w19,w103],[w118,w261,w3,w8,w19,w103],[w100,w118,w3,w8,w19,w102,w103],[w100,w118,w3,w8,w102,w103],[w100,w118,w3,w170,w8,w103],[w100,w118,w3,w8,w19,w103,w86],[w100,w118,w3,w19,w103,w454],[w143,w100,w127,w3,w19,w103],[w325,w3,w4,w23,w19,w103],[w197,w3,w4,w23,w19,w103],[w176,w3,w427,w4,w2,w19,w103],[w29,w193,w3,w4,w2,w19,w103],[w455,w3,w4,w2,w8,w19,w103],[w3,w4,w2,w456,w8,w19,w103],[w3,w4,w2,w200,w8,w19,w103],[w457,w127,w3,w2,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 222 [8123010193361657725,10061127265315320088,4633625139551169665,14101026050424495883,12950119950560210424,4881465350291143555,10093608764947792187,4268020566893490911,3749297231639548849,4792638248418665580,4905460006330778292,3995501436710478684,10677455835956668451,1217216832216204459,16336829312834160991,13264143560485376946,7184884909504443106,13020665946327883323,16479430475664110516,10109256368401988545,12889617124994143628,13239651709755371802,14639827984918035116,11194177614316167627,11177452365229109727,33310082026254]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w3,w458,w4,w8,w19,w103],[w3,w4,w2,w201,w8,w19,w103],[w100,w361,w3,w8,w19,w103],[w3,w443,w2,w8,w102,w103],[w100,w3,w443,w21,w19,w103],[w459,w3,w4,w23,w19,w103],[w9,w4,w23,w2,w8,w19,w376],[w460,w4,w2,w8,w19,w103],[w461,w4,w2,w8,w19,w103],[w9,w4,w2,w209,w19,w103],[w9,w4,w210,w8,w19,w103],[w9,w4,w2,w20,w19,w103],[w9,w4,w212,w8,w19,w103],[w57,w161,w4,w2,w8,w11,w103],[w161,w4,w462,w2,w8,w19,w103],[w96,w161,w4,w2,w8,w19,w103],[w14,w161,w4,w23,w8,w11,w103],[w14,w161,w268,w2,w8,w11,w103],[w161,w4,w10,w2,w8,w11,w103],[w14,w161,w4,w2,w8,w189,w103],[w14,w17,w161,w4,w8,w103],[w14,w22,w161,w4,w2,w8,w103],[w161,w4,w2,w209,w19,w103],[w161,w4,w210,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 162 [7148307770832276299,9523753419945348707,1216732947062584340,13387457598232336817,16936648767477522110,1538482637523431601,13983970610459358545,198934811401650882,14645461899517882912,8213090265690013943,3312273456180028076,16109968704675974216,11498057040511575170,17419572475234279317,16118750277823042349,12806285681100716720,17320678114773900945,8659850899480967429,9171572669734058267,4583540908789534212,368096251]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w161,w4,w2,w20,w19,w103],[w161,w4,w212,w2,w8,w19,w103],[w161,w4,w212,w8,w19,w103],[w3,w4,w2,w8,w102,w11,w103],[w162,w100,w3,w4,w2,w8,w19],[w3,w342,w2,w8,w19,w11,w103],[w162,w57,w3,w4,w2,w8,w11],[w162,w3,w4,w462,w2,w8,w19],[w3,w4,w462,w21,w19,w103],[w14,w96,w3,w4,w8,w11,w103],[w96,w3,w4,w2,w8,w19,w376],[w162,w96,w3,w4,w2,w8,w19],[w96,w3,w4,w21,w19,w103],[w14,w96,w3,w4,w8,w19,w103],[w130,w3,w23,w19,w11,w103],[w140,w3,w4,w23,w19,w11,w103],[w15,w3,w4,w23,w19,w11,w103],[w15,w3,w4,w23,w11,w103],[w203,w3,w4,w23,w19,w103],[w162,w3,w4,w23,w21,w19],[w14,w3,w4,w23,w11,w39,w103],[w14,w79,w3,w4,w23,w11,w103],[w162,w14,w3,w4,w23,w8,w11],[w130,w3,w2,w8,w108,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 227 [4557124956949775346,14020268860606917008,1019818415076007720,16081793377366835679,3128606770775641601,14009458389087257311,1006979888804918455,12745639168126493420,3312691418917178153,5461577411905763672,17480772501757923883,11172088305302878253,12870183535488474683,17560163025357045187,4316750760425281581,6030919082264682254,2171314623307975435,2572595600661804415,16072828893842473695,17632035504691814546,798858942449068333,3310749352624054046,207073158964729145,17441890665274215210,3325098114191438372,1092635435542437691,11741494469851869730,1005018657657399855,17460211840598532748,1004506274949958532,10583348635743399916,5617557599036317172,146]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w235,w130,w3,w2,w8,w11,w103],[w15,w3,w4,w327,w8,w19,w103],[w3,w266,w2,w8,w19,w11,w103],[w15,w3,w266,w2,w8,w11,w103],[w162,w3,w329,w2,w8,w19],[w14,w3,w76,w8,w19,w11,w103],[w14,w3,w76,w8,w11,w103],[w162,w3,w76,w2,w8,w19],[w162,w3,w4,w2,w8,w60],[w14,w3,w4,w331,w8,w19,w103],[w14,w463,w3,w4,w8,w11,w103],[w14,w83,w3,w268,w8,w11,w103],[w3,w4,w2,w464,w8,w11,w103],[w47,w17,w3,w4,w8,w11,w103],[w3,w349,w8,w19,w11,w103],[w264,w3,w4,w2,w8,w19,w103],[w14,w3,w4,w124,w19,w11,w103],[w3,w314,w2,w52,w8,w11,w103],[w14,w465,w3,w2,w8,w11,w103],[w14,w17,w3,w268,w8,w11,w103],[w162,w14,w3,w268,w2,w8,w11],[w264,w3,w4,w2,w8,w11,w103],[w22,w3,w4,w2,w52,w11,w103],[w162,w3,w4,w10,w2,w8,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 107 [7858204736964234235,16285222024957579487,1969631762249555440,18157139358417393947,13434139804379475865,18045801534706540434,16091892237750583251,16082224685337041444,13744616674599432471,2697672328825670544,18352362778370481189,2656854956015567901,10583411805467631483,1007278955162368025,2657073537607720875,14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w162,w14,w3,w4,w2,w8,w189],[w14,w466,w3,w4,w8,w11,w103],[w14,w3,w4,w124,w8,w11,w103],[w14,w3,w4,w124,w11,w103],[w14,w17,w3,w4,w375,w8,w103],[w162,w14,w17,w3,w4,w8],[w160,w3,w4,w2,w8,w11,w103],[w162,w14,w22,w3,w4,w2,w8],[w207,w3,w4,w2,w19,w103],[w133,w3,w2,w8,w11,w16,w103],[w89,w3,w4,w8,w11,w16,w103],[w89,w3,w4,w8,w11,w98,w103],[w91,w3,w4,w2,w8,w16,w103],[w111,w3,w4,w2,w8,w11,w103],[w467,w3,w4,w2,w8,w19],[w3,w4,w2,w8,w19,w468],[w22,w3,w4,w208,w19,w103],[w3,w4,w2,w209,w19,w376],[w162,w3,w4,w2,w209,w19],[w3,w4,w210,w8,w19,w376],[w162,w3,w4,w210,w8,w19],[w211,w3,w4,w124,w19,w103],[w3,w4,w2,w20,w108,w11,w103],[w235,w3,w4,w2,w20,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 157 [1222546037782491871,14220277312328350751,846727250603609753,12824879107000891678,4818621374379978847,10583304290624003984,16111269856945974779,15000913947838814258,16072250929918456543,18100776123293103297,13977684237773183760,2157437219170679659,7765083102239645574,12381290342704418043,3665802681929135979,2738300844423365070,4307743560510212864,16198263940035959793,3827484085839785136,12967183064536055995,16313196677794560831,3030678714400502706,207126129056956895,16125470512974332926,1513089486887452050,5893654033854799]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w3,w4,w2,w20,w19,w376],[w162,w3,w4,w2,w20,w19],[w162,w3,w4,w212,w2,w8,w19],[w3,w4,w212,w8,w19,w376],[w162,w3,w4,w212,w8,w19],[w3,w4,w2,w8,w213,w11,w103],[w133,w22,w3,w2,w8,w11,w103],[w89,w22,w3,w4,w8,w11,w103],[w89,w17,w3,w4,w8,w11,w103],[w91,w22,w3,w4,w2,w8,w103],[w3,w4,w469,w8,w19,w103],[w74,w365,w3,w2,w8,w103],[w269,w166,w3,w2,w8,w103],[w74,w168,w3,w2,w470,w103],[w3,w4,w366,w471,w19,w103],[w74,w168,w3,w472,w8,w103],[w74,w473,w3,w2,w8,w103],[w166,w3,w366,w2,w8,w103],[w3,w4,w366,w8,w474,w19,w103],[w3,w4,w366,w8,w19,w44,w103],[w74,w166,w3,w2,w270,w8,w103],[w74,w271,w166,w3,w2,w8,w103],[w74,w166,w3,w2,w8,w21,w103],[w74,w168,w3,w23,w21,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 172 [1509074215591943883,2160805468901551657,8920330056653261792,10338279515920255947,10315792012231519159,9565731309538505463,9238253970457393111,9341274305840676655,12046552661016899767,15050902123794577277,17713184220869259499,13306804802612344621,13812900979113804258,1288664885389569535,1020928304521428523,16334852858585760369,8870714073079641872,11736118927897478267,3311412048650418866,1250362374829170490,2215402339643887883,60194]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w74,w168,w3,w2,w8,w274,w103],[w3,w4,w23,w274,w19,w103],[w74,w130,w3,w23,w19,w103],[w74,w15,w3,w4,w23,w19,w103],[w74,w475,w3,w2,w8,w19,w103],[w74,w130,w3,w2,w8,w19,w148],[w74,w130,w3,w299,w2,w8,w19],[w74,w3,w146,w2,w8,w19,w103],[w14,w476,w3,w4,w8,w19,w103],[w74,w29,w3,w240,w2,w19,w103],[w74,w3,w349,w8,w19,w103],[w3,w477,w4,w21,w19,w103],[w3,w275,w220,w8,w19,w103],[w100,w3,w275,w8,w19,w103],[w3,w275,w4,w8,w60,w103],[w3,w275,w4,w209,w19,w103],[w3,w275,w4,w448,w19,w103],[w3,w275,w341,w8,w19,w103],[w3,w477,w4,w478,w19,w103],[w3,w4,w276,w21,w19,w103],[w14,w3,w4,w276,w8,w103],[w479,w168,w3,w2,w8,w103],[w168,w3,w4,w2,w8,w102,w103],[w100,w157,w3,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 180 [1264257353517474527,11957491915463713109,16769310539898626273,13298866609840923218,16999681324251811448,11190120695780192441,12731870807667093774,828865956020642996,3918331515015635679,3459861875291894627,12731788344114545200,12758305542078474681,13021226695565971753,16191068592110746051,16072004613818069936,12948046529376271010,1203500004572839600,7728523872571405024,11182645763510082226,25928415]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w100,w168,w3,w2,w8,w102,w103],[w168,w3,w2,w8,w102,w103],[w100,w168,w3,w21,w19,w103],[w14,w100,w168,w3,w8,w103],[w168,w3,w342,w2,w8,w103],[w3,w169,w4,w23,w19,w103],[w15,w168,w3,w4,w23,w103],[w3,w2,w8,w102,w103,w277],[w100,w3,w21,w19,w103,w277],[w3,w4,w480,w21,w19,w103],[w481,w3,w4,w21,w19,w103],[w100,w3,w219,w8,w19,w103],[w3,w4,w23,w21,w172,w103],[w130,w3,w4,w2,w8,w172,w103],[w3,w329,w2,w8,w172,w103],[w3,w76,w2,w8,w172,w103],[w3,w2,w220,w8,w139,w103],[w100,w3,w2,w8,w139,w103],[w3,w4,w23,w21,w139,w103],[w130,w3,w4,w2,w8,w139,w103],[w131,w3,w2,w8,w102,w103],[w131,w100,w3,w21,w19,w103],[w3,w4,w23,w97,w19,w103],[w482,w3,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 393 [14568565904804483807,11109808594997742360,13741693252490277041,13415643566973185712,3313983980082224907,14623766382513949642,12735826501284129553,796731073855884064,1012066518278308024,3326771307022642155,12829360208109870113,14623383750586344784,795765702574148363,12735826462338884319,7786208380889008928,2374154647443607083,2644933394643028779,3310752419116794079,11173724292861440762,11176168136073790107,5425442318669908753,10077995078831552945,10032653223964326795,3921458657988174900,10055309748566319971,2662808114656309985,13553219930803867275,18136243689687142623,3110745954298111517,8002381434656330052,859039420148267466,805564559490330894,15122853816972110916,797448493160641213,1052736964503743243,16077321524353294315,816028878688555442,13094249720936706273,12976142026859683318,13169738536339814070,13950763160698756594,16071955183690518039,16107984285856829874,12889129638935704033,3323085538723412146,1319363149536791435,12837710982699700014,3797391328822377267,2605423371]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w154,w3,w4,w23,w19,w103],[w130,w3,w23,w220,w19,w103],[w483,w3,w4,w23,w19,w103],[w15,w3,w4,w23,w220,w19,w103],[w3,w4,w23,w21,w19,w102,w103],[w155,w4,w23,w2,w8,w102,w103],[w279,w3,w2,w8,w102,w103],[w3,w4,w23,w21,w102,w103],[w144,w3,w4,w23,w2,w8,w102],[w3,w4,w23,w170,w21,w103],[w100,w279,w3,w21,w19,w103],[w3,w4,w23,w113,w19,w103],[w100,w130,w3,w23,w19,w103],[w15,w100,w3,w4,w23,w19,w103],[w3,w4,w2,w170,w8,w102,w103],[w100,w3,w4,w21,w19,w102,w103],[w144,w100,w3,w4,w2,w8,w19],[w100,w155,w4,w2,w8,w102,w103],[w100,w3,w4,w21,w102,w103],[w144,w100,w3,w4,w2,w8,w102],[w3,w4,w2,w8,w102,w247,w103],[w248,w3,w4,w2,w8,w102,w103],[w282,w4,w2,w8,w19,w102,w103],[w155,w4,w2,w8,w19,w102,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 318 [12731880334997945468,12731970382332539364,1781369540485387193,1418931007859135409,12950298312899223485,4304609167859562675,12775355279925554187,16092965515319515568,3313544175445391026,12889074869625610107,16073636439005424664,11246028240128513028,12770946023605908191,15869342693779516926,3310454382745804764,12732163427589612001,3311185018999779608,3314001574003162059,1503929794137612273,16279364334312435188,2212306114944503985,13381243116861907355,4256434609177541040,6133366924261962043,12948195359430742961,1014384737016032755,17382506682394129119,1781371225659665197,17776516949085338427,12948095999684852698,7490528564774351041,17492789145216160696,2063456855255932007,6642232983130422027,2087224616731991947,4818782529467375611,15859358876058861050,14042007094984630033,14826903035274755864,1418881872078581245,13385506487409615583,18379998959851059379,12406853683678004269,13923867484159723972,6569974281699980483]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w3,w342,w2,w8,w19,w102,w103],[w3,w4,w2,w8,w102,w103,w250],[w115,w3,w4,w2,w8,w102,w103],[w3,w4,w2,w8,w19,w283,w102],[w144,w3,w4,w2,w8,w19,w102],[w282,w4,w2,w8,w102,w103],[w3,w4,w2,w8,w102,w484,w103],[w155,w3,w4,w2,w8,w102,w103],[w155,w4,w2,w8,w102,w103],[w3,w4,w2,w8,w102,w103,w86],[w3,w342,w2,w8,w102,w103],[w3,w4,w2,w102,w103,w454],[w143,w3,w4,w8,w102,w103],[w3,w4,w2,w8,w283,w102],[w3,w4,w2,w8,w102,w103,w485],[w144,w3,w4,w2,w8,w102,w103],[w144,w3,w4,w2,w8,w102],[w100,w3,w4,w170,w21,w19,w103],[w100,w3,w4,w170,w21,w103],[w100,w3,w4,w113,w19,w103],[w100,w3,w4,w21,w19,w247,w103],[w100,w248,w3,w4,w21,w19,w103],[w100,w3,w4,w21,w19,w103,w86],[w100,w130,w3,w4,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 281 [4475998264250548404,13604729829168701403,14325320252805478085,13608871062892103878,2513004391474093532,13005534612417125440,16077056782819736451,3311503483228517074,6714293953105289021,18262905047416955359,16086370721241999933,7812861532922836690,4806104706860189684,3103229406702420296,12948889834219363548,12759455186296159922,14145732264800762754,3164638742851744443,10156376587502496683,12879928486373282527,16099274597453969074,11393533944594647506,2373417754727149748,3151725869532130062,1359943249007140651,2399851957224680952,12731970383645561567,1017482422056201715,11249942250405107327,4255357052648152123,13946305603169399179,3183465578495073309,15195089264973497055,10077995882641459999,1782760106500350347,11270812993203658555,16641115280900045601,17387546876795894546,15890388059750612525,4404949192255938909,2471963759575683553,5103432799167115]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w15,w100,w3,w4,w19,w103],[w100,w3,w4,w21,w19,w103,w250],[w115,w100,w3,w4,w21,w19,w103],[w100,w78,w3,w8,w19,w103],[w14,w100,w3,w4,w19,w39,w103],[w100,w3,w314,w8,w19,w103],[w14,w79,w100,w3,w4,w19,w103],[w100,w486,w3,w8,w19,w103],[w222,w3,w4,w2,w8,w19,w103],[w3,w4,w23,w21,w19,w419],[w3,w4,w487,w23,w19,w103],[w488,w3,w4,w2,w8,w103],[w489,w3,w4,w23,w19,w103],[w130,w3,w4,w23,w19,w490,w103],[w140,w3,w4,w19,w490,w103],[w15,w3,w4,w23,w490,w103],[w491,w3,w4,w23,w19,w103],[w3,w341,w23,w21,w19,w103],[w3,w342,w23,w21,w19,w103],[w3,w4,w23,w21,w19,w492],[w57,w3,w295,w2,w8,w103],[w3,w4,w23,w493,w19,w103],[w57,w140,w3,w4,w19,w103],[w494,w4,w2,w8,w19,w495]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 270 [9653570650781377247,16347829027738149599,17343557943050875832,2159979386439158829,3310341579596816334,1097507617287364602,16099517520745794322,4262571483959901665,12860938767509977996,13529392182939487091,13487846435819760571,7185403243058749373,4955017209444703803,1016045238795236788,5439262808433799835,12733172631757066571,13020766663223850160,1034085573588404169,13380398662268165707,4317638174488781753,816571258079276011,1011967666063928123,12732718149592156987,5439273846550999219,5407428051277552459,16256670065661614923,11190050462216616370,5425567049378892555,795892615625105819,1074986006012316491,5425567048446524301,13020100834459210209,11212567992076138932,2731956941962827]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w3,w342,w10,w8,w19,w103],[w3,w295,w23,w21,w19,w103],[w14,w3,w295,w23,w8,w103],[w3,w403,w23,w21,w19,w103],[w3,w4,w23,w34,w19,w103],[w496,w130,w3,w4,w23,w19,w103],[w15,w496,w3,w4,w23,w103],[w3,w4,w23,w223,w19,w103],[w130,w3,w297,w4,w23,w19,w103],[w130,w3,w4,w23,w113,w19,w103],[w130,w3,w4,w113,w19,w103],[w130,w3,w4,w23,w19,w149,w103],[w3,w4,w23,w19,w149,w103],[w130,w3,w4,w298,w23,w19,w103],[w130,w3,w4,w23,w19,w103,w148],[w130,w3,w4,w23,w19,w148],[w130,w3,w4,w299,w23,w19],[w130,w3,w4,w23,w19,w247,w103],[w130,w248,w3,w4,w23,w19,w103],[w130,w3,w4,w23,w19,w103,w86],[w130,w3,w4,w23,w19,w103,w250],[w115,w130,w3,w4,w23,w19,w103],[w140,w3,w4,w497,w23,w19,w103],[w3,w4,w497,w23,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 277 [14103502390238989131,796613438762565305,16347797520594440507,12732714857430692795,12731879413163212478,2215412316847194047,13741521160968551214,802682730297866691,16348043812440574779,2355586904817865260,16703497739152646879,6129763357585962160,17459130891234089739,12809097108126555693,2401460632376499987,17442787960065745631,17500744125575790125,17578358084247432689,2571901811017322269,16078642310265873119,8011329735635576050,3543754502946551071,4268098677692560079,17442317309425409826,18208639474670214432,16082105748347887405,16135885031821603858,16946465828651279090,12883614549682391282,5705482539160800040,7636049478514423986,17482742797255963359,17415188797828816870,15155160368607993681,17500808914166288917,7850093898707902711,13101554310770651871,17461882999006763192,145940269]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w140,w3,w4,w23,w19,w37,w103],[w3,w4,w23,w19,w37,w103],[w140,w3,w4,w23,w19,w103,w224],[w140,w3,w4,w23,w19,w103,w86],[w498,w15,w3,w4,w23,w19,w103],[w15,w3,w4,w146,w23,w19,w103],[w3,w4,w146,w23,w19,w103],[w203,w15,w3,w4,w23,w19,w103],[w15,w3,w266,w4,w23,w19,w103],[w15,w3,w4,w23,w34,w19,w103],[w491,w15,w3,w4,w23,w19,w103],[w3,w4,w23,w147,w19,w103],[w14,w3,w4,w240,w23,w19,w103],[w3,w2,w499,w8,w19,w103],[w225,w3,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w149,w148],[w3,w4,w299,w2,w8,w19,w149],[w3,w4,w2,w8,w149,w247,w103],[w248,w3,w4,w2,w8,w149,w103],[w3,w4,w2,w8,w149,w103,w250],[w115,w3,w4,w2,w8,w149,w103],[w500,w3,w4,w299,w2,w8,w19],[w151,w3,w4,w2,w8,w19,w103],[w130,w3,w198,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 130 [13387443271521090363,795767189955018430,4317803104188435285,2243062129298436575,803579031175283637,17509764393835885279,17501640359790370641,16080281548856942554,17442200923231952899,18001082340794439197,16108863429005208356,12785450321253020562,16999838577429899715,13065471049790054155,13023242089590304446,1030091890792842308,14263708501002532019,16130626325750931203,18154537707000167153,31825160032045]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w498,w3,w146,w2,w8,w19,w103],[w203,w3,w266,w2,w8,w19,w103],[w226,w3,w4,w2,w8,w19,w103],[w3,w4,w10,w8,w493,w19,w103],[w269,w463,w3,w4,w8,w19,w103],[w49,w3,w267,w4,w2,w19,w103],[w14,w501,w3,w4,w8,w19,w103],[w14,w502,w3,w4,w8,w19,w103],[w503,w3,w4,w2,w19,w39,w103],[w3,w504,w2,w8,w19,w103],[w3,w4,w505,w2,w8,w19,w103],[w3,w267,w208,w8,w19,w103],[w506,w3,w4,w50,w8,w19,w103],[w507,w3,w267,w2,w8,w19,w103],[w3,w342,w2,w25,w19,w103],[w3,w4,w508,w8,w19,w103],[w3,w4,w10,w508,w8,w19,w103],[w3,w4,w2,w8,w509,w103],[w3,w4,w2,w8,w510,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 404) (nx := stop_x_5) (decHints stop_P 65 [17428890014471816159,1246172637012533789,4295054917975194037,7160920268288189891,13015648579866637494,4270169684180681394,3117248792118153905,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ (stop_d_6_3 ++ stop_d_6_4))) ++ ((stop_d_6_5 ++ (stop_d_6_6 ++ stop_d_6_7)) ++ (stop_d_6_8 ++ (stop_d_6_9 ++ stop_d_6_10)))) ++ (((stop_d_6_11 ++ (stop_d_6_12 ++ stop_d_6_13)) ++ (stop_d_6_14 ++ (stop_d_6_15 ++ stop_d_6_16))) ++ ((stop_d_6_17 ++ (stop_d_6_18 ++ stop_d_6_19)) ++ (stop_d_6_20 ++ (stop_d_6_21 ++ stop_d_6_22))))) ++ ((((stop_d_6_23 ++ (stop_d_6_24 ++ stop_d_6_25)) ++ (stop_d_6_26 ++ (stop_d_6_27 ++ stop_d_6_28))) ++ ((stop_d_6_29 ++ (stop_d_6_30 ++ stop_d_6_31)) ++ (stop_d_6_32 ++ (stop_d_6_33 ++ stop_d_6_34)))) ++ (((stop_d_6_35 ++ (stop_d_6_36 ++ stop_d_6_37)) ++ (stop_d_6_38 ++ (stop_d_6_39 ++ stop_d_6_40))) ++ ((stop_d_6_41 ++ (stop_d_6_42 ++ stop_d_6_43)) ++ (stop_d_6_44 ++ (stop_d_6_45 ++ stop_d_6_46))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 stop_l_6_4))) (LevelN_append (LevelN_append stop_l_6_5 (LevelN_append stop_l_6_6 stop_l_6_7)) (LevelN_append stop_l_6_8 (LevelN_append stop_l_6_9 stop_l_6_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_11 (LevelN_append stop_l_6_12 stop_l_6_13)) (LevelN_append stop_l_6_14 (LevelN_append stop_l_6_15 stop_l_6_16))) (LevelN_append (LevelN_append stop_l_6_17 (LevelN_append stop_l_6_18 stop_l_6_19)) (LevelN_append stop_l_6_20 (LevelN_append stop_l_6_21 stop_l_6_22))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_23 (LevelN_append stop_l_6_24 stop_l_6_25)) (LevelN_append stop_l_6_26 (LevelN_append stop_l_6_27 stop_l_6_28))) (LevelN_append (LevelN_append stop_l_6_29 (LevelN_append stop_l_6_30 stop_l_6_31)) (LevelN_append stop_l_6_32 (LevelN_append stop_l_6_33 stop_l_6_34)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_35 (LevelN_append stop_l_6_36 stop_l_6_37)) (LevelN_append stop_l_6_38 (LevelN_append stop_l_6_39 stop_l_6_40))) (LevelN_append (LevelN_append stop_l_6_41 (LevelN_append stop_l_6_42 stop_l_6_43)) (LevelN_append stop_l_6_44 (LevelN_append stop_l_6_45 stop_l_6_46))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 1123 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w118,w110,w4,w8,w19,w103,w86],[w156,w4,w2,w8,w19,w103,w86],[w357,w4,w2,w8,w19,w103,w86],[w4,w2,w8,w19,w364,w103,w86],[w269,w4,w2,w8,w19,w103,w86],[w511,w110,w4,w2,w8,w19,w86],[w110,w4,w178,w8,w19,w103,w86],[w110,w4,w2,w8,w19,w11,w103,w86],[w110,w2,w8,w19,w11,w103,w86],[w74,w110,w2,w8,w19,w103,w86],[w131,w110,w4,w2,w8,w19,w86],[w110,w4,w8,w21,w19,w103,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 511 [13145813297392966502,3127451932237434471,7113357756006820022,12877118198149330475,5412002850363100004,5466011141495643099,3109729217471728715,5432102780358931126,13135675677006410623,16081874793858590196,8956510992580474325,14684937545338723531,7904299460878005430,16090319602905910828,13149239583267580992,13565087330552145083,9033647377163380663,6658491527255048415,16635587954942348843,10050870116391543216,8892038038051081035,13239975658302737910,14392856533789756861,5433077729496782020,1021311851311123403,3110823287398972854,14302140176248234678,14336764588994704998,6998433839761483958,13747438570906984235,16585369787069557863,14272459704011765680,10028317206622941633,3168271769297423915,10055178099902074670,15068810961088133901,7794333418668604336,8932888515290540827,13679136018710342443,13238259704430403426,4681405718718496446,8060735165573098619,14392518271044872117,13310309249815013297,8434664547925802455,15983237126627732347,12804228188821047229,12745951873541980610,12804211696147018423,13312027790531542722,13681322929440338151,7117590355338900151,3102537825433475884,8867072593073993259,13411485679317332159,13679323995926870962,13486893243438380722,12879682200063357775,12763126429194588658,10037225592901976523,15352191587050708749,16768696815153258123,15616429078281529840,2015570904612993200,23947]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w29,w110,w4,w8,w19,w103,w86],[w110,w4,w8,w19,w30,w103,w86],[w14,w110,w4,w8,w19,w103,w86],[w143,w110,w4,w2,w8,w19,w86],[w143,w110,w4,w8,w19,w86],[w110,w4,w2,w8,w19,w39,w103,w86],[w143,w81,w4,w2,w8,w19,w86],[w115,w110,w4,w2,w8,w19,w86],[w4,w2,w178,w8,w179,w19,w103,w86],[w118,w4,w2,w8,w179,w19,w103,w86],[w4,w2,w178,w8,w19,w11,w103,w86],[w131,w4,w2,w178,w8,w19,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 478 [10020061353103863654,13145742768379848315,12925576183465534648,7384631852674824376,8892553862601111179,12804224941826360774,13679612188484878567,15985447376462600119,1293632288698382256,1973058341202262797,2262631541521148854,7043267783256241761,13537097889325277622,7914719449288904571,15793238976963659387,1039046369984933302,17358592720555718283,3199445226499995219,15114837714520842028,7473313879699454816,15809564773288302203,1294241677049985974,1294236682009929910,17921665586959289643,1294358133876438743,3137648921453486367,3133341146241903499,8902452609079750943,12763055186108293003,13744067656119161335,1294465885797859014,16089985069488032556,13527600402034506213,6980435300160790004,14173336411418901433,1006196491997110481,6980346518082141110,16121685260482294459,14480405116768467808,1060050137129902303,12882032600972419295,13238246109658723015,13236852706980067570,13237222226005509736,8897736187010219703,8865600982666214171,8897725215177555758,10024040302825566495,14168266479132969931,10073368516872598513,13153827167718388895,14679218535553314664,17035740122135114161,14429489354332118203,17717085690307260865,4558473776411503537,13411469187230708407,13827704228251824619,13513890380776173819,11672125962672322367,13520358829626892171,11129001393003]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w131,w2,w178,w8,w19,w86],[w4,w23,w2,w179,w19,w103,w86],[w4,w313,w2,w8,w19,w103,w86],[w242,w4,w2,w8,w19,w103,w86],[w4,w2,w178,w8,w19,w39,w103,w86],[w14,w4,w2,w8,w179,w19,w103,w86],[w143,w4,w2,w8,w179,w19,w86],[w115,w4,w2,w178,w8,w19,w86],[w4,w2,w183,w19,w103,w86],[w4,w116,w2,w8,w19,w103,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 467 [13520364297221971899,8357475017874864399,8355197361155448763,18023155617014263739,17423215038614715297,14357399869153131425,13411469807534066609,18138844657446839035,17423215052738731120,4555944143753551777,10012521717017053943,5443597592132450479,13311722126305037131,14443289258536951288,13501613500982680753,5120014087656016779,13309493898872835515,12810690198401261048,13597700693677205684,14825205777193612476,1005644975170137186,16084873140887079879,12805359348837936240,14648832020497242987,1021397765250108363,13190845726044445627,13506563476209514427,1133514088133696525,2159211849620454327,14685090271027051305,16101478930047593244,13015275155531282065,16649228202524741116,10055354668114766955,16107999467997530924,5330800093124229877,16092482649401822091,13524784170648468064,975904950474214248,5329060073807179999,17671961471155682235,6049111399256024845,17494020738895322811,17717006970535263091,8865607717556961740,6769138117764427983,16284654785774276479,17417407061645245983,13961916302045752435,5472639617967766449,12686406177608699691,14684300976911359474,14684984498994548523,2021495132017965852,10024092602704006428,5605797696184749003,17527952349833432011,16145347322517131008,13142262121105404914,13599951368260117179,8870766821338237796,12881075780202488246,13032491996932754541,7473296288325274476,7836142263853469643,7266109087640677391,6658491513948014303]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w4,w116,w8,w19,w103,w86],[w4,w2,w8,w19,w73,w103,w86],[w4,w2,w8,w73,w103,w86],[w82,w127,w4,w2,w19,w103,w86],[w82,w4,w2,w8,w19,w11,w103,w86],[w131,w82,w4,w2,w8,w19,w86],[w131,w82,w2,w8,w19,w86],[w82,w83,w4,w2,w19,w103,w86],[w82,w4,w2,w8,w19,w30,w103,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 484 [10073230526545836982,8875233798777997023,14644050066566369227,13032492361525759787,14662427043492133052,13904524418743691599,495267650276671734,17644176300150930616,13032494542400970644,17849939400478933240,1135179493183048457,7778489232830469372,2305028593675926571,14677987357482942407,13598829974143769711,17358241519725821112,18229951153276976241,13672877821582098190,14181779919269249741,15184927087836327876,3128861224683224244,14100537320390118396,12911587018760997631,16121633204355251384,18022838067602960662,13598816092443950027,14185411786330389688,14667040412732059135,18208530344015887819,3674901850374339634,12745948583797164843,13155259900936351227,10055178000811998396,12880227557931463135,13020433376627900658,11469466671149609442,11664287154711216817,12817081729820617714,14750062598472384452,14822117899255127039,13525080149769503410,9222261716320563426,17248218889330868917,13308897356657929003,7740327849239757494,13487079306679823403,14031161134628416299,13817813586223952575,13598819390163450043,13598107990302588338,14655543025388466877,2245997689898317359,13564608965906710471,16114431626582934514,18209794626242265077,18430470627253329762,3414569304206592842,13127935240903523510,13195472127373605052,13127935240909341691,8213642941109682120,6771365136403004479,495229626575702863,14666970036517922993,17922285552380133323,13522354726759205824,12181663800931093387,17848273060289809339,7776726768853654314,13819502988509634556,4044]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w143,w82,w4,w2,w8,w19,w86],[w14,w417,w4,w8,w19,w103,w86],[w143,w417,w4,w8,w19,w86],[w115,w82,w4,w2,w8,w19,w86],[w279,w4,w2,w8,w19,w103,w86],[w118,w4,w2,w8,w196,w19,w103,w86],[w118,w4,w2,w196,w19,w103,w86],[w4,w2,w196,w19,w103,w86],[w118,w4,w94,w2,w8,w19,w103,w86],[w118,w4,w94,w2,w19,w103,w86],[w95,w4,w2,w8,w19,w103,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 507 [14678020299400354860,13526768999445213634,18207205277585766587,7760195640234523579,18211267526652826079,14679120952885748191,6048593452294193858,13528750262910172043,13529927360716210123,18139287370069950238,13144810291482835717,13482468994337979326,13527422315651603387,12709082307704369247,12741544386861154555,12811529040519999938,12811529053404901835,2021424696184139986,944746698750496139,1012496325300739853,12875895844562079004,12974636356024709816,10017686382550122738,4679345063459337231,16284948907740426255,13699717940437299679,10087185723820847794,13744927568445882847,2233906296223037374,13699917015068434942,13699917045678531057,2300209301364535729,14852814388408818174,13309473697992532479,16941400456590012260,15801739300973517643,13743192618815998939,5470481889346761918,16090027133869919100,17765405472236287270,17651414222224388717,13237903871898185206,7435385150304548460,8897823919874990623,7070385771896597430,13785348887552796383,15905794375690353595,3443982385226315700,2286645038479555511,15338341915789753266,16097680347821931364,2447180771315464641,8285704899438031391,2449028147007310795,14689606978023443403,8284141862507388795,7923593634429841951,17765412105969093602,8283288355667898989,3953991474112606438,17729279712346551904,13503964002344373005,12744921281177020598,5412424857919322976,7040950424606329614,5507254468962212827,7473642817905831756,16962726956407671739,5475284167463990454,13128958245583901430,23655]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w95,w4,w8,w19,w103,w86],[w4,w2,w8,w19,w243,w103,w86],[w211,w4,w2,w8,w19,w103,w86],[w118,w4,w2,w8,w19,w245,w86],[w118,w127,w4,w2,w8,w19,w103,w86],[w118,w4,w2,w8,w19,w11,w103,w86],[w118,w2,w8,w19,w11,w103,w86],[w74,w118,w2,w8,w19,w103,w86],[w131,w118,w4,w2,w8,w19,w86],[w118,w4,w23,w8,w19,w103,w86],[w29,w127,w4,w2,w19,w103,w86],[w143,w118,w4,w2,w8,w19,w86],[w118,w4,w2,w8,w19,w39,w103,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 522 [13135701174462933942,2098103894395317095,10055213962491000395,10033208473591737163,16108121337033047743,13632268335305766353,5425433426292686516,11478314206264637151,13245614183426487474,3387548251997798068,10168554111771595504,13695300760522988411,8870791303450029559,17851341745569009422,16211500564892837600,3183054469241469819,7550212273223793627,5434917710373545659,6981361018348648159,16132164406512901083,7913351673986903862,7333684755854921486,2801069720582365115,7925815135155527157,3201415497022958595,13149239239590555436,3417157956075446123,15329321659291564908,13169358797340538036,10168553149698940408,17849663912322800411,967727994032058733,8872654017763931835,13129927966127287163,12805899510919706545,8926406829767837617,7922326253786580703,6083791067315862340,1006475058610048891,16132166260909571003,2052440267245548513,16945685833338043164,12804216661903899515,10050874347950763719,1043675093316603515,16121512701917379468,6781848999570158817,3110758070187994972,13527559966049680267,7763045732960362379,12879084080711085243,18139300898949045755,7389118565897178050,7473384166653348685,7111437596779228942,10045199497874039263,7473652873022040246,10086671159008389302,13329325448868161462,13897843172673530667,2021302852285938868,15122810944122642363,8788668826496727998,1005406286770047883,12883615158242360140,2025614547006315373,7773739684833910715,7368441365077743227,17352896471034099007,3183031970584816925,15455081909580491823,14684952766671382448,17789483332097797355,194]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w14,w127,w4,w2,w8,w19,w103,w86],[w143,w127,w4,w2,w8,w19,w86],[w115,w118,w4,w2,w8,w19,w86],[w74,w4,w2,w8,w11,w103,w86],[w4,w23,w2,w8,w19,w11,w103,w86],[w4,w2,w8,w21,w19,w11,w103,w86],[w29,w4,w2,w8,w19,w11,w103,w86],[w14,w4,w2,w8,w11,w103,w86],[w4,w327,w2,w8,w19,w11,w103,w86],[w4,w327,w2,w8,w19,w103,w86],[w4,w2,w8,w19,w11,w16,w103,w86],[w211,w4,w2,w8,w19,w11,w103,w86],[w22,w4,w2,w8,w19,w11,w103,w86],[w4,w2,w8,w19,w93,w11,w103],[w4,w2,w8,w19,w93,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 492 [15326417259489320779,2737822306673618016,3176565991196793900,12818573542799098463,17749800207965998782,7836790138173410333,6856157293910671839,13308804492157122226,6856155661816036280,6866788207199304626,3242061731529409506,6985610491791617147,13560158596714330038,18311490861230928119,12806608825737771995,1953290634510858167,7924004088254835835,14048904575182601089,12879084035656920955,13900007060720955832,12745671498227953856,14317155209740994230,877953432453826238,12772185985717574427,17428731817404709041,1438352227985966772,2518841163017571723,1035253347830395359,789413679542563295,2002911535294968287,17428873104649286111,1138088053345533116,16136148924772589046,207107424709898854,16103583555399842993,14656522918487650529,18316082217114158815,12879093935655305261,7925123419169403313,868084684866391472,2160522463221349307,17035969961561627438,13964451894517238796,17035969961565105649,207144056154426380,13679597795679514822,8083393702995804849,7915079505619434966,5433236050369256475,15808116806902336459,5497889859651906779,15984091445224136669,8919367819853682285,207089838697871119,13190937952870407273,3312132598124117702,17013628652026781632,17789490869689060459,17299135275988676653,2390835768603646944,2170161894666647231,18169612153842491388,18176860147718230751,7922928916457455055,14186553170302078052,206989858312208590,8605798426826780152,13145437107588492300,14128600410176186079,17428662625749749440,5484834977104314562,931152260315749132,1648273611958455532,1107322377454034425,931310590132877759,16131645336721493228,1359838651364537346,14370414745950957046,17975800351574203916,905555558132590445,4389897191805479966,12]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w4,w366,w2,w8,w19,w103,w86],[w74,w4,w2,w8,w21,w19,w103,w86],[w4,w219,w2,w8,w19,w86],[w4,w2,w8,w139,w86],[w131,w4,w23,w2,w8,w19,w86],[w131,w4,w2,w8,w21,w19,w86],[w131,w29,w4,w2,w8,w19,w86],[w4,w2,w220,w8,w19,w103,w86],[w100,w4,w2,w8,w19,w103,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 457 [13149309332109335579,7471951979497174635,15793046796151666203,2190922839336731846,12877416942965583375,13311714776845253820,13309420500073444027,18283411757699133126,13520364343084374928,16725801352944031455,7269588178842345403,1760334407651824351,13956917761117685471,11670693537126507490,17204844324047849183,12785142919039673025,17507144654149509599,17429708882103951191,9718559286008930137,16340152027160240567,12882743291975873717,16098319963100411064,4066175112795435042,2519699807179344875,17920585028644604715,12967516698676257325,13308488242437091816,4569899679160673016,13484607152705681585,1133521690185805707,13598826949300714429,17493721896126996732,18023230829581249632,3615817452921782829,11669328775396102060,11669589900868176827,17496381184060039115,17923119319218425672,13502062227385727898,5256984356399222715,13487261579833905003,13525096599702921147,12812568251778624700,14964408427042552759,13527601816304071354,10519204458280705835,17492767888354656107,13553266125214288866,13528038931494534331,3439496378849157883,13145496464543146750,5921655066996945380,10024110193498972043,17428679095302704059,14461847568171251891,10236106654101648066,13023786412084760203,5426101641650814132,3106090984510573355,1957706782176322271,15842303454076459803,17738319284604259371,5106883151243472413,3126111608263062201,10055134089016227935,17490770058546550495,10021404154982769453,9652787261590940459,1902924768684939]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w4,w2,w8,w19,w490,w103,w86],[w57,w4,w2,w8,w19,w103,w86],[w344,w4,w23,w2,w8,w19,w86],[w4,w23,w21,w19,w103,w86],[w4,w23,w2,w19,w39,w103,w86],[w14,w4,w23,w8,w19,w103,w86],[w143,w4,w23,w2,w8,w19,w86],[w143,w4,w23,w8,w19,w86],[w115,w4,w23,w2,w8,w19,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 502 [1440798605537566507,13240229625100087526,16941217002860254206,13668687328962494238,14181480852106425037,16108051280347993076,5427732496348656690,12745966214639051958,17631844074652548532,13309472499326705427,1437181206030148788,5425583332422052683,16090037051775667163,10037154629092162198,5432665755945225099,3183002514902215755,13021234951269081647,13023582516172099438,13019962458428356596,16974961933007510712,10055262520450003119,15807506749167810991,16954903929750236656,14664615340675661771,13113179518480899915,13599519433353448427,3445518545589154012,14686503164701629618,14682629782302588875,8645274811795910635,12867310883843259231,2002917746035045591,17000223191438650139,14749531435874300223,13821287766148693681,16955246603197002935,2002724565787843819,2519322771347266742,13528456745561427814,17033095796619656046,13145654030823771846,6660462023604780910,13669213986710800566,7923153090174565812,13144806327994726057,7718075088968050875,15114695166178801275,16962726689725243600,15059209752016675030,15801844347278420918,13124321327218769739,16570076802749754215,17921147494664735627,1440791111546931994,5414163192946092939,1437969069126651149,17451250441872428011,16939151665589340962,6052010292559023947,3209918631269699563,3665732095145880651,16954895008722053997,17853593497905351659,16947940387960384290,16999761611498976735,16941393818302540667,14064177276269833260,15059683900333694699,36695019]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w204,w4,w2,w8,w19,w103,w86],[w130,w4,w2,w8,w19,w103,w86],[w15,w4,w2,w8,w19,w103,w86],[w115,w4,w2,w8,w21,w19,w86],[w4,w329,w2,w8,w19,w103,w86],[w76,w4,w2,w8,w19,w103,w86],[w4,w2,w8,w19,w60,w103,w86],[w143,w29,w4,w2,w8,w19,w86],[w14,w83,w4,w8,w19,w103,w86],[w143,w83,w4,w8,w19,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 528 [14684913905823042507,12876269343890938699,14032568563516231101,14684861917614175428,3116224799705657823,14028786365534776251,10037130608660757686,5457179068215907510,15788440646186098459,15842316522430284511,10024040514296531919,17938364856915442460,13617705690254520621,15048984558955367355,17643923896066227440,17487707010198318902,12808715339799938093,13599940398929785268,8060277219545336061,17353356585156789444,17786644510714719837,14895580119730715464,14684845608310723009,5111839378837032269,6986563924106964845,3197822702536683727,7218705188468737551,17352118652248050635,18311359205495242333,8918022259151122401,1115620989079588587,14271655900956287222,13153831209645699778,17504294322756635496,3417031131858448941,13599943662921888192,15833279405195391412,5529253950302923995,17360172292093566796,13205363052959718669,14631381737095347147,3310625923806836267,3111103176973691780,17356675378946190380,2158548800996754100,3140975016840932351,3151159831097609099,17489925672088978143,18237009462272173101,12876075967159402541,12803987641562560439,2002918570436571572,4574335039278095307,13636783062908714173,12881077455002908599,3210076784683173821,13526239514536556251,14136224456789224636,3415623438697326518,14035023381937635778,944661224438031090,16354047421443827323,14689930479249910637,1008447673325067467,292153712274303901,1075492912691067883,3313451656143694827,17361017920320957232,15645255087099190541,2038754566860818608,2051967912426911039,13308370758789089439,12839495680916322484,5470480790780247732,14480401695165320461,11316981490764450699,5443155096488373131,5443154987711155179,9943588024271632543]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w115,w29,w4,w2,w8,w19,w86],[w77,w4,w2,w8,w19,w103,w86],[w78,w4,w2,w8,w19,w103,w86],[w4,w58,w2,w8,w19,w103,w86],[w4,w314,w2,w8,w19,w103,w86],[w267,w4,w2,w8,w19,w103,w86],[w14,w4,w2,w8,w25,w19,w103,w86],[w14,w4,w2,w52,w8,w19,w103,w86],[w4,w10,w2,w8,w19,w103,w86],[w512,w4,w2,w8,w19,w86],[w4,w310,w2,w8,w19,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 454 [14389790546014731052,16280767423621609394,8911773519906292447,16999921384282342111,8905296206527799163,13704220760667265915,16978040622528163319,17849944759258020731,13122395175395405793,8870767229697483185,14033975985560531382,12808745128936258994,13308908561555972791,1980283946050697138,13597735856507353870,12805557947365979319,14392868580790290365,8870979782001620164,12741501042504371982,7114480749016506615,1953238202063742651,14825205776727612235,1437990539397704802,8056680192366332875,7375892018024082190,8141301489037194939,1998396622812163771,14684913589789858843,15842461841983544139,5497975795125893932,1085010218007115535,13532110783561923511,13599940370465842356,12804504175418454449,13669201960502148530,13021228942080918722,3110705310946475970,18170894385505053627,13171701751150439467,17747502972856237745,11316972928287612173,13526762015979662443,2002917777384127335,7119555175790639899,5463979898917563436,7872123734149462859,18208302632525327679,13672011749732891641,13956917761118417132,6769679566218900450,17207487677189573517,17206209895107519169,18209709999494652609,12640678051164437497,13599663690046225335,14649695149217836540,1075265115136117723,14684957651213626395,3179238947301028063,404469247038]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w198,w4,w2,w8,w19,w86],[w4,w312,w2,w8,w19,w86],[w153,w118,w110,w4,w8,w19,w103],[w153,w156,w4,w2,w8,w19,w103],[w153,w357,w4,w2,w8,w19,w103],[w153,w4,w2,w8,w19,w364,w103],[w153,w269,w4,w2,w8,w19,w103],[w153,w110,w4,w178,w8,w19,w103],[w153,w110,w4,w2,w8,w19,w11,w103],[w153,w110,w2,w8,w19,w11,w103],[w153,w74,w110,w2,w8,w19,w103],[w153,w110,w4,w8,w21,w19,w103],[w153,w29,w110,w4,w8,w19,w103],[w153,w110,w4,w8,w19,w30,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 448 [18136765024954945068,17920588984415628137,3232192670371375981,2160516965696744254,17920588988710595343,16108036851962164589,12818020664660964674,18139288253124231649,7925134345678257005,6259928273375704626,18244890664825381300,12806749561883063884,3665758447467553213,16263262273499696382,7405574484623876803,3312597823571158636,8902317613233432197,4344632430761425963,13021234478159658029,1966924164737230002,3160360678937349083,13100772728522453686,1030175648404911284,14750993418557336892,5434926340439223137,3183159947394400031,7257471341466662619,15260369024651343030,13956904523927835586,12747352665991569841,3232210609806030008,7380323625833650988,13237851493363312171,13170322680117904077,18136754095127586498,13498096664697363309,14029482217566679266,3311288303847673334,2262757250939190197,17926500009709253041,1957917857815432320,3314313717259901739,3310652956909403077,2173984139447663589,1957674320496680315,3106388814442797867,3106334939984657195,1043581588356143915,13122394797817801515,3201495116828531956,18362979688703270539,6982204898088257069,10020061353103863566,13309463342498309755,14391465578275661752,13744618558618912696,15544102434215801265,13237882224062349774,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w153,w14,w110,w4,w8,w19,w103],[w153,w110,w4,w2,w8,w19,w39,w103],[w153,w118,w4,w2,w8,w179,w19,w103],[w153,w4,w2,w178,w8,w19,w11,w103],[w153,w4,w23,w2,w179,w19,w103],[w153,w4,w313,w2,w8,w19,w103],[w153,w242,w4,w2,w8,w19,w103],[w153,w14,w4,w2,w8,w179,w19,w103],[w153,w4,w2,w183,w19,w103],[w153,w4,w116,w2,w8,w19,w103],[w153,w4,w116,w8,w19,w103],[w153,w4,w2,w8,w19,w73,w103],[w153,w4,w2,w8,w73,w103],[w153,w82,w127,w4,w2,w19,w103],[w153,w82,w4,w2,w8,w19,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 523 [7040845191295645276,8891986988793312795,17013304287422034150,13238257793313258476,13181327937049947326,14648512752502749372,18370428358777801611,1998220669887427885,15905548899524392476,5443597592137817227,16108122199630252875,14753472085447193798,13900568919669456321,10044817611026580179,13597700693640825628,3183159947394397372,14038776559595932635,1953273274498269907,2038947330314148892,13509598057241303836,7124444046087338875,13751384721316341938,4823849752485086914,18068458939318258604,2025541269810319104,7124461014942952379,17487494033843483315,2070280115325750016,14667039933064748219,4380596093595863947,1034819412054326317,13502561024824427702,14660057596930280379,16340989208710722742,7834873343019572064,7833930717972586379,13458658625123237046,14665687115705900130,13904787746088054700,18208816542356134927,3310911840364252080,13171669002272582502,8892294652691722492,13239963565293352886,17360456026923184380,13238257148427750292,15258991376898968268,9668650876091555778,17806981461038595115,2045134357149825905,14635514734310050699,14698900424303441695,3147009175241632987,12451269537539349676,15217659786428362668,14677498073571898036,3136244711053822923,10073422257388768252,14689822641289415627,1066099443143261115,14698901236061359100,13021823569220013676,3110734371631456948,13310778886733941707,13478758613109845496,17001927257551462187,13286427480647190239,14667040412379512497,252]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w153,w82,w83,w4,w2,w19,w103],[w153,w14,w417,w4,w8,w19,w103],[w153,w279,w4,w2,w8,w19,w103],[w153,w118,w4,w2,w8,w196,w19,w103],[w153,w118,w4,w2,w196,w19,w103],[w153,w4,w2,w196,w19,w103],[w153,w118,w4,w94,w2,w8,w19,w103],[w153,w118,w4,w94,w2,w19,w103],[w153,w95,w4,w2,w8,w19,w103],[w153,w95,w4,w8,w19,w103],[w153,w4,w2,w8,w19,w243,w103],[w153,w211,w4,w2,w8,w19,w103],[w153,w118,w4,w2,w8,w19,w245],[w153,w118,w127,w4,w2,w8,w19,w103],[w153,w118,w4,w2,w8,w19,w11,w103],[w153,w118,w2,w8,w19,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 506 [16072937900292738012,7923674025211245766,13574658293227228028,13527626601486730472,13964463714468610481,18355471134057282481,17013222510434154029,8947874199634885612,5425433432950524747,14176682591883738911,7547679747660361954,14635975261730299851,14315918920306748918,7923667026859243109,17756769425197833997,7761504462793213741,12447012781263584123,12451269536182027963,3396267377324493996,14730706739868655463,8277470640214948790,1111469623053106097,8892276860554886331,17058245380225590987,967698586411710387,14306643773430263286,967700779691173829,17754525321959204655,7545340405905517933,7121249650664176507,12811821432028167260,1974742351443964132,8892563858278591707,7473243554347699067,8964351038763453419,8956389157241584733,6930990280584428700,7257180324029314747,13309461494253926011,13074758165017310392,5443597732795592184,16999732122045115211,10100795704247815243,8896630156880214907,7770643928513715227,7833093136165772046,15262051261973247926,13143125302370381154,5434924526840624747,6981361018348558047,14036157492563991515,7922366912072016581,16095141548239544093,7411630777307154134,17635769445835585211,5415003211235576630,16105705459838809837,12805830369658925426,14330308242769142209,1953369229196244926,12747360440226184076,8870839394600728510,8870714106602789755,16699302198650858732,16636150850434220480,247325284612017]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w153,w74,w118,w2,w8,w19,w103],[w153,w118,w4,w23,w8,w19,w103],[w153,w29,w127,w4,w2,w19,w103],[w153,w118,w4,w2,w8,w19,w39,w103],[w153,w14,w127,w4,w2,w8,w19,w103],[w153,w74,w4,w2,w8,w11,w103],[w153,w4,w23,w2,w8,w19,w11,w103],[w153,w4,w2,w8,w21,w19,w11,w103],[w153,w29,w4,w2,w8,w19,w11,w103],[w153,w14,w4,w2,w8,w11,w103],[w153,w4,w327,w2,w8,w19,w11,w103],[w153,w4,w327,w2,w8,w19,w103],[w153,w4,w2,w8,w19,w11,w16,w103],[w153,w211,w4,w2,w8,w19,w11,w103],[w153,w22,w4,w2,w8,w19,w11,w103],[w153,w4,w366,w2,w8,w19,w103],[w153,w74,w4,w2,w8,w21,w19,w103],[w153,w4,w2,w220,w8,w19,w103],[w153,w100,w4,w2,w8,w19,w103],[w153,w4,w2,w8,w19,w490,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 496 [2025629977571760923,16968292271020276667,13749146278413588191,10044731808903903159,14677509046038777702,10085580425831278518,7473642667499027339,16086415846967143366,18211629681364614994,8277540373041837613,12748489272258817528,13180852741790890168,5471143156907949244,17779867101379749599,7717775778605950765,1953307883335260955,1984728143674174427,13742821660875975438,14176703499567282110,13176612391023460045,4674644204368215496,4048172800979316213,14232183136106873567,3313891881612373489,6988668222427876216,16636182871698169772,13583665489539247613,15883196289996779004,3444089804515571423,13525073505238180286,12809003393589818043,8915837998604250619,16658247363260666591,13727780610232752923,17009651556291822027,14029196288155193180,3259723660619807665,12808719363454283068,1966889736275389361,3314001450558928507,1950327121593742936,2020196449925652236,1949192684945131195,7922274707892088668,7473370371152076639,2013947746316423903,7124511189491965931,12895740698303967672,4336189072670158332,12877587600599571501,12805067159192889275,15842362641320975207,10583401722810972342,10046819581986322614,10077979802628553852,14306682486650719078,13957988663799434417,15262051261972854973,12876608030245049282,5720329922467902644,1005625140499887289,11037751571448011672,15793047312845712171,12877127734654055094,3110838538324538546,13675383379978062779,13385457549025915579,14032857735360598990,16941357740350943933,16999711227830488043,240982777613131]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w153,w57,w4,w2,w8,w19,w103],[w153,w4,w23,w21,w19,w103],[w153,w4,w23,w2,w19,w39,w103],[w153,w14,w4,w23,w8,w19,w103],[w153,w204,w4,w2,w8,w19,w103],[w153,w130,w4,w2,w8,w19,w103],[w153,w15,w4,w2,w8,w19,w103],[w153,w4,w329,w2,w8,w19,w103],[w153,w76,w4,w2,w8,w19,w103],[w153,w4,w2,w8,w19,w60,w103],[w153,w14,w83,w4,w8,w19,w103],[w153,w77,w4,w2,w8,w19,w103],[w153,w78,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 518 [3259562952139418940,13023164236280253308,12746513281979380404,13672282715578482110,13311169191993458360,14055167891187877828,13459511939715542219,10042170309561262846,13753070448446463883,12863089689777536732,3314029994559979192,5461717684419554793,17144583570351410140,1138233064023888607,13957144247627726013,13743243035330332601,13599954697061256654,13902243639224873393,13024056843255602353,1034731818874486452,14655202133890788278,13527421774407187215,7040922539180932075,14038782642392272620,5412320409900466899,733508072894149814,2025734915187481387,14038778539694607307,15477687801302872787,17633434547553956302,17416752078150159280,3314000306842311213,14464926156543896618,3313729845115078833,15649437765304770376,15307503394935835579,12878187029731340976,12807318911711490497,445290882393816252,13176775706178674669,2025752850103926455,3259529969180396491,14657165698813115324,13848395044245135307,13023491706760317105,3183159948805156337,7794952695035169755,14030484475336354859,5461682497756380881,14037070994676571931,17632914917592055218,13541633083927406637,3259529968103467819,13271544906548738956,13742649310663617403,2002917777380937326,8920447218155723723,1989637600543824763,17872499848497568795,1074983846061778733,13541177203430745787,14038778678406447839,13021625177006523062,3232207289745456316,4327444099702250284,2052388517458033709,8884308699317253660,10411746983533023179,13669202007728487195,13240249648054981063,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w153,w4,w58,w2,w8,w19,w103],[w153,w4,w314,w2,w8,w19,w103],[w153,w267,w4,w2,w8,w19,w103],[w153,w14,w4,w2,w8,w25,w19,w103],[w153,w14,w4,w2,w52,w8,w19,w103],[w153,w4,w10,w2,w8,w19,w103],[w3,w110,w4,w2,w196,w19,w103],[w3,w110,w4,w94,w2,w19,w103],[w3,w110,w4,w2,w8,w19,w245],[w118,w3,w110,w4,w196,w19,w103],[w3,w110,w4,w196,w19,w103],[w118,w3,w110,w4,w94,w19,w103],[w3,w110,w4,w8,w19,w243,w103],[w211,w3,w110,w4,w8,w19,w103],[w118,w3,w110,w4,w8,w19,w245],[w118,w3,w110,w4,w356,w8,w19],[w118,w3,w156,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 526 [13143129186748869948,12805067159226770107,3201410299981837489,3345819092006057486,13527737117194369980,18136667361098775398,2070279356451568496,13482681396796017435,567378628085340955,13169289208277423048,13596848981859939506,12879380002137813436,13020675896103849393,13135816368022602420,15260142890278239921,13142273054686237634,13599940364436224952,12881084047492100529,10608672087326635197,4123514057031640633,4075965681739970105,10635591601528320306,4120804323878844003,10597409946976084747,663038208157467491,6582925321043522096,13862979642025177862,12730269931504950277,7539834329725100042,13907137198110683190,16098879691988128293,15089401670795590050,4123383941778193371,17413781418266334774,7078861124968430125,17510096964634960850,6919218612965269745,13454726781630230582,11459373705100703671,13045447777866941785,12356658547392666298,16158107186450269632,14412134767636384432,9867956463741906949,12898411038202093792,12322000510424321549,11831919578008532576,4843115259675611971,4774964366833770788,5650]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w118,w306,w3,w4,w8,w19,w103],[w118,w3,w110,w8,w19,w11,w103],[w74,w118,w3,w110,w8,w19,w103],[w118,w3,w110,w4,w8,w19,w103],[w279,w3,w4,w2,w8,w19,w103],[w118,w3,w4,w2,w196,w19,w103],[w118,w3,w4,w94,w2,w19,w103],[w3,w95,w4,w2,w8,w19,w103],[w3,w95,w4,w8,w19,w103],[w3,w4,w2,w8,w19,w243,w103],[w211,w3,w4,w2,w8,w19,w103],[w118,w3,w4,w2,w8,w19,w245],[w118,w3,w2,w8,w19,w11,w103],[w74,w118,w3,w2,w8,w19,w103],[w118,w3,w4,w23,w8,w19,w103],[w14,w127,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 524 [1242168941377557781,12989879034961659871,16078009036987189432,5768445779262704290,4766980705198212352,6359085640331628692,1991399280640180229,487586415190248113,48132483284589397,14178391561629753350,17436160959055791044,13668440653304365239,1011832567684707517,48143976107213779,461390035770027510,1010988142774715150,9076442146435772578,220120506123878449,7176825496616026424,8329296826293660246,11207490263764917211,10613636529627831090,11244251467593285945,3421613047503588220,4123523925479011504,16069126086632629003,11169209661958066610,5425600925123975947,4344914447996488683,8462274762246945612,13446469140648884917,15806328316219818153,3521881137014423612,12323563679491615232,28952181283860699,13757967192804387,18100386855730687474,4036085143105941675,1720105737587372466,1134819657702113396,2451454190811839246,1945649081636072200,9760734014351688731,6140025974600301563,3905653528436412067,1302044913441333539,3820021694653141589,12151803]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w100,w3,w110,w2,w8,w19,w103],[w357,w3,w110,w4,w8,w19,w103],[w3,w156,w4,w2,w513,w19,w103],[w357,w3,w156,w4,w8,w19,w103],[w3,w156,w110,w4,w21,w19,w103],[w156,w4,w228,w2,w8,w19,w103],[w229,w156,w4,w2,w8,w19,w103],[w100,w3,w156,w2,w8,w19,w103],[w100,w3,w4,w2,w8,w19,w103],[w357,w3,w4,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w514,w103],[w515,w3,w4,w2,w8,w19,w103],[w3,w156,w4,w2,w179,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 510 [16117008974590892884,7355419684491904434,5266924146285915956,12926240448884983307,6139635224846013971,16457861912394421556,10634196505602574770,16474587387063584353,1816702838442636433,4439199366044154902,13380832436004035483,12991112972552389812,4148065512936115008,3312744769980360137,808743681322587019,16458030529964716899,14126398517165672384,14126417928579822288,3312876136880110647,11172081244221184939,11203891291240569675,1028145333200178044,14757242320522550083,14640632511931212875,5447960495204834203,15793544119392617627,13022637379893576164,10483810060875985732,11235124245883564212,11190208171563223963,11841452452170452028,18425034522992747610,14185031901415687386,17514009336135517111,12732821279240938698,3115228363955977026,6502155852325302587,13254649726951769253,7375820548187469626,7688378159829410372,1030971048302265286,16841983450617362247,13021230612805557104,14127312935205582269,813379344892445635,5425671910831011035,10994575634603395908,5944172349208310449,1242176846512632036,1284617481097]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w3,w156,w4,w2,w8,w19,w11,w103],[w3,w156,w2,w8,w19,w11,w103],[w74,w3,w156,w2,w8,w19,w103],[w3,w156,w4,w21,w19,w103],[w3,w156,w4,w2,w19,w39,w103],[w14,w3,w156,w4,w8,w19,w103],[w3,w156,w4,w2,w19,w103,w454],[w143,w3,w156,w4,w8,w19,w103],[w14,w3,w110,w4,w8,w513,w19,w103],[w3,w156,w4,w2,w8,w19,w103],[w3,w110,w516,w2,w8,w19,w103],[w3,w110,w4,w116,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 508 [4336390822115941132,13382748830835980578,1948680998284439028,13097276527649532828,825412222495801022,13401581626936705759,3310348165299580400,16071958050481316508,3101647586353454119,12890556077065822187,12784741608706490800,18157237458516329138,12876548557537529624,8983324423984589584,4550818300686021343,12733868301008977194,5430487669736746484,15979579884136246769,13381524561505335731,14041979052405019156,15135273513670659864,15263344601959625683,5407674486207094259,11289288530898651931,13218640204516813579,833360210415300784,13456387009607153934,2825787995204794809,3581312441532615475,808455922107134747,16072081227191644983,6578451785149626818,4560821975691254603,15801982535303738554,12876563974225349595,13020984827070607028,12960011493209063092,12336271197488274237,5430315536902474547,12910470707680332636,12343007424206813876,14486725549194193707,4018552015113962691,8769688131471121276,12818611624832889867,5418034558964183872,14081707967015137459,5378481419823965718,1390117929726796971,14129510238695142205,5828896065678232262,9075106099039153594,4853952842862081075,7181887069647189061,1448627]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w3,w110,w4,w2,w8,w517,w103],[w3,w110,w4,w2,w8,w518,w103],[w519,w306,w3,w4,w2,w19,w103],[w3,w110,w95,w4,w8,w19,w103],[w3,w110,w4,w2,w8,w19,w360,w103],[w29,w306,w3,w110,w4,w19,w103],[w14,w306,w3,w110,w4,w8,w19,w103],[w357,w3,w4,w94,w2,w19,w103],[w3,w4,w2,w8,w19,w520,w103],[w521,w3,w4,w2,w8,w19,w103],[w82,w306,w3,w4,w2,w19,w103],[w357,w3,w4,w2,w179,w19,w103],[w357,w3,w2,w8,w19,w11,w103],[w74,w357,w3,w2,w8,w19,w103],[w357,w3,w4,w23,w8,w19,w103],[w29,w306,w3,w4,w2,w19,w103],[w357,w3,w4,w2,w19,w39,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 527 [4831876843047667396,3804211596917162410,1951807114252168004,4831876843043560204,7781089220150129066,12337112770048377908,4025990350412575041,7037783308714296387,7175247078146455137,808741049482686470,10620496529988039523,12362579606679236785,6643824543123051317,4112743129842520849,834065379695779609,13380811319876475961,7332505839429987129,12331870876875174438,8884542463028202598,13061919021876620155,13086151785961107632,13093580101293127607,232499034143900621,15828804791487380131,5071250145050057563,4843585333932228081,3310614232351119044,12982518219462062381,12261942278975951939,13527731554974048580,2240859133985309883,800263849402425133,8225615253580423179,13238245517818592034,4026124806628882720,16727067941056220711,9075184344711148065,8897860025951418193,6015818973351450753,3511031882984568117,11189672984662713163,13382922431112852191,11188298242640361904,16616790953506200731,12734668680937902385,18157337154385131376,802391760909613250,528862612370]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w14,w306,w3,w4,w2,w8,w19,w103],[w14,w306,w3,w4,w8,w19,w103],[w357,w3,w4,w2,w19,w103,w454],[w143,w306,w3,w4,w2,w8,w19,w103],[w143,w306,w3,w4,w8,w19,w103],[w269,w3,w4,w2,w8,w19,w103],[w438,w3,w81,w2,w8,w19,w103],[w361,w3,w110,w4,w8,w19,w103],[w3,w522,w4,w2,w8,w364,w103],[w3,w522,w110,w2,w8,w11,w103],[w269,w3,w4,w2,w8,w364,w103],[w74,w3,w110,w2,w8,w364,w103],[w3,w110,w2,w8,w19,w11,w103],[w14,w3,w110,w4,w8,w364,w103],[w3,w110,w4,w2,w8,w19,w523,w103],[w82,w3,w4,w2,w8,w19,w364,w103],[w3,w443,w4,w2,w8,w364,w103],[w74,w3,w4,w2,w8,w19,w364,w103],[w74,w3,w4,w2,w8,w364,w103],[w3,w4,w13,w2,w8,w364,w103],[w14,w3,w4,w2,w8,w364,w103],[w3,w4,w327,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 518 [823476180800452304,12734221563820022798,13814637054823349950,5561365794392030911,8884277884967652107,17633392157110201782,8872855169037133553,13092641082186287906,5461621537416787388,5414014075565891342,3843177644848573259,5440662800486940339,14109424357279579519,10708339743982339268,12048893061633891291,12804930783611747035,5159797258010081217,5447960936994289524,1465138129394691227,8146526161366902099,5031329660596631364,4026099406333044254,10993763553171174985,1467379601302008505,10670316330797227924,1029369570245344251,4856077656102879555,8737345302890584398,10498368687064552491,8361789229843061163,18064194441848789364,12876988817593074951,10633955928126142866,11677351768783140499,13390010570130363403,4806101946325490090,8603191601151427342,16461945640582720299,3140245734485660722,3117255753209254955,7175097200475924011,10913366365296670327,8328131610903012315,7366002487401920151,5294468074947245429,244200629339536823]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w3,w4,w13,w2,w8,w523,w103],[w3,w4,w2,w8,w19,w364,w39,w103],[w14,w3,w4,w2,w8,w19,w523,w103],[w14,w3,w4,w2,w8,w523,w103],[w3,w4,w524,w2,w8,w19,w103],[w3,w110,w268,w2,w8,w19,w103],[w3,w110,w4,w366,w8,w19,w103],[w269,w525,w3,w4,w2,w8,w103],[w269,w3,w110,w2,w8,w11,w103],[w269,w3,w268,w2,w8,w19,w103],[w3,w267,w4,w2,w8,w19,w103],[w269,w3,w4,w366,w8,w19,w103],[w3,w4,w366,w2,w8,w19,w103],[w3,w4,w526,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w364,w103],[w269,w3,w4,w2,w8,w19,w11,w103],[w269,w3,w4,w2,w8,w11,w103],[w269,w168,w3,w4,w2,w8,w103],[w269,w3,w4,w2,w8,w19,w39,w103],[w3,w110,w4,w2,w527,w19,w103],[w3,w442,w81,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 526 [13382930127093296107,11578964327989031088,816088364405661873,6096616720062694483,10068845661824700597,13514089399647778680,5071999087848209595,826893739885799239,3509161571410238324,12994683091518797366,6072616649927902541,7797484345648632901,12340220653995312739,4953165719967905092,16470646771754773297,1817499633118286896,5463675111350879078,12878492393459177793,1453480902096144706,5598225491759905169,4338730497081033747,1027580152974687308,15813280291149738837,4908160207568984923,12976237429392585771,7260863369327167082,13450479990231889270,1430837756702010233,4991788028969337771,12356106449549034565,12365648568308718451,5167797850343720547,1273277376221370196,6583096512617233051,12495597872195309531,16809323550196666596,3117257582146925232,1481935709856680206,5272355140400671595,872303778684611371,2572601811898272795,18116708862906769586,10532434241549134843,872304263378418091,12732251406958768306,18116697830315461408,12253016517627]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w3,w110,w275,w4,w8,w19,w103],[w74,w528,w3,w81,w2,w8,w103],[w14,w525,w3,w110,w4,w8,w103],[w3,w110,w307,w2,w8,w19,w103],[w3,w110,w4,w219,w8,w19,w103],[w3,w110,w4,w2,w8,w529,w103],[w3,w110,w4,w2,w8,w308,w103],[w175,w3,w81,w4,w2,w19,w103],[w175,w3,w4,w2,w19,w103],[w3,w110,w178,w8,w19,w11,w103],[w74,w3,w110,w178,w8,w19,w103],[w3,w110,w178,w8,w19,w103,w277],[w131,w3,w110,w178,w8,w19,w103],[w242,w3,w110,w4,w8,w19,w103],[w3,w110,w4,w178,w8,w19,w103,w250],[w115,w3,w110,w4,w178,w8,w19,w103],[w3,w110,w81,w2,w8,w19,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 519 [10592578718777674779,13816963079854928675,813061796136157238,810846151158256351,12876108825895219470,2792161085371859522,9194443007465820849,12732682638257233552,13964377237457326015,1034494504584567633,2031998854906533188,7813576868041116723,6575613191762170950,3723123713890276443,7365291655173030662,5743404519666233572,12335722992427752283,7797637219400598371,13192191408697960438,12989303496518317898,11631701295364780362,12755458519149285694,2641971596201436178,3117101457583907876,15195023228604079380,17369871330172598302,10970773275418893869,4480508521193893001,13172867187173678891,3311375177421439042,13299896649791848558,196156033313141426,3822975769365188271,2902533717650964351,18006199511436792898,12875862918115143213,6083446301304753666,4806106527472552005,9948189085985439224,3110582934305778475,12889507750800532144,16102326229474394178,5704772678997789922,7057444361684038323,9914881798720000008,13526768789035819136,16347795702880896347,11852903276497219065,13005815798122448192,2469110736556849007,98884]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w3,w110,w81,w4,w21,w19,w103],[w3,w110,w81,w4,w2,w19,w39,w103],[w530,w3,w4,w2,w8,w19,w103],[w14,w3,w110,w4,w8,w179,w19,w103],[w3,w110,w4,w2,w8,w19,w73,w103],[w3,w110,w4,w2,w8,w73,w103],[w3,w110,w4,w2,w8,w531,w103],[w82,w3,w110,w2,w8,w19,w11,w103],[w82,w3,w110,w4,w8,w19,w30,w103],[w3,w4,w2,w373,w8,w19,w103],[w3,w110,w4,w2,w8,w19,w117,w103],[w3,w110,w4,w2,w8,w19,w195],[w29,w127,w3,w110,w4,w19,w103],[w14,w127,w3,w110,w4,w8,w19,w103],[w74,w3,w110,w2,w8,w19,w103],[w3,w110,w443,w2,w8,w11,w103],[w227,w3,w4,w2,w8,w19,w103],[w74,w3,w110,w2,w8,w19,w11,w103],[w74,w3,w110,w2,w8,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 521 [1851891608660260306,16347821323210060302,10029202868162007565,4344931561658624523,2688653654308922714,13670447845365194651,4952758632026322357,16081544037206753792,10444656230444770135,3312759547996483060,14322631551481779231,2370066769848331338,8466191426717489828,3310442885052842676,3136179755414631455,3136406128636834062,13207570182268052523,1489359123156811702,13333911286110194353,16113336169124539898,16072036395838351090,4385445187306566386,11935946986752851020,2239328143658801732,11912455577293157304,15806328315242575268,17622783509288033547,15662336823751188269,12799152836301553941,1806226644803476255,3306450347187951886,16073771416635118235,2384859073455659506,7699170602645814769,1987289564627433739,4931802518250875931,12876557329486314359,2180501679799288241,16109627638012974080,1347912392666858962,4344931563518210049,16082932965617399594,4677587340202376434,4552927213849525687,12682340337733062607,10528622025010659904,12813328620006220168,17832019683983192754,5148930676502792512,12877080051353254174,4701760977616015793,3098496317576871417,2318]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w14,w3,w110,w4,w8,w19,w11,w103],[w14,w3,w110,w4,w8,w11,w103],[w162,w3,w110,w4,w2,w8,w19],[w9,w110,w2,w8,w19,w11,w103],[w161,w110,w2,w8,w19,w11,w103],[w227,w3,w81,w2,w8,w19,w103],[w227,w3,w2,w8,w19,w11,w103],[w3,w110,w8,w21,w19,w11,w103],[w29,w3,w110,w8,w19,w11,w103],[w3,w110,w13,w2,w8,w11,w103],[w3,w110,w8,w19,w11,w30,w103],[w14,w3,w110,w2,w8,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 473 [9818119320918577159,1953248912852102505,1051759544576346520,9289106956918649567,13165623832690616713,14031298422346847925,10957143611119814076,12508388572026236937,17500865676185669739,10129072452997918103,10500593056251500940,17924582853400303899,14256365388471861037,16931594079432445078,11050758094708398476,1049954163629340955,73147248719820815,16110897451626925977,1051607559607218947,840499814055737359,3368323850057289378,3402433282924875275,16071958049756066315,16292645948625725287,2454024222700075696,17451236555396001975,6934964916332774131,13149932366449769970,17500743862040178699,2516089548444914141,10100994219929630063,1020366334790373554,793723838674428433,2489402676758031648,16116991225031765497,2936953552457575427,3076258407774664626,1707112780579647777,13373599285860874929,13371381604816471991,3110747166545121215,16797049581456692617,10923358509881342640,12835672215529454366,382941942829919130,6143219423437828329,11063541201799687001,11023680553027730299,65734892576135576]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w14,w3,w110,w8,w19,w11,w103],[w14,w3,w110,w8,w11,w103],[w3,w110,w8,w19,w11,w16,w103],[w211,w3,w110,w8,w19,w11,w103],[w3,w110,w2,w36,w8,w11,w103],[w3,w110,w2,w8,w19,w11,w39,w103],[w14,w3,w81,w2,w8,w19,w11,w103],[w14,w3,w81,w2,w8,w11,w103],[w3,w110,w2,w375,w8,w19,w11,w103],[w22,w3,w110,w2,w8,w19,w11,w103],[w3,w110,w2,w8,w19,w376,w11],[w162,w3,w110,w2,w8,w19,w11],[w74,w168,w3,w110,w2,w8,w103],[w74,w3,w110,w4,w8,w19,w30,w103],[w74,w3,w110,w532,w8,w19,w103],[w74,w3,w110,w366,w8,w19,w103],[w74,w3,w110,w8,w21,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 521 [25211969256008588,13315115162860697525,8650020134276102346,12392775056142866583,12360317199141766111,10126564409569160059,4465337988397176728,9779657935655639073,14415895421028251771,9293635171537158392,17928143475705906143,17981074708509742381,9800922681098980653,16111980876337483705,4465239568724505875,2589580167713839457,18351903151341190640,17334370986754236359,16347796232458123133,1432022901915311881,15051224834374577674,4463638499501542106,12745426836472783041,2450214531599375879,12361284880011340552,1677382055852773260,4463490679061090062,4463315357345649105,16078097762800021985,8577962150311636739,9527222066665687819,4794045624696376136,11277490322972891103,9276214230743191228,6934972339393774303,10161210425183304699,16072990388279845855,1446745157090193699,16073895587532028180,17659703922511549187,8908049359789045885,12877676696093890830,16103480913519689654,10050657780210832915,11511127933116423723,18157273136265932205,17296408174036353273,10532114926700964909,12771628649956748558,15142192201177476496,10684587032482649242,13299342664533085844,13816963054216151730,1123555024127045910,14135555151519730362,1085723840080456582,3313158941561269130,1459463433873812669,6710611200694782641,16072810298251905885,1287889724060332305,599336828401]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w74,w29,w3,w110,w8,w19,w103],[w74,w3,w110,w8,w19,w30,w103],[w74,w14,w3,w110,w8,w19,w103],[w74,w3,w110,w2,w8,w19,w39,w103],[w3,w4,w2,w378,w8,w19,w103],[w3,w110,w4,w2,w407,w19,w103],[w3,w110,w533,w4,w2,w19,w103],[w14,w168,w3,w110,w4,w8,w103],[w3,w110,w4,w2,w8,w172,w103],[w3,w110,w4,w2,w8,w139,w103],[w3,w110,w2,w220,w8,w19,w103],[w176,w3,w81,w4,w2,w19,w103],[w176,w3,w4,w2,w19,w103],[w130,w3,w110,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 507 [17404314832820572545,10126265332148546349,6275679954803341233,1953343247656523607,795865530250341260,2161657154878536087,6389336472797358865,9854016359373428613,8911365894781241223,9831552289657172408,16116988091238956983,13025470892484428049,546963360760989623,13353803992026129008,15813344969633737146,872338416809499483,266758802684578843,18116708862906769584,10532434104110050299,872304263378418091,79289192470264505,78460873650674032,10914907701961134105,13371327590149519768,13812734368306147761,14441995920159915215,12772569244285189590,5095178349944682175,5138852646249967096,14496821305704256180,13775223211341694396,12353727030586684080,12341134475531086708,13344635372777943316,6968084138813318707,16873792888930284883,12869174446578071841,17914099666077755435,9404222469338995501,16914437335518028050,16080580617545316641,3036515941566326819,2584992010289162427,18240668913291361227,16347956418409643192,17910883829838641453,9910603648633811517,15834414259338345401,233606654875329797,14920801098276047616,4312662296]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w15,w3,w110,w4,w8,w19,w103],[w3,w110,w4,w8,w21,w19,w103,w250],[w115,w3,w110,w4,w8,w21,w19,w103],[w3,w110,w329,w2,w8,w19,w103],[w3,w110,w4,w329,w8,w19,w103],[w3,w110,w4,w8,w19,w60,w103],[w14,w83,w3,w81,w4,w19,w103],[w143,w83,w3,w81,w4,w19,w103],[w3,w110,w2,w24,w8,w19,w103],[w14,w3,w110,w4,w8,w19,w103],[w534,w3,w81,w4,w2,w19,w103],[w78,w3,w110,w4,w8,w19,w103],[w3,w110,w4,w8,w19,w30,w39,w103],[w14,w3,w81,w4,w2,w19,w39,w103],[w3,w110,w314,w2,w8,w19,w103],[w14,w3,w110,w314,w8,w19,w103],[w3,w110,w4,w314,w8,w19,w103],[w14,w3,w110,w268,w8,w19,w103],[w14,w3,w110,w4,w8,w25,w19,w103],[w14,w3,w110,w4,w52,w8,w19,w103],[w14,w3,w110,w4,w8,w19,w39,w103],[w14,w79,w3,w110,w4,w8,w19,w103],[w535,w3,w81,w4,w2,w19,w103],[w486,w3,w110,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 482 [3410687270967115535,6126634866963354361,17983078644861307819,279117889837854253,1836904258700721659,12807977022090547957,266669198903180784,10603889240932850336,17298353350370198371,9247315071063822721,12356605979350764672,12333559181149778287,2452978212850631647,12356658548254145365,12734246852200349880,13740692129195428750,15005414211013279934,2471151884215782155,13020833736311937259,1030137893232098996,10592578719029366456,10602881308952064179,15489057425757027,3843366747854164771,574976394349721355,13627770099846585496,840743675207811296,15133598145579180210,2690821270983585795,13405847551128349442,7175237777114493104,16543185308978514230,3932630949434712976,579009803418043238,2475147942388546488,16383110647572889824,6224936427846885249,3692373904934003509,2355685929718247907,3509239184564891831,3737773781465423627,11869869042455481141,5470548961389005598,12847549602364436555,6186632036290864308,7302129813324578080,6302466]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w3,w110,w405,w2,w8,w19,w103],[w3,w110,w4,w405,w8,w19,w103],[w3,w4,w2,w536,w8,w19,w103],[w537,w3,w4,w2,w8,w19,w103],[w3,w110,w2,w8,w435,w19,w103],[w438,w3,w110,w2,w8,w19,w103],[w47,w3,w110,w4,w8,w19,w103],[w3,w538,w4,w2,w8,w19,w103],[w539,w3,w4,w2,w8,w19,w103],[w3,w385,w4,w2,w8,w19,w103],[w3,w540,w4,w2,w8,w19,w103],[w3,w110,w4,w10,w8,w19,w103],[w3,w541,w4,w2,w8,w19,w103],[w3,w542,w4,w2,w8,w19,w103],[w3,w110,w26,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 518 [12685266981373461276,2031624930877322677,193685755715922691,2317949391910124319,16999765040300840320,824290240810416762,14105470688124722036,5159905003061888196,5074912147293041737,13239097580678984548,2287748832118288391,8463559721974300753,7789849961826702453,13219269538497082040,13955295336348065727,3899645587737753397,8302275528428493595,12326863719218936827,14178391815149110209,826893716263560758,1444323814423649140,4344931561460084915,6133973821014910298,13095824754283248050,13453064056890731957,14107440805950044448,6139814048045515716,6619018937077757712,4465760042311342939,3523053286125747283,13095824780899613351,13935169983433948597,699099038876919349,12326408269075815323,1600531268001272799,6320725907048516668,11818024285920497273,3293738528919878074,12365399285457632059,5072016680034253841,6619012271851586318,4229747200847305563,12362593942040062774,840496376079678331,6126795173209287575,79580089975149712]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w3,w110,w543,w2,w8,w19,w103],[w3,w110,w4,w28,w8,w19,w103],[w3,w544,w4,w2,w8,w19,w103],[w545,w3,w4,w2,w8,w19,w103],[w3,w546,w4,w2,w8,w19,w103],[w3,w309,w4,w2,w8,w19,w103],[w3,w110,w4,w310,w8,w19,w103],[w3,w547,w4,w2,w8,w19,w103],[w3,w311,w4,w2,w8,w19,w103],[w3,w110,w445,w2,w8,w19,w103],[w3,w110,w198,w2,w8,w19,w103],[w3,w110,w4,w312,w8,w19,w103],[w3,w443,w2,w178,w8,w179,w19,w103],[w131,w3,w2,w178,w8,w179,w19,w103],[w3,w4,w23,w178,w179,w19,w103],[w3,w4,w313,w178,w8,w19,w103],[w3,w4,w2,w220,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 529 [4806106526556818459,5383801171830181493,1482903939664819895,12736656569902271153,1041232784459677889,18116701106195833648,7301224135855729659,14140260788262845107,1028145289065055427,13670477346360777539,12946495750728955317,6170992263804594996,13138513336065701434,13093580087066358265,12745797236187848493,4352301487509254759,6176042350902262860,13248360496424355155,1065961257652041500,18209955222220721212,15828704843390503929,14644788697778047671,12638720531068931265,13382921343414122087,7181927603886032309,8897789310661302963,15824429298518022005,12747961405678541641,10333162740147013226,5322018540240127586,14757230394744757211,12731686693803569385,2996178346950637424,14757384151878970258,16668581706662112390,4995718335058707536,14757384151844458825,1041320413700185141,12322746174350494512,16096777653266502440,1982110997073172887,12770945969348004638,1306291535746255032,13089050123483345841,13310390051939040131,12273859227546420568,10037463967623905408,11934820558829388683,13093580085602396757,13]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w242,w3,w4,w2,w8,w179,w19,w103],[w3,w4,w116,w178,w8,w19,w103],[w3,w4,w2,w178,w8,w19,w73,w103],[w3,w4,w2,w178,w8,w73,w103],[w3,w4,w2,w394,w8,w179,w103],[w82,w127,w3,w2,w178,w19,w103],[w14,w417,w3,w4,w8,w179,w19,w103],[w3,w95,w4,w178,w8,w19,w103],[w3,w4,w2,w178,w8,w19,w117,w103],[w3,w4,w2,w178,w8,w19,w195],[w74,w118,w3,w2,w8,w179,w19,w103],[w131,w118,w3,w2,w8,w179,w19,w103],[w118,w3,w4,w23,w179,w19,w103],[w118,w3,w4,w313,w8,w19,w103],[w242,w127,w3,w4,w2,w8,w19,w103],[w386,w3,w4,w2,w8,w19,w103],[w361,w3,w4,w2,w8,w179,w19,w103],[w3,w4,w327,w178,w8,w19,w103],[w242,w3,w4,w2,w8,w19,w11,w103],[w242,w3,w4,w2,w8,w11,w103],[w162,w3,w4,w2,w178,w8,w19],[w3,w4,w2,w548,w8,w19,w103],[w3,w4,w366,w2,w8,w179,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 510 [4268148581887748624,12746105362940019640,5197870404340491187,1418891422101879636,13598684818908100797,4289723429697453555,13275269758410130360,2886309435724745659,4288473694694622338,12736667601820203979,12794974211868766401,8338225272284337651,4252443407839310913,16671910844161822,576544021787947178,10763479062056001294,1441527620528244864,576654406397755616,836837901507526731,13602485794993276293,12691314247265552645,16070450633257000719,14635778720510383667,2394549209813351601,2511176761235292394,1446934809712583307,9075000781557216223,12518407038777299466,6223981284964755973,9588315747387507536,4344931563244076063,11216948750200440184,13311755784029959511,1083224828192246715,3522278012941480065,17336622181739378689,6300677166473501053,13078604925381966784,8455245579252384251,10429135031051709403,5774320471852638943,17703750688820891141,413422680473751460,1017971990964612601,14178394563169136672,3460301030983972035,8118716595883284295,85878815361555419]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w74,w168,w3,w2,w178,w8,w103],[w3,w275,w4,w178,w8,w19,w103],[w3,w4,w314,w2,w8,w19,w103],[w3,w4,w2,w178,w407,w19,w103],[w3,w275,w4,w8,w179,w19,w103],[w242,w168,w3,w4,w2,w8,w103],[w3,w4,w432,w178,w8,w19,w103],[w3,w23,w2,w179,w19,w103,w277],[w3,w4,w219,w2,w8,w179,w19,w103],[w3,w4,w2,w178,w8,w172,w103],[w3,w4,w2,w178,w8,w139,w103],[w131,w3,w23,w2,w179,w19,w103],[w100,w3,w4,w2,w179,w19,w103],[w181,w3,w4,w23,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 448 [1949503415579613448,144401867396094732,1948962977126021995,16145696379706784524,13222691788894011424,14106615196705341366,577039108540185524,6156608275275413256,12736657130572332471,6858423340679360705,17325534731709383603,266757737616422672,1004515681812238559,648573979295014887,215625158045655051,606855632069680903,1010696038000297848,1011352492197150949,3110680414751172610,194411432895431941,13516909658534648607,12096555060527425721,2074901572718080689,11172894908980370361,3531285213218987793,1133882139462122625,2199109214898207671,16232252559468697567,7749603603626794480,10072951182946163563,12952277471009201100,17902721048626351035,17402207001975175184,6587490894219858717,6743262004960521051,1781383451230672344,1594012320850186699,1671362715034263025,4292181482679847492,4464106149677568952,4270179085925160131,12770848702951660497,4214794093529390099,12770822830832716603,12770824608311810232,346430781864723]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w181,w3,w4,w8,w19,w103],[w3,w4,w23,w178,w19,w39,w103],[w14,w3,w4,w23,w179,w19,w103],[w3,w4,w23,w178,w19,w103,w454],[w143,w3,w4,w23,w179,w19,w103],[w242,w3,w4,w23,w8,w19,w103],[w3,w4,w23,w2,w179,w19,w103,w250],[w115,w3,w4,w23,w2,w179,w19,w103],[w3,w4,w2,w8,w19,w549,w103],[w550,w3,w4,w2,w8,w19,w103],[w3,w4,w313,w8,w19,w30,w103],[w14,w3,w4,w313,w8,w19,w103],[w3,w4,w313,w8,w19,w103,w551],[w143,w3,w4,w313,w8,w19,w103],[w242,w3,w4,w2,w8,w552,w19,w103],[w242,w3,w4,w2,w553,w8,w19,w103],[w3,w4,w554,w2,w8,w19,w103],[w242,w3,w4,w2,w8,w19,w39,w103],[w14,w391,w3,w4,w2,w8,w19,w103],[w555,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 523 [4490435320079965243,4261599264259694395,9364022741663693755,14142393391735763259,2158987698765053437,9363292250427087897,4463650049686232849,1738172933764674019,16075633208493516767,4890790714234092455,2962803147023825082,3593628665455555292,4890643369093739449,17559836278723861083,9422724432251360029,13586150285361719466,13517847900695804860,18218102517342915976,10055336458261877821,2574003339191356219,13525349551768025915,13551765840769734835,3593621876834476584,12649411286744644487,9850696964561746097,12704438200643221688,1056159238055510248,16770204056735692120,4890692846371975713,18205766016058490363,10511149208229657524,5493301913528729076,8805387217544105020,15795150446503082874,3763967278897126235,13450478798858632688,1253930731698862905,6159652890720541494,12320717437421442304,8823396315546991411,6224451544032717434,13096397034979940757,13131182598449772133,6643763528714730941,4231885817929117699,16529962113072585571,17914097602217589425,5493415847563686973,3718023888280898620,15806328315400649383,4464656690941504275,3824602678488684724,4344931562530096095,6312733428866838535,9348272002342574965,76298346376667777]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w3,w4,w58,w178,w8,w19,w103],[w3,w4,w2,w556,w8,w19,w103],[w14,w3,w314,w2,w8,w179,w19,w103],[w3,w314,w2,w8,w179,w19,w103],[w14,w3,w268,w2,w8,w179,w19,w103],[w3,w267,w2,w178,w8,w19,w103],[w14,w3,w4,w2,w8,w557,w19,w103],[w3,w4,w2,w558,w8,w19,w103],[w3,w26,w2,w178,w8,w19,w103],[w3,w395,w2,w8,w179,w19,w103],[w3,w4,w28,w178,w8,w19,w103],[w3,w4,w559,w2,w8,w19,w103],[w3,w4,w560,w178,w8,w19,w103],[w3,w4,w2,w561,w8,w19,w103],[w3,w4,w2,w315,w8,w19,w103],[w3,w4,w2,w316,w8,w19,w103],[w3,w4,w312,w2,w8,w179,w19,w103],[w3,w443,w4,w2,w183,w19,w103],[w3,w4,w2,w183,w19,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 503 [12950139436019726395,4288473836587155955,786981272567954619,8768710060749249034,3472569139390536667,2751126053767606328,1012821591765659872,225958701664559327,3473946825892823566,2371202085208966019,11753825178442025147,5493361898851896248,2451088571406961724,12066646508640221371,1998397410473925498,8071310105780165388,12947914031584276592,18116698235384537267,872304263923723259,12761250377785183115,4284125420855735571,1948962889347591025,4288005412595940108,13223614191615300923,5493284284414279606,16214936781077564476,12067987250337915282,17560574927736396666,3694093585509735253,9492080975421324162,5493349468402834267,6506376593157278523,15813461791737754970,4344914034330131291,13227599646701701964,13599938879736061116,2269169201272150869,13555777547733269692,18139308269263637692,12713786992462891293,11216949092202010507,16130586940446299611,14178725265100835217,6128909478196431558,4561218620507662920,17486403344418387008,5474564230703407901,16303100198992962271,11646556380041123057,5702177238618417988,3407166961]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w74,w3,w4,w2,w183,w19,w103],[w168,w3,w4,w2,w183,w19,w103],[w3,w4,w2,w183,w19,w103,w277],[w3,w2,w183,w19,w103,w277],[w131,w3,w4,w2,w183,w19,w103],[w131,w3,w2,w183,w19,w103],[w3,w4,w2,w183,w19,w103,w250],[w115,w3,w4,w2,w183,w19,w103],[w82,w3,w4,w2,w119,w19,w103],[w118,w3,w4,w116,w8,w19,w103],[w118,w3,w4,w119,w8,w19,w103],[w3,w4,w116,w2,w8,w19,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 526 [1919805923647047364,4806104708697732132,11020944562868601160,2683574872660912834,14646950076776245793,67570504043274303,3103429860459279396,2029763482595566094,2500108214288429596,1065968769441201332,4805941935054595371,13599948091032718260,17356595886701872120,12686415781466209471,12811822541420241596,13596861834908643787,3371942452345446850,12916099416912481067,4706037253098578620,4731673888655328364,16069956469690143988,3128953660624291155,1478337650476421599,5704728136765469716,14129184773305387841,5710917581079342150,1509463778049398001,13964478374003639103,18212540260506602998,17783749415558795059,2054146978119404288,12811365114771714504,12916099416912415516,10352817846149382396,1550788867806671865,17360444451645028890,5388996316330213171,18211626337290257442,15644924627836419843,14642312135354609679,16464112148796403775,4905657210869386833,16072015267264903135,12770945980479261879,4251887415647814322,14077180665056637880,9075088506568850234,13059865196220822491,3761744134777326387,7398047715337055407,17375135310608159325,12839683231466852993,17384255994709807656,5845976345216095434,13551151143837635093,10537021493128375040,7611303131841016712,938975]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w3,w4,w2,w8,w19,w562,w103],[w256,w3,w4,w2,w8,w19,w103],[w29,w3,w4,w119,w19,w103],[w3,w4,w116,w13,w8,w19,w103],[w3,w4,w116,w8,w19,w30,w103],[w14,w3,w4,w116,w8,w19,w103],[w31,w3,w4,w2,w119,w19,w103],[w3,w4,w116,w8,w19,w103,w551],[w143,w3,w4,w116,w8,w19,w103],[w14,w3,w4,w119,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 485 [8897789310661311403,4229789601034943403,6535765085617633851,13093580069080906330,235246848079311821,12902429869440758832,15842309877328984889,12746256980326639043,6862348927488123754,1738173905680603087,17560599134819365093,8427280880812886913,836327282998124875,2157615507175079068,12761429705976937705,12734408094223372825,13741807072708243641,5072677999503750320,1025188643089580866,3875311277318464427,12805539940736918331,13239091639123231665,4274553439179223223,13816959766250337595,4299763029164825267,3874164040771777403,12048311211183453356,5061466748621830055,6655224155534144435,18118886556355691366,8938409458227981307,16087052162078576820,16085462650195065287,13741812570198685539,802694884971754672,6560507756358089502,5432383147907758939,6225492265690282811,7472523725560985147,7184286679733791254,12516421614179827939,4463402487520279259,6655013358002680710,6377857277157570062,12370221817271072051,17346005249803721830,9363188563410029441,2011960409048871096,9505949873600203547,13642492936874876683,13741292527220651344,3760]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w143,w3,w4,w119,w8,w19,w103],[w3,w156,w4,w116,w8,w19,w103],[w100,w3,w4,w116,w8,w19,w103],[w118,w3,w4,w119,w19,w103],[w3,w443,w4,w116,w8,w19,w103],[w3,w4,w116,w8,w19,w11,w103],[w74,w3,w4,w116,w8,w19,w103],[w168,w3,w4,w116,w8,w19,w103],[w3,w4,w116,w8,w19,w103,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 475 [10439145045485813599,17633987228923389112,5430034200313678708,13096269207110928207,6146053993738745012,16954886338608057323,14704049116523785035,16457866916863176522,5383115759803110448,4400943388769438534,5099224982024858419,16074489068665234604,5504489143393338963,14180501196162071220,17514009336135517110,3146681160064623818,3115228363893969844,17722497945297989947,521853936254117228,17402456685493409759,2943066378584864573,16121527082243486687,8349440015452141683,4464968751746654793,14356898074043837607,1453350060170519007,16079009983916159967,3117252003699314035,1779212389933596145,3109803650208181035,1027580140089689796,7961784977371444283,4948081913593246756,134864498848803608,13903387145939135182,17501739557261058527,10554451680960974461,9114706345897210760,11348492830232864735,5749727500192681770,7803812931836768809,4677626154097461956,14180501193179545073,16073598326396360390,1860413444169023975,17560153056304963883,11681478573926628989,2863361705501463054,2603831721647981259,16708261236777233076,3137639714017475373,18085526684176163342,2372469888807742411,11613423940704353081,3108094709217303083,68]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w131,w3,w4,w116,w8,w19,w103],[w3,w4,w563,w116,w8,w19,w103],[w3,w4,w116,w8,w19,w562,w103],[w256,w3,w4,w116,w8,w19,w103],[w400,w3,w4,w2,w119,w19,w103],[w3,w4,w116,w8,w19,w103,w564],[w317,w3,w4,w116,w8,w19,w103],[w14,w3,w4,w119,w19,w103],[w143,w3,w4,w119,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 470 [11836378672689596100,16102889072835367950,14030076499876662403,3114835020565539910,16463177020932900907,1346882361568103601,6655258970413527729,3524662858068796518,16414272862562319857,12950864247972379312,13238254910656137411,12845308673965405114,12950859269987316195,8879880015997811226,1106816558270499635,3908546359044260668,1373212936620602419,17887723994882532319,9468271055854357299,12337236306866266926,10427095426574018219,12968079120972211167,13214651176316719280,13020116206147449008,794953451317410243,6560507756358089502,4282296920864209755,4878672435059844667,1066012477972787686,12007083648267746107,16385137466445315425,1054373665298986432,13131005211518951187,3919435556494624181,14636200403916785707,17724186795264355243,9688332971028744348,9365358011848318731,13208925008618906891,12734431250934971534,16088016748598118848,16072198588011759009,4464338124617255219,16972862653409048664,858793258089393675,3106628292605757675,14173328646652288796,17422258124241206769,14028964749643367453,16954852432673946571,5735349470279485263,5411351782823500023,17488799759362261215,5416470581911176221,13208859021543205707,5470724882277725364]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w3,w4,w116,w8,w19,w103,w250],[w115,w3,w4,w116,w8,w19,w103],[w82,w3,w4,w2,w8,w19,w189,w103],[w118,w3,w4,w2,w8,w19,w73,w103],[w3,w443,w4,w2,w8,w73,w103],[w3,w4,w2,w8,w19,w73,w11,w103],[w3,w4,w2,w8,w73,w11,w103],[w74,w3,w4,w2,w8,w19,w73,w103],[w74,w3,w4,w2,w8,w73,w103],[w168,w3,w4,w2,w8,w73,w103],[w3,w267,w4,w2,w8,w19,w73,w103],[w269,w3,w4,w2,w8,w19,w189,w103],[w3,w4,w13,w2,w8,w73,w103],[w3,w4,w2,w8,w19,w73,w30,w103],[w3,w4,w2,w8,w73,w30,w103],[w14,w3,w4,w2,w8,w19,w73,w103],[w14,w3,w4,w2,w8,w73,w103],[w31,w3,w4,w2,w8,w189,w103],[w3,w4,w408,w2,w8,w19,w73,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 518 [12428662837091500511,4965183082542582799,16695885310511788610,13455272409723025937,13315678151455324860,12327261730506951370,13599945720971571434,8897716448230164410,16914305769921181535,16094944479508150195,16115022166736455507,10655315043321360306,16081782384271375177,15118863422455622547,14153758659221258199,4877649270503031882,4939520989206784584,18392439968236838257,4575091266887490866,3396610370481335343,16293792521683692531,1047036208264503104,4935147058218906171,4465268658569112427,15296372851372379097,9528225150918215489,8369836591477467716,3110699044325510586,1347749956436628612,639294672862327538,2371744550356526003,3220669442385022449,12735326384248835903,2100780250161693248,2111224913240288107,14684068724041399796,8577962165120252810,13597409275605477563,13527502912908282763,4313381206020012829,3314018961384487852,13247288017159076655,9015708601315963827,9960735022220288417,16094244373987048627,9598758200218200328,4463776057291985693,12286251619040133770,13089012708337573656,1048137753495833532,4464572245393242061,14104644819070008250,17598725708689521478,17560573870635417997,12974619911811492413,17586340198189429187,10230405638720011072,16106178346961512481,12467]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w3,w4,w408,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w73,w187,w103],[w256,w3,w4,w2,w8,w19,w73,w103],[w188,w3,w4,w2,w8,w19,w189,w103],[w3,w4,w2,w8,w73,w103,w250],[w115,w3,w4,w2,w8,w73,w103],[w82,w3,w4,w2,w8,w189,w103],[w118,w3,w4,w2,w8,w73,w103],[w3,w267,w4,w2,w8,w73,w103],[w269,w3,w4,w2,w8,w189,w103],[w3,w4,w2,w8,w73,w103,w277],[w3,w2,w8,w73,w103,w277],[w131,w3,w4,w2,w8,w73,w103],[w131,w3,w2,w8,w73,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 528 [9832611869171141692,13670448976417695539,11808269120091043253,4553969925969802163,639407466028350975,17580432235008185274,4680754650034416445,18077604982197146939,18069338549965836685,13268771075445746482,15852003980537052035,15837945881484254077,2642543101417889277,14684860290973284418,18301639324350807325,15784832461554125579,12974397618011948251,17805226610304302579,13011336895158764762,12982517714496265282,11042250671539686979,1418980414459196459,16870840700301487042,17481634491138961696,2502662169180230029,4270455590075170251,13484085319639374047,1027580152974591684,14646467005321086011,12982545981944108104,10655376961939358738,7800731719774060879,4808350045814663979,3110617480597474859,3108243281195770546,12876051608910482242,2462239334874168099,13311435292830024747,13776368267643370684,12836029419971661788,14645138334137759922,13599669918859059131,12892882953946968610,16130975463035894514,5179089761433992383,1919804730344391788,12814628165330532020,12622301431874202438,9025566906932966067,1349051597735608788,9542079520218747179,7745424308320064644,7835295608833749460,3417373358894598936,18188995457473043647,18103898879407816139,14635776005754752504,13826012084045552817,12]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w3,w4,w408,w2,w8,w73,w103],[w3,w4,w2,w8,w73,w187,w103],[w256,w3,w4,w2,w8,w73,w103],[w188,w3,w4,w2,w8,w189,w103],[w3,w4,w2,w8,w73,w103,w551],[w143,w3,w4,w2,w8,w73,w103],[w143,w3,w4,w8,w189,w103],[w3,w4,w2,w8,w73,w103,w565],[w318,w3,w4,w2,w8,w73,w103],[w82,w3,w4,w2,w394,w8,w103],[w118,w3,w4,w2,w8,w531,w103],[w82,w417,w118,w3,w8,w19,w103],[w82,w417,w168,w3,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 498 [17880456809291631560,12948317393267689532,9350562699262278835,4268194444970015547,1025517991292878812,13813630546086085556,14114050588614193379,12950209090322831890,9814183376766620604,5199585948648394668,16075614985027634143,14114205970187140360,16770204055986026629,4268159933548629200,15869484126147363807,12951406809061813307,4255430729299189571,17420226496364273467,12951735298015640497,4464106010975092211,16984122204936712588,9287463375811623616,13478775761566152891,11653973395476564795,13311298251358321569,2070727988060142723,13457845894302892458,13808563929909806003,13297916180283177915,13597409323086790136,2054136973879970747,12746625664075727304,10069038284253416386,17766450292226166716,16121772989331070897,10028262015055807120,3110611032905293611,10105506589858302748,17816766912685378332,14064650363862781617,2665565508225413882,11646869375423854628,12429368786597825533,12950173453779137327,9078550738088141187,6878685342370750460,15055489435722309591,13960243878783606743,16085521846883168448,8594200963166009683,12876138144604056340,4256948637456731714,4268034810420335537,13254812720083640644,13165906338077128490,12331163796343834551,17861065024748695364,4904670824132349435,9074948116887314747,10655357486690197397,1581449]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w82,w3,w4,w94,w2,w19,w103],[w82,w3,w4,w2,w8,w19,w243,w103],[w82,w3,w4,w2,w8,w19,w245],[w82,w83,w118,w3,w4,w19,w103],[w14,w417,w127,w3,w4,w8,w19,w103],[w118,w566,w3,w4,w8,w19,w103],[w82,w127,w3,w4,w174,w19,w103],[w82,w3,w4,w174,w19,w103],[w82,w127,w3,w95,w4,w19,w103],[w82,w127,w3,w4,w2,w19,w117,w103],[w82,w3,w4,w2,w19,w117,w103],[w211,w417,w3,w4,w8,w19,w103],[w82,w127,w3,w4,w244,w2,w19,w103],[w82,w127,w3,w4,w2,w19,w195],[w82,w127,w3,w4,w246,w2,w19],[w82,w127,w3,w2,w19,w11,w103],[w74,w82,w127,w3,w2,w19,w103],[w82,w127,w3,w4,w2,w19,w103,w250],[w115,w82,w127,w3,w4,w2,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 498 [17947689608330089937,17861014281583268305,2245289652878675453,700512812960887179,1302290236852910512,3312304863051430415,6614691485935385342,17519673223088884827,13492212544198194493,14015876821463857954,17373676238142570539,15263312789723220605,2489121548379700005,17500848758245723019,13548333716693102768,1153546985526351552,4097998828236650719,16080947322040332293,12930924254133638968,11239926871414148027,418853721149607440,4463169751334576348,17919831523877126253,2144012560851766589,13635700229574619612,2238979369550869425,12793345690079166968,18288488838571556888,4465524449694489917,10058277385694994365,4304597922659500289,16108034176154549181,15266922962033179859,15064711648121523728,12686310155092856837,2107105187422842888,1068443128181544927,1053010030989661151,16077460717786911711,16123163807848460515,4268191991628428209,17302616729169682176,12889508865743228929,3462054943846859251,13527574574437405216,15267094630277239775,16215689655885038758,17950791560418811792,17298608754775850301,14807264988667530557,10177564522896710929,1157472568183348992,1044264527780306690,17429068042559556386,304847962761022237,4612876862064962347,4749010076766711281,16347832636349812244,3332097286238797303,16347855562125279263,4485019890358320632,415]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w82,w567,w3,w4,w2,w19,w103],[w14,w417,w3,w4,w8,w19,w11,w103],[w14,w417,w3,w4,w8,w11,w103],[w162,w82,w3,w4,w2,w8,w19],[w82,w3,w4,w2,w272,w19,w103],[w74,w82,w168,w3,w2,w8,w103],[w82,w3,w4,w568,w8,w19,w103],[w82,w3,w275,w4,w8,w19,w103],[w82,w3,w533,w4,w2,w19,w103],[w14,w417,w168,w3,w4,w8,w103],[w82,w83,w3,w2,w19,w103,w277],[w82,w3,w4,w2,w185,w19,w103],[w82,w3,w4,w2,w8,w172,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 477 [8568062569361382164,12230159674417837892,9417788147048816955,16116981206939344196,18138676926115181699,9194409918466726065,11049649843996659344,13524566484599514079,7735894826100582795,13601627471835495676,2471207329449428405,15162213018189583327,140292646292241911,5175359587974902495,1192877845076899886,12261941787228244191,5136145553143446340,13687247563527562356,12684463754036953281,2500255417481805750,795759497717682865,13726395192387648315,4268058458069382912,18220503527409281911,15196185083363986396,10534395345326166961,12735320886729724895,8584452693074014208,13527619771150629739,2893598700884011051,12682612367582540317,18064243459833797049,8148428855155609213,13308454824166012599,1302290243807545784,13759305065352925714,12123110451738939825,13301552729884851195,5425446168704835480,13374074472882737183,13912226977082292411,4905748470409612492,12622301225732561755,3118701242445116085,6614679729863463860,9531789306937789531,12974425566522147807,5095458002170199999,5206920655936777324,3105180833684472078,127665]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w82,w3,w4,w2,w8,w139,w103],[w131,w82,w83,w3,w2,w19,w103],[w82,w3,w4,w569,w2,w19,w103],[w82,w3,w4,w2,w19,w44,w103],[w14,w82,w83,w3,w4,w19,w103],[w143,w82,w83,w3,w4,w19,w103],[w82,w83,w3,w4,w2,w19,w103,w250],[w115,w82,w83,w3,w4,w2,w19,w103],[w3,w4,w2,w570,w8,w19,w103],[w82,w571,w3,w4,w2,w19,w103],[w3,w4,w2,w572,w8,w19,w103],[w14,w417,w3,w4,w8,w19,w39,w103],[w573,w3,w4,w2,w8,w19,w103],[w82,w3,w314,w2,w8,w19,w103],[w82,w3,w268,w2,w8,w19,w103],[w82,w3,w4,w2,w52,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 509 [13249451448428354508,17425677435942175816,7735877302059556413,12877338534009554028,2096498967890224258,1266885451322167768,16126001982901233631,12391854315588688449,1159830329974819723,77343906641080816,11601555274870599937,13608711151443575050,17790308276425342458,3313452786444631613,18032939621306571206,4746721071107646493,142395412542517530,4463780524884656159,16122192578790261422,13371727946305288003,2157831962801933963,13277701916721395876,10062200421592106164,12096528861126167484,17886908072748513212,18067781858509307453,13025470892518383165,10067938463464246203,12050367974243260499,6583096570267993978,11212585500344564699,18119970823310618899,13308571337506250235,14108022503244345624,2575705715875562436,839089387740046500,795872629967859893,8121521435740728123,2140817024318378167,809332576437186827,4612878216728415063,4285661758510654855,13586715443023280213,4291042639474113467,5251141690439294779,244284211237628879,13484492233019481888,11169097649359666210,6403884353334092418,3667170280908569376,12991768781352989716,4943560695597853762,12809396168365802539,1469263305328270098,6706370628335230734,1779231571656095921,1696979258282]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w14,w79,w82,w3,w4,w2,w19,w103],[w574,w3,w4,w2,w8,w19,w103],[w82,w3,w439,w2,w8,w19,w103],[w82,w3,w395,w2,w8,w19,w103],[w82,w3,w4,w43,w2,w19,w103],[w3,w4,w2,w575,w8,w19,w103],[w319,w3,w4,w2,w8,w19,w103],[w82,w3,w4,w2,w184,w19,w103],[w14,w576,w3,w4,w8,w19,w103],[w82,w3,w4,w240,w2,w19,w103],[w14,w417,w3,w4,w8,w25,w19,w103],[w14,w417,w3,w4,w52,w8,w19,w103],[w82,w3,w4,w577,w2,w19,w103],[w320,w3,w4,w2,w8,w19,w103],[w82,w3,w4,w2,w186,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 495 [13623486590537490202,16661985758781097899,4276013593842369456,15812435519395412906,13674071807175121755,1025484757128651699,12974610703497540623,6031358598921109697,4282932900166056718,13166119251482304285,701945599598444479,4259611653987772848,4676781621004475165,8162321185078568222,18116705063630926292,11172941060797852667,12770822850325230635,16509661569327612097,10228186554004618000,4281792928004116753,4258357613407287473,4385445133883259553,4772423946409360460,13088781353056778826,2254961233001495124,13023765056465056696,15806328315300788061,12987339315738463035,13671997066868114869,15804779776246659749,2025734854067079196,14684973679256673323,3536341225874136092,15590717931931591647,628461819187125525,5875816357423618224,8192528558151634565,13545696794200027319,10439748625658251451,628446765889419231,4287720006856278286,16106800140309390303,1216171164759359459,1260864929324183568,12254312250752092944,3842493471630576700,13671997092117838503,12817240150001431997,144079800510701519,14757394366973284093,1254602118118087579,10042206751726989591,4258346999183622623,1620641]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w118,w3,w2,w220,w8,w19,w103],[w118,w3,w95,w4,w8,w19,w103],[w118,w3,w4,w2,w8,w19,w419],[w279,w3,w4,w2,w196,w19,w103],[w279,w3,w95,w4,w8,w19,w103],[w279,w3,w4,w2,w8,w19,w245],[w279,w3,w4,w246,w2,w8,w19],[w279,w3,w2,w220,w8,w19,w103],[w3,w4,w2,w8,w19,w578,w103],[w579,w3,w4,w2,w8,w19,w103],[w279,w3,w4,w2,w8,w19,w419],[w279,w3,w4,w580,w2,w8,w19],[w279,w3,w2,w8,w19,w11,w103],[w74,w279,w3,w2,w8,w19,w103],[w3,w95,w4,w174,w8,w19,w103],[w3,w4,w2,w174,w8,w19,w117,w103],[w3,w4,w244,w2,w174,w8,w19,w103],[w3,w4,w2,w174,w8,w19,w103,w195]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 484 [11172882776544446400,85661878789210288,238931801060432904,49727653997171230,7350706578589474656,14725464340498240261,11168961426792394976,6557517081036019935,87823551628095502,10228241908720386140,2251225871485153381,4036085111717874432,11172882788133141505,212759120632807600,6614679868267492528,17438205897101855835,4464773332058452349,1010990852064948303,17991883767030210379,73382190675356657,12685243430612250748,14105478271583170564,3490412919843505092,12684277784772032270,5477447752134537406,3523008909575176206,794348633423327967,5425671909757268187,17572818013082311628,18086666889120946946,16175853632922432688,17436160959055246512,12804020389796645739,4719192623715055873,16211827293013110791,16936631792452943536,1274993713430335744,1690283481980677624,1007002905912409083,8006307210820418713,6439337795206316127,10714265771570149813,13347420319921291743,3050027232039002003,5407590866108521273,5817230007995148025,17572777040151049183,17572857777753379003,16086278113207481724,3310921843606419211,4746676084422953958,13495983245846951101,987895028269144907]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w3,w4,w2,w174,w8,w19,w195],[w3,w4,w246,w2,w174,w8,w19],[w74,w118,w3,w2,w8,w196,w19,w103],[w118,w3,w4,w23,w196,w19,w103],[w29,w127,w3,w4,w174,w19,w103],[w14,w127,w3,w4,w174,w8,w19,w103],[w143,w127,w3,w4,w174,w8,w19,w103],[w425,w127,w3,w4,w2,w8,w19,w103],[w581,w3,w4,w2,w196,w19,w103],[w3,w4,w2,w196,w19,w243,w103],[w211,w3,w4,w2,w196,w19,w103],[w3,w4,w244,w174,w8,w19,w103],[w118,w3,w4,w2,w196,w19,w245],[w3,w4,w2,w196,w19,w103,w245],[w3,w4,w2,w196,w19,w245],[w582,w3,w4,w2,w196,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 540 [13602485839301941628,11209469986874593301,13380481324408636639,4746676018893610896,11180518917189375165,6582938822551403003,4746543440938671179,1157442777248880591,12812091973293095312,2035712766395810253,16076737531500950044,14670491152239605252,13187910922005105436,17877980862750936566,3725510663671957133,12338371024347401891,7556982120570025523,6486554770024061991,2098433775731095589,12983643550656346545,17572811497932399539,2454547558620406221,7124479234885869340,18404205107078963487,351034815206686525,17884027345363274646,16070168115129668637,18239472104326510359,16082440026748600125,3522004049300526852,770141434699121887,7382240572310085472,10136665479683518688,592469278603324332,12746266176161611904,16116891548228729651,12356693939984575064,1007328582019317963,2399841362429018255,5617678319682379552,12839769577886515265,2215402378561571264,16071951792807735472,17676822098904921811,5404490024586311309,17347289478993742827,414344272273953101,3566272598523306076,220121331854412464,14249916309350343224,16621697666781470565,9280520281061551024,14642950844843614048,11696375612964986662,576578089575430070,12849296550533895040,7332513163322443978,144689377414514931,3630268480844335112,12349824088662248953,7360322092881382898,17513947822184377211,770303617715437901,2558098328704921078]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w118,w3,w4,w356,w2,w196,w19],[w3,w4,w246,w174,w8,w19],[w118,w3,w2,w196,w19,w11,w103],[w74,w118,w3,w2,w196,w19,w103],[w118,w3,w4,w116,w196,w19,w103],[w425,w127,w3,w4,w174,w8,w19,w103],[w321,w127,w3,w4,w174,w8,w19,w103],[w3,w443,w4,w2,w196,w19,w103],[w3,w4,w2,w196,w19,w11,w103],[w74,w3,w4,w2,w196,w19,w103],[w168,w3,w4,w2,w196,w19,w103],[w3,w4,w2,w196,w19,w103,w277],[w131,w3,w4,w2,w196,w19,w103],[w3,w4,w13,w2,w196,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 509 [1126708463970026944,12730285398057168371,12754214176491964010,1006493566291742196,13781541646560414601,1157627181383922217,16073541125191766032,2038754364780251347,814002867630984091,13043795756972302235,836274943232688313,2353744302871415707,851708829828913119,12684830524748980347,16107124598440993283,16107278548736391956,13281535294573611938,14307364800463141770,17452525200002004419,5617734395708562301,7375819187388363617,2465736369618498099,573047827642476203,5616011686864090079,52250226921365329,16127938299368169244,9856210712231267649,8897856056924488223,46718971486122888,624601872975035339,17296339209665154072,1670263448868614177,16189033423130779536,1503924756803821042,621673644271316994,5899434530744351675,4074289524849593842,13531910182535379771,11736241797256219832,15081986361099388955,4259854119637977275,65866039211262141,8920231941582130674,15081986364722438267,13901398720007805218,842396370069073930,36395966024245451,10065556961323896891,4268071853148912768,16083794597467105923,13546830213072588564,9348271662010448840,57283807942527873,3625925169842297035,4150120383848361052,4373948769030351374,54178749]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w14,w3,w4,w2,w196,w19,w103],[w143,w3,w4,w2,w196,w19,w103],[w3,w4,w2,w196,w19,w103,w250],[w115,w3,w4,w2,w196,w19,w103],[w118,w3,w329,w2,w8,w19,w103],[w118,w3,w4,w2,w8,w19,w583],[w584,w3,w4,w94,w2,w19,w103],[w584,w3,w4,w2,w8,w19,w245],[w584,w3,w4,w356,w2,w8,w19],[w3,w95,w4,w2,w8,w19,w117,w103],[w3,w95,w4,w2,w8,w19,w103,w195],[w3,w95,w4,w2,w8,w19,w195],[w3,w95,w4,w246,w2,w8,w19],[w74,w118,w3,w94,w2,w8,w19,w103],[w424,w127,w3,w4,w2,w8,w19,w103],[w118,w3,w4,w94,w23,w19,w103],[w29,w127,w3,w95,w4,w19,w103],[w14,w127,w3,w95,w4,w8,w19,w103],[w143,w127,w3,w95,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 510 [3463635282479035843,4268526931383193080,15247362489096909667,264645590660091451,12338370963100984192,3920878115831897187,8897928819494637368,17549955691417051052,12948758479542880264,1066134628050096039,9225813689467972523,13598442786489873331,8897947345804049084,12332296104275664811,6486815940665980767,6920537354271775653,4036638165946213599,11530074919018020034,18089481643988295694,1010615823566265088,2159405677276182531,12322699984186171461,17631599726088421552,14700001731245270769,3310711983814148300,9623618526009621498,2158842763511079680,12695734477208477748,917809293983183612,807675650688928560,16072002591321426825,6578557612159007681,13525634273433570139,6614744661769744276,72077864563661772,13052803497134795184,16109393548238238911,13380803305150584145,12857658947873857424,6360736554626404,13599949140547497393,5439099373754947257,822201168974013622,1507466235816021489,5616973064376409870,3720308863842096722,1311501020261365727,3542121647948649830,11210108124816024853,2656880071402066331,585779919496917540,13146655976914258143,7092975915848560784,79479263]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w581,w3,w4,w94,w2,w19,w103],[w3,w95,w4,w8,w19,w117,w103],[w211,w3,w4,w94,w2,w19,w103],[w3,w95,w4,w244,w8,w19,w103],[w118,w3,w4,w94,w2,w19,w245],[w3,w95,w4,w8,w19,w103,w195],[w3,w95,w4,w8,w19,w195],[w582,w3,w4,w94,w2,w19,w103],[w118,w3,w4,w94,w356,w2,w19],[w3,w95,w4,w246,w8,w19],[w118,w3,w94,w2,w19,w11,w103],[w74,w118,w3,w94,w2,w19,w103],[w118,w3,w156,w4,w94,w19,w103],[w424,w127,w3,w95,w4,w8,w19,w103],[w322,w127,w3,w95,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 522 [797006150435079616,49770828132455647,7417979098034134880,12733868300849234096,4120997353470607038,16071940514800143883,3310340386936897316,12682340719208804395,17708158891981058238,1010022236737768205,16095876820059524594,3521928097982055320,836556260605895552,792927725509929963,16071939880656089405,43640765863211316,858951245225519947,17439716625264412096,2260995075334011437,5415284648240680463,5419851205642666463,10717358426529017675,5443460290852467311,5447949278058245099,16954728352526846875,8935224175267367691,13380803283058323353,5439265282335427008,5618534771049828353,17337533821256141603,5616006693091628317,13380212154952446259,13021236608495565232,17441886929611436222,1720199183219044466,13860956192732218979,222892311916449285,4036085111776652035,3387538910783904098,836300206181119936,5433112532578172060,72351614808842907,5616361804512891035,13741812548791545955,13874465349555564724,11696581879857673,12685830076598116107,619491149180669431,578994684729735088,9856128443912059819,13306741694684592284,16135140145639176320,16072843223574755736,16385004413287218615,1014297612359459105,9168763180696343058,16134301765832160479,21370236681256257]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w3,w4,w2,w8,w19,w585,w103],[w424,w3,w4,w2,w8,w19,w103],[w3,w95,w2,w8,w19,w11,w103],[w74,w3,w95,w2,w8,w19,w103],[w3,w95,w4,w23,w8,w19,w103],[w29,w3,w4,w94,w2,w19,w103],[w3,w95,w4,w13,w8,w19,w103],[w3,w95,w4,w8,w19,w30,w103],[w14,w3,w95,w4,w8,w19,w103],[w31,w3,w4,w94,w2,w19,w103],[w3,w95,w4,w8,w19,w103,w551],[w143,w3,w95,w4,w8,w19,w103],[w14,w3,w4,w94,w2,w8,w19,w103],[w143,w3,w4,w94,w2,w8,w19,w103],[w3,w95,w4,w329,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 532 [10932405373377956267,3509160838402429017,11217218412671086073,4385199112253036981,13448930782911155276,7375838140373514553,1953214285084858755,792769305206561195,2453331480063605003,16117144411983362315,13378957237403301940,9843034437527899642,9928405397290975617,17436806871151377275,8899315908449145117,8978907156715130552,6042515253089749915,698985039818450224,836280449381282203,13022634109098322353,14077189983625589945,12946505023527911479,6351577844527347248,16385845616760498981,63907121359171056,13335045106046291443,12901576029271969264,10935216759894117177,13218259199239633593,11169210387486716080,6644140655271684530,11173434210385344451,7039606375119559474,13401581588434335062,8938409459064196602,10227968326196199601,12735370027613227802,13741812570231725872,7328959547446310064,15795976246905968910,72504526534655411,13899059222872175259,233537211372633141,7136862577576024848,6153883146465860443,5236520007516206259,4122165416612830002,3646679141842619189,612572241146797979,16145687298803743616,576654406397755424,32843]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w3,w156,w95,w4,w8,w19,w103],[w3,w440,w95,w4,w8,w19,w103],[w3,w95,w4,w8,w19,w585,w103],[w424,w3,w95,w4,w8,w19,w103],[w586,w3,w4,w94,w2,w19,w103],[w3,w95,w4,w8,w19,w103,w587],[w322,w3,w95,w4,w8,w19,w103],[w3,w95,w443,w4,w8,w19,w103],[w3,w95,w4,w8,w19,w11,w103],[w3,w95,w8,w19,w11,w103],[w74,w3,w95,w4,w8,w19,w103],[w74,w3,w95,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 522 [11095101248898825371,4158147065714801819,11172039362245161371,15686936127859301131,836283369468311987,15200594570220515505,274752796217701244,12941991528520802067,16072101532577510960,12365051255753584708,806341193319938939,12869881466826963214,14077184511830602537,4123523925479001655,16360231877640145718,13367040896459301040,6525135365563529664,806338610388209840,11183649480925499897,859038861499255707,16598960957008091915,3797494682915072400,3003918652756528715,14077142160538384027,12338089645802786359,15122917973564993715,13020438322545702497,1846220542271144330,12876599536156666859,793955057468551449,8941316559881913567,2160935129877354992,13766987581939501,17313048563659440313,17359984608717788237,10055131830147944454,8380621040161846448,13884793504824662704,6845616904040659401,4403941404914765297,12732275099989893020,798348773192650224,4962698073553473545,3109326775431354,12889113352307679410,13743935887587429874,1028192818919505584,4017594669990801519,10020519827144250137,9806791261571323057,12710369764164174817,1572296236210671088,16092573069767442844,14477692576056866372,11284906971670612424,8277507177311103755,9993682741043863222,12757308725803857931,258436420594462]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w168,w3,w95,w4,w8,w19,w103],[w3,w95,w4,w8,w19,w103,w277],[w131,w3,w95,w4,w8,w19,w103],[w3,w95,w4,w36,w8,w19,w103],[w14,w3,w4,w94,w2,w19,w103],[w143,w3,w4,w94,w2,w19,w103],[w3,w95,w4,w8,w19,w103,w250],[w115,w3,w95,w4,w8,w19,w103],[w118,w3,w2,w24,w8,w19,w103],[w118,w3,w275,w4,w8,w19,w103],[w118,w3,w4,w2,w588,w19,w103],[w118,w3,w4,w589,w2,w19,w103],[w118,w3,w4,w2,w8,w19,w429],[w581,w3,w4,w2,w8,w243,w103],[w211,w3,w4,w2,w8,w243,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 511 [21266723847801280,4398609577792242643,12748284272278739712,5616183213878591156,558702200349200645,12721263810119796912,1778922617325690372,1851281920856513808,12759354011164940721,17921460489556413936,8003346343513513245,11179896564433813776,11185141897244671100,5618717458211385499,16839269364817137733,12734408131060805808,3004182665933633977,7332787314546850227,808830736016316470,15695924485468387,3509336612237683121,9468375242047763910,13741803954403752107,16975074060110329806,5407461624669864427,8938409469575842571,12706147617069009811,13380388804592197392,9015642103055692980,13020592527974853611,13210591533074788528,504543384099819021,13259213394669534203,240902400673628353,2656854403294556702,483855988785066109,3832658282043997179,220115290447525889,13189556708460990112,1010608101215107846,2162203638044440579,8118709262057406626,16169729619441725547,16198422409568813104,16071940727301603376,8575000260478267800,3522056161226764395,528292461619716992,9605604114752842510,2602506366823196160,13452498586492072416,2522127944555296269]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w3,w4,w2,w8,w19,w243,w245],[w3,w4,w246,w2,w8,w19,w117],[w118,w3,w2,w8,w243,w11,w103],[w29,w127,w3,w4,w2,w19,w117,w103],[w118,w3,w4,w2,w8,w19,w117,w103],[w3,w4,w2,w8,w19,w243,w11,w103],[w3,w4,w2,w8,w243,w11,w103],[w74,w3,w4,w2,w8,w19,w243,w103],[w168,w3,w4,w2,w8,w243,w103],[w3,w4,w23,w2,w19,w117,w103],[w29,w3,w4,w2,w19,w117,w103],[w3,w4,w13,w2,w8,w243,w103],[w14,w3,w4,w2,w8,w243,w103],[w3,w4,w2,w8,w19,w243,w39,w103],[w14,w3,w4,w2,w8,w19,w117,w103],[w3,w4,w590,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w243,w591,w103],[w424,w3,w4,w2,w8,w19,w117,w103],[w3,w4,w2,w8,w243,w103,w250],[w115,w3,w4,w2,w8,w243,w103],[w118,w3,w314,w2,w8,w19,w103],[w118,w3,w4,w327,w8,w19,w103],[w118,w3,w4,w2,w209,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 505 [18086557036791507852,17486346229165264816,13140196455082002573,12886983060317916862,16935417422397914608,6115618964554636043,11199060957460545724,16202313157035745387,554189779254173472,9570806916676382,12627527471177169835,11351934553773319391,17874431087483670539,507423208267113805,631928345555767211,10168549898401099534,144355079062254303,236758186464410295,483775279532806414,12370069816008314638,16173919343884159671,8104524430739274624,16845352327896508331,5616198461549035696,11581540039832887046,5815566940109394106,858793260500118507,17431693290080100253,17843114334941554253,16113648536857320733,5065971398109962296,7365009710152770783,3700964070034461952,13454345618040638960,11597707488255554413,837945210471888755,14209056063755034810,833289584862545091,13670395982493752115,13407123367450752437,806344005227437994,6092798239343344507,13671436671011224320,12370221653567389114,10122873042876017548,10230691503266717563,15820175698964740964,986381778440399787,5618997961507598851,1031412713691078821,17439360195869301795,6919233316581286221,774720296212189270,1089624882033185550,12683936311087378603,2558098328699833852]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_55 : List (List Nat) := [[w118,w3,w4,w2,w448,w19,w103],[w118,w3,w4,w2,w8,w19,w431],[w211,w3,w4,w398,w2,w8,w103],[w211,w3,w4,w2,w8,w19,w245],[w211,w3,w4,w356,w2,w8,w19],[w211,w447,w4,w2,w8,w19,w103],[w211,w592,w4,w2,w8,w19,w103],[w211,w3,w314,w2,w8,w19,w103],[w211,w3,w4,w327,w8,w19,w103],[w211,w3,w4,w2,w209,w19,w103],[w211,w3,w4,w2,w448,w19,w103],[w3,w4,w210,w2,w8,w19,w103],[w3,w4,w210,w8,w19,w103],[w211,w3,w4,w2,w8,w19,w431],[w211,w3,w4,w2,w8,w19,w451],[w211,w3,w4,w23,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_55 : LevelN true stop_T 7 stop_d_7_55 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 511 [45599156151780800,16095865827006291867,16169836422187977672,16198422409568813104,10228237984192397360,18086655450042923833,16169852717724532987,12330293795083223088,6921745714914310367,14753808163484612614,2307642768551513612,3242709794637465823,18113724215729700878,17631604399019851824,6629914405560700045,46810547914596412,3252757793412107762,2522128135542072752,14474322924884248000,14699937203864150031,157633004278079502,17748107801465577564,7349980854962794720,17441793942122144512,459373804978702157,12394089028289298992,16082625083940522207,6920537710179516532,7360937863640347871,13838265190509978368,12324698724542287351,15627291697209013760,3802098855486424679,12745204745150817177,13093580086290527577,12926187695892539837,13380803294217175060,15122830214414453184,11169212174049343435,12910043389869690896,12734408103920613689,13741807072708243641,922323191593747632,16077852271183921934,7905518655053170392,16094740142467723270,2832197573581603288,6584450705407298304,16875566377780576358,13993638054117417776,28898610961856101]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_56 : List (List Nat) := [[w211,w83,w3,w4,w8,w19,w103],[w211,w79,w3,w4,w2,w8,w19,w103],[w118,w3,w398,w2,w8,w11,w103],[w426,w127,w3,w4,w2,w8,w19,w103],[w29,w127,w3,w4,w244,w2,w19,w103],[w29,w127,w3,w4,w2,w19,w103,w195],[w118,w3,w2,w8,w19,w11,w245],[w74,w118,w3,w2,w8,w19,w245],[w118,w3,w4,w23,w8,w19,w245],[w29,w127,w3,w4,w2,w19,w195],[w14,w127,w3,w4,w2,w8,w19,w195],[w118,w3,w4,w2,w8,w19,w195],[w3,w4,w23,w2,w8,w19,w245],[w29,w3,w4,w2,w8,w19,w245],[w118,w3,w405,w2,w8,w19,w103],[w118,w3,w4,w432,w8,w19,w103],[w118,w3,w4,w2,w593,w19,w103],[w118,w3,w4,w2,w594,w19,w103],[w118,w3,w356,w2,w8,w19,w11],[w74,w118,w3,w356,w2,w8,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_56 : LevelN true stop_T 7 stop_d_7_56 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 491 [3323727852206612370,16311490236115984618,156063442910704433,13168448044423486378,17343609076952707514,8867042032312863117,16150607188210129275,18103612742625754610,17572937338037778795,17572987984292252205,13199486260247997375,11015559362443344543,1134819212807638966,586040799685378171,18059153690190707627,13229569751710361769,3701041411248590783,7556794862121382706,8421505024376835635,16078526504865631785,10512057911775140468,5616571180378031327,16070291389523292295,13601074745789248004,459120875917854133,18087881050013170096,16187377372416072448,14725587781362393232,10601614491269684315,13093084771439414841,7690659485842350949,2656845864721824966,13813118674482963202,16300148168433335098,6581266926987775536,2025500210324582619,5766214673011593296,36395973863005019,238785752100176043,3522039601357919019,12392764821339766845,7435384714525937584,14246500538605833734,17436160989874818572,5404572097184836603,10088406226057981727,7748880704624723888,8897823596113259264,2017781004378024704,10124093894133056032,11015781661126342584,153415019050681]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_57 : List (List Nat) := [[w118,w3,w4,w356,w23,w8,w19],[w29,w127,w3,w4,w246,w2,w19],[w14,w127,w3,w4,w246,w2,w8,w19],[w74,w118,w127,w3,w2,w8,w19,w103],[w118,w127,w3,w4,w23,w19,w103],[w118,w567,w3,w4,w2,w8,w19,w103],[w118,w3,w443,w2,w8,w11,w103],[w74,w118,w3,w2,w8,w19,w11,w103],[w74,w118,w3,w2,w8,w11,w103],[w162,w118,w3,w4,w2,w8,w19],[w118,w9,w2,w8,w19,w11,w103],[w118,w161,w2,w8,w19,w11,w103],[w118,w3,w23,w8,w19,w11,w103],[w29,w127,w3,w2,w19,w11,w103],[w118,w3,w13,w2,w8,w11,w103],[w14,w118,w3,w2,w8,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_57 : LevelN true stop_T 7 stop_d_7_57 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 487 [12746195142695859036,6640104287558340092,7386152803241241395,11173966472444293667,3148803162893246363,3194423371844869916,7127191651638950843,15695338916851613616,8885875435154202393,4677587594456488529,2167869867877845215,12761144287985352933,11216882280377174200,122073444899207775,12715766822957089800,2493159636946390975,17428949780058660616,9813216175564840720,586199162508786191,10227971639106189240,13527421366540728218,11897930021092843537,17847979711645724763,10439568628999043920,12289745043220984320,13164038568002252907,2670355341967372038,13442666604865368498,12689766062315208731,11034536934747410367,22791504005302528,12168480867039883487,122072186238271932,2513287932597566459,3389010534652772505,2513254345552724728,8872808208296727870,9574410587506551163,8867066398454256145,833234040159709969,16077328604268454411,13486067128027967713,835832895755723451,13364244417437698969,10230094209685036991,8136128319716890734,6437214540802918297,17359415007148881848,13364244407170077517,6456045834291683263,10062229]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_58 : List (List Nat) := [[w118,w3,w327,w8,w19,w11,w103],[w22,w127,w3,w2,w19,w11,w103],[w118,w3,w2,w36,w8,w11,w103],[w14,w127,w3,w2,w8,w19,w11,w103],[w14,w127,w3,w2,w8,w11,w103],[w118,w3,w2,w8,w19,w376,w11],[w162,w118,w3,w2,w8,w19,w11],[w118,w3,w4,w2,w272,w8,w19,w103],[w74,w118,w168,w3,w2,w8,w103],[w74,w386,w3,w2,w8,w19,w103],[w118,w386,w3,w2,w8,w19,w103],[w74,w118,w3,w2,w8,w453,w19,w103],[w74,w118,w3,w2,w272,w8,w19,w103],[w74,w118,w3,w23,w8,w19,w103],[w74,w29,w127,w3,w2,w19,w103],[w74,w118,w3,w2,w8,w19,w39,w103],[w74,w14,w127,w3,w2,w8,w19,w103],[w118,w3,w4,w2,w407,w19,w103],[w118,w3,w533,w4,w2,w19,w103],[w118,w3,w4,w2,w185,w8,w19,w103],[w118,w3,w4,w2,w8,w172,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_58 : LevelN true stop_T 7 stop_d_7_58 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 488 [16799125328760387296,16069406951561765376,802360424045357075,2170156541935264480,5616161612220953311,8147488570488446824,12859933688080766754,2454893335820513215,16780168651153781419,10974692508644649739,13744626582842028265,10914641049781440945,17501514880741145595,10428410727369402157,16181710517111119630,8864966459323375392,34757123422317312,65216570598660386,18307098333476728955,10447219771248271184,13164029075479535840,1004446684320018438,1089908531883745838,13573738903141732357,31671290838913668,16077855075019571639,18088342559977901332,9834589580185481230,12758566525807421628,18157237239570701195,5616525900583648187,9779719116047048576,16119823394303319640,9380461660012944004,1709029800753725828,16105481807112903345,9873261548053331688,9993734632198665439,13956857692411632143,12686253161099407552,1079463918913966576,12698759000611010224,15132124486521527850,772104418898849803,13237969021983983287,13418176757178958103,7269336788305143289,9314720340596476929,10228106798711984607,16553098539938311003,13538097319448898432,12745058525391389883,89041938135179]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_59 : List (List Nat) := [[w118,w3,w4,w2,w8,w139,w103],[w100,w118,w3,w2,w8,w19,w103],[w118,w3,w23,w220,w8,w19,w103],[w100,w118,w3,w4,w8,w19,w103],[w100,w118,w3,w23,w8,w19,w103],[w100,w118,w3,w8,w19,w103],[w118,w3,w4,w23,w19,w39,w103],[w14,w127,w3,w4,w23,w19,w103],[w118,w3,w4,w23,w19,w103,w454],[w143,w127,w3,w4,w23,w19,w103],[w118,w3,w516,w2,w8,w19,w103],[w118,w324,w3,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_59 : LevelN true stop_T 7 stop_d_7_59 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 506 [16105229096788384716,7750116100231002945,13166289296882633399,9546359479301814470,4299718881420290948,16116991338935040835,3718641217558527364,12746140270317854619,13635548811521373107,12949597374228672819,1419537742203926122,4256940554227487590,6072334629119082849,1261554508553962565,2603714876969044191,1462601012199207601,3536083435325236260,16362114342829744433,4265950844360385344,13129738608530503265,4653590572533552659,16074687640800511084,12981993100852285027,14077186195372723706,9389426029629487926,2376058781213342387,1419673845835899123,16089476865591119019,12770826419223054049,7636098451991640851,16871526208501364662,1019979695059544864,3076586519951801228,17933064918648564402,12734396486683504826,796662935480671374,795989153896196894,17429126841671323832,7473176738791867149,12830298946805042958,2484620940758136424,13802957477246382630,13370829549340478283,13020158635239848900,5439818336869475518,5444489750055168798,12902429495909375051,7375809046854460218,2690455141001257557,2581162186955880671,16078071530563100434,3303636263180052952,16087738943366101170,13280535729775966433]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_60 : List (List Nat) := [[w118,w3,w76,w4,w8,w19,w103],[w29,w127,w3,w4,w2,w19,w103,w250],[w115,w29,w127,w3,w4,w2,w19,w103],[w438,w127,w3,w2,w8,w19,w103],[w47,w127,w3,w4,w2,w8,w19,w103],[w118,w3,w268,w2,w8,w19,w103],[w118,w3,w4,w2,w52,w8,w19,w103],[w118,w3,w307,w2,w8,w19,w103],[w118,w3,w4,w2,w184,w8,w19,w103],[w3,w4,w2,w595,w8,w19,w103],[w596,w3,w4,w2,w8,w19,w103],[w118,w3,w2,w8,w435,w19,w103],[w438,w118,w3,w2,w8,w19,w103],[w597,w3,w4,w2,w8,w19,w103],[w3,w4,w598,w2,w8,w19,w103],[w118,w3,w4,w58,w8,w19,w103],[w14,w452,w3,w4,w2,w8,w19,w103],[w118,w325,w3,w4,w2,w8,w19,w103],[w325,w3,w4,w2,w8,w19,w103],[w14,w599,w3,w4,w2,w8,w19,w103],[w600,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_60 : LevelN true stop_T 7 stop_d_7_60 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 481 [7268547277594972780,4995251423422886433,2161204312988197185,12199673412307967955,6218904080765286434,1225441600505242079,4919423895764409115,11190120832451713911,14961023472707940536,3875826337594473273,3785521520213968003,1033670011918695091,6889326120864898937,7057636724680029364,16076826134887588676,3585369658473171681,12704543498303429390,5493324736147797433,10956034858168306748,828861391175373579,6619007271852022539,4340345123356072795,1720264010907005152,15780865642064817014,16145434467220088539,12690709820417636784,9224867447754657727,11188097179355075854,18157255290207050632,14178398955076302776,12686200362077389764,1034435619053892089,4344913758555848112,1052252795735485260,13066076164616829355,16194299627270781305,3751115014306311057,4847671133357158634,5814259636375690739,17411793542725520887,16120439127951786061,4883244241174794100,1057225370301183061,14822953574994704299,16073772442809399496,16118152143984073265,12882632463869750979,16117163822712938266,13211054279350940497,16157873453407114943,15815129955478144816,3521928003061867952,4992]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_61 : List (List Nat) := [[w601,w3,w4,w2,w8,w19,w103],[w602,w3,w4,w2,w8,w19,w103],[w118,w3,w26,w2,w8,w19,w103],[w118,w3,w543,w2,w8,w19,w103],[w118,w3,w4,w28,w8,w19,w103],[w603,w3,w4,w2,w8,w19,w103],[w3,w4,w604,w2,w8,w19,w103],[w118,w3,w4,w560,w8,w19,w103],[w118,w197,w3,w4,w2,w8,w19,w103],[w197,w3,w4,w2,w8,w19,w103],[w605,w3,w4,w2,w8,w19,w103],[w120,w3,w4,w2,w8,w19,w103],[w606,w3,w4,w2,w8,w19,w103],[w118,w3,w445,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_61 : LevelN true stop_T 7 stop_d_7_61 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 513 [8585360311107472444,2277460911908251427,8924827536646515583,12325836175144366715,16861530744517577788,12743903452449446656,9237129568116736229,8430834276115421987,760528551045761287,13164038182116199095,2170743838044829622,2397106026710830107,13198562982641082602,5167799993218562854,868099249984243013,16865474891216040731,7742720693327825712,3761744200308080563,271558222747424130,17991896845105951502,12686177314812901361,14106615196671065533,10843429209885435540,13066083488836366134,13093753966463248761,13093290451632698557,12335616888672566069,3761744134677420851,2657065599358883202,4354384762644418811,4995436833845038156,1138141580216683483,14689576277389335413,13600556276010513679,14666339360815427868,16483240739133783217,1054083315771653120,1054083589764660656,14105608339165396400,12228529967758296260,6605615012293491130,16275863423254506331,1115613485849884607,13852135308563184309,16861530744516509924,48147279338511104,7411758408668286683,650617691136860928,6559211900786117390,577873657891709019,129675808]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_62 : List (List Nat) := [[w118,w3,w198,w2,w8,w19,w103],[w118,w3,w4,w2,w186,w8,w19,w103],[w74,w3,w4,w2,w8,w11,w103],[w607,w3,w4,w2,w8,w19,w103],[w361,w3,w4,w2,w8,w608,w19,w103],[w361,w3,w4,w609,w2,w8,w19,w103],[w3,w610,w4,w2,w8,w19,w103],[w361,w3,w4,w2,w8,w11,w103],[w361,w3,w4,w23,w8,w19,w103],[w29,w567,w3,w4,w2,w19,w103],[w166,w3,w4,w2,w8,w11,w103],[w166,w3,w4,w2,w8,w103],[w3,w4,w2,w611,w8,w19,w103],[w3,w443,w2,w220,w8,w19,w103],[w100,w3,w443,w2,w8,w19,w103],[w3,w443,w4,w23,w21,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_62 : LevelN true stop_T 7 stop_d_7_62 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 470 [13321393166264880332,2159397715721291641,11380615501252885263,16099062016223326256,7771936512231805425,289386422636256107,14178672823662719207,12942052254449441603,16553470501654854073,1228098089898588592,13409249887513785163,5072394330191370041,13234521663979762858,11207396244285928893,10454953241222556571,4735166409283647161,7740411881774198265,8454203158853032209,12804689572946737786,1271386410135721409,863560242411145998,11212630580483948897,12273903880105622391,8124971511515782779,6781131773239728414,12747159508433439756,12819129102845908662,8192260897364752063,1954117013941622846,4665498265211071454,17312089296740044272,6803551596063702669,289615671887416380,11172152456064498298,8939104015895346615,8015827976748711361,9170473097571113883,8943659185888513606,1027580140093623748,4656152127907450355,12759723447362433204,11245817095238365360,14538152988900111857,5843896715393810105,12757313067816448270,12745532526880213790,1062480835193540112]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_63 : List (List Nat) := [[w459,w3,w4,w2,w8,w19,w103],[w130,w3,w443,w4,w2,w8,w19,w103],[w3,w4,w612,w2,w8,w19,w103],[w74,w9,w4,w2,w8,w11,w103],[w9,w4,w23,w2,w8,w19,w11,w103],[w14,w9,w4,w2,w8,w11,w103],[w9,w4,w327,w2,w8,w19,w103],[w9,w4,w2,w8,w19,w16,w103],[w211,w9,w4,w2,w8,w19,w103],[w22,w9,w4,w2,w8,w19,w103],[w9,w4,w2,w8,w19,w376,w11],[w9,w4,w2,w8,w19,w376],[w74,w161,w4,w2,w8,w11,w103],[w161,w4,w23,w2,w8,w19,w11,w103],[w14,w161,w4,w2,w8,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_63 : LevelN true stop_T 7 stop_d_7_63 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 454 [8455303053502598204,15806328315311520423,1740314505739595117,17780132274910831839,14178388299794669500,12331166161050252483,13234521663979615016,12805906036786836925,12736394982881110417,16262534064777511137,10523158745474645936,15144412422120168731,13383741025022769557,4746683822376341937,10502043324317221064,12804219435279658489,14968271892779880383,13356793984509526211,14491336925448772497,6670430062069727670,17802564734994806217,65621284676997186,13892492196222607362,1010957920596184268,711322487645741065,868069845009992716,13889316489338932751,15032445039028580899,4549110662678141986,922336376071048447,10555630485739915970,10580047098465743074,43133892709892128,12736195191443169481,10943964727782460623,6507129581288300688,2995370597453711650,13898584404462252466,54256164436742336,14600402440986608137,14577573346282319351,5616809305745237215,16106272573278331642,17415904692222402240,3120424531322194509,868098575322123769,10377383814816865051,17348078733690420729,868134034149603917,17350855388492942841,169]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_64 : List (List Nat) := [[w161,w4,w327,w2,w8,w19,w103],[w161,w4,w2,w8,w19,w16,w103],[w211,w161,w4,w2,w8,w19,w103],[w22,w161,w4,w2,w8,w19,w103],[w3,w4,w366,w2,w8,w19,w11,w103],[w3,w4,w366,w2,w8,w11,w103],[w74,w3,w4,w2,w8,w376,w11],[w162,w74,w3,w4,w2,w8,w11],[w100,w3,w4,w2,w8,w19,w11,w103],[w3,w4,w2,w8,w19,w11,w490,w103],[w57,w3,w4,w2,w8,w19,w11,w103],[w57,w3,w4,w2,w8,w11,w103],[w3,w4,w462,w2,w8,w19,w11,w103],[w3,w4,w462,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w326,w103],[w96,w3,w4,w2,w8,w19,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_64 : LevelN true stop_T 7 stop_d_7_64 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 473 [15568822642373085385,580841214029045213,13262979651969109488,10957137096727704273,17342533110970910735,279100516775983693,16799041297018003457,17370103452264358400,3268306034620551184,652466301217607152,655800549386805024,64651477592700975,1012764425125375277,12836597806898751535,16078591319527530721,3671026335679903924,2510112146955838255,3476215755399180095,18388077375714885666,2745471682375469901,11000894773832773423,9587998745299015431,3312759782728511721,13218368681292633277,13342876428833724086,7740293633921674018,13813638126385672384,2995710413369165503,17348077900409517746,648771990476988329,17780413275234181298,12770821215133340293,12754396796784692722,5616018476065555456,8965536539437171915,4689392410546608207,13668331745338200449,11880317267004010774,12793331321637746876,16103987495501400968,2892353781825060260,5493524365535983891,4950786089296874556,8771239230183774023,17992966121704879115,807467095642864461,5493269771281189787,4313391941006937148,4320392342215000240,12682600154031348283,2357594115367353789,16883429620893568505,11381224132352019346,199529596171402034]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_65 : List (List Nat) := [[w96,w3,w4,w2,w8,w19,w103],[w3,w4,w23,w21,w19,w11,w103],[w3,w4,w23,w2,w19,w11,w39,w103],[w14,w3,w4,w23,w8,w19,w11,w103],[w14,w3,w4,w23,w8,w11,w103],[w3,w4,w23,w2,w8,w19,w376,w11],[w162,w3,w4,w23,w2,w8,w19,w11],[w162,w3,w4,w23,w2,w8,w19],[w3,w204,w2,w8,w19,w11,w103],[w130,w3,w2,w8,w19,w11,w103],[w3,w4,w327,w8,w21,w19,w103],[w15,w3,w4,w2,w8,w19,w11,w103],[w15,w3,w4,w2,w8,w11,w103],[w3,w4,w2,w8,w328,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_65 : LevelN true stop_T 7 stop_d_7_65 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 484 [796701402034097212,13448792655002942372,1502794569395959123,14103525593441484215,4268247304227374013,17345960358632616882,4260671393916210829,5498317779876765499,4283659854986481467,17486505444698079759,791330799418008861,804106796705940191,1011920895218676194,17481585236778099954,4345395553303788365,2677606442613993698,12759277348504597029,16079242821081180344,12732251762284346052,11214282187086885808,830058450593680875,16121846479749855006,9833478452181523652,5616247952473966677,13302557911260314618,795774074377310384,12737551091605543099,16130853662476574655,13310029299781531044,11004030783505428484,3314298442172042571,13033376974531797164,2511968394686623758,15398421903195519455,13602485819740313016,13033141081646974197,10199927036518670859,12819735117024930155,10629303807604040113,11095738232358568112,1955172653067800917,8574977595497570331,17428664543750420309,10531039766425120248,16071606173847016713,16078961180689694404,12898347082736073201,10200075473027550713,15338990753129820723,11546653777544414529,5618175522876778463,2599411351975490829,7733337251689714911,15346844620535443307,3343886569009569682,5828375134180814638,4344913859961300261,8463803213608509260,13670468285837824083,898485]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_66 : List (List Nat) := [[w203,w3,w4,w2,w8,w19,w103],[w162,w3,w4,w2,w8,w21,w19],[w3,w329,w2,w8,w19,w11,w103],[w3,w76,w2,w8,w19,w11,w103],[w3,w4,w23,w2,w8,w19,w11,w103],[w3,w4,w2,w8,w19,w60,w11,w103],[w3,w4,w2,w8,w60,w11,w103],[w3,w4,w2,w8,w19,w330,w103],[w3,w4,w2,w331,w8,w19,w103],[w29,w3,w4,w327,w8,w19,w103],[w14,w83,w3,w4,w8,w19,w11,w103],[w14,w83,w3,w4,w8,w11,w103],[w162,w29,w3,w4,w2,w8,w19],[w438,w3,w4,w2,w8,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_66 : LevelN true stop_T 7 stop_d_7_66 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 471 [5899781740266045500,13389372120400670734,14924363731320068877,3009775818680861407,16365899788414050546,10385351480332106944,17468071149524766194,419079956893231890,685356311406563551,12035588576417361401,1009819116996622967,2157471318411880994,7052515733897797414,16091095358042405267,795732618135863281,16799266615686034548,10746246033627237872,10570709504132979311,13051287054044524302,6351113455200678400,12325781296629004819,11574655297728457643,12325772610990438324,13271527572058283506,2642278048526629554,12065761539897241374,16315252043380240170,5493269802289943280,9430273934302923836,4148420408559667468,9585237827792874992,11364189003799321344,3311486875889525215,12733742481875853088,17952001248584167312,10924512906615295309,3700852627619961716,3619117543789224704,12836761307939484587,5616642286196208441,8511233511760287565,11334984529976565259,2202737085231980441,11083288011831891167,17346150723842400014,2203491193541218365,17501830580364726107,3226184530556964692,2970650766413717250,2870164409889268365,17449546561186346674,13165905067192383314,1040685838904639713,16453227]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_67 : List (List Nat) := [[w14,w3,w4,w2,w8,w11,w103],[w47,w3,w4,w2,w8,w11,w103],[w377,w3,w4,w2,w8,w11,w103],[w3,w4,w13,w2,w375,w8,w11,w103],[w22,w3,w4,w13,w2,w8,w11,w103],[w3,w77,w2,w8,w19,w11,w103],[w78,w3,w2,w8,w19,w11,w103],[w3,w4,w327,w8,w19,w30,w103],[w14,w3,w4,w2,w8,w11,w39,w103],[w3,w4,w327,w2,w8,w19,w39,w103],[w3,w4,w58,w2,w8,w19,w11,w103],[w14,w3,w314,w2,w8,w19,w11,w103],[w3,w314,w2,w8,w19,w11,w103],[w14,w3,w268,w2,w8,w19,w11,w103],[w3,w267,w4,w2,w8,w19,w11,w103],[w3,w267,w2,w8,w19,w11,w103],[w3,w4,w10,w2,w8,w19,w11,w103],[w14,w3,w4,w327,w8,w19,w11,w103],[w14,w3,w4,w327,w8,w19,w103],[w14,w17,w3,w4,w8,w19,w11,w103],[w14,w79,w3,w4,w2,w8,w11,w103],[w14,w3,w4,w2,w375,w8,w19,w103],[w14,w3,w314,w2,w8,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_67 : LevelN true stop_T 7 stop_d_7_67 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 493 [13165593273990334612,574650641302086070,10761800371710433433,17875199549362605675,7713590957080044445,9574520991281807643,13606746119717959539,7743680659146649830,16076560994317245291,12760587465107844627,1660544856323241654,11470537940881312625,8906179542987520479,18129649816706943355,12876988817593440763,796584139853773202,13670489163503258079,6127589467297419199,1953155394545824288,8120183665141988025,4299692113014012311,11015872854039137425,12266129710069302495,1666344527813878283,3751372471962677251,161848228029406832,8070651774827034383,11034659094359928944,16193742528713985539,3417167851981649392,13957138835759477375,13821493582444623558,12733695485027449530,3593770376784494512,16272703723153240346,12730456848138885073,4041028462778493834,9292544542533181807,3459668084046403755,1953214869229591351,13814566941124810086,12822733116316255503,2457592385580889743,8637623975866306785,12915000818822565363,16107556759665875753,1051620318915432676,13814644005251169211,2575427983]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_68 : List (List Nat) := [[w14,w3,w268,w2,w8,w11,w103],[w3,w267,w4,w2,w8,w11,w103],[w14,w3,w4,w2,w8,w25,w11,w103],[w14,w3,w4,w2,w52,w8,w11,w103],[w3,w4,w10,w2,w8,w11,w103],[w14,w3,w4,w2,w8,w189,w11,w103],[w14,w3,w4,w327,w8,w11,w103],[w14,w17,w3,w4,w8,w11,w103],[w14,w3,w4,w2,w375,w8,w11,w103],[w14,w22,w3,w4,w2,w8,w11,w103],[w14,w3,w4,w2,w8,w376,w11],[w162,w14,w3,w4,w2,w8,w11],[w3,w4,w327,w8,w19,w16,w103],[w3,w4,w327,w2,w375,w8,w19,w103],[w22,w3,w4,w327,w2,w8,w19,w103],[w3,w4,w327,w2,w8,w19,w376],[w162,w3,w4,w327,w2,w8,w19],[w613,w3,w4,w2,w8,w19,w103],[w3,w4,w2,w8,w108,w11,w16,w103],[w235,w3,w4,w2,w8,w11,w16,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_68 : LevelN true stop_T 7 stop_d_7_68 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 489 [13832770251169306312,814583960278080395,9359851698769148859,5618431085546044331,1019007920349166382,4025976687574657835,3117249885448353469,9910189937807925937,9373080500994105239,12805105641425770377,9363333236048546747,8579792399192985080,11382867211240906232,17861160556913671044,3548258940099532111,8689665655606646648,11221766931926845591,12747869885239461881,16492069196926656447,1049478482447414610,18157275296585868511,17560906684762594079,16790050528412258349,18095215482706571761,10917873245387804237,16108783091795753368,16090039823816177124,13516075321896375571,3128712613222640427,7718620504218254108,13517942675337169259,13963810229556733625,7781073279820458897,10656888468290665467,11066643897342978923,14046639314949367007,8159952542364201152,14186175460981071769,1073228476168744605,3312119209918473200,16071414639491044617,3006956296172864089,4151010064526324314,16119192024688568744,459374522604316306,13165876263668987056,15983528610224914365,13523656118868817341,10860853784855993292,10860750370401017963,14178672802862885805,11183936550880280739,6583096570176477151,12914549262177911515,3310358692329073449,16116992519041179536,5617102400312439284,13555766707435085647,13408305758698799030,4218143223]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_69 : List (List Nat) := [[w3,w4,w2,w8,w19,w376,w16],[w162,w3,w4,w2,w8,w19,w16],[w3,w4,w2,w209,w19,w11,w103],[w3,w4,w210,w8,w19,w11,w103],[w211,w17,w3,w4,w8,w19,w103],[w211,w3,w4,w2,w8,w19,w376],[w162,w211,w3,w4,w2,w8,w19],[w3,w4,w2,w20,w19,w11,w103],[w3,w4,w212,w2,w8,w19,w11,w103],[w3,w4,w212,w8,w19,w11,w103],[w22,w3,w4,w2,w8,w108,w11,w103],[w235,w22,w3,w4,w2,w8,w11,w103],[w22,w3,w4,w2,w8,w19,w376]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_69 : LevelN true stop_T 7 stop_d_7_69 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 448 [207080781699030044,16267564924509732909,16069336858231851777,17297976485636797940,413422680290389837,2513043824022884443,13889648807838224018,134827107857509384,10583388952972287756,770117738545674497,5616052035151585070,11593010488563924999,10326187356624455840,702736699013324544,16069229401628078204,12723393387243108020,16202880860073984,12721414409386832153,13784938393994481140,16198618759795964160,17339123413018342322,14937862248483381425,18096089122442764185,27268970616775376,15392728138323910603,6980692050659641264,1144184737414582054,14700001731249131774,44840223083913420,1104753347344571890,11880261358817505824,1359941187192222250,3323725923773656561,15720393001988428111,18208879361664540457,14627794880695566157,8111733898434895708,12914978518075464120,10092670078677196275,3144883814749298466,1359976371578740210,10272133380453248498,4267311449932442290,15320667906473075635,8715221029445870242,2459068736456080168,11380798341682952079,3314420026129234694,423145254494199601,13814747901720960502,18136393581625141206,12885607464548229106,13597700642909764799,6770823163184804300,14685110276452974624,13776453930835499883,2093834704375513324,52171]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_70 : List (List Nat) := [[w162,w22,w3,w4,w2,w8,w19],[w74,w3,w267,w2,w8,w19,w103],[w269,w3,w4,w532,w8,w19,w103],[w269,w74,w168,w3,w2,w8,w103],[w3,w4,w366,w2,w8,w453,w19,w103],[w74,w168,w3,w2,w532,w8,w103],[w74,w3,w77,w2,w8,w19,w103],[w74,w3,w4,w2,w470,w19,w103],[w74,w3,w4,w472,w8,w19,w103],[w614,w3,w4,w2,w272,w19,w103],[w614,w74,w168,w3,w2,w8,w103],[w3,w4,w366,w2,w272,w8,w19,w103],[w74,w168,w3,w366,w2,w8,w103],[w74,w3,w4,w366,w8,w19,w30,w103],[w168,w3,w4,w366,w2,w8,w103],[w3,w4,w615,w2,w8,w19,w103],[w3,w4,w366,w2,w8,w616,w19,w103],[w617,w3,w4,w2,w272,w8,w19,w103],[w617,w3,w4,w2,w8,w19,w103],[w3,w4,w23,w366,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_70 : LevelN true stop_T 7 stop_d_7_70 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 495 [16704692128933702491,2370778159222471872,17367532876062390558,15653940362920079453,153724782044670754,15051854923263712800,9749647180464168439,12804213312858993124,18157237456858530482,10670312150415589675,1027580151887833899,4733495146648559531,12341762658980151624,12802478872659166687,10958121721292030434,1949662363738739860,2369250452061297420,8492477643637877522,9523753232431859028,4806114582495250196,4731673888655328364,9523753581148384066,4808724957526811668,11836378672689596100,12982543195515589646,12746335403257850956,9431684084660198906,10229019035324938719,2370037869739302672,10683014133030258143,12776155650452318687,1018110668580044726,11213218280180343473,5300760811814337039,13455269883577858377,2455666551093833921,13205769165505279665,10698434469908834634,5493284798540629140,11173719878392302652,6583096554607458739,1385343117333564379,4883244241010669637,8329296826456454314,9310743370531560411,6677619121111808440,11790953055768679875,7181887813219718052,1448627]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_71 : List (List Nat) := [[w29,w3,w4,w2,w272,w19,w103],[w3,w4,w366,w8,w19,w30,w103],[w14,w3,w4,w366,w8,w19,w103],[w3,w4,w366,w2,w8,w19,w39,w103],[w14,w3,w4,w2,w272,w8,w19,w103],[w74,w166,w3,w4,w2,w8,w103],[w74,w166,w3,w2,w8,w103],[w74,w168,w3,w23,w2,w8,w103],[w74,w168,w3,w2,w8,w21,w103],[w74,w29,w168,w3,w2,w8,w103],[w3,w4,w618,w2,w8,w19,w103],[w619,w3,w4,w2,w8,w19,w103],[w74,w3,w4,w2,w8,w19,w490,w103],[w74,w3,w4,w23,w21,w19,w103],[w74,w3,w4,w23,w2,w19,w39,w103],[w498,w3,w4,w2,w8,w19,w103],[w74,w3,w4,w2,w8,w274,w19,w103],[w3,w4,w2,w8,w274,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_71 : LevelN true stop_T 7 stop_d_7_71 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 491 [8781816542202141508,2497828441336626309,13236556199684644181,13455268531351603063,8373118285057695679,7357504838318902707,13816963613358000247,4254229542752396192,2169458536038906291,1954117022313124983,5206643519329134348,4475186537087189320,17582437741183917556,4497749804356593309,9762079070425194011,2191867727820856817,5863107332798119451,8277969336193149720,13956868211410147083,13816963053425442480,2213777676733116822,16316926228099831263,15479084884180497009,7719748183372198294,2846882051757177851,7719751519130360690,10527084628637645819,13025470892468173601,1014349025252571320,1186041381842422539,13923867523766664631,12269305824329123011,15780528291340134981,4806104708967783387,4263566629854778427,795800405798466481,12761425747602378932,2414314202782912793,13309779404999301297,10474802992455151896,11317980588862910689,12732723675042013085,4367660042871876275,13448933008777956428,4806112340493578825,4329953616903803476,7578988706897083468,1576004930376271889,709216515131781512,58883161527]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_72 : List (List Nat) := [[w74,w3,w204,w2,w8,w19,w103],[w74,w130,w3,w4,w2,w8,w19,w103],[w74,w130,w3,w2,w8,w19,w103],[w74,w15,w3,w4,w2,w8,w19,w103],[w620,w3,w4,w2,w8,w19,w103],[w621,w3,w4,w2,w8,w19,w103],[w74,w3,w329,w2,w8,w19,w103],[w74,w3,w76,w2,w8,w19,w103],[w74,w3,w4,w2,w8,w19,w60,w103],[w74,w14,w83,w3,w4,w8,w19,w103],[w74,w78,w3,w4,w2,w8,w19,w103],[w74,w78,w3,w2,w8,w19,w103],[w74,w3,w314,w2,w8,w19,w103],[w3,w477,w4,w2,w8,w19,w103],[w622,w3,w4,w2,w8,w19,w103],[w3,w275,w4,w23,w8,w19,w103],[w3,w275,w4,w8,w21,w19,w103],[w29,w3,w275,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_72 : LevelN true stop_T 7 stop_d_7_72 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 534 [12804211249262319447,18157237458516329138,1155315239126309471,1945742323857692127,17831028356508874779,3313828952564023645,1770299420476366769,4773240428863554900,5493443070430513119,6145642536668445772,13536513555074385819,18001196377593446843,5900907710156384413,13095827017778344974,3117252084478688693,10065556863189564459,1347385016895347483,6288926271774093633,12982633745412867927,1477431551842501041,13303898417915196487,12368021632740991666,16111048627788100779,12353828361763259273,1945649232235989519,16076367090478135323,12361532134567380105,14607346819507387259,12806191149676170891,8072440066184297393,14107969528085331895,4018552038593186228,4890638390309657468,12733817562403740430,13380530786094799737,836432727715197712,5493436394511217843,6140547709650222156,3293738528926207603,11183453277542114908,872304263832169138,4009182728475249500,3629324069852492010,806391418542481208,12733575826561773751,7884971832902355808,12734406381553693525,7865311818009284128,12736392736848983735,8228639690804065073,18116704988336880307,12914552789140663291,440958193193]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_73 : List (List Nat) := [[w29,w3,w533,w4,w2,w19,w103],[w3,w275,w4,w314,w8,w19,w103],[w211,w3,w275,w4,w8,w19,w103],[w3,w477,w275,w4,w8,w19,w103],[w3,w275,w4,w8,w623,w19,w103],[w624,w3,w275,w4,w8,w19,w103],[w622,w3,w533,w4,w2,w19,w103],[w3,w4,w2,w276,w8,w19,w103],[w168,w3,w2,w220,w8,w19,w103],[w100,w168,w3,w4,w2,w8,w19,w103],[w100,w168,w3,w2,w8,w19,w103],[w57,w168,w3,w4,w2,w8,w103],[w168,w3,w4,w23,w21,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_73 : LevelN true stop_T 7 stop_d_7_73 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 507 [11173431921500490779,2792161085470979995,12275041937278073740,1948962978185418674,16150481169500846860,13222691788894011424,12686090401849786294,27687842184626609,13210429532636831499,3460566298504657670,12905922560708313648,136064612728946881,807311875112445407,3685844175174447287,13345908092131991307,7857685188661961440,809673624078496365,15164524645891236366,868098978778671990,16117036315475763995,2792161085475730725,9286997537216226908,1306519708844321458,18116700006835138816,3004507571441789947,4299566654920796571,16936696022272064683,13231773274788215787,13413372304527768176,12338651720651616736,1204555348221784245,12757323035732457371,1010987795850239472,16205145468243697139,13740740918814570928,1279688532467683518,2728912147431025419,2612291339885755261,12861205147868847896,242614658712669082,2728953434693438987,4933867087521167796,16999693985962003435,17345646997735862457,16071958050481316701,1228095873477424537,1635114610499469588,17199543892592473777,2358409258916244352,12731880818394991515,2355634440708972025,3220283451203925471,6769106000452250524,13120638328031486483,6007222125462229280,246464178]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_74 : List (List Nat) := [[w14,w168,w3,w4,w23,w8,w103],[w3,w169,w4,w2,w8,w19,w103],[w15,w168,w3,w4,w2,w8,w103],[w625,w3,w4,w2,w8,w19,w103],[w168,w3,w4,w2,w8,w60,w103],[w14,w83,w168,w3,w4,w8,w103],[w14,w626,w3,w4,w2,w8,w103],[w168,w3,w267,w4,w2,w8,w103],[w14,w168,w3,w4,w2,w8,w25,w103],[w14,w168,w3,w4,w2,w52,w8,w103],[w168,w3,w4,w10,w2,w8,w103],[w3,w2,w220,w8,w19,w103,w277],[w100,w3,w2,w8,w19,w103,w277],[w3,w4,w480,w2,w8,w19,w103],[w481,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_74 : LevelN true stop_T 7 stop_d_7_74 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 465 [17343564522581356728,836573434066219613,2548457637411548139,14105483763688464569,8585268637623174084,8455361148217675957,835086652708445147,16664491108874859999,1054441430915135153,6007222155847587538,4179520519709900978,1040988092469284466,8902540821866067882,2918536108758459003,16082955763014152875,13236778053623489829,8874186388291207719,16193626903552027499,18157118466974396848,8615595813377194251,16669347705093954331,5899449987157307826,4760553581980333755,4786037190019001131,1204576221891144468,12360895172035967439,8583320238072445624,10041720380056497003,10019576798393695371,11230585204145589680,12808285011610501296,6769489867984011954,16090037501358189411,1021063174175832256,13484051231150123388,2373976631786285867,1093137946156673931,14180063654656913586,5448084753200957875,3592635885889107019,826896187651045809,16112539942495565723,12732603244152993845,15799688267123242169,11796521970776646875,13095824757867500474,12876557366693445045,6769952237972337331,10032660130439248787,11067]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_75 : List (List Nat) := [[w3,w4,w23,w21,w19,w103,w277],[w3,w4,w432,w8,w21,w19,w103],[w3,w4,w2,w8,w627,w19,w103],[w3,w329,w2,w8,w19,w103,w277],[w3,w76,w2,w8,w19,w103,w277],[w3,w4,w2,w628,w8,w19,w103],[w29,w3,w4,w432,w8,w19,w103],[w629,w3,w4,w2,w8,w19,w103],[w3,w4,w337,w2,w8,w19,w103],[w3,w4,w219,w2,w8,w338,w19,w103],[w339,w3,w4,w2,w185,w8,w19,w103],[w339,w3,w4,w2,w8,w19,w103],[w3,w4,w23,w219,w8,w19,w103],[w29,w3,w4,w2,w185,w19,w103],[w3,w4,w23,w2,w8,w172,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_75 : LevelN true stop_T 7 stop_d_7_75 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 528 [3082917063348398258,14638728348018026674,17055636570757707903,11185678539030210736,2932446931644707387,10019137758329709861,2433392454932323089,12935285881778675714,6582876111783719577,2025541397372488764,15837855536846851019,8816822893847884466,6583096465761727154,914261571007462331,15829516875513835707,13092117707649581858,17420682816985480085,15842304066176404359,3121754011055835979,10572556554282317099,2021600889165069499,12759465046115167004,13526880694415207253,15812905174125097650,12911823822589221723,14004887773895045349,12914555777323325029,737548329296505641,6582913912467594144,6642164817617959607,12869937103116571494,17633779211091297898,13671152599767433517,13230339002416696761,15824257502316034480,11802757243847619403,16225898103576408731,4344931562512509366,13212247783762512548,6644443005576918842,13382634392551239158,3876698531724212921,4847667751804059996,11649423910203776499,11759151184355899995,13934606959257498382,13092843218082745548,1277820652445821893,3410057627570965690,6614762885014574325,5240133052148340829,13812977641592185153,1275466411404539318,10199272931973445773]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_76 : List (List Nat) := [[w3,w4,w2,w8,w21,w172,w103],[w29,w3,w4,w2,w8,w172,w103],[w3,w4,w23,w2,w8,w139,w103],[w3,w4,w2,w8,w21,w139,w103],[w29,w3,w4,w2,w8,w139,w103],[w3,w4,w630,w2,w8,w19,w103],[w131,w3,w2,w220,w8,w19,w103],[w131,w100,w3,w2,w8,w19,w103],[w131,w3,w4,w23,w21,w19,w103],[w3,w4,w2,w8,w97,w19,w103],[w131,w130,w3,w4,w2,w8,w19,w103],[w340,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_76 : LevelN true stop_T 7 stop_d_7_76 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 497 [3599573330237873100,4836290440110077455,16252142912606002676,13168438651194947712,13095556354716120501,16089264931304131781,13281959395861795241,16989467545932891839,1765842138651383024,13602365174233363759,18354914634395663557,1509653590118755161,8149282265442043359,7740298963276493067,10281912223832334104,2259624332695089419,1377926608377045235,15151762009640355969,7858244875562616534,7743612830052354157,9569123758085200731,13166144555062923592,4768739919646864821,12792501866547215227,4344914241559178122,11914850817410829132,13093580085657033381,3709867512011916221,17536437166540561169,13052240459732835072,15789428837898635448,17514014911708902414,16490385206333973341,5023117445638779056,5034779127414055964,13937663164856251459,16075646335229751990,2374156457474069573,1268627150832997041,6079285685307904411,16071959157274726161,12649219771361005893,14633397913818544313,2241862295069201951,12865529739990921494,17518804897355277560,2022995158959841120,15837855579714060737,16075619696990073711,11941740106461840709,18282102039426247259,14077685901896342321,3241947109136680415,4448058569593766849,8670264204287777621,18139312637624409051,3444069617079394861,187832603013]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_77 : List (List Nat) := [[w131,w3,w329,w2,w8,w19,w103],[w131,w3,w76,w2,w8,w19,w103],[w3,w156,w2,w220,w8,w19,w103],[w3,w156,w4,w23,w21,w19,w103],[w3,w4,w23,w220,w21,w19,w103],[w479,w3,w4,w2,w8,w19,w103],[w3,w4,w2,w220,w8,w19,w103,w250],[w115,w3,w4,w2,w220,w8,w19,w103],[w3,w4,w23,w2,w8,w19,w102,w103],[w3,w4,w23,w2,w8,w102,w103],[w3,w4,w23,w2,w170,w8,w103],[w100,w279,w3,w2,w8,w19,w103],[w100,w3,w4,w23,w21,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_77 : LevelN true stop_T 7 stop_d_7_77 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 513 [7052507975188789436,13572541959864802806,4691778550227984315,15780854464520375243,5098745341682030865,5310946091336578523,13092721563833072239,12879207376274360005,13017360140873964610,1021077286954054733,13382386617288698641,1851994619472722739,13381514666706355679,11190208170959260464,2159962878946016411,8970215516784008165,6769984366993689419,11190208173280303988,1855116769972826571,836274917188767921,5425442319238908827,10055372739326488865,6769949145527163313,1241616706214867332,12770828956227801317,4297663245842463504,4463092778469702795,701059279703445732,10055302244451335600,10070715005080232321,8102000699333062673,13051286979114839537,1419085829426032816,9492257464693491515,1855919877326453557,6772781875991755579,1449511326275308484,16739303331034586609,12761143818939396577,12948195359430741523,13275349123345014547,872559637267823379,1507556970213346331,13164328546341699092,6187686062630289343,17992183637445161232,5034755113398395997,13417594628833128733,5447960938232543673,3797864567237483419,5418034558921990043,13457279164524114099,6187729356779821497,12762715221120643346,1711872640287071728,11175885600491387707,16218972960044528351,12761143819305350064,17560574239339264787,2335917405]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_78 : List (List Nat) := [[w100,w3,w4,w2,w8,w19,w102,w103],[w100,w3,w4,w2,w8,w102,w103],[w3,w4,w2,w8,w19,w102,w103],[w3,w4,w2,w8,w102,w103],[w100,w3,w4,w2,w170,w8,w19,w103],[w100,w3,w4,w2,w170,w8,w103],[w100,w3,w4,w21,w19,w103],[w100,w3,w4,w2,w19,w39,w103],[w14,w100,w3,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_78 : LevelN true stop_T 7 stop_d_7_78 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 512 [16088243794706947851,16075966074023867733,6187676847596061944,17487823783937672118,12889095890392085853,4955716556878492749,8454909409206670401,13923867493944476340,17559785821182451190,16088538880795748685,1267022160837394213,17487823783844886587,14651862620296750429,14109027624907267574,2512811665103569860,12973475983516052990,2728982039908470256,9220379114720850109,9491372438689903734,1418951581609710395,4909189742919850811,16080971487177465643,6572544016225514085,13280489433343515483,7340704749512131507,6770711100067831284,7850387645344459638,4879002443292709599,17384318414605536760,5383173291528949645,6769671116446049759,1419673106672120931,10216942674888065976,4256940940087485919,17488531552250521055,16133686058018653789,17801598127010135909,12732814189609112925,1418980794385686403,12989421343531076635,5597786723872816627,18157224028365997076,4806098621528720491,1217110184185248526,16074394059677300959,1241607780510536053,13624478157554696668,16122085525530197307,17407923247254540915,1779356234896312157,14104099469995549404,6772784325669455357,15853565645542099783,2431165057199674079,2387933505588196831,6769318562244933087,8601307784916226628,12948429186241628987,12806189456340508152,12950006424907329713,13295715764259195763,18285667560387628991,16191481052804158253,1090150222015468464,4304661946501559218,13972454074936856334,2250542163339192459,3580846293028406200,10358199396269918291,830927032186354780,16108164436665796619,206415446539125]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_79 : List (List Nat) := [[w100,w3,w4,w2,w19,w103,w454],[w143,w100,w3,w4,w8,w19,w103],[w100,w3,w4,w2,w8,w19,w103,w250],[w115,w100,w3,w4,w2,w8,w19,w103],[w3,w4,w23,w2,w8,w19,w419],[w279,w3,w4,w23,w21,w19,w103],[w57,w3,w4,w2,w8,w19,w103],[w47,w3,w4,w23,w8,w19,w103],[w3,w4,w32,w2,w8,w490,w103],[w3,w4,w32,w23,w21,w19,w103],[w57,w3,w4,w2,w8,w490,w103],[w3,w4,w23,w21,w19,w490,w103],[w14,w3,w4,w23,w8,w490,w103],[w3,w631,w4,w2,w8,w19,w103],[w632,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_79 : LevelN true stop_T 7 stop_d_7_79 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 518 [13448790524966951771,13669466907153998067,3141276084729001149,13153672193268988892,12879928477282689715,4260015971834770610,1025621402250329019,4088173533477998987,4287976292385731371,5995898262332645624,13140925434702408491,10069024210335509291,13020665951108934588,3146656495927866034,18354335287044345643,13093572417563330141,9491465819269281718,4254569587210678587,15812531775322395576,10907138557222248283,13382379756638198732,11212619166973493513,5430034501224565755,12901576647695530419,11204001064281639732,16080581692207766444,13382922079288537477,2846217358702829044,6771638796611701628,5407428051280269589,4340514626595404875,7490782565794515380,16553470471956968347,3796838727360035248,3989544350772927307,8942771398269055205,11173882650405063579,11172300358120224667,16839973930248411979,13381517528205750448,13021234491345782729,14920033237827432729,11190208173283237369,13382922079440968651,1052490917261652144,5409187415553989387,12734424597898310835,17560573705337222067,16085462636286789725,12948096016828708229,13045635498288328928,16950237855023315792,5900783185893759899,12948890604476775221,12732626893609677744,4342530813086927712,13219251764243147596,854377004398807929,16157873453407462068,11169181064091405937,15806328315222654239,19313137347563]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_80 : List (List Nat) := [[w3,w4,w13,w2,w8,w490,w103],[w14,w3,w4,w2,w8,w490,w103],[w3,w341,w23,w2,w8,w19,w103],[w3,w342,w23,w2,w8,w19,w103],[w3,w4,w23,w10,w8,w19,w103],[w3,w4,w23,w2,w8,w19,w492],[w57,w496,w3,w4,w2,w8,w103],[w57,w3,w4,w23,w21,w19,w103],[w57,w45,w4,w2,w8,w19,w103],[w57,w494,w4,w2,w8,w19,w103],[w57,w3,w341,w2,w8,w19,w103],[w3,w4,w341,w2,w8,w19,w103],[w3,w341,w2,w8,w19,w103],[w57,w3,w342,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_80 : LevelN true stop_T 7 stop_d_7_80 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 490 [8121005643957746534,11212612438938313575,4268064873710816119,14534914114430634809,5425601133912111047,16839974522010472603,3799266470290632880,5418034559042576283,13242775028744433843,12976079214464481225,12747917698845578009,11183767960528402864,12919473530285426143,5448084753283856816,15795550625809406795,16517437276891493787,11190208171563723184,13382379756638198732,11212576698335343796,13384620786350406067,13383156438112974261,13381524561398018233,16839854675600470201,806339065067540657,17852525885204089755,13384225163707128757,9646457212306317081,13383719385847359929,11212740818760219056,13021226932203126731,11229828962389274137,5425442320575826702,12941966204783590555,15686290087863169257,11190095634293371602,12941966204784639131,13380454844065689833,12919438971136138740,9158553394234374580,11190208170924128694,7235556569321035,3461219400152302529,72340172838645776,13670413269991097683,3004913812120647093,2158544424827664818,5456442965707907061,1157442765418332419,12926187695892539824,13381524561505335732,14535308100258149556,9646492416196155831,11172193929438804415,13020833484284599115,9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_81 : List (List Nat) := [[w3,w342,w4,w2,w8,w19,w103],[w3,w342,w2,w8,w19,w103],[w57,w3,w4,w10,w8,w19,w103],[w3,w4,w10,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w490,w103],[w57,w3,w4,w2,w8,w19,w492],[w57,w3,w4,w2,w8,w19,w495],[w3,w4,w295,w23,w2,w8,w19,w103],[w3,w295,w23,w2,w8,w19,w103],[w3,w403,w23,w2,w8,w19,w103],[w496,w3,w4,w23,w21,w19,w103],[w14,w496,w3,w4,w23,w8,w103],[w3,w4,w23,w21,w19,w103,w633]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_81 : LevelN true stop_T 7 stop_d_7_81 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 500 [3118679813372267580,17616316631868302379,6583096572898179885,5617195673019778267,12982544249479972043,14250312564948918964,8979064519506303799,8958554630181047051,11187296927034938079,16072020397099671028,11753825157019026229,17519273239504435635,5447960934777309984,858862939992076815,12942211036541262667,1492021583750949309,5493349468672308401,6312810311426770022,11230670545860863861,13025470892411693979,12950003572858179262,13380392092943628730,16553469497079872953,4157274465883703728,5425671293868117659,12745979597589531409,11176159233473116105,13021512607237990835,265725139624440084,13417634720354906683,1948962529199314105,859038587422456588,13321279033644352432,17343656245989520304,12949748608675592285,16072004695421967856,11380790919615984021,4254805486765554511,4268871576883762104,13168454626930898705,9489278689437146899,12802620605536121099,10799368782520639264,10799415350128664754,14104342466274113971,5286649490692816569,4255351458454256395,8578018856823807755,12902262186041674547,806341929187127472,13673971577483885563,12948892080762504372,12770816667596076212,8645989570404660404,4272592145171270555,17632636301233753931,13020104111368221984,2489]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_82 : List (List Nat) := [[w3,w4,w23,w310,w8,w19,w103],[w344,w3,w4,w23,w21,w19,w103],[w130,w3,w4,w23,w19,w103],[w140,w3,w4,w23,w19,w103],[w15,w3,w4,w23,w19,w103],[w3,w4,w23,w21,w19,w103,w250],[w115,w3,w4,w23,w21,w19,w103],[w14,w3,w4,w23,w8,w19,w103],[w78,w3,w4,w23,w8,w19,w103],[w634,w3,w4,w23,w8,w19,w103],[w3,w4,w23,w19,w30,w39,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_82 : LevelN true stop_T 7 stop_d_7_82 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 520 [18210245430598225100,11174294461273043757,1034436599732876725,13599361295040009115,1854015987816971449,13156667098747482523,14535302624174518457,11190120725915939047,14636306310631108833,2267947182584433419,9898332599902084901,2482573171194697183,18056583647378097631,3212719771614361949,1090451554755778015,15407115737338083506,1899944894305099029,16095182468845789067,1749049327950019986,5616570606191801823,16073929890996285788,13308571294386558085,14103220857618456056,11952298071464563197,16508302734180113909,17561969126180516016,2376112656869980253,13380612707115470651,17631794618305196979,16802358232598162013,12784679142282074955,6367510128562899728,13381524561569636251,1593704466333217972,6771660252033971487,11952512033270128570,6769120959079927294,9646459017183485707,5701823553310970039,17996773198987469042,11244093661921351197,11291419209494104988,16139825676604642015,12733776073215310405,11627723337387232752,12848528938291814155,16071952238082306238,13740692129430156693,13743913900436225712,8493766819691494094,18352751307084772600,13055631011033619380,13596566428348796766,1927744878569122992,795900230902681778,13597130197671391461,14064177247138263228,16124286850541808619,16193905269401367717,3876667652386504369,3915089233582729010,9275307906870024987,796006816549393675,13726395186553602230,13990348315022729787,12060063323990243256,13386864865517940962,12948903062459988771,13065140103347617456,13453291888617697760,4261447244118405299,795794679482747659,11935958530278554619,3015357365]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_83 : List (List Nat) := [[w14,w3,w4,w23,w19,w39,w103],[w3,w4,w314,w23,w8,w19,w103],[w14,w3,w4,w23,w25,w19,w103],[w14,w3,w4,w23,w52,w19,w103],[w14,w79,w3,w4,w23,w19,w103],[w486,w3,w4,w23,w8,w19,w103],[w635,w3,w4,w23,w8,w19,w103],[w3,w4,w405,w23,w8,w19,w103],[w3,w4,w445,w23,w2,w8,w19,w103],[w3,w4,w636,w2,w8,w19,w103],[w3,w4,w345,w2,w8,w19,w103],[w3,w4,w23,w312,w8,w19,w103],[w3,w4,w2,w8,w19,w346,w103],[w3,w204,w4,w2,w8,w19,w103,w250],[w115,w3,w204,w4,w2,w8,w19,w103],[w130,w3,w4,w2,w8,w19,w149,w103],[w3,w4,w2,w8,w19,w149,w103],[w130,w3,w4,w298,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_83 : LevelN true stop_T 7 stop_d_7_83 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 523 [5815193474556930972,836573436446464602,18119633918090742684,8120191389461625933,858792300044290827,4304240312970251243,4890665960018021923,9364024017379921452,1936304401649110690,11782300272674716454,14252964159496958778,7373856921304446565,14078449937920787292,3841772841816449205,18066688695402718547,12734692827043946925,6272172180700252862,12804209548645676887,13602242890652761790,6220033759250156400,8890363391652460133,8493615938460656486,14296591621972233774,13451335871207517373,12949182347269157812,3223650105268982972,9287032846131563304,2021731163625431986,8974311427906753922,5781225201165448479,13025470892347333539,6518864660035292862,13095831896695092599,13025466425449627061,17633779211174134985,13105363883416867629,13381209366676347716,16553470527938805177,14757340826295974320,7940654721125434204,808975000408369206,7301195514960524151,5493349466257797299,8463745885224776415,12991207736230302617,13093861554762134194,1082040337082513077,8071461943845797370,16113123532589151711,14108007279435315861,17411724387131114436,44254784572556093,11365218462332835671,6768921555487708061,15975875079669407659,17338109521745850553,51549]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_84 : List (List Nat) := [[w130,w3,w4,w2,w8,w19,w103,w148],[w130,w3,w4,w2,w8,w19,w148],[w130,w3,w4,w299,w2,w8,w19],[w130,w3,w4,w2,w8,w19,w103,w250],[w115,w130,w3,w4,w2,w8,w19,w103],[w498,w15,w3,w4,w2,w8,w19,w103],[w15,w3,w4,w146,w2,w8,w19,w103],[w3,w4,w146,w2,w8,w19,w103],[w203,w15,w3,w4,w2,w8,w19,w103],[w15,w3,w266,w4,w2,w8,w19,w103],[w3,w266,w4,w2,w8,w19,w103],[w3,w198,w4,w2,w8,w21,w19,w103],[w3,w4,w2,w8,w147,w19,w103],[w637,w3,w4,w2,w8,w19,w103],[w3,w4,w329,w2,w8,w19,w103,w250],[w115,w3,w4,w329,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w347,w103],[w14,w3,w76,w4,w8,w19,w103],[w143,w3,w76,w4,w8,w19,w103],[w3,w76,w4,w2,w8,w19,w103,w250],[w115,w3,w76,w4,w2,w8,w19,w103],[w3,w638,w4,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w60,w330,w103],[w621,w3,w4,w2,w8,w19,w44,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_84 : LevelN true stop_T 7 stop_d_7_84 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 514 [17703856181832196043,16080715938007079734,17950799208042515861,18095470308403773537,16202604493027063263,16080596553707872400,915883484361404053,9875815364925026062,7731273679177254400,16156368373100819935,3013292914467799488,12348298151725077983,6770798881857713591,16959975688282961722,12671822563427461899,16091279963542150650,7878715774668241829,4381454815316537946,4192275396203134028,8137456904929408224,8455361010776625239,3289280473730866139,18018143399159557954,14258122440795042717,17460673317972893168,14106615229439749453,12066646726902761156,13093580086415017850,4818643468275736397,13105272681842824517,6985961859271375902,1386531576396268255,12700229423765257295,6293511834068447418,6583097015416891303,6015304129726659803,13093580055424705589,11351528469974203325,540549995404454784,15783751229194297223,17889106188391169115,17975402422822717997,11173895740207634854,6583096258788108730,2918954048785267931,10070525648752157314,13814679091306412987,6723299013855064255,7052402943089752984,17447440504152961722,13529582688405903526,17632530609988709874,13434039002652683174,7735877301368123618,4818716676089939273,14106615207048383994,8622831391731790516,5249890240712412836,13452497879657892532,5978445498374884026,197959490821621]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_85 : List (List Nat) := [[w639,w3,w4,w2,w8,w19,w103],[w3,w4,w13,w2,w8,w60,w103],[w14,w3,w4,w2,w8,w60,w103],[w3,w4,w2,w8,w60,w103,w250],[w115,w3,w4,w2,w8,w60,w103],[w29,w571,w3,w4,w2,w19,w103],[w29,w3,w4,w2,w52,w19,w103],[w29,w3,w4,w2,w184,w19,w103],[w14,w463,w3,w4,w8,w19,w103],[w269,w14,w83,w3,w4,w8,w19,w103],[w14,w83,w3,w4,w314,w8,w19,w103],[w29,w3,w4,w240,w2,w19,w103],[w211,w14,w83,w3,w4,w8,w19,w103],[w14,w83,w3,w268,w4,w8,w19,w103],[w29,w3,w4,w577,w2,w19,w103],[w348,w3,w4,w2,w8,w19,w103],[w29,w3,w4,w2,w186,w19,w103],[w3,w4,w640,w2,w8,w19,w103],[w3,w4,w641,w2,w8,w19,w103],[w14,w3,w4,w2,w52,w8,w19,w103],[w3,w4,w642,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_85 : LevelN true stop_T 7 stop_d_7_85 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 516 [3462830371392736316,6619018908840028679,3076117839312837467,12264314652002208146,2175860696228783027,7375826836098884522,7163739862220380547,5251051460140447670,13449920792644989483,13671481355395579322,13599361460659079866,8897870379990104764,795820983130316715,3580844199779203963,2721809972139243953,9805214257109490098,13054491908908331947,7054194072673344570,6565185826504625350,14718571845097643099,5893719996636078529,795855850605764382,16122800798988704597,6769593712276702934,835564525282261340,13249328561994664792,3312291059628712214,10230227897698934740,5892430087719875284,2159130634364299857,16953231314835577974,16105071864580320754,17423242860706863828,14640283985520562483,11902955890288610065,8589490680366416842,6619125604223899547,13240093482133805915,12733170914994027191,12762300615149205424,10113777955688331705,2384576559804545806,14106615195379606866,12293452624716784532,3592565577840105371,6297804950784980537,12902429869728089175,1430837756702010233,9238417323041928107,3522021321716026428,13209153847781499104,15806328315311490393,17]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_86 : List (List Nat) := [[w3,w643,w4,w2,w8,w19,w103],[w47,w3,w4,w2,w52,w8,w19,w103],[w644,w3,w4,w2,w8,w19,w103],[w3,w77,w4,w2,w8,w19,w39,w103],[w78,w3,w4,w2,w645,w19,w103],[w78,w3,w646,w4,w2,w19,w103],[w3,w349,w4,w2,w8,w19,w103],[w3,w349,w4,w8,w19,w103],[w14,w647,w3,w4,w2,w8,w19,w103],[w3,w4,w58,w8,w19,w30,w103],[w3,w267,w4,w2,w8,w19,w30,w103],[w14,w3,w4,w2,w52,w19,w39,w103],[w3,w4,w10,w8,w19,w30,w103],[w14,w3,w4,w58,w8,w19,w103],[w3,w4,w2,w648,w8,w19,w103],[w457,w3,w4,w2,w8,w19,w103],[w14,w3,w4,w2,w649,w8,w19,w103],[w269,w3,w314,w2,w8,w19,w103],[w269,w3,w4,w2,w8,w25,w19,w103],[w3,w4,w314,w2,w52,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_86 : LevelN true stop_T 7 stop_d_7_86 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 513 [4806102129586228284,1055099786673317150,5310949967544441716,11191774385602774045,6502155852334209907,13254649728377832613,2613897260940769082,10088268381543620920,277253664800639680,14629856163201602034,11034570069351889787,17950796299381555234,5406483463316504785,14527117684319091579,12274107344111256771,6619011172339957765,3509187606120487771,9225687141858872121,17729366183344022027,3920996959096332053,3904818321059625216,17932574984631353526,802450732298015325,267152671150878902,13453291888618075957,826222668472696510,4265765622949608251,3593779410361494443,12804705277863730682,16650268165484820401,13238816812838203569,15827674622032589623,1953214285124379514,13814566960940745574,13496228481444875119,6521213016532190139,6583096558833280346,6145799667269254363,12889099090207726244,15806328315343854335,1027863237469910980,1419807110091562907,13381214924286143291,4263465751895298873,7149913242790867747,5618381494942562867,36618801116351246]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_87 : List (List Nat) := [[w3,w650,w4,w2,w8,w19,w103],[w14,w3,w4,w240,w2,w8,w19,w103],[w14,w3,w4,w2,w209,w19,w103],[w14,w3,w4,w2,w448,w8,w19,w103],[w14,w3,w4,w2,w448,w19,w103],[w211,w3,w268,w2,w8,w19,w103],[w211,w3,w4,w2,w52,w8,w19,w103],[w3,w267,w4,w2,w50,w8,w19,w103],[w14,w465,w3,w4,w2,w8,w19,w103],[w506,w3,w4,w2,w8,w19,w103],[w14,w3,w341,w2,w8,w19,w103],[w14,w3,w342,w2,w8,w19,w103],[w14,w3,w4,w10,w8,w19,w103],[w57,w3,w4,w2,w25,w19,w103],[w14,w392,w3,w4,w2,w8,w19,w103],[w14,w79,w3,w4,w2,w25,w19,w103],[w59,w3,w4,w2,w52,w19,w103],[w14,w3,w4,w2,w8,w651,w19,w103],[w14,w79,w3,w4,w10,w8,w19,w103],[w3,w4,w2,w652,w8,w19,w103],[w503,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_87 : LevelN true stop_T 7 stop_d_7_87 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 493 [17308853139146558524,8771509797723890749,229924766425510715,16076165188016484633,6643853846685916643,16105733618319702723,3905662997763079466,16414839542745777099,11183171915714095792,3530883420063314771,14072401080058325427,6967318260892579429,1025460479585377331,4229130544102523359,16103981791798780726,17668267052042607658,4268087732625259613,11173828140315565889,6024658163232872415,5493277870270103475,12990210102365797452,4447080020727360057,3775824350028172891,7365262468501387316,3646564467157513667,9468356648010748827,3873999525579371417,14131719053664027772,12911712352474088927,3524126519113496122,12930175805609272075,12806745969548556733,13814566519099111009,15052116675756177007,7375785904936562172,9074865631453557635,13813443798491989105,7886818499152985590,1418055792355848503,3834833379537087155,5493454174579825563,253011028998835260,385533926742143711,5493506830914779143,13448931623343242316,15806328315343836281,3110653309727550251,1557983]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_88 : List (List Nat) := [[w3,w653,w4,w2,w8,w19,w103],[w3,w653,w26,w2,w8,w19,w103],[w3,w26,w2,w654,w8,w19,w103],[w655,w3,w439,w2,w8,w19,w103],[w602,w3,w26,w2,w8,w19,w103],[w656,w3,w4,w2,w8,w19,w103],[w3,w542,w543,w2,w8,w19,w103],[w3,w395,w2,w8,w657,w19,w103],[w658,w3,w395,w2,w8,w19,w103],[w656,w3,w543,w2,w8,w19,w103],[w3,w4,w2,w659,w8,w19,w103],[w660,w3,w4,w2,w8,w19,w103],[w3,w542,w4,w28,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_88 : LevelN true stop_T 7 stop_d_7_88 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 502 [16660334792805207100,15813430886436701488,4121507255795014491,13239097516253518646,13362385293718827959,266750780780538746,4443834138350492041,1084242442183618587,12698802900151504327,12713959745961112499,4268123801856751286,4268017214189997083,13186694181528252645,7743723212911800787,854836052113488891,12813554242675673856,652460854675091923,772097465862065824,13237969021983983287,14105803999680335367,3478035883153933508,4447034942206620586,2540952051915099739,7785627594634502456,12353842453537796792,12989424126148701044,1953069869090672970,1014458405631040268,4998779342110830873,1975949918790040436,17560676591906524172,5594560478963852861,3104025502859835252,13275225991142237227,12948324745596713747,8190041191021155395,7740316598428988075,12831180004405836667,219475391910560714,11906174934515218478,4385199112257361754,8837282146268499020,15814179991390210724,1027580139277081435,4256948636668406683,12927078882413167025,13166056593490054707,12336074821651054527,180007779]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_89 : List (List Nat) := [[w3,w4,w28,w659,w8,w19,w103],[w660,w3,w4,w43,w2,w19,w103],[w602,w3,w4,w28,w8,w19,w103],[w661,w3,w4,w2,w8,w19,w103],[w486,w3,w4,w2,w662,w19,w103],[w486,w3,w663,w4,w2,w19,w103],[w3,w664,w4,w2,w8,w19,w103],[w3,w664,w4,w8,w19,w103],[w3,w4,w2,w665,w8,w19,w103],[w666,w3,w4,w2,w8,w19,w103],[w3,w667,w4,w2,w8,w19,w103],[w350,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_89 : LevelN true stop_T 7 stop_d_7_89 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 498 [4265678209109658651,8122981563806261475,1097589664193935419,2168968868381376945,17424843432135430373,7781089220190343565,1781649851633152315,13957169478351696187,12902427979785810112,18101857215071292912,4045115606867292942,11914902062556293922,4231116429701296196,6642173603470851511,8737484225791078,2323118566769025196,8831310419922719,6980714688359591088,16186508532928868390,3104677508882273,1009385076261264886,5493349467692235526,13448874776557140371,10393663307217582457,12926337616314513552,13020509845382732084,13915844623725873354,3797418012240974325,15024043864664455481,2644258429030411658,5493274766585048651,9244498068496927804,13222697880401586176,4883244241225364925,8454569616667399332,6619015211516819412,12876138246538845019,4270169686442657346,4344913795781198769,11169021314799647052,15806328315282168746,4344931561997152512,12902429869725144411,15795731052157447033,5075063515497323739,3020069390692660]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_90 : List (List Nat) := [[w3,w4,w2,w668,w8,w19,w103],[w351,w3,w4,w2,w8,w19,w103],[w3,w669,w4,w2,w8,w19,w103],[w352,w3,w4,w2,w8,w19,w103],[w3,w4,w2,w670,w8,w19,w103],[w353,w3,w4,w2,w8,w19,w103],[w3,w4,w312,w2,w8,w354,w19,w103],[w355,w3,w4,w2,w186,w8,w19,w103],[w355,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_90 : LevelN true stop_T 7 stop_d_7_90 := levelStep_fast (nl := 1123) (nx := stop_x_6) (decHints stop_P 282 [3511606270568971392,13068045031712797408,15814397811072503893,16446103829572442971,9027284765320154705,13093580087276721631,2679064220215822029,4806604808127261483,4128741256514943101,10924512903819654502,4121357551128009588,4932944883343965238,6574612287688780443,5072917289871717211,5493349468218241332,540572842562993083,8455238549365610327,4344931564767632347,4677629755094552804,13169770899724557175,4745021904466470642,13202788518588494891,4327567150815033168,6312810001941154892,6691042121471403893,12365647709501468150,1635]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)) ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10)))) ++ (((stop_d_7_11 ++ stop_d_7_12) ++ (stop_d_7_13 ++ (stop_d_7_14 ++ stop_d_7_15))) ++ ((stop_d_7_16 ++ (stop_d_7_17 ++ stop_d_7_18)) ++ (stop_d_7_19 ++ (stop_d_7_20 ++ stop_d_7_21))))) ++ ((((stop_d_7_22 ++ stop_d_7_23) ++ (stop_d_7_24 ++ (stop_d_7_25 ++ stop_d_7_26))) ++ ((stop_d_7_27 ++ (stop_d_7_28 ++ stop_d_7_29)) ++ (stop_d_7_30 ++ (stop_d_7_31 ++ stop_d_7_32)))) ++ (((stop_d_7_33 ++ (stop_d_7_34 ++ stop_d_7_35)) ++ (stop_d_7_36 ++ (stop_d_7_37 ++ stop_d_7_38))) ++ ((stop_d_7_39 ++ (stop_d_7_40 ++ stop_d_7_41)) ++ (stop_d_7_42 ++ (stop_d_7_43 ++ stop_d_7_44)))))) ++ (((((stop_d_7_45 ++ stop_d_7_46) ++ (stop_d_7_47 ++ (stop_d_7_48 ++ stop_d_7_49))) ++ ((stop_d_7_50 ++ (stop_d_7_51 ++ stop_d_7_52)) ++ (stop_d_7_53 ++ (stop_d_7_54 ++ stop_d_7_55)))) ++ (((stop_d_7_56 ++ (stop_d_7_57 ++ stop_d_7_58)) ++ (stop_d_7_59 ++ (stop_d_7_60 ++ stop_d_7_61))) ++ ((stop_d_7_62 ++ (stop_d_7_63 ++ stop_d_7_64)) ++ (stop_d_7_65 ++ (stop_d_7_66 ++ stop_d_7_67))))) ++ ((((stop_d_7_68 ++ stop_d_7_69) ++ (stop_d_7_70 ++ (stop_d_7_71 ++ stop_d_7_72))) ++ ((stop_d_7_73 ++ (stop_d_7_74 ++ stop_d_7_75)) ++ (stop_d_7_76 ++ (stop_d_7_77 ++ stop_d_7_78)))) ++ (((stop_d_7_79 ++ (stop_d_7_80 ++ stop_d_7_81)) ++ (stop_d_7_82 ++ (stop_d_7_83 ++ stop_d_7_84))) ++ ((stop_d_7_85 ++ (stop_d_7_86 ++ stop_d_7_87)) ++ (stop_d_7_88 ++ (stop_d_7_89 ++ stop_d_7_90)))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)) (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_11 stop_l_7_12) (LevelN_append stop_l_7_13 (LevelN_append stop_l_7_14 stop_l_7_15))) (LevelN_append (LevelN_append stop_l_7_16 (LevelN_append stop_l_7_17 stop_l_7_18)) (LevelN_append stop_l_7_19 (LevelN_append stop_l_7_20 stop_l_7_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_22 stop_l_7_23) (LevelN_append stop_l_7_24 (LevelN_append stop_l_7_25 stop_l_7_26))) (LevelN_append (LevelN_append stop_l_7_27 (LevelN_append stop_l_7_28 stop_l_7_29)) (LevelN_append stop_l_7_30 (LevelN_append stop_l_7_31 stop_l_7_32)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_33 (LevelN_append stop_l_7_34 stop_l_7_35)) (LevelN_append stop_l_7_36 (LevelN_append stop_l_7_37 stop_l_7_38))) (LevelN_append (LevelN_append stop_l_7_39 (LevelN_append stop_l_7_40 stop_l_7_41)) (LevelN_append stop_l_7_42 (LevelN_append stop_l_7_43 stop_l_7_44)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_45 stop_l_7_46) (LevelN_append stop_l_7_47 (LevelN_append stop_l_7_48 stop_l_7_49))) (LevelN_append (LevelN_append stop_l_7_50 (LevelN_append stop_l_7_51 stop_l_7_52)) (LevelN_append stop_l_7_53 (LevelN_append stop_l_7_54 stop_l_7_55)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_56 (LevelN_append stop_l_7_57 stop_l_7_58)) (LevelN_append stop_l_7_59 (LevelN_append stop_l_7_60 stop_l_7_61))) (LevelN_append (LevelN_append stop_l_7_62 (LevelN_append stop_l_7_63 stop_l_7_64)) (LevelN_append stop_l_7_65 (LevelN_append stop_l_7_66 stop_l_7_67))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_68 stop_l_7_69) (LevelN_append stop_l_7_70 (LevelN_append stop_l_7_71 stop_l_7_72))) (LevelN_append (LevelN_append stop_l_7_73 (LevelN_append stop_l_7_74 stop_l_7_75)) (LevelN_append stop_l_7_76 (LevelN_append stop_l_7_77 stop_l_7_78)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_79 (LevelN_append stop_l_7_80 stop_l_7_81)) (LevelN_append stop_l_7_82 (LevelN_append stop_l_7_83 stop_l_7_84))) (LevelN_append (LevelN_append stop_l_7_85 (LevelN_append stop_l_7_86 stop_l_7_87)) (LevelN_append stop_l_7_88 (LevelN_append stop_l_7_89 stop_l_7_90)))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 1399 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w110,w4,w2,w8,w19,w103,w86],[w4,w2,w178,w8,w19,w103,w86],[w82,w4,w2,w8,w19,w103,w86],[w118,w4,w2,w8,w19,w103,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 488 [9180886860145954091,7558974813979859122,7041305034866260763,3231321928341763103,14289060696005916204,3102336910686679284,3137649442131605005,2262986928622664815,3166297405699306164,7543687032536395535,7214599157027008379,15450864343004963871,13677285893154992368,10335190192064784312,12979214763668076726,1115750279417493431,15812063460283335167,977557856158011840,13528652733460111291,18136856739180166287,12810400290060614448,12740914003824051195,13478460849760726523,944660864472759068,12741188785237113628,2039491871247465979,14033140628890303245,14033724128462225841,9510403609297338577,17802462267216448540,1088869399028283421,13972487234490593507,9507607345544179953,17641365271907340062,16072588112014575117,16135540789363914247,15335245691024617873,12746555501071375860,12881074336588150449,15338343053397897932,13487040586889082052,16108054027789122347,14698670807420556433,18188101498548960847,9163630015596171743,9880326646892640441,16500274016491265979,13529090068525857723,2413358431021349247,18180410805748353995,17921191503211993055,2161674831170096064,18229657580521442265,17651310142158274127,13833120709651424287,3034850924315931861,7788940033975886303,13236254567993146139,7117424830407170913,5485936642117974287,15834462115695228102,12808161532734995376,12662779613026134779,13153883920347916212,16042348978187739643,7473296310353726816,15442673845210081551,16076476244581879136,11708779490009659687,1109661365408064758,2447625356240730041,28421342922952571]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w4,w2,w8,w19,w11,w103,w86],[w74,w4,w2,w8,w19,w103,w86],[w131,w4,w2,w8,w19,w86],[w4,w23,w2,w8,w19,w103,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 396 [13817182180472257647,16135955452182608631,2485407722929454326,12889778906765945627,17573264268680151782,12807999705471889307,13793113606997143782,6016229246603489500,1954012945987824397,1404544397963365995,4026021475444209631,16624156980078018036,1870883570315607745,12805620849913305883,14317425586169362097,14317724683598214832,18094883644168651470,13889317582957305612,15704812632508777668,12808764809691205051,10037726756534644210,15810848676071880671,7740329223380593771,886096747477916635,5403108697387772684,9077201555528539947,13164498484035525426,16196842870697879217,7717916022444783795,2165224182725155691,7776624101932362523,7717792533259689484,1070464847354489627,9075565529504099884,14034555502773284003,8862978478983668419,7924294515265701855,10511383310997315343,17205637509761539574,13969985852842100401,14899805564383796726,14321111217868031678,13313167762247693794,13505892720762953208,13024025153309243103,18353619696416925944,17922280528932473755,10662471264885234717,12805054051489469654,12807880831637642238,16090002798034006772,10661354801683680449,15654393509244618015,15327111672732373200,13817570757839911776,945182126845916350,5904454729582113327,13745513739380937206,17634740769017593332,5178896541957442338,15357076069728695480,12885326213248382132,3428357794285354676,37883]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w4,w2,w8,w21,w19,w103,w86],[w29,w4,w2,w8,w19,w103,w86],[w4,w2,w8,w19,w30,w103,w86],[w14,w4,w2,w8,w19,w103,w86]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 442 [17640829339727777549,16072587641682075501,17001318239602258897,2291044871696658285,15124283591541780713,2021495954015047888,14635587303193254925,14141036520716114957,13029147766307274961,13032498906686862556,958645830682932444,13598005405842000667,15902998349502012593,14646815248283255488,16798368395221011788,10516437567533817328,15123012016537139487,17642557412201520311,16103495451504659347,13671997971361479121,13032488013945554140,15333829588767522237,567378490055632884,11664127095491771247,13645849128240412607,13231500712872901563,7264553437480003579,15122919142987380347,13438474522730654906,14684872232880364727,9078517211576781645,13231379226756500277,13677959264752499900,6905701029081905084,12741177908890675197,11033240777755946487,17848247694027925471,16103479306723585309,12817463062095642577,1949245528803147255,3344817841976843115,7717830609500662764,13894105505640160107,14321097061705429201,13164498558855328224,12747071193542472113,12881085237031255485,13890439101999533494,2170167387303764400,6981064684467849718,17642373519456846303,13164257815220407837,12882180333902413238,13890439222474421942,2160526834186371268,12817169532690609849,3344797297513247154,1007713359527439340,966896350952026326,17035969699568642843,7717880494192200811,7717792202300845086,1975703008367549211,14]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w143,w4,w2,w8,w19,w86],[w115,w4,w2,w8,w19,w86],[w153,w110,w4,w2,w8,w19,w103],[w153,w4,w2,w178,w8,w19,w103],[w153,w82,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 416 [16339320845579005484,4335870426386628082,940627789034032684,2157434275979104735,17072138189104529368,2098097785606646891,7767897852584517389,17072138202232069868,17501771974361099371,17127303591140040221,16120902875936441024,7923153216886144641,2873253809973878687,16081542769138590139,16263720773340755665,4352696887219970753,14322206398198066540,14663551935942779574,17849674929226040790,17793138472857308993,17923167491707612701,1973535271537407664,13240268304253312891,18139855175870241633,12546455635428769309,17361903416601447211,3127665218133106461,17428758973442254379,13182563190644107444,2159394940768089703,13237883297246972799,14136723651705450343,14038216760864469441,4827230082512909249,1112657592556203996,14906881642651812851,13541639065486212817,11465597025855192028,1133553588791349179,1692785832161821123,2070280047169420060,18140166982259948334,13541510560015522992,13965013465015579103,16130892200245641666,2025547798846227575,3291072270749987599,3147009172332821676,10439286404011580588,12465027985616587966,16118649924916083964,18364289204335982944,2160337746077112189,8133414051385630719,1165863923370540211,13479270046827152095,12883869226426479025,12750459871366921660,13479045183747854283,18170841405474221554,13599480866673523755,14689822641285508600,17922936508949183419,14698847567270893437,3422354635]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w153,w118,w4,w2,w8,w19,w103],[w153,w4,w2,w8,w19,w11,w103],[w153,w74,w4,w2,w8,w19,w103],[w153,w4,w23,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 387 [6642074726469845958,3412714517757123772,1115587090621593032,17739959151868470521,3312119209435049501,7638913869158735744,9078134108628843279,207019465480068936,17787918594790842223,13334985624951460141,18140177944794852797,18138513442467587965,4696677248801644845,7402716466607480763,7964580676887778015,17875595590871004795,13144054102742468989,4331121454492641207,3246019026423065883,2242213111126498075,17515307879982821855,16106699618890236205,9077717391842865271,12889788198726540216,3313544177797428198,16225890984185552849,15118304870682255131,17125357528115272190,17416994118463856235,1119564484736674173,3615818238792400379,11614204759554571023,3200893694063095323,4331296719995989099,18310278305000664347,13754520112979471106,3117104451355328219,13479040248830060511,12806569239833574904,13670310285402357174,1360011408987594226,16108016370745995957,2169504864195951751,13311432285007593067,12819128972267139553,14106603032269013473,9177318806363030231,8941888009330976705,10664163044927569739,7074584075500997390,18137807891962900363,10037223044563015549,16994471683907318239,13310587429929554655,6980558857415888740,14937175723162580148,14037091932643114674,15982639275354277042,15328862705211650302,13556643443154844526,13021228339215426750,13741511465527029246,13021228338828735668,310974]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w153,w4,w2,w8,w21,w19,w103],[w153,w29,w4,w2,w8,w19,w103],[w153,w4,w2,w8,w19,w30,w103],[w153,w14,w4,w2,w8,w19,w103],[w118,w3,w110,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 425 [2025683774171942828,12955390258773148719,12176258787393188572,18361415990953807788,18090939830805217053,17127465428152198781,18365359042768741087,5921666243050201645,17139798109675572077,17085792545191885583,14902911302293839644,17137881844394609841,12805654504667073389,14635515655084760796,14689558002846714843,3291072273692358943,13523391228775447724,14752332003083470278,18257447395407998202,229115936908201383,12751531668645023691,8870907718942898991,14635427414154556127,17788034546477616091,13505301185388302109,13191852209768959947,13527629638029880823,1147816393932076747,13239657582617328491,1066133194862997756,8897929565129456991,1958251357555006411,12644818142937029436,15917548435999408576,3312311634093400028,3665784880025640003,8871012086527944373,7723141116213325084,15117924102437739326,1954117696140267982,3200893213289999643,3250257646420962411,7711004904686042139,16097891329571167734,17730139545673642002,16118654306314542892,7718023087379053106,17787928991750712283,13503483692667596573,1953314490078327263,16096400190574826207,16263398616707554338,12817723817864576720,1033227965269389798,3665669770975329587,4481890196466674493,6224912790058180451,16529164542867088142,375264646597523603]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w118,w3,w110,w4,w8,w19,w103],[w118,w3,w4,w2,w8,w19,w103],[w3,w156,w110,w4,w2,w8,w19,w103],[w3,w156,w4,w2,w8,w19,w103],[w3,w110,w4,w2,w8,w513,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 464 [12746714102432331200,3311235560632225373,16116977078197538820,4912853294473216578,11044307188505839919,13170999972374773828,16275847377748811626,16074497446461367658,4629777684628064066,4629863342033612272,480613463565144592,2185307693035314236,14136221531182351071,17710370162054701226,4539719544996916349,13092618186290920126,9225865572744846085,6668893310513693157,6237755727799252651,11459411460235084511,16522850547725660038,7570311476701768377,5102313699451516854,1640273744826223487,16083609009479369830,5063816970852452434,12990016386707092238,12998526839975411193,13055356103328416580,14106424236765850419,16085868638228051143,14071434107137805650,4574702449968587765,827708005338953674,13538347679192072011,7850888153326083908,15555184064858186463,2751123323490449223,13021512201819342603,5062854348459866189,17643834476577828337,13142312151725065773,4454609622811290432,12339053305672458975,17739882766515820511,836345401634397821,11172039234845958879,5417405913300655947,1574317656562723659,6697206749188370841,1808502941293615780,10471243247093140249,6039666940460478769,1808499027952938489,1561]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w519,w3,w110,w4,w2,w8,w19,w103],[w357,w3,w81,w4,w2,w8,w19,w103],[w357,w3,w4,w2,w8,w19,w103],[w3,w522,w110,w4,w2,w8,w19,w103],[w3,w110,w4,w2,w8,w19,w364,w103],[w3,w4,w2,w8,w19,w364,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 522 [3311358965332068036,18065135814506919142,5062453761117783853,5071453637879557190,12981394965281391374,12330366826510068554,7037778468439052596,4945561873148984353,841748691752493723,9561910889845352415,14930596854343936034,16968985232799663142,11205767606284199976,3307857835288664962,4349435129673008059,4570991940460565155,8587786504323934559,16117102601282373599,7904796707880122482,14250376757921559387,14127214529992612917,16098879691988680927,17540642998142368832,16078468560342648109,8277379632025709426,3311104664227995532,9078447410448036583,17486179257921745775,7106537245277882413,14951383379960409586,7850042896386063206,3945366238484805620,3814405897628632166,5063815375641674463,5297042038368322318,1027742929339725684,3907632526428135339,13454955488515692971,18065234127520438199,8136236709440690221,3313159024414472619,13372759424263361992,3861060987359279418,5382242328605207289,13262988255994383972,13262973913187137946,14505130998778874058,17928372174124796595,17969518583352122909,3312706686178363693,8744153577151455017,16117145813714131323,3312843458958038162,13463981101004978537,9884836071213865690,16117163783359568095,8911129391360807448,13271542195551972781,1006478340091076523,15822758155506134004]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w269,w3,w110,w4,w2,w8,w19,w103],[w269,w3,w4,w2,w8,w19,w103],[w528,w3,w81,w4,w2,w8,w19,w103],[w3,w110,w4,w2,w8,w19,w103,w671],[w511,w3,w110,w4,w2,w8,w19,w103],[w3,w110,w4,w178,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 473 [14496511362503296708,5064651004684984116,3523053193920277574,12343103100901659668,12325863199265952479,14138552620990567135,3311338061857867459,3310887755673296650,10228137240772342842,12995750232986725297,5099980074626866029,10136220425201829315,2159139156317875052,11736170902508291822,4806618632395458806,15436848220612464438,12802354553048968506,13887342816767206936,16078056010185486519,15127785463943836680,13520614775132858591,4839363656608030905,13956868227024729268,801836497944382240,10227872715096764594,4674932590069377873,9273108282899215371,803093046993030043,2191383626964028235,13360225622818514585,7328962164013643423,13061612720618199822,6022146364452279890,7608375897383461718,16088224855795089636,4905567932361428898,3111418569686179755,7404881353853619300,1446839319204883839,17745789692759288827,7150224259758175297,17582986288964408371,7787324024427984141,16081005228547330271,5962732781379711824,16089999033466674974,5280825670435609303,289455519319634987,290115898028777220,15124504487936897759,6426406156068925011,12334781803727495457,45855455]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w3,w110,w81,w4,w2,w8,w19,w103],[w3,w110,w4,w2,w8,w179,w19,w103],[w82,w3,w110,w4,w2,w8,w19,w103],[w118,w3,w81,w4,w2,w8,w19,w103],[w3,w110,w443,w4,w2,w8,w19,w103],[w3,w110,w4,w2,w8,w19,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 504 [14441995924580845252,11842883101613828886,11187199052718822490,12973540155491076063,5971548867024669506,4806655060297597256,10721713864972322886,3135975246261857777,10491435683832586027,4938504149753233,16072813414550003476,1418857191277401656,15100817565890462016,13392290580310328627,14153764802527827016,5723868786047886502,4905816571328390430,14042130472451831423,14153769946477505347,11836038450311687302,4653026875874939918,17378902455852643357,16073695723764599853,13984434669214205378,12988993997574929451,17346431862337235497,4098199952188171149,14015809731507302959,5000172009098558395,4775647814480823125,328183957640192520,13956868257111903730,14175067100908121152,5711782962000505734,12341855382126491485,13816963080841695967,3311061504488174662,5207923362446447752,9993791368031349518,11064231694849223467,17986109822523645615,11029066982500661744,17624683837762232064,12990878975395850797,674183116805357494,14042114455232589305,16108519124979332244,16799159818908508098,3820514640648809968,4886846369628007152,17955738747938190004,404781]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w3,w110,w2,w8,w19,w11,w103],[w74,w3,w110,w4,w2,w8,w19,w103],[w74,w3,w110,w2,w8,w19,w103],[w168,w3,w110,w4,w2,w8,w19,w103],[w3,w110,w4,w2,w8,w19,w103,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 469 [16931753025466866603,16931510052478188217,10651821863951174827,9217451943371205369,9524543094156818638,16112394396661102239,16117142440057156599,15316175297676025746,3312867703428987307,11084167560868899709,15195071672949068511,11444455141715815932,12514286869562774239,10228205676378585785,11046817490877865877,10157792933642101471,13209303636840937423,16347920915053918903,7802139561091378582,16461911543554854724,4702124779156803153,14126695869967510345,5192160755770476230,4869199515098575169,3312475315300120436,4905568520772273259,10245120382569674959,3137288063133893300,4992054663349453867,16347931706699675719,3314582116166091083,13170427139855660248,15096339095849846849,1093155817272317637,16105631969335634424,17384288384195164482,12343384575881531261,13813942120353114335,16009725814790295314,13826859610765503361,3310475225452753594,13236838730408046863,2246726215149589178,16084903320577302425,17408997708988488866,12736661983894716205,792802290052075713,9956890004728056610,5278387017544087223,16116991712389423019,6614709416680461554,11028800622097423308,13342796460511399467,3160220013611920278,3133148513356078891,10529669118233750416,6426358836808592315,1199264704410001]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w131,w3,w110,w4,w2,w8,w19,w103],[w3,w110,w4,w23,w2,w8,w19,w103],[w3,w110,w4,w8,w21,w19,w103],[w29,w3,w110,w4,w2,w8,w19,w103],[w29,w3,w110,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 466 [15806990053372872388,4676177107189716315,16117613494455184883,14029960982436267506,13170896161466009020,5209291771626649586,16552095784356983105,1461614752158178112,16337241753887066836,14066929404889706768,11188443825430673093,4134193659122433903,9077483399397723381,3550159644246324063,1032297579813532383,4229818196906651923,12921765424351372203,1306345300286314010,17716405429429400293,6716271468105946381,13055355938736959967,17671302301633142589,10489324468755101325,3337515945759207825,3310564837382877919,1302126595377599182,3399755867394822674,10078825055508204377,16442065246281807299,17234705354893572666,4229740228537873459,3842479528138204075,3524686091378908252,3907633174782598973,3667399781223949771,6644615650368369973,3311222379108056847,15146682231784922935,3523289438857670131,3414761221763882923,1234570535257914681,14606124527692156402,6631818048693777864,3733832846283174367,7181898572275068401,17445188894919037283,15138307069698765063,10228023441357332243,28646794903]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w3,w110,w4,w13,w2,w8,w19,w103],[w3,w110,w4,w8,w19,w30,w103],[w14,w3,w110,w4,w2,w8,w19,w103],[w14,w3,w110,w4,w8,w19,w103],[w3,w110,w4,w8,w19,w103,w551]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 452 [3834469574264949787,3776600285157545318,8120901568854179151,18116704988182739635,16083533211884612603,11325984311202889463,6130310811393938328,1993745892069696355,17926595468912696217,6537195632125250688,17928108291334803246,13402006581787589386,6312561764436795290,11509722601863543007,17990637800668870879,6480167465109138733,18066662247278829390,4408560863655456829,13060507043925699963,14076333917690574778,4554110630239628341,17596566764915029118,3906117534844438829,6224912777852535222,12337356289847670069,13816963080824132319,4146639740022767190,1106818111029720373,8980986292847185727,4465886239009254131,4464123028051784624,3523468840175615440,6655224270554370806,6665597689406456603,17874622775047141391,16082606499647413334,16097885918084331874,18065037814490673794,10209527293936023498,2102601389536101087,18315568888428679903,16117090845537263531,7699702542891876099,3124206608598087606,10057377929832901529,4753122250649034619,9076457900451190302,15469185975564462366,9839791082063115930,12478258038243562165,12831845153415834473,3339009604598676183,2259350045809161789,84]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w143,w3,w110,w4,w2,w8,w19,w103],[w143,w3,w110,w4,w8,w19,w103],[w3,w110,w4,w2,w36,w8,w19,w103],[w3,w110,w4,w2,w8,w19,w39,w103],[w14,w3,w81,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 462 [15797982854118127043,4465658622020793179,3734420849998181169,13602485805358754609,3843379794662348085,4230767374144393013,16563073057643813739,16516165711093607219,12913455170944195635,17887650738723308029,10588729286289776530,12514158334573384435,6655014239451452147,1005924177850578355,17774402113591008447,4752929828699189057,4087969797506417142,13462294661989326731,13669585281504172858,15184689692209756338,13311192124590090938,13958532641571179370,12784747488594674096,10227982018588579767,12293550544544273608,13218379404770219931,17371529089193590710,18064246053985874237,1431884446534012461,12745656968084656473,12736655949383695130,17782683890251526337,13254621318593080560,13440480649881461683,11109809165490502314,11143218956756519751,2792161085394312971,16347853252675648315,3076710150075002353,5932349283104972605,16911486207581830435,14441125620808864720,10228381064875965579,5300161207659864889,13262723336511373860,13311316488810499577,13599917051571388852,13084696289265367995,10583326517976642896,18157224483812355577,17501796355500206187,278954380857196077,17871373537394589873,3149625485]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w31,w3,w110,w4,w2,w8,w19,w103],[w3,w110,w4,w2,w8,w19,w103,w454],[w143,w3,w81,w4,w2,w8,w19,w103],[w3,w110,w4,w2,w8,w19,w103,w250],[w115,w3,w110,w4,w2,w8,w19,w103],[w3,w4,w2,w178,w8,w179,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 480 [16112392134265113771,12970997997838630675,2467397188580532122,12335990446077401779,1948962883907227965,2466630622457334796,18116708868381452811,2498278588134091771,14747910755143363499,13766936647899532379,13310053413884431165,12009520067518800819,13095824195988141242,11865459050052013493,12842923825106471834,7091279632208155314,3829529424208516050,12325896301735400402,6592297645967649597,6567864095865947572,5425502902402544668,862876907292502171,14248487312421364191,12736103943194265020,5430042486527003579,10528842784211698517,9417798358920967864,13295954937612107855,9821094190981856756,13527566563168870219,13900274760095128524,13237222227774861558,8626565833272131255,6599663191848606683,12889138768375034971,8921399935543470010,15085140633078944558,1056954389042526995,2584954823101950860,11147713364630403449,12952983599331353567,12957368766444539482,6614762886506702362,13238255854606396300,13454326915522052346,18281718088815324016,3312731207018199853,7690660161308765151,15852744345960235228,266521872206889439,140242639640583966,16069882762403639611,12153208855619195187,11554638176711477920,14628593047590359130,16069141453960519152,708403006120]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w82,w3,w4,w2,w178,w8,w19,w103],[w118,w3,w4,w2,w8,w179,w19,w103],[w3,w443,w4,w2,w178,w8,w19,w103],[w3,w4,w2,w178,w8,w19,w11,w103],[w74,w3,w4,w2,w178,w8,w19,w103],[w168,w3,w4,w2,w178,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 451 [4268044328657214523,4268079005224382693,5998218231805720799,12168463357056529375,4268148565709926862,2572746483593757624,2488295827982793531,1053872898260538440,13275427783078100240,1004508579174937532,1157038080671793366,12251380424726657247,17295334409282454789,1007873946657215005,17446663876645875767,12168509649644019483,3737720732179628559,4890631100272865694,10055958160257077328,3423853630222037088,12736664341108088708,17359218284661813441,48288298849281085,4463322627763125020,16232252547145861346,18116705940288349680,872304263133359099,17330959721655370799,12889179671634939779,3314947294043774469,4917350313530268703,16068974312880932101,361826218703451459,2792161085475906544,17420129770640441358,13582984285690724400,4890643686098486008,12808238202980350856,12736655567306103947,8002479183751564219,4463365200601997198,17805153810604669860,9507217543378204832,4890786111525241584,4890628224827027579,10228238615284264972,12843986586713489500,650505648928305345,17340052570832241198,8574888924699298101,13814431166644686592,50393654975]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w3,w4,w2,w178,w8,w19,w103,w277],[w3,w2,w178,w8,w19,w103,w277],[w131,w3,w4,w2,w178,w8,w19,w103],[w131,w3,w2,w178,w8,w19,w103],[w3,w4,w23,w2,w179,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 463 [13500609002622091451,8876024269210136507,842208455896330688,743018085352210619,361763448526220046,12712460010582451461,13668666054485065149,3295989906278800221,2070258052971051776,6871291289598147356,17420454831596630563,2241872326337240624,2027122072366057467,9192658054394132607,190542935467533560,13529359441810368639,5700446291048008735,5692791663461718794,17445867568775551754,3527179546631740464,11885861140531559196,16741429859039808456,9843898963356848368,4463365783384095775,14725588307409371205,17891600376352455771,4463604213066533677,3889071550666504434,10454052930691248156,13166381222785851161,18136608942100208397,2025601653352941732,9966331970528502264,5707741490103421519,9807745437734861754,3390642921095846684,6898448084648386492,14388773186100588995,2283872306127974651,9664474669172449158,6883223287797762076,13964571205477106118,18167298785546456497,13962019972667629505,4256351424407875825,16105919487328092475,9731713392891046000,10342250431177088988,3904042034240814530,233610697602490129,10496984595024830353,10760189200232845713,12825281947694395882,11936133558125542163,6043690893901006094,6043693092924261306,10173249859639747516,630314693944015034]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w3,w4,w313,w2,w8,w19,w103],[w242,w3,w4,w2,w8,w19,w103],[w3,w4,w13,w2,w8,w179,w19,w103],[w3,w4,w2,w178,w8,w19,w39,w103],[w14,w3,w4,w2,w8,w179,w19,w103],[w31,w3,w4,w2,w178,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 486 [3730023669020432785,1005212867952358220,16098879691988003527,6011164069295881328,17560544244318551537,10456971598168658749,8309961899997499793,8336554195480207163,3741043670331911603,3725431127039795003,6820233509773655542,5513755885549828022,16427095411274562748,16108687540393178488,18270531271638165091,13525919760010412261,13911544612494556301,13479550491331137787,6610424296310042895,17884706681625621215,9674821977431872573,17924884763701539087,1223824427791530945,18136293798303065055,12758434942736408513,13646152804351212235,8133473499114221761,17983120393161936926,11659069567809879565,6194604162080511770,2440892978314513905,6862170075471500797,8457545659065259509,872304264741649259,2161098572797262812,2572183349627116728,6043582466960262064,4274960334352147385,13448798098112426933,16072005087754402672,7732880302939987299,17502027255871437819,2064042474060476353,17414529214708768684,521838072236664381,1918881940804374001,16116758730420510483,18209095333741269619,12906749996361044509,2157437186419143135,9886491738664722376,16112134976341596365,11906950997754117169,14795260889263848664,14059663401084999157,8819138568905306591,3403556091181398891,17454549676513801140,17560573870635470477,13211121745747470141,13911353424538891187,872304263403606257,6855518831980168975,1097594881057088435,1084869895217965937,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w3,w4,w2,w178,w8,w19,w103,w454],[w143,w3,w4,w2,w8,w179,w19,w103],[w3,w4,w2,w178,w8,w19,w103,w250],[w115,w3,w4,w2,w178,w8,w19,w103],[w3,w110,w4,w2,w8,w19,w103],[w3,w4,w2,w183,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 438 [14055695109547908044,2369934487883301629,265750925583561275,4463599099406392891,10228998244631033223,13975714956002441917,6582920546048752491,4276829150344068059,12809288607497237930,18167304546709201347,15424262891325111088,6564737303503176108,16073851358211589553,15140534813420024312,17356625633692857695,11516300138411048129,10031502039295991284,18041665319680145547,17922135250179251972,6153007304963310909,13560865982103522131,16070240642859774908,13604729841532714033,4558473019423833285,16103653106520113912,9260261961678437681,16095176761894977776,13497205614312787249,13093580085610483582,6176045142263950221,3527367782617380203,17370156098929102620,9799978128770613058,1113925522174802005,16085515438208049025,13601731865038930936,16725791837158489285,14193863552534639375,3529220329653079723,848074041180091407,8146946816264764495,6583071840061469455,10647666415539002587,17502476428128799052,12352402544419787248,2186007197243097590,17412220141354762975,15344988983863311741,16562943879887565945,9430418958703668723,4404052330112601933,1531772414721913573,7689815418820276541,11024303774263816671,16111907157068128741,17563925242279689777,11665787579845829405,8349646487599439646,16075666984842837503,3743762184996254339,16093681383357983205,3405443]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w3,w4,w116,w2,w8,w19,w103],[w3,w4,w116,w8,w19,w103],[w3,w4,w2,w8,w19,w73,w103],[w3,w4,w2,w8,w73,w103],[w3,w4,w2,w394,w8,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 362 [14102111510050753480,17562929395179670579,10136407535880565638,2158858988084964188,5971556861796628223,4845296777443620159,3362082116689518395,13162766634915465695,13201666028181825163,3979994864119463411,13650038519332452059,16085705846855605754,9267831547919024003,4124720192200021235,17503997094143890678,1118852773818581149,9726666367642339068,18162884239353097231,1809879769127063430,7583494488919505007,12142794732144440287,10655403734932774702,16110779479054958074,16081977480067284371,4463247413078782985,17556121603347701530,12401188371723930173,8808470566808444718,4553982821772338143,3674725309220860671,4553969559852405226,17568330159456505087,18252019412561251378,1165868525296677679,17305608591762685949,16121265924977895997,4467188062232640675,16076511398848306682,16110112504633225634,16932723700454776311,4464390901983998417,16077141750844743515,4466079753454878505,11384118955296552379,12064773793346737475,16131843195318216462,17284731665732287985,18284567997688831408,3444395201659088844,3674039126521269491,14923507702682549455,4463844447957822972,17575891548233129827,16114897604363365437,17709243678301606067,16077481060998278205,11383626373298780355,18292563942299401508,18175964984324781546,16653838502090298335,16653837402425778609,2107112002846690801,8495264931027438047,1993566]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w82,w417,w3,w4,w2,w8,w19,w103],[w82,w118,w3,w4,w2,w8,w19,w103],[w82,w127,w3,w4,w2,w19,w103],[w82,w3,w443,w4,w2,w8,w19,w103],[w82,w3,w4,w2,w8,w19,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 450 [6145807058398889306,17560676591911847620,11380642297261911949,4806612516250535027,11836498741849146396,11114308043412542478,12978597810009064415,12876138246522063682,17369895390076931650,1419807393280468125,4256942557755019709,2475902011584672289,2450107996942951715,16117013196169716703,4299859858112078547,6718791342775944251,16121528433354030578,13529520150578079699,161353278565338043,2941940280632443424,17391177360444774879,17647949417093417773,17712796624698146973,4465601512361488576,4465808368306470333,16073298553820016861,3332092734629345113,305749937253974047,17782059467992045632,5268638241173235981,9456978961809727340,17604076095523823092,10572632784155729469,13250680193232843448,16088115305213116850,10229959845820539298,2109677598848599119,13816963080842355679,16793347607655377990,4255412033159972548,2634110938443826308,4908150767229813428,13889577524327973931,10230245689203499440,47637417227657823,8584663799488044839,17780140645380841250,3355427097348612851,4624620190434509042,4964056542860329695,2571811103090549789,1254779190712017211,4935147451317230090,17302586660268157739,13352509]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w74,w82,w3,w4,w2,w8,w19,w103],[w82,w168,w3,w4,w2,w8,w19,w103],[w82,w3,w4,w2,w8,w19,w103,w277],[w82,w3,w2,w8,w19,w103,w277],[w131,w82,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 472 [8826483383014292132,11837786047573149380,12982543248833582094,2634029920057082300,13348097843409057860,4970353302637070100,1641215082291227511,5036114071976684331,11319871046735043854,13889591370452177585,2880297780410102192,16077049129112304306,2792161085475659955,17167145299943894031,1301155600207413819,17495114409251501023,5565871882889327347,16014221743439413259,7628848257347166674,14725464339073670440,13486921404653313579,4465269237640696799,6583096534738086732,12836027573392321499,12838402588016347938,12838391425103047458,14628239923425883170,3137640813797544462,2462237676319842603,17707227602966234155,17933201773447334657,18085540965099502777,16104303785013375199,13672004680687596995,18136030862095790316,14628250935029145345,12812775033081438091,2503086385737295100,16108192771062936242,13527882937954710259,13248667281449467067,17495353097741711320,2462284947202493185,15828563904466725675,7804099180594838964,4677626497694845636,4968560543028690417,13095555896434356692,17889616644110437573,7799662621377227069,15798880057753824068,17489378873727960283,17385166164751771933,2245963731724145765,1346883957359692608,127665]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w131,w82,w3,w2,w8,w19,w103],[w82,w83,w3,w4,w2,w19,w103],[w82,w3,w4,w13,w2,w8,w19,w103],[w82,w3,w4,w2,w8,w19,w30,w103],[w14,w82,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 471 [15798661911581547332,17366430488111892164,2234335608809919489,5642730999967063360,2262487370671872876,17394582235390119414,17858566363991301989,14689413576193768509,7835293300239843359,17780245536933137176,18159074791198125057,12818648340007195103,9788696101930100220,15095444850234608413,12813265117840612535,15128693943702379180,15859402176057824490,9168749526676085775,1798026679376550865,10016552037018353085,17887042137560193425,1008182484876954125,15891265713841605514,16109865403596210911,17379177627123259603,11474600917241261885,12950931819906447419,13959114800651779576,16107255599333486784,4039262911068679667,4463586697615934431,14441913687351986235,2604412899526740683,12110435290138249227,13597409332678301710,15119630809705270155,17560010764024789937,4464109227995773905,16090022210671688696,6033200241202935219,13165844560342635941,13460630038030761919,14042184713355772851,15551566904636269493,15196185090625495991,4258781962314838967,2250615895344003773,17884080953382026416,2903353621899429949,1766260835893773535,12948891286636072616,9807445859674852284,8995950417355531651,13220465912763334136,13527422108614770614,16126579426129138408,18219518026749544947,3149615181]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w82,w61,w3,w4,w2,w8,w19,w103],[w82,w3,w4,w2,w8,w19,w103,w551],[w143,w82,w3,w4,w2,w8,w19,w103],[w14,w417,w3,w4,w8,w19,w103],[w143,w417,w3,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 451 [11797979247248914298,795759497717708603,9267831561290857275,4319688654566406971,15869396441969162043,12949824609950411835,16878105691108466499,2146954478046090160,4254737251566340923,15254205288263307449,12951444012757275569,12867874179590208363,4308887078104904627,7699848438001396539,1773844562954245050,4300018159760161595,13511846777815022395,4304630058195831736,9023822544411245499,11538005754202143547,14602274972815276987,12257772915722084225,9352792536108534728,2127907669408841962,9478050108555410235,7711561386701324517,15810849152369031128,18136254946815466331,356039642677230411,13293974355767847099,13527543366110393276,10326999946352414197,17895226810179735775,17906873989796990525,12825046735480217473,4464564434408026616,6171021420092777792,13583109343782841943,18142346188286576828,10511235485573037160,10609909780810955723,16420016755417366008,12825046808190521226,16068929181089247736,13524867269674466425,9597440990523953083,12812548386004721436,14419595787935543746,12822249639671005681,2246827490940858872,16531093507173994068,16562883039133151728,8428683222271049136,2035903865026284476,13603437067684149071,10028262015055806559,3110611032905293611,10023958307655355164,7952716317596811]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w82,w3,w4,w2,w8,w19,w103,w250],[w115,w82,w3,w4,w2,w8,w19,w103],[w279,w118,w3,w4,w2,w8,w19,w103],[w279,w3,w4,w2,w8,w19,w103],[w118,w3,w4,w2,w8,w196,w19,w103],[w118,w3,w4,w2,w196,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 534 [5727430749110098892,5743493570641468923,3967103165555144635,8201581260542162167,15842288061699456439,15734351922911487674,14974398525439653553,16119789049936134394,13038556721652348643,1288543756631143391,15902731461108802010,6853768837197786289,12441789295342210551,12950173453788445711,3552760788167020931,14725464338837916619,17933268807953615627,6884383127416849661,12961110645091536375,18281718088811532767,16126706231876188429,15118786138417262769,2148003679940968945,6632114273623329566,1503973857603618240,48143975607824901,414490551960817142,12684129824062627964,17726180273876934137,459817821283586381,13856586750672503566,2539461831966312388,17594998882377485811,14402331829582028699,15081975440160634630,13095927715722888971,2143079094064732933,13887326818150199552,10511289440036501449,11169212173395032014,1318975258089230352,808741049751048208,13380398661598753635,2244112847459367348,17439015081999051810,2493197532149084493,11087627647971608543,2511211975474621627,6638853569914724299,2883112972512796450,16079298864504615483,16080439548457400356,370761403599040937,12240544242537015984,5832832540015242083,2445491937184112390,3311198770643918684,3310713271621967859,5616108023645331412,12697018505600412642,2543960338056519162,6002718050215998687,642499581831237110,14605770773952566144,16094840263782610376,16112701834714638594,9461482825261503065,3809817137712942584,3907217037186798378,13393465747412298422,1790424675]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w3,w4,w2,w196,w19,w103],[w584,w118,w3,w4,w2,w8,w19,w103],[w118,w3,w4,w94,w2,w8,w19,w103],[w118,w3,w4,w94,w2,w19,w103],[w3,w95,w4,w2,w8,w19,w103],[w3,w95,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 506 [2447971238614200543,2207361664544207071,2447971238614200543,10308160799656507183,3313579361125925599,14136222372717247748,5619987520932409834,17385266146307268595,15223538100604970061,5619321560113630715,7227704759823052628,13837695785606005983,5616001514402243829,14136220888338477188,41744015521680048,4409271064631218422,12730280062610352640,5619559997498155018,1004904700339840708,16112473303534780939,4962721158537555849,16079170849455599802,14546427932653254089,12744943249583646151,1523671340268789232,1248868325760245522,3075962209460039155,16074302610754619871,17486277364744921940,16070774891252731037,796556639383962705,17497044336969375580,1454086164467139629,11383612583279669983,133383592021455100,16086187146823560991,18398576042678617305,17448572235921612785,12347898945376291597,3311768201000062454,2234140416505030336,7268538021439987613,5616841982164131713,11381347481596957238,4123387190580503229,10721166593435067958,3429947656661943100,6688678658208014237,18243917944491523375,12201215674581535261,8014542020845722019,16111407592249832863,13176186258174457444,16110346595173030709,9589534956609051187,10830585934613416329,15221492073614444905,16112864476619464595,3956939619011870052,7022483118189666351,15468631746372349999,11094243278565842419,18243969928205565231,15200736363822264217,17307283862578198943,18303437687931133906,16086091844159725314,16708140476234857545,9749720849663348222,5618931986273991135,16086080838482014135,5619776414498550983,9574380463904317415,3402555222485041905,17572194583294004720,17307055182850243842,3266404382797]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w581,w118,w3,w4,w2,w8,w19,w103],[w118,w3,w4,w2,w8,w19,w243,w103],[w3,w4,w2,w8,w19,w243,w103],[w211,w118,w3,w4,w2,w8,w19,w103],[w211,w3,w4,w2,w8,w19,w103],[w118,w3,w4,w398,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 528 [5615995059067305728,9574406562363945112,17726356203587444747,868099137592154189,63699046517235739,1046206939112201995,7401296616017540976,14607648258168917510,12845075015625931448,13456514754648341178,16116993051184635386,8136526254207340164,13455260990173850539,6668893901513862647,13067721722201602987,12346630140554357514,4182401131083705221,11762434376545550,14424902521467612027,3426302036665926392,13997714912110115016,5515850349365033656,2159528227937926284,3313162506899262570,18065725772256644900,16099592355612451725,17768072004536810250,1115406807274846541,5834331590332047194,13406936462452569359,13352604108790407418,3313165794998725547,13454411343020403514,1936505293734656695,11575622552872729269,17850769110082263775,9574621998776389456,11880402540211714751,13094978667299911603,13836834161705356727,5616838266423654901,5616552141858668634,6919962106750742650,12318204823653320975,10758521166727344640,11880402425168767744,11880319940858699785,6646189589684684395,16094822751680636127,4467189158145936804,16070693810992968644,16080677104825347348,18066799994877112756,5617918379628165197,13093335644516342603,17448567394153827773,1006179980749307149,12625279902287962109,9259436155923724554,16110262850314862688,16080865763484317620,7689815433920522420,13452550789499980827,16116988523412008442,16072128448455113625,11118818691745513945,12352084785428671339,6375825674202733708,16117164113564239275,772847683811063897,6917875232651556179,8877478520619969403,171]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w118,w3,w4,w2,w8,w19,w103,w245],[w118,w3,w4,w2,w8,w19,w245],[w3,w4,w2,w8,w19,w245],[w582,w118,w3,w4,w2,w8,w19,w103],[w118,w3,w4,w356,w2,w8,w19],[w118,w127,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 468 [7377454427140742092,7148584565575412015,7475891654794976758,1109674804745560315,7333759483990881897,12746977096256000735,17751032523749292907,1091651577298760621,13144520456441636453,6558848323348884151,4818629634724777052,5616711449224359412,5616062737577271075,11382507070882181812,5615998965855006797,10212210745332706218,3318574744451233792,3917094796272635051,17967638024229765855,16108730312179188321,3673615627257777844,12349824088665206265,8891883516254727666,2297730744508069547,16137397961710592502,17273902577309578168,5617711929057469873,17271838598336225100,414432379575592369,2307748321942064624,12324316842893493471,6583079740389067440,17438099329726218444,12392750922575401805,7390677492898467760,6643968267503284448,2157281524792348717,6598039891846827941,2421211483486825971,1056621782065624287,8979613972033193183,579521429398608351,1110137886805304543,6645504804600451321,9253408258385260322,16112280635179196208,16071097480655010393,2753497120087443908,13568769169842147574,17486232238649375026,12251380424726693037,1216108262737249541,16072372763649698304,10641438979499166474,6629895730878171904,145545511775916512,5617412605758182623,2390833813068841004,1867953639190991072,19907807]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w118,w3,w443,w4,w2,w8,w19,w103],[w118,w3,w4,w2,w8,w19,w11,w103],[w118,w3,w2,w8,w19,w11,w103],[w74,w118,w3,w4,w2,w8,w19,w103],[w74,w118,w3,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 476 [9818937388260133915,1769128363793323080,17273674536796289503,9639479501329755008,6142469573757864863,7528716758767575683,1227263119214019716,17438097049379408923,16070901335083508557,6300666722341746068,17271422731392319568,14749533973087218432,13791411987467181829,10378618869239590391,15339166872875260383,12745254350454316801,11880218298262294279,13477057073075212373,15339067847721574587,3312709289163993092,16077891210135658372,18436011836507818036,12322575218813984669,537336076025050335,16103740937619169147,1004910518019471812,15339133524272524235,17849688230779023365,8881430486609545997,13784075428347305899,11073592798025174522,12923887654122804447,12534324039914204058,17472594372919484245,4417466562975232592,1006478340031307691,5617412606728829883,6668643731236225054,13033551380697992,5224651384656661430,11381028311908603924,17273674535954937711,13527556314559638400,10113360198568697732,5616145711546315743,9503967039255273261,5617366283832506555,17907866314828662878,17497856185808219725,1983757276436970829,9005302457625528460,10614412734027156984,1053264402927930872,8901271800794053087,14186193671618999519,3426257421550259338,12646943084945918648,10254125135119120580,9995746717243247119,18078820731776907435,8885871511650117293,2074835883]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w118,w168,w3,w4,w2,w8,w19,w103],[w118,w3,w4,w2,w8,w19,w103,w277],[w131,w118,w3,w4,w2,w8,w19,w103],[w118,w3,w4,w23,w2,w8,w19,w103],[w118,w3,w4,w23,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 456 [1979154185933838192,5616552307519589388,18064071119967289348,67466495038359885,477100480808381291,16077862235509100112,8865351143125945572,18064185018229160800,14734558770959105613,12106786971343707,7755090746064260594,15780865642064446735,6582861170304987355,13474871303430061493,2458409093860200672,2306494265150463747,13583717978015989931,16491938307919734216,18066348118358685838,9857354134229880653,9386873152393724687,13166362531246759704,13586178915613694861,4465398520647040955,2995199418184038627,12706198494047697842,17796452945435530745,2206193939921476435,3691911514350631603,14075212682193743691,17547172996961428933,6019827892495589197,3523331563212944142,7690658553819115749,1032948427377302582,4818634149919448883,5616450163302068790,7732103323804414773,17765918638509876139,2393036218630782029,10136471423627014367,14889428112427625308,16075109446403042805,16091165703798723316,5616304517953959412,2946725349655781884,3907633174538445089,1361967189792256534,8891802957953060338,1707]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w29,w118,w3,w4,w2,w8,w19,w103],[w29,w127,w3,w4,w2,w19,w103],[w118,w3,w4,w13,w2,w8,w19,w103],[w14,w118,w3,w4,w2,w8,w19,w103],[w143,w118,w3,w4,w2,w8,w19,w103],[w118,w3,w4,w2,w36,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 501 [17310211915967052298,9533540089594233749,3842924340384231984,6540172471779898283,7268566869373867317,3802409602687150907,2442418183606762675,16116807101676075022,4012134330610348666,5480302810019389354,16109954948008978335,16079069888876206628,16132648072928686996,5696013376478456756,9378970859306569509,1007615274313877912,13617229360353229644,17954095655135154911,5618395901065360541,13369368192519144094,13959961428902235643,11736155740234166464,4391912573900157699,4017103049761965279,18101857457811021739,3919077651867153166,3487947697917583152,3835248105061322981,16516448286156709682,15344669068568311088,11880217871472408327,16082975703961666308,12736392734541435397,16126602191694017873,8468138559267877956,12928558219601509043,2185202752675328239,2185182159412525753,6572367811394078131,16069747008570503387,3617853975979820484,13602377977260410335,5706977674226615733,5616961662248832496,1034488394319358824,6967595726681259443,1032227372523382070,76859896209607707,16116989413353565047,12325976944783570437,13166180788513398683,14468577648813600698,12721175445856828085,2341975137650236922,1248432964750335915,2786456456063868843,175019]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w118,w3,w4,w2,w8,w19,w39,w103],[w14,w127,w3,w4,w2,w8,w19,w103],[w31,w118,w3,w4,w2,w8,w19,w103],[w118,w3,w4,w2,w8,w19,w103,w454],[w143,w127,w3,w4,w2,w8,w19,w103],[w118,w3,w4,w2,w8,w19,w103,w250]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 482 [12957484202941221915,16101751711930051104,12261337916013751700,18097347362640571040,2243456894586237454,12842902823894719986,3075993914094587427,3868695374716138719,14402319137469310245,18236445996803368493,17534956414980571229,17361479880643913037,6417055046646397101,11216948293652185468,872374266541067161,16551377290065156876,17836759546670173680,14186175545164687693,11271221086369410993,14042101789695795100,5618748014934703610,831404848440467437,6848735931064120543,2815134536701560316,2475898709395501095,2540414959317245424,7687893403017879781,4268034810420355707,7268540559594142386,7719433310898924415,3076586519951801195,4268229764617906990,16852270935382997170,1034470802110609079,12260511084343836082,17883563819298138784,2572155661081710480,2738752495415255611,3855466050815063263,3076211596998944037,17421524639130013938,6612961771019766189,17694888660306882588,11190120231248615693,11028125800263818154,17511385476644953036,5616944545689616973,15810948604537571351,15842438693012225119,1007785665032327391,6980480526300864422,14262987432391129274,6866733741667748959,6583079905398605308,17851907972554259404,11384738907704057780,8897752003157407727,15842391415800454007,6582861558361536176,13988000653057420155,580537559385434037,2861251637779856136,12369996652997190927]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w115,w118,w3,w4,w2,w8,w19,w103],[w74,w3,w4,w2,w8,w19,w103],[w361,w3,w4,w2,w8,w19,w103],[w3,w443,w4,w2,w8,w11,w103],[w3,w443,w4,w23,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 388 [8842749002747918087,6677585542086783147,6771350116736371384,6928188941773657073,18067533189450545846,5618064248407829296,12357870638896753524,13670530136202862507,17850243337847629242,6476083542181497629,8853983756674984638,13024889241906948965,6401009313309111489,11664180047814457428,13191709576670343588,13670313515267046838,1016523905065450465,2634030629926763764,1323478743607275841,12819241927256224231,13957190838030070246,5707118134896673203,17514068049115035021,2729079820320186973,13167881777895288308,2196597448203679413,9812766405025274651,17884988156619120520,7723240316021994669,16085540514222175006,8351560367912909649,13844031959532989214,6771004679509881264,12534335122594522898,16691006493652121561,15338983308702729906,8667985641155911489,7750704932176423694,13937509854770888990,872310190383906585,1291384214144158747,12786136219668019639,6769773240922562041,16838389120658152306,2728918885950230705,1013507698636747084,7781089220089311512,10281912224048340760,2011403]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w3,w443,w4,w2,w8,w21,w19,w103],[w29,w3,w443,w4,w2,w8,w19,w103],[w9,w4,w2,w8,w19,w11,w103],[w161,w4,w2,w8,w19,w11,w103],[w74,w3,w4,w2,w8,w19,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 375 [10335106127789047724,1039500399299216378,18061364500301704605,17786781277743404965,2247855531259977637,3881903176915426483,1793098893503589664,18157224480829048846,17908416699846892395,1245390945928221533,7781089220217239256,10127134907105773768,16899816234596137868,8920261430255181696,1765737244490013880,865533472397831083,3312694513995815756,11857399876489875517,3881854508429340704,6769123475144761778,1964517155919176243,6769019495052959225,935617380773394803,12312596996163575323,16081979194370350860,17415895640339171381,3881835676766511965,18157331703823986889,6776807049185250508,4471014630072519707,17468704225248488953,872524796349428877,16195755404156668955,17357085964782231027,6769160232688669533,904007435249643763,2428771566235687710,13465488810536450783,12924754652263997223,3255291143000951835,15043629943437941516,17984741240854405554,11217888522354500701,1977557111384252011,5618468251811712062,13179666309388492589,8795400396580943542,16624874720413423378,28986228658]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w74,w3,w4,w2,w8,w11,w103],[w3,w4,w23,w2,w8,w19,w11,w103],[w3,w4,w2,w8,w21,w19,w11,w103],[w29,w3,w4,w2,w8,w19,w11,w103],[w3,w4,w13,w2,w8,w11,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 478 [10993076576770067483,1449623477245304708,18116692514612886239,1953168173958917115,1948962477551917836,17348341587781819148,3310622497755083613,5616060187177937825,11866404752546722877,10457946238194463207,12826276751562160384,18105699716145594294,13959410375293526011,16103780160606618032,16091915369573774133,16118715092019969077,7232200829555487842,16117013809348866224,12818561688820299732,8185611789074828048,5034888447441264119,4302166873541155705,4310312014171102704,18157224951247881695,14618553751596640619,5932126219588198279,6769347353099165475,12230029324588019973,1790421450276576169,15793925110793550001,17633094334675246584,10316269834572247570,3311745807363076650,5250948846927712961,6769475416125021742,6769632821715063413,6365238980801798900,3038518722666058322,11915954336303314730,6768950946385752615,3014807830696109509,10519478873647010015,872515070091009826,17447197148056787724,16079858405290962349,3038371887171105125,13667846706513206768,12744943456984234859,12101869229705210570,16287262223329260927,2679411064227843571,2681144114664735378,11740231109435133477,2905651539464888994,17676385364915436475,16263033983351883357,3346422697917788362,1052103845728021215,16111794074881217759,7340717027604984922,4516538074261302906,13085579156266595047,13719617691673555430,113227238]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w3,w4,w2,w8,w19,w11,w30,w103],[w14,w3,w4,w2,w8,w19,w11,w103],[w14,w3,w4,w2,w8,w11,w103],[w3,w4,w327,w2,w8,w19,w11,w103],[w3,w4,w327,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 501 [1975705963047190043,8756561153675681689,10417096821587371927,8754063050839979487,8472842201560881047,12586991320737167031,8751218373594167611,6498124263087037945,12819142569570440528,3310675359585777343,16070661921047961450,17830026764717258613,16084485100848448605,17718269469527439010,1977609865588454045,17417302950868530971,11402547814197824813,9288653675518156715,7340609410952508135,6772136066250509942,8554224478835783111,17824675473287968223,13216790009164259277,13889583660308345574,17910962913436205488,6771177956814297181,12534790857909723028,17683487262400641231,13168454626924905117,12803946709533176246,13956868210129219777,16072250909662245296,1359836037781765429,16122092757704480446,12487911868527648210,16716603126013898232,10544579872161773232,10779231428498808728,17776252772266925913,13814433991150377053,16139770458881308351,872304265493134469,1124021245086302457,11462470000128155544,17942507592787439097,3358200549020253517,10914915882167632045,13165597828768738809,18119633929469607871,5616056380512893021,53468060210534906,13517827364056106463,6771964204717926843,4365335199313659417,17710422274285843651,7689272711801953408,6007840245635807247,17551728275300243833,7536378807613676109,11188594307726200307,11736265425218935354,6572360283864256309,6223398014228708790,4163399679177783609,16084427925565029078,12356582898745915130,6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w3,w4,w2,w8,w19,w11,w16,w103],[w211,w3,w4,w2,w8,w19,w11,w103],[w22,w3,w4,w2,w8,w19,w11,w103],[w3,w4,w2,w8,w19,w376,w11],[w162,w3,w4,w2,w8,w19,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 431 [17295570650927139871,13956685977288224013,10384452738279850416,4467868798540501727,17297923936972994015,12682385080305375325,17317534570848059427,20650974072759357,13974675784982072895,18090879123924096479,1953155828690938875,10799385654592921344,17696014091562196999,12686353206574344525,32472909239338678,15789040051516592351,12682700588026758559,5616052035180768778,2306092157547614458,17296802105502972680,1948946049042603856,17951982043049027362,16815875403806814653,2511387897502836480,13816963104809886327,3881868473154073590,12816985458260242984,2306447615504559614,17953550308129690847,4321307173031241309,18423651008963814322,11348261940121215138,16126018787529547250,921877131805467045,17957504332051934142,877372947865314141,1030744392852175149,7743286381188058610,3845503326594916126,3344969861882624290,6769008499931831801,855435901310728617,855410201793324722,16623250077352976140,18112346765180296693,1038958206384868588,7780930493304495867,935617380795276046,935355620003613947,14770624783096482923,13447567122888350476,2442322127821660053,13166373424476346591,16081909329485084351,9646445399855211605,474530533659875004,17273196950192887263,17330060214999760368,3052862349161582781,22647143419]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w162,w3,w4,w2,w8,w19],[w269,w74,w3,w4,w2,w8,w19,w103],[w74,w3,w4,w2,w532,w8,w19,w103],[w614,w74,w3,w4,w2,w8,w19,w103],[w74,w3,w4,w366,w2,w8,w19,w103],[w3,w4,w366,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 416 [1296573988798671963,17467738320081703647,16135146191793900877,7781089221224037347,17898958401551291871,18116692656027073965,4733495146568772603,3311293704381251060,5098004094624390953,4920848862828479596,7651039709047172595,4806104706968144015,4806930557354000712,17890694859472775979,9485389018655115869,10066048318764432187,13524522645902313500,9765923320903891019,1223176817322026744,9948189087984231903,13814430710598044113,868099474880480959,3161390938742277147,11808228536855004224,14153683311208840702,5378503310554999878,14180501193183878641,16077021918330532534,9640162265349143717,13688770413389366558,17931748187846866978,14440998240211903581,8681739074524987832,9565133203072583800,16887929815437782520,8740914136882628795,11952291091551316856,14178954246376638607,3412661741141373893,17774402113590457800,3909737960051957634,17910132780490524039,6548103307825723037,18066247483298013065,17483782128770878301,11791186744250856404,16117102903004113887,6588119169672097874,4183663037931808179,8889536889740982799,16117084971206401523,1103653123336829365,1790424677]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w3,w4,w2,w8,w19,w11,w103],[w74,w168,w3,w4,w2,w8,w103],[w74,w168,w3,w2,w8,w103],[w74,w3,w4,w23,w2,w8,w19,w103],[w74,w3,w4,w2,w8,w21,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 350 [12952831647789071899,13024626458579023041,973586282820579761,16069410856561450761,7723234818458024647,6769446329709354814,11402838307317454758,17470002673556252341,7755915980821287053,1038975202540615454,6583131718845979611,11699779791085886315,9554565689216802331,16074507161677379039,8153168159749617451,17586023741320469470,5088492140249517613,10227944743795314160,7756797183247905820,14654140747428798814,17844914677741642167,16123377042365297341,16624241839680912923,1016524330265411185,18425879652443469279,1259905984733340605,4667381853587372468,1376797438091484657,1054294604501946597,12755986287509240241,15042498576485796632,7362806260459199877,5618256001940525377,17343610610305327502,14258239293465811805,6769339873027864338,6771315469872730428,12413033552270635340,12294159533429714285,6076936292245558429,12837446827052391925,12767444345164870140,2512775624200925377,15609742176303058709,14258287885763907065,12420358061080660440,3392053526454411885,15530678812241949057,486318076266831353]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w74,w29,w3,w4,w2,w8,w19,w103],[w74,w3,w4,w2,w8,w19,w30,w103],[w74,w14,w3,w4,w2,w8,w19,w103],[w3,w4,w2,w407,w19,w103],[w3,w275,w4,w2,w8,w19,w103],[w3,w275,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 391 [5467234485935835812,3842565181738101380,12837147759890983560,9519215483523140540,1253335454282702328,13814430670977464792,9348271870829168319,11407048111137088223,9806794876887151144,2169534059569347025,13809689085135006583,17560573061642280442,6489639761298916285,373230010525242693,13164551362649464427,11600959140437831153,16687831880680660907,6770213129639930688,13688329000942807853,1636690023052611507,3755557296918876573,2009717612708465999,10042450479038035742,11988009958259002584,5574885160079007339,9334222014446957704,17906794468513801911,16683512586580852269,13220441869538211504,12804269334409098934,4890679594709006001,16653938571062189565,8207442977138796209,1962473355200854558,16707821681279507276,16110836987978690993,6769770563196894275,13107679152887277917,4446941478412271030,7628987009605608159,7727747642255793975,17549786649064239902,16624447680075636061,8782496354555076213,11736114664874646302,8547265663331032572,18434886860288153055,12001514555141748157,8388763538985731039,2193788145267272510]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w168,w3,w4,w23,w2,w8,w19,w103],[w168,w3,w4,w2,w8,w21,w19,w103],[w29,w168,w3,w4,w2,w8,w19,w103],[w14,w168,w3,w4,w2,w8,w103],[w3,w4,w23,w2,w8,w19,w103,w277]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 411 [8099124745314475019,8121993841804883867,12746606646191430411,796750903604797232,12735815469060841371,13387717079846666676,17502640765195435696,13340230431560908381,12829589160011565840,6799855655591547056,16563970696581985975,13742705534077886646,859032757893925658,16509680297838832395,17447202390554835232,17449011304511042749,13596985186453720669,2318833562209595585,16072114199176482336,2842583461817689829,13816963081548199634,12314494095243794134,9483016161686178,13717395684366266546,2937028636998072098,11339486759397565100,14664473955677563426,13034116042126570107,16323309571298516474,8627410012232088240,9956887159379977695,16564099685573064857,7772948378148560373,1043258273189586616,10439826337873782613,9910486806046241503,16111794680471086777,6614815081033546981,1048007186146352076,16107971484601098108,13483846957184234229,1530652922511673567,2370214239999154571,13095824195954588050,6573935346000182709,17716926993034615643,10068797051990045333,16769388014673744779,10163402636664613296,1149707]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w3,w4,w2,w8,w21,w19,w103,w277],[w29,w3,w4,w2,w8,w19,w103,w277],[w3,w4,w432,w2,w8,w19,w103],[w3,w4,w219,w2,w8,w19,w103],[w3,w4,w2,w8,w172,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 364 [17951167572993651186,17420517250626137233,14628465301401678471,2391165695589267583,2481305216099332811,16308187738402662697,3397607659168775665,16080997152917927601,5959770128921614581,13095555748559004269,3107658968695225541,2679478099416021983,12872056136271649643,2484824995912197557,13484530156602454715,18085526563578425570,2454122239801107147,17461110363995972393,13426622652008346194,14245944338101809706,12884206673550624180,15799187911778611909,377731987169342763,3128961549468874879,6769840818673652409,13257268809357830479,10654160315532145391,4538393629331813855,6574321262439120475,3237625565632289612,15795731047497581023,3836425935348178776,18044199149183742687,13072506619242185569,6773121228625785839,13293464430495546111,17646719303081196415,2249019288062253968,1102919147381571062,16554317710976217017,16095634126534980291,10232148527901700947,7700961015445905350,7922365792434241462,8925959011850182464,16551273652905177021,31834034]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w3,w4,w2,w8,w139,w103],[w131,w3,w4,w23,w2,w8,w19,w103],[w131,w3,w4,w2,w8,w21,w19,w103],[w131,w29,w3,w4,w2,w8,w19,w103],[w3,w156,w4,w23,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 426 [2157999264228679259,17794530661158902604,16073151341611926845,12535193280122322280,16100489553557841782,4499249820060219398,15068606634607976027,16073729267867941909,17248216688031545862,11644936918098044179,16108550785599123726,15614385000562103302,1574110718617963541,1245448387749186397,17875279974442403551,10164999558491393165,7717154017600909793,16075840603826794971,1790331178030537990,4558762988364961969,17734987530790288068,2259454569452907057,7923554893834859859,5795553480499470304,17449204312926450463,3599991034614062897,13948203434296342815,7348951876229864465,17735117359649874420,14637485021123833965,2921025131734556440,6570108303518660274,11939921748977103374,12287429859355785354,9814843097684413384,3425040765458284778,2956296133235731957,1648185851956804802,13339522568015530113,13262638616866738934,13970090241093782973,13319006636876741559,12838839304227350012,13485236692633880604,4583394052367168187,8970215648239663049,1852304056501107867,13723276453567503259,836274917757286841,3561777420192926619,13380530513529141684,11228029921992612624,12919590705068481291,3797391673756052985,2605423371]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w3,w4,w23,w2,w220,w8,w19,w103],[w3,w4,w2,w220,w8,w19,w103],[w100,w3,w4,w23,w2,w8,w19,w103],[w100,w3,w4,w2,w8,w19,w103],[w279,w3,w4,w23,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 520 [12948275200893065153,1648206519121034003,16082657396555100179,10857608815548412660,17667041980122181809,6501812138960728289,1247899454608644689,12778138115302996027,1418980551237372691,13944186474623667649,1419673247858838531,10055990401612963804,2512969611452408031,1503921934216140982,16613200344259321604,1207630942854574096,16074180358185049584,12948220152656235270,5853416967993800723,17421152545850565024,410209155437060461,10032634246819197403,2144148285617018591,5882321096465423228,17371880260930019598,7922026470155719021,4268031190819713457,16112552049932731313,3536382810500701778,13163451824909645023,13623813231420682417,17382552142530417585,12770945995627417965,4353938798036632595,10228724029031001588,6100821952215467484,6776192418365914609,7926079020010960709,7922330782182858498,6569585581371088674,15883189679281059252,4258258467017407364,7819927668447754335,17782957769418258527,14474353101860252570,5616539449984677965,1469648962670425183,5506459263951334111,4494016715096401375,16087972632749991391,7924118441958751238,13687486814802099010,16085498028138297545,16085472175730953883,16085472199168693542,7922592330033338150,14535308091826036626,16085098030203345335,836295819655756388,13485711650033699739,11203966981155109305,11171659038972167036,1377000735704290527,11172039360473271195,7924562156644440843,11172081244221184962,39755]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w3,w4,w32,w23,w2,w8,w19,w103],[w3,w4,w23,w2,w8,w19,w490,w103],[w3,w4,w2,w8,w19,w490,w103],[w57,w3,w4,w23,w2,w8,w19,w103],[w57,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 461 [872304265538600091,12761429707433952124,11173882656820631993,13384177882779918235,11190208173285490169,17468883172265794379,12928704212555504539,3797391673751989753,809305479079238411,809305476662274875,12338467953133218795,809252700246051643,17346105613465918219,12732714871767634797,12901417804329169843,13425430201796332336,17346089751541953952,4297853900765375165,11262107642469522187,12338521211968014415,836715202031074059,5479539597006027787,13268413316985278443,12948887669545614014,12732456660050505904,17562989471912390128,15627127004297108573,7922026030405041848,11578956088278203235,13318193818401748795,795970268483008730,5816129884962859999,12950330220747994891,12735811071426677232,12949450598024851646,8978941341912906173,13382506624568635775,17553757811189931801,13380682536957223789,11212752982107601328,4019946211115741003,3574470087929469820,16071973347238418865,5448163051192299830,11212788166563154843,11212638826548998923,14534458287394356284,16112538324327856068,16074593848740745826,3777941543692382790,7236707720201783007,13537780613883840223,13382524216649052350,6600970127731979453,8961351534248386379,13382384486868343857,13970030755598289344,1268662160006641611,799747235135746459,1655553012671047135,10176118862704753075,10181401856749312843,21123728461761947]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w496,w3,w4,w23,w2,w8,w19,w103],[w3,w4,w23,w2,w8,w19,w103,w633],[w344,w3,w4,w23,w2,w8,w19,w103],[w3,w4,w23,w21,w19,w103],[w3,w4,w23,w13,w2,w8,w19,w103],[w3,w4,w23,w2,w19,w39,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 490 [13001312344369503243,13638833784315725535,796662946107093168,11212649203247396266,872304264189045579,4254753667719867195,4254506623885314875,16072110168755342091,17344407524605344822,16071993240744354925,17346089751541956422,6614762884620315837,13674256407702255163,13020948536365396916,5425451826512870243,13384615301676840118,15784636599731204852,3907799887259759798,11869892907086689099,6400945156261196725,13020105235106211002,13243318218442191027,16085096149512461081,836416903373762902,6614762885700324251,14708181028262364028,13380530509979536203,11239747770801429305,11185586101280267163,12919473530284955359,18113448143213607344,18113448143241602333,2158665880355988765,8645609347322961893,3314176397703773023,17826055747196649378,16087541752698720621,16311460979842898982,17790871353365054943,6304987174055305079,2552960682254685919,7923942688456259295,7922365522851061509,7308769896615306581,872304264942671583,9468267757250790851,11172164829277422392,6014465627244870263,13218968940560725774,11206484147734298550,7157726954759851683,807643029170967731,13281005921078654475,17562543974155268528,13387443265178647428,13970030798621847200,7124426242457991630,4299542717915182008,823962995984520159,17503815324350305759,12748260688429518269,838192759294528368,16085462846326700859,11937366704880532310,13320162067411701413,16936889259083423651,11063786]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w14,w3,w4,w23,w2,w8,w19,w103],[w14,w3,w4,w23,w8,w19,w103],[w3,w4,w23,w2,w19,w103,w454],[w143,w3,w4,w23,w2,w8,w19,w103],[w143,w3,w4,w23,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 512 [14553860567216174531,11789108231809939367,12926268933123191566,14250327313826759092,5989368956409362021,13218970040082839310,5984812275872022454,17709111047250727742,4419965839593304913,3979554411998786783,7922036505740500941,13584700601260893685,13885472159609600092,14537822246784500985,16095016373965512885,2801107671845137442,16072091788043422518,9391657880814401524,3523337437598572299,17612998370168533175,7922026044490495543,16046519744007703493,17921524871304106168,5421026886699179076,16952945631749715547,13992599331505291791,16090044197465957117,13135718554721827426,16973871240541715955,16882741058518879117,13318187195007090162,12515754867894237396,4291201278465924063,11937436994314106443,3361020948210060965,4050921190732266125,12275646748453090737,12902429869985209307,14723686903506058745,17730210167105768539,9814842465111641373,6574611913822113363,5984812275989328654,17709111047248302931,3703893498841396049,4446077421052180621,12337845075494621263,9641019391293838221,17316141947379103171,13098942391980350532,2098099287479219386,13127416438789910364,6043702380135374728,13454659510427667340,15244028540212709556,12895129052512991928,5452607129505188827,16954728454148534091,19371]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w3,w4,w23,w2,w8,w19,w103,w250],[w115,w3,w4,w23,w2,w8,w19,w103],[w3,w204,w4,w2,w8,w19,w103],[w130,w3,w4,w2,w8,w19,w103],[w15,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 403 [17850229188633320396,13242024897039535117,18354744497447763646,10168774276090125709,16999820576031686321,13165914785112767927,13165065927843493299,5998490574573713334,12227816926825100779,813756977589631723,17400795825131163211,17343564043248158317,7412813985113134701,13215495556784524086,13752831744104374457,14248480735805617332,3251034579787172537,11704283783720856555,861663050730102539,12733658616155573739,15842268270490803056,13741011016125189035,12731874817782886586,2469314258299665476,7799968433095450196,15122875402872418527,6820953612025198275,8240564722989920884,16562879725596491188,14258192279908138659,3125121993180099624,17564086540554561247,16518091886880115900,11635295303630794233,6769128415609413488,16604206335644852165,17541339153713555167,17294052228987553645,13614611330251220412,13816185418102657247,17669589613759237630,4513021203524726573,11267433790936462815,1082797966270055903,8025039487441435221,3402173160887905779,1365932569300235201,8565666574868340540,14221794188719517172,8279152714516494047,1368450870109465210,8003738449501826907,17785253819449283316,15122884099713560390,17500802193347790581,17785253859069402715,7907298375519671645,6255833115891721695,16634021920632135589,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w3,w4,w2,w8,w21,w19,w103,w250],[w115,w3,w4,w2,w8,w21,w19,w103],[w3,w4,w329,w2,w8,w19,w103],[w3,w76,w4,w2,w8,w19,w103],[w3,w4,w23,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 433 [12434993959226072012,2160868961963131967,17971297331340435411,3599058999619309492,1075088611625318322,2280747445328672109,15806328315336644515,13092842994672561005,17056011172969802581,14141096099261157872,6138962056027714042,8295480291400744015,16124279882333377311,13603438449003379318,7862714436836244677,16124291785468016927,5747994344174253176,840820701474024956,8843575297547130591,18211912260332776813,9249564536493121329,14428412529883861215,14254138819688831364,2158861255733743099,17946470338374122621,16617712042666622765,16527630656885509616,17915141130239630840,16442066597403693421,17320397625912935135,6769042912992881301,6561103026401966134,9910603654679430584,15523341078105906857,10685990547695584443,17502482448201871583,17356710333973090061,17649852316767876804,11408375638137802013,17412220141354939615,6770290599367310717,3124167400500787676,6808867382857360859,5716721129162142017,17631414363172619743,16081883480344699245,1428011097053355894,17403843186519486781,4367110402051090541,17502479756459461691,827708003962776145,13023054959576686411,17667042046909740793,16081972529129414555,1779215492844559559,5106813119764997451,13023769893253282232,4492954558254135733,17431845565890057951,13741813640756657341,1200]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w3,w4,w2,w8,w19,w60,w103],[w29,w3,w4,w13,w2,w8,w19,w103],[w14,w29,w3,w4,w2,w8,w19,w103],[w143,w29,w3,w4,w2,w8,w19,w103],[w14,w83,w3,w4,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 431 [12369996163706838924,2159698886819286156,14108288214660516950,5978445813050295496,12356508682975564255,17770625164102337503,7340610510530931371,18067287078937124338,16084146424016484461,13152445688467815675,16117044581495689975,12370130807442552710,8844119327095867103,8816487770977172395,17850775693008431706,13454427500233594989,13960516411067840445,16083330258651164864,12930086556506761030,18157224482383097338,2550827790144750443,17514115449756341048,6037979328217014076,8321142922882536238,2570488601011593011,9718712130860176259,1948946052257559900,12931339035201471363,18157224482384145914,3596216001556665195,6586140256840790501,13464455797328305066,11760367790333320253,12946509203283178254,4051054684675032410,4446939230896501493,6982201604689825371,3595342022319985119,16748312410576326227,2157295550014028229,16138770184121933686,5616717571967283350,13460604873646464891,3341303567975386704,6259816528258196763,11245030552044984152,11244210765777297887,6911630820390931356,13741382824026250740,13399299391359041008,6770992574944374960,6865173294260095773,12735811129341689524,962750]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w143,w83,w3,w4,w8,w19,w103],[w29,w3,w4,w2,w8,w19,w103,w250],[w115,w29,w3,w4,w2,w8,w19,w103],[w3,w4,w2,w24,w8,w19,w103],[w438,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 408 [4674486128520565237,17422370597762992624,5412277774534553805,5040036733614619164,6175249948673958111,6869593573311307614,9941904744888606292,12704378522952982751,17635734267768733364,15122883099553121805,1005626944966233596,4465522105246501702,13024050257244933039,16482810417391122616,13602478071901765298,13743011200194014711,10983707434657380286,8867125303860231035,13428427300571634651,8886997686162258853,11382768596043148411,16944838537532624679,13415795937803729787,13599386898894507943,12370115469039955130,14612679646789342943,13453190211471854264,14657367371483385514,12379369925565459403,795905397465380575,13440676066343067563,16775263979201591994,16117111463396374448,6122572177363825529,8897894239924103947,1962599787658980299,16653778485751061324,279101001027400113,10228253618794858755,16623885631796289768,9628202344182374291,16198869647181642018,13165683999209726624,2197113084797367997,13024889241826958955,7007024938167153857,16104296713639449688,6769164920995030177,13165630011617896342,1953188380812359349,17890691622816848747,5616342194730598493,16623603807585101823,4499631154480586003,31923819]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w14,w3,w4,w2,w8,w19,w103],[w47,w3,w4,w2,w8,w19,w103],[w3,w77,w4,w2,w8,w19,w103],[w78,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 354 [4331139146771545115,17934446165298304243,11794044100454875533,13166088705657116383,16266358320702797501,1954124502491536209,16519271555907939099,7340717194083880321,16538746106132762234,16669706668106649201,5484043058426275505,17897654509041830939,2435876066254104941,10871499683799183591,13167881777897520636,2196597448203679413,10465788350993996571,423211750234120072,3595755861745465200,2363820047914116831,16653866388039316455,11044167950692596801,7821814767132155476,16099503480914258859,16088361276070343730,10899868742687789464,3160198304495936223,1446849952443905115,13013333501815414676,16820365555803695938,13454418892345252529,6037291630687173634,16070356664568870734,16080677168746537098,13189104730012250278,15782772414615989754,17296300557827332987,10136339362904925570,10159309286203435916,4491781936132731615,15411044549936218626,17655534439871897074,3034545623574877549,556959516417127035]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w3,w4,w2,w8,w19,w30,w39,w103],[w14,w3,w4,w2,w8,w19,w39,w103],[w3,w4,w58,w2,w8,w19,w103],[w269,w14,w3,w4,w2,w8,w19,w103],[w14,w3,w4,w314,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 391 [17561509528727166491,2572609367358302093,16072005200762969311,4255465929618733910,7732879826623061771,12812164455252850539,4284812994635604154,13089013499746825143,17429412035385055907,15039625944071576109,16270925696033820332,6531163238469154619,2169453959186920715,16068929228134882155,17928134294782138371,13455725302649666157,3858016911366765424,12747383183082475701,13583391626588157622,14068184534595942492,2209102700779354932,16275873770627701771,13408305940297283008,16082685081606057459,16083405831403157765,829917832167729925,3866243132746533814,3966485944565887159,12915951780071061211,7136950239336492531,16936816460371121037,1948946052672599563,7922901812928000899,18157224353441952698,4370426243958817643,4442483334486089539,16732673355402160945,14426906534011658032,5616055422743198859,17447200599563102442,13311720807372286573,3727779534867640513,11017561654610353976,9852635771506619871,17320273303559308663,7781089220198720919,629115237131972088]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := [[w3,w4,w314,w2,w8,w19,w103],[w211,w14,w3,w4,w2,w8,w19,w103],[w14,w3,w268,w4,w2,w8,w19,w103],[w3,w267,w4,w2,w8,w19,w103],[w57,w14,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 467 [5477441547018505992,1090641358928774080,1223766404899077057,17346585031082107359,4466167714442174435,2640480496426913936,17329886885282463216,13974810713508046685,10738687994997293560,11557026034936547807,8095308808549429410,7924324361972682168,10995706169203958485,17490616651498983320,17526797053109973697,9447174540083010516,1976513795668172595,18064847873722736435,7740334190631831885,9505495657568024003,3870526335851214559,17553205498310178361,14464580597464639853,9269216465230100614,10172750954721894275,1957812062785757057,13527613201193900812,16108487965702322227,13814430633270212534,8349454632492435135,13295054769801263232,13493049363788593291,4955151925850684488,7835294884932038508,2120337765717269784,3665767567030431531,17644960365288571576,8397926843496845629,4463546478013555873,13006085520330369580,16106239146645107389,3570778955162009971,16106945897143595329,2106099080842048133,1348780247483344351,3106786269716384351,15614293382171637947,3687072731048410391,9453532475420324282,17526521970961266399,7924843965867866989,14081466517828103027,7925439117968768053,7181901907892057035,3509164492172571827,1714817806]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := [[w14,w3,w4,w2,w8,w25,w19,w103],[w59,w14,w3,w4,w2,w8,w19,w103],[w14,w3,w4,w2,w52,w8,w19,w103],[w3,w4,w10,w2,w8,w19,w103],[w14,w79,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 399 [3289562508858519468,7925441911212658162,16126714538356286411,12767444345174605499,17348341585555690236,16127458406123388445,16130607405717163780,16532147794582827909,13174662059961187539,18217958995895178163,7781089220161432429,4049211881913360179,16117042570733679416,14077186732436404358,7925442171870130746,3919754328251020283,14295386950172750056,16075543215173148151,15911411759289597606,18218131261312578476,17608876205620067181,872304265557461829,18303719202507514335,17320272474205061453,8121977349194768264,12967391582651200885,6865157887838974128,17780140645362791220,4061328257304193645,6644150014292286524,12745007360225166172,2158683731756894906,15077474769246837854,6769934769895271928,4285702299407217409,12060068707510533368,13502343498837624287,1654858043364340584,11793440021909730613,4446841968334157739,927485281579972319,13526243960969734963,12690263303020492346,12928347674274770794,1970806054600428025,8581807961751286046,13275731055735136155,1954117423265467897,17550293410343942174,7922707427993408461,12817721618957432763,10231186452184428982,13454476802521358200,16651768301735013872,483768519619950256]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := [[w3,w4,w26,w2,w8,w19,w103],[w3,w26,w2,w8,w19,w103],[w3,w395,w4,w2,w8,w19,w103],[w3,w395,w2,w8,w19,w103],[w3,w4,w2,w27,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 248 [1962473551315103259,1953188338003221324,82155031667546987,1575994311207842783,14330337357443063459,16671941085391852804,13165630011735455413,12819248595776943551,1954124540210475494,1975702664820943454,4386343781612838670,2191879118261087742,16653866250567052283,13957712639982217121,2185901360618389940,16264382481047166491,5338903967988780656,7771923635313106714,16088517974412716891,1730753646206851480,8207069711192263391,12819248309754520894,12804269332081037793,17387517582669625009,16664671006729682029,16653840724173907633,11665763511596869297,5828140267100825374,8206999341373712926,8569499648386334]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := [[w3,w4,w28,w2,w8,w19,w103],[w3,w4,w28,w8,w19,w103],[w3,w672,w4,w2,w8,w19,w103],[w486,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 237 [1962473551315086875,1953188338007415628,16085452959177907051,2404345390363295430,17561351199585877491,2193792128695601309,6806397700744355435,15810831433467681643,2207862635055969770,12804269334409097703,15483108809766975153,16653928615332072945,8207442977138796209,5502057731813665342,12890742885889817691,15798158769171646693,1894356936657558965,13093986099317656799,18092107861146658237,18099509187288390462,5502075324502792990,17715856628557102171,15483144118393446717,16487105213600762533,13093986099317918943,16509734282574751165,16092965405656081841,6574968492053647891,11408012440477481231,1583030011]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := [[w3,w4,w560,w2,w8,w19,w103],[w3,w4,w405,w2,w8,w19,w103],[w3,w512,w4,w2,w8,w19,w103],[w3,w4,w310,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 292 [6574229939560394331,12881673390783355724,7922874235636527813,3897266455663557533,12111832186113744699,13425769380266834718,6589592778271546285,12965779673503914971,14332058111481652197,16552071906400191923,1432023622259946187,17332276827572485620,4493219116651535437,11381094396149829404,11718407796890994056,6589592778268323312,7924324729684843483,2232572438863027254,6574250893694934619,287767809704614732,4820455538416541484,5536858555388732383,3385439997604962779,5599586614490543543,8853817477841242184,12811556851303968698,17502593368908476911,4349153819895946212,16275775965414247515,9737872241079797175,1576037067606841055,9455481108425858875,16551273694062693323,9204720699892816692,13428508948151348987,7052422273849834933,18104007740698447358,6183742]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := [[w3,w4,w445,w2,w8,w19,w103],[w3,w198,w4,w2,w8,w19,w103],[w3,w4,w312,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 1399) (nx := stop_x_7) (decHints stop_P 242 [6578733472364121691,16671863254079527740,1041935450983740849,17501372914739592697,12963428656002116237,10741039892049278645,3028209913057107717,13669242748763037450,5074991308506773173,16551264223127042338,6578733470470319729,16551264910324816700,6582904052070085312,16106356101970084071,16076243259560509670,13670040820044756828,16106152253081891557,11159660476317519637,1772005861294292598,16653848658380698087,12953958664418551217,3174574973761467589,16083961423649694175,4133424307036457507,11383003243387622879,8618446631259308968,17755123982083709726,6692267467566890605,16554587631638797180,14191903417636437426,12819283425944734943,1995237]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ ((stop_d_8_3 ++ stop_d_8_4) ++ (stop_d_8_5 ++ stop_d_8_6))) ++ ((stop_d_8_7 ++ (stop_d_8_8 ++ stop_d_8_9)) ++ ((stop_d_8_10 ++ stop_d_8_11) ++ (stop_d_8_12 ++ stop_d_8_13)))) ++ (((stop_d_8_14 ++ (stop_d_8_15 ++ stop_d_8_16)) ++ ((stop_d_8_17 ++ stop_d_8_18) ++ (stop_d_8_19 ++ stop_d_8_20))) ++ (((stop_d_8_21 ++ stop_d_8_22) ++ (stop_d_8_23 ++ stop_d_8_24)) ++ ((stop_d_8_25 ++ stop_d_8_26) ++ (stop_d_8_27 ++ stop_d_8_28))))) ++ ((((stop_d_8_29 ++ (stop_d_8_30 ++ stop_d_8_31)) ++ ((stop_d_8_32 ++ stop_d_8_33) ++ (stop_d_8_34 ++ stop_d_8_35))) ++ (((stop_d_8_36 ++ stop_d_8_37) ++ (stop_d_8_38 ++ stop_d_8_39)) ++ ((stop_d_8_40 ++ stop_d_8_41) ++ (stop_d_8_42 ++ stop_d_8_43)))) ++ (((stop_d_8_44 ++ (stop_d_8_45 ++ stop_d_8_46)) ++ ((stop_d_8_47 ++ stop_d_8_48) ++ (stop_d_8_49 ++ stop_d_8_50))) ++ (((stop_d_8_51 ++ stop_d_8_52) ++ (stop_d_8_53 ++ stop_d_8_54)) ++ ((stop_d_8_55 ++ stop_d_8_56) ++ (stop_d_8_57 ++ stop_d_8_58))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append (LevelN_append stop_l_8_3 stop_l_8_4) (LevelN_append stop_l_8_5 stop_l_8_6))) (LevelN_append (LevelN_append stop_l_8_7 (LevelN_append stop_l_8_8 stop_l_8_9)) (LevelN_append (LevelN_append stop_l_8_10 stop_l_8_11) (LevelN_append stop_l_8_12 stop_l_8_13)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_14 (LevelN_append stop_l_8_15 stop_l_8_16)) (LevelN_append (LevelN_append stop_l_8_17 stop_l_8_18) (LevelN_append stop_l_8_19 stop_l_8_20))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_21 stop_l_8_22) (LevelN_append stop_l_8_23 stop_l_8_24)) (LevelN_append (LevelN_append stop_l_8_25 stop_l_8_26) (LevelN_append stop_l_8_27 stop_l_8_28))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_29 (LevelN_append stop_l_8_30 stop_l_8_31)) (LevelN_append (LevelN_append stop_l_8_32 stop_l_8_33) (LevelN_append stop_l_8_34 stop_l_8_35))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_36 stop_l_8_37) (LevelN_append stop_l_8_38 stop_l_8_39)) (LevelN_append (LevelN_append stop_l_8_40 stop_l_8_41) (LevelN_append stop_l_8_42 stop_l_8_43)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_44 (LevelN_append stop_l_8_45 stop_l_8_46)) (LevelN_append (LevelN_append stop_l_8_47 stop_l_8_48) (LevelN_append stop_l_8_49 stop_l_8_50))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_51 stop_l_8_52) (LevelN_append stop_l_8_53 stop_l_8_54)) (LevelN_append (LevelN_append stop_l_8_55 stop_l_8_56) (LevelN_append stop_l_8_57 stop_l_8_58))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 302 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w4,w2,w8,w19,w103,w86],[w153,w4,w2,w8,w19,w103],[w3,w110,w4,w2,w8,w19,w103],[w3,w4,w2,w178,w8,w19,w103],[w82,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 302) (nx := stop_x_8) (decHints stop_P 379 [16133582246398918479,733510045029760402,8007078443743027051,16861054547360271803,13164954062148772575,10334387085372879341,11736133081701690872,15841114742516403641,4385360607329328716,15924062939753312219,14626706196124115679,16077528631872634651,1962212625405965185,16076477221236834207,9178014001167987890,17362444736055538635,9219144964149837644,18122468403827380059,9219144964149837808,13258403724308508923,18414982416444814703,9358418581798379307,3314001574589751213,1941774778219225067,2266650776463249887,13299656758568811956,17358448692727333365,2160480834493058856,18415746543617822665,11664087868009209691,2259151099604713971,3095871843356777972,17693504594500746229,2161624329238738241,3310904247861507339,3310602306721013534,2258543871224192846,4589763922301689332,17637569850450390616,17888212086727619101,17888212086727619101,15635127773678812976,5962552986082169615,11398043032587191007,2161360446196415679,17420450076780859387,17430391756295187485,11593742282450612013,13075475968991523045,16095634160938061405,16082633268254341313,16082621518029126593,14572701783045307841,16924296479194631332,2098108590936219473,4403951606318682591,12518371156926836415,17978344483786386011,17978344483716065549,1006975830082971917,16499359348787085289,9207607861356001663,16099557210011016697,15122991693079422929,14780246430919237113,2161395630602059343,2158045440478666749,16275795876690124574,16099838695986568692,16888848186853357537,18077976553789144562,240107037]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w118,w3,w4,w2,w8,w19,w103],[w3,w443,w4,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w11,w103],[w74,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 302) (nx := stop_x_8) (decHints stop_P 414 [17637872180172934047,2161603752164146361,16275971798718341116,17428665704386534910,2584854108996493217,17428779864150916594,12618516548195130871,14924363711446249951,17428911994903065055,18283963588581324223,6177239186198122425,17748609124041094735,5733353147925417913,2952408472506852854,10511214629933178767,16073397612486552317,3311274783633437186,17946686382797938512,207043507051790381,4464685909235740154,1107607191734640563,3310447951424446297,17946634705671806753,17946722418879844653,8342796229870055725,1967074436804036428,8133983276314519454,3310400060785765879,16682527024574687137,16797861121399422385,3310711834754809023,3737878967829585868,16077405567136751472,4467028632894569490,2191879118196434884,12736656593902481895,8124969548693745857,4391341636613249819,2512810732527766540,12735928894088131776,16130519431682530806,3311274783633438723,18073472787522572252,8868396297835451197,12821667543648956879,5921657515672743414,16112461246509568991,2512905435400173602,17428880177785613819,8556768608481787386,17749776113601893343,17965949101874312509,17880380915112912189,2087066307458163245,7729599691468903135,13772816262265435831,6558136058670726589,13890158696298787551,3665664512036749508,5936834282233215218,17321934208862859999,11831765055314017325,6481189239356875743,13814158253564048095,13957131066155054773,13956868210129158576,2006336873808206704,17483500531693829007,16091412016129895197,3310377585567725058,3737762557051658190,8661230729660528500,3312030219098469087,7196685331816701859,13166241822301937530,14284849999458516927,483973642732943031]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w168,w3,w4,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w103,w277],[w131,w3,w4,w2,w8,w19,w103],[w3,w4,w23,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 302) (nx := stop_x_8) (decHints stop_P 362 [16102405464944047047,17431136444354557746,3312993947686470701,9179426645485938675,11392940537514810142,2157472396291977703,207060296025628474,14780248702947503607,16102676401801737183,18063696410156906802,4818603603228836909,13202088941833841525,15780892762899902950,6574229939560405822,13969897891924401996,9236315504374726129,18438546038474330847,7738096749404740893,3376392533732695803,17889106359949345503,2223489571036555069,13046465594277420891,4464670240139100086,6565926790848207735,6619125949968475575,4349153820163128411,16094551929456889563,4464679508311915074,6599461984884185991,6618985076798387998,13506254995084476670,2158000336497668589,207130664724848444,2246716715045826041,13201140184478896607,17128791292792401846,17594998882382917104,13670324549055247327,13168454626827941309,1728737620666990013,4556543282264930623,1726225830618068169,18021146485406929909,17960100198257785491,9207320540186492695,16070301393872231921,8028214248522120321,17683979863077113086,18087264932532137773,9456989997375311149,17519811521217639391,4818766879883502381,17358296467174075894,17893609963871757613,15830987997693005660,3412555536036287199,17679634958159011259,17393710899423212845,16075948470354388525,18075265228373619810,18016999951910766125,4463792767573555890,8515733374947752505,2863]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w3,w4,w2,w8,w21,w19,w103],[w29,w3,w4,w2,w8,w19,w103],[w3,w4,w13,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w30,w103],[w14,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 302) (nx := stop_x_8) (decHints stop_P 452 [11665805153197619855,10325720152507925790,4897980446569087994,717640183124131455,3311586798557176293,18235883677285541254,17951254635589091885,18038484403732050989,16534225672640783661,6561284741069680112,14280346395537964469,11802330044129126687,18062974791709585166,11561549104465442349,14977581090718066446,17679671607570704378,14963204056744651431,12465576362467371002,16092816082747128975,15000913023901499139,18172832990445310687,4818715459368993837,5868999150853084671,6013114044617224927,4196777515324142058,6879017492344198650,14356478111211708861,1953188342157103540,17836275361916001131,16153837195671075389,17501515351110701791,7714233103882384189,1043162182765737758,1041941040543146975,6291936458115833819,2191879133306729191,16508877651881079271,6276640676770791857,17348345998821606716,2185283031321746423,17573572889581511391,17689350847340151869,18116810518376597293,8462797960440540155,8277464361536251733,3341288153202441726,6517517174435722938,13068054539384092343,13957993096408187325,16080152993627385331,3313226417175393154,17835062727521066840,16116556638638497644,13670308219128248962,12736669813611410879,13956868229725008065,17348348566660235696,6394912419393510196,4259841210368007669,8291935390545854943,16104365251637027551,1598204746202002754,8277425293456728799,5832079515604834164,18116710827573063159,461553232891]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w31,w3,w4,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w103,w551],[w143,w3,w4,w2,w8,w19,w103],[w3,w4,w2,w8,w19,w103,w250],[w115,w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 302) (nx := stop_x_8) (decHints stop_P 367 [17430967355018343367,12961111781305997357,9201944006524354045,8824584864361799454,6781254519087422238,1016523905065447914,3311012003236327903,8208406716257266241,16653932790166743838,4529335188149364145,2158715519070131141,18010703317959828970,13816963062850088477,6094178839358991798,6796375900101467950,18116625445535200763,16522649255909485563,13814071562843642786,5502075324501548477,16552860442139769947,13406753260097519088,18112199758526241701,13055473367521889883,10365979967161785173,5814674859249233328,16112736055699840501,13165731311767125185,16088597235926220735,13074758217712489826,1070538318305753942,11410818377375808363,6574229881582106039,2158824338877078348,16347909614627708892,6070283720793730549,6587459068048619191,16120122452463282990,15814028039898920562,13209310274163268382,13428444753039161014,14372373681598603493,3310399972960586867,16668077003423934377,4463321908993666544,2196038896303659948,17432798020740307931,1359965307942330199,13699383761591741944,15806261243644625887,17830559916980921055,15789182609313454653,15578958]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ (stop_d_9_3 ++ stop_d_9_4)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 (LevelN_append stop_l_9_3 stop_l_9_4)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 23 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w8,w19,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 23) (nx := stop_x_9) (decHints stop_P 62 [5493349467345931324,5493349467345931324,9213001390825098459,17938558423423510003,9207322945454472607,10365937239289752062,18270902606286018288,18126948407149711303,16098431274940315677,5474567212684277649,241656095824859]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18446532951012948920
def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [11]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 6) (p2 := 7) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130319__k13

theorem PEqualNP.Outside.V_meta_130319__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446532951012948920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446532951012948920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130319__k13.upper, PEqualNP.Outside.V_meta_130319__k13.lower⟩
