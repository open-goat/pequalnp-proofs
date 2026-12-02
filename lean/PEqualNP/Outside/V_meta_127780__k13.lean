import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127780__k13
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
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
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
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)
def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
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

def hintZipCore (palette : Array Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | c :: cs, extra => match palette[c]? with
    | some v => v :: hintZipCore palette cs extra
    | none => extra.headD 0 :: hintZipCore palette cs (extra.drop 1)
def hintZip (palette : List Nat) (count : Nat) (codes extra : List Nat) : List Nat :=
  hintZipCore palette.toArray (codes.take count) extra

def A : Nat := 0xaaaaaaaa
def B : Nat := 0x44440000cccc
def C : Nat := 0x50500000f0f0
def D : Nat := 0x55000000ff00
def E : Nat := 0xaaaa00000000
def F : Nat := 0xaaaa0000aaaa
def G : Nat := 0xaaaaaaaaaaaa
def H : Nat := 0xb0b000003030
def I : Nat := 0xcccc0000cccc
def J : Nat := 0xeaea0000c0c0
def K : Nat := 0xeeaa0000cc00
def L : Nat := 0xf0000000f000
def M : Nat := 0xf0f00000f0f0
def N : Nat := 0xf0f0f0f0f0f0
def O : Nat := 0xf4f40000fcfc
def P : Nat := 0xfaaa0000f000
def Q : Nat := 0xfafa0000f0f0
def R : Nat := 0xff000000ff00
def S : Nat := 0xa000a000a000a
def T : Nat := 0xaa00aa00aa00aa
def U : Nat := 0xaaaaaa00000000
def V : Nat := 0xcc00cc00cc00cc
def X : Nat := 0xee00ee00ee00ee
def Y : Nat := 0xf000f000f000f0
def Z : Nat := 0xf0f0f000f0f0f0
def AA : Nat := 0xfa00aa00f00000
def AB : Nat := 0xfa00fa00fa00fa
def AC : Nat := 0xfc00fc00fc00fc
def AD : Nat := 0xff000000ff0000
def AE : Nat := 0x50055000f00ff00
def AF : Nat := 0xa000a0000000000
def AG : Nat := 0xa00ff000000ff00
def AH : Nat := 0xa00ff000a00ff00
def AI : Nat := 0xa0a0a0a00000000
def AJ : Nat := 0xa0a0a0a0a0a0a0a
def AK : Nat := 0xa0a0a0a0a0aaaaa
def AL : Nat := 0xa0aaaaa00000000
def AM : Nat := 0xa0aaaaa0a0aaaaa
def AN : Nat := 0xaaa0aaa00000000
def AO : Nat := 0xc0c0c0c0c0c0c0c
def AP : Nat := 0xccc0ccc0ccc0ccc
def AQ : Nat := 0xe0aeeaa0c00cc00
def AR : Nat := 0xe0e0a0a0c0c0000
def AS : Nat := 0xe0e0e0e0e0e0e0e
def AT : Nat := 0xf000a000f000000
def AU : Nat := 0xf000f000f000f00
def AV : Nat := 0xf005f000f00ff00
def AW : Nat := 0xf00cf000f00cf00
def AX : Nat := 0xf00ff000f00ff00
def AY : Nat := 0xf00ff00ff00ff00
def AZ : Nat := 0xf080f080f080f08
def BA : Nat := 0xf0a0f0a0f0a0f0a
def BB : Nat := 0xf0c0f0c0f0c0f0c
def BC : Nat := 0xf0f00000f0f0000
def BD : Nat := 0xf0f0a000f0f0000
def BE : Nat := 0xf0f0a0a0f0f0000
def BF : Nat := 0xf0f5a5a0f0ff0f0
def BG : Nat := 0xf0ff0f00f0ff0f0
def BH : Nat := 0xfff00000fff0000
def BI : Nat := 0xfff0aaa0fff0000
def BJ : Nat := 0x2222222222222222
def BK : Nat := 0x2222aaaa00000000
def BL : Nat := 0x2222aaaa2222aaaa
def BM : Nat := 0x22aa22aa00000000
def BN : Nat := 0x2a2a2a2a00000000
def BO : Nat := 0x2a2a2a2a2a2a2a2a
def BP : Nat := 0x3030303030303030
def BQ : Nat := 0x3030f0f03030f0f0
def BR : Nat := 0x30f030f030f030f0
def BS : Nat := 0x3232323232323232
def BT : Nat := 0x3300330033003300
def BU : Nat := 0x330077003300ff00
def BV : Nat := 0x3300ff003300ff00
def BW : Nat := 0x3333222233330000
def BX : Nat := 0x33ff000033ff0000
def BY : Nat := 0x33ff22aa33ff0000
def BZ : Nat := 0x3f003f003f003f00
def CA : Nat := 0x3f3f00003f3f0000
def CB : Nat := 0x3f3f2a2a3f3f0000
def CC : Nat := 0x4040f0f0c0c0f0f0
def CD : Nat := 0x4444444444444444
def CE : Nat := 0x44444444cccccccc
def CF : Nat := 0x4444c4c4cccccccc
def CG : Nat := 0x4444cccccccccccc
def CH : Nat := 0x4444eeeecccccccc
def CI : Nat := 0x4444f4f4ccccfcfc
def CJ : Nat := 0x44cc44cccccccccc
def CK : Nat := 0x4c4c4c4c4c4c4c4c
def CL : Nat := 0x4c4c4c4ccccccccc
def CM : Nat := 0x4e4e4e4ecccccccc
def CN : Nat := 0x4f004f00cf00cf00
def CO : Nat := 0x4f4f4444cfcfcccc
def CP : Nat := 0x50005000f000f000
def CQ : Nat := 0x50500000f0f00000
def CR : Nat := 0x5050505050505050
def CS : Nat := 0x50505050f0f0f0f0
def CT : Nat := 0x5050f0f0f0f0f0f0
def CU : Nat := 0x50f050f0f0f0f0f0
def CV : Nat := 0x50f0f0f0f0f0f0f0
def CW : Nat := 0x5454545454545454
def CX : Nat := 0x55000000ff000000
def CY : Nat := 0x5500550055005500
def CZ : Nat := 0x55005500ff00ff00
def DA : Nat := 0x5500f5f0ff00fff0
def DB : Nat := 0x5500ff00ff00ff00
def DC : Nat := 0x5550555055505550
def DD : Nat := 0x55550000ffff0000
def DE : Nat := 0x55550404ffff0c0c
def DF : Nat := 0x55550500ffff0f00
def DG : Nat := 0x55554400ffffcc00
def DH : Nat := 0x55555050fffff0f0
def DI : Nat := 0x5555aaaaffff0000
def DJ : Nat := 0x55ff0000ffff0000
def DK : Nat := 0x55ff00aaffff0000
def DL : Nat := 0x5a5a0a0af0f00000
def DM : Nat := 0x5a5a5a5af0f0f0f0
def DN : Nat := 0x5f005f00ff00ff00
def DO : Nat := 0x5f00ff00ff00ff00
def DP : Nat := 0x5f550f00ffff0f00
def DQ : Nat := 0x5f5f0000ffff0000
def DR : Nat := 0x5f5f0a0affff0000
def DS : Nat := 0x5f5f4c00ffffcc00
def DT : Nat := 0x70707070f0f0f0f0
def DU : Nat := 0x77007700ff00ff00
def DV : Nat := 0x7777000077770000
def DW : Nat := 0x77770000ffff0000
def DX : Nat := 0x8888000088880000
def DY : Nat := 0x8888888800000000
def DZ : Nat := 0x8888888888888888
def EA : Nat := 0x8888f8f80000f0f0
def EB : Nat := 0x88aa88aa88aa88aa
def EC : Nat := 0x88cc88cc88cc88cc
def ED : Nat := 0xa000a00000000000
def EE : Nat := 0xa0a0000000000000
def EF : Nat := 0xa0a00000a0a00000
def EG : Nat := 0xa0a0a0a000000000
def EH : Nat := 0xa0a0a0a0a0a0a0a0
def EI : Nat := 0xa0a0aaaa00000000
def EJ : Nat := 0xa0a0f0a00000f000
def EK : Nat := 0xa0a0f0f00000f0f0
def EL : Nat := 0xa0a0ffa00000ff00
def EM : Nat := 0xa0aa00aa00000000
def EN : Nat := 0xa0aaa0aa00000000
def EO : Nat := 0xa0aaa0aaa0aaa0aa
def EP : Nat := 0xa0aaf0aa0000f000
def EQ : Nat := 0xa0f0a0f000f000f0
def ER : Nat := 0xa0f0a0f0a0f0a0f0
def ES : Nat := 0xa2a2a2a200000000
def ET : Nat := 0xa2a2a2a2a2a2a2a2
def EU : Nat := 0xa8a8a8a8a8a8a8a8
def EV : Nat := 0xaa00000000000000
def EW : Nat := 0xaa00aa0000000000
def EX : Nat := 0xaa00aa00aa00aa00
def EY : Nat := 0xaa00ee000000cc00
def EZ : Nat := 0xaa00fa000000f000
def FA : Nat := 0xaa00faf00000f0f0
def FB : Nat := 0xaa00ff000000ff00
def FC : Nat := 0xaa88aa88aa88aa88
def FD : Nat := 0xaaa0aaa0aaa0aaa0
def FE : Nat := 0xaaaa000000000000
def FF : Nat := 0xaaaa0000aaaa0000
def FG : Nat := 0xaaaa0000aaaaaaaa
def FH : Nat := 0xaaaa00aa00000000
def FI : Nat := 0xaaaa0a0a00000000
def FJ : Nat := 0xaaaa0a0aaaaa0a0a
def FK : Nat := 0xaaaa222200000000
def FL : Nat := 0xaaaa2222aaaa2222
def FM : Nat := 0xaaaa880000000000
def FN : Nat := 0xaaaaa0a000000000
def FO : Nat := 0xaaaaaaaa00000000
def FP : Nat := 0xaaaaaaaaaaaa0000
def FQ : Nat := 0xaaaaaaaaaaaaaaaa
def FR : Nat := 0xaaaaeeee0000cccc
def FS : Nat := 0xaaaafaaa0000f000
def FT : Nat := 0xaaaafafa0000f0f0
def FU : Nat := 0xaaaaffaa0000ff00
def FV : Nat := 0xaaeeaaeeaaeeaaee
def FW : Nat := 0xaaff000000ff0000
def FX : Nat := 0xaeaeaeae0c0c0c0c
def FY : Nat := 0xaf00af000f000f00
def FZ : Nat := 0xaf00ff000f00ff00
def GA : Nat := 0xafaaafaa0f000f00
def GB : Nat := 0xafaaffaa0f00ff00
def GC : Nat := 0xafaf00000f0f0000
def GD : Nat := 0xafafaaaa0f0f0000
def GE : Nat := 0xafffaaaa0fff0000
def GF : Nat := 0xb0b0000030300000
def GG : Nat := 0xb0b0b0b030303030
def GH : Nat := 0xb0b0b0b0b0b0b0b0
def GI : Nat := 0xbb00bb0033003300
def GJ : Nat := 0xbbbb000033330000
def GK : Nat := 0xbbffaaaa33ff0000
def GM : Nat := 0xbfbfaaaa3f3f0000
def GN : Nat := 0xc0c0c0c0c0c0c0c0
def GO : Nat := 0xc0c0c4c4c0c0cccc
def GP : Nat := 0xc0c0ccccc0c0cccc
def GQ : Nat := 0xc0c0eaeac0c0c0c0
def GR : Nat := 0xc4c44444cccccccc
def GS : Nat := 0xc4c4c4c4cccccccc
def GT : Nat := 0xc8c8c8c8c8c8c8c8
def GU : Nat := 0xcc00cc00cc00cc00
def GV : Nat := 0xcc00eeaacc00cc00
def GW : Nat := 0xcc00fcf0cc00fcf0
def GX : Nat := 0xcccc0000cccc0000
def GY : Nat := 0xcccc4444cccccccc
def GZ : Nat := 0xcccc8888cccc0000
def HA : Nat := 0xcccccccccccccccc
def HB : Nat := 0xcfcfcececfcfcccc
def HC : Nat := 0xdcdcdcdcdcdcdcdc
def HD : Nat := 0xdd55cc00ffffcc00
def HE : Nat := 0xe0a0e0a0c000c000
def HF : Nat := 0xe0aae0aac000c000
def HG : Nat := 0xe0e0a0a0c0c00000
def HH : Nat := 0xe0e0e0e0e0e0e0e0
def HI : Nat := 0xe0e0e4e4c0c0cccc
def HJ : Nat := 0xe0e0eeeec0c0cccc
def HK : Nat := 0xe4e4e4e4cccccccc
def HL : Nat := 0xeaeaeaeac0c0c0c0
def HM : Nat := 0xeaeaeaeaeaeaeaea
def HN : Nat := 0xeaeaeeeec0c0cccc
def HO : Nat := 0xeca0eca0cc00cc00
def HP : Nat := 0xececececcccccccc
def HQ : Nat := 0xecececececececec
def HR : Nat := 0xeeaa0000cc000000
def HS : Nat := 0xeeaa0e0acc000c00
def HT : Nat := 0xeeaacc00cc00cc00
def HU : Nat := 0xeeaaeeaacc00cc00
def HV : Nat := 0xeecceecccccccccc
def HW : Nat := 0xeee0eea0ccc0cc00
def HX : Nat := 0xeeee4444cccccccc
def HY : Nat := 0xeeeeaaaacccc0000
def HZ : Nat := 0xeeeecccccccccccc
def IA : Nat := 0xeeeeeeeecccccccc
def IB : Nat := 0xeeeeeeeeeeeeeeee
def IC : Nat := 0xf0000000f0000000
def ID : Nat := 0xf000f000f000f000
def IE : Nat := 0xf000f500f000ff00
def IF : Nat := 0xf000ff00f000ff00
def IG : Nat := 0xf0f00000f0f00000
def IH : Nat := 0xf0f00000f0f0f0f0
def II : Nat := 0xf0f00000ffff0000
def IJ : Nat := 0xf0f000f0f0f000f0
def IK : Nat := 0xf0f03030f0f03030
def IL : Nat := 0xf0f04040f0f0c0c0
def IM : Nat := 0xf0f04444f0f0cccc
def IN : Nat := 0xf0f05050f0f0f0f0
def IO : Nat := 0xf0f05500f0f0ff00
def IP : Nat := 0xf0f08080f0f00000
def IQ : Nat := 0xf0f0a000f0f00000
def IR : Nat := 0xf0f0a0a0f0f00000
def IS : Nat := 0xf0f0a0f0f0f000f0
def IT : Nat := 0xf0f0aaaaf0f00000
def IU : Nat := 0xf0f0b0b0f0f03030
def IV : Nat := 0xf0f0c000f0f0c000
def IW : Nat := 0xf0f0f0f0f0f0f0f0
def IX : Nat := 0xf0f0f4f4f0f0fcfc
def IY : Nat := 0xf0f0f5a0f0f0ff00
def IZ : Nat := 0xf0f0f5f0f0f0fff0
def JA : Nat := 0xf0faa0aaf0f00000
def JB : Nat := 0xf0faf0faf0faf0fa
def JC : Nat := 0xf0fcf0fcf0fcf0fc
def JD : Nat := 0xf0ff0000f0ff0000
def JE : Nat := 0xf0ffa0aaf0ff0000
def JF : Nat := 0xf2f2f2f2f2f2f2f2
def JG : Nat := 0xf300f300f300f300
def JH : Nat := 0xf3f0f3f0f3f0f3f0
def JI : Nat := 0xf3f30000f3f30000
def JJ : Nat := 0xf4f40000fcfc0000
def JK : Nat := 0xf4f44444fcfccccc
def JL : Nat := 0xf4f4f4f4f4f4f4f4
def JM : Nat := 0xf4f4f4f4fcfcfcfc
def JN : Nat := 0xf500f500ff00ff00
def JO : Nat := 0xf5f05500fff0ff00
def JP : Nat := 0xf5f0f5f0f5f0f5f0
def JQ : Nat := 0xf5f50000ffff0000
def JR : Nat := 0xf8f88888f0f00000
def JS : Nat := 0xf8f8f8f8f8f8f8f8
def JT : Nat := 0xfa00aa00f0000000
def JU : Nat := 0xfa00fa00f000f000
def JV : Nat := 0xfa00fa00fa00fa00
def JW : Nat := 0xfaaaaaaaf0000000
def JX : Nat := 0xfaaafaaaf000f000
def JY : Nat := 0xfaaafaaafaaafaaa
def JZ : Nat := 0xfaf0aa00f0f00000
def KA : Nat := 0xfaf0aaa0f0f00000
def KB : Nat := 0xfaf0faf0faf0faf0
def KC : Nat := 0xfafa0000f0f00000
def KD : Nat := 0xfafa0a0af0f00000
def KE : Nat := 0xfafaaaaaf0f00000
def KF : Nat := 0xfafafafaf0f0f0f0
def KG : Nat := 0xfafafafafafafafa
def KH : Nat := 0xfaffaaaaf0ff0000
def KI : Nat := 0xfbfbaaaaf3f30000
def KJ : Nat := 0xfc00fc00fc00fc00
def KK : Nat := 0xfcccfcccfcccfccc
def KL : Nat := 0xfcf0cc00fcf0cc00
def KM : Nat := 0xfcf0fcf0fcf0fcf0
def KN : Nat := 0xfcfcfcfcfcfcfcfc
def KO : Nat := 0xff000000ff000000
def KP : Nat := 0xff000f00ff000f00
def KQ : Nat := 0xff003300ff003300
def KR : Nat := 0xff005500ff00ff00
def KS : Nat := 0xff00aa00ff000000
def KT : Nat := 0xff00af00ff000f00
def KU : Nat := 0xff00bb00ff003300
def KV : Nat := 0xff00f000ff00f000
def KW : Nat := 0xff00fa00ff00f000
def KX : Nat := 0xff00ff00ff00ff00
def KY : Nat := 0xff0aff0aff0aff0a
def KZ : Nat := 0xff0cff0cff0cff0c
def LA : Nat := 0xff0eff0eff0eff0e
def LB : Nat := 0xff22ff22ff22ff22
def LC : Nat := 0xff44ff44ff44ff44
def LD : Nat := 0xff50ff50ff50ff50
def LE : Nat := 0xff55aa00ffff0000
def LF : Nat := 0xff55ff00ffffff00
def LG : Nat := 0xff88ff88ff88ff88
def LH : Nat := 0xffa0ffa0ff00ff00
def LI : Nat := 0xffaaaaaaff000000
def LJ : Nat := 0xffaaafaaff000f00
def LK : Nat := 0xffaaffaaffaaffaa
def LL : Nat := 0xffc0ffc0ffc0ffc0
def LM : Nat := 0xffccffccffccffcc
def LN : Nat := 0xfff00f00fff00f00
def LO : Nat := 0xfff0ff00fff0ff00
def LP : Nat := 0xfff0ffa0fff0ff00
def LQ : Nat := 0xfff0fff0fff0fff0
def LR : Nat := 0xfff5ff00ffffff00
def LS : Nat := 0xffff0000ffff0000
def LT : Nat := 0xffff0a00ffff0000
def LU : Nat := 0xffff0a0affff0000
def LV : Nat := 0xffff0a0affff0a0a
def LW : Nat := 0xffff0c0cffff0c0c
def LX : Nat := 0xffff0f00ffff0f00
def LY : Nat := 0xffff4444ffffcccc
def LZ : Nat := 0xffff5050fffff0f0
def MA : Nat := 0xffff5500ffffff00
def MB : Nat := 0xffff5f00ffffff00
def MC : Nat := 0xffff8888ffff0000
def MD : Nat := 0xffffa0a0ffff0000
def ME : Nat := 0xffffaa00ffff0000
def MF : Nat := 0xffffaaaaffff0000
def MG : Nat := 0xffffaf00ffff0f00
def MH : Nat := 0xffffafaaffff0f00
def MI : Nat := 0xffffc0c0ffffc0c0
def MJ : Nat := 0xffffcc00ffffcc00
def MK : Nat := 0xffffeaeaffffc0c0
def ML : Nat := 0xffffeeaaffffcc00
def MM : Nat := 0xfffff000fffff000
def MN : Nat := 0xfffff0f0fffff0f0
def MO : Nat := 0xfffffafafffff0f0
def MP : Nat := 0xffffffff00000000
def n0_T : Nat := 0x6e6e6e6e6e6e6e6e
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4,8,32,64]
def n0_QM : List Nat := [1,16,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 7 5 3 8 0x1249 0x7fff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[ET,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 1 = n0_d1.length := by decide +kernel
def n0_d2 := [[EH,FQ,HA],[AJ,FQ,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 1) (nx := n0_x1) (hintWords 2 512 [1]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 2 = n0_d2.length := by decide +kernel
def n0_d3 := [[FQ,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 2) (nx := n0_x2) (hintWords 4 256 [0xe4]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0x2e2e2e2e2e2e2e2e
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4,8,32]
def n1_QM : List Nat := [1,16,64,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 15 4 4 16 0x1111 0xffff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d2 := [[FQ,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 1) rfl rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 1 = n1_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 3 :=
  lowSearch n1_B n1_l2 (by decide +kernel)
def n2_T : Nat := 0x2c2c2c2c2c2c2c2c
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [4,8,32]
def n2_QM : List Nat := [1,2,16,64,0x80]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 31 3 5 32 0x421 0x7fff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := []
def n2_d1 := [[HA,HH],[HC,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l1 : LevelN true n2_T 1 n2_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 0) rfl rfl (by decide +kernel)
def n2_x1 := toC16 n2_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len1 : 2 = n2_d1.length := by decide +kernel
def n2_d2 := [[HA,IB,IW],[BJ,HA,IW],[EH,HA,IW],[CR,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 2) (nx := n2_x1) (hintWords 2 512 [2]) n2_cfg n2_l1 n2_len1 rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 4 = n2_d2.length := by decide +kernel
def n2_d3 := [[FQ,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3 : LevelN true n2_T 3 n2_d3 :=
  levelStep_fast (nl := 4) (nx := n2_x2) (hintWords 4 256 [0xe4]) n2_cfg n2_l2 n2_len2 rfl (by decide +kernel)
def n2_x3 := toC16 n2_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len3 : 1 = n2_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 :=
  lowSearch n2_B n2_l3 (by decide +kernel)
def n3_T : Nat := 0x2cec2cec2cec2cec
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n3_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s1 : SliceProp true n3_R n3_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n3_B n1_B n1_L (by decide +kernel)
def n3_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n3_s0
  · exact n3_s1
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n3_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [1,0,2,3]
def n3_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x5e50]) n3_cfg (LevelN_nil true n3_T 3) rfl rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 1 = n3_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 5 :=
  lowSearch n3_B n3_l4 (by decide +kernel)
def n4_T : Nat := 0xacacacacacacacac
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [4,8,32,0x80]
def n4_QM : List Nat := [1,2,16,64]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := []
def n4_d2 := [[FQ,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 1 = n4_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 :=
  lowSearch n4_B n4_l2 (by decide +kernel)
def n5_T : Nat := 0x1bf01bf01bf01bf0
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0x5555,3,[2,3,1],false) :=
  mkSlice (w := 0) n5_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s1 : SliceProp true n5_R n5_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n5_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s2 : SliceProp true n5_R n5_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n5_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s3 : SliceProp true n5_R n5_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n5_B n4_B n4_L (by decide +kernel)
def n5_Z : List SliceD := [(0x5555,3,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[2,1,0],true)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n5_s0
  · exact n5_s1
  · exact n5_s2
  · exact n5_s3
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(2,[(1,0,1)]),(1,[(2,0,2)]),(2,[(3,0,2),(1,1,3)]),(1,[(2,1,2),(2,0,3)]),(2,[(3,0,2)]),(1,[(2,1,2)])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x1000]
def n5_QM : List Nat := [1,2,4,8,0x400,0x2000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [0,2,1,3,6,7,8,9,4,5]
def n5_d3 := [[FQ,HA,JP,KX],[ER,FQ,HA,KX],[CY,HA,JP,KX],[CY,ER,HA,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3 : LevelN true n5_T 3 n5_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xfbe]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_x3 := toC16 n5_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len3 : 4 = n5_d3.length := by decide +kernel
def n5_d4 := [[FQ,HA,IW,KG,KX],[CR,FQ,HA,IW,KX],[EX,HA,IW,KX],[CY,FQ,HA,IW,KX],[CY,HA,IW,KX],[FQ,HA,ID,IW,KX],[AU,FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 4) (nx := n5_x3) (hintWords 16 128 [0x1100dc89098ba3211100054]) n5_cfg n5_l3 n5_len3 rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 7 = n5_d4.length := by decide +kernel
def n5_d5 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l5 : LevelN true n5_T 5 n5_d5 :=
  levelStep_fast (nl := 7) (nx := n5_x4) (hintWords 32 102 [0x2010bc62084421084273401601605004200c40]) n5_cfg n5_l4 n5_len4 rfl (by decide +kernel)
def n5_x5 := toC16 n5_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len5 : 1 = n5_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 6 :=
  lowSearch n5_B n5_l5 (by decide +kernel)
def n6_T : Nat := 0x3e3e3e3e3e3e3e3e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,16,32]
def n6_QM : List Nat := [1,64,0x80]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 7 5 3 8 0x1249 0x7fff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := []
def n6_d1 := [[HA,JF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1 : LevelN true n6_T 1 n6_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 1 = n6_d1.length := by decide +kernel
def n6_d2 := [[HA,IB,IW],[AJ,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2 : LevelN true n6_T 2 n6_d2 :=
  levelStep_fast (nl := 1) (nx := n6_x1) (hintWords 2 512 [1]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 2 = n6_d2.length := by decide +kernel
def n6_d3 := [[FQ,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3 : LevelN true n6_T 3 n6_d3 :=
  levelStep_fast (nl := 2) (nx := n6_x2) (hintWords 4 256 [0x6c]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)
def n7_T : Nat := 0xbcbcbcbcbcbcbcbc
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,16,32,0x80]
def n7_QM : List Nat := [1,2,64]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 7 5 3 8 0x1249 0x7fff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := []
def n7_d1 := [[CK,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l1 : LevelN true n7_T 1 n7_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n7_cfg (LevelN_nil true n7_T 0) rfl rfl (by decide +kernel)
def n7_x1 := toC16 n7_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len1 : 1 = n7_d1.length := by decide +kernel
def n7_d2 := [[DZ,HA,IW],[CD,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2 : LevelN true n7_T 2 n7_d2 :=
  levelStep_fast (nl := 1) (nx := n7_x1) (hintWords 2 512 [1]) n7_cfg n7_l1 n7_len1 rfl (by decide +kernel)
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 2 = n7_d2.length := by decide +kernel
def n7_d3 := [[FQ,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 2) (nx := n7_x2) (hintWords 4 256 [0xe4]) n7_cfg n7_l2 n7_len2 rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)
def n8_T : Nat := 0x7e607e607e607e6
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0x5555,3,[1,3,2],false) :=
  mkSlice (w := 0) n8_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s1 : SliceProp true n8_R n8_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n8_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s2 : SliceProp true n8_R n8_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n8_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s3 : SliceProp true n8_R n8_T (0xcccc,3,[3,0,2],true) :=
  mkSlice (w := 2) n8_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s4 : SliceProp true n8_R n8_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n8_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s5 : SliceProp true n8_R n8_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n8_B n7_B n7_L (by decide +kernel)
def n8_Z : List SliceD := [(0x5555,3,[1,3,2],false),(0xaaaa,3,[3,1,2],true),(0x3333,3,[0,3,2],false),(0xcccc,3,[3,0,2],true),(0xf0f,4,[3,0,1],false),(0xff,4,[2,0,1],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n8_s0
  · exact n8_s1
  · exact n8_s2
  · exact n8_s3
  · exact n8_s4
  · exact n8_s5
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(4,[(1,0,1)]),(5,[(3,0,1)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[],[0]],[1,2,5,6,7,8,9,10],[0,3,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,32,64,0x80,0x100,0x200,0x400]
def n8_QM : List Nat := [1,8,16,0x800,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 8 8 255 8 8 256 0x101010101010101 0xffffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [0,1,4,5,2,3,6,7]
def n8_d3 := [[IB,IW,JS,KX],[AZ,FQ,HA,KX],[X,DZ,IW,KX],[FQ,HA,IW,LA],[BA,FQ,HA,KY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3 : LevelN true n8_T 3 n8_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 5 = n8_d3.length := by decide +kernel
def n8_d4 := [[FQ,HA,IW,JS,KX],[FQ,HA,IW,KX,LG],[DZ,IB,IW,KX],[DZ,FQ,IW,KX,LM],[AJ,HA,IB,IW,KX],[AS,FQ,HA,IW,KX],[X,FQ,HA,IW,KX],[FQ,HA,IW,JF,KX],[FQ,HA,IW,KX,LB],[BJ,HA,IW,KG,KX],[T,CD,HA,IW,KX],[T,HA,IW,KG,KX],[AB,FQ,HA,IW,KX],[FQ,HA,IW,KX,KY],[FQ,HA,IW,KY],[AJ,HA,IW,KX,LK],[BA,FQ,HA,IW,KX],[BA,FQ,HA,KX],[FQ,HA,IW,JB,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4 : LevelN true n8_T 4 n8_d4 :=
  levelStep_fast (nl := 5) (nx := n8_x3) (hintWords 16 128 [0x6c60465c616a5b01a10810948]) n8_cfg n8_l3 n8_len3 rfl (by decide +kernel)
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 19 = n8_d4.length := by decide +kernel
def n8_d5 := [[DZ,FQ,HA,IW,KX],[FQ,HA,IB,IW,KX],[BJ,FQ,HA,IW,KX],[FQ,HA,IW,KG,KX],[AJ,FQ,HA,IW,KX],[FQ,HA,IW,KX,LK],[T,FQ,HA,IW,KX],[FQ,HA,IW,KX,LQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l5 : LevelN true n8_T 5 n8_d5 :=
  levelStep_fast (nl := 19) (nx := n8_x4) (hintWords 64 85 [0x540450000c10424c10410401004419430110800001404001003c004000004e04504d0447c30003010410402820022c078000a080140240100200040000,0x41051051041030830810010050000004d200100401a0020030000000190580411011061830410810410050170417871005c4000000305140016540001002003]) n8_cfg n8_l4 n8_len4 rfl (by decide +kernel)
def n8_x5 := toC16 n8_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len5 : 8 = n8_d5.length := by decide +kernel
def n8_d6 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l6 : LevelN true n8_T 6 n8_d6 :=
  levelStep_fast (nl := 8) (nx := n8_x5) (hintWords 32 102 [0x291e42daa5252642b9a52316492928]) n8_cfg n8_l5 n8_len5 rfl (by decide +kernel)
def n8_x6 := toC16 n8_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len6 : 1 = n8_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 7 :=
  lowSearch n8_B n8_l6 (by decide +kernel)
def n9_T : Nat := 0x1a1a1a1a1a1a1a1a
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,8,16]
def n9_QM : List Nat := [1,4,32,64,0x80]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 31 3 5 32 0x421 0x7fff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := []
def n9_d1 := [[FQ,GH],[HM,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l1 : LevelN true n9_T 1 n9_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n9_cfg (LevelN_nil true n9_T 0) rfl rfl (by decide +kernel)
def n9_x1 := toC16 n9_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len1 : 2 = n9_d1.length := by decide +kernel
def n9_d2 := [[FQ,IB,IW],[CD,FQ,IW],[FQ,GN,IW],[BP,FQ,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2 : LevelN true n9_T 2 n9_d2 :=
  levelStep_fast (nl := 2) (nx := n9_x1) (hintWords 2 512 [2]) n9_cfg n9_l1 n9_len1 rfl (by decide +kernel)
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 4 = n9_d2.length := by decide +kernel
def n9_d3 := [[FQ,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3 : LevelN true n9_T 3 n9_d3 :=
  levelStep_fast (nl := 4) (nx := n9_x2) (hintWords 4 256 [0xe4]) n9_cfg n9_l2 n9_len2 rfl (by decide +kernel)
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)
def n10_T : Nat := 0x1afa1afa1afa1afa
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n10_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s1 : SliceProp true n10_R n10_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n10_B n1_B n1_L (by decide +kernel)
def n10_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n10_s0
  · exact n10_s1
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n10_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := [0,1,2,3]
def n10_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4 : LevelN true n10_T 4 n10_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe114]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_x4 := toC16 n10_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len4 : 1 = n10_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 :=
  lowSearch n10_B n10_l4 (by decide +kernel)
def n11_T : Nat := 0x1e1e1e1e1e1e1e1e
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,4,8,16]
def n11_QM : List Nat := [1,32,64,0x80]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 15 4 4 16 0x1111 0xffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := []
def n11_d1 := [[IB,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l1 : LevelN true n11_T 1 n11_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n11_cfg (LevelN_nil true n11_T 0) rfl rfl (by decide +kernel)
def n11_x1 := toC16 n11_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len1 : 1 = n11_d1.length := by decide +kernel
def n11_d2 := [[FQ,IB,IW],[IB,IW],[BJ,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2 : LevelN true n11_T 2 n11_d2 :=
  levelStep_fast (nl := 1) (nx := n11_x1) (hintWords 2 512 [0]) n11_cfg n11_l1 n11_len1 rfl (by decide +kernel)
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 3 = n11_d2.length := by decide +kernel
def n11_d3 := [[FQ,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3 : LevelN true n11_T 3 n11_d3 :=
  levelStep_fast (nl := 3) (nx := n11_x2) (hintWords 8 170 [0x5458]) n11_cfg n11_l2 n11_len2 rfl (by decide +kernel)
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 :=
  lowSearch n11_B n11_l3 (by decide +kernel)
def n12_T : Nat := 0x7ac07ac07ac07ac
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n12_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s1 : SliceProp true n12_R n12_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n12_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s2 : SliceProp true n12_R n12_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n12_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s3 : SliceProp true n12_R n12_T (0xf0f,4,[1,3,0],false) :=
  mkSlice (w := 0) n12_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s4 : SliceProp true n12_R n12_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n12_B n4_B n4_L (by decide +kernel)
def n12_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,3,[3,2,0],true),(0xf0f,4,[1,3,0],false),(0xff,3,[0,1,2],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n12_s0
  · exact n12_s1
  · exact n12_s2
  · exact n12_s3
  · exact n12_s4
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(4,[]),(1,[]),(3,[(0,1,2)]),(1,[(2,0,1)]),(0,[(1,0,1)]),(3,[(0,0,2)]),(1,[(0,0,2)]),(3,[(2,0,2)]),(0,[(2,0,1)]),(3,[(2,1,2)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [4,8,32,0x80,0x100,0x200,0x400]
def n12_QM : List Nat := [1,2,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 13 13 511 7 9 512 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := [0,1,3,2,4,7,5,8,11,6,9,10,12]
def n12_d3 := [[FQ,KB,KN,KX],[FQ,JB,KN,KX],[EU,JS,KN,KX],[AC,EU,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3 : LevelN true n12_T 3 n12_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [7]) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 4 = n12_d3.length := by decide +kernel
def n12_d4 := [[FQ,HA,IW,JF,KX],[FQ,HA,IW,KX,LB],[FQ,HA,IW,KX,KY],[S,FQ,HA,IW,KX],[T,AJ,HA,IW,KX],[FQ,HA,IW,KB,KX],[EX,FQ,IW,KN,KX],[AO,EX,FQ,IW,KX],[EX,FQ,HA,IW,LM],[EX,FQ,HA,IW,LQ],[FQ,HA,IW,JB,KX],[T,FQ,IW,KN,KX],[T,AO,FQ,IW,KX],[T,FQ,HA,IW,LM],[T,BT,FQ,HA,IW],[T,FQ,HA,IW,LQ],[T,AU,FQ,HA,IW],[EU,FQ,HA,IW,KX],[EU,HA,IW,KX],[AC,FQ,HA,IW,KX],[EU,FQ,IW,KN,KX],[EU,IW,KN,KX],[CW,IW,KN,KX],[FQ,IW,KJ,KN,KX],[AC,FQ,IW,KN,KX],[FC,FQ,HA,IW,KX],[BB,FQ,HA,IW,KX],[EB,FQ,HA,IW,KX],[EB,HA,IW,KX],[FQ,HA,IW,JH,KX],[FD,FQ,HA,IW,KX],[FD,HA,IW,KX,LQ],[FD,HA,IW,KX],[DC,HA,IW,KX,LQ],[EO,FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4 : LevelN true n12_T 4 n12_d4 :=
  levelStep_fast (nl := 4) (nx := n12_x3) (hintWords 32 102 [0xa52b020180c000600028e701cea8000801d0f3a0e138120401093810738022308e1738450b5a519420]) n12_cfg n12_l3 n12_len3 rfl (by decide +kernel)
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 35 = n12_d4.length := by decide +kernel
def n12_d5 := [[BJ,FQ,HA,IW,KX],[AJ,FQ,HA,IW,KX],[EX,FQ,HA,IW,KX],[T,FQ,HA,IW,KX],[FQ,HA,IW,KN,KX],[FQ,IW,KN,KX],[AO,FQ,IW,KX],[FQ,HA,IW,KX,LM],[BT,FQ,HA,IW,KX],[FQ,HA,IW,KX,LQ],[AU,FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l5 : LevelN true n12_T 5 n12_d5 :=
  levelStep_fast (nl := 35) (nx := n12_x4) (hintZip n12_h 262 (hintWords 16 128 [0x1115110d020104040004101030300d0d155004dddddd2332d339331dd14004222d2ddd2223662212d240023211d311312dd2134004114040030020d010d00030,0xd222124002d232112221210404113d3d3ddddd200040d22010d000dd00330004d00100002040300ddd0411118d8d1111444414148840d0d11114115d5dd500dd,0x212211]) (hintWords 64 85 [0x76fb90b6cadc59baa9a2799a5595259184e38a181f79d71b69961141759551349140f38d])) n12_cfg n12_l4 n12_len4 rfl (by decide +kernel)
def n12_x5 := toC16 n12_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len5 : 11 = n12_d5.length := by decide +kernel
def n12_d6 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l6 : LevelN true n12_T 6 n12_d6 :=
  levelStep_fast (nl := 11) (nx := n12_x5) (hintWords 32 102 [0x2e1b06a4a103324a211404f0b84113444]) n12_cfg n12_l5 n12_len5 rfl (by decide +kernel)
def n12_x6 := toC16 n12_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len6 : 1 = n12_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 7 :=
  lowSearch n12_B n12_l6 (by decide +kernel)
def n13_T : Nat := 0xefa0efa0efa0efa
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n13_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s1 : SliceProp true n13_R n13_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n13_B n6_B n6_L (by decide +kernel)
def n13_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n13_s0
  · exact n13_s1
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n13_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := [0,1,2,3]
def n13_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4 : LevelN true n13_T 4 n13_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x14e4]) n13_cfg (LevelN_nil true n13_T 3) rfl rfl (by decide +kernel)
def n13_x4 := toC16 n13_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len4 : 1 = n13_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 5 :=
  lowSearch n13_B n13_l4 (by decide +kernel)
def n14_T : Nat := 0x3ec03ec03ec03ec
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n14_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n14_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s2 : SliceProp true n14_R n14_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n14_B n2_B n2_L (by decide +kernel)
def n14_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n14_s0
  · exact n14_s1
  · exact n14_s2
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n14_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := [0,2,1,4,3,5]
def n14_d3 := [[FQ,IW,KK,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
def n14_d4 := [[FQ,HA,ID,IW,KX],[FQ,HA,IW,KX,LQ],[Y,FQ,HA,IW,KX],[AU,FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4 : LevelN true n14_T 4 n14_d4 :=
  levelStep_fast (nl := 1) (nx := n14_x3) (hintWords 8 170 [0xa09042cc1]) n14_cfg n14_l3 n14_len3 rfl (by decide +kernel)
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 4 = n14_d4.length := by decide +kernel
def n14_d5 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5 : LevelN true n14_T 5 n14_d5 :=
  levelStep_fast (nl := 4) (nx := n14_x4) (hintWords 16 128 [0x98762222222222000100100000000100]) n14_cfg n14_l4 n14_len4 rfl (by decide +kernel)
def n14_x5 := toC16 n14_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len5 : 1 = n14_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 6 :=
  lowSearch n14_B n14_l5 (by decide +kernel)
def n15_T : Nat := 0xacf0acf0acf0acf0
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n15_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n15_B n4_B n4_L (by decide +kernel)
def n15_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n15_s0
  · exact n15_s1
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(3,0,1)]),(1,[]),(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n15_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [2,3,0,1]
def n15_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4 : LevelN true n15_T 4 n15_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xafa4]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 1 = n15_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 :=
  lowSearch n15_B n15_l4 (by decide +kernel)
def n16_T : Nat := 0xeac8eac8eac8eac8
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n16_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := []
def n16_d3 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3 : LevelN true n16_T 3 n16_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)
def n17_T : Nat := 0x2aea2aea2aea2aea
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n17_B n1_B n1_L (by decide +kernel)
def n17_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000]
def n17_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [0]
def n17_d3 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3 : LevelN true n17_T 3 n17_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)
def n18_T : Nat := 0x6a6a6a6a6a6a6a6a
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,32,64]
def n18_QM : List Nat := [1,4,16,0x80]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 15 4 4 16 0x1111 0xffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := []
def n18_d1 := [[FQ,GN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l1 : LevelN true n18_T 1 n18_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n18_cfg (LevelN_nil true n18_T 0) rfl rfl (by decide +kernel)
def n18_x1 := toC16 n18_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len1 : 1 = n18_d1.length := by decide +kernel
def n18_d2 := [[FQ,GN,HA],[FQ,GN],[AO,FQ,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2 : LevelN true n18_T 2 n18_d2 :=
  levelStep_fast (nl := 1) (nx := n18_x1) (hintWords 2 512 [0]) n18_cfg n18_l1 n18_len1 rfl (by decide +kernel)
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 3 = n18_d2.length := by decide +kernel
def n18_d3 := [[FQ,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3 : LevelN true n18_T 3 n18_d3 :=
  levelStep_fast (nl := 3) (nx := n18_x2) (hintWords 8 170 [0x5458]) n18_cfg n18_l2 n18_len2 rfl (by decide +kernel)
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)
def n19_T : Nat := 0x6aea6aea6aea6aea
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n19_B n0_B n0_L (by decide +kernel)
def n19_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n19_s0
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def n19_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x8000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0,1,2,3,4]
def n19_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4 : LevelN true n19_T 4 n19_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 1 = n19_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 :=
  lowSearch n19_B n19_l4 (by decide +kernel)
def n20_T : Nat := 0x2ccc2ccc2ccc2ccc
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n20_B n2_B n2_L (by decide +kernel)
def n20_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[2,3,6,7,10,11,13],[0,1,4,5,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000]
def n20_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [0,1,2,3,4]
def n20_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4 : LevelN true n20_T 4 n20_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23011]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 1 = n20_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 :=
  lowSearch n20_B n20_l4 (by decide +kernel)
def n21_T : Nat := 0x1bf0f0f01bf0f0f0
def n21_R : List Nat := [0,1,2,3,4]
def n21_E : List (Nat × Nat × Nat) := [(0,26,27),(1,24,26),(2,0,4),(3,16,24),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x55555555,4,[2,3,4,1],false) :=
  mkSlice (w := 0) n21_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0x33333333,5,[2,3,4,0],false) :=
  mkSlice (w := 0) n21_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s2 : SliceProp true n21_R n21_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n21_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s3 : SliceProp true n21_R n21_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n21_B n5_B n5_L (by decide +kernel)
def n21_Z : List SliceD := [(0x55555555,4,[2,3,4,1],false),(0x33333333,5,[2,3,4,0],false),(0xcccccccc,5,[0,2,3,4],false),(0xff00ff00,6,[0,1,2,4],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n21_s0
  · exact n21_s1
  · exact n21_s2
  · exact n21_s3
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(1,0,2)]),(3,[(3,0,2)]),(3,[]),(3,[(0,0,3)]),(3,[(1,0,3)]),(3,[(3,0,3)]),(3,[(0,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[(3,2,3)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[4,5,6,7,12,13,14,15,20,21,22,23,24,25,27,28],[0,1,2,3,8,9,10,11,16,17,18,19,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [16,32,64,0x80,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x10000000]
def n21_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x80000,0x4000000,0x20000000,0x40000000,0x80000000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 13 13 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [1,5,0,2,8,3,4,6,7,9,10,11,12]
def n21_d6 := [[FQ,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l6 : LevelN true n21_T 6 n21_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x555555555cba9555521111121111111118807605505504030110210]) n21_cfg (LevelN_nil true n21_T 5) rfl rfl (by decide +kernel)
def n21_x6 := toC16 n21_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len6 : 1 = n21_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 7 :=
  lowSearch n21_B n21_l6 (by decide +kernel)
def n22_T : Nat := 0x8f808f808f808f8
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n22_B n1_B n1_L (by decide +kernel)
def n22_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,16,32,64,0x80,0x800]
def n22_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0]
def n22_d3 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3 : LevelN true n22_T 3 n22_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 1 = n22_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 :=
  lowSearch n22_B n22_l3 (by decide +kernel)
def n23_T : Nat := 0xaac0aac0aac0aac0
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n23_B n4_B n4_L (by decide +kernel)
def n23_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000]
def n23_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0]
def n23_d3 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3 : LevelN true n23_T 3 n23_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 1 = n23_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 :=
  lowSearch n23_B n23_l3 (by decide +kernel)
def n24_T : Nat := 0x3eee3eee3eee3eee
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n24_B n6_B n6_L (by decide +kernel)
def n24_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n24_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,1,2]
def n24_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 :=
  lowSearch n24_B n24_l4 (by decide +kernel)
def n25_T : Nat := 0xbcccbcccbcccbccc
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n25_B n7_B n7_L (by decide +kernel)
def n25_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n25_s0
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[2,3,6,7,10,11,12,13,15],[0,1,4,5,8,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x1000,0x2000,0x8000]
def n25_QM : List Nat := [1,2,16,32,0x100,0x200,0x4000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [0,1,2,3,4]
def n25_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4 : LevelN true n25_T 4 n25_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23011]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 1 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 :=
  lowSearch n25_B n25_l4 (by decide +kernel)
def n26_T : Nat := 0x2ac02ac02ac02ac0
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n26_B n2_B n2_L (by decide +kernel)
def n26_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n26_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [0,1,2]
def n26_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4 : LevelN true n26_T 4 n26_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)
def n27_T : Nat := 0xeeefaaa0eeefaaa
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n27_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n27_B n17_B n17_L (by decide +kernel)
def n27_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n27_s0
  · exact n27_s1
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,3,5,7,9,11,12,13,14,15,17,18,19,21,22,23,25,26,27],[0,2,4,6,8,10,16,20,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n27_QM : List Nat := [1,4,16,64,0x100,0x400,0x10000,0x100000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 6 6 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [3,1,0,2,4,5]
def n27_d5 := [[FQ,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5 : LevelN true n27_T 5 n27_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x58db448]) n27_cfg (LevelN_nil true n27_T 4) rfl rfl (by decide +kernel)
def n27_x5 := toC16 n27_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len5 : 1 = n27_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 6 :=
  lowSearch n27_B n27_l5 (by decide +kernel)
def n28_T : Nat := 0x788078807880788
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n28_B n9_B n9_L (by decide +kernel)
def n28_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,0x80,0x100,0x200,0x400]
def n28_QM : List Nat := [1,2,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,1,2]
def n28_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4 : LevelN true n28_T 4 n28_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 1 = n28_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 :=
  lowSearch n28_B n28_l4 (by decide +kernel)
def n29_T : Nat := 0x7f807f807f807f8
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n29_B n11_B n11_L (by decide +kernel)
def n29_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400]
def n29_QM : List Nat := [1,2,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0,1,2]
def n29_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x24000]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)
def n30_T : Nat := 0x3feac0003feac0
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n30_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n30_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n30_B n14_B n14_L (by decide +kernel)
def n30_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(2,[(0,1,3)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(2,[(3,1,3)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[6,7,9,11,13,14,15,16,17,18,19,20,21],[0,1,2,3,4,5,8,10,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n30_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 15 15 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14]
def n30_d6 := [[FQ,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6 : LevelN true n30_T 6 n30_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xedcba98765432222222222222222200010010000000000000]) n30_cfg (LevelN_nil true n30_T 5) rfl rfl (by decide +kernel)
def n30_x6 := toC16 n30_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len6 : 1 = n30_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 :=
  lowSearch n30_B n30_l6 (by decide +kernel)
def n31_T : Nat := 0x788ff880788ff88
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,0,8),(4,11,27)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n31_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n31_B n22_B n22_L (by decide +kernel)
def n31_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n31_s0
  · exact n31_s1
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(1,[]),(0,[(0,1,3)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[3,7,8,9,10,11,12,13,14,15,19,23,24,25,26],[0,1,2,4,5,6,16,17,18,20,21,22,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x800000,0x1000000,0x2000000,0x4000000]
def n31_QM : List Nat := [1,2,4,16,32,64,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 6 6 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0,2,1,3,4,5]
def n31_d5 := [[FQ,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5 : LevelN true n31_T 5 n31_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x162688000]) n31_cfg (LevelN_nil true n31_T 4) rfl rfl (by decide +kernel)
def n31_x5 := toC16 n31_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len5 : 1 = n31_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 6 :=
  lowSearch n31_B n31_l5 (by decide +kernel)
def n32_T : Nat := 0xacccacccacccaccc
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n32_B n4_B n4_L (by decide +kernel)
def n32_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n32_s0
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def n32_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [0]
def n32_d3 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3 : LevelN true n32_T 3 n32_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 :=
  lowSearch n32_B n32_l3 (by decide +kernel)
def n33_T : Nat := 0xacccf000acccf000
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,28,29),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n33_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n33_B n32_B n32_L (by decide +kernel)
def n33_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n33_s0
  · exact n33_s1
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[12,13,14,15,18,19,22,23,26,27,29,31],[0,1,2,3,4,5,6,7,8,9,10,11,16,17,20,21,24,25,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x4000000,0x8000000,0x20000000,0x80000000]
def n33_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x10000,0x20000,0x100000,0x200000,0x1000000,0x2000000,0x10000000,0x40000000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 5 5 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0,1,2,3,4]
def n33_d5 := [[FQ,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5 : LevelN true n33_T 5 n33_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4692249000]) n33_cfg (LevelN_nil true n33_T 4) rfl rfl (by decide +kernel)
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 1 = n33_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 :=
  lowSearch n33_B n33_l5 (by decide +kernel)
def n34_T : Nat := 0xeaaac080eaaac080
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n34_B n16_B n16_L (by decide +kernel)
def n34_Z : List SliceD := [(0xcccccccc,4,[0,2,3,4],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[7,14,15,17,19,21,23,25,27,29,30,31],[0,1,2,3,4,5,6,8,9,10,11,12,13,16,18,20,22,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [0x80,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n34_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 1 1 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [0]
def n34_d4 := [[FQ,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4 : LevelN true n34_T 4 n34_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n34_cfg (LevelN_nil true n34_T 3) rfl rfl (by decide +kernel)
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 1 = n34_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 5 :=
  lowSearch n34_B n34_l4 (by decide +kernel)
def n35_T : Nat := 0x1af01af01af01af0
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n35_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n35_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n35_B n9_B n9_L (by decide +kernel)
def n35_Z : List SliceD := [(0x3333,4,[2,0,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(1,[(2,0,1)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x1000]
def n35_QM : List Nat := [1,2,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0,1,2,4,3,5]
def n35_d3 := [[FQ,HA,IW,JV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
def n35_d4 := [[EH,FQ,HA,IW,KX],[FQ,HA,IW,KG,KX],[AJ,FQ,HA,IW,KX],[CR,FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4 : LevelN true n35_T 4 n35_d4 :=
  levelStep_fast (nl := 1) (nx := n35_x3) (hintWords 8 170 [0x2aa2314d1]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 4 = n35_d4.length := by decide +kernel
def n35_d5 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5 : LevelN true n35_T 5 n35_d5 :=
  levelStep_fast (nl := 4) (nx := n35_x4) (hintWords 16 128 [0x1111210000009876211111]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)
def n36_T : Nat := 0x1efa1efa1efa1efa
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n36_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n36_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n36_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n36_B n11_B n11_L (by decide +kernel)
def n36_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(3,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n36_QM : List Nat := [1,4,0x100,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [0,3,2,1]
def n36_d5 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5 : LevelN true n36_T 5 n36_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff40000ffaa010]) n36_cfg (LevelN_nil true n36_T 4) rfl rfl (by decide +kernel)
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 1 = n36_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 6 :=
  lowSearch n36_B n36_l5 (by decide +kernel)
def n37_T : Nat := 0xff80ff80ff80ff8
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n37_B n6_B n6_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n37_s0
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n37_QM : List Nat := [1,2,4,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [0,1,2,3,4]
def n37_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4 : LevelN true n37_T 4 n37_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n37_cfg (LevelN_nil true n37_T 3) rfl rfl (by decide +kernel)
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 1 = n37_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 5 :=
  lowSearch n37_B n37_l4 (by decide +kernel)
def n38_T : Nat := 0x3ecffa003ecffa0
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n38_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xaaaaaaaa,6,[2,1,3,4],false) :=
  mkSlice (w := 1) n38_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0x33333333,5,[0,3,2,4],false) :=
  mkSlice (w := 0) n38_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n38_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s4 : SliceProp true n38_R n38_T (0x5050505,4,[3,1,4],false) :=
  mkSlice (w := 0) n38_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s5 : SliceProp true n38_R n38_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n38_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s6 : SliceProp true n38_R n38_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n38_B n14_B n14_L (by decide +kernel)
def n38_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,6,[2,1,3,4],false),(0x33333333,5,[0,3,2,4],false),(0xcccccccc,5,[0,2,3,4],false),(0x5050505,4,[3,1,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
  · exact n38_s3
  · exact n38_s4
  · exact n38_s5
  · exact n38_s6
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(5,[]),(1,[]),(0,[]),(3,[]),(6,[]),(4,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[5,7,8,9,10,11,12,13,14,15,18,19,21,22,23,24,25],[0,1,2,3,4,6,16,17,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n38_QM : List Nat := [1,2,4,8,16,64,0x10000,0x20000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 7 7 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [2,0,5,1,4,3,6]
def n38_d7 := [[FQ,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7 : LevelN true n38_T 7 n38_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x2db4d34e3ac1288208084924d249225a090]) n38_cfg (LevelN_nil true n38_T 6) rfl rfl (by decide +kernel)
def n38_x7 := toC16 n38_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len7 : 1 = n38_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 8 :=
  lowSearch n38_B n38_l7 (by decide +kernel)
def n39_T : Nat := 0x1818181818181818
def n39_R : List Nat := [0,1,2]
def n39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [8,16]
def n39_QM : List Nat := [1,2,4,32,64,0x80]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 63 2 6 64 65 0xfff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := []
def n39_d2 := [[DZ,IB,IW],[FQ,HA,JF],[FQ,GH,HA],[FQ,HQ,IW],[BO,HA,IW],[EU,HA,IW],[BS,FQ,IW],[AJ,CR,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l2 : LevelN true n39_T 2 n39_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n39_cfg (LevelN_nil true n39_T 1) rfl rfl (by decide +kernel)
def n39_x2 := toC16 n39_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len2 : 8 = n39_d2.length := by decide +kernel
def n39_d3 := [[DZ,FQ,HA,IW],[FQ,HA,IB,IW],[BJ,FQ,HA,IW],[EH,FQ,HA,IW],[FQ,HA,IW,KG],[AJ,FQ,HA,IW],[BP,FQ,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3 : LevelN true n39_T 3 n39_d3 :=
  levelStep_fast (nl := 8) (nx := n39_x2) (hintWords 16 128 [0xf76dc3a100]) n39_cfg n39_l2 n39_len2 rfl (by decide +kernel)
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 7 = n39_d3.length := by decide +kernel
def n39_d4 := [[FQ,HA,IW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4 : LevelN true n39_T 4 n39_d4 :=
  levelStep_fast (nl := 7) (nx := n39_x3) (hintWords 16 128 [0x6cbad5439210]) n39_cfg n39_l3 n39_len3 rfl (by decide +kernel)
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 1 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 :=
  lowSearch n39_B n39_l4 (by decide +kernel)
def n40_T : Nat := 0x7a207a207a207a2
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n40_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n40_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n40_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s3 : SliceProp true n40_R n40_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n40_B n1_B n1_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0x3333,3,[0,3,2],false),(0xcccc,5,[0,2,3],false),(0xf0f,3,[3,0,1],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
  · exact n40_s3
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(2,[(2,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(1,1,2)]),(2,[(3,1,2)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,32,0x80,0x100,0x200,0x400]
def n40_QM : List Nat := [1,4,8,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [3,0,2,1,4,5,6,7,8]
def n40_d5 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5 : LevelN true n40_T 5 n40_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x8171323213233206050401033032]) n40_cfg (LevelN_nil true n40_T 4) rfl rfl (by decide +kernel)
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 1 = n40_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 6 :=
  lowSearch n40_B n40_l5 (by decide +kernel)
def n41_T : Nat := 0x7aa07aa07aa07aa
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n41_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n41_B n0_B n0_L (by decide +kernel)
def n41_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,3,1],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n41_s0
  · exact n41_s1
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(1,[]),(1,[(2,1,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x400]
def n41_QM : List Nat := [1,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [0,2,1,3]
def n41_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4 : LevelN true n41_T 4 n41_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xac24]) n41_cfg (LevelN_nil true n41_T 3) rfl rfl (by decide +kernel)
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 1 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 5 :=
  lowSearch n41_B n41_l4 (by decide +kernel)
def n42_T : Nat := 0x388038803880388
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n42_B n9_B n9_L (by decide +kernel)
def n42_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [8,0x80,0x100,0x200]
def n42_QM : List Nat := [1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [0,1,2,3,4]
def n42_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4 : LevelN true n42_T 4 n42_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 1 = n42_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 5 :=
  lowSearch n42_B n42_l4 (by decide +kernel)
def n43_T : Nat := 0x35f8888035f8888
def n43_R : List Nat := [0,1,2,3,4]
def n43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,18,26),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xaaaaaaaa,5,[1,3,2,4],false) :=
  mkSlice (w := 1) n43_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n43_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s2 : SliceProp true n43_R n43_T (0xf0f0f0f,5,[0,4,1,3],false) :=
  mkSlice (w := 0) n43_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s3 : SliceProp true n43_R n43_T (0xf0f0f0f0,5,[1,0,3,4],false) :=
  mkSlice (w := 4) n43_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s4 : SliceProp true n43_R n43_T (0xff00ff,5,[1,4,0,2],false) :=
  mkSlice (w := 0) n43_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s5 : SliceProp true n43_R n43_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n43_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s6 : SliceProp true n43_R n43_T (0xffff0000,4,[2,3,1,0],true) :=
  mkSlice (w := 16) n43_B n16_B n16_L (by decide +kernel)
def n43_Z : List SliceD := [(0xaaaaaaaa,5,[1,3,2,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,4,1,3],false),(0xf0f0f0f0,5,[1,0,3,4],false),(0xff00ff,5,[1,4,0,2],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,4,[2,3,1,0],true)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n43_s0
  · exact n43_s1
  · exact n43_s2
  · exact n43_s3
  · exact n43_s4
  · exact n43_s5
  · exact n43_s6
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(0,0,2)]),(5,[(0,0,1)]),(3,[(0,0,1)]),(4,[(0,0,2)]),(2,[(2,0,1)]),(5,[(2,0,3)]),(0,[(0,2,3)]),(1,[(0,1,3)]),(4,[(0,1,3)]),(5,[(0,2,3)]),(2,[(0,1,3)]),(2,[(2,1,3)]),(0,[(3,1,3)]),(1,[(3,2,3)]),(3,[(3,2,3)]),(5,[(3,2,3)]),(4,[(2,1,3)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[],[0,2]],[3,7,11,15,16,17,18,19,20,22,24,25],[0,1,2,4,5,6,8,9,10,12,13,14,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [8,0x80,0x800,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000]
def n43_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x200000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 24 24 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [0,1,3,6,5,2,4,18,15,21,13,19,14,20,16,17,22,23,7,8,9,10,11,12]
def n43_d4 := [[AD,BC,FF,FQ,HA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
def n43_d5 := [[DX,FQ,HA,IW,KX,LS],[DV,FQ,HA,IW,KX,LS],[DZ,FF,HA,IW,KX,LS],[DZ,FQ,HA,IG,KX,LS],[AD,DZ,FQ,HA,IW,LS],[BL,FQ,HA,IW,KX,LS],[FF,FQ,HA,IG,KX,LS],[AD,FQ,GX,HA,IW,LS],[FF,FQ,HA,IW,KO,LS],[AD,FF,FQ,HA,IW,LS],[FL,FQ,HA,IW,KX,LS],[FQ,HA,IG,KO,LS],[AD,FQ,HA,IG,LS],[AD,BC,FQ,HA,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5 : LevelN true n43_T 5 n43_d5 :=
  levelStep_fast (nl := 1) (nx := n43_x4) (hintWords 32 102 [0xc8300956a0bdac094a407c200782318bdf8c94c0]) n43_cfg n43_l4 n43_len4 rfl (by decide +kernel)
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 14 = n43_d5.length := by decide +kernel
def n43_d6 := [[DZ,FQ,HA,IW,KX,LS],[FF,FQ,HA,IW,KX,LS],[F,FQ,HA,IW,KX,LS],[FQ,HA,IG,KX,LS],[AD,FQ,HA,IW,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l6 : LevelN true n43_T 6 n43_d6 :=
  levelStep_fast (nl := 14) (nx := n43_x5) (hintWords 64 85 [0x1450001860000c3000104000c00080040860b5e04000105a0411461850c4103ac2098000729a9b0a808a24205a2010470420416400181461850c4103041042,0x130008535534935137051454955521865065061934c69100008cf1030c30c30ce000b8e40e3ce0c30ce0cd00078d40d3cd0cd0cd38d6c000000004000c0412c0,0x95500091250001f515512]) n43_cfg n43_l5 n43_len5 rfl (by decide +kernel)
def n43_x6 := toC16 n43_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len6 : 5 = n43_d6.length := by decide +kernel
def n43_d7 := [[FQ,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l7 : LevelN true n43_T 7 n43_d7 :=
  levelStep_fast (nl := 5) (nx := n43_x6) (hintWords 64 85 [0x7061468058440c46c314310309f09e08608508408305a059046045044043042058]) n43_cfg n43_l6 n43_len6 rfl (by decide +kernel)
def n43_x7 := toC16 n43_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len7 : 1 = n43_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 8 :=
  lowSearch n43_B n43_l7 (by decide +kernel)
def n44_T : Nat := 0x7f007f007f007f0
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n44_B n9_B n9_L (by decide +kernel)
def n44_Z : List SliceD := [(0xaaaa,4,[2,1,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400]
def n44_QM : List Nat := [1,2,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [0,1,2,3,4]
def n44_d4 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4 : LevelN true n44_T 4 n44_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 :=
  lowSearch n44_B n44_l4 (by decide +kernel)
def n45_T : Nat := 0x7e207e207e207e2
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n45_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n45_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n45_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xcccc,4,[2,0,3],false) :=
  mkSlice (w := 2) n45_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s4 : SliceProp true n45_R n45_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n45_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s5 : SliceProp true n45_R n45_T (0xff,3,[2,0,1],false) :=
  mkSlice (w := 0) n45_B n4_B n4_L (by decide +kernel)
def n45_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0xaaaa,3,[3,1,2],true),(0x3333,3,[0,3,2],false),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false),(0xff,3,[2,0,1],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
  · exact n45_s3
  · exact n45_s4
  · exact n45_s5
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(4,[]),(0,[]),(5,[]),(3,[(1,0,1)]),(0,[(0,0,2)]),(3,[(3,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[]],[1,5,6,7,8,9,10],[0,2,3,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,32,64,0x80,0x100,0x200,0x400]
def n45_QM : List Nat := [1,4,8,16,0x800,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 9 9 511 7 9 512 0x40201008040201 0x7fffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [1,0,3,2,5,4,8,7,6]
def n45_d3 := [[Y,BA,FQ,HA],[AU,FQ,HA,KZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3 : LevelN true n45_T 3 n45_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 2 = n45_d3.length := by decide +kernel
def n45_d4 := [[FQ,HA,IW,KX,LQ],[FQ,HA,IW,JL,KX],[FQ,HA,IW,KX,LC],[FQ,GT,IW,KX],[AB,FQ,HA,IW,KX],[FQ,HA,IW,KX,LD],[FQ,HA,ID,IW,LK],[Y,FQ,HA,IW,LK],[BA,FQ,HA,IW,KX],[EC,FQ,IW,KX],[FQ,HA,IW,JP,KX],[Y,CY,FQ,HA,IW],[HA,HM,IW,KX],[FQ,HA,IW,KX,LL],[AU,FQ,GN,HA,KX],[FQ,HA,IW,KX,KZ],[AO,FQ,HA,ID,KX],[AO,AU,FQ,HA,KX],[FQ,HA,IW,KM,KX],[FV,HA,IW,KX],[FQ,HA,IW,JC,KX],[HA,IW,JY,KX],[AP,FQ,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 2) (nx := n45_x3) (hintWords 16 128 [0x811a222a3031155101949447101]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 23 = n45_d4.length := by decide +kernel
def n45_d5 := [[CD,FQ,HA,IW,KX],[FQ,HA,IW,KG,KX],[CR,FQ,HA,IW,KX],[FQ,HA,IW,KX,LK],[CY,FQ,HA,IW,KX],[FQ,GN,HA,IW,KX],[AO,FQ,HA,IW,KX],[FQ,GU,HA,IW,KX],[V,FQ,HA,IW,KX],[FQ,HA,ID,IW,KX],[FQ,HA,IW,KX,LQ],[Y,FQ,HA,IW,KX],[AU,FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5 : LevelN true n45_T 5 n45_d5 :=
  levelStep_fast (nl := 23) (nx := n45_x4) (hintWords 32 102 [0x21404a1186619002110821084248842383c4108021084a12042418421285c118401104210b425090411042c0808108421184c10088100421285611854100421,0x402bc24193c308ca00000210040183a0000840078100000280a01836000024083590086000002283001000020420b8c00180a0b00600004009004a8020a14a1,0x28ca3d5c634940510081094a318e9048c6300c402042318ca528ca3100400902418ca328c63c8c7f18043]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 13 = n45_d5.length := by decide +kernel
def n45_d6 := [[FQ,HA,IW,KX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6 : LevelN true n45_T 6 n45_d6 :=
  levelStep_fast (nl := 13) (nx := n45_x5) (hintWords 32 102 [0xad2721445013c4e691845914448844]) n45_cfg n45_l5 n45_len5 rfl (by decide +kernel)
def n45_x6 := toC16 n45_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len6 : 1 = n45_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 7 :=
  lowSearch n45_B n45_l6 (by decide +kernel)
def n46_T : Nat := 0x7fea40007fea40
def n46_R : List Nat := [0,1,2,3,4]
def n46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n46_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0x3030303,4,[0,4,3],false) :=
  mkSlice (w := 0) n46_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xcccccccc,7,[2,0,3,4],false) :=
  mkSlice (w := 2) n46_B n45_B n45_L (by decide +kernel)
def n46_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0x3030303,4,[0,4,3],false),(0xcccccccc,7,[2,0,3,4],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(1,2,3)]),(2,[(3,0,1)]),(2,[(0,1,2)]),(2,[(2,1,2)]),(2,[(0,1,3)]),(2,[(2,1,3)]),(2,[(1,0,2)]),(2,[(3,0,2)]),(2,[(1,0,3)]),(2,[(3,0,3)]),(2,[(0,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[6,9,11,13,14,15,16,17,18,19,20,21,22],[0,1,2,3,4,5,7,8,10,12,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [64,0x200,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000]
def n46_QM : List Nat := [1,2,4,8,16,32,0x80,0x100,0x400,0x1000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 16 16 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [1,2,0,4,5,6,7,8,9,10,11,12,13,3,14,15]
def n46_d7 := [[FQ,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l7 : LevelN true n46_T 7 n46_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xfe3dc1b1a191212121212121122210807060504010201]) n46_cfg (LevelN_nil true n46_T 6) rfl rfl (by decide +kernel)
def n46_x7 := toC16 n46_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len7 : 1 = n46_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 8 :=
  lowSearch n46_B n46_l7 (by decide +kernel)
def n47_T : Nat := 0x7f8808007f8808
def n47_R : List Nat := [0,1,2,3,4]
def n47_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,7,15),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n47_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n47_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xff00ff,4,[4,0,1,2],false) :=
  mkSlice (w := 0) n47_B n17_B n17_L (by decide +kernel)
def n47_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f,4,[0,1,4,3],false),(0xff00ff,4,[4,0,1,2],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,1)]),(2,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(1,2,3)]),(0,[(3,2,3)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[3,11,15,16,17,18,19,20,21,22],[0,1,2,4,5,6,7,8,9,10,12,13,14,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [8,0x800,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000]
def n47_QM : List Nat := [1,2,4,16,32,64,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 18 18 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [0,1,3,2,12,4,5,6,7,8,9,10,11,13,14,15,16,17]
def n47_d6 := [[FQ,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6 : LevelN true n47_T 6 n47_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [0x44701bc2e08da16302b5250339861108a40800000c0018400000200000000000]) n47_cfg (LevelN_nil true n47_T 5) rfl rfl (by decide +kernel)
def n47_x6 := toC16 n47_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len6 : 1 = n47_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 7 :=
  lowSearch n47_B n47_l6 (by decide +kernel)
def n48_T : Nat := 0x7f8ff8807f8ff88
def n48_R : List Nat := [0,1,2,3,4]
def n48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n48_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xf0f0f0f,5,[3,0,1,4],false) :=
  mkSlice (w := 0) n48_B n19_B n19_L (by decide +kernel)
def n48_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f,5,[3,0,1,4],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n48_s0
  · exact n48_s1
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[3,7,8,9,10,11,12,13,14,15,19,20,21,22,23,24,25,26],[0,1,2,4,5,6,16,17,18,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def n48_QM : List Nat := [1,2,4,16,32,64,0x10000,0x20000,0x40000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 15 15 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [1,0,2,3,4,5,6,7,8,9,10,11,12,13,14]
def n48_d6 := [[FQ,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6 : LevelN true n48_T 6 n48_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xedcba000000000987654320000111111110000111111111]) n48_cfg (LevelN_nil true n48_T 5) rfl rfl (by decide +kernel)
def n48_x6 := toC16 n48_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len6 : 1 = n48_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 7 :=
  lowSearch n48_B n48_l6 (by decide +kernel)
def n49_T : Nat := 0x777888807778888
def n49_R : List Nat := [0,1,2,3,4]
def n49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,24,28),(3,20,28),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n49_B n28_B n28_L (by decide +kernel)
def n49_Z : List SliceD := [(0xf0f0f0f0,5,[0,1,3,4],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n49_s0
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[3,7,11,15,16,17,18,20,21,22,24,25,26],[0,1,2,4,5,6,8,9,10,12,13,14,19,23,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [8,0x80,0x800,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000]
def n49_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x80000,0x800000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 6 6 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [1,0,2,3,4,5]
def n49_d5 := [[FQ,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5 : LevelN true n49_T 5 n49_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x2c24924b400]) n49_cfg (LevelN_nil true n49_T 4) rfl rfl (by decide +kernel)
def n49_x5 := toC16 n49_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len5 : 1 = n49_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 6 :=
  lowSearch n49_B n49_l5 (by decide +kernel)
def n50_T : Nat := 0x151fe4aa3f3fcc00
def n50_R : List Nat := [0,1,2,3,4,5]
def n50_E : List (Nat × Nat × Nat) := [(0,32,33),(1,8,10),(2,18,22),(3,2,10),(4,0,16),(5,1,33)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0x55555555,5,[3,4,1,2],false) :=
  mkSlice (w := 0) n50_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0x3333333333333333,7,[2,3,4,0,5],false) :=
  mkSlice (w := 0) n50_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s2 : SliceProp true n50_R n50_T (0xf0f0f0f0f0f0f0f,6,[4,1,0,5,3],false) :=
  mkSlice (w := 0) n50_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s3 : SliceProp true n50_R n50_T (0xf0f0f0f0f0f0f0f0,7,[3,0,5,1,4],false) :=
  mkSlice (w := 4) n50_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s4 : SliceProp true n50_R n50_T (0xff00ff00ff00ff,6,[0,5,1,4,2],false) :=
  mkSlice (w := 0) n50_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s5 : SliceProp true n50_R n50_T (0xffff0000ffff,6,[2,1,0,5,3],false) :=
  mkSlice (w := 0) n50_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s6 : SliceProp true n50_R n50_T (0xffff0000ffff0000,5,[2,0,5,3,1],true) :=
  mkSlice (w := 16) n50_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s7 : SliceProp true n50_R n50_T (0x2222222222222222,6,[2,3,4,5],false) :=
  mkSlice (w := 1) n50_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s8 : SliceProp true n50_R n50_T (0x44444444,3,[3,4,2],false) :=
  mkSlice (w := 2) n50_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s9 : SliceProp true n50_R n50_T (0x8888888888888888,7,[3,5,2,4],false) :=
  mkSlice (w := 3) n50_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s10 : SliceProp true n50_R n50_T (0xa5a5a5a5a5a5a5a5,8,[3,5,1,4,0],false) :=
  mkEqSlice (src := 0) (dst := 2) n50_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s11 : SliceProp true n50_R n50_T (0xa0a0a0a0a0a0a0a,5,[4,1,5,3],false) :=
  mkSlice (w := 1) n50_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s12 : SliceProp true n50_R n50_T (0x50505050,4,[3,4,1],false) :=
  mkSlice (w := 4) n50_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s13 : SliceProp true n50_R n50_T (0xa0a0a0a0a0a0a0a0,6,[3,5,1,4],false) :=
  mkSlice (w := 5) n50_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s14 : SliceProp true n50_R n50_T (0xaa00aa00aa00aa,5,[5,1,4,2],false) :=
  mkSlice (w := 1) n50_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s15 : SliceProp true n50_R n50_T (0x55005500,4,[1,4,2],false) :=
  mkSlice (w := 8) n50_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s16 : SliceProp true n50_R n50_T (0xaa00aa00aa00aa00,7,[2,1,5,4],false) :=
  mkSlice (w := 9) n50_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s17 : SliceProp true n50_R n50_T (0xaaaa5555aaaa5555,8,[1,3,2,5,0],false) :=
  mkEqSlice (src := 0) (dst := 4) n50_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s18 : SliceProp true n50_R n50_T (0xaaaa0000aaaa,5,[2,1,5,3],false) :=
  mkSlice (w := 1) n50_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s19 : SliceProp true n50_R n50_T (0xaaaa0000aaaa0000,4,[2,5,3,1],true) :=
  mkSlice (w := 17) n50_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s20 : SliceProp true n50_R n50_T (0xaaaaaaaa,5,[3,4,1,2],false) :=
  mkSlice (w := 1) n50_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s21 : SliceProp true n50_R n50_T (0x5555555500000000,5,[3,4,1,2],false) :=
  mkSlice (w := 32) n50_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s22 : SliceProp true n50_R n50_T (0x2222222200000000,3,[4,3,2],true) :=
  mkSlice (w := 33) n50_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s23 : SliceProp true n50_R n50_T (0xc3c3c3c3c3c3c3c3,8,[3,0,5,1,4],false) :=
  mkEqSlice (src := 1) (dst := 2) n50_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s24 : SliceProp true n50_R n50_T (0x303030303030303,4,[4,0,5,3],false) :=
  mkSlice (w := 0) n50_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s25 : SliceProp true n50_R n50_T (0xc0c0c0c0c0c0c0c,5,[4,3,0,5],false) :=
  mkSlice (w := 2) n50_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s26 : SliceProp true n50_R n50_T (0x30003000300030,4,[4,0,5],false) :=
  mkSlice (w := 4) n50_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s27 : SliceProp true n50_R n50_T (0x33003300330033,5,[4,0,5,2],false) :=
  mkSlice (w := 0) n50_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s28 : SliceProp true n50_R n50_T (0xcc00cc00cc00cc,4,[0,5,4,2],false) :=
  mkSlice (w := 2) n50_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s29 : SliceProp true n50_R n50_T (0x3300330033003300,5,[2,4,0,5],false) :=
  mkSlice (w := 8) n50_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s30 : SliceProp true n50_R n50_T (0xcc00cc00cc00cc00,4,[4,0,5,2],true) :=
  mkSlice (w := 10) n50_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s31 : SliceProp true n50_R n50_T (0xcccc3333cccc3333,7,[0,5,3,2,1],false) :=
  mkEqSlice (src := 1) (dst := 4) n50_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s32 : SliceProp true n50_R n50_T (0xcccc0000cccc,5,[2,3,0,5],false) :=
  mkSlice (w := 2) n50_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s33 : SliceProp true n50_R n50_T (0x3333333300000000,6,[2,3,4,0],false) :=
  mkSlice (w := 32) n50_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s34 : SliceProp true n50_R n50_T (0xcccccccc00000000,7,[0,3,2,4],false) :=
  mkSlice (w := 34) n50_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s35 : SliceProp true n50_R n50_T (0xf00ff00ff00ff00f,7,[0,5,1,4,2],false) :=
  mkEqSlice (src := 2) (dst := 3) n50_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s36 : SliceProp true n50_R n50_T (0xf000f000f000f0,5,[0,5,1,4],false) :=
  mkSlice (w := 4) n50_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s37 : SliceProp true n50_R n50_T (0xf000f000f000f000,5,[0,5,1,4],false) :=
  mkSlice (w := 12) n50_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s38 : SliceProp true n50_R n50_T (0xf0f00000f0f,5,[1,0,5,3],false) :=
  mkSlice (w := 0) n50_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s39 : SliceProp true n50_R n50_T (0xf0f0f0f00f0f0f0f,8,[3,0,1,4,2],false) :=
  mkEqSlice (src := 2) (dst := 5) n50_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s40 : SliceProp true n50_R n50_T (0xf0f0f0f00000000,5,[4,1,0,3],false) :=
  mkSlice (w := 32) n50_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s41 : SliceProp true n50_R n50_T (0xf0f0f0f000000000,6,[3,0,1,4],false) :=
  mkSlice (w := 36) n50_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s42 : SliceProp true n50_R n50_T (0xff0000ffff0000ff,6,[0,5,1,2,3],false) :=
  mkEqSlice (src := 3) (dst := 4) n50_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s43 : SliceProp true n50_R n50_T (0xff000000ff00,4,[2,1,0,5],false) :=
  mkSlice (w := 8) n50_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s44 : SliceProp true n50_R n50_T (0xff00ff00000000,5,[0,1,4,2],false) :=
  mkSlice (w := 32) n50_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s45 : SliceProp true n50_R n50_T (0xff00ff0000000000,7,[2,1,0,4],false) :=
  mkSlice (w := 40) n50_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s46 : SliceProp true n50_R n50_T (0xffff00000000ffff,8,[1,3,2,0,4],false) :=
  mkEqSlice (src := 4) (dst := 5) n50_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s47 : SliceProp true n50_R n50_T (0xffff00000000,5,[2,1,0,3],false) :=
  mkSlice (w := 32) n50_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s48 : SliceProp true n50_R n50_T (0xffff000000000000,4,[0,2,1,3],true) :=
  mkSlice (w := 48) n50_B n16_B n16_L (by decide +kernel)
def n50_Z : List SliceD := [(0x55555555,5,[3,4,1,2],false),(0x3333333333333333,7,[2,3,4,0,5],false),(0xf0f0f0f0f0f0f0f,6,[4,1,0,5,3],false),(0xf0f0f0f0f0f0f0f0,7,[3,0,5,1,4],false),(0xff00ff00ff00ff,6,[0,5,1,4,2],false),(0xffff0000ffff,6,[2,1,0,5,3],false),(0xffff0000ffff0000,5,[2,0,5,3,1],true),(0x2222222222222222,6,[2,3,4,5],false),(0x44444444,3,[3,4,2],false),(0x8888888888888888,7,[3,5,2,4],false),(0xa5a5a5a5a5a5a5a5,8,[3,5,1,4,0],false),(0xa0a0a0a0a0a0a0a,5,[4,1,5,3],false),(0x50505050,4,[3,4,1],false),(0xa0a0a0a0a0a0a0a0,6,[3,5,1,4],false),(0xaa00aa00aa00aa,5,[5,1,4,2],false),(0x55005500,4,[1,4,2],false),(0xaa00aa00aa00aa00,7,[2,1,5,4],false),(0xaaaa5555aaaa5555,8,[1,3,2,5,0],false),(0xaaaa0000aaaa,5,[2,1,5,3],false),(0xaaaa0000aaaa0000,4,[2,5,3,1],true),(0xaaaaaaaa,5,[3,4,1,2],false),(0x5555555500000000,5,[3,4,1,2],false),(0x2222222200000000,3,[4,3,2],true),(0xc3c3c3c3c3c3c3c3,8,[3,0,5,1,4],false),(0x303030303030303,4,[4,0,5,3],false),(0xc0c0c0c0c0c0c0c,5,[4,3,0,5],false),(0x30003000300030,4,[4,0,5],false),(0x33003300330033,5,[4,0,5,2],false),(0xcc00cc00cc00cc,4,[0,5,4,2],false),(0x3300330033003300,5,[2,4,0,5],false),(0xcc00cc00cc00cc00,4,[4,0,5,2],true),(0xcccc3333cccc3333,7,[0,5,3,2,1],false),(0xcccc0000cccc,5,[2,3,0,5],false),(0x3333333300000000,6,[2,3,4,0],false),(0xcccccccc00000000,7,[0,3,2,4],false),(0xf00ff00ff00ff00f,7,[0,5,1,4,2],false),(0xf000f000f000f0,5,[0,5,1,4],false),(0xf000f000f000f000,5,[0,5,1,4],false),(0xf0f00000f0f,5,[1,0,5,3],false),(0xf0f0f0f00f0f0f0f,8,[3,0,1,4,2],false),(0xf0f0f0f00000000,5,[4,1,0,3],false),(0xf0f0f0f000000000,6,[3,0,1,4],false),(0xff0000ffff0000ff,6,[0,5,1,2,3],false),(0xff000000ff00,4,[2,1,0,5],false),(0xff00ff00000000,5,[0,1,4,2],false),(0xff00ff0000000000,7,[2,1,0,4],false),(0xffff00000000ffff,8,[1,3,2,0,4],false),(0xffff00000000,5,[2,1,0,3],false),(0xffff000000000000,4,[0,2,1,3],true)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n50_s0
  · exact n50_s1
  · exact n50_s2
  · exact n50_s3
  · exact n50_s4
  · exact n50_s5
  · exact n50_s6
  · exact n50_s7
  · exact n50_s8
  · exact n50_s9
  · exact n50_s10
  · exact n50_s11
  · exact n50_s12
  · exact n50_s13
  · exact n50_s14
  · exact n50_s15
  · exact n50_s16
  · exact n50_s17
  · exact n50_s18
  · exact n50_s19
  · exact n50_s20
  · exact n50_s21
  · exact n50_s22
  · exact n50_s23
  · exact n50_s24
  · exact n50_s25
  · exact n50_s26
  · exact n50_s27
  · exact n50_s28
  · exact n50_s29
  · exact n50_s30
  · exact n50_s31
  · exact n50_s32
  · exact n50_s33
  · exact n50_s34
  · exact n50_s35
  · exact n50_s36
  · exact n50_s37
  · exact n50_s38
  · exact n50_s39
  · exact n50_s40
  · exact n50_s41
  · exact n50_s42
  · exact n50_s43
  · exact n50_s44
  · exact n50_s45
  · exact n50_s46
  · exact n50_s47
  · exact n50_s48
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[(0,1,2)]),(19,[]),(48,[]),(2,[(0,2,3)]),(24,[]),(28,[]),(8,[]),(30,[]),(6,[]),(0,[]),(3,[(0,1,2)]),(43,[]),(14,[]),(2,[]),(4,[]),(5,[]),(7,[]),(33,[]),(9,[]),(25,[]),(27,[]),(21,[]),(29,[]),(36,[]),(1,[]),(13,[]),(3,[]),(10,[]),(34,[]),(1,[(0,3,4)]),(27,[(0,1,2)]),(3,[(0,1,2),(2,3,5)]),(12,[]),(29,[(0,2,3)]),(22,[]),(24,[(0,1,2)]),(5,[(0,2,3),(2,1,5)]),(36,[(0,0,1),(2,2,4)]),(4,[(0,0,1),(2,2,5)]),(38,[(0,1,2),(2,0,4)]),(2,[(0,2,3),(1,1,5)]),(0,[(0,1,3)]),(27,[(0,1,2),(0,0,3)]),(25,[(0,2,3)]),(16,[]),(4,[(0,0,1)]),(28,[(0,0,1)]),(36,[(0,0,1)]),(38,[(0,1,2)]),(5,[(0,2,3)]),(43,[(0,2,3)]),(32,[(0,2,3)]),(9,[(1,1,3)]),(3,[(0,1,2),(1,4,5)]),(25,[(0,2,3),(1,0,4)]),(2,[(0,2,3),(1,0,5)]),(2,[(0,2,3),(2,0,5)]),(16,[(1,2,3),(0,0,4)]),(15,[(0,1,2)]),(5,[(0,2,3),(0,0,5)]),(15,[(2,1,2)]),(16,[(1,2,3)]),(15,[]),(17,[(0,3,4)]),(0,[(2,0,1)]),(30,[(0,1,2)]),(37,[(0,0,1)]),(18,[]),(47,[]),(44,[]),(11,[]),(40,[]),(41,[]),(39,[]),(38,[]),(17,[]),(20,[]),(39,[(0,1,4)]),(10,[(0,1,4)]),(1,[(0,0,3),(0,3,4)]),(13,[(3,1,2)]),(0,[(2,1,3)]),(13,[(1,1,3)]),(5,[(0,0,2),(0,2,3)]),(5,[(0,0,2)]),(21,[(0,1,3)]),(9,[(2,2,3)]),(7,[(2,0,2)]),(18,[(2,1,2)]),(5,[(0,2,3),(3,0,2)]),(3,[(0,1,2),(2,4,5)]),(5,[(0,2,3),(1,1,5)]),(32,[]),(21,[(2,0,1)]),(1,[(3,0,3),(0,3,4)]),(11,[(1,0,2)]),(5,[(3,0,2),(0,2,3)]),(3,[(0,1,2),(3,4,5)]),(9,[(0,2,3)]),(7,[(0,0,2)]),(9,[(0,2,3),(1,1,4)]),(32,[(3,0,2),(0,2,3)]),(5,[(3,0,2)]),(1,[(3,0,3)]),(32,[(3,0,2)]),(7,[(0,2,3)]),(1,[(0,2,3),(0,3,4)]),(7,[(3,2,3)]),(1,[(3,2,3),(0,3,4)]),(1,[(3,2,3)]),(14,[(3,0,1)]),(47,[(2,1,2)]),(27,[(0,0,3)]),(11,[(2,1,2)]),(40,[(2,1,2)]),(34,[(1,0,3)]),(33,[(0,0,2)]),(12,[(2,0,1)]),(37,[]),(33,[(2,0,2)]),(16,[(2,1,2)]),(14,[(1,0,1)]),(44,[(3,0,1)]),(13,[(2,0,1)]),(7,[(0,0,3)]),(16,[(2,0,2)]),(17,[(0,3,4),(0,2,4)]),(9,[(1,1,3),(0,2,4)]),(9,[(3,1,3),(2,0,4)]),(9,[(3,1,3)]),(16,[(3,2,3)]),(13,[(3,1,3)]),(38,[(2,1,2)]),(25,[(0,2,3),(2,0,4)]),(16,[(0,0,3)]),(3,[(2,1,4),(0,1,2)]),(9,[(0,2,3),(2,0,4)]),(3,[(0,1,4),(0,1,2)]),(16,[(2,0,3)]),(1,[(0,3,4),(3,0,2)]),(3,[(0,1,2),(0,3,5)]),(38,[(0,1,2),(1,0,4)]),(16,[(1,1,2)]),(32,[(0,2,3),(0,0,4)]),(26,[(0,1,2)]),(37,[(0,0,1),(1,2,4)]),(9,[(1,1,2)]),(3,[(0,1,2),(1,3,5)]),(36,[(0,0,1),(1,2,4)]),(9,[(1,1,2),(3,3,4)]),(9,[(2,1,2)]),(23,[(0,1,2)]),(9,[(2,1,2),(1,3,4)]),(32,[(0,2,3),(3,0,4)]),(9,[(1,1,3),(2,1,2)]),(9,[(2,1,2),(1,1,3)]),(13,[(1,1,3),(1,1,2)]),(1,[(0,3,4),(3,0,5)]),(13,[(1,1,2),(1,1,3)]),(9,[(0,0,1)]),(9,[(0,0,1),(1,3,4)]),(9,[(1,1,3),(0,0,1)]),(9,[(0,0,1),(1,1,3)]),(0,[(1,0,1)]),(9,[(2,0,1)]),(23,[(0,1,2),(1,4,5)]),(9,[(1,1,3),(3,2,4)]),(27,[(0,1,2),(0,3,4)]),(29,[(0,2,3),(0,0,4)]),(0,[(2,1,3),(2,2,4)]),(9,[(2,1,3)]),(31,[(0,0,1)]),(32,[(0,2,3),(0,0,1)]),(32,[(0,2,3),(3,0,1)]),(27,[(2,0,3),(0,1,2)]),(9,[(2,0,2)]),(9,[(2,0,2),(1,3,4)]),(27,[(0,0,3),(0,1,2)]),(32,[(3,0,1),(0,2,3)]),(16,[(1,1,2),(0,0,3)]),(16,[(0,0,3),(1,1,2)]),(9,[(1,2,3)]),(16,[(1,1,2),(2,0,3)]),(16,[(2,0,3),(1,1,2)]),(9,[(2,0,3)]),(3,[(0,1,2),(0,4,5)]),(1,[(0,3,4),(0,0,5)]),(1,[(0,3,4),(0,2,5)]),(1,[(0,3,4),(3,2,5)]),(27,[(0,1,2),(2,0,3)]),(29,[(2,0,1),(0,2,3)]),(7,[(3,0,3),(1,2,4)]),(7,[(3,0,3),(2,2,4)]),(37,[(0,0,1),(2,2,4)]),(16,[(2,1,2),(0,0,3)]),(16,[(0,0,3),(2,1,2)]),(1,[(0,3,4),(1,0,2)]),(16,[(2,1,2),(2,0,3)]),(16,[(2,0,3),(2,1,2)]),(1,[(3,0,2),(0,3,4)]),(4,[(0,3,4),(0,0,1)]),(4,[(0,0,1),(0,3,4)]),(4,[(0,0,1),(2,3,4)]),(4,[(2,3,4),(0,0,1)]),(5,[(0,2,3),(3,0,5)]),(38,[(0,1,2),(0,0,3)]),(3,[(2,3,4),(0,1,2)]),(3,[(0,1,2),(1,0,4)]),(29,[(0,2,3),(3,0,4)]),(27,[(0,1,2),(3,3,4)]),(3,[(0,1,2),(3,3,4)]),(3,[(3,3,4),(0,1,2)]),(36,[(3,2,3),(0,0,1)]),(16,[(2,0,2),(1,3,4)]),(16,[(1,2,3),(0,0,3)]),(42,[(0,0,1)]),(9,[(0,0,1),(1,0,1)]),(16,[(1,1,2),(3,3,4)]),(9,[(0,0,1),(1,0,3)]),(31,[(0,0,1),(0,2,5)]),(16,[(0,0,3),(1,2,4)]),(16,[(2,0,3),(1,2,4)]),(9,[(2,0,1),(1,3,4)]),(3,[(0,1,2),(1,0,5)]),(17,[(3,3,4)]),(17,[(3,2,4),(3,3,4)]),(17,[(0,1,4),(3,3,4)]),(12,[(0,0,2)]),(9,[(1,1,2),(1,1,3)]),(16,[(0,0,3),(1,2,3)]),(12,[(1,0,1)]),(35,[(0,0,1)]),(17,[(0,2,4),(0,3,4)]),(16,[(1,2,3),(3,0,4)]),(16,[(1,2,3),(2,0,3)]),(16,[(2,0,3),(1,2,3)]),(16,[(2,0,2),(3,3,4)]),(9,[(2,1,3),(1,2,4)]),(9,[(2,1,3),(1,1,2)]),(17,[(0,3,4),(0,0,4)]),(16,[(3,2,3),(2,0,4)]),(16,[(2,0,3),(3,2,3)]),(9,[(1,0,1)]),(9,[(1,0,1),(3,3,4)]),(9,[(2,0,2),(1,0,1)]),(9,[(1,0,3)]),(16,[(1,1,3)]),(31,[(0,0,1),(2,4,5)]),(9,[(1,0,3),(3,1,4)]),(16,[(1,1,3),(3,2,4)]),(0,[(1,0,1),(0,2,4)]),(9,[(2,0,2),(1,0,3)]),(25,[(1,0,1),(0,2,3)]),(16,[(0,0,3),(1,1,3)]),(16,[(2,0,3),(1,1,3)]),(9,[(2,0,2),(1,1,4)]),(9,[(2,0,3),(1,1,4)]),(25,[(2,2,3)]),(2,[(2,2,3)]),(3,[(2,1,2)]),(5,[(2,2,3)]),(1,[(2,3,4)]),(32,[(2,2,3)]),(4,[(2,0,1)]),(27,[(2,1,2)]),(36,[(2,0,1)]),(31,[]),(38,[(0,0,3)]),(32,[(3,0,1)]),(4,[(0,3,4)]),(14,[(0,2,3)]),(44,[(0,2,3)]),(4,[(2,3,4)]),(26,[]),(45,[]),(16,[(1,0,3)]),(45,[(1,0,3)]),(14,[(2,2,3)]),(27,[(2,0,3)]),(44,[(2,2,3)]),(35,[]),(18,[(3,0,3)]),(47,[(3,0,3)]),(3,[(1,0,4)]),(3,[(2,1,4)]),(34,[(0,2,3)]),(45,[(0,0,3)]),(3,[(0,1,4)]),(46,[]),(34,[(2,2,3)]),(45,[(2,0,3)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[[],[4,3,2,1,0,1,2,3,4]],[10,11,14,15,16,17,18,19,20,21,24,25,26,27,28,29,33,35,37,39,42,45,46,47,48,49,50,51,52,56,58,60],[0,1,2,3,4,5,6,7,8,9,12,13,22,23,30,31,32,34,36,38,40,41,43,44,53,54,55,57,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x200000000,0x800000000,0x2000000000,0x8000000000,0x40000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x100000000000000,0x400000000000000,0x1000000000000000]
def n50_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x1000,0x2000,0x400000,0x800000,0x40000000,0x80000000,0x100000000,0x400000000,0x1000000000,0x4000000000,0x10000000000,0x20000000000,0x80000000000,0x100000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n50_C16 := toC16 n50_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 291 291 4294967295 32 32 4294967296 0x100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n50_PM n50_QM n50_C16 [] := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_h : List Nat := [34,35,6,9,0,46,3,50,43,47,30,45,49,48,4,62,13,51,11,1,32,33,8,14,12,5,15,10,67,65,19]
def n50_d3 := [[DG,EN,HA,IG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3 : LevelN true n50_T 3 n50_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n50_cfg (LevelN_nil true n50_T 2) rfl rfl (by decide +kernel)
def n50_x3 := toC16 n50_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len3 : 1 = n50_d3.length := by decide +kernel
def n50_d4 := [[FO,HW,IR,LS,MF],[CE,CN,FO,IG,MF],[AV,CE,FO,IG,MF],[AV,FO,HA,KA,LS],[AU,FO,HA,IG,ML],[AX,FO,HA,LN,MF],[AV,FO,HA,IY,LS],[AV,FO,HA,IR,LT],[DG,EN,HA,IW,LS],[AU,DG,FO,HA,IG],[EN,FO,HA,IG,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4 : LevelN true n50_T 4 n50_d4 :=
  levelStep_fast (nl := 1) (nx := n50_x3) (hintWords 512 56 [0x91c8e463c]) n50_cfg n50_l3 n50_len3 rfl (by decide +kernel)
def n50_x4 := toC16 n50_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len4 : 11 = n50_d4.length := by decide +kernel
def n50_d5_0 := [[CE,FO,IR,KX,LS],[F,AV,FO,HA,IR,MF],[IA,IW,JU,KX,LS,MF],[FO,IA,IG,KX,LU],[AI,IA,IG,KX,MF],[AI,IA,IR,KX,LS,MF],[FO,HK,IG,KX,LS],[AI,IA,KE,KX,LS],[FO,IA,IQ,KX,LS,ME],[DK,IA,IW,KX,LS,MF],[EW,IA,IR,KX,LS,MF],[R,EW,IA,IW,LS,MF],[EW,FU,IA,IW,LS],[CZ,IA,IG,IW,KX,MF],[M,CZ,IA,IW,KX,MF],[AV,FO,IA,IW,LS,MF],[FO,IA,IR,LP,LS,MF],[AV,FO,IA,IR,LS,MF],[FO,IA,IR,KS,KX,LS],[R,FO,IA,IR,KX,LS],[FO,HI,KX,LS,MF],[P,FO,IA,IW,KX,LS],[FO,HJ,ID,KX,LS],[IA,IW,JT,KE,KX,LS],[AA,IA,IW,KE,KX,LS],[AX,FO,GB,IA,IW,LS],[FO,GI,HA,IR,KX,LS],[CE,CN,FO,IW,LS,MF],[CE,FO,GG,IG,KX,MF],[CE,CN,FO,IG,LS],[CE,FO,GI,IR,KX,LS],[CE,FO,IR,KX,LS,LY],[CE,FO,IL,IW,KX,MF],[CC,CE,FO,IW,KX,MF],[CE,DN,FO,IG,LS],[CE,FO,IG,KX,LS,LU],[CE,FO,IG,KX,LU],[CE,FO,IG,KD,KX,LS],[CE,FO,IQ,KX,LS,ME],[CE,FO,IQ,KX,LS],[CE,HX,IW,KX,LS,MF],[CE,DI,IW,KX,LS,MF],[CE,DI,IW,KX,LS],[CE,FO,ID,IG,KX,MF],[AX,CE,FO,IW,LS,MF],[M,CE,FO,IG,KX,MF],[CE,FO,IG,IW,LO,MF],[AX,CE,FO,IG,IW,MF],[CE,FO,IG,IR,KX,MF],[M,CE,FT,IW,KX,MF],[M,CE,FO,IR,KX,MF],[AV,CE,FO,IW,LS,MF],[CE,FO,IR,LP,LS,MF],[AV,CE,FO,IR,LS,MF],[CE,FO,IR,KS,KX,LS],[CE,FO,IR,LP,LS],[AV,CE,FO,IR,KX,LS],[AV,CE,FO,IR,LS],[R,CE,FO,IR,KX,LS],[P,CE,FO,IW,KX,LS],[CE,FO,IG,KX,LS,LX],[CE,FO,IG,KX,LN,LS],[CE,FO,IW,KE,LO,LS],[AX,CE,FO,IW,KE,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_0 : LevelN true n50_T 5 n50_d5_0 :=
  levelStep_fast (nl := 11) (nx := n50_x4) (hintWords 512 56 [0x110a452221408852511188c4623118a452231188c4429479446c361b0d86c361b23c523a148d85236149446c361b0d86c361b0a46c361488846371188c4423,0x15aa45c2254aa0442253a98462211a954a2211088449911088409c112506c3c91a505036100e87c2e17100822e170b9282e170885c41110884022288884422,0x30180c20138180c061188c5023288a4745112a4074291b088a223148a446231408c0cbd1189e4823118a04690920944724118b8442b562b456ac15a4456a9,0x1188c5023140a97a29112f446281188c743a1d08c74231408c4b251e0944725148a40c25928804ac1148a44a23608904e06]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_1 := [[BG,CE,FO,KX,LS],[DN,FO,HA,IG,MF],[DR,FO,HA,IG,KX,MF],[DR,FO,HA,IG,KX],[DS,FO,HA,IW,KX,LS],[DL,FO,HA,KX,LS],[FO,HA,IR,JU,KX,LS],[FO,GS,IR,KX,LS],[FO,HA,IG,KE,KX,LU],[FO,HA,IG,LO,LU],[AX,FO,HA,IG,LU],[FO,HA,IG,KD,KX,MF],[AI,AX,FO,HA,IG,MF],[FO,HA,KD,LO,LS],[AI,AX,FO,HA,KE,LS],[FO,HV,IQ,KX,LS,ME],[CJ,FO,IQ,KX,LS,ME],[CJ,FO,IQ,KX,LS],[CJ,FO,IR,KX,LS],[FO,HA,IQ,JZ,KX,LS],[AV,FO,HA,IQ,LS,ME],[DK,FO,HA,IR,KX,LS],[FO,HA,IR,KA,KX,LS],[AV,EW,FO,HA,IR,LS],[R,EW,FO,HA,IR,LS],[FB,FO,HA,IW,LE,LS],[K,EW,FO,HA,IW,LS],[EW,HA,HR,HU,IW,LS],[K,EW,HA,HU,IW,LS],[M,FO,HA,JZ,KX,LS],[AU,FO,HA,IG,LS,MA],[AV,CZ,FO,HA,IR,LS],[CZ,FO,HA,IG,LN,LS],[AU,FO,HA,IG,JO,LS],[DI,FO,HA,IR,KX],[AU,FO,HA,IW,LS,ML],[FO,HA,IG,IW,KX,ML],[BY,FO,HA,IG,IW,KX],[M,BY,FO,HA,IW,KX],[FO,GU,HA,IW,JE,LS],[AU,FO,GU,HA,IG,MF],[BU,FO,HA,IR,KX,LS],[FO,HA,IR,KU,KX,LS],[FO,HA,IM,IW,KX,MF],[BI,FO,HA,IG,KX,MF],[FO,HA,IG,JE,KX,MF],[D,FO,HA,IW,JE,LS],[FO,HA,IG,JE,KX,LS],[AV,FO,HA,IW,JE,LS],[R,FO,HA,IW,JE,LS],[R,AU,FO,HA,IG,MF],[FO,HA,IG,KX,LN,MF],[AU,AX,FO,HA,IG,MF],[D,AU,FO,HA,IG,MF],[D,AU,FO,HA,IR,LS],[AU,FU,HA,IW,LS,MF],[AX,BE,FO,HA,LS,MF],[FO,HA,IG,KP,KX,MF],[BE,FO,HA,IG,LO,MF],[AX,BE,FO,HA,IG,MF],[AV,FO,HA,IG,KX,MF],[AV,FO,HA,IG,MF],[FO,HA,IE,IG,KX,MF],[FO,HA,IO,IW,KX,MF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_1 : LevelN true n50_T 5 n50_d5_1 :=
  levelStep_fast (nl := 11) (nx := n50_x4) (hintWords 512 56 [0x1c0e0c23a000d85e37480d86e2f178dc5e371b0e86c371b8e874361d0d846231188c4622110899829118dc6e371b8a4523700144a237180e052291b8dcb62b,0x180c044221188c46c91d08d942364b64442e110b9b22e2088a4c231588c47261132992236488c46231108c462314329942b11b319ec9678ac74cc1d0e85636,0x1cc373a8dc6038928d86e3a118c9ce23730c86f28940a4642f1188c74421b8824e2f9388e4e23]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5_2 := [[AV,FO,HA,IW,MB,MF],[AV,BE,FO,HA,LS,MF],[BF,FO,HA,KX,LS],[FO,HA,IR,KW,KX,LS],[FO,GO,IR,KX,LS],[FO,HA,IE,IR,KX,LS],[AV,FO,HA,IR,KS,LS],[D,AV,FO,HA,IR,LS],[AV,FO,HA,IR,MB,MF],[AT,AV,FO,HA,IR,LS],[AV,FO,HA,IR,JE,LS],[E,AV,FO,HA,IR,MF],[FO,HA,IR,IY,KX,LS],[FO,HA,IR,JT,KX,LS],[AF,AV,FO,HA,IR,LS],[AV,FO,GB,HA,IR,LS],[AE,AV,FO,HA,IR,LS],[AV,EN,FO,HA,IR,LS],[BE,HN,KX,LS,MF],[BE,BW,FO,HA,KX,LU],[DI,FB,FO,HA,IW],[AU,FO,HA,HD,IW,LS],[M,FO,HA,HD,IW,KX],[DP,FO,GU,HA,IW,LS],[K,AU,FO,HA,IW,LS],[FO,HA,HF,HU,IW,LS],[AU,FO,HA,HU,IG,LS],[AQ,FO,HA,IW,KX,LS],[FO,HA,HS,IW,KX,LS],[AU,DG,FO,HA,IW,LS],[DG,FO,HA,IG,IW,KX],[M,DG,FO,HA,IW,KX],[EN,FO,HA,IW,LS,MJ],[AU,FO,HA,IG,MJ],[AU,FO,HA,IV,LS,MJ],[EN,FO,GU,HA,IG,LS],[AU,FO,HA,KL,LS],[FO,HA,IG,JA,KX,LS],[EN,HA,IG,KE,KX,LS],[AX,EN,FO,HA,IG,LS],[R,EN,FO,HA,IG,LS],[FO,HA,KE,KX,LN,LS],[AX,FO,HA,LN,LS],[EP,FO,FU,HA,IW,LS],[FI,HA,IW,KX,LJ,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_2 : LevelN true n50_T 5 n50_d5_2 :=
  levelStep_fast (nl := 11) (nx := n50_x4) (hintWords 512 56 [0x11088442211235329e11088462b1d0c25526118ac47291e0ac46231b8bc743c950e4462b950bc6f291c80000231188c46221188c46231108844231b8b85e37,0x119044641119065a2311b2846321188c472c9388df8236488d932d644b5f52b964b0472b180005c32170ba4e23648b83c2e20ac84641110884499488884422,0x194a1622b1188d903264b24642b6788c463a2088c4623]) n50_cfg n50_l4 n50_len4 rfl (by decide +kernel)
def n50_d5 : List (List Nat) := (n50_d5_0 ++ (n50_d5_1 ++ n50_d5_2))
theorem n50_l5 : LevelN true n50_T 5 n50_d5 := (LevelN_append n50_l5_0 (LevelN_append n50_l5_1 n50_l5_2))
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 173 = n50_d5.length := by decide +kernel
def n50_d6_0 := [[CE,FO,IW,KX,LS,MF],[CE,DD,FO,IW,KX,LS],[CE,FO,IG,IW,KX,LS],[M,CE,FO,IW,KX,LS],[DN,FO,HA,IW,LS],[FO,HA,IG,IW,KX,MF],[M,FO,HA,IW,KX,MF],[FO,HA,IR,KX,LS,MF],[FO,HA,IR,KX,LS],[BE,FO,HA,KX,LS,MF],[FB,FO,HA,IW,LS],[FO,HA,IW,KE,KX,LS],[AX,FO,HA,IW,LS],[FO,FT,HA,IW,KX,LS],[AY,FO,HA,IW,LS],[CE,EH,FO,IG,KX,LS],[EH,FO,HA,IG,KX,MF],[EH,FO,HA,KE,KX,LS],[CE,FO,IW,KX,LS,LV],[DD,FO,HA,IW,KX,LV],[CE,FO,II,IW,KX,LS],[FO,HA,II,IW,KX,MF],[AH,FO,HA,IW,LS],[AJ,CE,FO,IG,KX,LS],[AJ,FO,HA,IG,KX,MF],[AJ,FO,HA,IR,KX,LS,MF],[AJ,FO,HA,KE,KX,LS],[FF,FO,HA,IR,KX,MF],[CE,FQ,IR,KX,LS,MP],[AV,FQ,HA,IW,LS,MF,MP],[AV,FQ,HA,IR,LS,MF,MP],[CE,FO,FQ,IR,KX,LS],[CE,FB,FO,FQ,IW,LS],[AX,CE,FO,FQ,IW,LS],[FO,FP,HA,IR,KX,LS],[AV,FO,FQ,HA,IW,LS,MF],[AK,FO,HA,IR,KX,LS,MF],[AV,FO,FQ,HA,IR,LS,MF],[FO,HA,IG,IW,KX,MC],[M,FO,HA,IW,KX,MC],[FO,HA,IP,IW,KX,LS,MC],[DY,FO,HA,IR,KX,LS],[FO,HA,IW,JR,KX,LS],[EA,FO,HA,IW,KX,LS],[CM,FO,IW,KX,LS],[DN,FO,IA,IW,LS],[FO,IA,IW,KX,LS,MD],[IA,IW,KF,KX,LS,MF],[FO,IA,IW,JU,KX,LS],[Q,FO,IA,IW,KX,LS],[FO,IA,IW,KX,LS,LU],[FO,IA,IW,KX,LU],[FO,IA,IW,JQ,KX],[AI,IA,IW,KX,LS,MF],[AI,FO,IA,IG,KX,LS],[R,CS,FO,IA,IW,KX,LS],[FO,IA,IW,KX,LS,ME],[EW,IA,IW,KX,LS,MF],[R,EW,FO,IA,IW,LS],[D,FO,IA,IW,KX,LS],[CZ,IA,IW,KX,LS,MF],[CZ,FO,IA,IG,IW,KX,LS],[M,CZ,FO,IA,IW,KX,LS],[CH,FO,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_0 : LevelN true n50_T 6 n50_d6_0 :=
  levelStep_fast (nl := 173) (nx := n50_x5) (hintZip n50_h 1675 (hintWords 32 102 [0x410042108421f87e1f855f086b508421fd3e10880108421087e1fffe20084257c00ad400083e1000420004110442a801ff83e107c01a500000be21044110800,0x27c8427e9f1908427c8221089fffffffe9fffc8439fff10a9f49826304a12842108462188223046128ca159565094c1094a111565f8421fd3e1f87e1a8421,0xe5294a5394e5213e4224042008021080000c46fc80ffc84f9884098c13183f210280a02108420213e0f83e13003f081000909f213e92349f6b4042048021080,0xa128421084ec61c26305412a0a1394e5094e1094a1394e5390872f7a50088030025094273842100400020003b187280a7280a03b00707c1f500b1280e5394e5,0x3e4fffff0843ff84010fc3f0843f087e1087e1084e1304a128421084e261c223046128ca1394e5094e1094a1394e5390872f7a508801094a12102100084384c1,0x3e212bfffd6bff841f0fc60100220883f8ffff388431884d6a52420855fd7ffffc20f87ffffc0100863104411fc1f0841f0840001800003fffffffffffffffff,0x9f693ffe73ffffdbfffe73ffffffffff00000fa3fffffff0ffe83b1872b0a72a8aa3b1874fd3f528b12fce5394e5394a5294e53953f4a5a213184f9ce210c7f,0x1f07c1f003e007c0000000ffc1f07c1f07c3f0040000401001bffb5b8fbbed6b9c007c00739ce9b5ad980009ce7f2001f0001f00000f800601a6001800ffda4,0x6421081204822043f0fc210908109fff08821fa7edfb5bf6ffed213ed224dfc7f0dfb5ad990939fe7f9fe61982619cc009ffffffc3ff87ff507e1fa3ffffc1f,0x4840908123e21886210507210250f421084212042520027210250f42120421084212803f08421404210841f2103f0fc210843f08401210892055520484f903f,0x11f2a0a84210842002008421a103a23e847ca82a0a84151f18862f886240c5f2bcbf2a0a8294a8288a32ffefffd1f423e8fa3e310c4310c43f88631090240908,0xbde97e21ffe52fc40008aff97e5294bf2f465294a5294a57fca5f94052f505014bf00de0001000001f003e0003fff806000000000000085d2f4bff810847fff,0x3effffffffffffffe2f8be27bc5ff8bff17fe310c4310c4310c5f18842e97a57fdfffffff07ffffffffffcbf2fc5f17dffffc020086218be3fffffffc00ffc00,0x3e8023fffffffffd1ffa3fff884f7ffe8fffffffffffffeffffff1c7e31fde3003e38c7f18fffffffff8fc5188a311445f147e28fc6218be3144621886288c4f,0xa5297e0294b129442e81e0efdf4fd28a57feffd3ff1ffe000fff194bd2f4a52fe9fffd1ffd285a97fffbff4f83a01084a195e02d0bf421084211ffffffffc1f,0x5f2bcbf796857fc60fffe579403077a0003ffa3c0000000002200741f00003001e0017e5294a02940f294a8f94bff94a5294a0294bff97ff294a5ffca5f97e5,0x7e31ffe31fbfeff8fe218c4310c4310c4288be288a2288a2218862]) (hintWords 512 56 [0x260a45040200f06a351d8ec763b148a6463a1c8dc6e381b0dc6a371b8dc6a371b8dc6e291b8d84827140944c24150904c24148a04e24120984a260f8964624,0x148a48040200d46e24128984824120982a242d968705913098981f261603e2512960ae53299446e371b94c702914864a4371b8dc74371b8a46e51148a44e2a,0x3d1b8f26e131b84c40121008040131c4e229148a452290b97c2e5f918dcc06032144522928984c060148a4525f148dc525112960b029148a45258150a4b029,0x1b0d91e5b1423c5028140a05028468a11a251287c5028140a05028148ec743a918e06c2a458dc52362f91e4851148a4be453a8a4522901090b06e12094dc6e,0x1b2506c984c26128931b2606c904a25126934a0a132284ca506c94932646c984c261309849a6120944a2552a934aa403e28142552a5b48a524a911316e4a28,0x950a4522993264523a148a65229140a13c28940a1323693a646c9d4826d369b4e26d1a5b2da68b65b4a21528852da14b65b42a14b6944a24d28364a4986c94,0x4696cb731144c05093144c6605b4a0a12694204b84c5b4a1e080a397cba5aa251289452c2d96d3ca149a505094958a140a0502814051148a64e99148a47429,0x5b2d96cb68d])) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6_1 := [[FO,IA,ID,IW,KX,LS,MF],[FO,IA,IG,IW,KX,MF],[M,FO,IA,IW,KX,LS,MF],[M,FO,IA,IW,KX,MF],[FO,IA,IR,IW,KX,LS,MF],[FO,IA,IR,KX,LS,MF],[FO,IA,IR,KX,LS],[BE,FO,IA,KX,LS,MF],[BE,FO,IA,KX,LS],[R,FO,IA,IW,KX,LS,MF],[FO,IA,IW,KS,KX,LS,MF],[FO,IA,IW,KS,KX,LS],[FO,HX,IW,KX,LS],[FB,FO,IA,IW,KX,LS],[FB,FO,IA,IW,LS],[M,DD,FO,IA,IW,KX],[FO,IA,IW,JX,KX,LS],[IA,IW,JX,KX,LS],[AN,IA,IW,KX,LS],[FO,IA,IW,KX,LS,MM],[BC,FO,IA,ID,KX,LS],[FO,IA,IW,KX,LS,LX],[AU,FO,IA,IG,KX,LS],[R,AU,FO,IA,IW,LS],[FO,IA,IW,KE,KX,LS],[IA,IW,KE,KX,LS],[AL,IA,IW,KX,LS],[AX,FO,IA,IW,KX,LS],[AX,FO,IA,IW,LS],[FO,IA,IW,KV,KX,LS],[FO,FT,IA,IW,KX,LS],[FO,IA,IW,KP,KX,LS],[M,R,FO,IA,IW,KX,LS],[FO,HJ,IW,KX,LS],[FO,IA,IF,IW,KX,LS],[FO,IA,IW,KX,LI,LS],[R,FO,FU,IA,IW,KX,LS],[FO,FU,IA,IW,KX,LS],[CN,FO,HA,IW,LS],[FO,GI,HA,IW,KX,LS,MF],[DD,FO,GI,HA,IW,KX,LS],[CS,FO,HA,IW,KX,LS,LY],[FO,HA,IW,KX,LY,MF],[DD,FO,HA,IW,KX,LY],[FO,HA,IL,IW,KX,LS,LY],[FO,GJ,HA,IW,KX,MF],[CE,FO,HA,IW,KX,LS,MD],[CE,FO,HA,IG,IW,KX,MF],[M,CE,FO,HA,IW,KX,MF],[CE,FO,HA,IR,KX,LS],[M,CE,DD,FO,HA,IW,KX],[FO,HA,IW,JK,KX,LS],[CI,FO,HA,IW,KX,LS],[CE,FO,IG,JM,KX,LS],[CE,FO,IW,JJ,KX,LS],[O,CE,FO,IW,KX,LS],[FO,GG,IW,KX,LS,LY],[CE,CS,FO,GG,KX,LS],[CE,FO,GG,IW,KX,LS,MF],[CE,CN,FO,IW,LS],[CE,FO,GF,IW,KX,LS],[H,CE,FO,IW,KX,LS],[CE,FO,GG,IG,KX,LS],[FO,GI,GJ,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_1 : LevelN true n50_T 6 n50_d6_1 :=
  levelStep_fast (nl := 173) (nx := n50_x5) (hintZip n50_h 1807 (hintWords 32 102 [0x3ff00014003fff8bff7fc03053ffffffffc7ffa7fffa0c7ff8bffffc5ff8bfffc46000860fd3fffd3f4fffffffffffffffffe9ffffff1fc5f17e9ffffe501460,0x7c00a000805294f8280003fffffe8fa3e847d08f8100401080210042008f83e0f83e0f811f403e8f801ff801ff829ffffe000000000000000007c00,0x65294bff94a5294a5294a02f4052fca0effe000de5fffe32f4a307ffff83e0f83ff07fe0f83e0f83fff83fffffffffffffffff07c1fffc00f83ff003e000000,0x3e5f962529625f9405f96252ffe5294a5296312fc052ffe5e94a5f97e5294a5e9405fbdfffffff7fdff17c5f13c4f1505f1fc4318862188621886210c422bfa5,0xa5400a8015082a3e0f83e5ef4a840ba0f800501400001e0f95e0294a0403e007fffffff18ffff8fffff8851ffe31f9625f96312c6208fe20f83e0fa940f9625,0x11fffd1f420a82a108420020090af95e5fa3e847cbf414a82a0a8295052a10547c62188a2197e21890317caf283e0f95e02a3e8fa0bf420a8003e541505414a8,0x3afea108423f4a510847fffffd1f423ff297a5e94a5fffffefffffffe5f97e52fffff80401528a523ff4210847d1f47d1ffffbd47fe8fa1052f4bd294bfff508,0x11f0201f0210042008001000210047c0207cbde940200100f80050140000220f8280a0000fa000f8000ffca52ffe5297e5297e5797e5294a52fca5414bfffd08,0x3e8294a5294a5ffca5ffcbd294bf2f4a5294a2280bf8c7fffa3e8fa3e240be24204840908123e3f886310c4317c4312062fc63f0441f07c1fffd1f47d1ffa000,0x22f7a50081f014a0a028007c00000bfe9505297ff2fcbd894a5294a5294a2014bfffd1f2a0bf2a10547ff18ffe847d0a47cb12fca82a0a52a0bf2fcbf2c4a5,0xa2014bffc63ffc5118ffff47fe8fc51f8c631446318a3f18ffffffd1fffe88547f18c7ff2bcbdf94bfe97e5297e8f94bfe94a5294a5294bf288052fc000001f,0x45597ef0000003fa22f41d89400f83e02940f0141f283e0000a5f94a2297a207fa5e97e007ca0280000001f294a5f8000f94bff97a5297a5f94a5294a5297e5,0x44101084218842109f210812104020884208420fc84089402d4aa29ea52813f2a8e42141f49826304a128421085a268822305412a0a159565094c1094a1,0x10117c420850140501404210842040401f9081f87e10842108401f884417ffff8841104414088408880000220880017c4211ce2110442242250be21080238842,0x3f40880108421087e10ffe1f842108694f842008421407e10884108442088e4204a1e842108424084610882521c840943d084810882108423084211082228421,0x3f08423084410884108441084210844a17c42fffe21085f1084212842108421085f08434a04210fc220fc35084215042110401084211055f086b50842108421,0x15f086b50842110441087e157c21ad42108442088410884108441ffc3ff87e2f8822f855f57c3f5045f508411042108508108220fc3ff840110bef0884108441,0xaaa8421285f1085512842154421084228842f8421087e1ffc210842a087ff083e10ffe108421087e1f8442107e1]) (hintWords 512 56 [0x994a06c361b0d86c361b21662361b0d86c361b0d86c361b0d926281b24c6c361b0d86c361b0d86c361b0d86c361b16cb730938d85236148d86c364a0a06c91,0x49a64a29349a6528944a2512ea649a4d26934a144a2511e25133374f23e6c3a478a05028140a05229148a45228918a47535498a46d3499a3e5b281b0d92836,0x4296cb65b2016c80402da5128402da5128401316c5094120904827138904e27558904e24142504c949aa526d2e4ca5078994ca654c3c53250a25128945201f,0x582c160b049ac158ad48944a2ae140a15939562b0b628560a0508d488a05028140a11a91468a05028140a2705b14234508542a150a8513a150a362d96d0a85,0x140a0505b1416c505b2d96e773a2d8a05028144a8505b1416c505b950a164b21316d2840141d564b2592c962ad568a05093148a526934a0a15a2856a5128ad,0x4a4e4b65b2d96d289148a5126944a16c509349ad926ad140a16c26498a0508d562b128262d8a0505b1416cb6281416c50759e16c50755a098b6282d96cb628,0x9f09c4a271387c481f498984c242d87c542514a650a3b9e8e86c1f1b0dc6a371c0dd733d511d5282897a50805b4a0a0b6942da50b69448898b65b2d96d2694,0x1202713d0054279f8a44e901409c4e2612099202512d004f3e128984c261307e7e90])) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6_2 := [[CE,FO,GI,IW,KX,LS,MF],[CE,DD,FO,GI,IW,KX,LS],[FO,GJ,IW,KX,LS,LY],[CE,CS,FO,IW,KX,LS,LY],[CE,FO,IW,KX,LS,LY,MF],[CE,FO,IW,KX,LY,MF],[CE,DD,FO,IW,KX,LS,LY],[CE,DD,FO,IW,KX,LY],[CE,FO,IG,IW,KX,LS,LY],[M,CE,FO,IW,KX,LS,LY],[CE,FO,IL,IW,KX,LS,LY],[CE,FO,IL,IW,KX,LS],[CE,FO,GJ,IW,KX,LS,MF],[CE,FO,GJ,IW,KX,MF],[CE,DD,FO,GJ,IW,KX],[CC,CE,FO,IW,KX,LS],[CE,FO,HK,IW,KX,LS],[CE,DN,FO,IW,LS],[CE,FO,IW,KX,LS,MD],[CE,DQ,FO,IW,KX,LS],[CE,EG,FO,IG,KX,LS],[CE,FO,IW,KC,KX,LS],[Q,CE,FO,IW,KX,LS],[CE,FO,IW,KX,LS,LU],[CE,FO,IW,KX,LU],[CE,FO,IW,JQ,KX,LS],[CE,FO,IW,JQ,KX],[AI,CE,FO,IG,KX,LS],[CE,CQ,FO,IW,KX,LS],[C,CE,FO,IW,KX,LS],[CE,FO,IW,KX,LS,ME],[CE,DJ,FO,IW,KX,LS],[CE,FO,HX,IW,KX,LS],[CE,FE,IW,KX,LS,MF],[CE,DD,IW,KX,LS,MF],[CE,FO,ID,IW,KX,LS,MF],[CE,FO,IG,IW,KX,LS,MF],[CE,FO,IG,IW,KX,MF],[M,CE,FO,IW,KX,LS,MF],[M,CE,FO,IW,KX,MF],[CE,FO,IR,IW,KX,LS,MF],[CE,FO,IR,IW,KX,LS],[CE,FO,IR,KX,LS,MF],[CE,FO,IR,KX,LS],[BE,CE,FO,KX,LS,MF],[BE,CE,FO,KX,LS],[CE,FO,IW,KO,KX,LS,MF],[R,CE,FO,IW,KX,LS,MF],[CE,FO,IW,KS,KX,LS,MF],[CE,CH,FO,IW,KX,LS],[E,CE,DD,IW,KX,LS],[CE,EK,FO,IW,KX,LS],[CE,DD,FO,IW,LF,LS],[CE,DD,FB,FO,IW,KX,LS],[CE,DD,FB,FO,IW,LS],[CE,FB,FO,IW,LS],[CE,DD,FO,IG,IW,KX],[M,CE,DD,FO,IW,KX],[R,CE,DD,FO,IW,KX,LS],[CE,FO,IW,JX,KX,LS],[CE,FO,IW,KX,LS,MM],[BH,CE,FO,IW,KX,LS],[CE,FO,ID,IG,KX,LS],[CE,FO,IW,KX,LS,LX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_2 : LevelN true n50_T 6 n50_d6_2 :=
  levelStep_fast (nl := 173) (nx := n50_x5) (hintZip n50_h 1512 (hintWords 32 102 [0x2108200fc0207d5510222f88230080017c021084210401108401084117fe0f8042f8814088221285f1286217c5f108421085fa8815108aa003ffa88021285f,0x200005f1004210840088220084217fff0081ff8802f87ff0fc2a0fc350843ff882110021084210fc2117c4257c2a0882a107ff557e2f8be2108420000200842,0x2208822084210fc21084220890110441104411043f0843f08421107e10ffff1043ff8421f87e1f87e1a84211040108421f88421080010462008020084210022,0x21088410fff5f87ff088001085f4082208435fd7fff87fff87e1f8402008421044110868a7c3ff8462188221855f57c3f5045f188411042108468108220d022,0x100862188411045f17c7fffc00ffc00fd6bf088611040208841003ffaffff104610002200bff10441ffff1f8421ffc2108021f87ff084210fc21f8421f87e1,0x3e212bfffd6bfffffff803f0fc431004008be2f88220fe2ffbffffffffffffff8c4310c4310c4310be2f89e2f8be2f8fe210abfafdff7fffff841f0fffffffff,0x210042108401f855f086b5084210042100421087fffffff00000fa3ffffffffffe10a11ffffef7fffffffffffc6218be2188621884f17c5f17c5f17c7117fef,0x4110be2109021085f17c4f13c5f17c4210bfffffff1084257fff57c01ffc220004217d420882217c0afffffa7c3fffc34a0040108420882210d400fc3f0d43f,0x29f1085f0ffe30802307e9fffe9fa53ffa7fffffc42fd042fffe1fd3efffc3ff840107c00ffc6007c00000000000213ff4fffffffc0010842ffc4117c5517c3f,0x21084284001ff801ff829ffffe00001f000200800007c3f0d03f0fc230abe10d6a108421f802110021084210843f0d020fffe2a7df4ffffffffe31ffe2a7c62,0x3fff83e0f83e0ffc1f07c1f07fe0fffffffffffffe007fe0fffe007fe007c00002800000000000f8294a029ffffff0fc3ff87ff083e0f83e0f87e00fc3f0fc3f,0x20f87e1f86a10844100421f8421087efffc42ffc4210800ffc71fc44210a2208aa2f87e2088481084288be2789e2f8be210840057ffaffff78c0010c0ffffff,0x28217ffffffe0f83e0f83fffabeafabff003ff0280a02811503e0503fff8000f83e0f8000abc000000000000782bfffc0007c0a783e0f8000001e000000003e1,0x3ff57fffffc3fafc3f0fc2af8040108220a100f83e0103ea78820083e10842208828003f57fffffd3fffffe217fe2153ffffffff8fe2f8bfffffff17c7ffd3ff,0xfffe157fffafea1afc3ffffe010054a08220a95f57c210fc210fc3f08435087fff8421f87ff087e8087ff57c3ff84400082210421]) (hintWords 512 56 [0x12d144c261309974935d0917c27a209d2028120944c27a22404ebc12090b627150904c27a18a04a1f0fa2c4e24138917624a1a4284241209048271309682a2,0xf87c4b460f8943e25a3d183ebf5fa404a2549a404c26130904c24128a452270f96ca2291489e8a2a918a45129130904c241296c4c26138904b231389c4e25,0x128904825128944a2413894482412b004825138904a24130904824130904e251209448c01216c4a250f8943e25a387c4a25128957ebf128943e90130984a25,0x1209296241309696ab122ec4e24130904c27120984824120904a5b120984c260f8944b4aa489c4d2312098a225480e85229148a45347a30a45429a40a45290,0x138e84826148a2ab5312d584a25aa89c4e361b07c4b50aa07ea0270f8944b53a754aa3501209052299f8d86c1fa853c4825a730448271209048271209e9b4c,0x28a4120251e24d201f0f9443e1f128944a2512944a21f1287c3e511e0964627ae8e84e2713d72b75a1d0a45229148a44f42a08e8523aac87c5353ac55c4e27,0x201004826130984c40130904c271209048271289c48241209c4e24120944c28120904e2412534485b13094b6bc46896b22612d744a27120f04a3c12944a251,0x120984c261309c48251389c4e27af0904c261309c4e251289d0a85120904e27138904827120a452241209048241209448241209048272da144827128908024,0x26130904c261307ebe1f12896be935e8a84e2a13d38522813098b626120984825])) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6_3 := [[CE,FO,IW,JD,KX,LS],[AU,CE,FO,IG,KX,LS],[CE,FO,IW,JK,KX,LS],[CE,FO,IG,IW,KE,KX,LS],[CE,FO,IW,KE,KX,LS],[M,CE,FO,IG,KX,LS],[CE,FO,IG,IW,LO,LS],[AX,CE,FO,IG,IW,LS],[AX,CE,FO,IW,LS],[CE,FO,IG,KX,LS,MN],[CE,CI,FO,IW,KX,LS],[M,CE,FO,FT,IW,KX,LS],[CE,FO,FT,IW,KX,LS],[M,BC,CE,FO,KX,LS],[CO,FO,IW,KX,LS],[CE,FO,IW,KX,LI,LS],[CE,FO,FU,IW,KX,LS],[FO,HP,IW,LH,LS],[DN,FO,HP,IW,LS],[CL,FO,IW,LH,LS],[CL,DN,FO,IW,LS],[CL,FO,IW,KX,LS,MF],[DN,FO,HA,IG,KX,LS],[DN,FO,HA,IW,LS,MF],[DN,FO,HA,IG,LS],[BC,DN,FO,HA,LS],[DO,FO,HA,IW,LS],[FO,GU,HA,IW,KX,LS,MD],[DM,FO,HA,KX,LS],[DR,FO,HA,IW,KX,LS,MF],[DR,FO,HA,IW,KX,LS],[EG,FO,HA,IG,KX,MF],[EG,FO,HA,HL,KX,LS],[FO,HA,HO,IW,KX,LS],[EG,FO,HA,IW,KX,LS,MJ],[EG,FO,FR,HA,IW,KX,LS],[EG,FO,HA,KE,KX,LS],[EG,FO,GP,KX,LS],[EL,FO,HA,IW,KX,LS],[FO,HA,IR,KF,KX,LS],[FO,HA,IW,JU,KX,LS,MF],[FO,HA,IW,KC,KX,MF],[Q,FO,HA,IW,KX,MF],[EK,FO,HA,KF,KX,LS],[DD,FO,HA,IW,JU,KX,LS],[Q,DD,FO,HA,IW,KX],[Q,FO,FT,HA,IW,KX,LS],[FO,GS,IW,KX,LS,MF],[DD,FO,GS,IW,KX,LS],[FO,HA,IG,JN,KX,LS],[DD,FO,HA,IW,KX,LU],[FO,HA,IG,KX,LS,LU],[FO,HA,IG,KX,LU],[FO,HA,IW,JQ,KX,MF],[AG,FO,HA,IW,LS],[FO,HA,IW,JQ,LR],[AG,FO,HA,IW,JQ],[AI,CQ,FO,HA,KX,LS],[AI,FO,HA,IG,KX,LS,MF],[AI,FO,HA,IG,KX,MF],[AI,FO,HA,IR,KX,LS,MF],[AI,FO,HA,IR,KX,LS],[AI,DD,FO,HA,IG,KX],[AI,FO,HA,HL,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_3 : LevelN true n50_T 6 n50_d6_3 :=
  levelStep_fast (nl := 173) (nx := n50_x5) (hintZip n50_h 1759 (hintWords 32 102 [0x10007e9f0ffe2f8421f882208822084210884110822084210a041fffffffebffd29fa042847fe10fffffffffffffffabfffabe1fffe1a87f400802fa841107ea,0x21fffe10ffe108421087e1f86a1f843f0fc3f0abe1087fff842ff87e108421087e1f8421fffe1f87e11843f08420103e0a83e01041f0041f084200804110400,0x41003fff8821f844210441104410842110441088410844108421fffffffffffffffffd1f0fc3ffffe1ffc3f0a82108428423ff57c3f5055f57c3f50421f87e1,0x40f8800ffc20083e0003e20882007fffffffffffffffc5417c5f17c5f10be2f8be2f8be2f8be24085f4043ffffffffffffffff07c020541f08801a002108441,0xa3285a5694253042528445197adeb4c1304c1e87a1e87a1e8428084c1188621f7a20984630461e8fa153c15008020015f007e00bc0007c00780000082208000,0x223054a528263044318841104210844308c4110441ad6b5304c1304c11886218862088c110441104410842110c23105a6098c1284a10a021304621882230461,0x49a24293342dffdbf284a168da218863795e56bdbf6ffe6304c1f85016fffffffe82102131bff10aa002be0f8406007ff000021884110442001a6098c118862,0xa129c212942729ca8fa3edfb7f4ffe88fa7e9fffe8fffe9f98c64fd0947fe94ffe94fd2632028084210b5bffb7e13183f0fd080b7edf84c631821fa03ffffe2,0x294fc81004a5084e410bedf8444211a97a4401004010002008020086210c426d28d4bde900840100020943d21027098250942108427130e1118230946509ca7,0x210f42108421084c1087a20843de843d07c021000110421f84420885f0084210bffffffffffffffffffffffffc9ffffffffffff80021000318444190672f7a5,0x280fc3f083e0f83e0ffc20a003f0b42df85bf0b421684294fc1f0841f0840031be0300c0301e90804155411fa4210ffe42057d57421e908128426e84210843d,0x1242100001884213e4110840312048004f9ce41000001407210a9ffc0427c1f07cc601801004211080039d273fdef3908129c26e9ca121c212942721c5ffffff,0xc1fffff188020004252800ad400081210884100042a800a4812107c01ffc41104000086200000010872100000009210ff3881f2bca7f84e708421003e030844,0x84fffff4ffffffc84fa7fffffffffffffffe4213ff213e927c9ffffe427c86f909fffffff9c82209a318c424a5ad7bda9fa53ff884d21084fffe9ffffffffff,0x3e9fbe3f8c7e7630e5614e551547630e9fa7ea51625face559ca729ca5294a729ca749d2213189fa7e96b7e4f8a2289ce711c4d18c7188fe4225294fd3ffffff,0x3fffffe4003e000000003ff07c21f83e7630e7630f18c627630e9fa7ff8fe31fb1273a4e93c4f13a4ff4b0ff49ced69d8c3c6273be27630f18c62f39fe7630ed,0x421085fffffffffffffffffffffffffffffe6318006fc20007ff423edffc9f27ffffffe007c3ffa11f0843ffb7ed6901fffffffffffffffffb5bfffffffffff,0xf804200042108020005f10842108c0]) (hintWords 512 56 [0x125447561618a04824a80a0482a148904d23120905362b0890502a612f44a2a150a984b11557ec02a148a4542a120984826130984c2412090482512090485b,0x2889d21631209c3e2613896a890150aac627120904824120a452270f96c4825121d69e24128944824130984c26130984824125492075b10a05490123084890,0x64b2594c91d320523a642c452c80f8946e37130944c241309448261209582241209c4a24128944a2512095822712a2c48c1128944e1f2d890482412ab95c51,0xb28dec83a1b8dc6e371b8dc5237660decccc1b968b565572b8a25157144a2cb65ab996cb28b2d96bd5e944a2ca650a6c829a28a592c9648a5903a640dec837,0x1d09c4f6a1a8d470b9215a06e37b4c94763ab490076a7540ec76a753aa476a954ae876a7542a4763bb42759b671dae93a511b8dc6e3b1c0e852371b8a45366,0x1b8d920361d0d86e361b0dd9829148e8523714dac6f47480a64c3614b2598cc6633198cc6633198cca3264b438660dc6ebf64b2594c91d324743a1d0a590b1,0x30dbc74cc660dc6e2914c9c6c29148e8536e148a452371b94598cc4c8ed98cc148a6d029201012040201019ea351a8d46a32010080351c0e06e3ab68ded83a,0x6627598cc6633052296633198cc14b307429660a452291c0e2cccc14b305229148a476293f0a4763a148e8536a148a4525114ca0fe51])) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6_4 := [[AI,CA,FO,HA,KX,LS],[FO,HA,IG,KD,KX,LS],[AI,FO,HA,IG,KE,KX,LS],[AI,FO,HA,KE,KX,LS],[AI,FO,HA,IG,LO,LS],[AI,AX,FO,HA,IG,LS],[FO,HA,IW,KX,LS,MG],[FO,FZ,HA,IW,LS],[FO,GU,HA,IW,KX,LS,LZ],[CS,FO,HA,IW,KX,LS,MJ],[FO,HV,IW,KX,LS,ME],[CJ,FO,IW,KX,LS,ME],[CJ,DJ,FO,IW,KX,LS],[CJ,FO,IW,KX,LS,MF],[CJ,DD,FO,IW,KX,LS],[CJ,FO,IG,IW,KX,LS],[M,CJ,FO,IW,KX,LS],[CV,FO,HA,KX,LS],[DJ,FO,HA,IW,KX,LS,ME],[EW,FO,HA,IQ,KX,LS,ME],[EW,FO,HA,IQ,KX,LS],[DD,FO,HA,IW,KX,LS,ME],[FO,HA,IG,IW,KX,LS,ME],[FO,HA,IG,IW,KX,ME],[M,FO,HA,IW,KX,ME],[FO,HA,IQ,IW,KX,LS,ME],[FO,HA,IQ,KX,LS,ME],[FO,HA,IQ,KX,LS],[BD,FO,HA,KX,LS,ME],[DK,FO,HA,IW,KX,LS,MF],[DD,EW,HA,IW,KX,LS,MF],[EW,FO,HA,IR,KX,LS,MF],[EW,FO,HA,IR,KX,LS],[R,EW,FO,HA,IW,LS,MF],[DD,FO,HA,IW,KX,LE,LS],[DD,EW,FB,FO,HA,IW,LS],[R,DD,EW,FO,HA,IW,LS],[EW,FO,HA,HU,IW,LS],[EW,HA,HU,IW,LS],[EW,FO,HA,IW,LS,MJ],[FO,HA,IG,IW,JZ,KX,LS],[FO,HA,IW,JZ,KX,LS],[M,EW,FO,HA,IG,KX,LS],[M,FA,FO,HA,IW,KX,LS],[FA,FO,HA,IW,KX,LS],[EW,FO,FU,HA,IW,LS],[AU,FO,HA,IW,LS,MA],[FO,HA,IG,IW,KX,LS,MA],[FO,HA,IS,KX,LS],[CZ,FO,HA,IG,IW,KX,MF],[M,CZ,FO,HA,IW,KX,MF],[CZ,FO,HA,IR,IW,KX,LS],[CZ,FO,HA,IR,KX,LS],[CZ,EK,FO,HA,IW,KX,LS],[CZ,DD,FO,HA,IG,IW,KX],[M,CZ,DD,FO,HA,IW,KX],[AU,CZ,FO,HA,IG,LS],[FO,HA,IG,IW,JO,KX,LS],[M,CZ,FO,HA,IG,KX,LS],[M,DA,FO,HA,IW,KX,LS],[CG,FO,IW,KX,LS,MF],[DI,FO,HA,IW,KX,LS,MF],[DI,FO,HA,IW,KX,LS],[DI,FO,HA,IW,KX,MF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_4 : LevelN true n50_T 6 n50_d6_4 :=
  levelStep_fast (nl := 173) (nx := n50_x5) (hintZip n50_h 1309 (hintWords 32 102 [0x3ff37fe8ffffffffff37fe80841f0001f00000f801ff980607c06ffffff80c8f843f26c9bfffe631bff37cdff90df37d1f07c1ffffe00241ff8000fffff31bff,0x2709825094210842729ca129c2129427600e13002a09505094e72909d210a42d495210c4094840808412a9f320dff9bff4193ffffe932528087fff992647d06,0xab5ade50a52110002297ff284a129565594a54a5214ffe14a40200842284a129463297a5e94a54a5284a3e84a4aa2a94a52c7d1884218c342102bef5450f484,0x290fc290aca10d6a108434a7c211002108421087f4a0c401084b28015a80a1024200000509422154a02a409083e00d28000043114250800002caf2a522114ab,0x9fffc3ff87e1ffd08f87fffffff693fff94eb4b4a559ca7294250942509c4c394e728c25194270982509c21084220982908434a07e909435084220802108421,0x9f49124fffe82102d213e4fffe92109f4912b7912427c94a2c84210a4490444a529fffe94aca9f94843ffff10a94484895bfed210425bfffffffffffffffda4,0x11f0ffe007fff07c112bc403d3ff2808422484f93ff213ff213e4fd286225244a5a427cc4204c6098c141081f8501084216909ffffff098c1f87e8404846909f,0x1655aca9596ab5aca5594bf00802000421004010040114aa108bf288424d40210bbdf9fe08ffe7208bf7a7ff3940007ffff8000ffc1fffc84f8001ffc3f0ffe8,0xa909bbf2fd3fffca459be1fa4a1285340f402ffe943a43f0a7e5f94a94fc0a503e05012a0015f5ad695afbd4a529effbfea7a9f940550125015402abbf2f565,0x3e95bd012952133c29fbc2a505f57bd4f5ad2bfafe0003e0017e5014ab4817f02ce74ffe94d29439085293a509561094a1e90026102929c81f8505f913f39087,0xef2d425793fff8000003e4203e0083e1080010029f2d420f8425787e323d34ffffffbd64214c4204c5098c129081284a1084210108d2ac0509801504a828484,0xe73908420a8d3809f89c4421042380eaa01a1034016b0e7388e21044110800003e5f949f0fc894bca80fd34a7e9ffffefffc2139ffffffff0fcdf37df418fff,0xf001f405000f81a2008000000217fe20108c7bd8c6b582008070104401c4f39c6d1b47f88c7188c671104401c05ef4a14a42129427]) (hintWords 512 56 [0x6632592cc1d330743a1d331996c6633c74cfb833d9ecc664a8522914b3053711d332d6cc64b2599701d0a5996e14d2198cc4cb513a996633198d369a6598d2,0x3f32592d61b8a4525a648e9923a1532590c8640a4522964b2592c9bb5d192c9648a590c91d32594c9b9dc850c9148a2ea242ddd2e77266332df7148331996d,0x51df2f97b975ec757a1d0a47429148ec7629bcdd45229148a4525196de0ff789632d969057168a25164b2452c8148e9914a14b25927ebb8e45229a4cacfc38,0x6432192c91c0e0b5821d0e876291d0e86b311d4c06e351be0702a3201025e3d6ea4300c96e37300c964b26ec90148a592dcc036db6dabfdf9b0d8beb61aea3,0x1851b8de9b4c1d3247584652c5938164b2708c9c1b2452c8])) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6_5 := [[DI,FO,HA,IW,KX],[FE,FO,HA,IR,KX,MF],[BE,FE,HA,KX,LS,MF],[FE,HA,IW,KS,KX,LS,MF],[FO,HA,HT,IW,KX,LS],[FB,FO,HA,IW,KX,LS,MF],[FB,FO,HA,IW,LS,MF],[BE,DD,FO,HA,KX,LS],[DD,FO,HA,IW,KS,KX,LS],[BE,DD,HA,KX,LS,MF],[DD,HA,IW,KS,KX,LS,MF],[HA,HL,IW,KX,LS,MF],[BN,HA,IW,KX,LS,MF],[BZ,FO,HA,IW,KX,LS,MF],[FO,HA,IW,KX,LS,MK],[CB,FO,HA,IW,KX,LS],[FO,HA,IW,JG,KX,LS,MF],[FO,HA,IW,KX,LW,MF],[FO,HA,IW,JI,KX,MF],[FO,HA,IW,KX,LS,ML],[BY,FO,HA,IW,KX,LS],[AU,FO,GU,HA,IW,LS,MF],[FO,GU,HA,IG,IW,KX,MF],[M,FO,GU,HA,IW,KX,MF],[FO,GU,HA,IR,KX,LS],[BV,FO,HA,IW,KX,LS,MF],[I,FO,HA,IR,KX,LS],[BU,FO,HA,IW,KX,LS,MF],[FO,GZ,HA,IG,IW,KX,MF],[M,FO,GZ,HA,IW,KX,MF],[FO,GZ,HA,IR,KX,LS],[FO,HA,IX,KX,LS,MF],[FO,HA,IU,KX,LS,MF],[FO,HA,IW,KU,KX,LS,MF],[B,FO,HA,IG,IW,KX,MF],[B,FO,HA,IR,KX,LS],[BI,FO,HA,IW,KX,LS,MF],[FO,HA,ID,IG,KX,MF],[BE,FO,HA,ID,KX,LS,MF],[FO,HA,IW,KX,LX,MF],[FO,HA,IW,JD,KX,MF],[FO,HA,IW,KX,LS,MH],[FO,HA,IW,JE,KX,LS,MF],[FO,HA,IW,JE,KX,LS],[AU,FO,HA,IG,KX,LS,MF],[AU,FO,HA,IG,KX,MF],[AU,FO,HA,IR,KX,LS,MF],[AU,FO,HA,IR,KX,LS],[R,AU,FO,HA,IW,LS,MF],[D,AU,FO,HA,IW,LS,MF],[AX,FO,HA,IW,KX,LS,MF],[AX,FO,HA,IW,LS,MF],[M,FO,HA,IG,KX,MF],[BE,FO,HA,IG,KX,LS,MF],[R,FO,HA,IG,IW,KX,MF],[FO,HA,IG,IW,KE,KX,MF],[FO,HA,IG,IW,LO,MF],[AX,FO,HA,IG,IW,KX,MF],[AX,FO,HA,IG,IW,MF],[FO,HA,IG,IR,KX,MF],[BE,FO,HA,IG,KX,MF],[FO,HA,IG,IW,KS,KX,MF],[D,FO,HA,IG,IW,KX,MF],[FT,HA,IW,KX,LS,MF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_5 : LevelN true n50_T 6 n50_d6_5 :=
  levelStep_fast (nl := 173) (nx := n50_x5) (hintZip n50_h 1116 (hintWords 32 102 [0xbde9429e87a7ef7bf2f42ce943d1049d13fbf213e4f901ff91b4f81ad6800007c1fffc1f211ed7b4401004010002008020086210c427bdef6d28d0084010002,0x11bf203e72bcbd1948020000f8129003ff0000000084ffc1f6801ff800c481200340d6b0a0280e7380e0034008800729ca739ca72a5a789c84293fde9087,0x202900109c02213a421524490862049f290812000028126a908510aa0004c00ffe108007380006d4000803ff9c26000e03800050020081bf001a00148449004,0x24fffa42908a20484e8080e801d39c0c483e0013e109ce21000001083212a427c8427c81f808021082002a421528ffc0df800000000090872f7a50a5202040a,0x812008021ca969c8428428084280843f210280842108420004010003f2253fffd21f9421ffcb1ffc1d0909d2f4850f401094810f41d2109d211642a489210c4,0x3ed68084090042100001095211492248431024f80840fc0401084000010909f0843f2103f0fc2108424204010003ffd4a9fd48428424090810840427c9f20481,0x842912421084f9484690841529f21121fd3ffffffffffff27ce7ffffffb7e120424204210109f27c9f09024013ffffe24274842a7e551095211492348431024,0x3ff79fff27fe5210e62ffa4f87ffffffd254df0ffe509434a1ca01529ff948c6ffff2109d210b5254843102521024000052d18c627e94b49f294e710a9121164,0xa72b3e729cbf498e421589fffe5abfed4b7ff296bf635a739bb5e9821a5288f909f084df0a101f801fffd3f7fc84fb49ffd3fffffe73d294a7ffffffffffcff,0x3ff4fffff93ffffffffffffffffff9cfffffeffffe7ffff411fff4fde721ffffffe1213fff90fffec84213e4f93ff2109f627e90a4cd0ffe50942739fe767e27,0x210842049f210c401084027ffffce9fffe9fa69fffffffffffffe94fffff213ffffd3ffffffffe94fffe427fffffffffa7fffffffffce7ffffffffff]) (hintWords 512 56 [0xc60e97e90c623d1e3bc4e2f1187c5e1b1589c461f0c361b8d86e361b8dd4c371b8dc6e377233132cc210f1985a4c944b4e366b89c2cc663313385148dc6e29,0x7298724c9ca0e726391ae4874351a8e4738ac88e46a39c80d46e37210dc6e371b90b1e371b8dc6a371b8a46f4e1b10b1f8d1d29920371ae3b1a371a8d4fe3b,0x3098736e9660dc6e37a80db3837740a4eb9b1b8dceb4f6b3973398c8e6b2b94cd0ec7635148a732391a8e46b98729872ed672e2f20351b8df2c35148a59395,0x148dc5237a98db3c371b8dcea371b8dede373a8dea436cb8dc6ed6cb8ddca3567e746e371bb946ee61bb586e371b8d9cae5728e86e37a88d86a291b8dc6d95,0x1be606e35d10d46e42211873d9d1b2406c9066330a2511b8df42351a8d46e291a8df419f1b8dc6e371b8dc7638])) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6_6 := [[FO,HA,IW,KP,KX,LS,MF],[M,FO,FT,HA,IW,KX,MF],[M,FT,HA,IW,KX,MF],[M,FI,HA,IW,KX,MF],[M,FO,HA,IW,KP,KX,MF],[M,FO,HA,IR,KX,MF],[M,BE,FO,HA,KX,MF],[M,FO,HA,IW,KS,KX,MF],[FO,GP,IW,KX,LS,MF],[FO,HA,IF,IW,KX,LS,MF],[FO,HA,IT,IW,KX,LS,MF],[FO,HA,IT,IW,KX,LS],[AV,FO,HA,IW,KX,LS,MF],[AV,FO,HA,IW,LS,MF],[FO,HA,IR,KX,LS,MO],[BE,FO,HA,IR,KX,LS,MF],[BE,FO,HA,IR,KX,LS],[FO,HA,IR,IW,KS,KX,LS],[D,FO,HA,IR,IW,KX,LS],[AV,FO,HA,IW,LS],[FO,HA,IR,LP,LS,MF],[AV,FO,HA,IR,KX,LS,MF],[AV,FO,HA,IR,LS,MF],[FO,HA,IR,KS,KX,LS,MF],[FO,HA,IR,KS,KX,LS],[D,FO,HA,IR,KX,LS],[FO,HA,IR,KE,KX,LS],[FO,HA,IR,LP,LS],[AV,FO,HA,IR,KX,LS],[AV,FO,HA,IR,LS],[R,FO,HA,IR,KX,LS],[FO,HA,IW,KW,KX,LS,MF],[FO,HA,IW,KT,KX,LS,MF],[C,BE,FO,HA,KX,LS],[C,FO,HA,IW,KS,KX,LS],[FO,GO,IW,KX,LS,MF],[FO,HA,IE,IW,KX,LS,MF],[BE,FO,HB,KX,LS,MF],[BE,FO,GO,KX,LS,MF],[BE,FO,HA,IE,KX,LS,MF],[BE,FO,HA,KX,LU,MF],[BE,FO,HA,KO,KX,LS,MF],[BE,FO,HA,KS,KX,LS,MF],[FU,HA,IW,KX,LS,MF],[FO,HA,IZ,KX,LS,MF],[FO,HA,IS,KX,LS,MF],[DD,FO,GY,IW,KX,LS],[FO,GY,IG,IW,KX,LS],[M,FO,GY,IW,KX,LS],[E,FB,FO,HA,IW,LS],[DD,DI,FO,HA,IW,KX],[E,DD,FB,FO,HA,IW],[FO,GQ,HA,IW,KX,LS],[E,HA,HL,IW,KX,LS],[E,BZ,FO,HA,IW,KX,LS],[FO,GV,HA,IW,KX,LS],[E,FO,HA,HY,IW,KX,LS],[E,BV,FO,HA,IW,KX,LS],[E,AX,FO,HA,IW,KX,LS],[E,AX,FO,HA,IW,LS],[E,FT,HA,IW,KX,LS],[E,FO,HA,IW,KP,KX,LS],[E,FU,HA,IW,KX,LS],[FB,FO,FU,HA,IW,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_6 : LevelN true n50_T 6 n50_d6_6 :=
  levelStep_fast (nl := 173) (nx := n50_x5) (hintZip n50_h 1315 (hintWords 32 102 [0x2009ce701c0000011001246d284fffe921084f9084f909fffc9ffffe42109f2109f21089f9084fd3e427fe4f928421084213e4a13e4fffe2a108479085224df,0x1bf284a16b5bf6b7fff97e56fdbff97e549bfff90856108427da721025ef4a4210660b4a1284e7ffc2700a91fb4e4f90e72a5a7210a061c0752409081a00b580,0xaf287e1f93e44ffe94b5bffb53f07c0da35a0f83f4a07e4f93e6fffff213e1fa108f842001a84fffedf901f213e427fe46b5a0210240001f6a7e90a4cd0b7ff,0x3fffa7fff909f693edffffffb7ff6ffff6a0280ffed6b7ed6fffffa4c131825094210842d6b5a13182a095050acab29825598212942b2acbff95e127c9ff87e1,0xc030020083e10840100008003ff00000213e4ffc81200802109f213e427fff0fc200202808000f83fff909f4fda9fb5bffb7e80a02d6b7ed6fffffffedfb7ff,0x1a6f9828407ffffdad6b7e6307ff30501407fffffe8f909f084df0a101f801f6b5ad304c1f98c80a0284051f084210b5ad6fffff84c60fc2842020213e0f83e6,0x4400ffc00f901f21124f900401004ffc84274842a4c4274842a7e46908d6fffff909f2048d2048827c80224c1318280a0210842d6b5a13183f0a1080b5ad,0x3e4227ff07fe0024000000000280003e007c1fffc1f0029ffa7e9fffffffffffd3f40011ffffe007ca9ffda420480fd40052409083e00ffe0080200000007c00,0x9f6b4a4204802108000084f9085491242189f27ca4203e02008420000210842148421fe7210c43908439ce427ffff909f2113f213e4f9084fd29f27c9ffffe9,0x84f903f21144a9024090241100409081f87e152821ad4212102108421fd3e1088010ffff10882208000004252800ad400083e10884121084f90854912421881,0x3bd28483087e41968110bf409c0200000781bf07ce7f83e007fe73805f7800f7800d034001080000847000edffff18fd8f39c006fd3f503e5897e039ca739481,0xa521c853a8a521c84fb440f9c113ffbdff7bdff4840949d2853d087a4197a1e89fd0f7a22d545292a439c4d6b7ff6b7f4002b5085ad507f40b5bffb5a721025,0x1ce739d2749ca501ce0014ab39ce7280bf390873908521087217e527c864a8a4210812108d21d9f3fe2cf85290a83f2a0b109ce539ca539caa]) (hintWords 512 56 [0x1ae91d2373f8eb4da53ae906fa01b9d6ad32c98e746391c8e73e391a8d452291a8dc6e351a9446a371b8dc71551b1f86e29ce0e06c7e1b8d86e38aa0d8b59c,0xd66ac7239d50e7539f1c8e46a3a1d0e474391c909d2371b8e472391d0e4735799e647235738d46a35660dd9837210f13299289446e7e1aea06a3a1ae9c6a35,0x1ced367b2d8b28723ac10e4737aad8ec763a148a472391d0e8743aad0ec75b01dea8723973ebc763bd48e46a39148a6b3351d6bb4837d00df5d589a6b75439,0x1a8d46a352110b51a13090b6ba71a8d46a353090884994826520a65326532994c9fc6a351a90b51a130e9c6a3513b9c72371a8f34a35d30e6f75d9b0ec535c,0x3a98578e35e2f1dcbc5e2f1dabc5e2f08040db9007038db90080402010080402009c502a120905228138904e3a1b8f06a351ae6878391e0ec79b648168a27e,0xea42761d4ea75])) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6_7 := [[DD,FO,HA,IW,JG,KX,LS],[DD,FO,HA,IW,KX,LW],[FO,HA,HD,IW,KX,LS],[AU,DD,FO,GU,HA,IW,LS],[M,DD,FO,GU,HA,IW,KX],[DP,FO,HA,IW,KX,LS],[DD,FO,HA,IW,KX,LX],[AU,DD,FO,HA,IG,KX],[J,FO,HA,HL,IW,KX,LS],[J,FO,HA,IW,KX,LS],[FO,GM,HA,IW,KX,LS],[DE,FO,HA,IW,KX,LS],[FO,HA,IW,KI,KX,LS],[FO,HA,HE,HU,IW,KX,LS],[FO,HA,HR,HU,IW,KX,LS],[K,FO,HA,HU,IW,KX,LS],[K,FO,HA,IW,KX,LS],[AU,FO,HA,HU,IW,LS],[FO,HA,HU,IG,IW,KX,LS],[M,FO,HA,HU,IW,KX,LS],[FM,FO,HA,IW,KX,LS,MJ],[DG,FO,HA,IW,KX,LS,MJ],[DG,FO,HA,IW,KX,LS],[AU,FO,HA,IW,LS,MJ],[FO,HA,IG,IW,KX,MJ],[M,FO,HA,IW,KX,MJ],[FO,HA,IV,IW,KX,LS,MJ],[FO,GK,HA,IW,KX,LS],[EN,FO,GU,HA,IW,LS],[AU,FO,GU,HA,IG,LS],[FO,HA,IW,KL,KX,LS],[FO,GW,HA,IW,KX,LS],[FO,HA,HG,HY,KX,LS],[FO,HA,HG,KX,LS],[AR,FO,HA,HY,KX,LS],[EY,FO,HA,IW,LS],[AW,FO,HA,IW,LS],[I,FI,FO,HA,IW,KX,LS],[P,FO,HA,IW,KX,LS],[AN,FO,HA,IG,KX,LS],[FO,HA,IW,JW,KX,LS],[FO,FS,HA,IW,KX,LS],[FO,GE,HA,IW,KX,LS],[EN,FO,HA,IG,KX,LS],[R,EN,FO,HA,IW,LS],[DF,FO,HA,IW,KX,LS,LX],[DF,FO,HA,IW,KX,LS],[FO,HA,IG,KX,LS,LX],[FO,HA,IW,KH,KX,LS],[FO,HA,IG,KX,LN,LS],[AU,FO,HA,IG,KE,KX,LS],[AU,AX,FO,HA,IG,LS],[R,AU,FO,HA,IG,LS],[AU,FO,FU,HA,IW,LS],[FO,HA,IW,KE,LO,LS],[AX,FO,HA,IW,KE,KX,LS],[AX,FO,HA,IW,KE,LS],[FO,HA,IW,JT,KE,KX,LS],[R,FO,HA,IW,KE,KX,LS],[FO,GR,IG,IW,KX,LS],[AL,AX,FO,HA,IW,KX,LS],[AL,AX,FO,HA,IW,LS],[FI,FO,HA,IG,KX,LS],[FO,HA,IG,KP,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_7 : LevelN true n50_T 6 n50_d6_7 :=
  levelStep_fast (nl := 173) (nx := n50_x5) (hintZip n50_h 1606 (hintWords 32 102 [0x294390870b7aceb4a1af42129422010acffca10fe25ffe3fef484397bd677a5083a1e9fbde83a50955d0f400e9020efcff0084007c00056a007c21210b529ea5,0x8009ce0000073809ff90852748120c8121065210e4010046fc1f3810169ce7fd0e73d3e739cff39fe7fffe73ffe738854a7dab2b5a54a4a5211ad39dadffe94,0x224f83bfff501eafa907c1d4812008484397bd28044018012848139ce700000400080108001c84397bd28402084a50909ff819100484397bd285290102050405,0x1f5f4ff42421ff43d07d2978029fffe10fd495283f0a5210a82af87bdfad6b5ac45588bff909ff809ffffe42149d20489204841948439004e93fffffe7077bd,0x26f87e1ffc3f0a941f85414abff57d6b5afbd5afebffffff83e021000000e421ca0eb3a028409084a02a820213e02104bef54f2100aeb088fa42befc9d203af,0x872f4850a4010948139c1d8f41de9084fa4815f43dea8812102121021f93e90fd642108521081204842043ff8421485650842421c21084210ffff4a421f8429,0xa109ba10ffa108424087a108421085410843d487bd087bf09c210843ff8421f84210ffe1407e1f87e137fe9f894252fe2589221085da88a82885de88a56b024,0x10142028f8426098210341f07c1f098c6007e1020010341f07c1f6b520681bf003e00a000081a0f83e10b41f08001087a4204a4e8421084240843d0f7a1e9081,0x231280aa044a02a800882204812a0162502cab2acab2aca5594ab280a0f83e0f83e0ffc00003e00001f07c00f800007fe60341f07fffffcc1304c6098c1fb428,0xdfffffffa11ff93e4fffe637fe10b5a027fe42149d204832048521c802108141be2244860982509421084318c6213182a095050acab284a6084a50acab2c631,0x3e637fe1ffffffffff090872f4850a520204012942738007398c7210e5ef4a11002129424214a1080a828084390872f7a510401284a139ca5084210150507cc6,0x8421c87a90e439ce7213e727fe420007210e50759d014204842528484f9084111ab6a7ff4ffe739d3ff94bf5ad6a5afe75fcffffd3ffffffffffffffffffc84,0x21f9c2739cfffa0e7a9ce10fce73fcffffc213ffe7f9d1ffffe421ce121ce73fcff39ce7085073fffff9cfffa0a421cbd21409200c00942509ce7381a004400,0x10841ca729ce539ca641cbd29ce7630e9ef7e667cdf304c63051fe87a139fff0843f09be8421073fea10843ffabe52ad673fd6b5fd6739ffff9fe7fffe73fce7,0xa82a021094e729d0739ca7395452f4e5087e1f87e152821ad4210842108421fd3e1088010843f39491390e439ca0effe7630ff304c6304a1284e70843f09be8,0x21084210e739ce7084fff9ffffa3e631be4f93e637fff26c9fffcc6ffc8461d9f3843f4210839d876319f384c60a83f]) (hintWords 512 56 [0xdee1f7c28deeef0cf471b8f79bb6cbcd78d9beaf1e6d979bcefebc2ddf976281b8dd78954aaf164b21a8e0b4291496870b9786eb72b2dc6eb73b81c2150a85,0x5d0ed50a75d0ed50a73fae876a75d71d95c45971d658bdeb2593c66471b87c5e13f9f9c464f070efd7e71565c4593359bc0c33ef87c2e0f01f2f77c3dc51bf,0x148a59229e48a45229148a45229e40a452c8640dc6e51148a592c9148a452293f0a592c9148a6bd384c98598d068a992093663453a90482413a3b53aa0763b,0xe71032ab15932593cb6433d919758b239ac9e53206ac96e72193cce4b279b96148a707ccb00a6beb22d72c80402010080a320103963a28f28743ae30a452c9,0xce32052c858b31987e148a452cc14b259229149d4ea753a8905424120a451b09d5c6e3626e37074dc6e3707561211d73475])) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6_8 := [[FO,GB,HA,IW,KX,LS],[AX,FO,GB,HA,IW,LS],[AX,EM,FO,HA,IW,LS],[BG,FO,HA,KX,LS],[FO,FT,HA,IW,KP,KX,LS],[EZ,FO,FT,HA,IW,KX,LS],[R,FO,FT,HA,IW,KX,LS],[FI,FO,HA,IW,KP,KX,LS],[M,CF,FO,IW,KX,LS],[M,FO,HA,IW,KX,LJ,LS],[FO,HA,IW,KX,LJ,LS],[M,FO,FU,HA,IW,KX,LS],[FO,HN,IW,KX,LS],[R,U,FO,HA,IW,LS],[EJ,FO,FU,HA,IW,KX,LS],[AU,FQ,HA,IG,MJ,MP],[AU,FQ,HA,IV,LS,MJ,MP],[AU,FQ,HA,KL,LS,MP],[AX,FQ,HA,LN,LS,MP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6_8 : LevelN true n50_T 6 n50_d6_8 :=
  levelStep_fast (nl := 173) (nx := n50_x5) (hintZip n50_h 327 (hintWords 32 102 [0x22889c843a4e74c5088b5ad6abe739ce13a42a09ca829c2529ce75aca729ce739ce149c212942af94ab39ce72acab39c84387a7e98a70d7a1094a129ca0000a5,0x843f49d2d43d09425094a52801f2749f07c210fe81ffc2a0d421088200842108be92fcbdf9545394e4390a0efca5ff4b401c8439c843a0e789c843a4e74fe28,0x1dffba4e73bffffffffbbeefffe909d6749cfff9cff4ffe52b16739cff557ff8c7eaad540883e08d41150231046208c620f82a0503ff053ea503ec22cff21c9d,0x1ffffff73bee73bfffffeefbbee]) (hintWords 512 56 [0x8743b9b0f8701e1d0ee3c3e1c0703f16210e877121f0e87c361b0d87434804020100805b2d96cb65b2da4d288d1c2e485cf1389c5027e790884422158ceb3c])) n50_cfg n50_l5 n50_len5 rfl (by decide +kernel)
def n50_d6 : List (List Nat) := (((n50_d6_0 ++ n50_d6_1) ++ (n50_d6_2 ++ n50_d6_3)) ++ ((n50_d6_4 ++ n50_d6_5) ++ (n50_d6_6 ++ (n50_d6_7 ++ n50_d6_8))))
theorem n50_l6 : LevelN true n50_T 6 n50_d6 := (LevelN_append (LevelN_append (LevelN_append n50_l6_0 n50_l6_1) (LevelN_append n50_l6_2 n50_l6_3)) (LevelN_append (LevelN_append n50_l6_4 n50_l6_5) (LevelN_append n50_l6_6 (LevelN_append n50_l6_7 n50_l6_8))))
def n50_x6 := toC16 n50_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len6 : 531 = n50_d6.length := by decide +kernel
def n50_d7_0 := [[CE,FO,IW,KX,LS],[EG,FO,HA,IW,KX,LS],[CS,FO,HA,IW,KX,LS],[FE,FO,HA,IW,KX,LS],[FO,HA,IW,KX,LS,MF],[DD,FO,HA,IW,KX,LS],[FO,HA,IG,IW,KX,LS],[M,FO,HA,IW,KX,LS],[AX,FQ,HA,IW,LS,MP],[AY,FQ,HA,IW,LS,MP],[EF,FO,HA,IW,KX,LS],[DN,FQ,HA,IW,LS,MP],[CE,EH,FO,IW,KX,LS],[CS,EH,FO,HA,KX,LS],[EH,FO,HA,IW,KX,LS,MF],[EH,FO,HA,IG,KX,LS],[FO,HA,IW,KX,LS,LV],[FO,HA,II,IW,KX,LS],[AH,FQ,HA,IW,LS,MP],[AJ,CE,FO,IW,KX,LS],[AJ,CS,FO,HA,KX,LS],[AJ,FO,HA,IW,KX,LS,MF],[AJ,DD,FO,HA,IW,KX,LS],[AJ,FO,HA,IG,KX,LS],[N,FO,HA,IW,KX,LS],[G,FO,HA,IW,KX,LS],[CE,FF,FO,IW,KX,LS],[FF,FO,HA,IW,KX,LS,MF],[FF,FO,HA,IW,KX,MF],[DD,FF,FO,HA,IW,KX],[FO,HA,IH,IW,KX,LS],[FG,FO,HA,IW,KX,LS],[F,CE,FO,IW,KX,LS],[F,DD,FO,HA,IW,KX],[F,M,FO,HA,IW,KX,LS],[CE,FQ,IW,KX,LS,MF,MP],[CE,DD,FQ,IW,KX,LS,MP],[CE,FQ,IG,IW,KX,LS,MP],[M,CE,FQ,IW,KX,LS,MP],[FO,FQ,HA,IR,KX,LS,MP],[FQ,HA,IG,IW,KX,MF,MP],[M,FQ,HA,IW,KX,MF,MP],[FQ,HA,IR,IW,KX,LS,MF,MP],[FQ,HA,IR,KX,LS,MF,MP],[FQ,HA,IR,KX,LS,MP],[BE,FQ,HA,KX,LS,MF,MP],[FB,FO,FQ,HA,IW,LS,MP],[FB,FQ,HA,IW,LS,MP],[FQ,HA,IW,KE,KX,LS,MP],[AX,FO,FQ,HA,IW,LS,MP],[FQ,FT,HA,IW,KX,LS,MP],[CE,FO,FQ,IW,KX,LS,MF],[CE,DD,FO,FQ,IW,KX,LS],[CE,FO,FQ,IG,IW,KX,LS],[M,CE,FO,FQ,IW,KX,LS],[DN,FO,FQ,HA,IW,LS],[FO,FQ,HA,IW,KX,LS,MD],[FO,FP,HA,IW,KX,LS,MF],[FO,FQ,HA,IG,IW,KX,MF],[M,FO,FQ,HA,IW,KX,MF],[FO,FQ,HA,IR,IW,KX,LS,MF],[FO,FQ,HA,IR,KX,LS,MF],[FO,FQ,HA,IR,KX,LS],[BE,FO,FQ,HA,KX,LS,MF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l7_0 : LevelN true n50_T 7 n50_d7_0 :=
  levelStep_fast (nl := 531) (nx := n50_x6) (hintZip n50_h 4127 (hintWords 32 102 [0x213046218862188c1308c330c221882c3182d3183f598c60fea631826307e8304c1fa0c1304661555557ffffaab557c7f1a8751d07f1fd5f5294a57d5f57fff,0x6c1352d49826098260a0280a02808421080601806019866300c1a040800586305a630566306a6304c60a0260a0260a4c06a5a969826304c1304411044110428,0x2206300c00c8c1b00300c0300fe007c0039ce73b18769ced3b04711cf11445161d8260d8339c4310c43108621318759d87a9d67331874b0c7fa98261fe860987,0xe7180601fc008800c61feb61d87fd58759ccc61d2c31d4061d0061fec00c64abd64a917f6108cdfd3f31124ffccd67c84fb3edfb50051104501842022088220,0x1863fd663983fa98e6098c138581404e10842130501404c161d9f61d273a43b318c130466f98c1f8508404e739ced6318769ced3818789ce08822060d8c030e0,0x1d9cba59965842318631886098260b0840a028084210b584f9189ffd213183f0a1080a4c4598c4a98c43182809888098833189f3188739ce63982c31b6609cc1,0x1ce738621885f18c5216a4e141cece5d2ccb32ccb2ecc9cece5d2ccb3a96a50741d2741d9765d9765ce739d8c6318fff1896b527420e7672e96659966597664e,0x59be4e739ce1304c1384e110441384210858710d8719ce2088c118443105863fd663983fa98e6098c1404c1404c1188c1188c114b5213a0e93a0ecbb2ecbb2e,0x630fc61188611886110441104410fc21f846810c2a0fc2308863109d077e0e841d9765d9765ce739c310c42f8c621886270a0e7672e166f9be6f97660e7672e,0x401004010c2218826098260982108423308261182d304c6098260a02109823300c1307663043f7bffff87ff0fc3f08c4310c4310c2218c3f18c3f18c2a18c35,0x260983f3182108421d9826304427e1f8dfd21499a16ffedf88220800d1b443100031ffe33103f20cc30b0641106c13c6f1ce601c403f806d6b5a20882208820,0x1a42352f7a5a94b7ff313e418fed27c8348de368d23ffc7ff8fed6fda6318c13183f0a0280a021404260b7fffb7fffffe609be60fc3f420263182d3183f304c6,0xcc61d2c31cec61e273c6318c5875310c61d8767d8749ce368d2361c6cfb0c7fc47188c63257eb2548b4b4844ef6949898270cdda5244938d4a52947d444115f,0x14218be218b52d4bffffe5ad4b3fcff3accb3fcff1fc7ffffe3f2d6a58fe3f8ce7f2ccb32ccb32ccb39ce732ccb2739cec3b12c3a4e74b187fad8761ff561d67,0x3e010be01a40310c4310c42108461084317c637fdffffffffffffffc62188621886310c6217c5f13c5f17fe2ffc7f17c6317c63128631546317c631886218862,0x30fc27e9327ff37fffe7c5f17c0068da21880018dad18c82f906318bec193e41b1e378e7300e201fc036a5e9100401004000802008021884310b8d03780483e0,0x3ffdff9bffd3f4effcdef7f47cc6fff7ffb79f680031344000c621270d6bdedc19290278607c4268dac38c7f68cef39c600007100c001b0e318c5f68d871084f,0x19fa7d8f1bc613183408d080b3e60a7e60acc60d4c6098c1404c1404c1198c1f98c1fa79f4a7fc49b9c37fe8fa3e849be8470dcffffcfa7ffff0dfff0dffffe8,0x1af68bff609e278be268d9f1fc4310c4310c4310862133e3fe3ecfac63ffc6bf9863ffc66ffc43ffc43fb043f8c43fb3ff630c1f98260982c0fc280a0210842d,0x26c9b26c9b26027e736327f7bffffffeffbfe3f886310c4310c4317c7f50c62a8c62a0c62f8c62188621886217c5f13c4f17c5f1c4431285f10c4cffd8cffd8f,0x1af68a7300802008020318000802008021884310be39cc531526298c5314c4398a6314e679cf0c9cd9f9b6736cdac9cd829ce229cc133b2609cc431fe739ce6c,0xc60982337cc60d0234202d39da239c020080039c40100431086211ce73b587630e2388e3608ec130ec39d873b0ec380e238d8061d87db1873be737d3f39fdaf,0x1935cc62fcd6234c62fccc2fcc62fcc621cc621cd826b5ad3182d307e6098c1618c1698c1598c1a98c1318280a0280a021084260a0280982d68e8d1bc6f18466,0x6217c5f13c4f17c5f1fc5f18d4318aa318a8318be318862188621894218be218b939f3939f1ef7bc539f04f13c5f17c6398e62188621886218843109931cff3,0xc420c84d9086211ed7b4401004010002008020086210c42e701ce01a0680021007c00c431346218c421084c1084317c63fbdfffd3ff7bdef18c431886218862,0x1c27080000c401004310be007fe0fb81f03a94003e00000200c02008620004e138420008d211a4a5084c11e4613e411044a10844938430484da48409104611a4,0x1c0739ce77dce77ddf709c077ddffb9dffb9ce77ffffffee7080e739ce739ce7384300a9f003e000c4010c400000210bff003ff001c0fb862000001000210002,0x3ffe33fff885304fff003ff000dff800007c13ffc1ffcc1fffc1f07c1f018000027305adf07c1f77c0efb800f000efffee73bfffffee739c2701df77ddf739c2,0x3ffb5adfb5adfb5bffb7edfffc16b3a73ffe769dadfb4ed6b4dbfb5adffdb9f7b5b6b5bf6b4e7ffced6fdad61dad6b72d3b5acce7ffffffffffc42a739cb5b9c,0x3f6b7c16b0273ffe769dadfb4ed6b4e16ffec0fdbf6fffffffed6fc1df742d67420e841c077ddeb59de779ce739df9fff3fffe09dad39fe7f9c26e9826eb7ed6,0x19c8259966599665996739ce659967e0033e007c000030007c00c0000f8180f83e00000004be0903e0ffc00cff200001f0017f00172ccb36fdadffdad6fdad6,0x1785cb32c8193703e310256b4b3ffe40001802b020070019765c007c0003013fcc60100060001a9025f003f2d6a5906419066590641806000fff009681207c1f,0x13980d3b4fe310256b4b3ffe5c2039d9cb800f801ff80dfb7e6300b8cfb1264990a42b18c7ff8c630ce61864e0d846158c4b9c93bff77ddfcfb3f763f85e178,0x5ff800fa801f07c03103e007c001880000840000000080200855003ff07c00f83f4a7c001805f00060100631006310060180601800010c40008020084000000,0x22000401081fffffffffffffeafafffffffffffe9fa07fffffe1ffc201fc5ff806117e9ff804017ffff880207c280a114f80631007f100601806018c4010002,0xc618b0330b0218b0218862188c21886210c4218c585e1665e0d81096312d781ac4258c5ffffffa7fffa7e81ffc34a7fff0a02847fffad7fff8c5ff803f07c62,0x2639826064c139cc4004ff39d6735cd939fe669ce6614e6064e6324f0498e7398c9320e7398e6398e6698e6304e62988639ffe9327e61284a12046c0c62c0c62,0x27c98e7324c7320a739efe94ffffa739c9cd9fe5394e53ffffffffffe3e0b83f8b9ffd18cffc42a539f9cdf39fff3fce7f9b67414e6064e73192639ce6398e63,0x3ff04e606ce7f24fe49fe739fc9327e739fe7f9fe6d9826098273980009fff39cfe99f3ef6fdada367f9b66398e699ce6424e749d27f9fe7f9d26da527f1ce73,0x3ff9fff307ff39fdb39b5b399bff37fe644e6040100301006cff3fcdb3fcffffcfff34ffffccc6fcd0044fe004e7f07c1f07c06f801f003ff04e7f9cffb9fe7f,0x4e7f9cd209cc1f9cfe49fc93fce73a1264a4e73a4e9304c1304e7300013]) (hintWords 1024 51 [0x127d102c4c52f1152910842499304bc2c4a12e495244b42c0d03d4b0354ad2a4a5280d43548c340741249c2c0741207d2607d254912307c1d0741d07c120741d,0x461184611046119360fd3515c561585314c5314c294cc530e8290e8294d1320a419138520dd330dc19148190082709c5009c274c81f07c501404c13c4f04017,0x21185e1184c0942507c2507c254e81f09425094251785e0941f0945e07c10d2935130101005d174401744005014100401013911440100401034c0b1380d137,0x4e1806018060194600e85e180294ec600a43a0a4294f53a18c291882916429164460a4290a4290a4290a4601805e4d8460d4464f0350d53b0d45e17846d2c3f,0x2090240902709c2409c270904c0901f1a8241a827040020080200802008690080200802008020084c008021300213002130020080200802008020080200802,0x6e05816160584946f16029161240506e0581607c161b85007d3f48c6c1305816058140581b0581b06c0404c07c101ac6b1304c1304c13048138524f84c0644c,0x2905c5205c1717c5217d28110440a4290a4290a42911846118470084600802008290a4290a4290a4290a53f00802160711c5261c87107c6e058291607007c14,0x20083c05d2c00848148521480200829008020a44a1280200846118024ac47118290a402118020083a0e4171485f504394a80211c5217c17500174a40200829,0x6e1401f508711304c0080701d300080200802114451141705c141d4751140201c074b802100404b4451004010040100451004010040100400505c1004000819,0x711304c1c41f1605807c501c41f07d441b8581606e1c4580905816024160584e81f0a41f4c8291305813058160290a4581bc7118c631602450c6e1c41f1304c,0x360085217c5217c440dd3b0d4290d5330dc290dc370d8360a429110451205251402118021ec461601f07c5809c7109c711c41f07c711c85707c1f1b86e16058,0x52148520d446118461187e118460e429118390a4460a4461187f0a4290a4295087f118470e8391485f5203911c465147e4f8390e5470085217d4611d3c0d437,0xf019120191200211852])) n50_cfg n50_l6 n50_len6 rfl (by decide +kernel)
def n50_d7_1 := [[FB,FO,FQ,HA,IW,LS],[M,DD,FO,FQ,HA,IW,KX],[FO,FQ,HA,IW,KE,KX,LS],[AM,FO,HA,IW,KX,LS],[AX,FO,FQ,HA,IW,LS],[FO,FQ,FT,HA,IW,KX,LS],[FJ,FO,HA,IW,KX,LS],[DT,FO,HA,IW,KX,LS],[DU,FO,HA,IW,KX,LS],[FO,HA,IW,KX,LS,MC],[DW,FO,HA,IW,KX,LS],[DY,FO,HA,IW,KX,LS,MF],[DD,DY,FO,HA,IW,KX,LS],[DY,FO,HA,IG,IW,KX,LS],[M,DY,FO,HA,IW,KX,LS],[EG,FO,IA,IW,KX,LS],[FO,IA,IW,KF,KX,LS],[AI,FO,IA,IW,KX,LS],[CS,FO,IA,IW,KX,LS],[EW,FO,IA,IW,KX,LS],[CZ,FO,IA,IW,KX,LS],[FE,FO,IA,IW,KX,LS],[FO,IA,IW,KX,LS,MF],[E,FO,IA,IW,KX,LS],[DD,FO,IA,IW,KX,LS],[FO,IA,ID,IW,KX,LS],[AU,FO,IA,IW,KX,LS],[FO,IA,IG,IW,KX,LS],[FO,IA,IW,KX,LS,MN],[M,FO,IA,IW,KX,LS],[BC,FO,IA,IW,KX,LS],[FO,IA,IW,KO,KX,LS],[R,FO,IA,IW,KX,LS],[FO,GG,HA,IW,KX,LS],[FO,GI,HA,IW,KX,LS],[FO,HA,IW,KX,LS,LY],[FO,GJ,HA,IW,KX,LS],[CE,EG,FO,HA,IW,KX,LS],[CE,CS,FO,HA,IW,KX,LS],[CE,FE,FO,HA,IW,KX,LS],[CE,FO,HA,IW,KX,LS,MF],[E,CE,FO,HA,IW,KX,LS],[CE,DD,FO,HA,IW,KX,LS],[CE,FO,HA,IG,IW,KX,LS],[M,CE,FO,HA,IW,KX,LS],[CE,FO,IW,JM,KX,LS],[CE,FO,GG,IW,KX,LS],[CE,FO,GI,IW,KX,LS],[CE,FO,IW,KX,LS,LY],[CE,FO,GJ,IW,KX,LS],[CE,EG,FO,IW,KX,LS],[CE,FO,IW,KF,KX,LS],[AI,CE,FO,IW,KX,LS],[CE,CS,FO,IW,KX,LS],[CE,EW,FO,IW,KX,LS],[CE,CZ,FO,IW,KX,LS],[CE,FE,FO,IW,KX,LS],[CE,FO,IW,KX,LS,MF],[E,CE,FO,IW,KX,LS],[CE,DD,FO,IW,KX,LS],[CE,FO,ID,IW,KX,LS],[AU,CE,FO,IW,KX,LS],[CE,FO,IG,IW,KX,LS],[CE,FO,IW,KX,LS,MN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l7_1 : LevelN true n50_T 7 n50_d7_1 :=
  levelStep_fast (nl := 531) (nx := n50_x6) (hintZip n50_h 4910 (hintWords 32 102 [0x3ed6a52d635939b183137ed18be2135ac6a58c044110440c073f803198027f8037f80441802800f8180f83ff003e0063e062f0bc2f0b02f00c7d60c016bf800b,0x581984a10c4810c4610c4310c409cd80a816014c1f018401001c03014050c098c02c02630081ff801f300000000c0000030000f80000729ca7dadff3ffa529f,0x38c32526fa91f42b1fc317859978361785e30b5e30b5e1785b39c630cd37cdf30a22609e27890230d8218c4310c4610c4310862131831606c12c631546b118c3,0x6234c621cc6204e620540b00806008400500d0501407c06000003026300b0098c029cc0600273001864998a430c84198ce6318630c64e31831b18463185619c,0xc60d4c6098c1404c1404c1198c1498c16ce6de3673e1be6f98539b44f13c481186398e62188623086218843109931cf7364d7318ab3588d318b133095318913,0x16548d23528af28d8b596ab5956b2996b2d5662a8ab2a0ab28d6b2d56b2d55551826098260a0280a028085010982d1b46a1d461198c60fc234202c3182d3182b,0xc4490df8fc84fc555aa9915110452a2a2114a5294a8aa2a64464f906388c8418d43a8e83a0fea1fe23595654a52959575594aa2a8aa295652a8aa78de328d6b,0x39ce73b58c61d473a8ea6318751cea8aa2a38d8c61d4738da368fea1c623630eb3b0f53ace6630e9618ea630e8630e3630ff630e3192b5592a45aaa422934,0x214069118802000003822779ce0683e0f80000084a50015a800107c211082007c0010aa002a80f841f00694104410000218800002200308403c0f0341f07c00,0x3e108421f84280fc2a0d421084210882008c213049f084c1204310fc310a9410d6a10842108431a7c21100210850c3843f8842909c2108426084610fc213043f,0x7ff83ef7fe88fa11f47d1f1204812102420484091f18862188621fc6240c6818a2318be318bef18c62fbc6318903ffd0310c6288421a50210a1ac093e408521,0x62ffc63189e3189e318be31ffe310c627fdff883fff823ff81fff83fffa3e8fa3e818c60f83e0fbc1ffa01f0201f003e807d00a0fe0183e3f80684010018d03,0x300c0340c6800fe8a02284028840288401e840063fa0080200807d007fdffffd1ffa3e8fa05f17c4f78bff17d02fa06317c6218c4f1890318c6317c62fc463,0xbfa7e85ffca5f97e5794bf2969f2fe8318be310ca317de318c431286288c65f8c6578ca818cbf18cbff8ca318bff7fd1f47d1f47c0802008401080210047c03,0x6240c62f8c62fc46218c4f2bcbfffff42fdff297e5f95e52fca5ffcbff81e3f806f18de01940300d4a045ff2bdf128c6547fe5ffd0579505417e57bc0ff95ef,0x100f801f883f107de0ffc1fa03ff8c41100c7118fe0183e307c7f00fff07e31ffe31fbfeff8a22f8a31146228c45188fe314463188621886288c511fde3189e3,0x2227bc5f78a9417e9118c63189e310c6218c5418be317c6378c6278c6240c62f8c62ffc6218c4318deff81e0ffe3f7c7fffd100f83ff47e3ffd3f1a3dff403e0,0x10a47e31ffff18c7f4fbfe08c411f8231046208c4118c4638807f00c0300c038fc031ffff8c620fbe3188111883f14022040100883f1045ef8c6948bdef78a22,0xa8417ffffca82a0bf28fff2d3e32fcaf2fd1f423e82a3ef42228417e8417e82a11f2a0a82a0a5414a84151f4150541505fbfff2bde5fa11f417e81a3e8fa065,0x10847d1f4210847e3f8fe3ffd3f4ffd0847d1ffa068fa3e81fd1f43fe5fbcbffa3ff43d08ffd052fcbf2fca5f94bf417e8a3e8fa15f47951ffa14a547ff2fff1,0x111423e8fa108ffd08ffd114451ffa3ff47d08fa29f1ffff1fe34a47ffffd1ffa3ffa7e31fa3e8fc508fa3e847e28fffe8423ff7a108fa11ffa11f42108423e8,0x223fc7ff8c5084211f47d1f4210842108423e84211ffc69ffc7f4fd3e847d1f47d08fa11f7a11f423e8423e8423e3423ff40fe8421fffffffffe3ffc6318c628,0x23f2bde589471fc465fffff5295f8c7f14223147fff47fe8fc51f446288c51142228fc63ffffff47fffa223f8a11ffc63f7c63ffc63f8c628ffd11447e38c7f4,0x22ffc4bf7bfe5fffef5294f7be312a3ff2ffe82fca82a0bf28dff2ffe32c7f12c5f18c7ff897f18fcbff9625447f1414b12fcb12962541625416252c6258c7f1,0xc8098260b0c60b4c60fd663183fa98c6098c1fa0c1305060982d1344a1544608be60fc224082608c5f118317c5ef8963ffc7e5fffe52c4b12fca5f94bff97ff,0xaa5156a2acab2a4aa2a94c5acb55acab594cb596ab317ea5956542cab2fc5f12ca2aaca91244a117e512ca31544b2d555534c13182609822685020a04117c21,0x2b5592a45aaa42293f3112437e2424555aabec10c8827fea17c4a213ea5094257c4a17d5f10c882305f893e41285517c5f17c42f884b596ab2a5294956b2fcaa,0x2608421107e109ce739d8c3a8e751d8a6304c3c4473fd425094c61d6761ea759ccc61d2c31fea609874304c3b0e2fb0ea39c4d1345f10a22130e317c4c3a944,0x1687e1485e130421d8421084013042a0876109821a0441104411043f0843f084210882240441887e152821ad4210854108c21f84230844110441104410ec21,0x1e2f8be214442144421004a1544117c2a0886217c421844211e22388e778be26884217c42405014050108421088210810100621a0541a84215043f086810a821,0x3e210c2210a22108550015f07c20f803fffc025003f009400fc1f07c0f07c14000001444007c0007c0251028209800fd8227c8207c0f0341f0000000a22f89e2,0x3e15041f103e20282000187103f111fe7381a0f80000018712801f804c3845f17c4f13c5f17e2210842f88421108c13c4f17c4d1084200942a8822f854110c42,0x10140421087e10a821f842a0863ff8422004284050138621484e130421d84213042a087e10982108501fc7e088220882208822200800880001094a002b500020,0x3ff8a21085014050140421087ff0a1014058420521f842108421407e1506a1085410fc21f842a084410054109824f842609021887e18854a086b508421f8501,0x5f10c22f87e20fc4117c3f507e1507ff0a102aaaaaf8be1f8be150aa1a8941ffc3ff8541a854a0d054128551502317c430d022ffc22088220883ff87e1507ea,0x5f17c4af8aaa17c5f128431544317c4a1294a5294257fe25094a5285f50aaaaabff0ffe1506a1fffe1fffe1fabeaa87f5fd5415283f17c4a1545f08bff0fc23,0x55129555555fffc5f17ffffffeaad55f10c5f10c5ff8bff1285517c5f17fe2f894afa9425095f1285f57fe252bf557ffffffea57eaa50aaa5094afd54a1554a,0x2208822087e10fc2340be3f87eaaffffffd55aa94afa955156aa17fff17fff17fe2ffc4a1545f17c5f10c5f10c5f52be257fe250bea1284affc518894a556aa,0x6318060180601fe80f8063f8c7f07c1f03c1f0281f0281ff83ff07fe0fbdffa7c3ff87e1f8462188621886118be31fc630fc630fd4318c3fa8c630d06118c42,0x1ffffffffffffffc621886218be318c6310be2f89e2f8bff17fe3f8bff18c62ffc631894318aa318be318c62ffc627fdfff83fff83ff502bfa815fffffffffff,0x6218c42509425284af894250d42f8d42ffdfff87e1f87e100c0300c03f8c7f00c34ffc34ffc2aa54357a823187ff07c3f0fc2f0fc21a0428403e150681505ff,0x6a00fe01806f5280f528031fdea503ea502aa0280a02be05280a0280f50140501405014afbd5ffd3f4fa95f188621fc6250c6310c5f18c5f18c4a1fe8318be3,0x3ff07c0f07c1407fe0fbdfffffff7fdff1fc62f8c6310c4310c5f1fd4318aa318a8318be31886310be2f89e278be2f8e22f8fe257d5ffffff57d4f57c0300d43,0x1e278be2f8fe2f8c6a18c5518c5418c5f18c4318bff188631d5ea0540afbfeffffffa7c1f07ffffd3ffa7ff47bffff83e018fe318060180601fc0a07c0a07fe0,0x29f7ffe31fc03f80601806018c7ffabffa83f5fbd40fffe0fffe0ffc1ff83ff07c0f07c1404620f8140f81407bdefa52947bdeff8c6318c4310c4310c42f8be2,0x14a1a95fa287f5295f5295f57d5fffc3ff855f5055f57d4a0fd4a0a95faa83f7ffff52be1ffc2a08d5f50c2a0a83f0a8210842a0a82a0a828423ff7fffffffff,0x281fffff0fc23a7fe30fc3f0fc3f0fc21f843f0a83f0a8284214affd5ffffffffd5f5294afd1f47abeaa2bfffffea5295f5294afa94a57d4afa95ffa95f52bf5,0x3ffffffffffffffffffd3e3fffe3ffe94fffffffffffffeafffeafffffffffffffffffff4ffffffffe1ffffff87ff0fffffabffa87f5ffd41ffc3ffd3ffffe9f,0x3fffd7eafd7eafffff]) (hintWords 512 56 [0x465385429a4d364a5a92230688ca60d6461d1a52e95491a074681d44a24b544441150e87234f46b34320e0708542a1088381c1008040201008143401148040,0x4a24d2d584855ead5549a5d2c944a551269349a4d2893a9a5128944a25124924924928934924d255248a45201f46a345028140a05028a8d411c28a7d288526,0x4a58128945229148a44a291495faf25126934a076ba944a251289f4fa7d289fae23ab6933c27d1b5a468a05028140a0502849a5128934a252b2944a2592c96,0xb8dc11c931a2a954aa1a24edeaaaf5badb6cb5da92693b4da2cf66b2d92c61d1a0d068341a0d068341a57eb958a90d2465b2d96cb68d4696cb65b49d892961,0xbd23926944a5e5269457abd5eaf49abd289449a4ef09349a4d28af49a4d269346ddc5028145d9262814236c68d140a2eb74b996cb65bb916d1a8d2d96e485b,0x4a2d51ab548ad528935aa3528934a235289148a5128944807cb65b2d8a2f2281416eff7e1423850282d96c5028140a0b7642dd816628ac8a0517dbe5ec5125,0x4a245229449a51281f2de14b65b49e10b6122d96cb7835b8a05028140a2e566b2d856e28144992782140a05028140a302284a24d28934a601289448a512893,0xea430694bd2511c945c2e170945c2e2d88eaed6928944a24d26945c2e2bd88c396cb6b82d96d28944996cb65bc323528944696cb65b49a5129772d96cb65b,0x90d068341a0d02590c6e286a245d89c3e125caa8258c5d2eb22124b0743b900e849218f558743aab0eaa83a12c763718900eaa93e1dc5e293e1dc48b03a90,0xf87c3f9a0fe643e2512e603e1f1287c3a1f0fa4c3b95c99083e120965c54240904b2490cb654481f0904b1d8b2d04978bc5e2f154610f849201fca64f2412,0xd3e9921a50ee943b9b0eaa83a26130952025480984c26d268c4c9012e884c904fa404e27d0a404fa04809f3f9e481e12027cee71201f092403b9b480743e1f,0x13edc3e1f0fedb6bb43c2e97497d989048241389c4824d909c3e1f13e7f6224d86bc4e90090483ba5126883ba50e87d21a00febb5a90d62435612096ab53a8,0xf8944a251287d3a9d1287c4a9d0fa437bbcddee83f4f480944a1fdc87c3fb80f8944a250f8943e25128944a1f0f87d209012a403e900f87c4a934809c4e27,0x5d89edfc3130984a9012a404c26130983e26130984a25130984dc2e08983e264709d20271389c3e1f0f87c4fc013efc3e1f13e99219c090944a1f1287c4bbe,0xeaaf178bc5e2aa461fb1753a7d2e8f439e1fe007f9dcde672f95c9e471f8dc5927178812096c35fa8d3e8f3a341a09048241389c48271389389241207d7624,0x13099202512f844c1ff077c4c27e309c4c2612897bc26127744824ee09c4fdb1209c4fd5e289049daecf60f1d7eb09c3e1f13efe47c5d889355a9d209c2412,0x3c7a58526f476c49c8e389120c2df07c3fb7dff9fcc24d5a4121a1cc67fca263c0983e250f897c81f0f8984c260f8944a1f1309927e3137884c26130984c26,0x1289c4a1f1289c4e2712b058225138944a274809c4a1f1289c4ec44809c4ac1608944e251289d26901224184240f893d1ec0f89fc81f0ff843e1f127afd490,0xfc984e25128944a2712b044a1f0f8943e250f89fd81f138944a25])) n50_cfg n50_l6 n50_len6 rfl (by decide +kernel)
def n50_d7_2 := [[M,CE,FO,IW,KX,LS],[BC,CE,FO,IW,KX,LS],[CE,FO,IW,KO,KX,LS],[R,CE,FO,IW,KX,LS],[EG,FO,HP,IW,KX,LS],[CL,EG,FO,IW,KX,LS],[CL,FO,IW,KX,LS],[CS,EG,FO,HA,KX,LS],[ED,FO,HA,IW,KX,LS],[EG,FO,HA,IW,LH,LS],[DN,EG,FO,HA,IW,LS],[DN,FO,HA,IW,KX,LS],[DN,FO,HA,IW,LS],[EE,FO,HA,IW,KX,LS],[FO,HA,IW,KX,LS,MD],[DQ,FO,HA,IW,KX,LS],[EG,FO,HA,KF,KX,LS],[EG,FO,HA,IW,KX,LS,MF],[EG,FO,GN,HA,KX,LS],[AO,EG,FO,HA,KX,LS],[EG,FO,GU,HA,IW,KX,LS],[I,EG,FO,HA,IW,KX,LS],[EG,FO,HA,IG,KX,LS],[BC,EG,FO,HA,KX,LS],[R,EG,FO,HA,IW,KX,LS],[FO,HA,IW,KF,KX,LS,MF],[DD,FO,HA,IW,KF,KX,LS],[FO,HA,IW,JU,KX,LS],[FO,HA,IW,KC,KX,LS],[Q,FO,HA,IW,KX,LS],[FO,GS,IW,KX,LS],[FO,HA,IW,JN,KX,LS],[FO,HA,IW,KX,LS,LU],[FO,HA,IW,KX,LU],[FO,HA,IW,JQ,KX,LS],[FO,HA,IW,JQ,KX],[AI,CS,FO,HA,KX,LS],[AI,FO,HA,IW,KX,LS,MF],[AI,DD,FO,HA,IW,KX,LS],[AI,FO,GN,HA,KX,LS],[AI,FO,HA,IG,KX,LS],[CP,FO,HA,IW,KX,LS],[FO,FY,HA,IW,KX,LS],[CQ,FO,HA,IW,KX,LS],[FO,HA,IW,KX,LS,LZ],[C,FO,HA,IW,KX,LS],[FO,GC,HA,IW,KX,LS],[CS,CZ,FO,HA,IW,KX,LS],[CS,FO,HA,IW,KX,LS,MF],[CS,FO,GU,HA,IW,KX,LS],[I,CS,FO,HA,IW,KX,LS],[R,CS,FO,HA,IW,KX,LS],[EW,FO,HV,IW,KX,LS],[CJ,EW,FO,IW,KX,LS],[CJ,FO,IW,KX,LS],[CU,FO,HA,IW,KX,LS],[CZ,EW,FO,HA,IW,LS],[EV,FO,HA,IW,KX,LS],[EW,FO,HA,IW,KX,LS,ME],[FO,HA,IW,KX,LS,ME],[DJ,EW,FO,HA,IW,KX,LS],[DJ,FO,HA,IW,KX,LS],[EW,FO,HA,IW,KX,LS,MF],[DD,EW,FO,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l7_2 : LevelN true n50_T 7 n50_d7_2 :=
  levelStep_fast (nl := 531) (nx := n50_x6) (hintZip n50_h 4650 (hintWords 32 102 [0x3f5fabffffc7fffe9f1ffeaffffffffff57fffffffffffff0fc3f0fff4fffffa7e81ffc3f0fc3f0fc2108428423fffabf50d7ea0ffe11d3e1ffc61507e1f8541,0x15f52bff7ffff52beaf8d5f50ffffffff52bff52beafa94a52bea5295152bffffffffffffffffffffffa53fffffffffff4fffffffffffffffffff18c7fffabf5,0x3ea5294affffffabeafabff7fdfffa94afffff7a94a52bea52bea5295f52aaa5295ffa95ffa95f1a95ffa87f5295f5295f57d5ffa95557d4afffffffd4afabff,0x22088220850109822184620fcc80b5ad6b4c1318260982208822088214042608c4310c4311826118661844310626305a6307ef318c1fbcc6304c60fd0608cc2,0x366306aaaa9a669946a99a3f8d43a8cc3f990a4290a428c84187f57d036b5ad69826304c13046218862188c1308c3334c60b4c60fd463183fa98c6098c119842,0xc1184a328586305a6307eb314c60fd060983f4182608cc26b5ad1044110441008020080218443104c1304c6098c13042608466134c131826098280842608cc0,0x2208822088214042608c4310c43118261186618443105a6305a6307ef318c60fd060983f4182608cc25956549826304a1304a1284a12842108462188a259422,0x1651ad65aad65698263044110428084c118862304c230cc3088620b4c60b4c6098c1fa0c1307e8304c11984d4b521318211082218c5f33ccd6b5ad304c609826,0x6d5bd665a4ca5a1635bd6d5acaf5aca94993f32ca6325662954552caa2a0ab295053346f1aca35bd6b29869329457946c5acaf5aca6314c6596ab3154559505,0xe7384c1304e138441104e10842161c4361c67388223046110c41618ff598e60fea639826307e8304c1fa0c13046617d264fcc852146420cd1fc661a4df50fe8,0x187431871b187fb187318956ac9522dad211ad634c4493ed319ad3108d319a66990851104535042350f47cc84198d193e418da32106378de330da6ffc7f40ce7,0x40118c018843108621886310c62fec63188431086311ce739cc6618ed39cc7630e839e26420c71b18c3bce71986d37e238a06631d6761ea759cc661d2c31d4c,0x4f4bd3ba24293342dffdbf10441001a36886278c0368063ffc6c190441b05f78c7f78c6007c031fe2300c6d4bd2d06c0d68120488020080200b6017c0010040,0x2868501404c608b6140028407ffffc4d0a04140822f85a6098c1304c141820100401005f089020982611be009826098c13182609828304260983f31821d9842,0x2108442084200a02278621f8565086bd0842150421f842158426087e109821487ffffc4110441104020080200be112041405014202840501407e84042940908,0xc10ecc6f8501084216842108401430840a9410d6a10842a084310843f088290bc260843b084210883f0982150491084c1224210a0210a0210fc21687e110421,0x13f4ffff6ffed437ff6fe8dfb5adfb5bf698c6304c60fc280a028085010982dfffedffffff982631be60fc3f420263182d3183ff98c1318c1304c1f98c109821,0xff3b4a96a94d2fcad5252d4a5260a53b4a421108224bc4609d6927da73049f4b7fffa3e8fa13ffb7e9ffff4a7e88ffda66b4df4b5266b5266a0cd41929f98c6,0x129000000000000de002580018804901f0001f2009f6000f07d204801f01bff00c000000000000001a00000068000f800d4a5296a53ffffed4a52f79c843aca9,0xa55956551505594aa2abeffbd655fd653146bfad654a529528bf2a8ff6800c380073fdad00c00001a000000001a0000604a400fbc00f800c01d2001807f9800,0xe74b0e66258639d8c3c4e78b0ea6218c3c6318b0ecfb0e939d2638d9f630edda52d6fe318c62b597eb2b16b2fd6b2ad654a529595695956532d2b314aa2a8aa,0x844a524491a94a52d211a9ffd2d4a5bf693e46a7ff4b5296fff4ffe8949169a92bf590cd191293115f4111f5118d313ff190e739d8c3acec3d4eb3b0ec4b0e9,0x12b2aca65a56629545514a52acaa2a0ab2954553c6f1946b5acab28d75598a91a46a515e51d55552769daab557d5f5294a56d4957c7f1a8751ec691fd43ffc6d,0x12931124f99bb4a764493ffdb5294a51f5110457fedf93e4fb52f7a5a94b58d313e418fed193e418d2378da348fff1ffe35956562d657ad655aca94a53f4acab,0x18c3c6318b0e367d8c3a4e71b0e367d863b4691fe238c46f4bd3b4ed3fda5294fffffa5ef4ed29dfc7f1a46f1ec691ffe3ffc63192af592a45a5ed491e44a77b,0x19f7b1294a58d4b22f8a5918b2298b52378d83fb1a348fff1fe2361d2779d87630ff5b0ec3feac3acec3b589630e939d2c39989618ec3c591630f139e2c3a988,0x63ffc6d68fec193e41b1e378c00f8063fc46018da97a4401004010002008020086210c42a340df8120783e010be01a4031886310c4310c421884630bf418fe9,0x1bffb400189a26800318c424a5ad7bda9325204fcc0f884d1b58718fed19de738c00f80638c46018fed1884f4bd29fa4c9ffcdffffff17c5f001a36886268003,0x37fdffffdefff4fd3bfff7bdeffb47cc637ffff8be0f88091004907da06fc1f07c09480020080200be217c42f805f00b6d16f62f8be2d8902fa36217f7b3185f,0xa1284a1084210340d2ac0509801504a828586305a630566298c1404c1404c1f981f4ffe94ffe937fe6ffd1f47d0937d08f9bfffffff4fffff9bfff9bffffd1f,0xb597eb2a4c9314c6598a551545514ab295053316b2fd6b298c531965aacc551565415656be8d59574594c94994a2d0aa5946bdad6559565304c131426304a1,0x1066b4644918d6b49423694a50cd69a944511439ce7384c1304e138581404e1084213b00701cf40fcc0307e102001618ff598e60fea6398263050130501307e6,0x28084210808468280a04c00fc204002d31166312a6313e63050131101313e6018c4ab564a916d6908d634c4490c669884319a66990851104535042351f47cc8,0xe7398cc31da7398ec61d073c4c8418c63acec3d4eb398cc3a5863fd4c630ff4318c3b0eca30f439e86a35ad352288a22c38d9b630ed211a6210260982821028,0xd80062052401801a3004a1000a01e018000000004a5e04800048000001a07806030400da4010800100280a0165001f501460014a00016501801d8006284e7,0x214042140421687e14042108421000200842008001887e159421af4210843f0842a0856109821a04260840100de00276048406007ff00401000006801468000,0x127f9da54b5452a9296a5290a5210a10118003304eb4928d3982440421084200842061081506a1084310842a08401405217842108421004013042a0922109824,0x6517d6a2ad657aca94a5255aca551545514ab2954550c4312cab12c6b18862188a328a2b597eb5956b2a16b2a56b2fd4b28d626a5294a7e94a52dffce421d65,0x175aafe3f8d63aae8348feafa96a52fea4a87f57fe35acaf595294a4ab59462189655896358c4317d6b2fd6b2ad654ad654ad651ac4551545514ab2954551462,0xa55946b06d6b2a569598c14982b304c60a0280ac28084210b46d1ac69584663183408d080b0c60a4c60acc60d4c6098c1404c1404c1198c1498c1aaeab4fd3f,0xe518862188a32898b3ad65f996b597695acc5fa965597e8595651ac494a525014050140010040100431146512cab2ad654acab2956528d625acaf5956559545,0x652ad6b2bdeb2ad65795294a53ffa5292a8aa52c62188425ad6318d9f5fd642ad655ad2b4afea5afea5ac6b3acac394ec61ca7394ac29ca5294aa2a8e261ca7,0xa94a52a2954218c5f5fd6b231eb2548b5bd6422d7bfa5262249ff9be9f909ffad295a3ea2208a57c8452d4a5fd49533e327c831fc6420c6b1bd741a47f50fff,0xeb39d6d1a47f50e311ad67fad8761eac3ace6630e9618ea630e8630e3630ff630eb595e54a54b1096738c635acbf59cab5a5695fd4b5c54b59ce52acab5bd6f,0x55580af054bf7a689a27ffa52855154007c7f10c401bc1418c7ff8fff1b0846000d1fc7f00c7f88c0319d8b3b0eb39dac630eb39d67630eb39d71545471b18c,0xfbe9400062f88073806338fe7001a3f8fe018e31180e710965fd5f5796894d1452a87ff8fe2]) (hintWords 1024 51 [0x1f0901f0901d07c1f07c247c49007c1f09027240c609df007c2707c277a01f07ddc09dca72427240c607c1f09dac2409007c1f09c90315257a1c07bdee681ed,0xc1091f007c2707c2507c2407c25094252402509024094c13042509c1f0942509c2431c9009025304c10949009c2507c2509d2507c24094240942407c1f0941f,0x9009425098262e0262402607c26099f3098260982409878090260902709424098260989007c26091d109026098267c82609c250942709024098260982609025,0x1b60d12b7f8346d591545fd0b01d049fc7edfa6d1507e5f77d42c49df67d127074127e01f074127ddf6049f57d01d1e026094900949009890099dd748261e026,0x3b0ec3b0ec3b0a6020ec3a0a43a0a6076dc297edf94ac8f33a062ea057f812810a829ca829cba048a829ca829cba2ea030483780837806007e83d7e0342e9ff,0x20f82c42109538420f109308392e8360c82e0a0d435548a729c401002c2e2090ec3b0ec8f0ec3c0ec510ec510f051144510edfc1443b0ee082e88f0ec3b1443b,0x908543f6ec905589885a17858982409824098240348543f6e890554988501d076138481d0481d108428420d108426e4905509510890255308460c4b9b810842,0x9d2589d888d134012274cc884cc8709d85613804358821f0d43587a1d0d49d2755826e180fe120d21c2749d7fe1b86a186f49055e190b2180d1bc85c9824098,0x3a330cc8a2270e8cc264cc0e89d276213302987a1d330290e8298702989a256f8900a5590a4cc0a617858cc850290a6240a429340d1340d12749688c9d344d1,0x15b282378da358d62e8b634074128ce328c6300741d0741d0481d8be2e04a2d074752415a0b22c8ac120dc37074127012b4c0d58ae1c6fe2a0b12e1f629108cc,0x91e418e05a8c6469043d9164490e4290641570a220a400d6300d1c24b4348d62f0fe358fe3e8f63c8ee3a8e4a0280908e0348e1c1])) n50_cfg n50_l6 n50_len6 rfl (by decide +kernel)
def n50_d7_3 := [[EW,FO,GU,HA,IW,LS],[EW,FO,HA,IG,IW,KX,LS],[M,EW,FO,HA,IW,KX,LS],[R,EW,FO,HA,IW,LS],[EQ,FO,HA,IW,KX,LS],[CX,FO,HA,IW,KX,LS],[FO,HA,IW,KX,LS,MA],[D,FO,HA,IW,KX,LS],[FO,FW,HA,IW,KX,LS],[CZ,FO,HA,IW,KX,LS,MF],[CZ,DD,FO,HA,IW,KX,LS],[AU,CZ,FO,HA,IW,LS],[CZ,FO,HA,IG,IW,KX,LS],[M,CZ,FO,HA,IW,KX,LS],[FE,FO,HZ,IW,KX,LS],[CG,FE,FO,IW,KX,LS],[CG,FO,IW,KX,LS],[CT,FO,HA,IW,KX,LS],[DB,FO,HA,IW,KX,LS],[DD,FE,FO,HA,IW,KX],[FE,FO,HA,IW,KX,LS,MF],[FE,FO,HA,IW,KX,MF],[FE,HA,IW,KX,LS,MF],[FE,FO,GU,HA,IW,KX,LS],[R,FE,FO,HA,IW,KX,LS],[DD,FO,HA,IW,KX,LS,MF],[DD,HA,IW,KX,LS,MF],[FO,GN,HA,IW,KX,LS,MF],[AO,FO,HA,IW,KX,LS,MF],[FO,GU,HA,IW,KX,LS,MF],[FO,GX,HA,IW,KX,LS,MF],[I,FO,HA,IW,KX,LS,MF],[FO,GZ,HA,IW,KX,LS,MF],[B,FO,HA,IW,KX,LS,MF],[FO,HA,ID,IW,KX,LS,MF],[AU,FO,HA,IW,KX,LS,MF],[FO,HA,IG,IW,KX,LS,MF],[FO,HA,IG,IW,KX,MF],[FO,HA,IW,KX,LS,MF,MN],[M,FO,HA,IW,KX,LS,MF],[M,FO,HA,IW,KX,MF],[BC,FO,HA,IW,KX,LS,MF],[FO,HA,IR,IW,KX,LS,MF],[FO,HA,IR,IW,KX,LS],[FO,HA,IR,KX,LS,MF],[FO,HA,IR,KX,LS],[FO,HA,IW,KX,LS,MF,MO],[C,FO,HA,IW,KX,LS,MF],[BE,FO,HA,IW,KX,LS,MF],[BE,FO,HA,KX,LS,MF],[BE,FO,HA,KX,LS],[FO,HA,IW,KO,KX,LS,MF],[R,FO,HA,IW,KX,LS,MF],[FO,HA,IW,KS,KX,LS,MF],[FO,HA,IW,KS,KX,LS],[D,FO,HA,IW,KX,LS,MF],[FO,GY,IW,KX,LS],[FO,HA,IN,IW,KX,LS],[FO,HA,IW,KR,KX,LS],[E,DD,FO,HA,IW,KX,LS],[E,DD,FO,HA,IW,KX],[E,FO,GN,HA,IW,KX,LS],[E,FO,GU,HA,IW,KX,LS],[E,FO,GX,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l7_3 : LevelN true n50_T 7 n50_d7_3 :=
  levelStep_fast (nl := 531) (nx := n50_x6) (hintZip n50_h 4390 (hintWords 32 102 [0x12b497ff49825f85284212139d294a7e501540494055016b2fd655956552ca0100401004a117e512cab17d7f015655956b2a5655956542ca559565fad652d562,0x369487e14a108487e94a4b5a953f514aa1528259526493e9f98a44fd3f4a7ff4a5654d5f5f953ffa4aa2aa9449cf4ffe82a0a9461d29ffd274a43b4fd260fcc1,0x1455155ffffe9fa7ea517e5fb16b2ad6b2ad654acab295652fd6b7ad6b2acaa294ab2ad6b2fd6b2acab2fd6b2953f4a53ffa6944a534a51ac493e44b12930529,0x165fac095a569304c60acc6098c60a0280ac28085010982d6b5ab4a566099260bc284202c318293183f598c60d4c6304c60a0260a02608cc60a4c60a52949545,0x14b5297f5254f78c95231ef791e47adef7bd6f4a5ef53def51ca729d8c394e729405394a52940501d80394e7281204a8058940c59feb594cb5952b3154559505,0x500084797eb02ca04812a017e503d645acbf32d6b26d2b5988a2ac882ac9f5816b231eb2548b5bd6422d6949889219e9213ff5a5e95fde87a88827dea57c84,0xe759cec61d673acec61d673ae2a8a96b3acec3d4eb3998c3a5863a98c3a18c3b0ec7b0eb39d6d4a5af54631530e363d8c3ac842a4844acab4aca521005294a5,0xe30341f0000001cec381602bc0059ca01bc15281602a409003e0ffff4794050000003c0f000007801f001e002c85a900b015ec011e400060683e000000000eb,0x1294a54a2d0aa5acbf594cb5956b3154529565fad6b2aca95aca52946b5956b594c5597eb594bffd1ef0000701c0000c0b2800fa80bf0240029400030e003de0,0x6b2a4c923d3f31489fa53ffa53f4a5654d5f5f953f280a0ffcf43a53f00c03ffce9f9d2930529da5213052b495ff498250a10139d294a7e92a8aa2a8aaa3e8f,0xf11445161d8260d8339c4310c43108621318779d8779d87431876b187fc5821b0494a7e94ffe9a253ffb084625214a4214203f4a52b2a6afafca9f80a500c00,0x14a5455150feafc46739ce7630ed39dac3b04c1b067388621898c3a8ec3d4ec3b58c3b58c38d823b04711cf11445110c4310bec888e739cec61da73b4ec11c47,0x2f305814050140421085ac1d1ac78de308cc6306811a101618c1498c1598c1a98c1318280982809823318293182c5558c6b58aad54c1fd8a1d46d1d06c5458a,0x6c06d8c3b0e53aca74a4eb29d2729545394a52954551c6f394673aca91a46a515e51b0eb2d4eb2ad6531d6549cc5515654156519d65a9d65635ac61826304c6,0x3209e738da368ff118e3118fff6000f63d8d6359f0319f8b004234e7688e700802000e71004010c421884739ced61d8c3b047608e3609873b0e761d8701c47,0x1877800fa5000fb5ed7b44010040100401018c000401004010c421885ff8c6310c541886310c4218843188423bcef63deca51ad6b5ad635ac144511004039d87,0x220109f1789e2000bde943148541897e5885618b3a7ff62b09df11b087213e7210ff6908d69c843b4e76c48489c843c4e78c6318ffec6318739ce761d87630ec,0x1b01ff801f7800d034000000739ced39c8479fef89ce561ce7594ed3a4ea51cbf29ce421ce739da769c4789de717ce7fbce711ce28fcf189c426ffed39c11,0xe427ce421fed211ad3b48461da73b404200e421e27382208837f6018c3b0e761cec3b0e0380e3030e03ffe06800d035ac00000f900c380073fc0d037e000220,0x805003f6009f2001f03c1100000000006d40056c09080c00ffe050028000206fc000341f000c40fc803002c2101f03c11000000001100000003e007c0007d84,0x3e00ffffffc05095400fc0003c1f07c1d5903f275600b0840440d07c0000000044000000000000fd40052409081000ffe00802d0000000011000000200051028,0x8a2110420c842122489224890048808488084030e03abe06840d005ac028818900101080883e00301f03c0d0340421ce701c0000000001f5074bd580a902420,0x802440407ea002be0f841f007ff02881f900427c0800184203e0781a0f8084000008800000000212a422be4f909f20491890042288120084880802108000224,0x2dffdbf6b5edffda6207e4699a16108cfb5ad284a1882206b5af6b40300fff212a422be4f909f2049ff90045102427c040108400008213e427c8f27da427fe4,0x1943b3ed00c0cfc5ffaafe5ffea5ffd3f4993ff9bfffffef6fda55155ffb5ad7b5f4a529fffd642fc9f5fcbf67c9f27d8d6ffe08c4030006f6d4b52a7e90a4cd,0x3ffffffffffffffffffffffffd8c67e9fa7ffffffff1d3e3fffffffe9461d274b3ff66fe90a4cd0b3e4f91bf6d28c633ff633ef6308440501647ec6022039d87,0x4893e3213e0210c420c844908d213e42108d211bf2112462489211a4310846c48402084fb480211a419184211b4a7ffffefe9ffd3fffffffffffa529ffffff,0x3f4fffffffffffd37fd908920c9f27c9ffffe4f907fa13ff19084f90896908dd9124218812349f27d04207e42348c691a4237ffd90862112421884213e479184,0x1a0f81a01807ffd18749d29fa4c96b4c46919f6a22889ce7a1d9f6d23ffb3ec67d8f6109f0319f8b0030019f213ff4fc8927ffffffff213ffffffffffed6b7f4,0x280a0260b5ad6fe9fa183f37cc60982337cc60fc28420346fffffffed3103f235bf27c9f6ffedfb53f6b064f93ecfffed6fded690880a02d07c110440d6b68d,0x3e4413e069080f83e0683e06b40d07c8dfb41f07c1f037e007c006b5ad698c1698c1f98c1f98c1618c1698c1facc6307f5318c1318280a0280a0260a02809826,0x9f2349f010800108069004010840000dffdad334dff9bff323e86a3e8f9908337ff6fffff9bff37fe8fa3fff93fff93e4ffda42377fffdbf213edffdbffb500,0x14a50cd6fd9f27c9f67feff909f07e3f8fc030006427c84ffc8d2188127c0420480210800012425084f91e4fb4802009f010c427c84211e427fe4227e4fa489,0x1f27c9f07c8407c1f07fe0f8284fd280a029f003e007ffffffe4f93fffffff07fff05000fd3ff4fd3f235244ffedffc9f27ffffffffffffff83e06b5b46d01f,0x1ec630844fd2d4b5ad6b18d6b0aa2a980880e73bcec00c0cfc7e9fa7ffffd3ffa7f4fd13ffa7ffa7ff4ded3bda5294a77b4ef69da769a509ffa49f227ff213ff,0x110441fffdff780001807ff909f21c84590a47908922484f91a4fffe521144390847ffffffc8459095211642108c2349f2009127c6427c0423d8729cac211ef,0x1255acab29969598a551545514ab2acaa2a0ab2954557dff7acabfacab28d7f5aca94a52a517e553def590bf23c84abdec21184227e9fa7fffffff6fda551540,0x14afabeaf8fe350ea3a0e83fa87ff8c84f91e4590a922484f93e4fffe5210040108400000054847909f27da427fe42008027c045acbf5958b597eb5956b2a529,0x1ad698c169834304c60b0c60b4c60acc60d4c6098c140501405010842130501404c16b47468de378c23318c130466498c1a0468406aaaaa9fa7d55aabeafa94a,0x6d1b47f00c7188c073fd835acaf5958b595eb5956b2a5294acab4acab29969598a551545294ab2a8a82aca55154f1bc651ad6b2aca35d56b2a4691a9457946d,0x6217de07bc0d0340010803f8062189a310c62188431098c17fe31b1ef631ad6080207c8061c4f39c6d1b47f88c7188c6217dec63dec6358d644426108003ce7,0x7d27faf584918b5bff89ad1308467daf6885f6c4008885fa346d17db41000aad5414a42a0fd08450260b46d27db4304918bdaf6880200802000401004010c42,0x23f10bec7b1ac6b08438007fc582f880051cea0b5a1507e88a221fb3e73fdfff89ef17fec21182137ff6bdf10022213def13c40017bd285290a82f2fcaf0ac2f,0x11082]) (hintWords 1024 51 [0x25294412074de2412d0f52791c409104010040574400b2504b48a934908ee3310a4d93e4e21a4d324c921a4d240290a63a8e4c93264c92e3227e4a27e4992012,0x262712619825f0d25f074120481d9765a954905844222a5d97a5d96cc932486976599503a2416094a5c96e5137d2796a599605a95e569565457c350f55e94c82,0x27a9e6780f4120d0349de760d4610d8369d6749cc370dc349ca719c26f9b8e09b66c0d26b9a8e0905c59a6680f4402e08238ccd2e4b904a6799a65380e099263,0x278a3a8d0d68c0d435a2c35a28350d435a2437a203710a87108357196324090a1a850d03463684a0e820d4bc24090a06809fc340d27e0d49033a7d240aa9f27b,0x360d8370dc360d837950e50de1e0d435808370de9a0ddc86483659036a64e5a62970de8fa5a950f436875c7186941083da4c3d0d692a44350d690a3c350d43d,0x360daa6a96a410a970dc3672565a8c3fa8929108c4396a1396a0a7c350dc35a7837a40350dc35a2037a769c0de9b358374a6970dc36a14369fc36394369e437,0x3d1fe1f72d670d4350d6aeab528ab2ab0d0ebaaaa90d6a80dc350dc350dc36a00363ac369e8370d8360de553ac370d4350ddca64c36598360fea73a928a5c37,0x2ba4b2b3ac87ea7ab9ae2b70e686a047f1fc7f3a2640e64287dcd5a2920e6b60b2560e6208292e73039ad439ad2b3acab1aa037a7837a44390d4374a037ac2af,0x3f0d6c70d435b18350d0353b2c5b1037b0d2aa8a0db08424b035ac435b0439b02bfaf8399f4399ece84aa570e43990e20af5ce651695307e1f8390e6bc0e6bb,0xa6298a69b26a9b26573d6a4ad2aaceb2a7e98b2c35b28353a435b2435b20a60d46110842b12b3ac835aa435a7e980d4353a435a24a6240a6240a60d4354a035,0x2aaa80350d66d9ae6d999d35b42cb0699a4c3d0f6447496c0fc350feceb31d1108422989029890108429a92c10842740905aca6108e910acd3a6cc2989029890,0xbcb64612f2d82f2d7b58e098ed5381d5b52d1986d3b48ab0741d076d10fc1d0481d0f6bcad6a1a503d0f6d0b3c35b383d0fe6b0f43d0f56e0f6cdb16bbaeab4,0xbcb70bcb6cbc0d0ef38caa2f0aa2f06118412b68aa])) n50_cfg n50_l6 n50_len6 rfl (by decide +kernel)
def n50_d7_4 := [[E,I,FO,HA,IW,KX,LS],[E,FO,HA,ID,IW,KX,LS],[E,FO,HA,IG,IW,KX,LS],[E,M,FO,HA,IW,KX,LS],[E,FO,HA,IW,KO,KX,LS],[E,R,FO,HA,IW,KX,LS],[EK,FO,HA,IW,KX,LS],[DD,FO,HA,IW,LF,LS],[DD,FB,FO,HA,IW,KX,LS],[DD,FB,FO,HA,IW,LS],[FB,FO,HA,IW,KX,LS],[FB,FO,HA,IW,LS],[AO,DD,FO,HA,IW,KX,LS],[DD,FO,GU,HA,IW,KX,LS],[AU,DD,FO,HA,IW,KX,LS],[DD,FO,HA,IG,IW,KX],[M,DD,FO,HA,IW,KX],[R,DD,FO,HA,IW,KX,LS],[FO,HA,HL,IW,KX,LS],[BN,FO,HA,IW,KX,LS],[BZ,FO,HA,IW,KX,LS],[FO,HA,IW,KX,LS,MI],[CA,FO,HA,IW,KX,LS],[FO,FX,HA,IW,KX,LS],[ES,FO,HA,IW,KX,LS],[FO,HA,IW,JG,KX,LS],[FO,HA,IW,KX,LS,LW],[FO,HA,IW,JI,KX,LS],[FO,HA,HU,IW,KX,LS],[BM,FO,HA,IW,KX,LS],[BR,FO,HA,IW,KX,LS],[FO,HA,IW,KX,LS,MJ],[BX,FO,HA,IW,KX,LS],[AU,FO,GU,HA,IW,LS],[FO,GU,HA,IG,IW,KX,LS],[M,FO,GU,HA,IW,KX,LS],[FO,HA,HY,IW,KX,LS],[BK,FO,HA,IW,KX,LS],[BQ,FO,HA,IW,KX,LS],[BV,FO,HA,IW,KX,LS],[FO,FR,HA,IW,KX,LS],[FK,FO,HA,IW,KX,LS],[FO,HA,IK,IW,KX,LS],[FO,HA,IW,KQ,KX,LS],[I,M,FO,HA,IW,KX,LS],[FO,HA,IW,JX,KX,LS],[AN,FO,HA,IW,KX,LS],[FO,HA,IC,IW,KX,LS],[FO,HA,IW,KX,LS,MM],[L,FO,HA,IW,KX,LS],[BH,FO,HA,IW,KX,LS],[FO,HA,ID,IG,KX,LS],[BC,FO,HA,ID,KX,LS],[FO,GA,HA,IW,KX,LS],[EN,FO,HA,IW,KX,LS],[FO,HA,IW,KX,LS,LX],[FO,HA,IW,JD,KX,LS],[AU,FO,HA,IG,KX,LS],[R,AU,FO,HA,IW,LS],[FO,HA,IG,IW,KE,KX,LS],[FO,HA,IW,KE,KX,LS],[AL,FO,HA,IG,IW,KX,LS],[AL,FO,HA,IW,KX,LS],[M,FO,HA,IG,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l7_4 : LevelN true n50_T 7 n50_d7_4 :=
  levelStep_fast (nl := 531) (nx := n50_x6) (hintZip n50_h 5112 (hintWords 32 102 [0x1ef6bcb5a94c16a529784c168da4fb5e60914179505785ad208848b480213f1212248922489184188848c48421144a9024f91412122821184510832122420c84,0x1843108321364218846108da358cffd8c7bd8c21051130eca1fff60a82a47eca24e748769224c127d94f86884222139dad6b5ed6108cfb5ad17c4d6b5ed689e2,0x18423d8c2118d6b051130ec79d82789f163ca7397ec7b5296a94f2c4b151ce46908469094a109f23c8c27c8220c4427e8427c84493e430484da484f848442084,0x293182b3183531826305013050130466307e63048f213ef23c84ffdef21184693e4f904418884fbc8421165213e7211a44914a213e5210e459083213e422c84,0x2208818f6300c380e7781a06fc008800c61fff61dac61dac61ea061e2061fec031ad630c1318260982c0a0280a021404260b1ad67e9fa1826f983f0a1080b0c6,0xf1030ff603ff61ce739da769ced89ce03bce701cfffc4e739ce73b4ed3c4e0380e339d873fce7594ed3a4ea294ff3d4e739ce73b58c61da73b4e061e3139fe0,0x14a2fcaa61d65a9d655aca63aca9398aa2aca82aca33acbf3aca76b18c39c0c3c411033ec601870340df8011000e739ced3b4f1380e03fd8c3b58c3a58c3a80c,0x14000c3858d4b18a8b22a8a99ffb1a94b7ea8fe2a62feb4ad2b52d4bfafeb61d65f9d653a5275952749d652a8a759545515652a8aa3bfe7597e7f9d654a529,0x2205941daf405081210fca72a8275840ce9ffd02c27003ff8800088000000008814a002b50010100129004200040061c00fc407f9ce0880000000061c0a,0x1bf3b4ed3b7ff6bdada52946b5656d7f5694c9499452abed61dadfb7e76b4e7046201800361dab697edface5fc7ff39c073822038227881a0f80e78800000000,0x1bf633fffffe36fda3fb5adfb4e76fd873b0e76b3ff39e3ffffe7630ff39e9ffb5adf9d836318c3fe3f8fe2c39d873b3ec3a58c3b0ec3ed8c39d8761fec635a7,0xe739da769c8f21cfffc4e7594e7f9ce569d27514a7210e739ced3b4f1380e038de73b7edffffffffffffe9fa7dadfffffffe8d6b1ad67d2c4b7f167d9f6b5bf,0xc2aaaaa699a651aa6603fff818d582b5a816a3007ffa41f37cc8f83e807d0047c06f83e800c1f503ff4014007e9f03415ad40a303ff01be63181f57c00f8140,0xab2a0ab28d6b2d56b2d555534cd328d530802008020080200062f804018aa0118020184a1884310c4c00c5f0304b00c5502c4600c490185b50c4317d0310c46,0x10a321066b464f906d89091556aa335a6fa91f4296b2d56549926298cb314aa2a8aa295652a0a66ffed59575594c94994a2fcaa62d65aad65318a632cb5598aa,0xe751bed6b4df52228518c759d87a9d67319874b0c7da98c61d0c630e3630ff630e6312b5592a45aaa4229913112431a26210c651aa6621444114a428845290a,0x144200c42c154200b4181b42108019083200307d0802000a0280a814046d080211f47c00401004280739ce7319863a8e731d8a6318c3c5073fd46420c7630ea,0x108100401004010040008020080200c4800903108621898018be06096018aa0588c01890030be818862fa062308631555552108421084200802008021004200c,0x10847d084210b2acac5acb55acab59508421655a165594cb42cc52a0a82a0a559565415053150541508fd3f42ad655946baad6542108520a82a2aaaa90842108,0x1473a9871b3ec61d1b42108fa1084210a2550b2208b456a4a91484188821908411044210843106220884210422108421084210847d032208347e24f922aad548,0x15dffd1d5740f03d60ff7bf5fd604a5207ad60fabe0effaa030e7a9cec61d6761ea759d876218741ce861ccc430c73a18c61d073a1874310c31d084218767d87,0x4c00fbf033abe8fb5eafa600fa901bbf50fa3efd03e8fab58babead3f4ffebeffab677ffff59f5f47fed7bf5ffa6ea529e9bffe83bf075fd7f7bfe83bf00faf,0x1ad6afbd584c60fc3d4742c318293183f59ba60d4dd304c60a0260a02608cc60a4c60f57d5a689a2fbd5f41d077bdef41d0004012c1deac401892012862e8fa3,0xdf8fc84fc7ebeffabfb3aa2209ffabbfea884fa95def7bfeabbf57fe327c83fc4848affdefd7f4a7ff577fd5757d598260acc609ba60f43d0f43d085010982d,0x1673b58c61d7deafaa67587ef7bdeabaa3b1875f7ab6a52dfabb1ea96b3afaced7abe998cea586eabacea3ace8d8cefd8cead6467564a917deac845ad2931124,0x129085e008501a7c294853f0fca12a8290842a0ad61fac265842b0982a587ffffc29485412fca15857f58565596ab5ac2b2a1650982b2fd6b287eb2ad65eacfd,0x165086bd0842150421f842158426093e1098247840108621ffc210c42b28435e842109c2109c210fc21085410b0e10fe210a02108426085610fc21304210c7ff,0xdf6b3e0fc41f5015f0441100c1f503ff40140603e063140a814a07fff0358c07d5f003e0502210842140421404216b024f90214042108421fffe90a034f8521,0x1801018250040188031500250c421886260062f818258062a816230062480c2fa86218be8188626304c5558c6b58aad54c00fff0318b056b502d4606d3ffa41f,0xc6098260b1a1420284051f085010982c6b58aad5413183f0a1080b0c60a4c60acc60d4c6098c1404c1404c1198c1f98c162aac635ac556aa100401004010040,0x3e00440a0294061ca7594e949d653d4e52a8a72a8a5594aa2a8fff9cb539d654a529528bf2a987596a75956b298eb2d4e62a8ab2a0ab28ceb2d4eb2b155630c1,0x12030bea18862fa0626086315555546318aab5546208c40a028118823f030118a00c8ac1fac6b507d71518098c4068b220183e88814004631044150281f07fea,0xc140501306318c555aa83f318c130466f98c1f8508406aaaaa318c555aa84010040100401000314402008020080250c4218862600628818258062a816230062,0xaa515452acab2a8a82acb12a8aa546318956b2aca35d56b2a5294a9458955555546306260a8c13182c318313183f598c60fea631826305014050140428084c1,0x8121081210218902821144a90245048488484f900421224890c12122121024892243108a21224218845acb55958b596ab5956b2c6318956b2aca65d5662c4aa,0x5f50c4317d0310c46309ab7ad80fffe0635601bea05ad2649beb37d261a4c0480c6401005810040140401403010003c0d581e05acc601809018df0201f47c00,0xc13b18729ce5098c130466f98c1504a8285ab7afe9327e6599261284a1284b12046188625ac43588c610cc218862fa0621306317c6c12d631546b118c312466,0xc66a4c4234c66accd4990851104529042296a42cc8419ad193e41b5a42357ffacc949bea47d0a394e5384c1284e1618ff598a6304a1284a128421084c140501,0xff630eb210a931086098a13182521025094210842d211a55aca13182a095050b4c4598a6305013110131066313e6310c6231ab2548b5b56422d6d624c4493ed,0x1a76fda7f9cff098c10fcc6307e1421013ace759ce6330c759ce63b18759ceb321063b18759ceb32526fa911428c63acec3d4eb398cc3a5863a98c3a18c38d8c,0xff39fe6420c76b4ff39fe6fa52937fe8fa3e631cf53d4e74a529f9d283a4e939ce73a4c731cc1a98e131cc1698c1d98c60983f3182138501f84e10842108421,0x625ac4f5bd69da76b4a57f07c0b0281b0240c0529f0328600df502d660253501b6a0200802800781eb03c0b58129483740028002d6039ce73a4cd49d29f9fe8,0x16d4a5bf553ff53feb7bd7b4ed3fdad2958942509ea17d625094310c4b1ac431ac431892310c421884c18c5f1b05f58d6315463308c31892330bea18862fa062,0xeb39d6c38d9f630ed4a5bf5463152d64634c4a916b6ac845af7b4a4c4a93e66ed292249f6ad295a3ea2208a57da4f914b5296d5255ff8c9f20e9f693e46afff,0x3e7f9e9f3ffe8fa3e7dfffb398c6fef7ffa3ffdff7bf9d8b3b0eb3ad67fad8761eac398ec3b12c3ace75b0e6625863b0ec8b0eb39d6c3a988630f15454c3b3ec,0x129528bf2a98b5956b5952b594a52fd655acbf5accb5956b31545295655acbf59565317eb594a7f9fe73a527f9ea7fd7e739fe83ffe73ffe7420ff3d3ff3ffe7,0x3e0403e8f800c3b19f67ce939d26330df36fe6098c60b0dff98dff98c3a18c6405013010061d9f38421f982630414304df421084a529fa4aa2a8aa2a9bffb529,0x121d9be6304df353e1a21084042167fec60074f818c582bfa817f619a6f9be6f8fe60241ff98cc020080200802808028060200c0500c60280a18c0303ff01be6,0x3e81885b60d8317c636096318aa3588c61892330bea18862fa062188c6118cc350cc37fe633de6318c2408cc3b2870fcc131826a1822a2108430ec67d943a4e7,0x272102809c210842c393e43fce7f84c60fc284202c313e621cc4d98c109024f98863118f7b18669be6f98511304f13c48119836086360862188c610cc218862,0x39087618e6384c7]) (hintWords 1024 51 [0x825c082b59d991a690b082919d820a68209d74b4820f6583c20e759301d440100612f2e10b0b80b03db80bcb7d2910ad3b7add0a4294a2aeb48612f0422f0ce,0x38214380e038ba8380e0850e08521438964388843876c85214384a2ea20ae610835ba45aba05ab9ee62085a04ae521485b92e3b52697697120882b88829a082,0x22224c122481d248920749324c9304892b626e8889380c1d0749291ddd0b0380e0853c485b9c38214850e25a3c4380e1dc654855c8850e038215290e0380e085,0x2f3bca76bc48e048f2bc0f2074f2074123c88e926480741d3ca75bbc1dbbae49d01db8e730fc1d048120741d07623076ed9c41d2d6d99c0af9bc3f04aecbae71,0xc904afbc067921af5c00afbeae638e7838cafbd012bfc1dbfafdbf2fbbe8f62ac1d074ab074f5076f9be276bdcf692a2c8141d3d41d0483f07412bdaf5bd08e,0x2c240900741d0481d0b306048908181d076dc9f0b80741d2403407412b6c34c1490c1303074340d01d074120d2db240902401d07434bf2e79e88abd812c0b00,0x1d048ff3fe8c32cae32ccb32ccb108902b9772b8bd0b0c9a20c83230a785e0c370c0b0421084277d764bf0b10b0a5d43f07412c2442108df37dde5d173c2307,0x860a8c921b00326eaa428f96cc8218c8c55e42c5792c4c9c4b140a8c93270e320c84be8bc4de3c4b122c0b02c311c428cba68a10842789782c30fc3aff0fd27,0x17d0d01d04b20c7c294a0294bb1ec74dc0d0dcc70350d6260d52baf6260d60779d7c5ed28a6b158971bc6b193729a895e6c5c75a4d7ac3ccfc612fc5c86c58e7,0xa5e5d935e8c8b2118461])) n50_cfg n50_l6 n50_len6 rfl (by decide +kernel)
def n50_d7_5 := [[FO,HA,IG,IW,LO,LS],[AX,FO,HA,IG,IW,KX,LS],[AX,FO,HA,IG,IW,LS],[AX,FO,HA,IW,KX,LS],[AX,FO,HA,IW,LS],[FO,HA,IG,KX,LS,MN],[R,FO,HA,IG,IW,KX,LS],[FN,FO,HA,IW,KX,LS],[DH,FO,HA,IW,KX,LS],[FO,HA,IW,KV,KX,LS],[M,FO,FT,HA,IW,KX,LS],[FO,FT,HA,IW,KX,LS],[M,FI,FO,HA,IW,KX,LS],[FI,FO,HA,IW,KX,LS],[M,FO,HA,IW,KP,KX,LS],[FO,HA,IW,KP,KX,LS],[M,BC,FO,HA,KX,LS],[M,R,FO,HA,IW,KX,LS],[FO,GD,HA,IW,KX,LS],[EI,FO,HA,IW,KX,LS],[FO,GP,IW,KX,LS],[FO,HA,IF,IW,KX,LS],[FO,HA,IW,KO,KX,LI,LS],[FO,HA,IW,KX,LI,LS],[U,FO,HA,IW,KO,KX,LS],[U,FO,HA,IW,KX,LS],[Z,FO,HA,IW,KX,LS],[R,FO,HA,IW,KO,LS],[R,FO,FU,HA,IW,KX,LS],[FO,FU,HA,IW,KX,LS],[R,FH,FO,HA,IW,KX,LS],[FH,FO,HA,IW,KX,LS],[FO,HA,IJ,IW,KX,LS],[A,AX,FQ,HA,IW,LS],[AU,FQ,HA,IW,LS,MJ,MP],[FQ,HA,IG,IW,KX,MJ,MP],[M,FQ,HA,IW,KX,MJ,MP],[FQ,HA,IV,IW,KX,LS,MJ,MP],[AU,FQ,GU,HA,IG,LS,MP],[FQ,HA,IW,KL,KX,LS,MP],[FQ,GW,HA,IW,KX,LS,MP],[AW,FQ,HA,IW,LS,MP],[FQ,HA,IG,KX,LS,LX,MP],[FQ,HA,IG,KX,LN,LS,MP],[AU,AX,FQ,HA,IG,LS,MP],[R,AU,FQ,HA,IG,LS,MP],[FQ,HA,IG,KP,KX,LS,MP],[BG,FQ,HA,KX,LS,MP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l7_5 : LevelN true n50_T 7 n50_d7_5 :=
  levelStep_fast (nl := 531) (nx := n50_x6) (hintZip n50_h 2988 (hintWords 32 102 [0xe70843b31ce609ea73850709d2749ce7398e60b0c6f9827305863ffe6398c13858142027f8421084c1405013058767d87f9cff0fcc6304c179be6307e142101,0x2c3b3ec387e6318260fcdf3183f0a10809ce7387e63983f37ce141c2749d2739ce739cdf3982731c27398e1f9ce6284c7404e12a0a73fd273a5263ffe7fa0e7,0xa5514eb2a8a82aca5414c7ffceb2fcff3aca64a4ca517e5530eb2d4eb298c531d65a9cc5515654156519d65f9d6531cc1618cc31cc609c2c08421098280a026,0xe821227210e839e27630edd908d69c843a4e749d8c3fe288a22c324cc52186420ccffd864a4df523e85317f59969329685fd7f5b0eb2fceb29cc93aca63a4e6,0x6218be81886218c4739ce72113f3a4e739d6539fe7394842a8a73fce94b4eff9ff139ce70ed2439824f9ce141c2749d26310fb211a939087fb58c630ec39d87,0xb4d4156ac066b0094980a0200802809481a96a5a96a5ad4a5291344d13c491244d18c4d1886218863124621884310983309a36096318aa3588c36092330bea,0xa551545294ab2a8a82aca55154d6b5a55acab28d7f5aca94a52a517e55352d4a5ad4b5a94a52d0340907c0d024006b5a0683e048129481b400280031a6035ac,0x3e007c003180d318cd6348927d89ffd21318214202d27c9f087e8211a6f9be63180640074350c0218c45acad5958b315ab5956b2a5294b52b2ad2b2aca65a566,0x10842024234df33cdf31902118c6250c227e866ffed699a6f9be64010040100301006037f4818d582bfa817f3007f480c6501004014007e9f03414050c0f80c6,0x481186318be318862188c610cc2188431098318c5bd8c6c12c631546b118c31246617d4310c5f40c43118c2698c6693e4a04344358d26c94627ff484c60fc34,0xabfacab28d7f5aca64a4ca517e55108c21184224c630426098210a0280b7e9fa69f4fd09318c4498a4aa4df3190529be6f99af7b68d337e6f9be617c4d13c4f,0xe739cec61d8c3b0ec3b1244a487491044128d235a4fb1ac5acbf5958b5976b594c62a5264fcc5319662aca63556629545515452acab2a8a82aca5414cdffdab,0x2800318022484224844a5a4fa7ff2118430484da48409104a13e421165213e7210e4510a4793e4590862136421884390873908741cf13908749ce9fc511444c6,0x14310c5f40c4313182627ec66da9db1294a5808822088220880c01d3e063160afea05a4c0da769480d46fd540201f4500a030140318907c094813b4a4146d000,0x18a529515454ca7d8aad54dda53f6fd51fc54c4bd8c6a5894a5228898278922489ac6086c1246218c431892310c421884c60c5f1984b18c551ac4618c491985f,0xab5458729d653a527594e939587596a73156b298eb2a4e629545394a52954552caa2a0ab29e9f397e73aca94a52b28cff3acaa517e553155631a962ab553151,0x126024066ad295b0110200a0200a02c0a044110300f0318b581607816b0240df801f000ec61d6b62ce53958b1bd6b5a5294ad295954552c0a01ce5294ab281eb,0x631246617d4310c5f40c4312d625ad8b62feb5ad295894259ce52acab7aca2544ec61ca7397eb7a5294a94a2c4b1514ac00dff0318c5bd637ac1502d6c6a589,0x101618c1498c1598c1a98c1318280982809823318293182cfadef5b1a962d29589426094258942531821b04b5886b10c4310c421884c60c5f1b04b58c551ac46,0x12b29484394a52954551c84397eb5aca94a52a5162553164dad65390e4290a4390e462d2b6182630566098c160501585010a0213058d6b1694acc1324c1f8508,0x10041d403fdff01d60f9cebfac0903fe007c005ac0739ceb39c84397e739d6539d2749ca5510853acab57c8439ce73aceb3ace019ce75808b5918b39c843acab,0x84397e739d653a4e93a9472fca73908739ce759d6711d6b590eb113e739ce739fe93fd67f9d6707ceb39c1f0240c3fcf53b0eb38fe7a9febf9cc74a52737d47,0x2739ce7a24eb39d67508e239d625094718be33ad673ac4310c4310862130e33fcec3ace33d4eb398633a4663fd4310cff40c433ad6239ce759c8429d655a9e7,0x3ffffffffff1fc7f18f9ce739cc14982b318263982c398293983f598e60d4c7304c609c280ac2708421098280a02609dad3ace7585263182608cc93183f0a108,0x24e739ce73bfffffffffdce77dd0fbbeeffddf77feefbbeefff18fff1fbdef7bfff7be2fffffffffffffffffc63ffc63f8c631ffe3fffe3f8fe3f8fe3fffffff,0x1df749ce739dffb9cefb9ce77ffffffff77ddf743ffb5adffd9d7fbbfffffffb3ad673ad673a73ffe739ded6b5b36b59d675ad6fffee73bff739df75f2e73ad6,0x32ebe6f9be6f97660e7672ebe6f973beefbbf6b3b36fb9ce739d673bffffff3fcddfffddf77ed6765ce87dceffdce73ace77dce739ce77dce73bffffffffcff3,0x3fffb9dffdad293ad294a5f97e52949cef4bffffffffdbf6b5a5697ed2b4a5295a73ffe769fffffc1d0741d0765d9765d9739ce76318c63ffc6318c61d0839d9,0x3fce4ed69ce53fcfd3ffffffcad697e52fffdeffe73fdadffdad6b4a5294a4e77ffffffff94bffffffffcbf2ffff297e52739d294bffffff297e5273bff94bf2,0x2d2b4a5f97e56b4bdfffe56b4bd297f93e7e7f]) (hintWords 1024 51 [0x1801084207412c5c2ca671d24042c99ecb7a967ad7f21b25c9086b7695218865fb23a7628c831b7ab160b086c5886a731fc68902192f21886a6c8621a27c65e9,0x32622b22b82a322b2d60aa722b2c24322cab27c84b92e7080fc1d04aa610842caf2ac8530ca4dd1685a844ddca05ab7ea2169ef6045a10842a96a47bb2737442,0x82400900b0824b6e2cc6e1b3882941f36202c61f30243300d01d04b300f4347c986ab04210985aae080772f0d01d048420d042074121088a24183cb82cca5f0,0x1094090442101411024050140904411024090441d07409074090741d0741d0411445411024250940908405014212f1150741d2f2403f0fc1d0482c2e082cbb18,0x10e43d0d4350d4390dccc1701c0701c14bf40200afc0087405c17cc90d05c6318efb1d06318c1705c17ccd0ccc90c42c140510b05017052fa1144501c0741102,0x314469190a42900816c48021705c1705cc1c4501c0701c0715c57c087715c0701c1701c0701c07cd00701c1418c63c047418c0705c0744332433344390ec010f,0x171704a008021281705c5c1704a128294350e43b2243d0e0a50d4390ec5d0f4390f4350d4350e4351b4390ec590f4381643d0dcd50d4390d0a4294373546519,0x205c020085c17002c9844])) n50_cfg n50_l6 n50_len6 rfl (by decide +kernel)
def n50_d7 : List (List Nat) := ((n50_d7_0 ++ (n50_d7_1 ++ n50_d7_2)) ++ (n50_d7_3 ++ (n50_d7_4 ++ n50_d7_5)))
theorem n50_l7 : LevelN true n50_T 7 n50_d7 := (LevelN_append (LevelN_append n50_l7_0 (LevelN_append n50_l7_1 n50_l7_2)) (LevelN_append n50_l7_3 (LevelN_append n50_l7_4 n50_l7_5)))
def n50_x7 := toC16 n50_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len7 : 368 = n50_d7.length := by decide +kernel
def n50_d8_0 := [[FO,HA,IW,KX,LS],[FQ,HA,IG,IW,KX,LS,MP],[M,FQ,HA,IW,KX,LS,MP],[EF,FQ,HA,IW,KX,LS,MP],[EG,FQ,HA,IW,KX,LS,MP],[EH,FO,HA,IW,KX,LS,MP],[EH,FO,HA,IW,KX,LS],[EH,FQ,HA,IG,KX,LS,MP],[FQ,HA,IW,KX,LS,LV,MP],[FQ,HA,II,IW,KX,LS,MP],[AJ,FO,HA,IW,KX,LS],[AJ,FQ,HA,IG,KX,LS,MP],[N,FQ,HA,IW,KX,LS,MP],[FE,FQ,HA,IW,KX,LS,MP],[G,FQ,HA,IW,KX,LS,MP],[FF,FO,HA,IW,KX,LS,MP],[FF,FO,HA,IW,KX,LS],[FQ,HA,IH,IW,KX,LS,MP],[FG,FQ,HA,IW,KX,LS,MP],[F,FO,HA,IW,KX,LS,MP],[F,FO,HA,IW,KX,LS],[F,M,FQ,HA,IW,KX,LS,MP],[CE,FO,FQ,IW,KX,LS,MP],[CE,FQ,IW,KX,LS,MP],[CS,FQ,HA,IW,KX,LS,MP],[FO,FQ,HA,IW,KX,LS,MF,MP],[FQ,HA,IW,KX,LS,MF,MP],[DD,FO,FQ,HA,IW,KX,LS,MP],[DD,FQ,HA,IW,KX,LS,MP],[FO,FQ,HA,IG,IW,KX,LS,MP],[M,FO,FQ,HA,IW,KX,LS,MP],[CE,FO,FQ,IW,KX,LS],[EG,FO,FQ,HA,IW,KX,LS],[CS,FO,FQ,HA,IW,KX,LS],[FE,FO,FQ,HA,IW,KX,LS],[FO,FQ,HA,IW,KX,LS,MF],[E,FO,FQ,HA,IW,KX,LS],[DD,FO,FQ,HA,IW,KX,LS],[FO,FQ,HA,IG,IW,KX,LS],[M,FO,FQ,HA,IW,KX,LS],[DY,FO,HA,IW,KX,LS],[FO,IA,IW,KX,LS],[CE,FO,HA,IW,KX,LS],[CE,FO,IW,KX,LS],[EG,FO,HA,IW,KX,LS],[FO,HA,IW,KF,KX,LS],[AI,FO,HA,IW,KX,LS],[CS,FO,HA,IW,KX,LS],[EW,FO,HA,IW,KX,LS],[CZ,FO,HA,IW,KX,LS],[FE,FO,HA,IW,KX,LS],[FO,HA,IW,KX,LS,MF],[E,FO,HA,IW,KX,LS],[DD,FO,HA,IW,KX,LS],[FO,GN,HA,IW,KX,LS],[AO,FO,HA,IW,KX,LS],[FO,GU,HA,IW,KX,LS],[FO,GX,HA,IW,KX,LS],[I,FO,HA,IW,KX,LS],[FO,HA,ID,IW,KX,LS],[AU,FO,HA,IW,KX,LS],[FO,HA,IG,IW,KX,LS],[FO,HA,IW,KX,LS,MN],[M,FO,HA,IW,KX,LS]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l8_0 : LevelN true n50_T 8 n50_d8_0 :=
  levelStep_fast (nl := 368) (nx := n50_x7) (hintZip n50_h 6325 (hintWords 32 102 [0x1de779d2769de749ce739d0779de741dce739cfff9c96b52fca5f77e1083a0e1c310839def3bfffff7fdff7fdfffffffffffffbdfffffffffffffbdfffffffff,0x2709ba7e9b87f85bff85bf0b5e10b7e10b420ef3a16f3a161ce16c4e16d4b5297e5f94a52fc1d083a1283b5087e0e941c3841df841da84bf784a0effe1283a10,0x1ce109c3141c3141da84bf784a0effe1283a10779d0779d070e02b7edffffffd5ada83beed4210b41d0741de77ddab59de779ce739df9fff3fffff9dad39fe7f,0x1c380b5083bf083bf78420effe1083a1077fd0741dff41d070e0214b5290e4294a5213a0e93a0e83a4e1384e9384e13a4e739ce1886217c631485a90e5213850,0x3e3189e318be337c4317c4310c6218be31886210c6210c62fffff809d083bf07420e83a0e1384e1384e1384e779ce838621885f18c4310c4310c4e80a1073842,0x4317c7f18c4d7bda3118df1985f699bf36cdb30c5f17c4310be2689e278be817cc318862188621886618be31886210c42f8c62f8cc2f8c62f8cc2f8c62f8c62,0x3f0839ce739df841bf7b7ed337e6d9b6647d0d43d1f37d08f99a3f8de378fe61ff66ffc7f40fedf9bedf9beff9beff9bff37d1f37d1f36c7f37c7f30c5f1fc63,0x26398e63fffffffffffffff83a0efc21083a1077ddf77dde779de73bce741dcff3fffff9ffffffe7f9f83a108620e77fcefc1d083a1083bf083bf07420e83a0e,0x3f6f8c761ffe3ffef6fdafffdadf1ffe3fffff85b16e43ffffedfb73fffffe3ffc7effedeb7fffb5bff7bffffffff9fff3fffe3d4e16c587398ed61ce6398e63,0x3e3d6a5fd425ad4bf7d4b52fff52bca1ad4bfa8487ff8e5ad4bf297ffffff52febdad4b83e0c7fff07a96bfa97e521fc7f1ea43d635a97c7f18edfffec3fdbff,0x3fb4a529fffff4bde9ded29fefe3f8d2378ffb1ed23ffc7ff8ffbd8ffbd8fe9d8fe9d8f7b4ff7b1ff7b1fc7b1fc7b18f52d6a52fc87294a43ffc7a96bfa97e52,0x3fffffffe7ff0fc3ffff3f0e721ffffffffbfeffbf0ffbdc873fcfffffe7fffe7fffe7f10fe390e7fdfffffffffffff3ffffffffff9fffffefc2107a5e9da769,0x1df83b5077e0e83a0e1bbeed3beef3bce739cef8ffffffff1ebffd7c7f1ba107387f70ff077ff076bf077ff075e1077e107420ef3a0ef3a0e1c20ec420efffff,0x25ad4bf297c4210a5a1485297c5f17c621885f18c52d0b5a90e5210c431084210f42d6a5796a5f95e50d6a5fd425ffe85a97fda16a43d0bffffc7ff8f5ffe870,0x3ffd09e278be2f8c43fffe318b5afff421886218862108421ffe31fc7f18ffaf8ff8febf718fff1dff018fff1c3ff10fff10ffad0b4296b5290e4294a5210c62,0x6310c4310c4310c421885f18c5f1b05f18c5f1b05f1b3e3189e318be318b6318be218be21886310c5f18c4310ffffffe2ffc5afff42ffc5afff4ffbfe2ffc42,0x3f11ffecfbfecfbfecfb76cdb7ecfc7ecfc7ecf8fecf8fec1898cf8d8218be3f8c6267fec18be3f8c62635ac7b5ed18be2f88621444c13c4f17c4d18c4360c5f,0x20e1bbcef3bcef3bce739ce83bcef3a0ef8fe31ffff1fc7f1fc7f1b870841d070e18841ce1fdccfbd8c6b59f6bdac8c5917c7f1fc5bf60fff63c6f1b47f1ffe3,0x439fc6310e7a18b531cff3d4ef318bf3b8a1318bf380bf318bf31886398fff18fff1fffff8e0e841d083bf077e0e841c3841df841da841df841d7841df841d0,0x63fbc63ffc63fec63ffc43ffc43f8f421ffe31887f9fc731884318b939f04318b939f1ef7bc42108539f04f13c5f17c7318a7f18c531cff39cc5314c5314c53,0x63ffffff8fe317ffff8c5cfff8317ffff8c5cfff8f7bde317ffff8c42fff82789e2f8be318b431fc7fd0862188621886210c42f8c7ff8c7ff8c7ff8c7ff8fff,0x2d6ffed675bd69da16b0ed6fdad0b5b9f7f39fff3ef7ff9fff3ef7ffffffffc1ffe378de3a0fe3ffc7ff8fffe7f9f1ff9f1ff9b1ef9f1ff9f1ff9f1fc7f1fc7f,0x62f8062f8062a0062f806218c4317c5f10c4200802008020080317c5f10c5f1fc56fdad39fff3b4ed6fdbf6b5b167db56fd8561ced6e4ed6fdbf6b5bf6e5a0e,0x3ff1ffffffffffffffffc7fffc6317c1f00c4317c1f00c4f7bde317c1f00c5fa7e8f7bdff18c5f18c5f18c5f00c5f00c5f00c5f00c5f00c5f00c4318be018be0,0x1ce001df1c01077e0083b5083bf083af083bf083a10779d0779d077c70041d88020e1ffe31ffe3fffff1ffe3fffffffffff8fe31ffff1fc7f1fc7f1fc7f1fc7f,0x273d00001d8431880300c0300fe0003e0003ff1800318003fffff1c20e8020e83a0e83a0e0380ef3bcef3bce739cef83e007fff00060180601ba0384010,0x2731cc731cc7304c0314fe007c131880314c131886210c001bc00c0c001fc1b003e0fd280000020081f04fff07ff3f8003f8bff00c0200fe2f8c6200c0300c03,0x39fb0f9f18ec3ffc7f7dedfb5ffcb5b83ffc7fffff0b7edffc3fcfdadfe7deff83ff0781fb7adf072d607c0f07c1f07e7ffcffff83fa98ed8b7fe39fe63b5be3,0x401b04018060180600000000c6206a4204a4300c03f8000f80000006207c00f800310042fe0007bc00f8360008401881f003e000c40f8003b6b9ffdbe3ffc76,0x1a90252180601800007c7a06a5fd0352d6a5fbea5a97ffa95e50d6a5fd425f06a5e06a5f1e81a96340d4862180031306000c6000e9c00000e001f0038000063,0x352e73fca4bf297ddfffff077e0e00f82ff01070beea7bdea3b9f1eb52d03529024394a521800397f5ad4bf297c0000240d4bf2903e0f8380e001fff012d0f5a,0x1f80adc67194ffe9ffecdbffcdbe737ff8c5cf80df0706236f7fc738f7f31fe23e8f88020739cfff9ce719ce3394e50dfdff7f37fe600f82ff00330b8847f9c,0x37c47d1fffe7ffffff9b7ff6fe9fa1b7b37d08fce7fd52dfb535ffffeeffddf753def51dff8c5ff827f07c629ef78fbf1ce004200c5ff83ff07c62f8c5f802df,0x5ff8c4317c6310c627fdffffffffbdfffffe3fffe3fffe3fffe3fffe3fffe3f8fe378de3a0fe3ffc7ffffff7bffffffff1ffffffc7fffe6d9b69ffd366d9b9b,0x366d985f1344f13c5f40be6f8c62f8c62f8c62f8c6231862f8cc2f8862f8862188621886219862d8c631086210c62e0c62f8c62fe06318bef18c62f8cdff8c43,0x283303fb18f60f9866f81004028000c0300c03d8c7b00cd40028007fe0e37e0a3780c7fe07ff0018cdf07c1407c1f1fc1fc181bc6c1f1981bd81af7b7ed337e6,0x621b062e0c6310c4310c431086210c62e0d9818c4f18c5f18c5b18c5ff8c4317fe310c5f18c43189bf7b5a669b66d990040100400c0401a0a0fe068fe0a0fe0,0x7f9fc7f9fc7f9fc7f9fc1f9fc1ce03801cf8318060180601fc00f801ff819ce318d6b1ed7b4511304f13c5f1358c18be360be318be318be318be318be218be2,0x27ff8c439fc6398c6218e6f7e26f9e3fc9cf9ffefff9ee7fffffcfce7fe7defffc1f9fe7f0727307c0f07c1f07ff89ffe39fff89ffe39fe7ff8e7f9ffe39fe7f,0x27ce4e7c7bdef14e7c13c4f17c5ffcc73fcc73fcc62fcc62fcc62fcc62fcc62fcc62e0c6398c4310c4310c431086210c62f8e7818e6f18e7f18e7b18e7ff8c43,0x6ce03e3e03e3683e3e01a3e0220883e0e0c7c00d80180601807f003e0073e018d9fc739c07dfce601f6ec1b6f01f0701f0701f1f01fc301fc701f1b01fe0393,0x37cdef7f370df360dfe0f9fe639f30cdce210847f9c673fc67e9fa1bfbdfcdc30f9fe0cdffa3e8ff3fc6738c67dade33ed7b580882208822088180ff063e03ec,0x3e8fcfe3fcff834ff8fcfe334c7ffcfff1cd9ce336ce1b9b6ff66dfcdbdb3f8e7386fbf9cc1bfc33228623e8f9908370df47d1c3319ce738c6739fe739fe18df,0x3e36ce6de6dbb9f0db36cc89cda8fa3e6420cd9fe7f9b67f9ffff9ffe69ef7b998df9a1089ffff6cff36fe9fa1b7b37fe8fa3fffff7b9e3ff9bff89f386fa3f3,0x3fffffffffffffffffffffffffffffffffffffaaaaaa7e9f556aafabea5294afabeaf8fe350ea3a0e83fabe3fffffffc7fffc7f57c7f57c7ffec7bffc7fffd5f,0x3ffaaaaafffff556aafffeafffeafabeafabeafffeafffeafffff556aafffffffffffffff57fff57fff57d5f57d5f57ffb56fff57feaffffffffffffffffffff,0xdf423e668fe378de3f9b63dff7ff8fe81fdbf37dbf37fff7fcdfffdff37fe6fffe8f9bfffa3e6dec7ffffffffffffffffffffffffffffffffffffffffffffff,0x363fec7f4fd3b4ff7b4ff7b4fd3b4fd29da7694a53bda7ffffd3ffa7fbda769fef694eff4fd13ffa77fdef7b4effbffe9ffd1bf7b7ed337e6d9b6647d0d43d1f,0x3e6fd3e6ffcdf47cdf47cdbdede97a769da7fb4a529fffff4bde9ded29fefe3f8d2378f7fded3b1ffe3ffc7ffef7b1fffbdec7f4ec7f4ec7bda7ffdef63fff7b,0x3ff7d0691fd43ffc7fffd7fffd7ffafe9daf69faffffabebfffeafafff1b7ff6b4cd36cdb323e86a3e8f99083369f6fe9fa6ffbdefe6ffd1f453edf9bedf9bf4,0x3e95fd5f52d4a5fd4957dff7ffeffbfebfa52ffa9fffabeffafeffafff5fd3b5ed3f5fd5f5fd5f5ffef7fd7f7ad3f4fd694afeafa97f52bebfa92af8fe3fafe3,0x3ffffffffffffffd9f7b18d6b28d7b5918b22f8fe348b7ecf8ffffbc6f1b4741ffe3fc47ffb3effb3effb3eddb36dfb3fffc7ecffff1fb3ff1bd6f5a7e9ffd69,0x3fffbfe3fbfe3fd363dd3e3ffffff8ffffffe3ffc7fffffffffffffffffffffdffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x1bfffffffb3ffffdbffb7ff8fe3fffd9ffffff67fffffd9f6ed9b6fd9f8fd9f8fd9fffdff7fe9fa7e8f7fffffffef7fff4a7ffffffff1bc6f1d0741ffe3ffc7f,0x1a669946a991f57d0afa148fabe6da37f47dbf37dbf37d5f37d5f37fe6ded0dffdaaad546fef7f37d48fa15f37fffffcccffd8cfb5bf67dbf6b231647f1fc7f1,0x2bf5fd29ffd5fffd5f5ffffffd75555494250a45508521485215bfa368da3f4fd155aa91b4a7e8fa91f42be8dabe8dabe8dabe8dab7b47f68fa36afa36aaaaaa,0x15f67dbb66dbf67fea67fec556aa6ffedfaa3f8abecffffffb2abaad3f4ffebafeabffd5ffabebfabff57fea4fd5fffd7fffd7ffafe9daf69fafff57ffffaff5,0x3ff8fe3f5294a57e2a8fd51ffe2aad55ffffff547f157ff1fabeafabeafc76adc7eaffd5f8fd5f8fd4c5558c6b58aad55f67d5ffc7ea52bea8aa2affd9f57d9f,0x17f56d7fded7fded6d5fd7f4993f36d7f37f69fb7e6fb7e6ded7ff990a4296a42cc841be6fa3e8f99bffb57ffacc949be6ffffff9bea47d0aaaaaa8fff1556aa,0x3e6fb3fffb3ffffcdfdefe6f9bfffffe6ffd1f47fff5ffebda769feffb4ed3b5fd5f52fea57d7b5255fa7e9f5ffff5ed29dfd54ffd5fded7fded7fdaf7b4fd5b,0x1294fdbb4ed3f6b7ff6a7ff4b5296fdbb4ed3f6b69f6a7ff4b5296fff4ffe8cffd9b67cdfdb7fb36fe6ded9ffffff37fffffcdff99914311f47cc841be6fa3e8,0x3ff6ff6ddb7e6d9b6647d0d47d1f32106fb7fffb7ffffcdbd9bff47d1fdedbfffcdfffcdff9be8f9be8f9bfff9bfff9b7f6fd3b4ed3f4b53f4ef69da76dfeda9,13]) (hintWords 1024 51 [0x15008170581705c1a068154ac2c059291101705c1a0b02c0b02c4a9290b02c0481d0481d0481d0481d0481d4a03f49d260b02c0b02c4952448c1d048120481d,0x15054100404705c191341149044064451301d0641a1284a1284a129241292e0b016060124b69c0b0160080211c020081700802118460092a11c461184605c02,0x470a4540a44a150290a42911c4a0641b0682c0653204010040104c5300652f040120643f0652d0642c0642c1384e074120641d1341949015054150541506447,0x171281a05c1705c4a05c1705c170080211814050461284a05c171281705c4a1184600933120460a454154540a455154291504a1285412829154540a4290a532,0x124070171281705c1705c15a942c058171705c1705c1705c1705c051341104c1304c1304c1301500815008150081500802008161181605c4a05c020081a06817,0x2919829198170a4290a4290a4460a4290a41a0a4660682906866118170a417068290681a068290a53a0481004810041394e1374d81004812a91330b02c07412,0x46118020093b11c46008021304c130020540200817008160a466154660a4551542919817198291541705c6605c29154550a4661a0660e81719c290a4294e848,0x200869128020093c008020081000802008020080200802130020084c0084c0084c0084a1285c1705c4981605c1805012008020080200802008020080200802,0x2c0b02caad2d074120481d0fc11071260541505444110150541505410112ac044114984c1144707412044020081500802008020080200802008021284a00802,0x2044020546b1ad42130101304c1304c1304a128441104a1284a1284a120151281611044504441184c1304c1304c0b019040105013f4f8194f410048100402c,0x110703f0081500815008020540205402008020540205402008020540205402008020401000802ac80204402044020fc02130021140200847008020740204802,0x151304c0481012945008020086d0080205c1a05c1a0b145064190b010048120401204019041440fc3f0654304012048100402c0fc2c0feb10fc1d0481207526,0x110404c1304c1304c130180541805418050180501405014050180501805018130181301505415054150545014010044101304c1304c1304c51d460501614015,0x460d073008340084c0084c00802009460d0020084a1284a128461192511c4606c15128161241505415054160501605015054505245052014058160501004123,0x4c1303400815040340080200802008160583d008020695005c5205d4f5394d5314b1483d00802050140d034148340d00249c730d0440447311044054150654a,0x1911815055541184418c44110480a4470a44c1307452c1705c1a05c2905c2954d481104a1284a1705c1712811010055520b01605c140444451c5c0541554446,0x120401011c4711c571184611c02118460080200846118461dc4a530171d87605c1705d490080211815054461184613002130460084655446110440642911829,0x1d04812120781e05056450560501e010131430404c4f410130780404c1e010131360404c4bd5755850040110401d0401d0401d0401d0401d0401d130101301d,0x691304c1304c1304c130460401d048124f07d11846119374c046118471184611846074461181c1184e134191187c1f0461304c1304c1304c1315b5682c11810,0x1420f41958852119615804657d5e574520f41207412074340d0520403404473040340715c0d03f0fc344fd3e0d03d0d03d0d1380d1310d0340d034558340d073,0x104b46257486218191196556063188631116420d445008220939205572044458c2c1181d0481c04010044341ac6b1304c1304c1304c1304c0d0460401d04812,0x8a118462284611856119645788a2295915c5615c4611c46118461181d11812119691184e040460fc461196811819119670b04618c6307412218864e93213966,0x17a5e5785dc8e239765d5745cd7204923049715c01d0741d0756f5b81d0741d0481d5b41d0756c0741d5ac1d0b01d5a81d0741d48c1d074120745715d4511846,0x120741d61c1d075860741d6141d0b01d6101d0741d0741d0481d0748e60c8e609816017f5f97d2388e5f012048120481204812048120481204812048120497b,0x197659956501d64c1d6481d1e01d6441d6401d048120489063c90638120741d0481d0741207412074120741d0481d0758d6318b62989240906201d0481d0481d,0x1b66d5b46a9b3655885c9b20fdb16c1af6b9ad0b02c0b1ac6ad256a9a9075a804812049a70747869878695a468da2685a01e07867d9e6759c66d9a1e07866598,0x9025890729c9721c765c905d096719c5711c37082c7041d0481249042109c06fc2c6f892240922404210812075bd6f042109256cd9624173249bb6e9b96e1b7,0x17627de077c3f779dd7702c76dda6add9075d804812049d70742c0b1d61f5d51f5d474dd21f5c76a99862575745d073dce7342c0b1cc491aa074120481d72c96,0x1f10743f0fdf07bdee0b0a4290907b5ec0b02c0b1db7499a5dca47adea7a5e80b1db79dcc074120481d0b02c7982c795e427c9f0b1e3241e2785db0b02c0b199,0x1ff0d1fe7f5287f1fd7f03f0fdf97e1f77b03d0f5e174dc86f1b46718b0d1790d16e7edfa7d83f7e5f87dd9b629784a1f67d42c0b1dc7d1b07cc1d7c81204812,0x3f0fc2c0f5ea8682c0f6198603d85c3d85a1585213742128461083e0e8360c82e0a8260881e060f43d814120d01d810120d01d80c3480834804340f43480034,0x120481d49dfd7f22889e26896242aa232aa222aa212aa203821f8783f0fc3f6758c5e8aa49c3f0fe1d0fc2c0fe1c0fe1b0743f0fc12048120fcaa075260fc3f,0x1fe729b50741207636076350741d8d0828ce328c48220a308bce087e1e7f5fc7d9ed20882789c96f59e6357b5bd267da2e8b62c8ac2c0b02c8a8827a2297381d,0x1d0741d8c221801fa0b1e3751b70741d0481d076400763f0741d0762f7fdb6074128fa3d8f02c0763b8e81d048120741d0763907638076370742c0741207620,0x1d0481d0481d0481d9281d0b01d9241d0741d88a01240900741207648076470741d91a459102c0481d0741d0741d0481d0481d076430741d9081d0741207641,0x2539482c0b012074120762481442109cc94442940426ad9f5f24f240ab2ac1d0741207623809d5240906e01d048120764e0742c0764d0741d0764c0764b0741d,0x20881def21886791cb6e5ce9866097e5e6c1a16397e5c0429742c10a5c39caf2bc2c91231819ee1082c109a05f4af96e5a0b01d04a599604295e560b02c95654,0x26f7426e9b43f4a82c9b0429a012074902d44210a6b9aa0910842688905fcb59a48698a689725699e66996640b02c0b26321a524aa6221a450481d0481d8ca25,0x9d08a9ce6293c8a91a3389a0b829f02288a795a363d805c6729c42c0b08a951299881d0481207670])) n50_cfg n50_l7 n50_len7 rfl (by decide +kernel)
def n50_d8_1 := [[BC,FO,HA,IW,KX,LS],[FO,HA,IW,KO,KX,LS],[R,FO,HA,IW,KX,LS],[A,FQ,HA,IG,IW,KX,LS],[A,M,FQ,HA,IW,KX,LS],[BZ,FQ,HA,IW,KX,LS,MP],[FQ,HA,IW,KX,LS,MI,MP],[CA,FQ,HA,IW,KX,LS,MP],[FQ,HA,IW,JG,KX,LS,MP],[FQ,HA,IW,KX,LS,LW,MP],[FQ,HA,IW,JI,KX,LS,MP],[BR,FQ,HA,IW,KX,LS,MP],[FQ,HA,IW,KX,LS,MJ,MP],[BX,FQ,HA,IW,KX,LS,MP],[AU,FQ,GU,HA,IW,LS,MP],[FQ,GU,HA,IG,IW,KX,LS,MP],[M,FQ,GU,HA,IW,KX,LS,MP],[BQ,FQ,HA,IW,KX,LS,MP],[BV,FQ,HA,IW,KX,LS,MP],[FQ,HA,IK,IW,KX,LS,MP],[FQ,HA,IW,KQ,KX,LS,MP],[I,M,FQ,HA,IW,KX,LS,MP],[FQ,HA,IC,IW,KX,LS,MP],[FQ,HA,IW,KX,LS,MM,MP],[L,FQ,HA,IW,KX,LS,MP],[BH,FQ,HA,IW,KX,LS,MP],[FQ,HA,ID,IG,KX,LS,MP],[BC,FQ,HA,ID,KX,LS,MP],[FQ,HA,IW,KX,LS,LX,MP],[FQ,HA,IW,JD,KX,LS,MP],[AU,FQ,HA,IG,KX,LS,MP],[R,AU,FQ,HA,IW,LS,MP],[AM,FQ,HA,IW,KX,LS,MP],[M,FQ,HA,IG,KX,LS,MP],[FQ,HA,IG,IW,LO,LS,MP],[AX,FQ,HA,IG,IW,KX,LS,MP],[AX,FQ,HA,IG,IW,LS,MP],[AX,FQ,HA,IW,KX,LS,MP],[AX,FQ,HA,IW,LS,MP],[FQ,HA,IG,KX,LS,MN,MP],[R,FQ,HA,IG,IW,KX,LS,MP],[FQ,HA,IW,KV,KX,LS,MP],[FJ,FQ,HA,IW,KX,LS,MP],[M,FQ,HA,IW,KP,KX,LS,MP],[FQ,HA,IW,KP,KX,LS,MP],[M,BC,FQ,HA,KX,LS,MP],[M,R,FQ,HA,IW,KX,LS,MP],[FQ,GP,IW,KX,LS,MP],[FQ,HA,IF,IW,KX,LS,MP],[Z,FQ,HA,IW,KX,LS,MP],[R,FQ,HA,IW,KO,LS,MP],[FQ,HA,IJ,IW,KX,LS,MP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l8_1 : LevelN true n50_T 8 n50_d8_1 :=
  levelStep_fast (nl := 368) (nx := n50_x7) (hintZip n50_h 5401 (hintWords 32 102 [0x17f5ffffffd6d4a5bf547f15313f67f6dda76cda529fa5918b23f8a6298b594fb13ffa5bb4a7edffe3f8d3fb67d3b67d3b66f69fff71db3ffdc76cfef6cfef6c,0x17ffffebfa53ffabfffabfffffebfa76bda7ebfabebfabebfffebfffebfb3ebffffffb3ff5b1a962d295ed7f4ed3f5b15162d4a5fd7f57d5f5c551533ff62fff,0x3ffffffcfffffff3ffe73fce739fe7ffcfe3e3e6383ff3ffe7f9cffffffffffffffff8f9fe0ffffffffe7f9fffffffad3f4ffeb4fd2bfabea5a94bfa92afffff,0x27fffe78ffe6ffe27ce7ffffcffffcc73c4f131cff39fffffffffffffffffffffff31ffff1cffce7fffe7f9fffffffffffffff8e739ffbf9cc7ffcffffffffff,0x318c6318cdef986310c67381def9fdef9d5ef9fdef98433085f3fbc33fcdf3ecdf23bdf38bdf3f9cffcffff3e7fffffff39fffffffffffe739ce7f9fe7f9fe7f,0x3fff7ed6fffdff7e1ef43f3ffe7fffff898ed8b0e73b5a73fcff3fce13f4fffffff7cdf37be7f7cfe1f87e1f86610bc339fe7f9fe7f9fe737ce7d986318c63ff,0x25084af2d4bf2bca10d4bfa84bffd6b52f6b5a90f5a9635a90edfffec3fdbf6fc216fffffffef6fdafffdadfffff0d7e16fda10fc2d6843f0fc3dffff5efdbd6,0x2f9be477c5ef9c6318c6738d4b5297e5f94a52ffe1ffc25086a12fca50f7fdf96bfad6b52ffa52ffe1ef439ce739fff392d6a5f94bf0e7fff87fdef8f5a97f5a,0x27e9fa7efffffbe6f9be6f91def9fdef9d5ef9fdef9bdf3ef7bdef7bd7cdfd7cdf30bfaf0ce7d9f67d9f67d9cdf37cfb3ecc33ecfb3ef6318c63ffc6318c6337,0x2dfb7fdfb7ffffffd7b7ad7f7ff6fdbfefffdef42deb43def5bd6f7bdef7bfff6bd0b7adef7bd6b7bdef7bdef7bdef7e7ffcffffff131db161ce76b4e7f9fe7e,0x25796a5f95e5ff7bdef6a5af6a5e94bda9435ed425ef7bd2f6b5a97a52f6a5ed7b5097bdef739ce73ffe725ad4bf297f521eb1ad4bdff7bdef7bde1dbfffd87f,0x1cef39d077f1ffe3fffff1fc7efffddd0839dffb87083bf083b5083bf083bf787e0efc3f07420ef3a0ef3a0e1c20ec420ed4b5297e5fd4a5f9487ad4bfad4b5a,0x35ffdbd6fffffffff6b7fffffffffffffffff3ffe7fffff898ed8b0e73b5a73ffe7fbcff3fcff3fffffffeffbfeffbc1d0741d075e10743f077ddf77ddf77ddf,0x35afdef2bff5fffeff86b5ffea1ffff5ff7f5f1eb5fc6b5f1dbfffd87fb7edfbdedffffffbebf7b7ed7ffef6b5effffffffc2dfb43fffdadfffeffffefffffff,0x3f7bddd7cfaf9741d7cfef7cbb17cdef9d4b52fdff7fde5fbcbffffe5fd6b52bfff7ffffffff5fd4bffffffffff98e7f1fff392d6a57ffef8fe3f8fffe3d6bff,0x3ffffffffb9cf039dfe3bfffffeefbbff77feecbb2efe5d9fbbee73beebbaeebdddfbba1773aee83bf776318c63ffc6318c61d8c39d9cb9d7bbbf7cdef9be6f9,0x3ee73bee73aee741d6fb9d0759ee03bfffb9cefbbff739cf701df75f2e77fee739d2739d2739df739cefb9df77dda939dffb9de739ce741cebb9df73a0e739df,0x3f083b5083bf083af083bf083a10779d0779d070e107621077fff739ce779ce779ce77ddf77f4eb7ece779ce739ce77ffffffff9fe6e7b80efbaf973bff739ce,0x33095f3f9433fcdf3ecdf2395f3895f3fd7f5fffffafff50741da83a10741d0779de76beef79def3bdf73bce741dfe7ffcfffffd7ffafffff7420e77bce1c20e,0x218841cef79df97e5f96657cea5995f3fffff2ffe57ccbf2ce7f9fe7f9967f9cdf39fe7f8c6318fff1896312ce252be718c6319ce072be7f2be752be7f2be6f7,0x3ff83a107420efc1df83a1070e1077e1076a1077e1077ef0841dffc2107420ef3bcef3bcef3bce779ce83a0ef3bce83bffffffffffffffffffffeefc210741c3,0x33fbdf37be7ffffffffff37be6f985ff78673fcfff9fe7ffcff39be6f9fe7d9be7f9fe7ffc6318c7ff8c6318c66f7cdf23be2f7ce318c6339c7fffffffffffff,0x32eb3ad6b3ad673a73ffe7fb7ed6b7edfb3adf75adf75ad3b4edfb7ed6b7edfb41d6b7dd6b3ad3b4ed0b5bf6b7ed685adfffff7cdf37be7f7c8ef7cfef7ceaf7,0x213f4ffa96a52ccb32ccb30741d2741d9749c3841df841da84bf786610765d9765d9765d9739ce741de779d076318c63ffc625ad4b32965d083a0e1c310839d9,0x210b7fffbebf7b7ed7bfef6b5effffe1fd7e16fdbff843ff85adf843f787ff0f7ffff7bf6f5bfff5adfbffd787bd0fcfff9fffffe263b62c39ced69cf13bcff3,0x20efbbf0b5a0e865d083b2ecbb36b3b2ecb9ce73b13c7e7ffe313b5a73bcf3384dd3ccdc3fc2dffc2df85af0cc20ef3a16f3a161ce16c4e161dbfffd87fb7edf,0x212bca50f7fdf96b52bca5787bd0e639fc7ffce4b5a95e52bc3f8863d8f8f5a97f5a94212bcb52fcaf284352fea12feb52f6b521eb52c6b52b7edfbe7f9bdad9,0x21277e0e841d0941df841df8420e83bf0839de779d2779df749ce739ce739dfffffffffff97ff2fca5f7420e77e10839defbb52d4a5795e5794af2fc3f09421a,0x25f87ff2ffffeffbf2ffa5f94bf0f7a1fffffffffff97ff2fca5f87ffffc3feffff2fca1094bf2fca5ffffff97fd2fcbf2fcbf297e5f94a5283a0efc250941df,0x3fffffff85bf6fc3ffffedfb7ff7ffeffffffeffedeb7ffffdbf6fdfffbffffffe7ffcffffff131db161ce76b4e789de7f9fe7f9fff2fca5f97e5294bff87ff0,0x35286bfa84bfffff52d7f52bca57d4bfaf6b52fffffe639fc7ffce4b5a95e52bea43d635a963f8fe3f8f8edfffec3fdbf6fdef6ffff7d7e16fdaf7fded6bdfff,0x3fffffff97ff2fca5f97ff2ffbfffffffffe5fffff28421fffffff7ffffffffd4b5295e5796af2d4af21eb52feb52bde5fbea5a97f5284bfffff52d7f52bca57,0x2f7be7f7be739ce2f9bdf37cdf3fbde17be6f7867f9ce6f9be6f9be619fdef9cfe5f94bf2fcbf2fca5f97e5ffcbf2fcbfffca5effbf2ffa5ffca5ffcbde97fff,0x421886218862d6862c0f42b8c62f8ee284062c0e02f8862f08628405fffffffffffffffffe7f9fe7f9fe7f9fe318c63ffc6318c6318c6319ce3f7cdef9d5ef9,0x27e9bbffb7e16d42df85a50b7e1073aceb72769c2c2d0c4218c5ae734280c5a87e1f87e0210842f8b42789e2f0a0310c42f8c62d6843d086218a1010e0210c5e,0x1de741dce739cfff9c96b52e4a5c7721083a0ee4390839def3ad2b4a5f97e56b4a0efbb509424e849de77dd2b59de749ce739dc9f3f3fff9c9dad39ca7c9c26e,0x39894bf2fca52939cefc25283a5f949de93a5f97f52d4a5f97e5294bf07420e84a0ed421f83a5077e1077e1076a12ffe12841de779d2769def3a5f739ce741de,0x390841d077218841cef79d2fcbf294a4efc25077e1f93bd274bf2fcbf2fca5297e1294a1f941d2849df97e529424efca50cba12f3a4ecfb32e73ffe7e52ffe12,0x2f9d4af9fcaf98433095f3f9433fcdf3ecdf2395f3895f3a96a5f83a107425076a10fc20efc20ed425083bcef3a4ed39ce73a0ef3bce83b9ce739fff392d6a4e,0x2ff87efebe2f8bfe5f97e57cfe57cea57cfe57cfe1f84a1f95f3097e50ce7f9fe7f995f3fcfb37ce7d986318c63ffc6258c4af9c4b12be618c4319ce072be7f2,0x3feb5bf2b5a5e94bf2d6a5c9f3f3fff9c9fed6fce76b4e729fe7a9ca7e9fffafebf0fc350fc3dff7f5ff6a1ef43f8fff1fffffae6350fe218f63ffbfefabfef0,0x257cca5f94b36b67f99739fff25fffe7c9ca5f97e52949dffda5075bf293bd274bf2ffedfb7ff695a5085a5f97e5fb5bff95ad2d4bf2fff5ad6a5a94b5297bff,0x3fffffffffff7cdff7cdf30bfef0ce7f9fe7f9fe739cdf3fcfb37ce7f9fe318c63ffc6318c6337be6f91df17be718c6319ce25f94a52ffe56b7ff2fca5f97e52,0x27f18c531cff39cc53142629c05314c4398c4398c5a98e7f9ea7798c5f9dc5098c589c05f98c5e98c5084fffffef9be6f7cfef91def9fdef9d5e19fdef9bdf3f,0x2dab5bf0841ce83a0e73bcef3bffffff3fcfff87e1f84216fc336ffe1f843d9cc3f0c42639884318bf39fc5018b9f9cf90fc3f01084214e7f13c4f178501cc62,0x357be7f7be610cfe1f87ff0ffe19842f0cdf3087ef0ce7f9fe7f9fe7f9cdf37cff3ecdf39f6618c6318fff18c6318cdef9be477c5ef986310c6738b5bfffff56,0x3f2b5a5e94bfc9f3f3fff9c9dad39ca7f9fa7fd4bf28425294a5ad4b5a96a7397ff6ffedafdbffb4bf6f5bd6e4ed3fdbfafebffffef9be6f7cfef91def9fdef9,0x3ffffffffffffb7ed6b7ed6ffe73ffe739fedfb5adab41d6b7ff6b3adeb4ed3b7edfb5ad7cdadf95ad2b7ed9b4ed3b5ed685adfb5a16b5a5694bf2fcad697bff,0x3f9f66f9c6318c7ff8c4b189671295f38c6317c8e5895f38ce71fd7f5fffffafff5fffffffebffd7fffffffffebffd7fffffffffff9fff3fffff5ce6bfffffff,0x2f083bf083a10779d0779d070e107621077e5f97e5995f3a96657cfffffcbff95f32fcb2395f3f95f3a95f3f94337be612be7f28673fcff3fccb39ce73fcfef9,0x2f7ccad2b66d9b4ed3b7f5fd7effbeaffbc1d076a0e841d783a10779de769de75dde73bce741dfc7ff8fffffd7f1abe3177420e77b0e1c20efc20ed420efc20e,0x312bca5777e1083a0e1c310839dec3ad2b4bf7cfef9d5e5fffff2b5a57cdff7ce7f9fe6d696739ce7f9fe278fcfffc6276b4e78bcef99e2789e67895a56d5edf,0x1f97e52bcaf294a5f83a1074a0efc1d7841d0941c3841df841da941df941dfbc25077e1283a10779de749de75dd2739ce741de779d077f1ffe3ffffe5f]) (hintWords 1024 51 [0x1eaa027f0fc2c9f82c0b02c0b02c0b27e9f6520481d0481d89e160b02c7a27c9ee7a9e5dc6958210a7395c4283042109ba69090605299e02c9dc1d048129da75,0x102131021310211101404444a4440b02c0b02c0b27e9d2699742c2e0b8242348a2177ec2c0b02c799d66eda62e1832e02c0b02c0b27ea0e54074120481da0a81,0x1031190240d03412844082c4084640904419014110118d0118d0240501409024150104901409044110240d034090240901405044104411044110444090311103,0x1021184640d024044640d0311846119024150111812404460080211c0211c024080240c0211c02404024a84611c4613002130024110440d04409032101940d02,0x140401000a3804410040160504a05045128451281605c1705c1705014050140523711415058160508421103211034090340903409012110115d0115d0240501,0x5c060148e444050141284a128140501505817068140540205402008020580200814058160581405814128020085c05c5c050160080205014050140501405014,0x44050140681500815008020081405802008140581605816050020080200810040028f41104010058141144511445054168f045050141104a1284a0501405014,0x11040100400704017040070504a1284a1280701c0701c0701c0701c0701c07118461164111c461184a1280701c0701c1505c1201c1601c14050160541606a3e,0x70580701c17008020441705c17a205ca1e861728501cf601c07008070510a01c14060180500742807050180501401c0701c073d40705007060140401000a42,0x1401c1401c0701c0701c07050070504590c4401c0705c4a01c07050070540701c070580701c0705c070500701c0701c0701c1500815008020081101c0201c11,0x1205074112861728a18c639147418c6305c1718c45114451141705c1705c17a24af050170528505244114450581201c0701c0705c4a05c4a1280701c0705007,0x140501612818118461124911c461184a12814058160501505c161dc17170770084aa1c5715e461dc5715c1715c170580705012a2c7405c17172894345c05807,0x140545ca302c05846118461184693447118461705c1705c0501605814118451141605c1705c1705c170581405014050140524a11415058160504a1281605016,0x20085c1705c0505c1705c1705c058150581705c1705c5c1705c17016050141701405014050141701405014938451705c1705c0581405814058140581411c5c,0x200845008021281612817008021281705c2c1284a05c4a1284a05c020081405014050140511344c0294d1444d1305c140552b9484593c0200802050160505c,0x17058471281a0b10d1190e1190f43a5611c461184a4390d434464381705c14050459544405c140541605c14008020080205c0295045008150084a0540205402,0x7605c1705c171281705c17441164591644110065150651745657120190644a45510440764551505d154551605c170581605c1705c174581705d151284a4350d,0x20084a0681a05c1705a8d1281a05c1705e8d1281705c4800802050b005014050b0128b0050140504a050170501906402968480641905c4a064141284a44110,0x28e0681a1c10d434194390d4381a434154ac1605c4a05c4a05c1717014170141701417014170141165b110171285c05015008150080200845008021281612817,0x12b4690f4350da40864690f05c17a3c1646016218701c07043486a250d0650e0650f43a5c12019065194390d435194390e438701210f4350f0690d0690da341a,0x444ac8621a63110021100200802988441100200a910684a4711c17166058141144a1144a05c1705c1705c1705c17a4017050140501405014974451141746c14,0x452181705c1705c140501405266114150581605044110459944405c17a3c2c2181705c1705c17a3c44114869904405c1705c1705c1a0581705c441104421844,0x1705c1a0084a0080205c1a1281700a92128020085c1705c00a681101a12817170441141705c1705014053f4a104599ed759d5405c1411445218170504511445,0x1a058141284a1284a128151281705c1705c1705c1705c4a05c1705c140501405014050149b04505c1712817a4017110020b0149a44405c171281705c1a05c76,0x4a1144a1144a228150681705c1705c17a44160501405014050149c84511c020081705c4611a7111c461181711c4505c1705817a44461284a1291f47c4a5a446,0x160504a0681705c10128141705c050020081705c1705e74008020081a05c020082c0501a00817008021705c00a731101717002110020084a05c1705c1712a92,0x14050140501405278114441101605016050140581a05c4a05c111284a05c14058160505c0505c0501417014050140505c0505c05010040449dc110401005016,0x45a0c4711846128171140205c020081705c0205014050029f8450684a1281705c17118461167d11c461184a05417058451144505c1705c1705c1705c1505817,0x1284a05c17054174ac1611846])) n50_cfg n50_l7 n50_len7 rfl (by decide +kernel)
def n50_d8 : List (List Nat) := (n50_d8_0 ++ n50_d8_1)
theorem n50_l8 : LevelN true n50_T 8 n50_d8 := (LevelN_append n50_l8_0 n50_l8_1)
def n50_x8 := toC16 n50_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len8 : 116 = n50_d8.length := by decide +kernel
def n50_d9 := [[EH,FQ,HA,IW,KX,LS,MP],[AJ,FQ,HA,IW,KX,LS,MP],[FF,FQ,HA,IW,KX,LS,MP],[F,FQ,HA,IW,KX,LS,MP],[FO,FQ,HA,IW,KX,LS,MP],[FO,FQ,HA,IW,KX,LS],[FO,HA,IW,KX,LS],[A,FQ,HA,IW,KX,LS],[FQ,GN,HA,IW,KX,LS,MP],[AO,FQ,HA,IW,KX,LS,MP],[FQ,GU,HA,IW,KX,LS,MP],[FQ,GX,HA,IW,KX,LS,MP],[I,FQ,HA,IW,KX,LS,MP],[FQ,HA,ID,IW,KX,LS,MP],[AU,FQ,HA,IW,KX,LS,MP],[FQ,HA,IG,IW,KX,LS,MP],[FQ,HA,IW,KX,LS,MN,MP],[M,FQ,HA,IW,KX,LS,MP],[BC,FQ,HA,IW,KX,LS,MP],[FQ,HA,IW,KO,KX,LS,MP],[R,FQ,HA,IW,KX,LS,MP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l9 : LevelN true n50_T 9 n50_d9 :=
  levelStep_fast (nl := 116) (nx := n50_x8) (hintWords 1024 51 [0x460241b0341a0241a0401a1180904c09064091240d0440949c0d0644a12c0d0644a4980d0643e0b00d0643e0b00d06c1b0341804c120341904c180341a06809,0x4a0b03e1280903415034191280d1292a0341a0341a03409054150241304013128130f8130400d0401304c100341902419024094a52806409128091180911809,0x91180911809120090680904409068096801a068094ac1a068090b017068090b017068090681a05c180681a024120681a024190680902415054090241505409,0x1a05c1a05d2e0681705c1705c09054150241204012040170f83e05c1a0681705c100681902419024094b44806409118091180905c09118090681b0681a05c1a,0xf044094c00f0401003c2c0f82c03c2c0f82c03da31281a03c1a1292603c181701203c121701803c1212c09024150540902415054090f8170f8170241505409,0x191283e12809054150240f1705c03c5c0f85c0405c0405c1281202412024094cd32048090400f12c090481010c43024430244a02443024430245c025a502411,0x90401010c2c10c4b0242c10c4b025a810c1a0241a10c4b0241810c120241210c180241212c090240f0540f024150540903c2c0f80f024150540903c4a1280f,0x905415024430401210c120f83e04012040190401202412024094dd36048090481010c1010c4b024430244302443024430244302443025a902411024110244b,0x2c0f82c0253b0801a0241a065270253a061390401202412048120481802411044090241505409024150540910c2c0f843024150540910d38064430643e0f82c,0x120441002412131360241213132024121302c024121302c024121304802448131280241113012024121301102410040094fd3e12c094f53c4c0090b03e0b009,0x150b0090f82c0f82c0640907015064156700906541065400643e0f82c0480904015048150400904810048100483e0f810048100641004812040090701104809,0x12048104b419048104a4190481004810048100481052147519450b02c0b02c51019065435081004812048100481c049aa0241c0541c055a60242c0241c0541c,0x2c54d525455053d4e534125301252c2c0b02c0b01952819524190b0190b012040120401204012040120401904012041370481204133048120402c048120402c,0x10070110701107011070111201106411040110441048c12070120b1650b16458d625856057c2c0b15e0495d0495c0482c0495b0495a0495956157559555502c,0x1404c13050180341011810118180342c0b02c0b01959c19598190b0190b01204012040120401204012040190401004810048100481004810064100641004010,0x180341111c180356a12818035691281803568050180342c05018034120600d0681a04c101181011c465641104010128101184a0501605814034100681a0400d,0x111284712816050160501605016050110680d068110344a0344a034140341603413050130501306014048130501204c1404c18050180341a04c1a0601304447,0x160581404c1a05c17040130501304c14044130681404413068145b413068145b013068145ac13068140b013068140681a04c180681304013068140401306814,0x16050160501a05c1305c1104c1704c1704c1404c1604c1305013050130501305013050130501a06013068130681304010040100415a04410040100401004014,0xe068170600e0601805010030101140c56c11040100301003010038100300c0400e030170301003018030140600e0400c0400c0600e04411044110581405814,0x171038160b016038180504505012060140601805018038180501206014048180501706014044450600e044450600e5c0180600e5bc180600e048180396e05c1a,0x43570110401003c4310c0f05016058141281010c4a0505c170140600f04043040430600f044451141104416038160440e0580e0580e05c4505c1105d7305d72,0x1803c18050120605c0481405014060141701417014044440600f044440600f0481803d750501803c2c0501803d741281a03c1a1281803c18060140404304044,0x2c05018051761701a0501a1701805018060140405c060140405c060141100f1100f058140581403c140580f0444a1104a03c4a1280f05016058141701417014,0x1405014050140485c0505c0601404010040100415d044100405c0401017014058160501004010040141705c05011170180501117018050120605c5dc1406014,0xe034170300d06c0d0b00c0400c0b00d03013030140445c0445c058140581405814058140441104411171784445c050160581417014170144290a1701817018,0xd5e84a5e40d0681a0382c0b00d04c1404c1404c1404c140381404c0e0341304c0d0480d06013048130600d0b00c0b0450315e4482c0b00c0b00c1280e0300c,0x140680e0640c0680e0400c0680e4484a1144a1140e1140e1280e1d80e05c0d05c0d5f817034175f40d0680e0b00d0b01a05d121144903411115120357c1297b,0xc064450315f120190640c0640c0640e0300c0380c05c0c0680c0640c050481141a038111141a039800681a0397f0681a0382c0680e0681a05c180501a03812,0x6212045114481140e1140e1d9820382c1d80e05c4505c1a06817068176041a4601a05c1a05c1a0384805045050af050af0500e0b014051710381a0501705019,0xf04c8604d720341304c0d0480d06013048130600d768435984410d606f5495000f10c4303c43218432180d4b81a0692a0341b0358310c1010d260344304c13,0x1a0341a6780d0680f6100d6281a129810680d0697d035f711049034111119a0341a0680f6258861d860b00d0b02c614865e40d4958403413110134740f17013,0x171281705c4a06419064190656112019064101281a05c1a05c191284a06419128171d87605c4a05c1712819064190644403c4403c86110444780f62c8603da2,0x7605c2c05c1a05c1a05d8c05c4a05c7605c17128171281a06817068170684a6281a1281705c1705c4812048120121281a05c1a05c181284a444b5128171d876,0x1111d200341a0684a63d8e0b00d0b08a5ec0d491840341804c120341204c180358d1181b034101184b0341a05c111281a05c4812848128481281a4944a1d817,0x1840341a0341a0341311c13484135e01312813228135cc0d04c13035db1196711c46589be52941129381184a1188a1188a0341a0680d1181304c56804471240d,0x170680f0b0170680f0681a05d920601a1701a03c120481a1701a03c190681a03c100681a03dac128471288a11c474884a6448a1281a0341a035900684a0684a,0xf1705c03c5c1d85c05c5c05c5c1281910c191104358c480641903c4310c0f05c7610c171281a05c170644a10c5c170191201a0680f0441a0680f4901a03d93,0x100382c030100302c0380c05c0c1280c1700c0504403c4403c7605c4405c0f05c7603c1a05c4a05c48129900684a068170680f0681705c175f8171704417048,0x170381a0399405c1a05d790385c0505c0500f0505c03c0e05014038120381805012050180385c0505c0502c0302c1140c591120b02c03c430300f0380c0300e,0x12050180382c03010038100304b0384403c4503c45038450382c03d950382c0b02c448450440e044454480e0b02c03c2c6540e05c4a05c4a03c4a05c0f03817,0x2c1140c595120b02c0302c0302c0382c0300c0b00e030170302c030b803014448450440e044454800e0b02c0b02c6540e658170680e068175ec0e060140480e,0x112114454482c1140e115120382c0b02c0b02c6540e05c4505d1205d9105d8b6080e05c2c05c0e2e014114142e0142e014038140500e4441405c140b00c]) n50_cfg n50_l8 n50_len8 rfl (by decide +kernel)
def n50_x9 := toC16 n50_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len9 : 21 = n50_d9.length := by decide +kernel
def n50_d10 := [[FQ,HA,IW,KX,LS,MP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l10 : LevelN true n50_T 10 n50_d10 :=
  levelStep_fast (nl := 21) (nx := n50_x9) (hintWords 512 56 [0x9b8b26d390e07271359a4ce6531160b260120e04838129784a5c121604a5a129604a573f094a8381294cf65127094982525090b0242c094902523090482412,0x13b0e072742c0e072242c]) n50_cfg n50_l9 n50_len9 rfl (by decide +kernel)
def n50_x10 := toC16 n50_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len10 : 1 = n50_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 11 :=
  lowSearch n50_B n50_l10 (by decide +kernel)

def raw : Nat := 16924557454778315775
def wit : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [4, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [13, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [14, 3]⟩, ⟨.or, [16, 12]⟩, ⟨.or, [17, 15]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n50_T) (V := 13) (p0 := 0) (p1 := 10) (p2 := 43) (p3 := 47)
    (by decide +kernel) (by decide +kernel) n50_B n50_L h hlt
end PEqualNP.Outside.V_meta_127780__k13
theorem PEqualNP.Outside.V_meta_127780__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16924557454778315775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16924557454778315775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127780__k13.upper, PEqualNP.Outside.V_meta_127780__k13.lower⟩
