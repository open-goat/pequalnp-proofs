import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127886__k13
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


def w0 : Nat := 0x3300ff00

def w1 : Nat := 0x77707770

def w2 : Nat := 0xaaaaaaaa

def w3 : Nat := 0xf0f0f0f0

def w4 : Nat := 0xff00ff00

def w5 : Nat := 0xffaaffaa

def w6 : Nat := 0xffccff00

def w7 : Nat := 0xfff0fff0

def w8 : Nat := 0xffff0000

def w9 : Nat := 0xffffff00

def w10 : Nat := 0xf0000000f0

def w11 : Nat := 0xc0c00000c0c

def w12 : Nat := 0xaaaa0000aaaa

def w13 : Nat := 0xcccc0000cccc

def w14 : Nat := 0xf0f00000f0f0

def w15 : Nat := 0xff000000ff00

def w16 : Nat := 0xfff00000fff0

def w17 : Nat := 0xc000c000c000c

def w18 : Nat := 0xc000ccc0ccc0c

def w19 : Nat := 0xccccc000ccccc

def w20 : Nat := 0xaa00aa00aa00aa

def w21 : Nat := 0xaa00aaffaaffaa

def w22 : Nat := 0xaf00aa00af00aa

def w23 : Nat := 0xcc00cc00cc00cc

def w24 : Nat := 0xee00aa00ee00aa

def w25 : Nat := 0xee00ee00ee00ee

def w26 : Nat := 0xf000f000f000f0

def w27 : Nat := 0xfa00fa00fa00fa

def w28 : Nat := 0xfc00f000fc00f0

def w29 : Nat := 0xfc00fc00fc00fc

def w30 : Nat := 0xff000000ff0000

def w31 : Nat := 0xff0000ffffff00

def w32 : Nat := 0xff00aa00ff00aa

def w33 : Nat := 0xff00f000ff00f0

def w34 : Nat := 0x80c080c080c080c

def w35 : Nat := 0xa0a0a0a0a0a0a0a

def w36 : Nat := 0xaaa0aaa0aaa0aaa

def w37 : Nat := 0xc0c0c0c0c0c0c0c

def w38 : Nat := 0xccc0ccc0ccc0ccc

def w39 : Nat := 0xd0c0d0c0d0c0d0c

def w40 : Nat := 0xe0e0a0a0e0e0a0a

def w41 : Nat := 0xe0e0e0e0e0e0e0e

def w42 : Nat := 0xf000f000f000f00

def w43 : Nat := 0xf0a0f0a0f0a0f0a

def w44 : Nat := 0xf0c0f080f0c0f08

def w45 : Nat := 0xf0c0f0c0f0c0f0c

def w46 : Nat := 0xf0e0f0e0f0e0f0e

def w47 : Nat := 0xf0f00000f0f0000

def w48 : Nat := 0xf0f0a0a0f0f0a0a

def w49 : Nat := 0xf0f0f000f0f0f00

def w50 : Nat := 0x1010505010105050

def w51 : Nat := 0x1100110011001100

def w52 : Nat := 0x2222222222222222

def w53 : Nat := 0x2222aaaa2222aaaa

def w54 : Nat := 0x3030303030303030

def w55 : Nat := 0x3030f0f03030f0f0

def w56 : Nat := 0x3232323232323232

def w57 : Nat := 0x3232fafa3232fafa

def w58 : Nat := 0x3300330033003300

def w59 : Nat := 0x3300ff003300ff00

def w60 : Nat := 0x3322332233223322

def w61 : Nat := 0x3322ffaa3322ffaa

def w62 : Nat := 0x3330333033303330

def w63 : Nat := 0x3330777033307770

def w64 : Nat := 0x3330fff03330fff0

def w65 : Nat := 0x3333777700000000

def w66 : Nat := 0x4444444444444444

def w67 : Nat := 0x4c4c4c4c4c4c4c4c

def w68 : Nat := 0x5050505050505050

def w69 : Nat := 0x5450545054505450

def w70 : Nat := 0x5454505054545050

def w71 : Nat := 0x5454545454545454

def w72 : Nat := 0x5500550055005500

def w73 : Nat := 0x5544554455445544

def w74 : Nat := 0x5550505055505050

def w75 : Nat := 0x5550555055505550

def w76 : Nat := 0x5555000055550000

def w77 : Nat := 0x5555555550505050

def w78 : Nat := 0x5f005f005f005f00

def w79 : Nat := 0x5f505f505f505f50

def w80 : Nat := 0x5f5f00005f5f0000

def w81 : Nat := 0x7770777077707770

def w82 : Nat := 0x8888888888888888

def w83 : Nat := 0x88888888ff88ff88

def w84 : Nat := 0x88888888fff8fff8

def w85 : Nat := 0x888c888c888c888c

def w86 : Nat := 0x888c888cff8cff8c

def w87 : Nat := 0x88cc88cc88cc88cc

def w88 : Nat := 0x8c8c8c8c8c8c8c8c

def w89 : Nat := 0xa0a0a0a0a0a0a0a0

def w90 : Nat := 0xa0a0aaaaa0a0aaaa

def w91 : Nat := 0xa0f0a0f0a0f0a0f0

def w92 : Nat := 0xa2a2a2a2a2a2a2a2

def w93 : Nat := 0xaa00aa00aa00aa00

def w94 : Nat := 0xaaa0aaa0aaa0aaa0

def w95 : Nat := 0xaaaa0000aaaa0000

def w96 : Nat := 0xaaaaaaaa00aa00aa

def w97 : Nat := 0xaaaaaaaaaaaaaaaa

def w98 : Nat := 0xaaaaaaaafafafafa

def w99 : Nat := 0xaaaaaaaaffaaffaa

def w100 : Nat := 0xaaaaaaaaffffaaaa

def w101 : Nat := 0xaaeeaaeeaaeeaaee

def w102 : Nat := 0xaafaaafaaafaaafa

def w103 : Nat := 0xaaffaaaaaaffaaaa

def w104 : Nat := 0xaeaeaeaeaeaeaeae

def w105 : Nat := 0xafaaafaaafaaafaa

def w106 : Nat := 0xafafaaaaafafaaaa

def w107 : Nat := 0xb0b0b0b0b0b0b0b0

def w108 : Nat := 0xbabafafababafafa

def w109 : Nat := 0xbbaabbaabbaabbaa

def w110 : Nat := 0xbbaaffaabbaaffaa

def w111 : Nat := 0xc0c0c0c0c0c0c0c0

def w112 : Nat := 0xc0ccc0ccc0ccc0cc

def w113 : Nat := 0xc8c8c8c8c8c8c8c8

def w114 : Nat := 0xcc00cc00cc00cc00

def w115 : Nat := 0xcc0ccc0ccc0ccc0c

def w116 : Nat := 0xcc88cc88cc88cc88

def w117 : Nat := 0xccc0ccc0ccc0ccc0

def w118 : Nat := 0xcccc0000cccc0000

def w119 : Nat := 0xcccc0000ffccff00

def w120 : Nat := 0xcccc00cccccc00cc

def w121 : Nat := 0xcccc0c0ccccc0c0c

def w122 : Nat := 0xcccc8888cccc8888

def w123 : Nat := 0xccccc0c0ccccc0c0

def w124 : Nat := 0xcccccc00cccccc00

def w125 : Nat := 0xcccccccc00cc00cc

def w126 : Nat := 0xcccccccccccccccc

def w127 : Nat := 0xccfc00f0ccfc00f0

def w128 : Nat := 0xccfcccfcccfcccfc

def w129 : Nat := 0xcfcccfcccfcccfcc

def w130 : Nat := 0xdc50dc50dc50dc50

def w131 : Nat := 0xdcdc5050dcdc5050

def w132 : Nat := 0xdcdcd8d8dcdcd8d8

def w133 : Nat := 0xdcdcdcdcdcdcdcdc

def w134 : Nat := 0xddccddccddccddcc

def w135 : Nat := 0xdddc5550dddc5550

def w136 : Nat := 0xe0e0a0a0e0e0a0a0

def w137 : Nat := 0xe0e0a0a0ffe0ffa0

def w138 : Nat := 0xe0e0e0e0e0e0e0e0

def w139 : Nat := 0xe2e2a2a2e2e2a2a2

def w140 : Nat := 0xeaeaeaeaeaeaeaea

def w141 : Nat := 0xececa0a0ececa0a0

def w142 : Nat := 0xee00ee00ee00ee00

def w143 : Nat := 0xeeaaeeaaeeaaeeaa

def w144 : Nat := 0xeeeeaaaaeeeeaaaa

def w145 : Nat := 0xeeeeeeeeeeeeeeee

def w146 : Nat := 0xf000f000f000f000

def w147 : Nat := 0xf000f0f0f000f0f0

def w148 : Nat := 0xf030f030f030f030

def w149 : Nat := 0xf0c0f0c0f0c0f0c0

def w150 : Nat := 0xf0f00000f0f00000

def w151 : Nat := 0xf0f0f000f0f0f000

def w152 : Nat := 0xf0f0f0f0f0f0f0f0

def w153 : Nat := 0xf0f0fafaf0f0fafa

def w154 : Nat := 0xf0f0fff0f0f0fff0

def w155 : Nat := 0xf0faf0faf0faf0fa

def w156 : Nat := 0xf0fcf0fcf0fcf0fc

def w157 : Nat := 0xf0fef0faf0fef0fa

def w158 : Nat := 0xf0fff0f0f0fff0f0

def w159 : Nat := 0xf2f2f2f2f2f2f2f2

def w160 : Nat := 0xf300f300f300f300

def w161 : Nat := 0xf3f0f3f0f3f0f3f0

def w162 : Nat := 0xf3f0fff0f3f0fff0

def w163 : Nat := 0xf5f0f5f0f5f0f5f0

def w164 : Nat := 0xf8f8f8f8f8f8f8f8

def w165 : Nat := 0xfa00fa00fa00fa00

def w166 : Nat := 0xfaaafaaafaaafaaa

def w167 : Nat := 0xfaf0faf0faf0faf0

def w168 : Nat := 0xfafaaaaafafaaaaa

def w169 : Nat := 0xfafaf0f0fafaf0f0

def w170 : Nat := 0xfafafafafafafafa

def w171 : Nat := 0xfc10f050fc10f050

def w172 : Nat := 0xfcf0fcf0fcf0fcf0

def w173 : Nat := 0xfcf8fcf8fcf8fcf8

def w174 : Nat := 0xfcfcf0f0fcfcf0f0

def w175 : Nat := 0xfcfcf8f8fcfcf8f8

def w176 : Nat := 0xfcfcfcf0fcfcfcf0

def w177 : Nat := 0xfcfcfcfcfcfcfcfc

def w178 : Nat := 0xfef0fef0fef0fef0

def w179 : Nat := 0xfefefafafefefafa

def w180 : Nat := 0xfefefefefefefefe

def w181 : Nat := 0xff000000ff000000

def w182 : Nat := 0xff000f00ff000f00

def w183 : Nat := 0xff00ff0000000000

def w184 : Nat := 0xff00ff00cc000000

def w185 : Nat := 0xff00ff00ff00ff00

def w186 : Nat := 0xff00ffaaff00ffaa

def w187 : Nat := 0xff00fff0ff00fff0

def w188 : Nat := 0xff0aff0aff0aff0a

def w189 : Nat := 0xff0cff0cff0cff0c

def w190 : Nat := 0xff0fff00ff0fff00

def w191 : Nat := 0xff30fff0ff30fff0

def w192 : Nat := 0xff505050ff505050

def w193 : Nat := 0xff50ff50ff50ff50

def w194 : Nat := 0xff550000ff550000

def w195 : Nat := 0xff88ff88ff88ff88

def w196 : Nat := 0xffa0ffa000000000

def w197 : Nat := 0xffa0ffa0a0a0a0a0

def w198 : Nat := 0xffa0ffa0ffa0ffa0

def w199 : Nat := 0xffaaaaaaffaaaaaa

def w200 : Nat := 0xffaaff00ffaaff00

def w201 : Nat := 0xffaaffaa00000000

def w202 : Nat := 0xffaaffaa00aa00aa

def w203 : Nat := 0xffaaffaaffaaffaa

def w204 : Nat := 0xffc0ffc0ffc0ffc0

def w205 : Nat := 0xffccff00ffccff00

def w206 : Nat := 0xffccff88cccc8888

def w207 : Nat := 0xffccff88ffccff88

def w208 : Nat := 0xffccffccffccffcc

def w209 : Nat := 0xffe0ffa0e0e0a0a0

def w210 : Nat := 0xffe0ffa0ffe0ffa0

def w211 : Nat := 0xffeeffaaffeeffaa

def w212 : Nat := 0xffeeffeeffeeffee

def w213 : Nat := 0xfff00000fff00000

def w214 : Nat := 0xfff05550fff05550

def w215 : Nat := 0xfff0aaa0fff0aaa0

def w216 : Nat := 0xfff0f0f0fff0f0f0

def w217 : Nat := 0xfff0ff00fff0ff00

def w218 : Nat := 0xfff0fff000000000

def w219 : Nat := 0xfff0fff000f000f0

def w220 : Nat := 0xfff0fff0fff0fff0

def w221 : Nat := 0xfffafafafffafafa

def w222 : Nat := 0xfffafffafffafffa

def w223 : Nat := 0xfffcfff0fffcfff0

def w224 : Nat := 0xfffcfffcfffcfffc

def w225 : Nat := 0xffff0000ffff0000

def w226 : Nat := 0xffff00aaffff00aa

def w227 : Nat := 0xffff00f0ffff00f0

def w228 : Nat := 0xffffa0a0ffffa0a0

def w229 : Nat := 0xffffaaaaffffaaaa

def w230 : Nat := 0xfffff0f0fffff0f0

def w231 : Nat := 0xffffff00ffffff00

def w232 : Nat := 0xffffffff00000000

def w233 : Nat := 0xffffffff00aa00aa

def w234 : Nat := 0xffffffff00cc00cc

def w235 : Nat := 0xffffffff00f000f0

def w236 : Nat := 0xffffffff00ff0000

def w237 : Nat := 0xffffffff88888888

def w238 : Nat := 0xffffffffa0a0a0a0

def w239 : Nat := 0xffffffffaaaaaaaa

def w240 : Nat := 0xffffffffcccc0000

def w241 : Nat := 0xfffffffff0f0f0f0

def w242 : Nat := 0xffffffffff00ff00

def w243 : Nat := 0xffffffffffff0000

def n6_T : Nat := 0x606060606060606
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4]
def n6_QM : List Nat := [1,8,16,32,64,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 63 2 6 64 65 0xfff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d1_0 : List (List Nat) := [[w170,w177],[w35,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1_0 : LevelN true n6_T 1 n6_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_d1 : List (List Nat) := n6_d1_0
theorem n6_l1 : LevelN true n6_T 1 n6_d1 := n6_l1_0
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 2 = n6_d1.length := by decide +kernel
def n6_d2_0 : List (List Nat) := [[w97,w152,w177],[w35,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 :=
  levelStep_fast (nl := 2) (nx := n6_x1) (hintWords 2 64 [2]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 2 = n6_d2.length := by decide +kernel
def n6_d3_0 : List (List Nat) := [[w97,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 :=
  levelStep_fast (nl := 2) (nx := n6_x2) (hintWords 4 32 [0xc6]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0x6a6a6a6a6a6a6a6a
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,8,32,64]
def n7_QM : List Nat := [1,4,16,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d1_0 : List (List Nat) := [[w97,w111]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l1_0 : LevelN true n7_T 1 n7_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n7_cfg (LevelN_nil true n7_T 0) rfl rfl (by decide +kernel)
def n7_d1 : List (List Nat) := n7_d1_0
theorem n7_l1 : LevelN true n7_T 1 n7_d1 := n7_l1_0
def n7_x1 := toC16 n7_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len1 : 1 = n7_d1.length := by decide +kernel
def n7_d2_0 : List (List Nat) := [[w97,w111,w126],[w97,w111],[w37,w97,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 :=
  levelStep_fast (nl := 1) (nx := n7_x1) (hintWords 2 64 [0]) n7_cfg n7_l1 n7_len1 rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 3 = n7_d2.length := by decide +kernel
def n7_d3_0 : List (List Nat) := [[w97,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 :=
  levelStep_fast (nl := 3) (nx := n7_x2) (hintWords 8 21 [0x5458]) n7_cfg n7_l2 n7_len2 rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)

def n8_T : Nat := 0x6a006a006a006a
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n8_B n6_B n6_L (by decide +kernel)
def n8_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n8_s0
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[1,3,5,6],[0,2,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,8,32,64]
def n8_QM : List Nat := [1,4,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d4_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4_0 : LevelN true n8_T 4 n8_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x118000011]) n8_cfg (LevelN_nil true n8_T 3) rfl rfl (by decide +kernel)
def n8_d4 : List (List Nat) := n8_d4_0
theorem n8_l4 : LevelN true n8_T 4 n8_d4 := n8_l4_0
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 1 = n8_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 :=
  lowSearch n8_B n8_l4 (by decide +kernel)

def n9_T : Nat := 0x1e1e1e1e1e1e1e1e
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,16]
def n9_QM : List Nat := [1,32,64,0x80]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 15 4 4 16 0x1111 0xffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d1_0 : List (List Nat) := [[w145,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l1_0 : LevelN true n9_T 1 n9_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 0) rfl rfl (by decide +kernel)
def n9_d1 : List (List Nat) := n9_d1_0
theorem n9_l1 : LevelN true n9_T 1 n9_d1 := n9_l1_0
def n9_x1 := toC16 n9_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len1 : 1 = n9_d1.length := by decide +kernel
def n9_d2_0 : List (List Nat) := [[w97,w145,w152],[w145,w152],[w52,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 :=
  levelStep_fast (nl := 1) (nx := n9_x1) (hintWords 2 64 [0]) n9_cfg n9_l1 n9_len1 rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 3 = n9_d2.length := by decide +kernel
def n9_d3_0 : List (List Nat) := [[w97,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 3) (nx := n9_x2) (hintWords 8 21 [0x5458]) n9_cfg n9_l2 n9_len2 rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)

def n10_T : Nat := 0x1eee1eee1eee1eee
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n10_B n9_B n9_L (by decide +kernel)
def n10_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n10_s0
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000]
def n10_QM : List Nat := [1,16,0x100,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d4_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x55780]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
def n10_x4 := toC16 n10_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len4 : 1 = n10_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 :=
  lowSearch n10_B n10_l4 (by decide +kernel)

def n11_T : Nat := 0x2c2c2c2c2c2c2c2c
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [4,8,32]
def n11_QM : List Nat := [1,2,16,64,0x80]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 31 3 5 32 0x421 0x7fff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_d1_0 : List (List Nat) := [[w126,w138],[w133,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l1_0 : LevelN true n11_T 1 n11_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n11_cfg (LevelN_nil true n11_T 0) rfl rfl (by decide +kernel)
def n11_d1 : List (List Nat) := n11_d1_0
theorem n11_l1 : LevelN true n11_T 1 n11_d1 := n11_l1_0
def n11_x1 := toC16 n11_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len1 : 2 = n11_d1.length := by decide +kernel
def n11_d2_0 : List (List Nat) := [[w126,w145,w152],[w52,w126,w152],[w89,w126,w152],[w68,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2_0 : LevelN true n11_T 2 n11_d2_0 :=
  levelStep_fast (nl := 2) (nx := n11_x1) (hintWords 2 64 [2]) n11_cfg n11_l1 n11_len1 rfl (by decide +kernel)
def n11_d2 : List (List Nat) := n11_d2_0
theorem n11_l2 : LevelN true n11_T 2 n11_d2 := n11_l2_0
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 4 = n11_d2.length := by decide +kernel
def n11_d3_0 : List (List Nat) := [[w97,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 :=
  levelStep_fast (nl := 4) (nx := n11_x2) (hintWords 4 32 [0xe4]) n11_cfg n11_l2 n11_len2 rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 :=
  lowSearch n11_B n11_l3 (by decide +kernel)

def n13_T : Nat := 0x2ac02ac02ac02ac0
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n13_B n11_B n11_L (by decide +kernel)
def n13_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n13_s0
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n13_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d4_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4_0 : LevelN true n13_T 4 n13_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n13_cfg (LevelN_nil true n13_T 3) rfl rfl (by decide +kernel)
def n13_d4 : List (List Nat) := n13_d4_0
theorem n13_l4 : LevelN true n13_T 4 n13_d4 := n13_l4_0
def n13_x4 := toC16 n13_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len4 : 1 = n13_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 5 :=
  lowSearch n13_B n13_l4 (by decide +kernel)

def n16_T : Nat := 0xacacacacacacacac
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,32,0x80]
def n16_QM : List Nat := [1,2,16,64]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 15 4 4 16 0x1111 0xffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d2_0 : List (List Nat) := [[w97,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 1) rfl rfl (by decide +kernel)
def n16_d2 : List (List Nat) := n16_d2_0
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := n16_l2_0
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 1 = n16_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 3 :=
  lowSearch n16_B n16_l2 (by decide +kernel)

def n17_T : Nat := 0x3ac03ac03ac03ac
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n17_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s1 : SliceProp true n17_R n17_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n17_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s2 : SliceProp true n17_R n17_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n17_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s3 : SliceProp true n17_R n17_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n17_B n16_B n16_L (by decide +kernel)
def n17_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xff,3,[0,1,2],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n17_s0
  · exact n17_s1
  · exact n17_s2
  · exact n17_s3
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(1,[(1,0,1)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[2,3,5,7,8,9],[0,1,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [4,8,32,0x80,0x100,0x200]
def n17_QM : List Nat := [1,2,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d3_0 : List (List Nat) := [[w97,w177,w185,w220],[w26,w97,w177,w185],[w97,w128,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1b7]) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 3 = n17_d3.length := by decide +kernel
def n17_d4_0 : List (List Nat) := [[w97,w152,w177,w185],[w97,w126,w152,w185,w220],[w26,w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 :=
  levelStep_fast (nl := 3) (nx := n17_x3) (hintWords 16 16 [0x408a953266266222,0xa5b409]) n17_cfg n17_l3 n17_len3 rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 3 = n17_d4.length := by decide +kernel
def n17_d5_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l5_0 : LevelN true n17_T 5 n17_d5_0 :=
  levelStep_fast (nl := 3) (nx := n17_x4) (hintWords 16 16 [0x1004014000000000,0x1ba11551555955]) n17_cfg n17_l4 n17_len4 rfl (by decide +kernel)
def n17_d5 : List (List Nat) := n17_d5_0
theorem n17_l5 : LevelN true n17_T 5 n17_d5 := n17_l5_0
def n17_x5 := toC16 n17_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len5 : 1 = n17_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 6 :=
  lowSearch n17_B n17_l5 (by decide +kernel)

def n18_T : Nat := 0x3acacac03acacac
def n18_R : List Nat := [0,1,2,3,4]
def n18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,16,24),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x55555555,5,[1,3,4,2],false) :=
  mkSlice (w := 0) n18_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n18_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0x33333333,5,[0,3,4,2],false) :=
  mkSlice (w := 0) n18_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s3 : SliceProp true n18_R n18_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n18_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s4 : SliceProp true n18_R n18_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n18_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s5 : SliceProp true n18_R n18_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n18_B n17_B n17_L (by decide +kernel)
def n18_Z : List SliceD := [(0x55555555,5,[1,3,4,2],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,3,4,2],false),(0x5050505,4,[1,3,4],false),(0xff,3,[0,1,2],false),(0xff00ff00,6,[0,1,2,4],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n18_s0
  · exact n18_s1
  · exact n18_s2
  · exact n18_s3
  · exact n18_s4
  · exact n18_s5
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(1,[]),(2,[]),(3,[]),(5,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[2,3,5,7,10,11,13,15,18,19,21,23,24,25],[0,1,4,6,8,9,12,14,16,17,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [4,8,32,0x80,0x400,0x800,0x2000,0x8000,0x40000,0x80000,0x200000,0x800000,0x1000000,0x2000000]
def n18_QM : List Nat := [1,2,16,64,0x100,0x200,0x1000,0x4000,0x10000,0x20000,0x100000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 6 6 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d6_0 : List (List Nat) := [[w97,w126,w152,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l6_0 : LevelN true n18_T 6 n18_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x46c1201211249249,0x502402401b01b0db,0x14502d]) n18_cfg (LevelN_nil true n18_T 5) rfl rfl (by decide +kernel)
def n18_d6 : List (List Nat) := n18_d6_0
theorem n18_l6 : LevelN true n18_T 6 n18_d6 := n18_l6_0
def n18_x6 := toC16 n18_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len6 : 1 = n18_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 7 :=
  lowSearch n18_B n18_l6 (by decide +kernel)

def n22_T : Nat := 0x6e6e6e6e6e6e6e6e
def n22_R : List Nat := [0,1,2]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,32,64]
def n22_QM : List Nat := [1,16,0x80]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 7 5 3 8 0x1249 0x7fff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d1_0 : List (List Nat) := [[w92,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l1_0 : LevelN true n22_T 1 n22_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n22_cfg (LevelN_nil true n22_T 0) rfl rfl (by decide +kernel)
def n22_d1 : List (List Nat) := n22_d1_0
theorem n22_l1 : LevelN true n22_T 1 n22_d1 := n22_l1_0
def n22_x1 := toC16 n22_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len1 : 1 = n22_d1.length := by decide +kernel
def n22_d2_0 : List (List Nat) := [[w89,w97,w126],[w35,w97,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l2_0 : LevelN true n22_T 2 n22_d2_0 :=
  levelStep_fast (nl := 1) (nx := n22_x1) (hintWords 2 64 [1]) n22_cfg n22_l1 n22_len1 rfl (by decide +kernel)
def n22_d2 : List (List Nat) := n22_d2_0
theorem n22_l2 : LevelN true n22_T 2 n22_d2 := n22_l2_0
def n22_x2 := toC16 n22_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len2 : 2 = n22_d2.length := by decide +kernel
def n22_d3_0 : List (List Nat) := [[w97,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 :=
  levelStep_fast (nl := 2) (nx := n22_x2) (hintWords 4 32 [0xe4]) n22_cfg n22_l2 n22_len2 rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 1 = n22_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 :=
  lowSearch n22_B n22_l3 (by decide +kernel)

def n23_T : Nat := 0x6e006e006e006e
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n23_B n22_B n22_L (by decide +kernel)
def n23_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,4,8,32,64]
def n23_QM : List Nat := [1,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d4_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x124a3488]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)

def n24_T : Nat := 0x2e2e2e2e2e2e2e2e
def n24_R : List Nat := [0,1,2]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,32]
def n24_QM : List Nat := [1,16,64,0x80]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 15 4 4 16 0x1111 0xffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d2_0 : List (List Nat) := [[w97,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l2_0 : LevelN true n24_T 2 n24_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n24_cfg (LevelN_nil true n24_T 1) rfl rfl (by decide +kernel)
def n24_d2 : List (List Nat) := n24_d2_0
theorem n24_l2 : LevelN true n24_T 2 n24_d2 := n24_l2_0
def n24_x2 := toC16 n24_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len2 : 1 = n24_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 3 :=
  lowSearch n24_B n24_l2 (by decide +kernel)

def n25_T : Nat := 0x2e002e002e002e
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,32]
def n25_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d3_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n27_T : Nat := 0x2c002c002c002c
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n27_B n6_B n6_L (by decide +kernel)
def n27_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,32]
def n27_QM : List Nat := [1,2,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d4_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)

def n28_T : Nat := 0x2cec2cec2cec2cec
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n28_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n28_B n24_B n24_L (by decide +kernel)
def n28_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n28_s0
  · exact n28_s1
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n28_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d4_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x5e50]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_d4 : List (List Nat) := n28_d4_0
theorem n28_l4 : LevelN true n28_T 4 n28_d4 := n28_l4_0
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 1 = n28_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 :=
  lowSearch n28_B n28_l4 (by decide +kernel)

def n29_T : Nat := 0x2cec00002cec
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n29_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n29_B n25_B n25_L (by decide +kernel)
def n29_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n29_s0
  · exact n29_s1
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000]
def n29_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 9 9 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d5_0 : List (List Nat) := [[w97,w126,w152,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x8761115432001100]) n29_cfg (LevelN_nil true n29_T 4) rfl rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 :=
  lowSearch n29_B n29_l5 (by decide +kernel)

def n30_T : Nat := 0x8b808b808b808b8
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n30_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n30_B n16_B n16_L (by decide +kernel)
def n30_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xff,3,[0,2,1],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n30_s0
  · exact n30_s1
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [8,16,32,0x80,0x800]
def n30_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d3_0 : List (List Nat) := [[w82,w126,w152,w185],[w26,w97,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 2 = n30_d3.length := by decide +kernel
def n30_d4_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 :=
  levelStep_fast (nl := 2) (nx := n30_x3) (hintWords 4 32 [0xd2]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_d4 : List (List Nat) := n30_d4_0
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := n30_l4_0
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 1 = n30_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 :=
  lowSearch n30_B n30_l4 (by decide +kernel)

def n31_T : Nat := 0x1a1a1a1a1a1a1a1a
def n31_R : List Nat := [0,1,2]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,16]
def n31_QM : List Nat := [1,4,32,64,0x80]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 31 3 5 32 0x421 0x7fff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d1_0 : List (List Nat) := [[w97,w107],[w140,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l1_0 : LevelN true n31_T 1 n31_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 0) rfl rfl (by decide +kernel)
def n31_d1 : List (List Nat) := n31_d1_0
theorem n31_l1 : LevelN true n31_T 1 n31_d1 := n31_l1_0
def n31_x1 := toC16 n31_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len1 : 2 = n31_d1.length := by decide +kernel
def n31_d2_0 : List (List Nat) := [[w97,w145,w152],[w66,w97,w152],[w97,w111,w152],[w54,w97,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l2_0 : LevelN true n31_T 2 n31_d2_0 :=
  levelStep_fast (nl := 2) (nx := n31_x1) (hintWords 2 64 [2]) n31_cfg n31_l1 n31_len1 rfl (by decide +kernel)
def n31_d2 : List (List Nat) := n31_d2_0
theorem n31_l2 : LevelN true n31_T 2 n31_d2 := n31_l2_0
def n31_x2 := toC16 n31_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len2 : 4 = n31_d2.length := by decide +kernel
def n31_d3_0 : List (List Nat) := [[w97,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 4) (nx := n31_x2) (hintWords 4 32 [0xe4]) n31_cfg n31_l2 n31_len2 rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 :=
  lowSearch n31_B n31_l3 (by decide +kernel)

def n33_T : Nat := 0x12e012e012e012e
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n33_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n33_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n33_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n33_B n24_B n24_L (by decide +kernel)
def n33_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,3,[0,1,2],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(2,[]),(1,[(1,0,1)]),(2,[(1,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(2,[(2,0,1)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,4,8,32,0x100]
def n33_QM : List Nat := [1,16,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 13 13 2047 5 11 2048 0x100200400801 0x7fffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d2_0 : List (List Nat) := [[w145,w178,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l2_0 : LevelN true n33_T 2 n33_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n33_cfg (LevelN_nil true n33_T 1) rfl rfl (by decide +kernel)
def n33_d2 : List (List Nat) := n33_d2_0
theorem n33_l2 : LevelN true n33_T 2 n33_d2 := n33_l2_0
def n33_x2 := toC16 n33_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len2 : 1 = n33_d2.length := by decide +kernel
def n33_d3_0 : List (List Nat) := [[w56,w145,w152,w185],[w60,w145,w152,w185],[w134,w145,w152,w185],[w25,w72,w126,w152],[w46,w97,w126,w185],[w142,w145,w152,w208],[w25,w145,w152,w208],[w145,w152,w208,w220],[w42,w145,w152,w208],[w145,w149,w185,w208],[w45,w145,w185,w208],[w126,w145,w178,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_0 : LevelN true n33_T 3 n33_d3_0 :=
  levelStep_fast (nl := 1) (nx := n33_x2) (hintWords 16 16 [0xd851d5]) n33_cfg n33_l2 n33_len2 rfl (by decide +kernel)
def n33_d3_1 : List (List Nat) := [[w46,w126,w145,w185],[w25,w51,w126,w152],[w62,w145,w152,w185],[w129,w145,w152,w185],[w52,w177,w185,w220],[w39,w97,w126,w185],[w97,w177,w208,w220]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3_1 : LevelN true n33_T 3 n33_d3_1 :=
  levelStep_fast (nl := 1) (nx := n33_x2) (hintWords 2 64 []) n33_cfg n33_l2 n33_len2 rfl (by decide +kernel)
def n33_d3 : List (List Nat) := (n33_d3_0 ++ n33_d3_1)
theorem n33_l3 : LevelN true n33_T 3 n33_d3 := (LevelN_append n33_l3_0 n33_l3_1)
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 19 = n33_d3.length := by decide +kernel
def n33_d4_0 : List (List Nat) := [[w126,w145,w152,w170,w185],[w126,w145,w152,w185,w203],[w72,w126,w145,w152,w185],[w97,w145,w152,w185,w208],[w97,w126,w152,w180,w185],[w41,w97,w126,w152,w185],[w97,w126,w152,w185,w212],[w25,w97,w126,w152,w185],[w145,w152,w185,w208],[w126,w145,w152,w180,w185],[w41,w126,w145,w152,w185],[w126,w142,w145,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 19) (nx := n33_x3) (hintWords 32 12 [0x102010bc4e0b424,0x9ca0188ce0098a2,0x30437296c5ad000,0x1712080a7081a4]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4_1 : List (List Nat) := [[w126,w145,w152,w185,w212],[w25,w126,w145,w152,w185],[w51,w126,w145,w152,w185],[w126,w145,w152,w185,w220],[w42,w126,w145,w152,w185],[w52,w152,w177,w185],[w52,w126,w152,w185,w220],[w42,w52,w126,w152,w185],[w126,w152,w170,w185,w203],[w56,w97,w126,w152,w185],[w97,w126,w170,w185,w220],[w97,w126,w152,w185,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_1 : LevelN true n33_T 4 n33_d4_1 :=
  levelStep_fast (nl := 19) (nx := n33_x3) (hintWords 32 12 [0xd0ba7ea600e4ae,0xe84e6318d54879b,0x25b400127aa]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4_2 : List (List Nat) := [[w27,w97,w126,w152,w185],[w60,w97,w126,w152,w185],[w43,w97,w126,w152,w185],[w97,w126,w134,w152,w185],[w97,w126,w152,w163,w185],[w71,w97,w126,w152,w185],[w97,w152,w177,w185,w208],[w97,w126,w177,w185,w220],[w97,w126,w152,w185,w224],[w29,w97,w126,w152,w185],[w73,w97,w126,w152,w185],[w97,w126,w152,w208,w220]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_2 : LevelN true n33_T 4 n33_d4_2 :=
  levelStep_fast (nl := 19) (nx := n33_x3) (hintWords 32 12 [0x17fa2f9bc303dc0,0xfe89]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4_3 : List (List Nat) := [[w42,w97,w126,w152,w208],[w97,w126,w149,w185,w208],[w45,w97,w126,w152,w185],[w45,w97,w126,w185,w208],[w45,w97,w126,w185],[w97,w109,w126,w152,w185],[w97,w126,w152,w161,w185],[w58,w97,w126,w152,w220],[w75,w97,w126,w152,w185],[w62,w97,w126,w152,w185],[w97,w105,w126,w152,w185],[w97,w126,w129,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_3 : LevelN true n33_T 4 n33_d4_3 :=
  levelStep_fast (nl := 19) (nx := n33_x3) (hintWords 32 12 [0x16d694dd09b0d35,0x13c]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_d4 : List (List Nat) := ((n33_d4_0 ++ n33_d4_1) ++ (n33_d4_2 ++ n33_d4_3))
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := (LevelN_append (LevelN_append n33_l4_0 n33_l4_1) (LevelN_append n33_l4_2 n33_l4_3))
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 48 = n33_d4.length := by decide +kernel
def n33_d5_0 : List (List Nat) := [[w97,w126,w145,w152,w185],[w126,w145,w152,w185],[w52,w126,w152,w185],[w97,w126,w152,w170,w185],[w97,w126,w152,w185,w203],[w72,w97,w126,w152,w185],[w97,w126,w152,w177,w185],[w97,w126,w152,w185,w208],[w58,w97,w126,w152,w185],[w97,w126,w152,w185,w220],[w42,w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 :=
  levelStep_fast (nl := 48) (nx := n33_x4) (hintWords 64 10 [0x340040040000000,0x1410003c0380140,0x944c20d2443050,0x45041041040000,0x6055d6141041541,0x4001d15c15b699,0,0x4104104105e041,0xc000000d80a7ca,0x8814411040210c0,0xe0a59020e3000,0x4c1082080080021,0x20009c3903981,0x820c2a42042a02,0x4604608008200f,0x4304106a01101e,0xbad083b01041ac3,0xbc04c0041541402,0xc7008208108106b,0x41d74cc3b43c83,0xc2dc2042002d82,0xb8081082041082,0xe409002cb0e37dc,0x83e81b41e300ec,0x2ec20c3082083,0x81d0820c2042f02,0x830820b1249302]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 11 = n33_d5.length := by decide +kernel
def n33_d6_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_0 : LevelN true n33_T 6 n33_d6_0 :=
  levelStep_fast (nl := 11) (nx := n33_x5) (hintWords 32 12 [0x880608002f039a0,0xb0ea1a046198640,0x2e3]) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6 : List (List Nat) := n33_d6_0
theorem n33_l6 : LevelN true n33_T 6 n33_d6 := n33_l6_0
def n33_x6 := toC16 n33_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len6 : 1 = n33_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 7 :=
  lowSearch n33_B n33_l6 (by decide +kernel)

def n34_T : Nat := 0x3e3e3e3e3e3e3e3e
def n34_R : List Nat := [0,1,2]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,16,32]
def n34_QM : List Nat := [1,64,0x80]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 7 5 3 8 0x1249 0x7fff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d1_0 : List (List Nat) := [[w126,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l1_0 : LevelN true n34_T 1 n34_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n34_cfg (LevelN_nil true n34_T 0) rfl rfl (by decide +kernel)
def n34_d1 : List (List Nat) := n34_d1_0
theorem n34_l1 : LevelN true n34_T 1 n34_d1 := n34_l1_0
def n34_x1 := toC16 n34_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len1 : 1 = n34_d1.length := by decide +kernel
def n34_d2_0 : List (List Nat) := [[w126,w145,w152],[w35,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l2_0 : LevelN true n34_T 2 n34_d2_0 :=
  levelStep_fast (nl := 1) (nx := n34_x1) (hintWords 2 64 [1]) n34_cfg n34_l1 n34_len1 rfl (by decide +kernel)
def n34_d2 : List (List Nat) := n34_d2_0
theorem n34_l2 : LevelN true n34_T 2 n34_d2 := n34_l2_0
def n34_x2 := toC16 n34_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len2 : 2 = n34_d2.length := by decide +kernel
def n34_d3_0 : List (List Nat) := [[w97,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 :=
  levelStep_fast (nl := 2) (nx := n34_x2) (hintWords 4 32 [0x6c]) n34_cfg n34_l2 n34_len2 rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)

def n36_T : Nat := 0xbf80bf80bf80bf8
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n36_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n36_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n36_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n36_B n16_B n16_L (by decide +kernel)
def n36_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(1,[(2,0,1),(1,2,3)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,0,1)]),(1,[(2,0,1)]),(0,[(0,1,2)]),(1,[(2,0,2)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x800]
def n36_QM : List Nat := [1,2,4,0x400,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d3_0 : List (List Nat) := [[w97,w126,w152,w189],[w97,w126,w152,w160],[w37,w97,w152,w189],[w37,w97,w152,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xb2c]) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_d3 : List (List Nat) := n36_d3_0
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := n36_l3_0
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 4 = n36_d3.length := by decide +kernel
def n36_d4_0 : List (List Nat) := [[w97,w152,w177,w185],[w37,w97,w126,w152,w185],[w37,w97,w152,w185],[w97,w114,w126,w152,w185],[w23,w97,w126,w152,w185],[w97,w126,w152,w185,w220],[w42,w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 :=
  levelStep_fast (nl := 4) (nx := n36_x3) (hintWords 16 16 [0x76076ba23010011,0x9811dc0]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_d4 : List (List Nat) := n36_d4_0
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := n36_l4_0
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 7 = n36_d4.length := by decide +kernel
def n36_d5_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_0 : LevelN true n36_T 5 n36_d5_0 :=
  levelStep_fast (nl := 7) (nx := n36_x4) (hintWords 32 12 [0x8c421044200062,0x340c5a80110842,0x2017840e]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5 : List (List Nat) := n36_d5_0
theorem n36_l5 : LevelN true n36_T 5 n36_d5 := n36_l5_0
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 1 = n36_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 6 :=
  lowSearch n36_B n36_l5 (by decide +kernel)

def n37_T : Nat := 0xefa0efa0efa0efa
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n37_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n37_B n34_B n34_L (by decide +kernel)
def n37_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n37_s0
  · exact n37_s1
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n37_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d4_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n37_cfg (LevelN_nil true n37_T 3) rfl rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 1 = n37_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 5 :=
  lowSearch n37_B n37_l4 (by decide +kernel)

def n41_T : Nat := 0x8a808a808a808a8
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [8,32,0x80,0x800]
def n41_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d3_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)

def n42_T : Nat := 0x3cec3cec3cec3cec
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n42_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n42_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n42_B n34_B n34_L (by decide +kernel)
def n42_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n42_QM : List Nat := [1,2,16,0x100,0x200,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d3_0 : List (List Nat) := [[w97,w126,w148,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3_0 : LevelN true n42_T 3 n42_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_d3 : List (List Nat) := n42_d3_0
theorem n42_l3 : LevelN true n42_T 3 n42_d3 := n42_l3_0
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 1 = n42_d3.length := by decide +kernel
def n42_d4_0 : List (List Nat) := [[w97,w114,w126,w152,w185],[w97,w126,w152,w185,w208],[w23,w97,w126,w152,w185],[w58,w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 1) (nx := n42_x3) (hintWords 8 21 [0x22e4410c8]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_d4 : List (List Nat) := n42_d4_0
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := n42_l4_0
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 4 = n42_d4.length := by decide +kernel
def n42_d5_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_0 : LevelN true n42_T 5 n42_d5_0 :=
  levelStep_fast (nl := 4) (nx := n42_x4) (hintWords 16 16 [0x20010000,0x2222229876222201]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_d5 : List (List Nat) := n42_d5_0
theorem n42_l5 : LevelN true n42_T 5 n42_d5 := n42_l5_0
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 1 = n42_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 6 :=
  lowSearch n42_B n42_l5 (by decide +kernel)

def n44_T : Nat := 0xaea0aea0aea0aea
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n44_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 1 = n44_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 4 :=
  lowSearch n44_B n44_l3 (by decide +kernel)

def n45_T : Nat := 0xaeaf0c00aeaf0c0
def n45_R : List Nat := [0,1,2,3,4]
def n45_E : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x55555555,4,[2,1,3,4],false) :=
  mkSlice (w := 0) n45_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xaaaaaaaa,6,[1,4,2,3],false) :=
  mkSlice (w := 1) n45_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0x33333333,5,[0,2,3,4],false) :=
  mkSlice (w := 0) n45_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xcccccccc,5,[0,2,4,3],false) :=
  mkSlice (w := 2) n45_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s4 : SliceProp true n45_R n45_T (0xf0f0f0f0,5,[1,0,3,4],false) :=
  mkSlice (w := 4) n45_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s5 : SliceProp true n45_R n45_T (0x33003300,4,[0,2,4],false) :=
  mkSlice (w := 8) n45_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s6 : SliceProp true n45_R n45_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n45_B n44_B n44_L (by decide +kernel)
def n45_Z : List SliceD := [(0x55555555,4,[2,1,3,4],false),(0xaaaaaaaa,6,[1,4,2,3],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,4,3],false),(0xf0f0f0f0,5,[1,0,3,4],false),(0x33003300,4,[0,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
  · exact n45_s3
  · exact n45_s4
  · exact n45_s5
  · exact n45_s6
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(4,[]),(5,[]),(1,[]),(6,[]),(3,[])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[6,7,12,13,14,15,17,19,21,22,23,25,27],[0,1,2,3,4,5,8,9,10,11,16,18,20,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [64,0x80,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n45_QM : List Nat := [1,2,4,8,16,32,0x100,0x200,0x400,0x800,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 7 7 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d6_0 : List (List Nat) := [[w97,w126,w152,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6_0 : LevelN true n45_T 6 n45_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1264160618410208,0x5492491249271389,0x1dad5]) n45_cfg (LevelN_nil true n45_T 5) rfl rfl (by decide +kernel)
def n45_d6 : List (List Nat) := n45_d6_0
theorem n45_l6 : LevelN true n45_T 6 n45_d6 := n45_l6_0
def n45_x6 := toC16 n45_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len6 : 1 = n45_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 7 :=
  lowSearch n45_B n45_l6 (by decide +kernel)

def n48_T : Nat := 0x7a807a807a807a8
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n48_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n48_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n48_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n48_B n7_B n7_L (by decide +kernel)
def n48_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
  · exact n48_s3
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [8,32,0x80,0x100,0x200,0x400]
def n48_QM : List Nat := [1,2,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d5_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_0 : LevelN true n48_T 5 n48_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff002005555004]) n48_cfg (LevelN_nil true n48_T 4) rfl rfl (by decide +kernel)
def n48_d5 : List (List Nat) := n48_d5_0
theorem n48_l5 : LevelN true n48_T 5 n48_d5 := n48_l5_0
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 1 = n48_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 6 :=
  lowSearch n48_B n48_l5 (by decide +kernel)

def n50_T : Nat := 0x2a2e2a002a2e2a
def n50_R : List Nat := [0,1,2,3,4]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,2,10),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xcccccccc,4,[0,3,4,2],false) :=
  mkSlice (w := 2) n50_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n50_B n25_B n25_L (by decide +kernel)
def n50_Z : List SliceD := [(0xcccccccc,4,[0,3,4,2],false),(0xff00ff00,4,[0,1,2,4],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n50_s0
  · exact n50_s1
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,3,5,9,10,11,13,17,19,21],[0,2,4,6,7,8,12,14,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,8,32,0x200,0x400,0x800,0x2000,0x20000,0x80000,0x200000]
def n50_QM : List Nat := [1,4,16,64,0x80,0x100,0x1000,0x4000,0x8000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 2 2 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d5_0 : List (List Nat) := [[w97,w126,w152,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_0 : LevelN true n50_T 5 n50_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [12]) n50_cfg (LevelN_nil true n50_T 4) rfl rfl (by decide +kernel)
def n50_d5 : List (List Nat) := n50_d5_0
theorem n50_l5 : LevelN true n50_T 5 n50_d5 := n50_l5_0
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 1 = n50_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 6 :=
  lowSearch n50_B n50_l5 (by decide +kernel)

def n51_T : Nat := 0x388038803880388
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n51_B n31_B n31_L (by decide +kernel)
def n51_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [8,0x80,0x100,0x200]
def n51_QM : List Nat := [1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d4_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n51_cfg (LevelN_nil true n51_T 3) rfl rfl (by decide +kernel)
def n51_d4 : List (List Nat) := n51_d4_0
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := n51_l4_0
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 1 = n51_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 5 :=
  lowSearch n51_B n51_l4 (by decide +kernel)

def n52_T : Nat := 0xafeca000afeca0
def n52_R : List Nat := [0,1,2,3,4]
def n52_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x55555555,5,[1,3,2,4],false) :=
  mkSlice (w := 0) n52_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xaaaaaaaa,5,[2,1,4,3],false) :=
  mkSlice (w := 1) n52_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0x33333333,5,[0,2,4,3],false) :=
  mkSlice (w := 0) n52_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n52_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s4 : SliceProp true n52_R n52_T (0x5050505,4,[1,4,3],false) :=
  mkSlice (w := 0) n52_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s5 : SliceProp true n52_R n52_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n52_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s6 : SliceProp true n52_R n52_T (0x330033,3,[0,4,2],false) :=
  mkSlice (w := 0) n52_B n16_B n16_L (by decide +kernel)
def n52_Z : List SliceD := [(0x55555555,5,[1,3,2,4],false),(0xaaaaaaaa,5,[2,1,4,3],false),(0x33333333,5,[0,2,4,3],false),(0xcccccccc,6,[0,2,3,4],false),(0x5050505,4,[1,4,3],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0x330033,3,[0,4,2],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
  · exact n52_s3
  · exact n52_s4
  · exact n52_s5
  · exact n52_s6
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(6,[]),(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(3,[(1,2,3)]),(3,[(3,2,3)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[5,7,10,11,13,14,15,16,17,18,19,21,23],[0,1,2,3,4,6,8,9,12,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [32,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000]
def n52_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x1000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 9 9 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d6_0 : List (List Nat) := [[w97,w126,w152,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l6_0 : LevelN true n52_T 6 n52_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x2212213200221221,0x1541511141410122,0x81710606160144]) n52_cfg (LevelN_nil true n52_T 5) rfl rfl (by decide +kernel)
def n52_d6 : List (List Nat) := n52_d6_0
theorem n52_l6 : LevelN true n52_T 6 n52_d6 := n52_l6_0
def n52_x6 := toC16 n52_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len6 : 1 = n52_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 7 :=
  lowSearch n52_B n52_l6 (by decide +kernel)

def n53_T : Nat := 0x1a001a001a001a
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n53_B n6_B n6_L (by decide +kernel)
def n53_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,8,16]
def n53_QM : List Nat := [1,4,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23000440]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
def n53_d4 : List (List Nat) := n53_d4_0
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := n53_l4_0
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 1 = n53_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 5 :=
  lowSearch n53_B n53_l4 (by decide +kernel)

def n54_T : Nat := 0x35a035a035a035a
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n54_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n54_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n54_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n54_B n24_B n24_L (by decide +kernel)
def n54_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(1,0,2)]),(2,[(2,0,2)]),(3,[]),(2,[]),(0,[]),(1,[(1,0,1)]),(2,[(1,0,2),(1,1,2)]),(1,[]),(2,[(1,1,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,8,16,64,0x100,0x200]
def n54_QM : List Nat := [1,4,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d3_0 : List (List Nat) := [[w126,w152,w203,w220],[w42,w126,w152,w203],[w105,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_0 : LevelN true n54_T 3 n54_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x16e]) n54_cfg (LevelN_nil true n54_T 2) rfl rfl (by decide +kernel)
def n54_d3 : List (List Nat) := n54_d3_0
theorem n54_l3 : LevelN true n54_T 3 n54_d3 := n54_l3_0
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 3 = n54_d3.length := by decide +kernel
def n54_d4_0 : List (List Nat) := [[w126,w152,w185,w203],[w97,w126,w152,w185,w220],[w42,w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 3) (nx := n54_x3) (hintWords 16 16 [0x78941a9050055050,0xa374b3]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 3 = n54_d4.length := by decide +kernel
def n54_d5_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_0 : LevelN true n54_T 5 n54_d5_0 :=
  levelStep_fast (nl := 3) (nx := n54_x4) (hintWords 16 16 [0x3244494424423333,0xb2a23333732733]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5 : List (List Nat) := n54_d5_0
theorem n54_l5 : LevelN true n54_T 5 n54_d5 := n54_l5_0
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 1 = n54_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 6 :=
  lowSearch n54_B n54_l5 (by decide +kernel)

def n58_T : Nat := 0x25a025a025a025a
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n58_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n58_B n6_B n6_L (by decide +kernel)
def n58_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n58_s0
  · exact n58_s1
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(1,[(2,0,2)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,0,1)]),(0,[(0,1,2),(1,0,3)]),(0,[(0,1,2)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(0,[(3,1,2)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,8,16,64,0x200]
def n58_QM : List Nat := [1,4,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 12 12 2047 5 11 2048 0x100200400801 0x7fffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d3_0 : List (List Nat) := [[w97,w126,w152,w198],[w78,w97,w126,w152],[w97,w126,w152,w165],[w27,w97,w126,w152],[w35,w68,w126,w185],[w97,w126,w163,w185],[w91,w97,w126,w185],[w126,w152,w166,w185],[w36,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l3_0 : LevelN true n58_T 3 n58_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [61]) n58_cfg (LevelN_nil true n58_T 2) rfl rfl (by decide +kernel)
def n58_d3 : List (List Nat) := n58_d3_0
theorem n58_l3 : LevelN true n58_T 3 n58_d3 := n58_l3_0
def n58_x3 := toC16 n58_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len3 : 9 = n58_d3.length := by decide +kernel
def n58_d4_0 : List (List Nat) := [[w89,w97,w126,w152,w185],[w97,w126,w152,w170,w185],[w35,w97,w126,w152,w185],[w68,w97,w126,w152,w185],[w93,w97,w126,w152,w185],[w97,w126,w152,w185,w203],[w20,w97,w126,w152,w185],[w72,w97,w126,w152,w185],[w97,w126,w146,w152,w185],[w97,w126,w152,w185,w220],[w26,w97,w126,w152,w185],[w42,w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_0 : LevelN true n58_T 4 n58_d4_0 :=
  levelStep_fast (nl := 9) (nx := n58_x3) (hintWords 32 12 [0x40017b8016b020,0x10200046200601,0x5280829334a21,0x15a820]) n58_cfg n58_l3 n58_len3 rfl (by decide +kernel)
def n58_d4 : List (List Nat) := n58_d4_0
theorem n58_l4 : LevelN true n58_T 4 n58_d4 := n58_l4_0
def n58_x4 := toC16 n58_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len4 : 12 = n58_d4.length := by decide +kernel
def n58_d5_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l5_0 : LevelN true n58_T 5 n58_d5_0 :=
  levelStep_fast (nl := 12) (nx := n58_x4) (hintWords 32 12 [0x8c1ee6b00000020,0x200040000272,0x2f6ad000]) n58_cfg n58_l4 n58_len4 rfl (by decide +kernel)
def n58_d5 : List (List Nat) := n58_d5_0
theorem n58_l5 : LevelN true n58_T 5 n58_d5 := n58_l5_0
def n58_x5 := toC16 n58_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len5 : 1 = n58_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 6 :=
  lowSearch n58_B n58_l5 (by decide +kernel)

def n59_T : Nat := 0x7fa07fa07fa07fa
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n59_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s1 : SliceProp true n59_R n59_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n59_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s2 : SliceProp true n59_R n59_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n59_B n22_B n22_L (by decide +kernel)
def n59_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n59_s0
  · exact n59_s1
  · exact n59_s2
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,0,2)]),(0,[(2,0,2),(1,1,3)]),(0,[(2,0,2)])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400]
def n59_QM : List Nat := [1,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d3_0 : List (List Nat) := [[w97,w126,w155,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l3_0 : LevelN true n59_T 3 n59_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n59_cfg (LevelN_nil true n59_T 2) rfl rfl (by decide +kernel)
def n59_d3 : List (List Nat) := n59_d3_0
theorem n59_l3 : LevelN true n59_T 3 n59_d3 := n59_l3_0
def n59_x3 := toC16 n59_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len3 : 1 = n59_d3.length := by decide +kernel
def n59_d4_0 : List (List Nat) := [[w93,w97,w126,w152,w185],[w97,w126,w152,w185,w203],[w20,w97,w126,w152,w185],[w72,w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4_0 : LevelN true n59_T 4 n59_d4_0 :=
  levelStep_fast (nl := 1) (nx := n59_x3) (hintWords 8 21 [0x2a8c522d1]) n59_cfg n59_l3 n59_len3 rfl (by decide +kernel)
def n59_d4 : List (List Nat) := n59_d4_0
theorem n59_l4 : LevelN true n59_T 4 n59_d4 := n59_l4_0
def n59_x4 := toC16 n59_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len4 : 4 = n59_d4.length := by decide +kernel
def n59_d5_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l5_0 : LevelN true n59_T 5 n59_d5_0 :=
  levelStep_fast (nl := 4) (nx := n59_x4) (hintWords 16 16 [0x9876000000121111,0x211111000000]) n59_cfg n59_l4 n59_len4 rfl (by decide +kernel)
def n59_d5 : List (List Nat) := n59_d5_0
theorem n59_l5 : LevelN true n59_T 5 n59_d5 := n59_l5_0
def n59_x5 := toC16 n59_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len5 : 1 = n59_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 6 :=
  lowSearch n59_B n59_l5 (by decide +kernel)

def n60_T : Nat := 0x3aa03aa03aa03aa
def n60_R : List Nat := [0,1,2,3]
def n60_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n60_B n24_B n24_L (by decide +kernel)
def n60_Z : List SliceD := [(0x3333,3,[0,3,2],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n60_s0
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [2,8,32,0x80,0x100,0x200]
def n60_QM : List Nat := [1,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d3_0 : List (List Nat) := [[w97,w126,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l3_0 : LevelN true n60_T 3 n60_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n60_cfg (LevelN_nil true n60_T 2) rfl rfl (by decide +kernel)
def n60_d3 : List (List Nat) := n60_d3_0
theorem n60_l3 : LevelN true n60_T 3 n60_d3 := n60_l3_0
def n60_x3 := toC16 n60_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len3 : 1 = n60_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 4 :=
  lowSearch n60_B n60_l3 (by decide +kernel)

def n61_T : Nat := 0x3fafa0003fafa0
def n61_R : List Nat := [0,1,2,3,4]
def n61_E : List (Nat × Nat × Nat) := [(0,4,5),(1,20,22),(2,1,5),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0x55555555,6,[4,1,3,2],false) :=
  mkSlice (w := 0) n61_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0xaaaaaaaa,6,[2,1,3,4],false) :=
  mkSlice (w := 1) n61_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s2 : SliceProp true n61_R n61_T (0x33333333,6,[0,2,4,3],false) :=
  mkSlice (w := 0) n61_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s3 : SliceProp true n61_R n61_T (0xcccccccc,6,[0,3,2,4],false) :=
  mkSlice (w := 2) n61_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s4 : SliceProp true n61_R n61_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n61_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s5 : SliceProp true n61_R n61_T (0xff00ff,5,[0,4,2,1],false) :=
  mkSlice (w := 0) n61_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s6 : SliceProp true n61_R n61_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n61_B n16_B n16_L (by decide +kernel)
def n61_Z : List SliceD := [(0x55555555,6,[4,1,3,2],false),(0xaaaaaaaa,6,[2,1,3,4],false),(0x33333333,6,[0,2,4,3],false),(0xcccccccc,6,[0,3,2,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,5,[0,4,2,1],false),(0x3333,3,[0,3,2],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n61_s0
  · exact n61_s1
  · exact n61_s2
  · exact n61_s3
  · exact n61_s4
  · exact n61_s5
  · exact n61_s6
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(6,[]),(5,[]),(1,[]),(1,[(2,0,3)]),(0,[]),(2,[]),(3,[]),(1,[(1,0,2)]),(0,[(1,2,3)]),(2,[(1,1,3)]),(3,[(1,1,2)]),(3,[(2,2,3),(1,1,2)]),(1,[(2,0,3),(1,2,4)]),(1,[(3,2,3),(1,0,2)]),(1,[(2,0,2)]),(2,[(2,1,3)]),(3,[(3,1,2)]),(0,[(3,2,3)]),(1,[(0,0,3)]),(0,[(0,0,3)]),(3,[(0,2,3)]),(3,[(0,2,3),(1,1,4)]),(1,[(1,0,3)]),(0,[(1,0,3)]),(2,[(1,1,2)]),(3,[(1,2,3)]),(0,[(3,0,3)]),(3,[(2,2,3)]),(2,[(2,1,2)]),(0,[(3,0,3),(1,2,4)]),(3,[(2,2,3),(1,1,4)]),(2,[(2,1,2),(1,3,4)]),(0,[(3,0,3),(2,2,4)]),(1,[(2,0,3),(2,2,4)]),(3,[(2,2,3),(2,1,4)]),(2,[(2,1,2),(2,3,4)]),(1,[(3,0,3)]),(3,[(3,2,3)]),(0,[(1,0,2)]),(1,[(1,2,3)]),(2,[(1,2,3)]),(3,[(1,1,3)]),(0,[(1,0,2),(0,3,4)]),(1,[(3,2,3)]),(0,[(2,0,2)]),(3,[(3,1,3)])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[[]],[5,7,8,9,10,11,13,15,16,17,18,19,20,21],[0,1,2,3,4,6,12,14,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [32,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n61_QM : List Nat := [1,2,4,8,16,64,0x1000,0x4000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 47 47 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d4_0 : List (List Nat) := [[w16,w30,w97,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_0 : LevelN true n61_T 4 n61_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n61_cfg (LevelN_nil true n61_T 3) rfl rfl (by decide +kernel)
def n61_d4 : List (List Nat) := n61_d4_0
theorem n61_l4 : LevelN true n61_T 4 n61_d4 := n61_l4_0
def n61_x4 := toC16 n61_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len4 : 1 = n61_d4.length := by decide +kernel
def n61_d5_0 : List (List Nat) := [[w14,w97,w126,w185,w220,w225],[w30,w97,w126,w152,w220,w225],[w16,w97,w126,w152,w185,w225],[w97,w126,w152,w185,w225,w227],[w10,w97,w126,w152,w185,w225],[w26,w97,w126,w185,w225,w230],[w14,w26,w97,w126,w185,w225],[w97,w126,w152,w185,w217,w225],[w33,w97,w126,w152,w185,w225],[w14,w97,w126,w152,w187,w225],[w97,w126,w152,w185,w187,w225],[w97,w126,w152,w187,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_0 : LevelN true n61_T 5 n61_d5_0 :=
  levelStep_fast (nl := 1) (nx := n61_x4) (hintWords 64 10 [0xc5bce34b04c088,0x4d0471c1bcd047,0x78704705604f04f,0x1e07c31600a07cd,0x7df81e34d78d781,0x1f820]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5_1 : List (List Nat) := [[w14,w97,w126,w152,w182,w225],[w97,w126,w152,w185,w190,w225],[w97,w126,w151,w152,w185,w225],[w97,w126,w147,w152,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_1 : LevelN true n61_T 5 n61_d5_1 :=
  levelStep_fast (nl := 1) (nx := n61_x4) (hintWords 64 10 [0x6b04790d9238a1,0xd0411c3147]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5 : List (List Nat) := (n61_d5_0 ++ n61_d5_1)
theorem n61_l5 : LevelN true n61_T 5 n61_d5 := (LevelN_append n61_l5_0 n61_l5_1)
def n61_x5 := toC16 n61_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len5 : 16 = n61_d5.length := by decide +kernel
def n61_d6_0 : List (List Nat) := [[w97,w126,w152,w185,w220,w225],[w26,w97,w126,w152,w185,w225],[w97,w126,w150,w152,w185,w225],[w97,w126,w152,w185,w225,w230],[w14,w97,w126,w152,w185,w225],[w47,w97,w126,w152,w185,w225],[w97,w126,w152,w185,w225,w231],[w30,w97,w126,w152,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l6_0 : LevelN true n61_T 6 n61_d6_0 :=
  levelStep_fast (nl := 16) (nx := n61_x5) (hintWords 64 10 [0x140208008000,0x2c2280009203003,0x1c0280006001082,0xbc00000000802ca,0xcf031001c02002,0x474114060503c3,0x3d2073c81000082,0x4020914123cf3cf,0x43075d02000091,0x410535011414c3,0x555047041041181,0x2076044041041,0x5d85c0000041000,0x640043003000140,0x600169965a000,0x40d001c0640,0x11b004dc0002000,0x1dd7011030c40c5,0xeb9e0204118175d,0x6c411b000082ef3,0xbdc75d71c05d741,0x30c0001000075,0x40007040005940,0x100203c000006,0x1041980001040,0xa03a27a289c1000,0x1a906aa420aaa43,0x80cc0f47aa9069,0xc1042081041081,0x41181045b01043,0x4207e0000411c1,0x410ae04106cb41,0x1081042c01]) n61_cfg n61_l5 n61_len5 rfl (by decide +kernel)
def n61_d6 : List (List Nat) := n61_d6_0
theorem n61_l6 : LevelN true n61_T 6 n61_d6 := n61_l6_0
def n61_x6 := toC16 n61_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len6 : 8 = n61_d6.length := by decide +kernel
def n61_d7_0 : List (List Nat) := [[w97,w126,w152,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l7_0 : LevelN true n61_T 7 n61_d7_0 :=
  levelStep_fast (nl := 8) (nx := n61_x6) (hintWords 64 10 [0xc30c31430c30c3,0xc50c30c30830c2,0x1871821c6186186,0xbc21c6186186086,0xd82d42d33cb10b0]) n61_cfg n61_l6 n61_len6 rfl (by decide +kernel)
def n61_d7 : List (List Nat) := n61_d7_0
theorem n61_l7 : LevelN true n61_T 7 n61_d7 := n61_l7_0
def n61_x7 := toC16 n61_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len7 : 1 = n61_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 8 :=
  lowSearch n61_B n61_l7 (by decide +kernel)

def n62_T : Nat := 0x2ac000002ac0
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0xaaaaaaaa,5,[3,1,2,4],false) :=
  mkSlice (w := 1) n62_B n8_B n8_L (by decide +kernel)
def n62_Z : List SliceD := [(0xaaaaaaaa,5,[3,1,2,4],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n62_s0
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(1,0,3)]),(0,[(2,0,3)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n62_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 10 10 134217727 5 27 134217728 0x1000000200000040000008000001 0x7fffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d5_0 : List (List Nat) := [[w97,w126,w152,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_0 : LevelN true n62_T 5 n62_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x987654320001111]) n62_cfg (LevelN_nil true n62_T 4) rfl rfl (by decide +kernel)
def n62_d5 : List (List Nat) := n62_d5_0
theorem n62_l5 : LevelN true n62_T 5 n62_d5 := n62_l5_0
def n62_x5 := toC16 n62_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len5 : 1 = n62_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 6 :=
  lowSearch n62_B n62_l5 (by decide +kernel)

def n109_T : Nat := 0x131c5f58001c0858
def n109_R : List Nat := [0,1,2,3,4,5]
def n109_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12),(4,2,18),(5,8,40)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_B : baseOK n109_T n109_R n109_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s0 : SliceProp true n109_R n109_T (0x5555555555555555,7,[5,2,3,1,4],false) :=
  mkSlice (w := 0) n109_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s1 : SliceProp true n109_R n109_T (0xaaaaaaaaaaaaaaaa,6,[5,1,3,4,2],false) :=
  mkSlice (w := 1) n109_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s2 : SliceProp true n109_R n109_T (0x333300003333,5,[5,3,2,0],false) :=
  mkSlice (w := 0) n109_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s3 : SliceProp true n109_R n109_T (0xf0f0f0f0f0f0f0f,7,[5,0,1,4,3],false) :=
  mkSlice (w := 0) n109_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s4 : SliceProp true n109_R n109_T (0xff00ff,6,[1,4,0,2],false) :=
  mkSlice (w := 0) n109_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s5 : SliceProp true n109_R n109_T (0xff00ff00ff00ff00,6,[5,0,2,1,4],false) :=
  mkSlice (w := 8) n109_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s6 : SliceProp true n109_R n109_T (0xffff0000ffff,7,[5,1,3,0,2],false) :=
  mkSlice (w := 0) n109_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s7 : SliceProp true n109_R n109_T (0x9999999999999999,8,[5,4,3,2,0],false) :=
  mkEqSlice (src := 0) (dst := 1) n109_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s8 : SliceProp true n109_R n109_T (0x111100001111,3,[5,2,3],false) :=
  mkSlice (w := 0) n109_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s9 : SliceProp true n109_R n109_T (0x4444444444444444,6,[5,2,3,4],false) :=
  mkSlice (w := 2) n109_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s10 : SliceProp true n109_R n109_T (0xa5a5a5a5a5a5a5a5,6,[5,1,4,3,0],false) :=
  mkEqSlice (src := 0) (dst := 2) n109_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s11 : SliceProp true n109_R n109_T (0x505050505050505,5,[5,1,4,3],false) :=
  mkSlice (w := 0) n109_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s12 : SliceProp true n109_R n109_T (0xa0a0a0a0a0a0a0a,5,[5,1,3,4],false) :=
  mkSlice (w := 1) n109_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s13 : SliceProp true n109_R n109_T (0x550055,4,[2,1,4],false) :=
  mkSlice (w := 0) n109_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s14 : SliceProp true n109_R n109_T (0xaa00aa00aa00aa00,4,[5,1,4,2],false) :=
  mkSlice (w := 9) n109_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s15 : SliceProp true n109_R n109_T (0x5555000055550000,6,[5,2,3,1],false) :=
  mkSlice (w := 16) n109_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s16 : SliceProp true n109_R n109_T (0xaaaa0000aaaa0000,5,[5,1,3,2],false) :=
  mkSlice (w := 17) n109_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s17 : SliceProp true n109_R n109_T (0x55555555,5,[2,1,4,3],false) :=
  mkSlice (w := 0) n109_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s18 : SliceProp true n109_R n109_T (0x5555555500000000,5,[2,3,1,4],false) :=
  mkSlice (w := 32) n109_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s19 : SliceProp true n109_R n109_T (0xaaaaaaaa00000000,5,[1,3,4,2],false) :=
  mkSlice (w := 33) n109_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s20 : SliceProp true n109_R n109_T (0xc0c0c0c0c0c0c0c,5,[0,5,4,3],false) :=
  mkSlice (w := 2) n109_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s21 : SliceProp true n109_R n109_T (0xcc00cc,4,[0,4,2],false) :=
  mkSlice (w := 2) n109_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s22 : SliceProp true n109_R n109_T (0xcc00cc00cc00cc00,4,[5,0,2,4],false) :=
  mkSlice (w := 10) n109_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s23 : SliceProp true n109_R n109_T (0xcccc0000cccc,6,[5,3,0,2],false) :=
  mkSlice (w := 2) n109_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s24 : SliceProp true n109_R n109_T (0x3333000033330000,5,[5,3,2,0],false) :=
  mkSlice (w := 16) n109_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s25 : SliceProp true n109_R n109_T (0xcccccccc,7,[0,4,3,2],false) :=
  mkSlice (w := 2) n109_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s26 : SliceProp true n109_R n109_T (0x333300000000,3,[3,2,0],false) :=
  mkSlice (w := 32) n109_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s27 : SliceProp true n109_R n109_T (0xf000f000f000f00,4,[5,0,1,4],false) :=
  mkSlice (w := 8) n109_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s28 : SliceProp true n109_R n109_T (0x505000005050000,4,[5,1,3],false) :=
  mkSlice (w := 16) n109_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s29 : SliceProp true n109_R n109_T (0xf0f0f0f,4,[1,0,4,3],false) :=
  mkSlice (w := 0) n109_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s30 : SliceProp true n109_R n109_T (0xf0f0f0f00000000,6,[0,3,1,4],false) :=
  mkSlice (w := 32) n109_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s31 : SliceProp true n109_R n109_T (0xff,4,[1,2,0],false) :=
  mkSlice (w := 0) n109_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s32 : SliceProp true n109_R n109_T (0xff000000ff00,4,[5,1,0,2],false) :=
  mkSlice (w := 8) n109_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s33 : SliceProp true n109_R n109_T (0xff0000,4,[1,0,2],false) :=
  mkSlice (w := 16) n109_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s34 : SliceProp true n109_R n109_T (0xff00ff00000000,6,[1,4,0,2],false) :=
  mkSlice (w := 32) n109_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s35 : SliceProp true n109_R n109_T (0xffff,5,[1,0,3,2],false) :=
  mkSlice (w := 0) n109_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s36 : SliceProp true n109_R n109_T (0xffff0000,5,[1,0,2,3],false) :=
  mkSlice (w := 16) n109_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s37 : SliceProp true n109_R n109_T (0xffff00000000,5,[3,1,2,0],false) :=
  mkSlice (w := 32) n109_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_s38 : SliceProp true n109_R n109_T (0xffff000000000000,6,[3,0,1,2],false) :=
  mkSlice (w := 48) n109_B n54_B n54_L (by decide +kernel)
def n109_Z : List SliceD := [(0x5555555555555555,7,[5,2,3,1,4],false),(0xaaaaaaaaaaaaaaaa,6,[5,1,3,4,2],false),(0x333300003333,5,[5,3,2,0],false),(0xf0f0f0f0f0f0f0f,7,[5,0,1,4,3],false),(0xff00ff,6,[1,4,0,2],false),(0xff00ff00ff00ff00,6,[5,0,2,1,4],false),(0xffff0000ffff,7,[5,1,3,0,2],false),(0x9999999999999999,8,[5,4,3,2,0],false),(0x111100001111,3,[5,2,3],false),(0x4444444444444444,6,[5,2,3,4],false),(0xa5a5a5a5a5a5a5a5,6,[5,1,4,3,0],false),(0x505050505050505,5,[5,1,4,3],false),(0xa0a0a0a0a0a0a0a,5,[5,1,3,4],false),(0x550055,4,[2,1,4],false),(0xaa00aa00aa00aa00,4,[5,1,4,2],false),(0x5555000055550000,6,[5,2,3,1],false),(0xaaaa0000aaaa0000,5,[5,1,3,2],false),(0x55555555,5,[2,1,4,3],false),(0x5555555500000000,5,[2,3,1,4],false),(0xaaaaaaaa00000000,5,[1,3,4,2],false),(0xc0c0c0c0c0c0c0c,5,[0,5,4,3],false),(0xcc00cc,4,[0,4,2],false),(0xcc00cc00cc00cc00,4,[5,0,2,4],false),(0xcccc0000cccc,6,[5,3,0,2],false),(0x3333000033330000,5,[5,3,2,0],false),(0xcccccccc,7,[0,4,3,2],false),(0x333300000000,3,[3,2,0],false),(0xf000f000f000f00,4,[5,0,1,4],false),(0x505000005050000,4,[5,1,3],false),(0xf0f0f0f,4,[1,0,4,3],false),(0xf0f0f0f00000000,6,[0,3,1,4],false),(0xff,4,[1,2,0],false),(0xff000000ff00,4,[5,1,0,2],false),(0xff0000,4,[1,0,2],false),(0xff00ff00000000,6,[1,4,0,2],false),(0xffff,5,[1,0,3,2],false),(0xffff0000,5,[1,0,2,3],false),(0xffff00000000,5,[3,1,2,0],false),(0xffff000000000000,6,[3,0,1,2],false)]
theorem n109_Z_ok : ∀ s ∈ n109_Z, SliceProp true n109_R n109_T s := by
  simp only [n109_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n109_s0
  · exact n109_s1
  · exact n109_s2
  · exact n109_s3
  · exact n109_s4
  · exact n109_s5
  · exact n109_s6
  · exact n109_s7
  · exact n109_s8
  · exact n109_s9
  · exact n109_s10
  · exact n109_s11
  · exact n109_s12
  · exact n109_s13
  · exact n109_s14
  · exact n109_s15
  · exact n109_s16
  · exact n109_s17
  · exact n109_s18
  · exact n109_s19
  · exact n109_s20
  · exact n109_s21
  · exact n109_s22
  · exact n109_s23
  · exact n109_s24
  · exact n109_s25
  · exact n109_s26
  · exact n109_s27
  · exact n109_s28
  · exact n109_s29
  · exact n109_s30
  · exact n109_s31
  · exact n109_s32
  · exact n109_s33
  · exact n109_s34
  · exact n109_s35
  · exact n109_s36
  · exact n109_s37
  · exact n109_s38
def n109_C : List (Nat × List (Nat × Nat × Nat)) := [(22,[]),(14,[]),(8,[]),(29,[]),(35,[]),(16,[]),(11,[]),(17,[]),(26,[]),(18,[]),(1,[]),(20,[]),(2,[]),(6,[]),(23,[]),(5,[]),(4,[]),(0,[]),(7,[]),(3,[]),(4,[(1,2,3)]),(9,[]),(25,[(1,0,3)]),(19,[]),(12,[]),(34,[]),(15,[]),(25,[]),(13,[]),(32,[]),(25,[(1,2,3)]),(33,[]),(27,[]),(30,[]),(37,[]),(6,[(3,0,2)]),(3,[(3,0,4)]),(21,[]),(38,[]),(28,[]),(11,[(0,1,2)]),(12,[(0,1,3)]),(6,[(0,1,3),(1,4,5)]),(10,[(0,1,2)]),(25,[(1,0,1),(1,0,3)]),(11,[(3,0,3),(0,1,2)]),(25,[(1,0,1),(1,3,4)]),(38,[(1,2,3)]),(17,[(0,1,2)]),(18,[(0,2,3)]),(13,[(0,1,2)]),(11,[(0,1,2),(1,0,4)]),(11,[(0,1,2),(2,0,4)]),(11,[(0,1,2),(3,0,3)]),(28,[(3,0,2),(1,1,3)]),(11,[(0,1,2),(0,0,3)]),(24,[]),(11,[(3,0,3)]),(11,[(0,0,3)]),(9,[(3,0,2)]),(28,[(3,0,2)]),(16,[(3,0,2)]),(23,[(1,0,2)]),(10,[]),(1,[(0,1,3)]),(6,[(3,3,4),(0,1,3)]),(19,[(0,0,2)]),(2,[(2,2,3)]),(6,[(0,1,3),(3,3,4)]),(25,[(3,0,3),(1,1,4)]),(30,[(0,0,2),(0,2,3)]),(1,[(2,1,3)]),(33,[(3,1,2)]),(25,[(3,0,3),(1,0,1)]),(25,[(3,0,3)]),(30,[(0,0,2)]),(6,[(0,1,3)]),(0,[(0,3,4)]),(38,[(1,2,3),(1,0,3)]),(4,[(1,1,2),(0,0,4)]),(25,[(1,0,1),(1,1,3)]),(38,[(1,0,3)]),(25,[(1,0,1)]),(6,[(3,1,3)]),(31,[(0,0,2)]),(25,[(1,1,3),(3,0,4)]),(18,[(0,2,3),(1,0,1)]),(4,[(0,0,2),(0,0,1)]),(25,[(1,1,3),(3,2,4)]),(25,[(1,1,3)]),(17,[(0,1,2),(1,3,4)]),(35,[(0,0,1)]),(34,[(0,0,2),(0,0,1)]),(18,[(1,0,1),(0,2,3)]),(9,[(1,1,2)]),(4,[(0,0,2)]),(18,[(1,0,1)]),(9,[(3,0,2),(1,1,2)]),(24,[(3,0,1)]),(15,[(3,0,2)]),(6,[(2,1,4)]),(1,[(2,1,4)]),(16,[(2,1,3)]),(12,[(0,0,2)]),(12,[(3,0,2)]),(19,[(1,1,3)]),(4,[(2,0,2)]),(6,[(2,2,4)]),(1,[(2,2,4)]),(19,[(2,1,3)]),(18,[(3,0,1)]),(6,[(3,0,2),(2,2,4)]),(20,[(3,1,3)]),(7,[(0,0,2)]),(20,[(0,1,3)]),(2,[(0,0,1)]),(9,[(0,0,2)]),(24,[(0,0,1)]),(28,[(0,0,2)]),(31,[]),(36,[]),(16,[(0,0,2)]),(23,[(0,0,1)]),(17,[(1,0,3)]),(15,[(1,1,2)]),(4,[(0,2,3)]),(3,[(0,0,4)]),(15,[(0,0,2)]),(6,[(1,3,4)]),(30,[(0,2,3)]),(4,[(0,0,1)]),(16,[(3,0,2),(1,1,4)]),(4,[(0,0,1),(1,2,4)]),(21,[(1,0,1)]),(20,[(1,0,2)]),(11,[(2,1,2)]),(25,[(1,0,3),(3,1,4)]),(20,[(1,1,2)]),(16,[(1,0,1)]),(23,[(1,2,3)]),(9,[(3,0,2),(1,3,4)]),(19,[(2,0,2)]),(4,[(2,0,1)]),(34,[(2,0,1)]),(18,[(2,2,3)]),(4,[(2,2,3)]),(17,[(2,0,3)]),(15,[(3,0,2),(1,1,2)]),(9,[(1,1,2),(3,0,4)]),(9,[(2,1,2)]),(18,[(2,0,1)]),(6,[(1,1,4)]),(30,[(2,2,3)]),(17,[(2,1,2)]),(4,[(3,2,3)]),(24,[(2,2,3)]),(6,[(3,3,4)]),(4,[(3,2,3),(1,1,2)]),(7,[(1,3,4)]),(1,[(1,0,1)]),(36,[(3,1,2)]),(16,[(2,0,1)]),(1,[(2,0,1)]),(12,[(2,0,1)]),(19,[(0,1,2)]),(12,[(0,2,3)]),(7,[(0,0,2),(1,3,4)]),(11,[(0,0,3),(0,1,2)]),(20,[(2,0,2)]),(10,[(0,0,3)]),(21,[(2,0,1)]),(30,[(2,0,3)]),(23,[(3,2,3)]),(4,[(2,0,3)]),(35,[(2,0,3)]),(4,[(2,0,3),(0,0,1)]),(20,[(1,1,2),(0,3,4)]),(25,[(1,0,2)]),(1,[(1,1,4)]),(23,[(1,1,2)]),(34,[(0,0,1)]),(16,[(1,0,1),(0,2,4)]),(35,[(1,1,2)]),(16,[(1,2,3)]),(37,[(1,0,2)]),(16,[(2,2,3)]),(12,[(2,1,3)]),(37,[(2,0,2)]),(13,[(2,1,2)]),(9,[(3,1,2)]),(1,[(2,3,4)]),(4,[(1,1,2)]),(4,[(2,1,2)]),(23,[(3,0,1)]),(6,[(2,2,3),(1,4,5)]),(31,[(2,0,1)]),(34,[(2,0,3),(0,0,1)]),(34,[(2,0,3)]),(34,[(0,0,1),(2,0,3)]),(4,[(0,0,1),(2,0,3)]),(6,[(2,2,3),(2,4,5)]),(6,[(2,2,3)]),(4,[(0,0,3)]),(23,[(1,1,3)]),(23,[(3,0,1),(1,1,3)]),(4,[(0,1,2)]),(25,[(1,1,3),(1,0,1)]),(25,[(1,0,1),(3,3,4)]),(15,[(1,2,3)]),(15,[(2,0,3)]),(36,[(1,2,3)]),(12,[(2,2,3)]),(15,[(0,0,2),(1,3,4)]),(19,[(2,2,3)]),(23,[(2,2,3)]),(38,[(1,0,3),(3,1,4)]),(4,[(3,1,2)]),(34,[(0,0,3)]),(6,[(3,0,2),(1,1,4)]),(25,[(3,1,3)]),(25,[(1,0,1),(0,3,4)]),(16,[(1,1,3)]),(30,[(0,2,3),(1,0,4)]),(30,[(0,2,3),(2,0,4)]),(25,[(2,0,1)]),(35,[(1,0,3)]),(30,[(0,1,2)]),(4,[(1,0,2)]),(4,[(1,0,3)]),(34,[(1,0,3)]),(36,[(1,0,1)]),(1,[(1,3,4)]),(19,[(1,2,3)]),(38,[(1,1,2)]),(19,[(2,1,2)]),(4,[(0,0,1),(2,2,4)]),(6,[(0,2,4)]),(9,[(1,2,3)]),(15,[(3,0,2),(1,3,4)]),(9,[(1,1,3)]),(33,[(1,0,1)]),(38,[(1,1,2),(1,2,3)]),(35,[(0,2,3)]),(6,[(1,1,4),(0,3,5)]),(25,[(1,0,1),(2,3,4)]),(23,[(3,1,2)]),(38,[(1,0,3),(1,2,3)]),(35,[(3,2,3)]),(25,[(3,1,3),(1,0,4)]),(9,[(1,2,3),(1,1,2)]),(9,[(1,0,3)]),(9,[(1,1,2),(1,0,3)]),(25,[(1,2,3),(3,0,4)]),(25,[(3,2,3)]),(9,[(1,1,2),(3,0,2)]),(25,[(3,2,3),(1,0,4)]),(6,[(2,2,4),(3,0,2)]),(18,[(2,2,3),(1,0,1)]),(23,[(1,1,3),(3,0,4)]),(4,[(3,0,3)]),(4,[(1,1,3)]),(30,[(0,1,3)]),(30,[(1,0,3)]),(4,[(3,1,3)]),(34,[(3,1,3)]),(34,[(1,1,3)]),(4,[(2,1,3),(1,2,4)]),(4,[(2,1,3),(2,2,4)]),(36,[(0,1,2)]),(4,[(2,1,3)]),(34,[(2,1,3)])]
def n109_t : Tabs := (n109_C.map (mkCut true n109_Z),[],[[]],[3,4,6,11,18,19,20,35,36,38,40,41,42,43,44,46,50,51,52,56,57,60],[0,1,2,5,7,8,9,10,12,13,14,15,16,17,21,22,23,24,25,26,27,28,29,30,31,32,33,34,37,39,45,47,48,49,53,54,55,58,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_tp : TabsP true n109_R n109_T n109_t :=
  mkTabsP (cutsGood n109_Z_ok (by decide +kernel)) (by decide +kernel)
def n109_PM : List Nat := [8,16,64,0x800,0x40000,0x80000,0x100000,0x800000000,0x1000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x400000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x100000000000000,0x200000000000000,0x1000000000000000]
def n109_QM : List Nat := [1,2,4,32,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x2000000000,0x8000000000,0x200000000000,0x800000000000,0x1000000000000,0x2000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n109_C16 := toC16 n109_t.cuts
def n109_K16 := toC16 (n109_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_cfg : DagCfg true n109_R n109_T n109_E n109_t 271 271 4398046511103 22 42 4398046511104 0x40000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001000000000040000000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n109_PM n109_QM n109_C16 n109_K16 := mkDagCfg n109_B n109_tp (by decide +kernel)
def n109_d3_0 : List (List Nat) := [[w122,w137,w174,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l3_0 : LevelN true n109_T 3 n109_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n109_cfg (LevelN_nil true n109_T 2) rfl rfl (by decide +kernel)
def n109_d3 : List (List Nat) := n109_d3_0
theorem n109_l3 : LevelN true n109_T 3 n109_d3 := n109_l3_0
def n109_x3 := toC16 n109_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len3 : 1 = n109_d3.length := by decide +kernel
def n109_d4_0 : List (List Nat) := [[w122,w131,w152,w183,w185],[w4,w82,w144,w174,w220],[w82,w97,w119,w174,w220],[w139,w144,w174,w183,w185],[w4,w139,w144,w174,w185],[w28,w37,w144,w174,w183],[w122,w136,w174,w183,w185],[w4,w122,w136,w174,w185],[w4,w122,w144,w174,w220],[w4,w11,w144,w174,w220],[w126,w144,w174,w185,w209],[w122,w136,w162,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l4_0 : LevelN true n109_T 4 n109_d4_0 :=
  levelStep_fast (nl := 1) (nx := n109_x3) (hintWords 512 7 [0x2b43cac2d]) n109_cfg n109_l3 n109_len3 rfl (by decide +kernel)
def n109_d4_1 : List (List Nat) := [[w59,w122,w136,w220,w232],[w64,w122,w136,w185,w232],[w4,w118,w122,w136,w220],[w118,w122,w137,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l4_1 : LevelN true n109_T 4 n109_d4_1 :=
  levelStep_fast (nl := 1) (nx := n109_x3) (hintWords 512 7 [0x21e56]) n109_cfg n109_l3 n109_len3 rfl (by decide +kernel)
def n109_d4 : List (List Nat) := (n109_d4_0 ++ n109_d4_1)
theorem n109_l4 : LevelN true n109_T 4 n109_d4 := (LevelN_append n109_l4_0 n109_l4_1)
def n109_x4 := toC16 n109_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len4 : 16 = n109_d4.length := by decide +kernel
def n109_d5_0 : List (List Nat) := [[w4,w118,w144,w152,w164,w185],[w97,w118,w119,w152,w164,w185],[w122,w131,w152,w185,w232],[w118,w131,w132,w152,w185,w232],[w97,w122,w174,w185,w220,w232],[w64,w97,w122,w152,w185,w232],[w82,w144,w174,w185,w220,w232],[w4,w82,w144,w152,w174,w185],[w4,w82,w118,w144,w152,w220],[w4,w82,w97,w118,w174,w220],[w82,w97,w119,w152,w174,w185],[w4,w75,w82,w118,w152,w220]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l5_0 : LevelN true n109_T 5 n109_d5_0 :=
  levelStep_fast (nl := 16) (nx := n109_x4) (hintWords 512 7 [0x43c86421b0c4622d,0x85002270085042,0x13a222d884405b10,0x5b112d0205b10]) n109_cfg n109_l4 n109_len4 rfl (by decide +kernel)
def n109_d5_1 : List (List Nat) := [[w82,w118,w135,w152,w185,w232],[w82,w97,w118,w119,w152,w220],[w75,w83,w126,w152,w220,w225],[w57,w126,w144,w152,w183,w185],[w57,w97,w119,w126,w152,w185],[w35,w97,w117,w126,w219,w225],[w35,w97,w118,w126,w219,w220],[w126,w131,w152,w183,w185,w229],[w68,w122,w152,w185,w206,w225],[w126,w131,w144,w152,w183,w185],[w37,w97,w118,w152,w184,w203],[w48,w64,w97,w126,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l5_1 : LevelN true n109_T 5 n109_d5_1 :=
  levelStep_fast (nl := 16) (nx := n109_x4) (hintWords 512 7 [0x2011112b158ac40,0xb04243c930f]) n109_cfg n109_l4 n109_len4 rfl (by decide +kernel)
def n109_d5_2 : List (List Nat) := [[w4,w37,w97,w144,w174,w185],[w139,w144,w174,w185,w232],[w59,w139,w144,w152,w185,w232],[w4,w118,w139,w144,w152,w185],[w37,w144,w174,w185,w220,w232],[w37,w144,w174,w185,w223,w232],[w28,w37,w144,w174,w185,w232],[w4,w37,w144,w174,w185],[w37,w144,w152,w162,w185,w232],[w37,w59,w144,w152,w220,w232],[w37,w64,w144,w152,w185,w232],[w37,w53,w119,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l5_2 : LevelN true n109_T 5 n109_d5_2 :=
  levelStep_fast (nl := 16) (nx := n109_x4) (hintWords 512 7 [0x378051389c480402,0x4515c08042b810ae,0x20b408898215c08,0xc36f82010da]) n109_cfg n109_l4 n109_len4 rfl (by decide +kernel)
def n109_d5_3 : List (List Nat) := [[w37,w64,w97,w174,w185,w232],[w37,w97,w119,w174,w185],[w35,w97,w119,w126,w220,w225],[w4,w97,w126,w144,w174,w220],[w40,w64,w97,w126,w185,w232],[w4,w40,w97,w118,w126,w220],[w122,w136,w174,w185,w232],[w122,w141,w152,w174,w185,w232],[w122,w144,w174,w185,w220,w232],[w4,w122,w144,w152,w174,w185],[w11,w144,w174,w185,w220,w232],[w126,w144,w174,w210,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l5_3 : LevelN true n109_T 5 n109_d5_3 :=
  levelStep_fast (nl := 16) (nx := n109_x4) (hintWords 512 7 [0x8ba4e2b3322036,0x80444010080402,0xa004288b4540402,0x222e02010c80402,0xa404028c45c6316,0x743a02]) n109_cfg n109_l4 n109_len4 rfl (by decide +kernel)
def n109_d5_4 : List (List Nat) := [[w126,w136,w144,w174,w183,w185],[w40,w126,w144,w174,w183,w185],[w4,w40,w126,w144,w174,w185],[w126,w144,w152,w171,w185,w232],[w4,w126,w144,w174,w220],[w28,w126,w144,w152,w174,w183],[w122,w144,w152,w162,w185,w232],[w126,w136,w144,w162,w185,w232],[w40,w126,w144,w162,w185,w232],[w59,w144,w152,w175,w185,w232],[w59,w122,w136,w152,w185,w232],[w50,w59,w122,w152,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l5_4 : LevelN true n109_T 5 n109_d5_4 :=
  levelStep_fast (nl := 16) (nx := n109_x4) (hintWords 512 7 [0x810730ec662a73,0x46198cc8b8757002,0x46a28f20e874ba61,0x46de71a79a123402]) n109_cfg n109_l4 n109_len4 rfl (by decide +kernel)
def n109_d5_5 : List (List Nat) := [[w59,w122,w144,w152,w220,w232],[w59,w126,w136,w144,w220,w232],[w40,w59,w126,w144,w220,w232],[w59,w126,w144,w152,w157,w232],[w4,w118,w144,w152,w175,w185],[w118,w122,w136,w185,w220,w232],[w4,w118,w122,w136,w152,w185],[w64,w122,w144,w152,w185,w232],[w4,w118,w122,w144,w152,w220],[w64,w126,w136,w144,w185,w232],[w40,w64,w126,w144,w185,w232],[w4,w40,w118,w126,w144,w220]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l5_5 : LevelN true n109_T 5 n109_d5_5 :=
  levelStep_fast (nl := 16) (nx := n109_x4) (hintWords 512 7 [0xc862028da10051b,0xc62c318f476391b,0x4723b1716c70051d,86]) n109_cfg n109_l4 n109_len4 rfl (by decide +kernel)
def n109_d5_6 : List (List Nat) := [[w53,w119,w126,w152,w220],[w97,w119,w126,w174,w220],[w4,w85,w97,w118,w152,w220],[w53,w97,w119,w126,w152,w220],[w35,w97,w118,w119,w126,w220],[w18,w97,w118,w152,w219,w220],[w86,w97,w126,w152,w220,w225],[w18,w97,w117,w152,w219,w225],[w19,w97,w126,w152,w219,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l5_6 : LevelN true n109_T 5 n109_d5_6 :=
  levelStep_fast (nl := 16) (nx := n109_x4) (hintWords 512 7 [0x1bdbecc2b158ac56,0x743a562b332221d,0x158ac560e875eccc,0x746c562b158ac56]) n109_cfg n109_l4 n109_len4 rfl (by decide +kernel)
def n109_d5 : List (List Nat) := ((n109_d5_0 ++ (n109_d5_1 ++ n109_d5_2)) ++ ((n109_d5_3 ++ n109_d5_4) ++ (n109_d5_5 ++ n109_d5_6)))
theorem n109_l5 : LevelN true n109_T 5 n109_d5 := (LevelN_append (LevelN_append n109_l5_0 (LevelN_append n109_l5_1 n109_l5_2)) (LevelN_append (LevelN_append n109_l5_3 n109_l5_4) (LevelN_append n109_l5_5 n109_l5_6)))
def n109_x5 := toC16 n109_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len5 : 81 = n109_d5.length := by decide +kernel
def n109_d6_0 : List (List Nat) := [[w118,w144,w152,w164,w185,w232],[w97,w118,w152,w175,w185,w232],[w97,w118,w152,w164,w185,w205,w232],[w97,w118,w152,w164,w185,w240],[w4,w97,w118,w152,w164,w185],[w82,w118,w131,w152,w185,w232],[w68,w118,w122,w152,w185,w232],[w68,w82,w118,w152,w185,w205,w232],[w97,w122,w152,w174,w185,w232],[w97,w118,w122,w152,w185,w220,w232],[w82,w144,w152,w174,w185,w232],[w82,w118,w144,w152,w185,w220,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_0 : LevelN true n109_T 6 n109_d6_0 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0xa85029140a05028,0xa0042b010a0042a,0x43c5802010ac0428,0xa05002140a05029,0x8542a140a05200,0xa86230000bc5c02,0xcc0433010cc0433,0xc06833150cc0431,0x4406a31188c80402,0xb45a2d878dc6031,0xb40031168b45a2d,0xa05a2d040205a2f,0xa22428200a22241,0x1008028140ac5040,0x1140428221105028,0x1008040889108046,0x11c5002011008043,0xa08242241045028,0xc460422490c8428,0x85002140a05029,0x301802010080429,0x1409e4f1444c0402,0x13e2640010c8502f,0xa45008181462802,0x85028140a45028,0x85028010a00428,0x458a0288a8080428,0x206117200085115]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_1 : List (List Nat) := [[w4,w82,w118,w144,w152,w185],[w97,w118,w152,w174,w175,w185,w232],[w70,w82,w118,w152,w174,w185,w232],[w70,w82,w118,w152,w185,w232],[w82,w97,w118,w174,w185,w220,w232],[w82,w97,w118,w152,w185,w223,w232],[w28,w82,w97,w118,w152,w185,w232],[w4,w82,w97,w118,w152,w174,w185],[w82,w97,w118,w152,w205,w220,w232],[w82,w97,w118,w152,w185,w220,w240],[w75,w82,w118,w152,w185,w220,w232],[w75,w82,w118,w152,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_1 : LevelN true n109_T 6 n109_d6_1 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0x201008040201008,0x221e42040201030,0x45c5a2d044585a08,0x85028148a05254,0x1005029148085002,0xa08002201005028,0x1548242140a05028,0xa3002144562642,0xc01002148206040,0xb62c08178be3258,0x8ac56010ca3042,0x46804280416cac42,0x100811b000008432,0xa05028200088040,0x8432191085028]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_2 : List (List Nat) := [[w64,w82,w97,w118,w152,w185,w232],[w4,w82,w97,w118,w152,w220],[w7,w82,w97,w118,w152,w185,w220],[w82,w97,w118,w119,w152,w185],[w4,w81,w97,w126,w152,w220,w225],[w7,w81,w97,w126,w152,w185,w225],[w1,w81,w97,w126,w152,w185,w225],[w4,w75,w82,w126,w152,w220,w225],[w83,w97,w126,w152,w220,w225],[w84,w97,w126,w152,w185,w220,w225],[w37,w97,w118,w170,w174,w185,w232],[w37,w42,w97,w118,w170,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_2 : LevelN true n109_T 6 n109_d6_2 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0xd46b14040c08002,0x6e562ec706a56,0xb62e2d168b4a200,0x4685a2d169585a2d,0x1586e352b8b45b18,0x20100818820842d,0x201110040206208,0xc4100818820b408,0x15c10088c8201046,0x2006392a4706008,0xc731a1cc740603,0xe478618e8e47239,0xa02e3901820725f,0x80428010a00429,0x81]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_3 : List (List Nat) := [[w4,w97,w113,w118,w152,w185],[w97,w119,w126,w152,w170,w185,w225],[w57,w126,w144,w152,w185,w232],[w59,w126,w144,w152,w170,w185,w232],[w4,w57,w97,w118,w126,w152,w185],[w97,w118,w126,w152,w170,w184,w185],[w97,w118,w119,w126,w152,w170,w185],[w4,w35,w75,w126,w220,w225],[w35,w97,w126,w219,w220,w225],[w126,w131,w152,w185,w229,w232],[w65,w68,w122,w152,w185,w225],[w68,w122,w152,w181,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_3 : LevelN true n109_T 6 n109_d6_3 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0x206e08040201008,0x20102d168201000,0x20c4a08168b4102d,0x80440010a0c408,0x1008084140085002,0xa0851e010085028,0x1cc8400040223e85,0x47c1083460750425,0x1a00260009804a08,0x40661308040201,0x48002010080c0201,0x4ec01491da4201,0x80440204448086,0x2813e17214880402,0x804a221a814248,0x10d46a31a10d44a2,0x402020080486a1,0x29486a4218048641,0x1008040aa5]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_4 : List (List Nat) := [[w68,w122,w152,w183,w185,w225],[w126,w131,w144,w152,w185,w232],[w118,w126,w131,w152,w179,w185,w232],[w59,w68,w126,w144,w152,w185,w232],[w37,w97,w118,w174,w185,w203,w232],[w37,w61,w97,w118,w152,w185,w232],[w37,w97,w118,w152,w185,w203,w240],[w4,w37,w97,w118,w152,w185,w203],[w97,w118,w152,w173,w185,w232],[w61,w126,w144,w152,w185,w232],[w43,w97,w118,w126,w152,w185,w240],[w97,w118,w126,w152,w184,w203]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_4 : LevelN true n109_T 6 n109_d6_4 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0x48c02013380402a6,0x42e6733a9c92a0,0x2180a02200080201,0x85229201022240,0x80484420085202,0x2103a02218a08524,0x2b85248420741885,0xa410ae010a40408,0x20e808574951202,0x402010305270,0x30180c000000028,0x1000405000000002,0x83a29148080402,0x8522920100841d,0x22404420e8a45202,0x2d48442188c43a42,0x2d96d251287484b5,0x6231212c08442]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_5 : List (List Nat) := [[w37,w97,w118,w163,w185,w232],[w34,w97,w118,w163,w185,w232],[w97,w126,w174,w185,w220,w229,w232],[w64,w97,w126,w152,w185,w229,w232],[w48,w97,w118,w126,w185,w220,w232],[w63,w97,w126,w152,w185,w225,w232],[w97,w122,w152,w175,w183,w185,w225],[w44,w97,w122,w152,w185,w225,w232],[w63,w97,w122,w152,w185,w225,w232],[w47,w97,w122,w152,w183,w185],[w97,w122,w152,w185,w216,w232],[w97,w122,w152,w185,w206,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_5 : LevelN true n109_T 6 n109_d6_5 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0xa45200028a45028,0x2bd882961b0c5229,0x940a29140a15eaf,0xa586c314b1d8c29,0x2c051357abd5ec4,0x1024d1400008044e,0x200600009464c40,0x16c024f170046067,0x80205010080237,0x19c6e08180080a01,0x19cf2a72d8c06e5b,0x1ccce673999c9e5b,0x294040c528201078,0x2940427012940432,0x300402060314a0c,0x3494a020113d4a0c,0x350e6732793da6a5,0xc0604f398c06123,0x1ccf07818148f073,0x60733c1cc1017]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_6 : List (List Nat) := [[w4,w37,w144,w152,w185,w225],[w37,w64,w97,w152,w185,w225,w232],[w37,w97,w119,w152,w185,w225],[w37,w97,w144,w174,w185,w232],[w37,w59,w97,w144,w152,w185,w232],[w4,w37,w97,w118,w144,w152,w185],[w118,w139,w144,w152,w185,w232],[w37,w144,w152,w174,w185,w232],[w37,w144,w174,w185,w232],[w37,w59,w144,w152,w185,w232],[w37,w118,w144,w152,w185,w220,w232],[w4,w37,w118,w144,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_6 : LevelN true n109_T 6 n109_d6_6 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0x20d008338201008,0x1a0d068040201068,0xc41002310201068,0x7c100804021b408,0x204100804020c408,0x8046204020c4c3,0x80402010080402,0xa40429010a40402,0x85202040085202,0x2004021949ca028,0x805271d8b41031,0x4a05002010080402,0x80402948080402,0x4a9b802140085002,0x8520214a185029,0x80429010a404dd,0xa58629958a40402,0x378a08542ab81008,0xa5002010081802,0x2180486010a40486,0x85202040081002,0x200429010a40429,0x2b9872d9630c5202,0x201050572b81008,0x32520c010095d2e,0x2165e02010080497,0x4c0040242a140402,0x4c4053095a150a85,0x201008040215cde,0x201008040215c08,0x378103b04368112a,0x30dbc8504020112e]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_7 : List (List Nat) := [[w37,w53,w118,w152,w185,w220,w232],[w4,w37,w53,w118,w152,w185],[w37,w97,w118,w174,w185,w220,w232],[w37,w97,w118,w152,w185,w223,w232],[w28,w37,w97,w118,w152,w185,w232],[w37,w97,w118,w174,w179,w185,w232],[w37,w70,w97,w118,w174,w185,w232],[w37,w97,w118,w174,w185,w223,w232],[w28,w37,w97,w118,w174,w185,w232],[w4,w37,w97,w118,w174,w185],[w37,w97,w118,w152,w205,w220,w232],[w37,w97,w118,w152,w162,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_7 : LevelN true n109_T 6 n109_d6_7 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0x226408040215cdf,0xb410ae040201008,0x20103b6d0201008,0x4cc052b05b0dbe08,0xa010ae042b90202,0xa00458570200402,0x4ce5829140085029,0x20b12d5702010ae,0x201008040226808,0x224e080002010ae,0x204047004020112e,0x215d2f]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_8 : List (List Nat) := [[w37,w59,w97,w118,w152,w220,w232],[w37,w97,w118,w152,w184,w185],[w37,w64,w97,w118,w152,w185,w232],[w37,w97,w118,w119,w152,w185],[w4,w126,w144,w152,w220,w225],[w126,w144,w152,w154,w185,w232],[w4,w53,w126,w152,w220,w225],[w4,w97,w126,w174,w220,w225],[w64,w97,w126,w152,w185,w230,w232],[w97,w119,w126,w152,w220,w225],[w97,w126,w144,w174,w185,w220,w232],[w4,w97,w126,w144,w152,w174,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_8 : LevelN true n109_T 6 n109_d6_8 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0x1cd5cae188c66081,0x2b95cb0582b95ce1,0x2b95cae572b95f25,0x2b80408042c160ae,0x201031044ce6208,0x2010da0407c1008,0x2041008044c8108c,0x2010af040201134,0x4026961a055c08,0x402cc0e9a0d001,0x4d068009a00201,0x804d369b4da601,0x34c0ad301009a6d3,0xe8c01d0e809a61d,0x7472391c8e4c060,0x75701d5c074723c,0x75981d0e9387239,0xd8001d0e9c03a1d,0xc3a510ecd50236,0x3303a1d40b31701d,0x743a810e9bca21d,0x44c52291932e2a1d,0xc583169b008040b,0x9b0c64e2f]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_9 : List (List Nat) := [[w97,w126,w144,w152,w162,w185,w232],[w59,w97,w126,w144,w152,w220,w232],[w40,w97,w118,w126,w185,w220,w232],[w4,w40,w97,w118,w126,w152,w185],[w97,w118,w126,w152,w157,w185,w232],[w64,w97,w126,w144,w152,w185,w232],[w4,w97,w118,w126,w144,w152,w220],[w122,w144,w152,w174,w185,w232],[w11,w144,w152,w174,w185,w232],[w126,w136,w144,w174,w185,w232],[w40,w126,w144,w174,w185,w232],[w126,w141,w144,w152,w174,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_9 : LevelN true n109_T 6 n109_d6_9 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0xc86485278086485,0x2011389b900804f,0x45196000100a7000,0x4d8c2616645cc337,0x850289c1c00051,0x85202060a40429,0xa7228010301828,0x8500226ce80428,0x4f0a0f0780a67602,0xa574974bb75ba28,0x4f40402010080402,0x80402013c59c27,0xa404029c808040c,0x74049c010080402,0x37a7e0201008053e,0x80402010300402,0xa40402010a45202,0x3745341a00a40402,0x880402010a4053a,0x10a40404]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_10 : List (List Nat) := [[w24,w126,w144,w152,w174,w185,w232],[w126,w144,w152,w174,w185,w220,w232],[w126,w144,w174,w185,w220,w232],[w26,w126,w144,w174,w185,w232],[w126,w144,w152,w174,w185,w223,w232],[w28,w126,w144,w152,w174,w185,w232],[w4,w126,w144,w152,w174,w185],[w126,w144,w152,w162,w185,w232],[w59,w122,w144,w152,w185,w232],[w59,w126,w136,w144,w152,w185,w232],[w59,w126,w144,w152,w179,w185,w232],[w40,w59,w126,w144,w152,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_10 : LevelN true n109_T 6 n109_d6_10 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0x80822a13bc0402,0x1ac0884148a656cb,0x4f596cb9d88808de,0x85229191780402,0x74081d0e874ee02,0x743a29148740404,0xa4041d0ed0d701d,0x3b05202010300429,0xa45029148a43a29,0x743a1d0e8a05227,0xa44404359dcd72c,0x4b4082276008520c,0x4f008041108a881d,0x225cde0430410c1,0xc477416f3c410c1,0x1dc3b430eb781008,0xa5e8542d150884,0x74d6020151e8c02,0x743a1d010743a1d,0x3c28a0201008041d,0x520a60c783c00402,0x52a920c06008040c,0x75e0f07852c0402,0x2103b49062168c84,0x214181d145300822,0x90a0c010083a84,0x5368e02]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_11 : List (List Nat) := [[w50,w59,w126,w144,w152,w185,w232],[w24,w59,w126,w144,w152,w232],[w59,w126,w144,w152,w220,w232],[w118,w144,w152,w175,w185,w232],[w118,w122,w136,w152,w185,w232],[w50,w118,w122,w152,w185,w232],[w118,w122,w144,w152,w185,w220,w232],[w4,w118,w122,w144,w152,w185],[w118,w126,w144,w152,w210,w232],[w118,w126,w136,w144,w185,w220,w232],[w40,w118,w126,w144,w185,w220,w232],[w4,w40,w118,w126,w144,w152,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_11 : LevelN true n109_T 6 n109_d6_11 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0x529081d06215081d,0x5380402010083a02,0x8041d0e8080402,0x743a1d0e8740485,0x8053042a16961d,0x743a6b0100a9b4c,0xa05029148a0501d,0x85002150aa902a,0x8500279a2c0428,0x804020153c5c02,0xa722801008044d,0x80402015240402,0x804280100804f3,0x80402200080402,0x11081516e0a2a002,0x11c50020110c8111,0xa08242a51045028,0x4ec50427a10c8428,0x54c8002a8548054b,0x20100804020105b,0xc410080416c1008,0xc410f0040227831,0x8a95321544114f,0xa7c29010080402,0x80402010740402,0x552985e0e8740429,0x5569a40193790950,0x504620818822ac40,0x156]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_12 : List (List Nat) := [[w118,w126,w144,w152,w157,w185,w232],[w64,w126,w144,w152,w185,w232],[w4,w118,w126,w144,w152,w220],[w126,w127,w144,w152,w185,w232],[w4,w53,w118,w126,w152,w220],[w53,w119,w126,w152,w185],[w11,w97,w118,w174,w185,w220,w232],[w11,w97,w118,w152,w185,w223,w232],[w11,w28,w97,w118,w152,w185,w232],[w64,w97,w126,w152,w174,w185,w232],[w4,w97,w118,w126,w174,w220],[w97,w119,w126,w152,w174,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_12 : LevelN true n109_T 6 n109_d6_12 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0x804020153804ef,0x743a020e9ac3a02,0x76ab5498b2d9752,0x3303a1d5c0743a1d,0x743b436f074c21d,0x379bccc6654c3a1d,0x74042901074df56,0xa40402148a45029,0xa4521d0e8740402,0x55c3ab80e8745229,0xb43a610eae03a1d,0x743a3c0e958ac2d,0xc444080e9bdbecc,0x206231550c41008,0xc43a31460c51831,0x8810080402010eb,0x2008080e8204408,0x7410aa9902182aa,0x3ac3b570ebadd608,0x20f04e014f41677,0x2e266002c1e01025,0x4d83ab80e876b01d,0x15999180e876861d,0x743a700eb303a56,0xc583190e875eccc,0x3041008040201031,0xbc10c1044d10208,0x76b01d40820101f,0x2090477]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6_13 : List (List Nat) := [[w85,w97,w118,w152,w185,w220,w232],[w4,w75,w97,w118,w126,w152,w220],[w97,w118,w126,w135,w152,w185,w232],[w97,w118,w119,w126,w152,w220],[w97,w118,w126,w152,w219,w220],[w4,w13,w75,w97,w126,w152,w220],[w13,w97,w126,w152,w219,w220],[w4,w85,w97,w126,w152,w220,w225],[w97,w117,w126,w152,w219,w225],[w18,w97,w126,w152,w219,w220,w225],[w97,w126,w152,w213,w219,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l6_13 : LevelN true n109_T 6 n109_d6_13 :=
  levelStep_fast (nl := 81) (nx := n109_x5) (hintWords 512 7 [0x159055900021f959,0x800028d900c31a,0x33239570ed683a1d,0x145981d5c076b681,0x743a1d0ed61021d,0x743a6f40b303a1d,0x3b21390006e1d,0x1d0e8743a1d,0xe400005700072,0x3a6180a3800b8,0x1c800003b1c8ec00,0x1cab239ae8011c00,0x1800072000040320,0x2bc0039000001d,0x1d8ed5caf004c000,0x40ec1daf8740201,0x4026008074ec1d,0x3a76]) n109_cfg n109_l5 n109_len5 rfl (by decide +kernel)
def n109_d6 : List (List Nat) := (((n109_d6_0 ++ (n109_d6_1 ++ n109_d6_2)) ++ ((n109_d6_3 ++ n109_d6_4) ++ (n109_d6_5 ++ n109_d6_6))) ++ ((n109_d6_7 ++ (n109_d6_8 ++ n109_d6_9)) ++ ((n109_d6_10 ++ n109_d6_11) ++ (n109_d6_12 ++ n109_d6_13))))
theorem n109_l6 : LevelN true n109_T 6 n109_d6 := (LevelN_append (LevelN_append (LevelN_append n109_l6_0 (LevelN_append n109_l6_1 n109_l6_2)) (LevelN_append (LevelN_append n109_l6_3 n109_l6_4) (LevelN_append n109_l6_5 n109_l6_6))) (LevelN_append (LevelN_append n109_l6_7 (LevelN_append n109_l6_8 n109_l6_9)) (LevelN_append (LevelN_append n109_l6_10 n109_l6_11) (LevelN_append n109_l6_12 n109_l6_13))))
def n109_x6 := toC16 n109_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len6 : 167 = n109_d6.length := by decide +kernel
def n109_d7_0 : List (List Nat) := [[w97,w118,w152,w164,w185,w232],[w4,w97,w126,w152,w164,w185,w225],[w68,w82,w118,w152,w185,w232],[w97,w118,w122,w152,w185,w232],[w82,w118,w144,w152,w185,w232],[w82,w97,w118,w152,w174,w185,w232],[w82,w97,w118,w152,w185,w205,w232],[w82,w97,w118,w152,w185,w240],[w82,w97,w118,w152,w185,w220,w232],[w4,w82,w97,w118,w152,w185],[w81,w97,w126,w152,w185,w220,w225,w232],[w81,w97,w126,w152,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_0 : LevelN true n109_T 7 n109_d7_0 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0xa050281443c5028,0xa05028140a05028,0xa05028070a05028,0xa05028140a05028,0xa05028140a05028,0xa85028144405028,0xc62431180c85511,0xa05028140a02c30,0xa05028140a05028,0xa05028140a05028,0x246113188c42c30,0xe41009040241239,0xe472391c8e47407,0x40001048e47239,0x200040201039,0x20103c1e44c783b,0x202001008e47239,0x100502814020723d,0xa05028141022828,0xa08028200a08028,0xa05115140a05040,0xa05628140a05040,0xa05028140a05028,0xa05028140a05028,0x1186230191062c41,0xa05028141286031,0xc49430140a05028,0x1300428010c08c31,0xa00402269305002,0x8040c140089802,0x100051520008804d,0x88002040088002,0x1300517260085028,0x13c9802261300428,0x89808011301002,0x3004280600a200c,0x20040c040081802,0x20501f14460500c,0x981008290c06008,0x80a02260080430,0xa1e280114c1802,0x8180206008500c,0xa0040c040081808,0xa098028c9300428,0x1301002260089802,0x88028011301002,0x88002200085040,0x150511a141000408,0x20a430180201028,0x1305028140c23608,0xa00428140a05117,0xa050281400a211c,0xa050288c9305028,0x1000440140a00428,0xa050021400a3d1d,0xa23e02011309828,0x2010302bc864057,0x130980000488b230,0x301802060081911,0x100051619130980c,0x130ae02260088002,0x4805054919309857,0x150a85401008a828,0xc062082a0206030,0x89802010c46202,0xc40512198080431,0x200431010c40433,0x1300402188200431,0x86631010086202,0x86202188088c33,0xcc044c010c40408,0xc06008260089802,0x2010332e0ce4833,0xc46208040c86231,0xa05028144600000,0xa05028010a00428,0xa05032140a0511a,0x88028140085028,0xca46288fc9a4a40,0xa065249380a4002,0xa050571415c5028,0xc065282b0c8ac32,0x206031044a41030,0xc41008188206208,0x4a81008188d41031,0xd41031040206208,0x206231168c06030,0xb41008188204c08,0x206208168c41113,0x20622d8d8c41031,0xb48c2d168b4622d,0xb41122040c45a31,0x4a0642d2b820a808,0x400401030c8ae2d,0x40200960725619,0x180602000040202,0x80401008180606,0x200e030e0080a05,0x1780c0601824112d,0x703827]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_1 : List (List Nat) := [[w75,w82,w126,w152,w185,w220,w225,w232],[w75,w82,w126,w152,w185,w225,w232],[w4,w82,w97,w126,w152,w220,w225],[w7,w82,w97,w126,w152,w185,w220,w225],[w83,w97,w126,w152,w185,w225],[w4,w37,w66,w97,w152,w185,w225],[w4,w66,w97,w126,w152,w220,w225],[w4,w42,w66,w97,w126,w152,w225],[w67,w97,w152,w183,w185,w225],[w97,w126,w152,w183,w198,w225],[w97,w126,w152,w196,w198,w225],[w97,w126,w152,w183,w185,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_1 : LevelN true n109_T 7 n109_d7_1 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x4ba4a01008040406,0x280000000002e1c,0x180c0100808140a,0x1780c06030140201,0xe42e1c028164c05,0xe42039304bc7260,0x7460301807260,0xe472391c8040200,0xe43e39958040239,0xe4720100000021d,0xf0c32e1c8e47260,0x66605f1c8f07928,0x40208080047439,0x2411290b8e4c12c,0x201008040207208,0x201209040e41009,0x201008040200e07,0xe472391c8207209,0xe41208048e41239,0x941039040941008,0xec10081d820be08,0x70be39978707208,0x188c408040e4c408,0x201008040201008,0x20100904020ce08,0x20d0081c8201008,0x201039040201068,0x180d201341a0d068,0x40201349a40201,0x4c268008047201,0x40201008907201,0x402010e8043e01,0x40201309a00200,0x4d061309a0d001,0x1a0d06e369a00e68,0x1a02020341a0da6d,0xe4d06800804d468,0x7cd039341a07239,0x1a0e039340e4de68,0x19c7425129a0d068,0xc06723900c7467,0x1c840203980c0e07,0xce474399c8e873,0xc74670180c743a,0xe8ce3a338e8ce3a,0x8006030180c0667,0x1ce6033a80c4003,0x1cc0e030380c1207,0x400011d080ea20,0xe80203008e80203,0x47401008040201,0xc00720000c023a,0x201000000e00,0xc00743b000e81d,0x8002010180c0603,0x240e070e80cec03,0x74021d0380c0e03,0x40601000047401,0x4023a0080c023a,0x474011d0040201,0x1c0003001c80003,0x1d03a00008040000,0xc0603001d0ec00,0x1d80620008040603,0x1c06090381c3a03,0xe8021d008740e03,0xc743a0199c7467,0xe8ce3a018e8ce03,0x1c806671d19c7467,0x1d406070380c0672,0x1e4f2743c1c84020,0xc06030180cf078,0x1e00679018800620,0x1c0679018240e07,0x3c1e4f278]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_2 : List (List Nat) := [[w80,w97,w126,w152,w183,w185],[w79,w97,w126,w185,w220,w225,w232],[w97,w126,w152,w185,w197,w225],[w37,w97,w118,w152,w170,w185,w232],[w37,w42,w97,w126,w170,w185,w225,w232],[w97,w113,w118,w152,w185,w232],[w4,w97,w113,w126,w152,w185,w225],[w97,w126,w152,w170,w172,w185,w225,w232],[w97,w126,w152,w156,w170,w185,w225,w232],[w4,w97,w118,w126,w152,w170,w185,w225],[w118,w126,w144,w152,w170,w185,w232],[w97,w118,w126,w152,w170,w174,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_2 : LevelN true n109_T 7 n109_d7_2 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x740e3a33810ce3a,0x10067a020740804,0x7406070380c061d,0x19c74671d0744020,0xe8ce03018e87403,0x1c806671d19c7403,0x1cc06070380c0672,0xc0603019c84020,0x240e071000c4003,0x40210008800201,0x4021c100800206,0x4bc48008040201,0x4020100804bc5e,0xe8ce3a008044260,0x19c74031d0e80667,0xe8063a3380cce3a,0xce4720199c7467,0x1c0e0339080407d,0x1c8e876391d0e803,0xc06031000c4003,0x1c0676019d80603,0x1f406070481c0e07,0x1c060701880fa20,0x145028140a05228,0x8522814008500b,0xa00428148a05028,0x85131140a05002,0x80416408a00429,0xa05228408a26428,0x2042c29040205029,0x84332010080c01,0x80402140080428,0x1005002010a0040c,0x1000440010a08002,0x300402200081002,0x85028010085002,0x85002140085028,0xa00428010200408,0x301002060081802,0xa05028140301002,0x202c16140201028,0x2010080405a6608,0x207408040201008,0xe47201008040001,0x2000081c8200201,0x201008040400201,0x201133040201039,0x40c02008187239,0x40206008180200,0x41039008266802,0x108103d128207201,0xa48028238141062,0x1010002201000429,0x1008080214d90135,0x8800c200085229,0x1000428010388086,0x1008002200108002,0x108801d202100402,0xa05242161001008,0xa05028988a05040,0x2011005005]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_3 : List (List Nat) := [[w97,w118,w126,w152,w179,w185,w232],[w57,w97,w118,w126,w152,w185,w232],[w97,w118,w126,w152,w170,w185,w205,w232],[w59,w97,w118,w126,w152,w170,w185,w232],[w97,w118,w126,w152,w170,w185,w240],[w97,w118,w126,w152,w170,w185,w220,w232],[w42,w97,w118,w126,w152,w170,w185,w232],[w97,w118,w126,w152,w185,w222,w232],[w27,w97,w118,w126,w152,w185,w232],[w4,w97,w118,w126,w152,w170,w185],[w4,w13,w97,w126,w152,w170,w185],[w97,w117,w126,w152,w170,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_3 : LevelN true n109_T 7 n109_d7_3 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x1008029201010040,0x20084401411c0a40,0x8000c200085229,0x10402010a08000,0xb88008040c08000,0x1005040020085042,0x5002141008002,0x85028010a00028,0x205082000005002,0x1005135401006008,0xa10e05140a05028,0x4dd1028142010028,0x588000000a0000c,0x1082c28201005042,0xcc6680210941936,0x2288442210091202,0x109008001108048a,0x8840c19809028b,0x1090402010386689,0x4e0840804108841d,0xa06400141005042,0x590240000005000,0xa08000010a08042,0x1010228140a05132,0x804020000801d,0x1083a00000080005,0x1800000a4001d,0x29058000000,0x830000000000,0x8000000881000,0x2000740002,0x5000140000000,0x22040000000,0xa00028140740830,0x743a00029000028,0x1080000140005000,0x10810420410a7242,0xc45a2d1d908e842,0xf47a42211086270,0x21023b9b8208408,0x945a0004002662d,0x8240a046231,0xf4108d46a347a42,0x20843d3ca351a08,0xf47a701e8f4103d,0x2400008000207a3d,0xf40000470f0783d,0x40202]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_4 : List (List Nat) := [[w97,w112,w126,w152,w170,w185,w225,w232],[w35,w75,w126,w185,w220,w225,w232],[w4,w35,w97,w126,w220,w225],[w7,w35,w97,w126,w185,w220,w225],[w88,w97,w118,w152,w185,w232],[w97,w118,w126,w152,w185,w193,w232],[w13,w97,w126,w152,w185,w193,w232],[w68,w118,w126,w152,w185,w229,w232],[w68,w122,w126,w152,w185,w225,w232],[w68,w122,w152,w185,w225,w232],[w68,w126,w152,w181,w185,w229,w232],[w68,w126,w152,w183,w185,w225,w229]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_4 : LevelN true n109_T 7 n109_d7_4 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x40218030040202,0x40201008280218,0x402012f178025e,0x4027c9d1800201,0x47239341a07201,0x180c060300e40260,0x180c0609d980c060,0xe4d039301807260,0x40d001009807268,0xe40239340e4d039,0x4e80201009800201,0x40261008e40239,0x184c23c1e184c261,0x1800260008f00293,0x40260009ec0201,0x4d00100804d001,0x40201008040217,0x85002008052894,0x81602010a00402,0x1900497058080405,0x20040b0102c0428,0x30040c010081002,0x1000440011000402,0x88002040088002,0x30040c010a0040b,0xa01808010301002,0x2c10081402c500b,0x750281040209481,0x100003205800501d,0x5200000002,0x743a1d00000041d,0xa00000000001600,0x6b000005000,0xc00081210000000,0x140022040000004,0x140a05000000400,0x8e00000088e00,0x10e00438000000,0x1600,0x784c801308d,0x102789c200011e08,0x80440202188040,0x11c0a04011008002,0x108809c4ea705229,0x1022a40430a4529c,0x1089202149000440,0x218140105028860a,0x28040205028020e,0x190c180c004020a,0x6030282185c0c28,0x150c86008048628,0x5c0a05028140b15,0x1486180c05c2e17,0x28029e050042e49,0x402010c028140a,0x281401050280201,0x603028050041401,0x4540a48008048628,0x5c2e17028a05005,0x600201144f42e17,0xa03018140603028,0x14033e028605018,0x5c2e019f85c0205,0x50a05028140a01,0x2700201008040401,0x29402019f004869b,0x538010280402a5,0x4ce0100a140201,0x40201009e40201,0x67e01249e49204,0x4ce010099cce01,0xe80201500040217,1]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_5 : List (List Nat) := [[w12,w68,w126,w152,w183,w185,w225],[w97,w126,w130,w152,w185,w225,w232],[w97,w126,w131,w152,w185,w225,w232],[w97,w118,w126,w131,w152,w185,w232],[w68,w118,w126,w144,w152,w185,w232],[w68,w97,w118,w126,w152,w185,w205,w232],[w59,w68,w97,w118,w126,w152,w185,w232],[w97,w126,w152,w185,w192,w225,w232],[w37,w97,w118,w152,w185,w203,w225,w232],[w37,w97,w118,w152,w185,w203,w232],[w4,w37,w97,w126,w152,w185,w203,w225],[w97,w126,w152,w173,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_5 : LevelN true n109_T 7 n109_d7_5 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x1d523a3a0e8743a,0xe95401008e8743a,0x1cf2743c8e8743a,0x40001010000039,0x400004da6c0402,0x400018000001,0x140002000040200,0x40000600,0x2700405008080a0b,0x4f00a40058140206,0x2700202000088005,0x42003010100605,0x1001404012702001,0xa006080400c0001,0x272809c202048a28,0x816288a02c5040,0x2c80044e00a8240,0xa05040200140a0b,0x8160b00009389c,0x10500b058000a05,0xc10400002080402,0x1000481228c01008,0x8080220102809c,0x300440200390c40,0x100440201008002,0x10108400e9000402,0x1005047029081008,0x2193842a12705229,0x85229201022a40,0x300042248a40440,0x458ee00001010400,0x12880820e900844a,0xca84820e8304a42,0x40202008080402,0x153800010000401,0x1402050100c0803,0x4020a012693401,0x2c0406018201003,0x2b8043814808ca05,0x5148a05008,0xa41602148305202,0xa404af01054520b,0x8520214d0c5229,0xa4502914ac68b44,0xa68cb1010085228,0xa502081482036ae,0x28c70008041074,0x40c000100804b2,0x200,0x147060000001,0x80001008000002,0x1000018000a00,0]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_6 : List (List Nat) := [[w97,w116,w118,w152,w185,w232],[w97,w126,w152,w174,w185,w203,w225,w232],[w43,w97,w118,w126,w152,w185,w225,w232],[w118,w126,w144,w152,w185,w203,w232],[w97,w118,w126,w152,w174,w185,w203,w232],[w97,w118,w126,w152,w185,w211,w232],[w61,w97,w118,w126,w152,w185,w232],[w97,w118,w126,w152,w185,w203,w240],[w97,w118,w126,w152,w203,w220,w232],[w42,w97,w118,w126,w152,w203,w232],[w43,w97,w118,w126,w152,w185,w232],[w4,w97,w118,w126,w152,w185,w203]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_6 : LevelN true n109_T 7 n109_d7_6 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x80428000005002,0x1000402060081802,0x88000000088002,0x81800011000408,0x300547000080005,0x400000000000,0x85202060080002,0x81808010740000,0xa4ae00000a41808,0x2000322b95c1008,0x7002010e0740032,0x83818010880800,0x280405148081602,0x748e0502a442e06,0x100041d0e8a45240,0x10a90400e8088004,0x100042914900801d,0x81c4043008800c,0x100084001100041d,0x1005229149008002,0x100841d010085240,0x1004408200200842,0x74160c028028629,0x1004404190000032,0x800000000801d,0x108001d000000005,0x1800000a4001d,0xa05200058000000,0xa40000,0x881000000106000,0x1003a40020083a00,0xa02028000002,0xc83a280102c001d,0xc03a02000003a28,0x1006022040741004,0x74643220076901d,0x743a00000140a1d,0x1083a1d3b87688b3,0x108041d010c4621d,0x88402452288442,0x1080545599083a1d,0x741c4244808840c,0x805492110912b4,0x108844221528841d,0xa48422041081004,0x522914800501d,0x7400b7000000002,0xa4001d0e8740029,0xa40000000a00000,0x58000000,0x8000040ae00000,0x1dc5228140000002,0xa574b9148a45028,0xa4522914a096877,0x2d17629148a45028,0xc85202011008002,0x5200060085202,0x6b00000040b,0xc85229040206028,0x5257405201005028,0xc86400000a45232,0x1d0004200108841d,0x31000c43a42,0x10001e8008400,0xc80000a30003a00,0x2080025000000000,0x190000070]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_7 : List (List Nat) := [[w5,w97,w118,w126,w152,w185,w203],[w5,w97,w118,w126,w152,w185],[w13,w97,w126,w152,w203,w220,w232],[w13,w42,w97,w126,w152,w203,w232],[w13,w43,w97,w126,w152,w185,w232],[w4,w13,w97,w126,w152,w185,w203],[w21,w97,w126,w152,w185,w225],[w97,w126,w152,w185,w202,w225],[w97,w126,w152,w155,w183,w185,w225],[w4,w97,w126,w152,w155,w185,w225],[w97,w126,w152,w183,w185,w226],[w97,w126,w152,w183,w185,w194]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_7 : LevelN true n109_T 7 n109_d7_7 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 256 8 [0x400400420000421d,0x400000004000401d,0x1d000008000500,0x32000029,0x29000029290032,0x2208083108400800,0x808000008082208,0x2200002308290822,0x808223122400804,0x2940290831000031,0x505084000003140,0x1d00000829082208,0x81083b0008,0xb482008100290000,0xbababab70000b7,0x8700000002,0xb000000ba,0xb9b90000988f0000,0x87870000020229b9,0x8ebababa8787baba,0x229050502ba028f,0x2000002024747,0x808998700000b00,0xbcbc00004747ba,0x3d74008d008d8d,0x3d3d0000083d00,0x3d0000,0xbc0000708e00,0x900000939010139,0x101090939090939,0x139097979090707,0x901013901390100,0x13901390f010101,0x10100003b0039,0x139003b79003b1d,0x1d3979391020010f,0x100013a0179011d,0x1010701013a013a,0x13a013a013a1701,0x1000074003a013a,0x741d000700070001,0x2001013a00743d00,0x1d3a3d3a073a073a,0x11d010907010707,0x3a3a073d3d07013d,0x743a3a3a013a013a,0x10176740073003a,0x33a070301013a07,0x1d3a793a20010103,0x3908090839093907,0x139013939393a07,0x800083b393939,0x10f013901013c3b,0x1020390101393939,0x100013a08393d08,0x13a013a013a013a,0x13a013a01010101,0x700070075003a,0x7900747800010100,0x13a073a073a0078,0x707783a793a2001,0x7901780779790709,0x3a013a0100013a01,0x70101013a013a01,0x3a013a013a070101,0x70007007300,0x7a0400041d000101,0x1013a073a073a00,0x907071d3a043a20,0x11d011d07070707]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_8 : List (List Nat) := [[w4,w97,w126,w152,w185,w194],[w87,w97,w118,w152,w185,w232],[w37,w97,w126,w163,w185,w225,w232],[w97,w118,w126,w152,w163,w185,w232],[w13,w97,w126,w152,w163,w185,w232],[w34,w97,w126,w163,w185,w225,w232],[w97,w118,w126,w163,w185,w232],[w13,w97,w126,w163,w185,w232],[w91,w97,w118,w126,w185,w232],[w13,w91,w97,w126,w185,w232],[w37,w72,w97,w118,w152,w185,w232],[w72,w97,w118,w126,w152,w220,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_8 : LevelN true n109_T 7 n109_d7_8 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x81c8040208,0x1c0e39040241008,0x41008040201007,0x40239008e40200,0x47201040040201,0x40200000200008,0x182080008c1000,0x2180200083c0239,0x43a01040207223,0x85002010085002,0x300402028081802,0x81802148300425,0x30100206020040c,0x8040c010300402,0x1000440011000440,0x81802200081002,0x20040c010300429,0xa5042906020040c,0x2090482040205282,0x40206412081008,0x603000008180c06,0x400201080281418,0x180c07b610140ac2,0x6000000c194ca7b,0x2b55a2512d2d8625,0xa48029140a0ee29,0x2e80a40010000440,0x8ee0214b08ee29,0x94522514a096829,0xa4000214d2c5225,0x1008000060a4040b,0xa48429410a50429,0x205202000005282,0x2e85205412086008,0x2e80405012e80a05,0x8000223ae88eba,0x4ba128957447,0x2e91cba2391c0002,0x1748e5d235748e,0x2393208042e80400,0x603006008040c8e,0x3082001008183025,0x5cc0c53db080a05,0x60ca65081ed5a60,0x9698c3128603025,0x1dcee40612b55a25,0x944a40190948077,0x1010440149005240,0x148042201088082,0x30852c23b8a40a05,0x1096842612098482,0x5304a25128a50482,0x1090482412090429,0xa50429410a50442,0x1088482412085242,0x140a47238150482,0x15740502ae90405,0x140a05028140a05,0x2e88eba238148e05,0x11c0a470291c0a47,0x239742512ae88e05,0x2391a8d472391c8e,0x2e91aba472e91cba,0x2391c8d46a391c8e,0xa01628141008028,0x2c16280582c50c8,0xa0160b1402c1628,0x100500b058a01642,0x1005028201dc5077,0x1005040141005028,0x140a05200a08028,0x2d084c84132104c8,0x2c160b05a090442,0x109048205908840b,0x21c0a0543a090442,0x2c0a054391c8e87,0x140a05028140a05,0x2d0e872391d0e05,0x2d0e0b05a1c1687,0x2c168705a350e0b,0x21c8e8723a1c8e87,0x2c16474391d0e47,0x238168d4682c160b,0x2c048e472351a8e,0xa0520c148081629,0xa45229128145228,0xa45228010a58602,0x8040b140a4534b,0x98629570201029,0x2bd882961abc0429,0x1dc000057abc5229,0xa05229140a45229,0x1dc52295c0a0500b,0x2dc0402148a45028,0xa452825a0a4eeba,0x5a2090429]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_9 : List (List Nat) := [[w13,w72,w97,w126,w152,w220,w232],[w72,w97,w117,w126,w152,w220,w225,w232],[w97,w126,w152,w169,w183,w185,w225],[w4,w97,w126,w152,w169,w185,w225],[w4,w95,w97,w126,w152,w220,w225],[w97,w126,w152,w174,w185,w229,w232],[w97,w118,w126,w152,w185,w220,w229,w232],[w48,w97,w118,w126,w152,w185,w232],[w32,w97,w118,w126,w152,w185,w232],[w97,w126,w152,w175,w185,w225,w232],[w97,w122,w126,w152,w185,w220,w225,w232],[w97,w122,w152,w175,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_9 : LevelN true n109_T 7 n109_d7_9 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x21c00005badc52b7,0x2390e8705a1d74ba,0x2397402012e974ba,0xe8743a6502d1e8e,0x743a1d0047401,0xe8743a3c8100079,0x474031d1e40679,0x1c02033c8e8f201,0xe4103d040e41239,0xe47239048f47407,0x10391c8047201,0xe410081e88c0008,0xf402011c8201039,0x180c039008e47a08,0xe47260300e8c039,0xe47239660000039,0x4021d008047239,0x7402390e8047239,0xa4528614874723c,0x85229148084e02,0xa62e29060080402,0x85029a68080429,0x2c040b5fafc0428,0x8bc0617b380428,0x2314e012fe9a40,0x8000011469e0b,0x80802010088478,0x80402010080402,0x81600010001802,0x85200000088002,0x80402010a40408,0x80402148080402,0xa69e02148080402,0x400010004ccf,0x400002fc0400,0xa0001f000000000,0x4408000000000,0x402010106000,0x80000000080400,0x2000080400,0x184e020c06164b2,0x850020c0040001,0x200050600428,0x8540c880a81828,0x81810008042002,0x200600030a00c04,0x1784e01178b80608,0x40202080041402,0x40202080640150,0x1e00a022887e300e,0x61640c0c0616408,0x404011389c0418,0x85002140a01418,0xa2202a060a05028,0x60300201030182a,0x130040c27804024f,0x206002140a05005,0x5f511c0306008]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_10 : List (List Nat) := [[w97,w122,w152,w185,w207,w225,w232],[w65,w97,w122,w152,w185,w225],[w97,w122,w152,w185,w220,w225,w232],[w47,w97,w122,w152,w185,w232],[w97,w122,w152,w181,w185,w232],[w97,w122,w152,w183,w185,w225],[w48,w97,w126,w185,w220,w225,w232],[w97,w126,w152,w185,w215,w225,w232],[w47,w97,w126,w152,w183,w185,w229],[w48,w97,w126,w152,w183,w185,w225],[w97,w126,w152,w185,w216,w229,w232],[w97,w126,w152,w153,w183,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_10 : LevelN true n109_T 7 n109_d7_10 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x4020100b401801,0x40201010040201,0x4180c06030020c,0x30715200804501f,0x4020c010040201,0x4024c010040201,0x4f030008040a05,0x28810020085c1001,0xc010a30b85c1002,0x7c1030041e06008,0x8f002041e01002,0x3440402060081802,0x944029ea8804a2,0x86002010c004a2,0x81802518081802,0x8600201030040c,0x1e1420227a8c3ea3,0x285420c0103004a3,0x1f03001138040478,0x9c0201008040201,0x4020a008040201,0x462a601008083e01,0x402011407ca228,0x402010c0600218,0x4a269008040201,0x40a05008049802,0x5c1001009e06001,0x80418010a00401,0x8044c01134504c,0x1300418028605002,0x8100227930044c,0x818020c0080408,0x830be012f83002,0x2f80408012f804be,0x81802140083002,0x30100206020040c,0x2010280c0a03028,0x1e04c0804550f018,0x8020c011300202,0xa0053e008080232,0x40201008a00401,0x300401010040401,0x300402260094a02,0x301801060040402,0x81808010301002,0x54a4c01296aa4c,0x14f008042949e01,0x1e01002040080a05,0x4600127820024f,0x4fe67009e86071,0x46001184fc0267,0x46079008040201,0x19ce751338046079,0x1ccf0303c558f030,0x1e4f2523c13c0201,0x19c60673c19cf030,0x19cf0793393c0201,0x1e460170b85ea878,0x1e0f201279e0f079,0x402010c0040201,0x28020a008040218,0x280201008040201,0x40201008043f4f,0x40a0100804a269,0x40201008040201,0xc0402000040202,0x402020c0080201,0x80202008040201,0x19c7401010040601,0x19cf2750201c7404,0x19cec671d0e97e04,0x19ea8673999cce67,0x19c74686a80c0667,0xe603338040801,0x1e0ce0300804ce00,0x19cf067008042003,0x33cce010099c063a,0x19cf2010099cf078,0x714a0242a94d017,0x2954a02138094a02,0x2941802012950aa5,0x804bf52a954b55,0x2fda6a5692940402,0xe8743a1d00804bf,0xe8023a0081c743a,0x1d00073000e8743a,0x1c063a3c8e87478,0xc2001008e8063a,0x39039e07401]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_11 : List (List Nat) := [[w97,w126,w152,w183,w186,w225],[w97,w126,w152,w185,w214,w220,w225,w232],[w97,w126,w152,w185,w214,w225,w232],[w12,w75,w126,w152,w185,w220,w225,w232],[w4,w76,w97,w126,w152,w220,w225],[w37,w144,w152,w185,w225,w232],[w37,w97,w118,w152,w185,w220,w225,w232],[w4,w37,w97,w118,w152,w185,w225],[w97,w118,w121,w152,w185,w232],[w37,w97,w118,w144,w152,w185,w232],[w37,w118,w144,w152,w185,w232],[w37,w53,w118,w152,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_11 : LevelN true n109_T 7 n109_d7_11 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0xe8023a00800023a,0x402011d0047401,0xe8023a008e80201,0xe0003800ea00,0xe878000040200,0x1c74071d000f079,0xe8f23a10004023a,0x1e4f2070481c0e78,0x40c013c804f007,0x80c062887c0451,0x401008040401,0xc0c030f9780002,0x7c3e01010040c06,0x201003008041402,0x35c0406008040203,0x1a40260348042e48,0xf00200008040201,0xe40201499a00201,0xe40201008040224,0x743a01008040201,0x4026834004d03c,0x603002010083002,0x90c0243008300c,0x200402060080464,0x8ca02328081002,0x80418011940465,0x60ca02040080418,0x603018010603018,0x83008040603002,0x1495c021c198cc64,0x810025755c1008,0x206b0020c07c0c08,0x2010ae010e07002,0x20100804022b208,0xc410080402010ae,0x36810080407c1008,0x203e08040201008,0x18810080455c1068,0x207208040201062,0x20e0620430d0208,0x190040204188c408,0x8042801008c802,0x85002140080428,0xa40408010a40429,0x81664010140a02,0x8c802320085064,0x2c046404008c808,0x81602141900497,0x2c500801020040b,0x1e0f008040a01628,0x804784082010db,0x89a0201008040c,0x81802010080402,0x85202140080402,0x804020a8080402,0x85202148085202,0x80429010200429,0x56c0402015685202,0x85002148080402,0xa40408010a40429,0x8c8023200ab852,0x8040c010080a0c,0x21804970621aba02,0x81002040090c02,0x57ebc64320082a64,0x190c802320a4c802,0x8c80801580c802,0x8520214808c808,0xa40408010a40429,0x201029618a6c229,0x2bac408041495cae,0x85002010085002,0x31500232008c802,0x2004a8012a00497,0xa004640a8081002,0x986020a8085002,0x8c864012b80408,0x8c80232008c828,0x58c506404008c808,0x2b95c08040a18628,0xaeb202010e0]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_12 : List (List Nat) := [[w37,w97,w118,w152,w174,w185,w232],[w37,w97,w118,w174,w185,w232],[w37,w55,w97,w118,w185,w232],[w37,w97,w118,w152,w185,w205,w232],[w37,w59,w97,w118,w152,w185,w232],[w37,w97,w118,w152,w185,w240],[w37,w97,w118,w152,w185,w220,w232],[w37,w42,w97,w118,w152,w185,w232],[w4,w37,w97,w118,w152,w185],[w37,w97,w117,w152,w185,w220,w225,w232],[w69,w97,w126,w152,w172,w185,w225,w232],[w24,w126,w144,w152,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_12 : LevelN true n109_T 7 n109_d7_12 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0xa0c80b3202c5028,0x92e97058092e0b,0xa4c95e320a40a64,0x852020580a6202,0xa0c802320a00429,0x80464320a0500b,0x2010ae6182eca0b,0x215cafb3d995eae,0x80402409655c08,0x1900402058080402,0x8c8640102c1602,0x2004080102c040b,0x190055f325680402,0xad202b4008c802,0x2b804080130c0543,0x19004640102cc864,0x30cc808011901002,0x2b810085730ed76a,0x2d5d6c04020b2ae,0x80402010092e0b,0x2c040b010080402,0xa05002040081002,0xa016283202cc802,0x804ae04020500b,0x85202011900464,0x1900429010200429,0x20046404008c802,0x2b902080436d5c64,0x8000032190640c,0x190c80b0102c0402,0x8c864148085202,0x190c8af322bc0464,0x98628b30a1876d,0x2036ae61b0d8602,0x816025720410c3,0x25c1864320c8180b,0x2bc0429148080402,0x8042857db85064,0x20410af0406d5caf,0x190c864b0192b6ae,0x190c864012bc0464,0x8620257abd5f6f,0x8c802010c40402,0x2240497062240464,0x81002040091202,0x204040232008c802,0x98802a28091202,0x8c864012b80408,0x20c80232008c864,0x2b9888940a250264,0x201170572b81008,0x3e0b140a15c81,0x2c040b0102c1600,0x852292f02ec761,0x5beda0bb28a40429,0xa03c81b880acc02,0x2bc16af05abc500b,0x2050281408785028,0x20410810406d5c1e,0xa0500b0102c04ae,0x8160b0582c3e0b,0x95ec3010085229,0x2010ae140a016af,0xa4520b9930d86ae,0xa15ec457b0c16c3,0x2bd5eaf5782c50af,0x2041008040201081,0x2041172040207608,0x204e00840a041008,0x20e0310406d02af,0x7c1081040206270,0x20e00812894e008,0x22c83bb15701070,0xee8caf380ed0270,0x204e008b620410af,0x2050270578218608,0x4020100a055e70,0x8040c04079c40b,0x8020200800021c,0x430010c0040201,0x40205010040201,0x42e08008040802,0x83001008102e01,0x40201008040402,0x40201008083001]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_13 : List (List Nat) := [[w126,w144,w152,w185,w220,w225,w232],[w126,w144,w152,w185,w230,w232],[w15,w126,w144,w152,w185,w232],[w4,w126,w144,w152,w185,w225],[w53,w126,w152,w185,w220,w225,w232],[w4,w53,w126,w152,w185,w225],[w97,w126,w152,w174,w179,w185,w225,w232],[w70,w97,w126,w152,w174,w185,w225,w232],[w97,w126,w152,w174,w185,w220,w225,w232],[w97,w126,w174,w185,w220,w225,w232],[w26,w97,w126,w174,w185,w225,w232],[w97,w126,w152,w174,w185,w223,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_13 : LevelN true n109_T 7 n109_d7_13 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x402020c0600201,0x4020100b2c3a86,0x600201008040201,0x6030010c0040201,0x40201008040201,0x4020401006e669,0x408e6008040a05,0x39c30180085c1001,0x6030180c06030e7,0x150c0c430303018,0x3a1cc05028140a0c,0x61ce1873861cce8,0x61ce180c39c30e7,0x61ce1873861ce18,0x600a180c0603018,0x140a84028603018,0x3a5d0e8283980a05,0x140a05028140ae6,0x40a05060140a05,0x16e805698140a01,0x140a0402815a605,0x140201028140a05,0x34c700c428e1a605,0x3a9d4e61c004020c,0x4020169805a6e6,0x34c0205008140201,0x399a6ea69a100201,0x2002847500508e6,0x5c0201040201008,0x102e17340202e08,0x42e08040201008,0x2182850405c2e01,0x21080100820d157,0x4d008608201023,0x200201008040268,0x4d0010b8f40217,0x3a47a083ba100373,0xf402230408c1068,0x80c06030180284,0x740406030180406,0x180c06138755002,0x1803a06030740c1d,0x80a05015d4c01d,0x24101d0401c0e1d,0x201039040241007,0x1c7208048201008,0x201009040200e07,0xe472081c8241009,0x201239048e47239,0x2a81009040e41209,0x21d6080e8207208,0x747208608201023,0xe446083bbac7375,0x44e080e8741008,0xa0082901008500c,0xa45227008a05202,0x408010802c3a0b,0x10700440800d601,0x769a770e8180c22,0x743a77658740402,0x743a0202074081d,0x2e03a1d0e8743a0b,0x743a020e8083b76,0x83a1d760740402,0xa45206030743a02,0x74501d0e874161d,0x10006b009dcd61d,0x880838]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_14 : List (List Nat) := [[w28,w97,w126,w152,w174,w185,w225,w232],[w4,w97,w126,w152,w174,w185,w225],[w13,w97,w118,w152,w185,w220,w232],[w64,w97,w126,w152,w185,w225,w232],[w97,w118,w126,w152,w185,w220,w230,w232],[w4,w97,w118,w126,w152,w220,w225],[w97,w126,w127,w152,w185,w225,w232],[w33,w97,w118,w126,w152,w185,w232],[w97,w118,w126,w152,w185,w187,w232],[w9,w97,w118,w126,w152,w185],[w97,w118,w126,w152,w154,w185,w232],[w97,w119,w126,w152,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_14 : LevelN true n109_T 7 n109_d7_14 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x43a04113b0041d,0x881022111600077,0xe44622020104408,0x201023178047201,0x218223000200008,0x8cee1dbb0750208,0x40020108020e008,0x72701e88c1023,0x83e27000005028,0x9c4e1d0e87c041d,0x740a02028096eb7,0x74041d010743a1d,0x1ac3a1d0e82c3a1d,0x2e03a1d0e8743a1d,0x203a083c1e03a51,0x8040100808f022,0xcd61d018080001,0x4000001004021d,0x1c061d020083a05,0x769c03048203a08,0x3b7765876b0cb,0x5dc08060c0743a00,0x881002083ecb,0x757060111e00005,0x75701d08074c178,0x7402390eae1701d,0xf07801ba8747373,0x743a6128874c261,0x743b7640874721f,0x3a01008744839,0x75981d002059800,0x1c1021d0e9bc0051,0x404000e8003a1d,0x80002148a40202,0xc04040182c3a01,0x10041d0e8040202,0x203a03000040006,0x2c3a07018741009,0x3a1d000005028,0x8001d000080040,0x300000000000000,0x140000800,0x106000000881000,0x5000e03a1d,0x7c0038000743a1d,0x743a0000160f000,0x2148000028,0x41d000000a40,0x16000e8743a00,0x5000140000000,0xd600,0x41800102b8,0xc41005040004408,0x2010230408c1008,0x1e01078040200000,0x200878000004608,0xc41008118c44605,0xc40a31040c40000,0x141005000006205,0x10230408c1005,0xe010c1000203a00,0x10400000000000,0x34c3b740eb4d0400,0x880021389c4a38,0x41d0e8140a40,0x870250e8743a02,0x743a05028000400,0x20103001000001d,0x204422040743a30,0x23010c112895dc08,0x2083a1d412051934,0x20108c1188c4608,0x881022040201008,0x200e04040744608,0x941008110201023,0x203a0812d6410c1,0x30410230408c1082,0x76f01d410204c23,0x20462611820ee82,0x21041d0e88c1023]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_15 : List (List Nat) := [[w97,w126,w144,w152,w174,w185,w232],[w59,w97,w126,w144,w152,w185,w232],[w97,w118,w122,w144,w152,w185,w232],[w40,w97,w118,w126,w152,w185,w232],[w24,w97,w118,w126,w152,w185,w232],[w97,w118,w126,w144,w152,w185,w220,w232],[w4,w97,w118,w126,w144,w152,w185],[w126,w144,w152,w174,w185,w232],[w59,w126,w144,w152,w185,w232],[w118,w122,w144,w152,w185,w232],[w118,w126,w136,w144,w152,w185,w232],[w118,w126,w144,w152,w179,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_15 : LevelN true n109_T 7 n109_d7_15 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x390c2814c641828,0xa45229148a45229,0xa49aef010a5de02,0x88520414bbc5277,0x850298b8a41829,0x85202ad0a40429,0x2c0428010a004dd,0xa6f202010a0040b,0x2100484bd1410884,0x8040201075081d,0x9097b268083a00,0x2150a0c192110802,0x4d8641d0e8310a85,0x11081d0ea128432,0x309e32060104422,0x4020156d0a85,0x90884425f00002,0x80402268080402,0x8040229808044c,0x88002200088002,0x80440010200440,0xc80402148a00402,0x85228010080402,0x88002200080402,0x1000408011000440,0x80802010088452,0x80402010080402,0x85000010001802,0x85200000088002,0x80402010a40408,0x80402148080402,0xa6fa02148080402,0x80200002fccf,0x9a02000000400,0x400,0xa0017f,0x80830000004408,0x400000000402,0x80002000000002,0x468bc00000080002,0x100042914978bccb,0x4630002be5e48002,0x429005f41600,0x1081042026048000,0x2084082108c8408,0x8c6208188108442,0xc4851b040c4103b,0x1087608040218285,0xf4841d21210843b,0x2104623bd0c4623d,0xc40008000988408,0x10afc42385718231,0x30ef81210000082,0x30520e430a45382,0xa6bf5e062181c86,0x60c0a0c07218180c,0x2180886062181829,0x6145229c20a40822,0xa49aef148570c29,0x88520414e1c5277,0x6271029020100829,0x105222149df1429,0x110877c662d0877,0x884450020104422,0x75081d02830098d,0x543a840ea11080c,0x743a84426383a84,0x210441d420100804,0x2150a0c42e3c181d,0x310b60062150a0c,0x880884060743a0c,0x2132792c8e400822,0x880884ca0743a84,0x2103b950ea100822,0x2100804110880884,0x140a020ea10441d,0x6089802269349802,0x8984c010a49802,0x20044c0400b1e4c,0x658180229830044c,0x30040c010a41802,0x81808010301002,0x1000598200088197,0xa48002040088002,0x16c1008149505399,0x8b79a04020a45b,0x80415010080402,0x6105202010080404,0x80402c80080402,0x81802010380402,0x852020165c0402,0x740402200080402,0x8047742008059b,0x80804010084408,0x379b829ce0080429,0x2005229202008e05,0x1010042c8a026a40,0x1001840010a45240,0x85202071010c02,0x1010802011008040,0xb8800804108801d,66]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_16 : List (List Nat) := [[w40,w118,w126,w144,w152,w185,w232],[w50,w118,w126,w144,w152,w185,w232],[w118,w126,w144,w152,w185,w211,w232],[w24,w118,w126,w144,w152,w185,w232],[w118,w126,w144,w152,w185,w220,w232],[w26,w118,w126,w144,w152,w185,w232],[w4,w118,w126,w144,w152,w185],[w53,w118,w126,w152,w185,w220,w232],[w26,w53,w118,w126,w152,w185,w232],[w4,w53,w118,w126,w152,w185],[w97,w118,w126,w152,w174,w179,w185,w232],[w70,w97,w118,w126,w152,w174,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_16 : LevelN true n109_T 7 n109_d7_16 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x1340402010100402,0x80402060080402,0x8800201008040e,0xa40408010a40429,0x6145202010080402,0x80402c90080402,0xa40402010085202,0x5013840cf33c539d,0x88040072188002,0x74800201100800c,0x148408041010840,0x64d3829149005047,0x1008198202193842,0x3d05202200085229,0xa452400e91c0a42,0x748548200743a1d,0x308002148a48040,0x74040e202180440,0xa45229201008002,0x1083a02010a48040,0x881040040108440,0x80415010080440,0x80402010080802,0x10004290167c0402,0x100402110200402,0xb0e02010080404,0x805940e8080402,0x80402013d40402,0x1783acb0e8743a1d,0x743a1d0ee27101d,0x74081d016543a1d,0x6643a1dd00743a02,0x218041d0158596cb,0x88002148a73b9c,0x74d61d148745240,0x685701d0e8745229,0x88101d04010081d,0xa453a20e8a4041d,0xa41c86148080802,0x88040010300429,0x2052290e8a45229,0x2e83a04020a41022,0xa4538a148745028,0xa450290e8743a1d,0x745229148a45229,0x8c1023040203a1d,0x1081008040201008,0x104408110208408,0x8c46c1118200804,0x8c4608c688c103b,0x21081d040744608,0x21410c142820859a,0x203a0842d8810c1,0x1090842cf109bc84,0x2103ba10ea10841d,0xc8642814074bc77,0x74bc020e808ee1d,0x74041d0e8743a27,0xac6cb0e8743a02,0x74501d142a0041d,0x743a1d140a03a6b,0x7410041807746b8,0x85028010c04408,0x2a05002010a03a02,0xa0500c010a0500e,0x204408140a03a28,0xa05029140106028,0x74501d438745028,0x745028140a0501d,0x206208188203a1d,0x204608d208c4408,0x881008040201023,0xec4604020104408,0x206231550c41023,0xc43a311d8c47631,0x2046086088c10eb,0x2a8101d040741023,0x203a085559010c1,0x1ddd61dd1875d6eb,0x14536814101de29,0x2c502901008500c,0x5a5de408e8a4040c,0xa29]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_17 : List (List Nat) := [[w70,w97,w118,w126,w152,w185,w232],[w11,w97,w118,w152,w174,w185,w232],[w97,w118,w126,w152,w174,w185,w220,w232],[w97,w118,w126,w174,w185,w220,w232],[w26,w97,w118,w126,w174,w185,w232],[w97,w118,w126,w152,w174,w185,w223,w232],[w97,w118,w126,w152,w185,w223,w232],[w28,w97,w118,w126,w152,w174,w185,w232],[w28,w97,w118,w126,w152,w185,w232],[w4,w97,w118,w126,w152,w174,w185],[w97,w108,w118,w126,w152,w185,w232],[w97,w118,w126,w152,w185,w191,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_17 : LevelN true n109_T 7 n109_d7_17 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x804404e0088040,0x3004400002c0040,0x40010085240,0x2708030040208082,0xa48040204788640,0x15452294e1088e05,0x301664058a05042,0x191ba974b82d2e97,0x14040501374c983,0x190166405808c802,0x6983e27d28080464,0x164f008041e03fa7,0x59597a80202f102f,0x1000820e82c3e00,0x5e44404409ac0000,0xc9971f0e877121d,0x2c3acb0e9dc3a32,0x743a020e8083a1d,0x74ee0201695961d,0x7404040e8103a1d,0x6a5701d0e8743a1d,0x743a02010083a1d,0x743a1d760741802,0xa0521dc5074521d,0xa0500b0e8a05028,0x743a1d1382c3a1d,0x1af4c00b56a3161d,0x743a22021ac0077,0x748000000080120,0x598001d0e8003a00,0x6b000000000,0x830000000000,0x74180b000881000,0x2d78c02089d802,0x10000583b8003ba7,0x4000e8000400,0x3000000002c0000,0x140000800,0x106000000881000,0x1d004843a1d,0x1dc0167000743a1d,0x8c440000161ee00,0x8810221108c47aa,0x634477a020104408,0xc4843160c884623,0x1c01023043044642,0x5b1020860820e023,0x7c5e0812b040008,0x77521d408201000,0x1008082000010477,0x88028201005040,0x5002200085040,0x88028010a00040,0x205040000005002,0x1085028238148008,0x743a427c0a05080,0x2148000028,0x41d000003a40,0x16000e8743a00,0x5000140000000,0xd600,0x41800102b8,0x4408]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_18 : List (List Nat) := [[w55,w97,w118,w126,w185,w220,w232],[w97,w118,w126,w152,w205,w220,w232],[w6,w97,w118,w126,w152,w185],[w97,w110,w118,w126,w152,w185,w232],[w97,w118,w126,w152,w162,w185,w232],[w0,w97,w118,w126,w152,w185],[w59,w97,w118,w126,w152,w220,w232],[w97,w118,w126,w152,w185,w220,w240],[w97,w118,w126,w152,w184,w185],[w97,w118,w126,w152,w166,w185,w232],[w38,w97,w118,w152,w185,w232],[w75,w97,w118,w126,w152,w185,w220,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_18 : LevelN true n109_T 7 n109_d7_18 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0xa0160b0e82c640b,0x743a1d35874501d,0x74161d148a45028,0x8041d0e808041d,0x205701d0e8745028,0x3e401230e8743a1d,0x743a000e8a400f9,0x74000000008001d,0x5000005b4001d,0x100000001ac0000,0x2057000000000000,0x206208188200000,0x1008118204608,0x204408110201000,0x1081004020000023,0x62080408c6223,0x1086242188206200,0x23c4608210000031,0x8118204608,0x1020860800101d,0x2040082000000000,0x748040202d10400,0x740002200748040,0x8000060088002,0x748029200a0040b,0x200830200080000,0x1088e05200881040,0x1083a29148a4521d,0x94641d0ee383b7b,0x748002200086432,0x740400010743a8e,0x80002b70943a1d,0x3a1d0e874d600,0x741004180740400,0xc4101d0e8c04408,0x201023110206208,0x104408110201008,0x8c6223210200804,0x206231210c41008,0xc48431210c48431,0x2046084708c1042,0x94101d040741023,0x203a0812a041025,0x209041d408750482,0x74501d000005229,0x2e03a1d0e8743a28,0xc83a1dca876f881,0x743a8e0e8c86425,0xade250e8740402,0x743a1d0e874d602,0x9681d7dbed9724,0x743a8f0e9080442,0x743a020e8083a1d,0x224041d012059682,0x743a6b0e8743a89,0x7502b80e8743a1d,0x7444080e8200804,0x1cc3a0402010081d,0x4e06473128944a32,0x2080804020110232,0x10088241076941d,0x103a040e8103a8e,0x103a1d020103a04,0x1cc4a25398103a1d,0x100804020104b70,0x1008820e874e604,0x2043a1d412080804,0x1005040118100882,0x1005040201005040,0x88002238148028,0x1000428142088428,0xa05040000080028,0x5028140080040,0x2088008040a08000,0xa00402010a00442,0x804050102c0402,0x2c0428320092e0b,0x81002040081602,0xa00402060081802,0x85202148085002,0xa0040b010a40408,0x301002060081802,0x2c500b140301002,0x210482058201028,0x2d05ab002090408,0x5e928080029,0x213f35800]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_19 : List (List Nat) := [[w75,w97,w118,w126,w152,w185,w232],[w64,w97,w118,w126,w152,w185,w232],[w4,w97,w118,w126,w152,w185,w220],[w4,w97,w118,w126,w152,w220],[w7,w97,w118,w126,w152,w185,w220],[w7,w97,w118,w126,w152,w185],[w97,w102,w118,w126,w152,w185,w232],[w97,w118,w126,w127,w152,w185,w232],[w97,w115,w118,w152,w185,w232],[w97,w118,w126,w152,w185,w235],[w97,w105,w118,w126,w152,w185,w232],[w4,w42,w97,w118,w126,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_19 : LevelN true n109_T 7 n109_d7_19 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x80440d68080000,0x3004400002c0040,0x88040410a48040,0x201040010000040,0x1024c5e201788030,0x29201008040,0x3f052297e1088e05,0x2201000442,0x1ac3a28010000002,0xc03a02000003a02,0x6006022040741004,0x7597270e877401d,0x743a000007750cb,0x2083a1d0e876e2cb,0xc83a1d7e8010400,0x2080000410c86400,0x74001d210000031,0x101d000003a1d,0x408003a00,0xe000000000000,0x82410010400,0x2e03afe5c2057000,0xb80ea0571ae,0x20502705c204e025,0x774661d0e043baf,0x1c0c21e000025061,0xc270309850261,0x2043a9828b335800,0x1d409c03ba9,0x1027040800e01d,0x2090482000000000,0x81002e03a1d,0x2521d0e8100082,0x315a0012894,0x74001d0e8003a42,0x102000e8000008,0x380000000,0x206208000000082,0x204408110201031,0x204408040000008,0x1044000008c1070,0x201022188888408,0x1086208188000031,0x208400000c48431,0x20e008110211e22,0x210200040740000,0x1c00000000000081,0xa08000002080000,0x8040141008040,0x88002141000400,0x1000428001000028,0x88002201001628,0x1001008141000000,0xa050287f9088e05,0x77441d14909fe28,0x1000440010a05029,0x502800000161d,0x2c3a00010743a00,0xa0160b000143a02,0x740000010a00404,0xc03a08110203a30,0xa0041d0e82c3a04,0x300402010a00000,0xa00428010081802,0x81002148000002,0xa02058000429,0x640125c0002,0x400010000000,0x81628010301602,0x81808010740000,0xa01600000a01808,0x2000fd5782c1008,0x885022148200081,0x205000000a01008,0x28140a05028,0x881029040205029,0x10280402c100b,0x201022040203a00,0x1608058001022,0x200008000000000,0x2c1600058005000,0x822058201028,0x1dc8040200004608,0xa48040200c84a40,0x1dc8002211008082,0x8000060088002,0x2c802900008040b,0x1001008181000000,0x2085229411088e05,0x110470412097642,0x1dd7700412ed04bb,0x208e0705dc0104bb,0x20904705da090470,0x1bd048237a090482,0x2050482411c0e082,0x94de773b9dcee6f,0x204e025129c0e032,0x1dcde8e0f87ce032,0x204e025381c0e06f,0x70]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_20 : List (List Nat) := [[w4,w97,w99,w118,w126,w152,w185],[w97,w118,w119,w126,w152,w185],[w13,w75,w97,w126,w152,w185,w220,w232],[w4,w13,w97,w126,w152,w185,w220],[w4,w13,w97,w126,w152,w220],[w7,w13,w97,w126,w152,w185,w220],[w4,w13,w42,w97,w126,w152],[w4,w94,w97,w126,w152,w220,w225],[w85,w97,w126,w152,w185,w220,w225,w232],[w75,w97,w117,w126,w152,w185,w225,w232],[w4,w75,w97,w126,w152,w220,w225],[w75,w97,w126,w152,w185,w213,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_20 : LevelN true n109_T 7 n109_d7_20 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x886231188206208,0x2086231408c44a31,0xc41031189081008,0x208431189081031,0x6208188206242,0xc48431040c40031,0xf47a42000006242,0x8c4608412050225,0x2011a411a304623,0x944b2a040204422,0x209028c9ca3010c1,0x204423042083a1d,0x235423040998223,0x74101d118204623,0x881008040201082,0x10101d118204408,0x96e408608941004,0x6b83a82410203a08,0x1740b471dd041d,0x3f3600000000bc02,0x11c0047238008d,0x2380000470003afd,0x23978bc0f8000008,0xf40000482380000,0,0x238008e00000e000,0x2383e8e00000008e,0x11c3c472611c1f,0x23930704c0940098,0x7c781fd8a613070,0x7c787040945983c,0x78cc000003e70,0x184783c309c0c200,0xe1b0000007870,0x2380000000000070,0x980023d1c8e,0x10000e9e0008e,0x2411e004a2520400,0x2340000,0x8e000000070,0x2391c8e472391c00,0x2391c8e3c238e08e,0x2391c70471c11c8e,0x2391c70472391c70,0x7c3e1f0fa391c8e,0x1c03e1f382083e1f,0x1c0e08e472391c8e,0x1c0e0254c2391c8e,0x1c0e0701e0f0e025,0x47201008e4e070,0x4720100804c039,0x402601c8040200,0x4720100804c039,0x40201008e40239,0x4020100804c039,0x1802011c8f0c239,0x82019030040202,0x2087e6cb565e,0x2ca010000401,0x1a402011c9a4025e,0x40001008040269,0x402103400403b2,0x43e0100804c039,0x1a00201008065c1d,0x35c020100804033a,0x1802c2009a361ac,0x18027c0107c0401,1]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_21 : List (List Nat) := [[w75,w97,w126,w152,w185,w218,w225],[w75,w97,w126,w152,w183,w185,w225],[w4,w97,w117,w126,w152,w220,w225],[w7,w97,w117,w126,w152,w185,w225],[w4,w97,w117,w126,w152,w185,w225],[w97,w123,w126,w152,w185,w220,w225,w232],[w97,w126,w152,w185,w213,w220,w230,w232],[w106,w126,w152,w185,w220,w225,w232],[w90,w126,w152,w185,w220,w225,w232],[w97,w126,w152,w185,w219,w225],[w97,w126,w152,w219,w220,w225],[w4,w97,w126,w152,w213,w220,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_21 : LevelN true n109_T 7 n109_d7_21 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x5f801000040201,0x4060100840ce01,0xc029a008040201,0x4021c0e804f001,0x26802010099c0201,0x402017e3f09001,0x1cc0200008040269,0xc02010819c0201,0x40201018053401,0x43879009e40201,0x53401338040201,0x42e797e1e40201,0x389c400710000060,0x1840200008e76600,0x20001c8040261,0x1f000740000,0x80400e2,0x10000002000ca,0x40001040000008,0x8000200201,0x1000040000201,0x200000008041000,0x1008000200000,0x200201008000208,0x3c0200000001000,0x1000040000001,0x1008001000,0x402020eb280000,0x1e00a024087c0103,0x10020102c140208,0x40201008040222,0x750c01008080201,0x43001008040c27,0x418d201008040201,0x140a01008100401,0x200201022800201,0x80c06030180217,0x740406030180406,0x180c06138755002,0x180c060e8740c1d,0x1404ab30074c01d,0x741007038740405,0x400011d01c1208,0x4021c1d0043803,0x47401018040201,0x1c80003008e8023a,0x1e01008400000,0x1fa1d003f40003,0x3c020f01801fa1f,0xc0603078404001,0x1c061d0187c0603,0x7402100483c1e01,0x7c060f008740210,0xc0200008e83a03,0x406019d8e8027e,0xe8020100804023a,0xe400018047401,0x76600006d00003,0x1d801af0e8001e01,0x8006030180c01b1,0x3c3a033b00c1e10,0x743a033b00c1e10,0x2e0c00f0087403b5,0x7571b50eae03a60,0x40239008e52693,0x3303a00660003a01,0x4143a6f0e8e42039,0x740201008743a1d,0x21d]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_22 : List (List Nat) := [[w97,w102,w126,w152,w183,w185,w225],[w97,w126,w152,w168,w183,w185,w225],[w33,w97,w126,w152,w183,w225],[w97,w121,w152,w183,w185,w225],[w97,w106,w126,w152,w183,w185,w225],[w22,w106,w126,w152,w185,w225,w232],[w106,w126,w152,w183,w185,w225],[w4,w106,w126,w152,w185,w225],[w90,w126,w152,w183,w185,w225],[w4,w90,w126,w152,w185,w225],[w97,w126,w152,w185,w216,w221,w225,w232],[w74,w97,w126,w152,w185,w216,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_22 : LevelN true n109_T 7 n109_d7_22 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 512 7 [0x40201018040201,0x400011d004023a,0x47401008400601,0x40201008e80203,0x428011d0047401,0x1e402171d004f2ff,0x40201018e80201,0x100001008e8023a,0xe8743a008040679,0x40201008e80203,0x42e011d0047401,0x40001008040201,0x3cf020008800200,0x4ea78009e40278,0x1e00276008800200,0x4f2013c804f001,0x1e00078001d40020,0xf07900160f000,0x1e4f2783c1e0f078,0x19c74783c9e4f078,0xc063a1d00cce3a,0x19c74671d00c7467,0x1c8e403338e8ce3a,0x80e6033c1e00603,0x1e0f2796d9e0e420,0x8006030180c0678,0x1e006783c80c4003,0xcf2030f9e0f07e,0x402783c9e4f078,0x19c0267009d80273,0x40201020054001,0x1cc0279009e40201,0x4ce01018040001,0x40201008100203,0x1e408011d004f201,0x40401008040217,0x40206008600202,0x80201028080201,0x40217040040204,0x80201008040817,0x4f401398040202,0x1002a00099c0267,0x4f201008040201,0x280ce733d19c0279,0x428020139a800804,0x19c3a7a3c9e4081d,0x428020133a80ce04,0x5c2e170e99cf267,0x1e4021d501e4f2a0,0x201017008041001,0x5cd0080b8201008,0x201008040200817,0x4d001340042e01,0xf40208008040201,0x41068043041001,0x3041008118221401,0x1de140183004d008,0xf40208041a07a08,0xe874071d01c7401,0xe80e3a038e8743a,0x1c7407038e80e07,0x1ccf43a0381c7407,0x74e6070381c0e3a,0x1ea190c02076161d,0x7474071d01c741d,0x1c3a3a860ea163a,0x740e070381c1207,0xe4100904076190c,0x201208040201008,0x2410080381c0e39,0x207209040241008,0xe412391c8e47239,0x241039048241009,0x203a081c8218208,0x2182080408c110b,0x20ef0b1caac3a39,0x203a1d040207223,0x80802010044e1c,0xa5138043802]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7_23 : List (List Nat) := [[w97,w126,w152,w176,w185,w225,w232],[w31,w97,w126,w152,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l7_23 : LevelN true n109_T 7 n109_d7_23 :=
  levelStep_fast (nl := 167) (nx := n109_x6) (hintWords 128 9 [0x100000000200082,0x2040000400000,0x6002800010100,0x8f0040880000008,0x911e04781020000,0x810204080fe0081,0x10207b014004001,0x800200f90220081,0x8008c4000204000,0x79f2210010280078,0x7c79028c408]) n109_cfg n109_l6 n109_len6 rfl (by decide +kernel)
def n109_d7 : List (List Nat) := ((((n109_d7_0 ++ (n109_d7_1 ++ n109_d7_2)) ++ (n109_d7_3 ++ (n109_d7_4 ++ n109_d7_5))) ++ ((n109_d7_6 ++ (n109_d7_7 ++ n109_d7_8)) ++ (n109_d7_9 ++ (n109_d7_10 ++ n109_d7_11)))) ++ (((n109_d7_12 ++ (n109_d7_13 ++ n109_d7_14)) ++ (n109_d7_15 ++ (n109_d7_16 ++ n109_d7_17))) ++ ((n109_d7_18 ++ (n109_d7_19 ++ n109_d7_20)) ++ (n109_d7_21 ++ (n109_d7_22 ++ n109_d7_23)))))
theorem n109_l7 : LevelN true n109_T 7 n109_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n109_l7_0 (LevelN_append n109_l7_1 n109_l7_2)) (LevelN_append n109_l7_3 (LevelN_append n109_l7_4 n109_l7_5))) (LevelN_append (LevelN_append n109_l7_6 (LevelN_append n109_l7_7 n109_l7_8)) (LevelN_append n109_l7_9 (LevelN_append n109_l7_10 n109_l7_11)))) (LevelN_append (LevelN_append (LevelN_append n109_l7_12 (LevelN_append n109_l7_13 n109_l7_14)) (LevelN_append n109_l7_15 (LevelN_append n109_l7_16 n109_l7_17))) (LevelN_append (LevelN_append n109_l7_18 (LevelN_append n109_l7_19 n109_l7_20)) (LevelN_append n109_l7_21 (LevelN_append n109_l7_22 n109_l7_23)))))
def n109_x7 := toC16 n109_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len7 : 278 = n109_d7.length := by decide +kernel
def n109_d8_0 : List (List Nat) := [[w97,w126,w152,w170,w185,w225,w232],[w97,w126,w152,w185,w203,w225,w232],[w97,w126,w152,w185,w220,w225,w232],[w4,w97,w126,w152,w185,w225],[w97,w126,w152,w164,w185,w225,w232],[w97,w126,w152,w185,w195,w225,w232],[w97,w126,w152,w185,w225,w237],[w68,w82,w126,w152,w185,w225,w232],[w82,w97,w118,w152,w185,w232],[w82,w97,w126,w152,w185,w220,w225,w232],[w4,w82,w97,w126,w152,w185,w225],[w66,w68,w126,w152,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_0 : LevelN true n109_T 8 n109_d8_0 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 512 7 [0x18140a00828020a,0x28140105004140a,0x28020a008040201,0x180c01050041401,0x41401030280c06,0x2c02010a018140a,0x1c0a05028142a05,0x1814060501c1209,0x180c06030180201,0x40c01030180c06,0x18140a00818020a,0x281401030281401,0x280206050280206,0x42c07008140205,0x140a05028042e09,0x28020a00800020a,0x41401078280201,0x28020a05028020a,0xc01050041401,0x1008000018,0x2c000a00828020c,0x1c0005028002a05,0x43001030001200,0x41401030283018,0x600c1803060140a,0x280c010c0183006,0x41e07008140205,0x280205050042e09,0x1c140a050040a0a,0x64120a050280210,0x180a05028141401,0x18021c030040001,0x4021800804021c,0x18020a008180218,0x180206008181401,0x1600030040c01,0x41800000040200,0x783a0b00030020b,0x400010000783e00,0x800c01078180c00,0x183e0607840400f,0x180210030400c1d,0x3c1e010e8043a06,0x442100783c1e01,0x40a1d02804081d,0x2402100383c1e04,0x740e010c8241e0f,0x241209048403a10,0x242009080242009,0x244409080402010,0x5c12170485c1223,0x242e090b8242e09,0x9442251205c1217,0x7c36230803c1e10,0x3c420f0808c4c1f,0x8c461f0f88c2010,0x180c060308c200f,0x180c06030180c06,0x380c06030180c06,0x181406030181406,0x180c06030180c06,0x180c06030180c06,0x180c06030300c06,0x2c1806030280c0b,0x2e1e270a830160c,0x2412071382c4e0c,0x180c06030180c07,0x180c06030180c06,0x181e06030180c06,0x140c06030400c06,0x180c06020180c06,0xe01807030180c09,0x44012090b01c1838,0x40c07048240e07,0x40206008180200,0x180201030040206,0x181401030041401,0x40c01030040c01,0x41800000300006,0x2c020c000001801,0x2a1d058001401,0x1200038002a0c,0x1838200083c0206,0x7040060083c0206,0x1812060e8187006,0x4181d030180207,0x24020f03830021d,0x740a0102074020f,0x400e0f038100205,0x43209078241201,0x5c0c07048240e07,0x180c06030182e06,0x5c0c170305c0c17,0x307c06038180e06,0x544419060641806,0x24120711054180c,0xe00c19030640c07,0x880e06048184406,0x241210038887038,0x180e090481c0e10,0x18140b030280c06,0x280c0a030180c06,0x181406050181406,0x180c0a050280c0a,0x180c06030fc0c06,0x180c06028180c06,0x180c06030180c06,0x2c160b058180c06,0x2c0a058889c160b,0x180e090481c160b,0x180c06030180c06,0x140a43030180c06,0x1c9609049280e43,0x381c28028240a07,0xa0984d144481828,0xc85028268a21e28,0xc0504d180a06428,0x1309a2889934504d,0xa22228140a09a28,0xc05030140c85032,0x1322a4c141322828,0x6c60318b0c46032,0xa06228190a22e28,0xc230311886c6030,0x180c06008040000,0x18020f008180c06,0x40c06030082010,0x46a320603004040f,0x640c060e8183e06,0x210080180c19,0x180c1c030180200,0x81406030080c06,0x2c040b01472360a,0x180c2713c5c4e5e,0x700c062f818be06,0x140a028e9803860,0x223c080381c3802,0x241208048200e09,0x24101004824111f,0x201239040241208,0x241009040201208,0x2010070381c7208,0x241009048e41008,0x2411101c8241017,0x201e09048204839,0x7c1009040401209,0x941209118201208,0xe41239048201239,0x2472091c92c7239,0x204a08040e41208,0xec105f040941039,0xec103b040223063,0x20385f1cc743839,0x20c462040207262,0x28020e050280201,0x280206050281401,0x4140a05004300a,0x40a0a008040201,0x4140105004140a,0x28140a0082c140a,0x4020100860140a,0x41401050041401,0x1830180c0600c0a,0x14160505804020b,0x5c2e170b8140a05,0x1830060c0040206,0x40a18030600c18,0x5c2e012505c0205,0x5028140a01]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_1 : List (List Nat) := [[w37,w66,w97,w152,w185,w225,w232],[w66,w97,w126,w152,w185,w220,w225,w232],[w42,w66,w97,w126,w152,w185,w225,w232],[w4,w66,w97,w126,w152,w185,w225],[w67,w97,w152,w185,w225,w232],[w97,w126,w152,w185,w198,w225,w232],[w97,w126,w152,w198,w225,w232],[w78,w97,w126,w152,w225,w232],[w97,w126,w152,w185,w228,w232],[w80,w97,w126,w152,w185,w232],[w97,w126,w152,w185,w225,w238],[w89,w97,w126,w185,w220,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_1 : LevelN true n109_T 8 n109_d8_1 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 512 7 [0x1804130c02c0402,0x83002030080c02,0x8300c0c0181602,0x804020102c040b,0x603002040081002,0x600c020c0600c02,0x600418010600406,0x81002320080402,0x60ca02328600408,0x8040232808ca02,0x600c65010200402,0x1804060c0083006,0x8cc66010601008,0x8372004020361b,0x180201008200408,0x1802012f0600201,0x40201008040213,0x28020107804020a,0x74021f008540201,0x40201080043201,0x402012f0600200,0x40201088040201,0x402020c0601401,0x4020103178bc0b,0x40201008040218,0x402050080a4269,0x42e08008043607,0x402a18100280218,0x60040a008602018,0x82202350041401,0x180c0100808160b,0x201007010140a02,0x600c06030603007,0x602018100600c18,0x40306a0c1ac301f,0x1b03018058183006,0x40c2512860306c,0x488da6a369a80206,0x412080b8201201,0x5c12010b8041017,0x202e08040201008,0x2010083885c2e68,0x2412080b85c0208,0x1a02e011d9a02e01,0x5c020f0085c0224,0x43e080b8042001,0x5c02090408c1017,0x1a0023b340941209,0x200201008042e01,0x207625040047a01,0x20d40100820d120,0x4d0081d820103b,0x1a07a08911a80321,0x600c011e8041008,0x300c0b058180c18,0x3016150602c180b,0x180e090481c1615,0x600c18030180c06,0x1830060c0183006,0xe00c1c0304c0c18,0x300e06048181806,0x241323038307038,0x180e090481c0e21,0x40c01030040001,0x40c010c0040c01,0x18020a008180218,0x180206008181401,0x1600030040c01,0x1e01058043800,0x30020b00830000b,0x544e000a8741600,0x180c00048000e00,0x183820030041e01,0x40400a0083c0206,0x1812060e8184e06,0x4381d030180207,0x3c0e0f0089c3a0f,0x241e09048064807,0x1402040e81c0221,0x1c1e07020040a1d,0x64120f048240210,0x180e090481c0e01,0x180c06030600c18,0x1830060c0183006,0x2c0c18030600c18,0x54160f058700c0b,0x240e0b0a89c1615,0x183806078180e09,0x1c0c090309c0c27,0x264a070789c1e1c,0x1c12090381c4209,0x2c1610030603006,0x400c10080400c10,0x242007080402010,0x600c180301c2009,0x183006030180c06,0x2c0c18030600c18,0x543e0b0a9dc0c0b,0x7c0c07048240e0b,0x1c0e06048184e06,0x600c180301c1209,0x183006030180c06,0x600c18030600c18,0xe00c0b058183006,0x140a151c02c700b,0x180e090481c1615,0x9c0c050307c0c13,0x140a1f038181206,0x1c420904c980e1f,0x343006028240a07,0x101a0d020340c18,0x100c04068181c0d,0x1c120903834080d,0x180c060c0183006,0x600c18030600c06,0x300c0b058183006,0x1c12090382c180b,0x1812063b8182606,0x1c420904c9c0e07,0x180c060c0183006,0x600c18030600c06,0x1830060c0183006,0x2c320b0c818160b,0x1c16151382c2a22,0x640c190301c1209,0x181206110184e06,0x400e220c8644407,0x241207038401209,0x7016060e0700c07,0x700210030701606,0x704010080704001,0x704e060e09c0d28,0x18387b03070f606,0x4025e00818021c,0x2802010c0040218,0x18f801030280201,0x1f4020600818021c,0x2c02012f02c0201,0x1ec165e1382cbc5e,0x1f40c06009ecc060,0x180021c3d804fa01,0x4f801109803860,0x84c0010e1ec0227,0x7b30180f601]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_2 : List (List Nat) := [[w89,w97,w126,w152,w183,w185,w225],[w37,w97,w126,w152,w170,w185,w225,w232],[w97,w113,w126,w152,w185,w225,w232],[w97,w114,w126,w152,w170,w185,w225,w232],[w23,w97,w126,w152,w170,w185,w225,w232],[w97,w118,w126,w152,w170,w185,w225,w232],[w97,w118,w126,w152,w170,w185,w232],[w13,w97,w126,w152,w170,w185,w232],[w97,w126,w152,w170,w185,w220,w225,w232],[w42,w97,w126,w152,w170,w185,w225,w232],[w97,w126,w152,w185,w222,w225,w232],[w27,w97,w126,w152,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_2 : LevelN true n109_T 8 n109_d8_2 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 512 7 [0x1c0e070181c0e3a,0x1d00e070380c3625,0xc0e033f01c0723,0x1c060701ca40e07,0x3c0e070380c2007,0x4020070381c0724,0xe4c780381c0e03,0x1c75270201c0e07,0x1f80e3a3a19c7467,0x1cce030380c0e3a,0x19c74671d00c0e3a,0xcce071d1fcce3a,0xc0e070180ce472,0x1c8e87439080407d,0xc0e03019c8e876,0x70061c1000c0607,0x1c0e76019d80620,0x80fa070181c0609,0x414010c018407d,0x181606030180c06,0x814010c0180c02,0x42806030181401,0x1d000502a001601,0x1804653281c1209,0x181606030180c02,0x180418030180406,0x2c172a1382c0c06,0x184206958180402,0x80c18010600c18,0x842160c0201006,0x280406010280406,0x81402010280402,0x280406050081406,0x80402010081402,0x8140a010280408,0x180c06010180c06,0x180c02078180c02,0x180405010180410,0x81208030080802,0x80c060101c1006,0x81602058080c06,0x81802014b0180c,0x180c0801020040c,0x180406030080c06,0x80a05010181008,0x82d2d040202c16,0x40c01030200408,0x4160b058081602,0x1804060a4b80c01,0x280202050040006,0x15000b058180c00,0x80e090481d0005,0x2c0201058000400,0x10010082a15,0x2020021c0e00410,0x402010a0502008,0x18032f008500201,0x41401008180201,0x40206008041401,0x240201400040a01,0x800216038040217,0x40202008040201,0x542a01058040200,0x80201008040202,0x41001080047001,0x181405008180201,0x2c0428140040c80,0xa08028028140a02,0x190027030140a40,0x81401028180c02,0x50006032001401,0x25000702a002801,0x9c4e1603a001217,0xa01602028305002,0x2000a05028140a27,0x2090028028a00402,0x1000802140143a05,0x88038028a07005,0x15000504020f004,0x1080a80980590005,0x1002a28989005005,0xa08028141005028,0x1001640268a0164d,0xa08028200a0160b,0xa00a05029005040,0x4cc8004140a10132,0x2026a809a0a00840,0x582c429b9090136,0xa0512a058541628,0x30800b204b0500c,0x541615070a01628,0x134500b211082a0b,0x1085139144e0504d,0xa27440410a10228,0x88800414208813b,0x1082c16021004428,0x21c8e474385a7842,0x21c0a05438540a05,0x21c0a470291c0a87,0x140a05028140a05,0x21c8e8723a1c0a05,0x11c0a4702a1c1605,0x21c8e8723a1c0a05,0x21c160b4391d0e47,0x21c0a470291c1887,0x2342a0b0a82c2a0b,0x9d0e0513a1c168d,0x21c4e8746a1c4e87,0x148e27438148e8e,0x11d1e870291cf087,0x5a7a8d468582c05,0x40201008040c01,0x40201030040201,0x4f80001008181401,0x40c279c02c0201,0x40c01008040c1c,0x180201008180201,0x280201030040201,0x181401008180201,0x40c01030040c01,0x84d201008040201,0x580e01008140280,0x600c010b8240201,0x500c06030041401,0x180c0100cfc160b,0x280218050043006,0x150006030180c06,0x180e090481d0005,0x1b0d806030180c06,0x4e40c180c01a5606,0x40c01030180c27,0x180c060c0180c06,0x600c18030600c18,0x84da14368503006,0x4140a00800020a,0x4020100804140a,0x41401050281401,0x60000600828020a,0x300000008040000,0x141600050041401,0x2e0002814013a,0x283001008180017,0x1830060c0181418,0x141406008600c18,0x5c020f0b8040a01,0x281401028280217,0x400e0a050280205,0x43209050281401,0x180205028140a0a,0x40c01050041401,0x3000060082c0006,0x180c01030180c01,0x180c01050280206,0x180204030180205,0x180c010c8240c06,0x40001030400e06,0x40206030040c06,0x40c0a008041401,0x180206008180206,0x201000000c00,0x50002702802761d,0x40c01030002e00,0x180c06030180c06,0x40a010e8180c06,0x74020f0b8041e0f,0x142e05]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_3 : List (List Nat) := [[w97,w126,w152,w170,w181,w185,w225,w232],[w30,w97,w126,w152,w170,w185,w225,w232],[w97,w126,w152,w170,w183,w185,w225],[w4,w97,w126,w152,w170,w185,w225],[w97,w126,w152,w185,w188,w225,w232],[w35,w97,w126,w152,w185,w220,w225,w232],[w35,w97,w126,w185,w220,w225,w232],[w26,w35,w97,w126,w185,w225,w232],[w35,w97,w126,w152,w183,w185,w225],[w4,w35,w97,w126,w152,w185,w225],[w88,w97,w126,w152,w185,w225,w232],[w97,w126,w152,w185,w193,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_3 : LevelN true n109_T 8 n109_d8_3 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 512 7 [0x180a05028084e02,0x140401008040c01,0x201008b05a004a02,0x2000c27030080405,0x181405008180406,0x14200a010040c80,0x1e00405028080a1d,0x40205028141008,0x140a01038241207,0x40201008502801,0x44e01458041601,0x280201030040206,0x40c01008280201,0x5c1201008140201,0x440010b01c0201,0x201010040201,0x40201008080a80,0x4f001028040401,0x40a01008040208,0x1c74011d0047401,0x1f8027e0081c747e,0x402011d004747e,0xe8023a008e80201,0x9402161d0e82c74,0x58e807128e8e201,0x582c14008042807,0x1c0e3a3a058f279,0x4023a038e82c3a,0x1c74761d1e47414,0x40e010b0e82c01,0x40020f0083c0210,0x4f03a3c004083a,0x1e4f2070b85c2e04,0x472013c8042816,0x242e090b8e40217,0x2472390485c7217,0x5c2e39048042e01,0xe42e3d1e8242c17,0xe448091c8047201,0x42e170085c0209,0x472011c8040201,0x65a391c8847639,0x428251c85c0217,0x4f47a3d9e4c02801,0x84023904824723b,0xf0723d1c8842801,0x41e010b8042001,0x7c72170088c7217,0x18023d008502e01,0x40c01030040001,0x40206008040c01,0x280206008280206,0x180206008180206,0x400000c0000c01,0x43001060000001,0x9c00150e82c0018,0x1800090001c0015,0x180c180c0043001,0x183018030041401,0x600c18030600c18,0x43a010e8180c01,0x60020f048041e07,0x6002050c0600204,0x6030010801c3018,0x240e18008641218,0x6030180e09,0x600206030040218,0x180c020c0600c01,0x180c0101028020a,0x1830060c0183018,0x43806030600c18,0x180c02030180c01,0x1780c180c028040a,0x1781602058080c5e,0x2440c01030180c27,0x184e06138192206,0x1803806031ec0c60,0x80a0501084c01c,0x2412210481c0e1c,0x1830060e0700c07,0x600218008400c18,0x41401080182018,0x183006080403018,0x40c18030600c18,0x40218008040206,0x4020a008700218,0x1802060081a800a,0x2440201488040c01,0x9cbc5e2f004025e,0x1ecc0603d978bc27,0x52201488180c01,0x180386030004387b,0x1ec0227009f00341,0x180f601a1180021c,0x4020603018f660,0x40c0100828020a,0x40c010e0180206,0x180c01030180206,0x180c06030180c06,0x183006008040c06,0x180c06030180c06,0x40201008180206,0x40c01030040c01,0x9c160100a440206,0x259240b1389c1695,0x248029100a452496,0x25924010e258021c,0x1c7407038e92496,0xe8e867038e84a67,0xe80e67038e82c07,0x3cce071d01cce07,0x19c0e3a0819c0e3a,0x19c74043381c7478,0xe80e3a038e8ce3a,0xe8ce3a338e8fc07,0x19c74671d19c7467,0x1c0e071d1d0e83a,0x1d0e8910e0712207,0x1c0e3a3a1d0ec76,0xe8381c1d01c0e3a,0x1cec3a3b0e9221c,0x2440e070381c1207,0x24d0091c8712276,0x24d039048e41268,0x241209048247268,0x1c1239048241239,0xe41209048240e07,0xe44a68048e41209,0xe42e091c8ecd009,0x40d0091c83cd009,0x1a012390f9a01239,0x2472681c9a07223,0x1a07224048e41239,0xe4d039340e4d039,0x244381c488e4763b,0xe4763b1e0f0763b,0x2443839a0870421c,0xf1223c1c8f0721c,0x81402030083891,0x8140a01018040a,0x180c0b0102c1606,0x2c18020582c1802,0x14040501010040b,0x81208038080802,0x814020101c1009,0x81402050081402,0x8040201028040a,0x2c0c02050081002,0x2c040b010180c02,0x2c0402a18301602,0x181002040081602,0x80c050102c0c0b,0x140a02058201006,0x844208041284202,0x206040081002,0x43806008700c01,0x41401008280201,0x280206008280206,0x180206008180206,0x40000058000c01,0x41601060000001,0x1401440e82c000c,0x180017002680145,0x180c20030040206,0x182020030041e01,0x2680c17030740c05,0x40a010e8281401,0x5c1e170b8041e0f,0x140a01020740221,0x400e0f078100205,0x432090785c1201,0x50b8143a07]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_4 : List (List Nat) := [[w68,w126,w152,w185,w225,w229,w232],[w12,w68,w126,w152,w185,w225,w232],[w68,w97,w114,w126,w152,w185,w225,w232],[w23,w68,w97,w126,w152,w185,w225,w232],[w68,w97,w118,w126,w152,w185,w225,w232],[w68,w97,w118,w126,w152,w185,w232],[w13,w68,w97,w126,w152,w185,w232],[w68,w97,w126,w152,w181,w185,w225,w232],[w30,w68,w97,w126,w152,w185,w225,w232],[w68,w97,w126,w152,w183,w185,w225],[w97,w126,w152,w167,w185,w225,w232],[w37,w97,w126,w152,w185,w203,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_4 : LevelN true n109_T 8 n109_d8_4 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 512 7 [0x28140a008381401,0x4020100804300a,0x14140a00828140a,0x280201050041401,0x181401050041a0a,0x21802014d8183018,0x280a05028168c05,0x28140100d201547,0x40c170b85c2e0a,0x600c180c0183001,0x28020a008281418,0x1430060c0181418,0x40201028140349,0x5c2e01a505c0201,0x140a05050181401,0x180c01050041405,0x540c06030180c06,0x180c3f030180c06,0x18140a050180c06,0x281c06050180c06,0x181406030180c06,0x181406030280c0a,0x180c06050181405,0x15509b5426c0c06,0x240e05028140a15,0x180c06030180e09,0x180c06030180c06,0x269607028140a05,0x140a050281d5609,0x160a01004280b,0x30040b05000034c,0x2c0402010000002,0x81638010400000,0x18020608020100b,0x2c040b0102c1601,0x2c160300805369b,0x2700a054e02c1603,0x4020b018241203,0x4029a4d02c160b,0x30020112804020a,0x40201008280201,0x40601100041601,0x4029c008140201,0x49403008042e09,0x80202008000201,0x47001008040201,0x41610008200202,0x53601100040201,0x4020b058041601,0x2700a0a010040a05,0x10040505014034d,0x80a050702c0a02,0x2080a1d02808040c,0x1007005028100440,0x200a04010141605,0x18140500818f008,0xa04e0b140040c9c,0x100500b010140405,0x148015028a28c05,0x538034e02c0605,0x25380302a713401,0x2c164a01a701217,0xa13805028140a05,0x2700a054e2705005,0x1000a4202a71024a,0x1029c0b021002a0b,0x2c160b20011380b,0x2c160b059001c0b,0x2c16400582c5143,0x1080820582c8144,0xa00842059004442,0xa050400a8a29e40,0x2c802814102220b,0x2c9a28059001628,0xa08028200a08028,0x2701628028140a40,0x10939514e5413828,0x2c1628252048481,0x2c160b058a0160b,0xa0162805908840b,0x129020b14108500b,0x140a4740a048442,0x150e05238140a05,0x2c0a05438148e47,0x140a05438140a87,0x148e05028140a05,0x148e0b028148e05,0x148e0b02a1c1605,0x11d1c050291e8a05,0x1e00a0523a3c0a05,0x21c0a474391c1687,0x21c1605438148e05,0x11d0e474391d0e47,0x2c160b4382c1687,0x2d0e0b46a34160b,0x260168746a1c1687,0x140a984c2351a4a,0x40402010144a02,0x1403524e0141402,0x143a05020080a0a,0x200a02028140410,0x80a020290cf008,0x2700c0a028040c27,0x40b49028040206,0xc0a9c4e2b0169c,0x4020502a700627,0x140a01018241203,0x4140100a693401,0x40204008043e01,0x4020a00804020a,0x55801058040c01,0x1402010080c0220,0xc02010b8240201,0x8020000804024a,0x40201008040401,0x1e00208008080205,0x44001008040243,0x140201008153805,0x1f802163f0040201,0xc9472128044a72,0x49403038040e07,0x3c02100081c067e,0x1e40801080041e01,0x12874043c9e00278,0x40e03250047401,0x12802033f01c747e,0x4020100804943a,0xc034b1d528023a,0xc94720180ce472,0x1e4944a39004029a,0xc0603019c89479,0xcf203100040203,0xcf2030b85c2e76,0x40c013c805344a,0x180c01030180206,0x18020a008180201,0x40206008041401,0x40c01030040c06,0x180c06030180206,0x180c0c0082c0206,0x7c2a27080040210,0x1c1209038944e1f,0x40206030180c06,0x180c06030182006,0x3c0206008180c06,0x40c06050040c01,0x180c04008180c05,0x400e01030181201,0x240210038042001,0x180e090481c0210,0x6030180201,0x303002080040210,0x2c1401010280218,0x1c3a05028741618,0x2b404653281c1209,0x60c0603002,0x54c2a0b010600406,0x600c180c0542b54,0xaaab1010083006,0x2036ad0c0087018,0xc0841018]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_5 : List (List Nat) := [[w97,w116,w126,w152,w185,w225,w232],[w97,w118,w126,w152,w185,w203,w225,w232],[w97,w118,w126,w152,w185,w203,w232],[w13,w97,w126,w152,w185,w203,w232],[w97,w126,w152,w203,w220,w225,w232],[w42,w97,w126,w152,w203,w225,w232],[w43,w97,w126,w152,w185,w225,w232],[w47,w97,w126,w152,w185,w203,w225,w232],[w97,w126,w152,w183,w185,w203,w225],[w4,w97,w126,w152,w185,w203,w225],[w97,w126,w152,w185,w201,w203,w225],[w5,w97,w126,w152,w185,w203,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_5 : LevelN true n109_T 8 n109_d8_5 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 512 7 [0x80c00050000c02,0x28040005000040a,0x2050081402,0x20040201008040a,0x18040a050001402,0xc000600aac00,0x2c00060003c000c,0xa02028000802,0x2404090001c0404,0x2000080e00,0x300400060001e00,0x30000c01002ae0c,0x18000080002,0x2030020c014045f,0x17c000500008be08,0x2004000e020001c,0x181405008181002,0x74040502804381d,0x148005028140a02,0x183b58030140a40,0x100a020e804021d,0x741401010280205,0x243a07000003805,0x54d6610038741217,0x141602028300a02,0xa0502814000e,0xa6b2050282cee1d,0x3a02010745205,0x1004050e8740005,0x7005028e00a00,0x1410043c0140802,0x1484050e8144408,0xc8801519568801d,0x1005240190000032,0x134008226a088029,0x1008482411010440,0x56c5205028148042,0x743a0000074521d,0x5743a04005700004,0xa5628221578841d,0xaa0542a00,0x2ae32060000000,0x38640b00030000b,0x57c0029001080082,0x4e8000b14d810400,0xa48429b08a41600,0x16282269340082,0x6c08b121002c442,0x2c822b19084400,0x140a052391c0a04,0xaba028157415,0xa05028140005,0x140a05028140005,0x2e88e00000140a05,0x11c050291d7447,0x140a05238148e05,0x2a005d11c0a47,0x1800000000000,0x11c0b000140005,0x2380165002e8008d,0x1400050002d7566,0x11cba46aeaceba,0x5a11a0058a380a27,0x14001b3c0140a00,0x180a001323c0a05,0x180218030040001,0x1802180c0040218,0x18300103004020f,0x40c01030040c01,0x40200000600006,0x57c3a00008040000,0x1a40010005956e00,0x1802010c0180c00,0x600c0f0c0603018,0x430060c0183006,0x40c010084c1e18,0x6030010c0043006,0x442190c0603001,0x41e0f00adc021d,0x2dcd2b70e8041e69,0x400c06361b00c06,0x18300f0c0802020,0x4040b95c8400c06,0x1b00c6c03080da6d,0x60306c36018d806,0x18d80636018d806,0x1b030060c0600c6c,0x59972b9b01dc306c,0x180c10369b42025,0x1830060c018d86c,0x1b03018030600c18,0x60306c0c060d818,0x1b57210360642018,0x28140a050180cb9,0x603018060600c06,0x60140a05060300b,0x180c06030603010,0x600a180c0600818,0x2430180c01c3018,0x181406050183018,0x280c0a05018140a,0x181406050181406,0x183018030280c0a,0x16c359488804091,0x2442e1748af6ce05,0x1830180303c3006,0x600c18030600c18,0x5c3891100140a91,0x142e05488803817,0x183a01050043006,0x600a27000003a1c,0x1030020e804021d,0x741401010280218,0x241207030184e18,0x603018010740407,0x7416020c0097cbe,0x600c18030603005,0x7404020c0180a06,0x1e0300202860041d,0x1c3022040601004,0x4ce01338040001,0x3c0e010081c0207,0x3c2001078040e01,0x2c40067009e40279,0x400000080000e00,0x438000003c0201,0x2c43a250003c020f,0x19c2067002c4f200,0x40400107804ce07,0x19c1e01078043867,0x5c2e1d339e4ce1c,0x1e40f69078401e17,0x403a07038043a79,0x4087907804f201,0x41204009e0f278,0x1a02e00000241201,0x5c1e170b9a01217,0x5c7a3d04da82e17,0x1a00268008000209,0x41201078240201,0xf4023d0b85c0217,0x40000aa800d001,0x42e010e0000001,0xf401620e8940017,0x80020f009a00168,0x5c021700870d010,0x43a681e9a03868,0xf4023d008741209,0x5c021f1e85c0223,0x28020a00800020a,0x41401078280201,0x28020105004140a,0x300105004140a,0x1c0001008000018,0x28021c000002e00,0x16205128001401,0x430010c0000a05,0x2830180c0603018,0x60140a008280218,0x41e070c0603018,0x141407008042e17,0x641417050040a01,0x40a0a028140a05,0x4140a00814140a,0x602e00000241401,0x40217048603018,0x14200a0b8281e17,0x40001050140a05,0x3c140100828020a,0x281401050041401,0x60001800828020a,0x700000008040000,0x143800050041401,0x43000028140163,0x4300a0c0600218,0x60301805028020a,0x40a0a048043018,0x281401028280205,0x280205]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_6 : List (List Nat) := [[w5,w97,w126,w152,w185,w225],[w97,w126,w152,w155,w185,w225,w232],[w97,w126,w152,w185,w226,w232],[w97,w126,w152,w185,w194,w232],[w97,w126,w152,w185,w225,w233],[w20,w97,w126,w152,w183,w185,w225],[w4,w20,w97,w126,w152,w185,w225],[w87,w97,w126,w152,w185,w225,w232],[w97,w126,w152,w163,w185,w225,w232],[w97,w126,w163,w185,w225,w232],[w91,w97,w126,w185,w225,w232],[w37,w72,w97,w126,w152,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_6 : LevelN true n109_T 8 n109_d8_6 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 512 7 [0x243209048281409,0x401218048643019,0x140a0908040120f,0x28300a048281222,0x141409050241418,0x60423b0c0280a0a,0x16c8220803c1e10,0x60420f0c0884c05,0x884418028603210,0x180c06030880a05,0x180c06030180c06,0x280c06030280c06,0x180c06030180c06,0x180c06030180c06,0x180c15030180c06,0x180c0c0302c0c06,0x9c2a270a0804014,0x1c12090389c4e27,0x181e06030180c06,0x180c06030180c06,0x280c06030180c06,0x180c06080180c06,0x180c04030180c05,0x500e06030181206,0x24136b038802820,0x180e090481c0f6c,0x180c06030140c05,0x180a06028180a06,0x540c05030140c05,0xe17e38078e00c38,0x240e380a8140a15,0x197e06078180e09,0x1c0c090309c0c05,0x26da07078140abf,0x1412050381c4c09,0x180c06060181c06,0x340cc00303c0c06,0x180e06038180806,0x300180f06018180e,0x1c080e068341a04,0x3000c0f0301c1209,0x181206020181a06,0x5b80e04068340807,0x24120703dbc1209,0x180c170305c0c07,0x182e060b8180c06,0x1c0c070305c0c17,0x3c1e10030542a06,0x882a27138544410,0x181e06038241207,0x240c220309c0c10,0x1c4410078880e06,0x240e07080241210,0x1c0207038040e09,0x4e800038044a00,0x1f8740700dac7407,0x3c0e01b501c0e07,0x6da780381c0e01,0x4756e0201c0e07,0xe8023a008e80200,0x1c0207008047401,0x474011d03c0e01,0x1c0007001d0003a,0x1d03a00008040000,0xe80e3a001d03e00,0x7c7420008047407,0x1c0e090381c3a3a,0x24021d008740e07,0xe402011cda41209,0x241239048000009,0x2412090381c0e39,0x1201048240209,0x24023b000240225,0x4483904806d839,0x7c1209048042e09,0x5bc4609048240226,0xe40239008000239,0x240209008240201,0x72011c804720f,0x74000100800003b,0x472001d87c003b,0xe43e3908080020f,0x1804010e8043a1d,0x80c02050081402,0x84a0c03008140a,0x2c180601018300c,0x80802080301802,0x1c0404010140405,0x2012020c8241808,0x81402010400e0c,0x81402050081402,0x8040201028040a,0x81802050081002,0x401802060300418,0x300402b80301802,0x200408060081802,0x1404100c0403010,0x82008040600418,0x201010080080a05,0x181002040082010,0x281418030280c0a,0x280c06050283006,0x280c0a050180c0a,0x181406050181406,0x943018030280c0a,0x6030180c01ae218,0x4020180c030300b,0x5cc0a05b91dc2010,0x2814100b85c2025,0x600c100c0600c0a,0x180a180c0182018,0x5c3018031dc3018,0x603018080603006,0x603006030180c0f,0x6008180c0600a18,0x1c30180c0243018,0x5c2010080140a10,0x142e05080402017,0x60141805094141c,0x280a0a08028200a,0x6014170505c1405,0x40201008062e825,0x404b7602816ea77,0x4030100c0402e17,0x602e183b8600a18,0x402010028142010,0x5c0a10080402e17,0x2c0c06050280c05,0x400c13080181606,0x5c0c27030140c10,0x181406080400c19,0x280c0a030280c0a,0x401406050181406,0x140b773b82c200b,0x4016170b8401778,0x5c2e10080400a05,0x80a17028402010,0x60040b0c02c1401,0x4020605004300c,0x42018128180c06,0x1d920502b242001,0x2c04180c01c1209,0x62e2180c0180418,0xe004020102c0c18,0x1955a08040600418,0x940cad010600465,0x944b79618940c18,0x56ab43018]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_7 : List (List Nat) := [[w72,w97,w118,w126,w152,w185,w232],[w13,w72,w97,w126,w152,w185,w232],[w72,w97,w126,w152,w220,w225,w232],[w97,w126,w152,w169,w185,w225,w232],[w97,w126,w152,w185,w200,w225,w232],[w95,w97,w126,w152,w185,w220,w225,w232],[w95,w97,w126,w152,w183,w185,w225],[w4,w95,w97,w126,w152,w185,w225],[w97,w118,w126,w152,w185,w229,w232],[w97,w122,w126,w152,w185,w225,w232],[w97,w122,w152,w185,w225,w232],[w97,w126,w152,w185,w220,w225,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_7 : LevelN true n109_T 8 n109_d8_7 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 512 7 [0x1dd0404200550440,0x2081840023250440,0x209040b200381682,0x5c9042905902e00c,0x5dc168214a088175,0x888404202090482,0x1dc80c9021084440,0x94803212900ee77,0x2088029200a48025,0x109044d412088082,0xa40a05029008440,0x2099282648a59277,0xa50482212d084c9,0x2090429bc8944a25,0xa50442212090482,0x1085282410a6f482,0x2088442412090429,0x140a05028148e82,0x140a47238140a47,0x15740502ae90405,0x140a05028140a05,0x148e050291c0a05,0x11c18050291c1605,0x148f76b98157405,0x2380a05bc02c0aba,0x140a47470140a47,0x11d74470291c0a78,0x140a47028148eba,0x2e88e05238151c05,0x2391c8e472e84a25,0x5ed1cba472351a8e,0x239748d5d2391cba,0x51c8e46a351c8e,0x430010c0043018,0x183006008603006,0x43001030180213,0x603001080600218,0x43006008180206,0x40206008043006,0x180206008180206,0x183018030040c01,0x2def47712804037c,0x40d26908096f6b7,0x600c18030403018,0x2dc02770c0183006,0x43269008402001,0x180c065b9a56e10,0x180c06030180c06,0x180c06050180c06,0x180c06030180c0a,0x180c06030180c06,0x180c06030180c06,0x300c06028180a06,0x140a0d029dc180e,0x180e090481c0a05,0x180c06030180c06,0x180c05030180c06,0x180a06030180c06,0x140c06030140c06,0x180c06050180c06,0x140a05030180c05,0x5f81209be81c0a05,0x40c05028140a07,0x40206008180200,0x180201030040206,0x181401030041401,0x40c01030040c01,0x40200000300006,0x140205008300000,0x140a00068141600,0x40c00048000e00,0x40c063b880020f,0x140c77028180205,0x40e06048180a06,0x40a01028140c06,0x41e090083c0e05,0x40a05028040a05,0x140210038140a0a,0x140a010c8240a05,0xc06030140a05,0x180c06030199600,0x403a060083c0206,0x80a01030180c02,0x402050e8180c01,0x180c06080183206,0x74020a010280406,0x741c020e8080206,0x740c1d030180c27,0x5fcc01d300740c06,0x1c0e1d010140a02,0x1c7407048203a08,0x1c74253c81c7407,0xeafa3a038e8f479,0x1cf2071d1f87407,0x1e40e3a039e40e3a,0x1cf2103c81c740f,0xe874791d1e47404,0xe8f23a3c8e8743a,0xe8f0073c9e47479,0xe8e67a1d01cf207,0x743a730381c0e07,0x74f4793c8103acd,0xe83a3a038e80e3a,0x1c0e1d1d1e474cd,0x1e43a073c9e40e09,0x201208048203a79,0xe4103d040241009,0x201208040201008,0x2410080381c0e39,0x2012091c8241008,0x3041009040941009,0xe41208bf0e41208,0x24100f1e8241024,0xf4101704820203d,0xe472391c8e41039,0xe446091e8f4723d,0xe410c1040241009,0x204608668203a08,0xe6fe1d1c8218208,0x2010391e820eecd,0x340406010207a3d,0xe00402088340c02,0x80438138087002,0x1000546200088015,0x1000404020088002,0x340405028088002,0x341a02148340580,0x8700d012fc1a02,0xe0040d3c0081a42,0x87002148e0040e,0x2c05121c0300438,0x81c38058081802,0x7c5381149e00442,0x816401c1001602,0x2080478149085382,0x1e306021c1007040,0x100478131088452,0x80840110084440,0x18040d060280406,0x28040c01028040c,0x28040e0609c040c,0xa8e0a010282a02,0x8040c01028040a,0x81402040080438,0xb080c03008140a,0x3c180c01018300c,0x101802080301802,0x80c0c01014040d,0x64120c0401c0404,0x82007060201202,0x60300c010381818,0x301802070301802,0x14051226030041f,0x898020d0141802,0x1e010170105c1078,0xe00a020f8630a18,0x1e010080c0300418,0x1e00438028141802,0x200478130201052,0x384e12050301002,0x520141805068300a,0x289a050509c141f,0x282e0a0b8289a05,0x330e0c0c0330c18,0x1309a0502c48981f,0x6310780b8982e78,0x6034050c07c3189,0x130f0180b863144c,0x630f04c0d0140b8b,0x5c0a783c0982e17,0x4f8180089c0205,0x44e01008040201,0x43a01050040201,0x380201010040201,0x4038900e143f81,0x40201030780200,0x4c02060c0600218,0x4038d008600201,0x40201008040201,0x340401289a40201,0x40201028140201,0x28020105004038e,0x4f0070083c0201,0x4002060085c1201,0x43201]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_8 : List (List Nat) := [[w47,w97,w126,w152,w185,w229,w232],[w48,w97,w126,w152,w185,w225,w232],[w97,w126,w152,w181,w185,w229,w232],[w32,w97,w126,w152,w185,w225,w232],[w97,w126,w152,w183,w185,w225,w229],[w97,w126,w152,w153,w185,w225,w232],[w97,w126,w152,w185,w186,w225,w232],[w12,w97,w126,w152,w185,w220,w225,w232],[w12,w97,w126,w152,w183,w185,w225],[w76,w97,w126,w152,w185,w220,w225,w232],[w76,w97,w126,w152,w183,w185,w225],[w4,w76,w97,w126,w152,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_8 : LevelN true n109_T 8 n109_d8_8 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 512 7 [0x3404020c0080c02,0x80402068082206,0x341a020c0143038,0x80c06012fc1a02,0x83002011e004d5,0x2f804be0c0080427,0x6004be012f80418,0x6004be012f80418,0x83e02070080c02,0x8300201628300c,0x600c78013540418,0x197cbe030083006,0x2f80418030600c02,0x99aad5c79e004be,0x1804be012f80478,0x81402068283002,0x83002060080c18,0x8140a05060040b,0x60300f010603010,0x80c020c0080802,0x2404180c01c0406,0x80402010083018,0x60140a010281418,0x80402050081402,0x60040a010280402,0x83e026b0080c02,0x5c0402138080582,0x600d8d0c018f002,0x83006028600418,0x140a020c0183006,0x1e04c170be40f002,0x2140202028080a02,0x8021c010050a02,0x1804010300a9201,0x100201008040201,0x2140401010040404,0xe00402068094a02,0x3004bf008040402,0x7c040c00807161f,0x6441a023c0094802,0x2fc02015283404a5,0x29548a5010040202,0x7c1a02028140a78,0x3c02013c0094802,0x29002bf3c03c0201,0x402020080802bf,0x18020a008280206,0x1601058001801,0x3c021f10018020c,0x10020a050040c18,0x80c01088141e02,0x241e1703804080f,0x400e0f3c0240219,0x80202008000202,0x280201050040201,0x80202008080202,0x40000010000401,0x7c0400c18080001,0x43000010000400,0x600418028084001,0x14020f011e03017,0x41e78008141e05,0x140405010041e17,0x19c027a039e80207,0x40f4a0099c027f,0x1e40201008040207,0x4f001039e4f007,0x1cce753d19cf004,0x2fc02013a81cf078,0x1e0f0783c9e4a478,0x1e0027800e30f052,0x19cf0670d9e04a78,0x1e4cebf00804ce07,0x4fc67c79e0ce78,0x5c2f90339e00278,0x1c0e783c9e40e17,0x1e0f07803804f001,0x4002013c1e402bf,0x1e41e013c004f001,0x180c06030180e07,0x180c06030180c06,0x181406068180c06,0x180c06030280c06,0x180c06030180c06,0x180c06030180c06,0x300c0b030180c06,0x2003e38458e00c06,0x240e80138140a15,0x180c06030180e09,0x180c05030180c06,0x180c06030180c06,0x182006030181e06,0x100c06030280c06,0x180c06048180c06,0x6480e80028150007,0x240a07038981209,0x40c01000040c05,0x180201030040206,0x18020a008180201,0x180206008181401,0x7000030040c01,0x3e000083c0200,0x2c000c0082c020c,0x1c001f028002a1d,0x41e01030001200,0x41e01030183e20,0x740c050307c4006,0x180c01038181206,0x1c020502814021d,0x41e0900e4c0e0f,0x140a0a008103a07,0x420070781c0801,0x1c02190483c1209,0x180c06028240a07,0x180c06031780000,0x400c01078040c06,0x3c0206030180410,0x72b94030180202,0x199610030640c01,0x180c06030700c06,0x6581402050180c02,0x38041d008040c05,0x180c060f9781c02,0x1803e06033600cd8,0x80a0501144c01f,0x2412510481c0e1f,0x1c0e3a0381c7407,0x1c74740381c7425,0xe8fc3a038eb243a,0x1c0e071d01c0e07,0xeb260f0381c0e3a,0x1cf2100801c0e07,0x1e40e3a3d1e47478,0xea963a1d0e80e3a,0x1e474791d1e47479,0x1e00e79039e40e3a,0x1c0e071d1d4f43a,0x1d0f0d83a87cea07,0xe80e3a3c1e0f279,0x1e474d81d07c7407,0x1e40e090381cf03a,0x4f0793c9e00e79,0x40227008000201,0x4260600804f818,0x41401008040201,0x4020a008041e01,0x400219008180227,0x40201008040201,0x4041d008040201,0x40206138741c01,0x402180c0043001,0x65cd201008040201,0x140a01008100401,0x2002010201c0201,0x1002783c0040217,0x4f404020044a04,0x1f8ce04009fcce04,0x1c0801020100e01,0x10020f008100207,0x40e07039e42001,0x1c02670099c0207,0x40201008040e01,0x1e00e793c0040e79,0x100807339ccf467,0x103ac000804e607,0x19c08670e9e8f279,0x1e4cec000804ce07,0x5c2e1702074ce7f,0x4081d3c1e4f207,0x5c1009008058079,0x402080b8041208,0x5c1008040201009,0x2010040b85cd008,0x5c02170b8041008,0x582080b8044a08,0x90d0170098cd017,0x42e01078042e01,0x240208048241010,0x4020134004d001,0xf42e01048200201,0x20d008608204609,0x201023043000201,0x3000397009a010c1,0x8c1068318f41077,0x2c01e8044608]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_9 : List (List Nat) := [[w97,w126,w140,w152,w185,w225,w232],[w97,w126,w152,w185,w204,w225,w232],[w97,w104,w126,w152,w185,w225,w232],[w97,w126,w152,w185,w189,w225,w232],[w17,w97,w126,w152,w185,w225,w232],[w37,w97,w118,w152,w185,w225,w232],[w37,w97,w118,w152,w185,w232],[w37,w97,w126,w152,w185,w220,w225,w232],[w37,w42,w97,w126,w152,w185,w225,w232],[w4,w37,w97,w126,w152,w185,w225],[w97,w126,w143,w152,w185,w225,w232],[w97,w126,w152,w172,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_9 : LevelN true n109_T 8 n109_d8_9 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 512 7 [0x41401010040c02,0x4040103008140a,0x4040100804020a,0x8020200818040a,0x28020a008180401,0x180406030080c02,0x54040b008040406,0x82e02010140402,0x18040a008180417,0x41401030041401,0x280206010280206,0x40c02050040c02,0x40c0a00818040a,0x180406030080c01,0x40a01010180c06,0x802170b8042c17,0x40001030140405,0x600201008180206,0x280206008600201,0x180206050040c01,0xc01030040c01,0x30020106000000b,0x30020b008300000,0x7818000f0741600,0x180c00060001800,0x40c06100180201,0xe00c1010018020f,0x594066c8183a06,0xe03a38008740c06,0x3c1e0f0083c1e01,0x1402040e8044221,0x1c1e0f020040a1d,0x64120f078240210,0x4701d1c0740e01,0x4040105808140a,0x4300205004040a,0x280202008040201,0x40401010040a02,0x40c02050041602,0x60040a00818040a,0x41401080041401,0x28020501028020f,0x40e02050040a02,0x60040a00824040a,0x81601008080c02,0x5c040202808040b,0x83001008182e02,0x600c18030080c18,0x49417008140202,0x140405010042e17,0x2c022000800020b,0x180201008040201,0x741401030041401,0x58a01568047001,0x416000002c0020,0x2c020b000001601,0x161d058000c01,0x160005800160b,0x8016200082c0220,0x2c40060082c0206,0x8016200e8801620,0x74021d05830020b,0x41e0f0083c1e01,0x40a1d02804081d,0x2402100382c1604,0x740e010c824160b,0x280206008e03a38,0x301800030041401,0x4160b008941820,0x100405008140404,0x43209060200e01,0x40410038301009,0x40202008080200,0x40401010040201,0x80002008080202,0x300400008040000,0x80002000300400,0x300420008044000,0x95a08040800420,0x20020f078043a01,0x8100204008020f,0x8042701008040c,0x1804050104cc80b,0x2c040b0125c180b,0x30040505808c802,0x81002320083405,0xb30640c0080408,0x2c0427010600464,0x8c8026180aa602,0x200464010e00438,0x8c864030095c02,0x190046401018c864,0x8c80801190c802,0x9860bcc82cc808,0x190040b320e0c864,0x190c8025702010ae,0x6d5c64010e0c838,0x20c802576681008,0x1341838041900438,0x66c16642682c180b,0x301c0e05990340c,0x2c180b0602c180b,0x2cc99e0ae773864,0x5e42b540a82c2b2a,0x6833e640d8550215,0x68cc9a2326841664,0x2c361b326910264,0x204168105e9817a5,0x1837a740a04361b,0x6030180201,0x2c1601058041610,0x2c020b06040040b,0x74160b058300202,0x2c320b080743e0b,0x830182f02c3018,0x180000030600418,0x2c1602058335002,0x18160bd2e64160b,0x2b416ad05ab40c0b,0x844221108780c06,0x6d5a1e010e07002,0x4004ad108204208,0x30400205880160c,0x1830180302c160b,0x8016100582c0c06,0x2cd60b0582c400b,0x816ad05840d61f,0x2c1620010083018,0x1816ad06008400b,0x215a021c0e00406,0x60172b0c0615a08,0x30c16060582c0c18,0x2c0cad0302c17a6,0x24102156ab55aad,0x204208048204208,0x204208040ec1021,0x1c01021108204208,0x2010080d8855a21,0x5c1017380241008,0x94e024120201270,0x3c100f380401025,0x203e08118202070,0x1c036700408c101f,0x2b4e03b109c24008,0x20c462042b47755,0x904a70129c04808,0x668360838020e008,0x1c036080d82011a7,0x1881021569c04221,0x81062310201070,0x28020a00800020c,0x40020101004040a,0x280202050040201,0x40401010040a02,0x1401050041800,0x40000010000406,0x1404000a8080001,0x180400010000400,0x414010c0081401,0x280206008280210,0x40a02050040a02,0x24040a0081c040a,0x83001008601401,0x6030180c0083018,0x42017008140202,0x140405010042e17,0x4b8380b06000000c,0x2800060e02c381c,0x10056a40c00,0x40200c1c0e01810,0x3016000602c2010,0x30000b000300000,0x300000000000c00,0x18000f030001e,0x40160c06030000c,0xe0700b080400000,0x40161005830700b,0xc00078002000,0x14700500010180b,0x401200038400800,0x70000601c0009,0x300010080002010,0xe01838]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_10 : List (List Nat) := [[w97,w101,w126,w152,w185,w225,w232],[w97,w126,w152,w156,w185,w225,w232],[w23,w97,w126,w152,w185,w225,w234],[w97,w126,w152,w185,w225,w234],[w4,w23,w97,w126,w152,w185,w225],[w97,w126,w144,w152,w185,w225,w232],[w126,w144,w152,w185,w225,w232],[w53,w126,w152,w185,w225,w232],[w97,w126,w152,w174,w185,w225,w232],[w97,w126,w152,w185,w205,w225,w232],[w97,w126,w152,w185,w225,w240],[w13,w97,w118,w152,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_10 : LevelN true n109_T 8 n109_d8_10 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 512 7 [0x8020c010281401,0x40202008081401,0x40401078041401,0x8020200814040a,0x18040a008300401,0x81401030081401,0x280206008280218,0x40a02050041e01,0x1c040a00814040a,0x81401048081401,0x38c0201010600418,0x80405010084a02,0x6002010c05c0417,0x603018010603002,0x942e01028040418,0x80a020085c2e01,0x4bc400c0582c1805,0x9414250308040bd,0x3904020720284006,0x395cae4060e0700c,0x80180b0583040e4,0x80180c0582c1820,0x94180b100801806,0x30160c05894180b,0x3c402006030400b,0x304038100801e20,0x800c2072081ca20,0x1040101003c400b,0x80080c028800a38,0x1dc80910025ca07,0x804ae4100e0400c,0xe01838060804ae4,0x42e010b8041201,0x801801060300009,0x300225100300225,0x30020c01088020f,0x82010060204402,0x40401010040001,0x80202008040201,0x401010040401,0x1801060000002,0x300400060081e0c,0x44000010000400,0x800420060084001,0x43a01010641008,0x8020f040041e0f,0x5c1217048200408,0x242e090b8242e09,0x2412170485c1217,0x304a0c128301209,0x30181b11040180f,0x402009048304426,0x887038110401e0f,0xe070220c8241219,0x3c2009048402022,0x3c2008110241222,0x101000804101b,0x3c4008080201000,0x41008040201e10,0x2402170085c0209,0x94400f008401e00,0x3c1e01128801e01,0x201e010f8204601,0x44001000041023,0x20020100804021c,0x100004004c401,0x3c2000078041e00,0x800025040004a08,0x1881010100041e01,0x8021d008201020,0x38140205004180a,0x8140a00828020e,0x280218010280218,0x42a0105004ee01,0x8140102828040a,0x5c040a008540a0a,0x814010b8081401,0x28020a00848140c,0x83018010280c02,0x8ee01008083018,0x5c040202808040d,0x81401030082e02,0x280210008280218,0x141402050041e01,0x40c0a01028020d,0x24040a0081c040a,0x83001008601401,0x603018010603018,0x140a01068083018,0x42e17009482e01,0x28240c028080a02,0x301c0e0c0381c0a,0x10ee0c070303198,0x5c0804070140a0d,0x1dc1418050600817,0x14140d0282b540a,0x6014170505c1415,0x6358050c1dc31ab,0x1008180b8601a04,0x1480804d68140a0d,0x5c0a04026b82e17,0x180c0c030380c05,0x18ee060e0180c06,0x1c0c0d02018220d,0x300c0c070180e06,0x341a0d021dc180e,0x180e090481c080e,0x100c0d031dc0daf,0x341a04038181206,0x1f600904b800e04,0x2c160c038241207,0x184e0b1389c160c,0x9c15b20309c15b1,0x37000d021dc4f58,0x2c0822110101a04,0x30180b0602c160c,0x300c0b02830160b,0x341a0d0202c180b,0x10082205810080e,0x6d417b4d982c0804,0x2c1a0d020340877,0x1dc080b110100804,0x40ee0fdb83f6c10,0x340a0d068101a04,0x880e04020100c0b,0x340807020244409,0x6e044222c810080d,0x41804020100804,0x402ed008800200,0x280206008040201,0x34021d050040c01,0x4001110040801,0x30020106000000c,0x14020b008300000,0x381a00068741600,0x44000110000800,0x40c203b880020f,0x34407710018020f,0x40820110803a20,0x740204068740804,0x88020f02010020f,0x41a0406874020f,0x1008010283c3a05,0x3c4409008400e0f,0x74081d038043209,0x5c12170485c1204,0x242e090b8242e09,0x2412090485c1217,0x30320c070301c0c,0x101c0d068340819,0x643219020241204,0x240804068340819,0x10080d068100809,0x340804080241210,0x149a050c8101209,0x141a0e068380a05,0x7c0a270d0141c27,0x10f0053c0143e05,0x144e05068341a05,0x1e00a270287c0a27,0x34080d020144405,0x340878068101a04,0x7c4fb90f834f004,0x8836783c0884478,0x1e04c22]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_11 : List (List Nat) := [[w97,w118,w126,w152,w185,w220,w225,w232],[w26,w97,w118,w126,w152,w185,w225,w232],[w97,w118,w126,w152,w185,w230,w232],[w14,w97,w118,w126,w152,w185,w232],[w97,w118,w126,w152,w185,w231,w232],[w15,w97,w118,w126,w152,w185,w232],[w4,w97,w118,w126,w152,w185,w225],[w97,w118,w126,w144,w152,w185,w232],[w118,w126,w144,w152,w185,w232],[w53,w118,w126,w152,w185,w232],[w97,w118,w126,w152,w174,w185,w232],[w55,w97,w118,w126,w152,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_11 : LevelN true n109_T 8 n109_d8_11 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 512 7 [0x6bc3a06d58740206,0x1dc3a5e2f09c4e01,0x17b021d028080a02,0x6d3661d0307c3a1d,0x43a1d098183a1d,0x7404100e874020f,0x100202078043a04,0x743a00006e83a1d,0x32c20100e8743219,0x74000b010740599,0x743a0b006e43acb,0x7417bb0e874d61d,0x74001d000743a1d,0x10041dde2e03a1d,0x70050e8e00a00,0x7410043c0740802,0x2083ab40e9e04408,0x180401010140a02,0x740c1d00ef43a1d,0x741c0b0e8080802,0x743aec0e830041d,0x70050e8100400,0x74f004010741605,0x1808780e8204408,0x40c1d030603a01,0xa052281382c5028,0x6d4161d0182c3a29,0x4021d0300c3a1d,0x64321d01800001d,0x160b0800c3a1d,0x743a0013874161d,0x743a28058a03a0b,0x2d03a1d0e8003a00,0x6b01a1802811041d,0x14700c0c0141a0d,0x144e05058144e0b,0x149a050289c0a1f,0x14f01a028e00a38,0x180805028140a22,0x101a0403034080d,0x340878058341a0d,0x2c1c0b05834f004,0x30160c058301638,0x1418050282c0a0c,0x1e0440b3c02c161a,0x1008040f82f760b,0x1504383c02c4478,0x164f1be1c0e00a38,0x1408783c0984422,0x2c500402888f022,0x349a28058a03428,0x2c160b058a01a0b,0x66c160b0582c500e,0x6fc160b140100828,0x1e008284102c1628,0xa450043c02c5022,0xa4502814834500d,0xa05028140a45028,0xa05228148a05228,0x2c1a28028140a29,0x34080d020a01a04,0xa01a78020340878,0x2c16280582c160b,0xa0f00b059e0160b,0x1e0500b1402c500b,0x74f08111089b678,0xe01805068341a05,0x9c0a270289c0000,0x1dc0a05000010405,0x1e0ee051c0007000,0x740a05028144405,0xd0e8343a0d,0x10f03806874201d,0x38000c069e03a0d,0x700c,0x1800058001800,0x1040011000f00b,0x7000058e10400,0x1e044223c1dc700b,0x8800773c0100800,0x36041c1e00077,0x1001c0110e0f022,0x1470050d0147005,0x741805068e03a4d,0x2c0a0c0e82c0a0b,0x74161d1c017821d,0x144478020140804,0x340a050e810f022,0xe01805028341bad,0x9c0a27028947005,0x14f0050e8150405,0x343a05028140a22,0x343a0f0e8741a1d,0x34f01d06810f01d,0x30703806094700c,0x1e044223c0e03a1d,0x884478410743a82,0x1e104220ea08f078,0x201208110204408,0x404609047084622,0x201008040204608,0x200804020881022,0x8c1022040881023,0x8f5c230b88c1208,0x18c1017046c04609,0xee603b043044a25,0x8c10820e8750481,0x2046081d88c4c23,0x237023118203e23,0x3c3a23040904623,0x8c4608080744608,0x204b9a043044a08,0x20462504208101d,0x7504230409846c1,0x8c46083ba083bbc,0x8c1023042044626,0x8460841074ee1d,0x82a0d26808080d,0x380513061340404,0x81802070381c02,0xa62400a8080804,0x56880770153c8015,0x10008023b9002a02,0x140404200880422,0x70c1a02268340405,0x81a0d010a41a02,0x10040d2100b880d,0x2c0512e2830040d,0x81c0e058081802,0x380429ce0081c0e,0x8080221008ee02,0x2c81c6014cc800b,0x1038e02ae1010402,0x880422200100482,0xa4ee29e40a40840,0x1088452020105242,0x341a0e0683409c9,0x341a04e50340815,0x13960d020341a04,0x730180d020101a04,0x381c0c07038180e,0x1dc180e0603b3a0c,0x73f9dcd020884404,0x880877e9744efd0,0x10efd4e99dc0822,0x884452020104422,0x134180d0a83409d5,0x1342a4d060381c0e,0x88087726854ee15,0x34080e068340822,0x101a04068101a04,0x38180d020101a04,0x301c0c07678180e,0x758ee04110880877,0x10082211010efd7,0x340804ec08844e0,0x34080d06f281bc3,0x2c180e0582e280c,0x4cfb24d7782ddf32,0x3beb677edf689aef,0x341a04110880877,0x34080406810080e,0x101a04058341a0b,0x34080406810080d,0x67c180b0702c180b,0x38160b0603017a0,0x2c161aee030180e,0x88160405830160c,0x77bba0b020100804,0x101622021dfbe0b,0x1dfc7e2f0f810477,0x884422110100882,0x79044222c8100804,0x2c51e51402c5004,0x2c500d058349a28,0x2c16280702c160b,0xa008041466c160b,0x208160b14798160b,0x1016281102c0828,0xa41a28068a45004,0xa05228140a45028,0xa45029140a05028,0x2c1a0d148a05228,0x340804058340828,0x340804068101a04,0x2c160b140340804,0x2c1628d082c160b,0xa0080b05810160b,0x2c500b058a3ce0b,0x20444226d8100828,4]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_12 : List (List Nat) := [[w97,w118,w126,w152,w185,w205,w232],[w59,w97,w118,w126,w152,w185,w232],[w97,w118,w126,w152,w185,w240],[w97,w118,w126,w146,w152,w185,w232],[w97,w118,w126,w152,w185,w220,w232],[w26,w97,w118,w126,w152,w185,w232],[w42,w97,w118,w126,w152,w185,w232],[w4,w97,w118,w126,w152,w185],[w13,w97,w126,w152,w185,w220,w225,w232],[w13,w97,w126,w146,w152,w185,w232],[w13,w97,w126,w152,w185,w220,w232],[w13,w26,w97,w126,w152,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_12 : LevelN true n109_T 8 n109_d8_12 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 1024 6 [0x740d0340d0341d,0x300e000004540c,0x82540ed4d4ed,0x570001dc7720800,0x88041dc7713400,0x740e0340d01022,0x34040740d0740d,0x341d2081d01000,0x101d0340407482,0x6880c038000300d,0x30000000c00000,0xb0000c00000,0x88000100b0000c,0x208007a00020800,0x1e10000b1dc77,0x8822010771dc0b,0x1dc040100400004,0x1dc040007708800,0x1dc220880006c04,0x20882010007a422,0x1341d208827a81d,0x740c0300d2081d,0x2080c0740b2080b,0x7482209eb0740b,0x20804010040740b,0x208220881d06c04,0x341d0101d7b022,0x740d035cb035c4,0x9425094320300d,0x209510c9360c80c,0x8822010820741d,0x341d2380d03404,0x2081d0101d0341d,0x34040740d0101d,0x94250300d0101d,0x740c0302568c0c,0x8822010820301d,0x2081d7b41d20804,0x10040882201082,0x101d2082207482,0x30040340d0340d,0x3e80c0380e03916,0x3e95e2d0813e937,0x340408822010b4,0x3404034040380d,0x34040340403404,0x6900c0380e0301b,0x10b40300e0300e,0x205ee2d00408822,0x100408822010b4,0xa0047b022089ef,0xa0291dc281dc29,0xa0290a0280a428,0xa04d0a1f00a00b,0xa0280a0280a00b,0xa0290a0290a029,0x102802c1f02c29,0x2c28010ec1dc0b,0x208ec0a0ec02c28,0x3b0b4208ec208ec,0x2c0b02c2820882,0x7c40b02c0b0380b,0x2c0b02c2802c28,0x2c0b02c0b0a00b,0x2c2802c0b02c0b,0x10282080b02c0b,0x100b02c280880b,0x2c0b0a08202c0b,0x2080b0a00b0a00b,0x74822088220882,0x1781d7585e74dc8,0x2c5e0780000117,0x2080b1785e4e05e,0x1797a2080057c00,0x7c84d0013a0004d,0x32c822d0b4209f3,0x75de7741d079b9,0x1e80001d79c0b,0x784000101d7b41d,0x2d01d7d01d01000,0xb07882075ee,0x1a502c1e,0x2c000300000000,0x8202c0003000,0x8202c0b000b4,0x20882208822080b,0x2c002080b2d00b,0x208810001e2080b,0x7882001f6205f5,0x7dcb40880006c04,0x2c00010007e022,0x1342802c007e428,0x2c007e81d01000,0x2c0002c000101d,0x2c0002c000380b,0xb02c287ec0b,0x2c0b010000780b,0x2c0b02c007f022,0xa1d40a42806c04,0xa0280a5d7,0xa02802c280a428,0xa400000280a095,0x9c0b0a4280a428,0xa01d77c0b0a00b,0x741d000000740b,0xa0fd2081d204b4,0x2c0b02c00,0x2c0002c0000000,0x2c0b0000b0a000,0x2c2802c282080b,0x81208003f482,0x208827f48220882,0x1dc820106b13482,0x30820106b20882,0x308202c0b02c0b,0x2c0b02c1e20882,0x88820888201082,0x1dc771dc6b01082,0x2c0b0c8251ac77,0x2c324e40b09425,0x208822096020882,0x7c1f2088220882,0x1ac0b1ac771ac8e,0x1ac822086b1dc82,0x2c822086b2d082,0x2080b6980b0940b,0x2080b2080b2080b,0x2c822080b02c0b,0x2080b2080b2080b,0x208822088220882,0x89ff088827f882,0x7b0228002208c3b,0x88250882508823,0x6c1b2088108881,0x8dd80edd572423,0xec1b094254603b,0x588822043b4f03b,0x8c26098c12083b,0x8c7708c8108de4,0x69c1b06c2520482,0x208820942520825,0x19fe208817d9f5,0x181d0740600401,0x4010400607c27,0x41f0141f00810,0x32c1f014010080f,0x6419040000000e,0x8b72dc2709c10,0x7c1f09c0500805,0x32c0b0080b00827,0x2c1d000006e41d,0x2c8e2388e02c8e,0x2380b02c2702c1f,0x7c1f07c0023800,0xd008cb1441f,0x50141f01405,0x20781e01f03402,0x23c8e1e02602051,0x21cba2e8872388f,0x2c0521c0b07c0b,0x21c0b21c0502c1f,0x2388e2388702c0b,0x21c8e2388e2388e,0x21c0b21cba21cba,0x21c0521c2721c05,0x21cba21c8721c87,0x21cba21cba21cba,0x21c0b02c0b02c0b,0x2c8702c0b21c0b,0x2c0b02c0b02c0b,0x2c0b02c0b21c0b,0x21c8e02c7821c8e,0x2380b02c7802c0b,0x2c8702c0b02c87,0x2388e2388e02c87,0x9c1f09c1f2388e,0x7c2702c1e6e4cb,0x7c8e000002380b,0x32c050000e00005,0x9c8e23c8f2380e,0x9c5e02c5e00000,0x594002380b17827,0x2709d7b23800,0x238058042700005,0x2c0002c8e23c8f,0,0xc0000b0000c,0x2c0023c002380b,0x2388e02c002380b,0x2c8f02c8e2388e,0x788e02c0b0008e,0x80c988088e26000,0x1b1e01e23800,0x2623e0423c8f,0x2c2702c0500078,0x2e8ba21c0b00005,0x2c8702c2702c87,0x238000008e21c0b,0x2c002388f23c8e,0x9c870140001487,0x2c0002c0002c00,0xb02c8702c00,0x2c0b1e0000780b,0x2c0b02c000988f,0x2e8000008706c78,0x21c2721c8702c87,0x2e8872e80000087,0xb000872e887,0xb0000000000,0x2c0002c870000b,0x21c0b21c8e02c0b,0x2608e000fd2380b,0]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_13 : List (List Nat) := [[w13,w42,w97,w126,w152,w185,w232],[w4,w13,w97,w126,w152,w185],[w97,w126,w152,w166,w185,w225,w232],[w38,w97,w126,w152,w185,w225,w232],[w94,w97,w126,w152,w185,w220,w225,w232],[w75,w97,w126,w152,w185,w220,w225,w232],[w75,w97,w126,w152,w185,w225,w232],[w97,w117,w126,w152,w185,w220,w225,w232],[w97,w117,w126,w152,w185,w225,w232],[w97,w126,w152,w185,w220,w225,w230,w232],[w47,w97,w126,w152,w185,w220,w225,w232],[w97,w126,w152,w183,w185,w220,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_13 : LevelN true n109_T 8 n109_d8_13 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 1024 6 [0x148e07c8e0148e,0x7c1f07c1f2388e,0x7c1f02c8207c1f,0x2388e2388e2380b,0x2388e2388e2388e,0x238272380523805,0x2380b02c0b02c0c,0x2c0b0788e2380c,0x2388e238782380b,0x2c0b094782388e,0x2380b09c2702c25,0x2388e2388e5988e,0x2c0b02c8e2388e,0x2380b2380b2380b,0x2380b02c0b2380b,0x2380b2380b02c8e,0x2388e2388e2380b,0x2388e8148e2388e,0x238262381f2381f,0x948e098252383b,0x238982389823826,0x3041f3041f06c26,0x7cc107c1b098c1,0xec8e07c1f238c1,0xed3d0ec3b09425,0x2608e0ed6823898,0x94252382506c25,0x2389880e022388e,0x28010280102a05,0x40a0040a00406,0x401018010280a,0x40a0040a02801,0x2801028010180a,0x180a0180601806,0x180a0280102801,0x7c00502c0100410,0x5c170140501405,0x28010180a05c17,0x4060180a02801,0x18060180600406,0x18060180601806,0x18010280101801,0x28010180a02801,0x180a028010180a,0x28010180a02801,0x40170040500405,0x14050041705c01,0x28020180201405,0x18020180202802,0x80b02c0600806,0x2c0c008060180b,0x80b02c0c0080b,0x8050080500804,0x8090200700804,0x60020080702009,0x8060081800802,0x8180081800806,0x8080080200802,0x180202c0600818,0x2c0202c0c00806,0x9f10300b0080b,0x300202c0202c02,0x2c0602c0800808,0x80602c0202c06,0x300202c0802006,0x2008040100080c,0x20020200204010,0x4000040600401,0x18010041c01801,0x3c010040100410,0x4010600100401,0x1801018010180a,0x4010180101801,0x4010700600401,0x3c01004010040f,0x18010040600401,0x9c5e0540100402,0x4060040100406,0x180010040100401,0x40109c0100a06,0x24090040101c07,0x4000040100401,0x4100600100607,0x60010041c01801,0x4010180100401,0x740107c0101801,0x51b0400106401,0x5400600100401,0x4010040106001,0x40f0040102801,0x7c85e0040182196,0x60010040101a01,0x4010040100401,0x4050060a82469,0x5c010060b26801,0x40a0280100417,0x280a0040b0280a,0x600a0280a0040c,0x180a0280a00410,0x280103c0102801,0x140a0280101801,0x28010140a02801,0x1c0a028010240a,0x2801028014700a,0x280a028010280a,0x40a0040100418,0x280a0040a0040f,0x40a0040a00405,0x49a0181806006,0x14057cc0526801,0x5c1705c1701405,0x60060600100406,0x60060600606006,0x830170040500405,0x14050041705c01,0x4000040601405,0x25f0001785e,0x60040182000,0x10040000010,0x7c000740b00000,0x640004000,0x3c0100001005a8,0xc00400,0xca000000000b,0x388000000000000,0xe00000a0d,0x8380800000078ca,0xa0000600800,0x80a00806,0x80b0093e00802,0x802008ca00000,0xca0080800802,0x4000018020300c,0x30000180003002,0x2c000180003c00,0x14020140001002,0x240001c0201000,0x201c0002402,0xc0081e,0x30020000c0000f,0x20000c00800,0x328000000b00002,0x200b0080b03002,0xc0000232808,0x20f02000078ca,0x9c270200202002,0x60060600606018,0x4060040606018,0x2c0c02c0c09ccb,0x1f0021007dbb,0x411044100641006,0x741d0740607406,0x7c1001806348d2,0x3c1f0041000410,0x8442107c1f07c1f,0x140507c0503404,0x14010340d04004,0x10010140504005,0x84221e07807c04,0x40060187808422,0x41d0181006419,0x76130181d00612,0x741f0742700000,0x741d0040f0041d,0x4050101d00810,0x741d0100100805,0x74190740601810,0x8180602709c10,0x8180601800818,0x18270740b0081d,0x181d1ac1d0181d,0x74060181d0181d,0x81d084b80741d,0x8270141d01404,0x201d020041e01d,0x4000041c1e022,0x41c0700107020,0x4010041000410,0x1c01040010040f,0x8300101c0103c01,0x200041f0041d,0x10000100001e,0x78000000100400,0x940003c0103c01,0x1e07c000781d,0x40200402004020,0x800f0800f0040f,0x742007c2003c10,0x400f0840f0400f,0x74100401d0840f,0x74010740f03c01,0x74780040407401,0x400478]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_14 : List (List Nat) := [[w4,w97,w126,w152,w185,w220,w225],[w4,w97,w126,w152,w220,w225],[w97,w126,w152,w185,w213,w220,w225,w232],[w16,w97,w126,w152,w185,w220,w225,w232],[w97,w126,w152,w185,w218,w220,w225],[w7,w97,w126,w152,w185,w220,w225],[w7,w97,w126,w152,w185,w225],[w97,w102,w126,w152,w185,w225,w232],[w97,w115,w126,w152,w185,w225,w232],[w97,w126,w152,w185,w225,w235],[w26,w97,w126,w152,w183,w185,w225],[w97,w105,w126,w152,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_14 : LevelN true n109_T 8 n109_d8_14 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 1024 6 [0x100400100410,0x80100402004000,0x3c1003c0f0400f,0x701d0401007614,0x41c0800100001,0x410004010701c,0x4100040f0040f,0x4090041700409,0x800107c0107417,0x4100000008400,0x100000f0040f,0xf0040f0060f,0x8081f001f507425,0x3c0103c1008000,0x40200400f04020,0x41d0801f0800f,0x3c010401d03c0f,0x8c1d03c010401d,0x8c0107c1d03c01,0x84100841008410,0x90100841008410,0x40210421508421,0x91210781e47421,0x818245042108421,0x144515fe0903c0f,0x834240842109197,0x145f66f01e03c0f,0x40100401e80c51,0x3e160842408424,0x1dc1d1f07c03c51,0x74020040600406,0x1d0040182802,0x380207402000cb,0x741d0742732c1d,0x746b0740604006,0x41d0041d07611,0x741d004010741d,0x141d076162e01d,0x401d0641d00401,0x8010740f07401,0x74080100407404,0x4010181d08808,0x181d0000007c06,0x401074060401d,0x4010101d0741d,0x9c270741907410,0x141d014272dcb7,0x32c1d0743800401,0x741d0741f07c1d,0x741d0741f07507,0x7c1d0741d00401,0x4050140107451,0x74781e01d03c1d,0x41c1e0264201d,0x70010702000400,0x40f004010041c,0x4100041004001,0x1c0103c0101c01,0x41f0041d82c01,0x4000001e00020,0x100001000001,0x3c0103c0107800,0x7c000781d09400,0x40f040200001e,0x80100800f0800f,0x7c2003c1008010,0x3c0103c0f07420,0x4010841003c0f,0x41d0041d03c0f,0x401d0640f0400f,0x1e0010101d07410,0x419010011e01d,0x64000001906401,0x640f0801006420,0x3c0f004010840f,0x741003c1003c0f,0x14781d06419,0x508210042108001,0x40103c0100401,0x4170040900419,0x144010741700409,0x840008001,0x60e0000000401,0x741e0000f0040f,0x800081051001f7,0x3c2003c0103c19,0x80210800f04020,0x41d03c0f0041d,0x3c010881d0041d,0x2409088010981d,0x64090640902409,0x40090400906409,0x8809040100240f,0x5c0905c0908809,0x5c0905c0905c09,0x5c0905c0905c09,0x3c100902108424,0x98267e0220400f,0x400f03c1008826,0x3c220882408422,0x280a0280108810,0x180a0280102801,0x40a0040a02801,0x28010180102801,0x28010280102801,0x280a0040602801,0x180a0280a00406,0x180a0280a00410,0x28010180102801,0x180a0280101801,0x28010180a02801,0x180a028010180a,0x18060180602801,0x7e40502c0100414,0x5c170140501405,0x4060040605c17,0x18060180601806,0x4050180601806,0x5c0185c1700405,0x14050140500417,0x18000280001802,0x180000202802,0x18020180206002,0x8020600000002,0x60020200200802,0x60080601800,0x60000b0080b,0xc0000b0000c,0x805000040080b,0x70080400005,0x8070000900809,0x60000200006,0x8000300002c00,0x2c02001fb0300b,0x20000202c00,0x2c0202c0000006,0x2c080200600806,0x3f4ad0000c00002,0x20020002102000,0x60060600602002,0x60060180601806,0x60060600606006,0x2c060600606006,0x2c0f02c100180b,0x2c2609c0b7f022,0x3c0602c0902419,0x9c060641001813,0x40060240608806,0x40100881003c22,0x242203c1002409,0x85c0101c0108809,0x3c0101c0103c01,0x3f40003c0109400,0x400f00c1003c03,0x100103c0f00614,0x101d1e0011e01d,0x7003004000043a,0x4030041c0e801,0x401004010043a,0x30043a0043a,0x100000300072,0xf0040104000,0xfd07c003f41d,0x3c0300c0300c03,0xc0f0402003c01,0x3c1003c1d00c1f,0x401d0740304003,0x280103c0107401,0x40a0041c0280a,0x600a028010280a,0x4010041000401,0x140a028010280a,0x5c0a0280102801,0x280a0040c02801,0x4060280a0040b,0x40a004180280a,0x4060040a00410,0x280a004050280a,0x4070280a00405,0x180a004090280a,0x4010400606018,0x1405015fd01410,0x181705c1705c05,0x18180181800401,0x14180181801818,0x41005c0101401,0x14050140105c17,5]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_15 : List (List Nat) := [[w97,w112,w126,w152,w185,w225,w232],[w4,w42,w97,w126,w152,w225],[w97,w126,w152,w168,w185,w225,w232],[w97,w126,w152,w185,w217,w225,w232],[w97,w126,w150,w152,w183,w185,w225],[w97,w123,w126,w152,w185,w225,w232],[w33,w97,w126,w152,w185,w225,w232],[w97,w126,w152,w183,w185,w225,w230],[w97,w121,w126,w152,w185,w225,w232],[w97,w121,w152,w185,w225,w232],[w97,w126,w152,w185,w187,w225,w232],[w14,w97,w126,w152,w183,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_15 : LevelN true n109_T 8 n109_d8_15 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 1024 6 [0x18020280201802,0x8020080202802,0x8002080024fc02,0x8020080204002,0x30020400202002,0x825080060080c,0x8006008060800c,0x8100800c0080b,0x8050080500804,0x8090200700804,0x940b0080702009,0x800c0082003002,0x80c0081002c02,0x8080080203002,0x8200802008008,0x2008080020800c,0x40020302000810,0x8200400802010,0x40100400800808,0x40100401004010,0x40100401004010,0x40100401004010,0x40100401004010,0x40100401004010,0x40100401008410,0x841c488250941c,0x1dc1f07c770901c,0x7f8770942109424,0x7c770960507c1f,0x80a004021dc1f,0x8010180200406,0x40a0280102801,0x4060080100401,0x8010080a00402,0x8060080600801,0x80a0040a00406,0x80b0040100806,0x802014020080d,0x4060081700817,0x18060080a0040a,0x18060080600401,0x18060180600806,0x40a0040600406,0x4060080a00406,0x80a004060080a,0x4060080a00406,0x5c01014010080a,0x80105c1700618,0x10180500805,0x4010180101801,0x4180040106001,0x4060040a00406,0x1801018010180a,0x2c000180101801,0x102c0100000,0x40b0040c0000b,0xd0740b0000c,0x8800010000380d,0x18010040601800,0x40f0040601820,0x180d0181008006,0x404018220181d,0x74010101d01806,0x880103c0401001,0x74010842203c22,0x4050740500404,0x41001c0f01004,0x4190240f08809,0xe8040740407407,0xe80700c670e867,0xc0400c070ea18,0xe86700c030e83a,0xe8670e8670e803,0x100400c670e867,0xc0400c7a01025,0x100400c031c872,0x7472080201cc03,0xc1d1e8781e004,0x100301c031e078,0x100301c0301003,0x40200100303c20,0xc0300c040101d,0x1e02000c2000c03,0x101d1e0031e07e,0xc7800c2301004,0x8201e07807478,0x8060080a00806,0x9c020080c0080a,0x8050080500802,0xe0020080500805,0x8080080c00802,0x18020140500805,0x180b010020340c,0x300203c0c03002,0x3404030020400c,0x80602c0201402,0x8090200700804,0x380b0080702009,0x80b0080b03002,0x8050080c0080b,0x20020081a0140c,0x7c0b8400b02002,0x80b0140502c02,0x14021e00802078,0x20081647800805,0x2002020021e026,0x28010280101801,0x2c000300101801,0x18010300002c01,0x18200100103420,0x14040040501401,0x4040740600405,0x4190240f03c07,0xe01001c0f1e009,0x9c010800100001,0x14010040100401,0x424011e00101401,0xe00008001,0x1be0740000401,0xe0001e00007c05,0x800103c0108000,0x1e01d014050801f,0x14010747808109,0x1e00f1e00101405,0x1e00103c0f00619,0x1e4750147801478,0x1e4761e4761e476,0x1e5041e4781e478,0x1e4781e4791e41f,0x1e07901c791fc79,0x1e8751fc7901c79,0x1e0781e0781d875,0x164784107507c75,0x164781e0781e479,0x94781e0791e079,0x7d041e0781e078,0x1e4781f8784101f,0x1e0041e0781e078,0x1e4791e01f1e078,0x1e4781e4071e078,0x1e4791e0781e007,0x1e4101e0101e078,0x1e00f1e0781e478,0x18021e0781e619,0x28020180202802,0x18020600201802,0x18020180206002,0x8020600206002,0x60020200200802,0x2c060080601802,0x8060180b0080b,0x2c0c0080b02c0c,0x80d0100b0080b,0x10020140b00805,0x24020240801c02,0x2c0b0180201c08,0x30020180602c02,0x2c0b0300202c0b,0x140266c6402c02,0x190020680502c02,0x300202c081e002,0x2c0602c061e008,0x2c020180b01402,0x14021e00802006,0x200836c7800805,0x2002020021e021,0x18060600606006,0x60060600601806,0x60060600606006,0x180b02c0606006,0x66c6402c0c02c0c,0x2c781901a01405,0x7c0604c061e00c,0x4c640181301406,0x14641e00604c06,0x7c1f8687819005,0x1478014781e021,0x4060040000406,0x4180040100406,0x28010180106001,0x4060280101801,0x4060040600406,0x4000000b00006,0x2c010300000001,0x6fc1d02c0003001,0x780001f01400,0x4010180600038,0x3c010180608006,0x14060402001801,0x1e0064200607406,0x14010740601801,0x40f1e00101405,0x42107c0f03c0f,0x1405014010101d,0x400703c7801001,0x640903c0f02401,0x14780147801c01,0x1e0031fc3a01c03,0x1e0781e00301c3a,0x1e0781e00306c25,0xc041e003868db,0xc7800c7800c07,0xc0f1e07800c07,0x1e0781e4101e078,0xe80319c3a19c3a,0xc3a19c0300c3a,0x19c3a19c3a19c3a,0xc721c80319c3a,0x807500c781e003,0x1e47936c781c820,0xc0300c031e078,0x1e0030800308003,0x1e0781f8781e079,0x1e0031e40307c78,0x1e0791e478]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_16 : List (List Nat) := [[w97,w106,w126,w152,w185,w225,w232],[w106,w126,w152,w185,w225,w232],[w90,w126,w152,w185,w225,w232],[w97,w126,w152,w185,w190,w225,w232],[w47,w97,w126,w152,w183,w185,w225],[w4,w47,w97,w126,w152,w185,w225],[w77,w97,w126,w152,w185,w225,w232],[w97,w98,w126,w152,w185,w225,w232],[w97,w126,w152,w185,w199,w225,w232],[w97,w126,w152,w185,w216,w225,w232],[w97,w124,w126,w152,w185,w225,w232],[w49,w97,w126,w152,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_16 : LevelN true n109_T 8 n109_d8_16 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 1024 6 [0x40c0080a02801,0x80a004270080a,0x4180080a00418,0x40a004270040a,0x4050080a00427,0x80a004050080a,0x4170080a00417,0x80a0040c0080a,0x4060080a0040b,0x40a004180080a,0x40f0040a00410,0x80a004050080a,0x4070080a00406,0x80a004090080a,0x4010080600818,0x14020080d00877,0x18170081700802,0x18180081800401,0x8180181801802,0x61b05c0101401,0x8050080105c17,0x600a0380a03005,0x8700a1dc0a0600a,0x5c0a0140a0140a,0x300e0600a05c0a,0x10770300e03018,0x1004038050140d,0x62120600405c17,0x60040600506077,0x14050100406017,0x8781705e1d01004,0x180505c0501004,0x18060180c0180e,0x18770181c01806,0x180d010060440d,0x300e0180701807,0x10770300e03006,0x1c040380d0340d,0x1a130180702409,0x18040180d01877,0x340d0100701809,0x880090261f01c04,0x30070240901c07,0x9c010800100001,0x4010040100401,0x4060040a00406,0x1001034010740a,0x30000800108801,0x40100000,0xc0040b0040c,0x9c0d0000d0740b,0x80000880001000,0x80270800103c01,0x80060040500406,0x801d0800d08027,0x10040040408022,0x1001074010101d,0x40f0880103c04,0x141d014010101d,0x400703c0401801,0x640903c2202401,0x101d0101d01c01,0x8761b0100401c1d,0x87c07010040101d,0x101d094040101d,0x1e0781e0781e804,0x1e0040740401007,0x740f0740407407,0x10040741007404,0x1d8761cc761e873,0x1e004010781d876,0x1e01d4341d0750d,0x1e8730101d1e18f,0x1e004010781d873,0x101d4341d07473,0x10780747a1e078,0x4341d0750d1e004,0x1f8781e0780101d,0x1e07808c0401078,0x74781e01d1e078,0x24080880802408,0x88080880808c08,0x88080200802008,0x20040100408808,0x20230200808808,0x221e05c2308c09,0x22200242308c17,0x20230202502023,0x8c0807c2308cc1,0x401d08c0803c1d,0xf0c10202308c08,0x4343c0f03c0f008,0x98230210d0741d,0x20c10202302023,0x210d0201d0203c,0x434083040802023,0x20774341d0841d,0x8c2408c2308c23,0x28010201d07408,0x4090280a0040a,0xc0a004090280a,0x40600c0a00418,0x40a004090040a,0x4050280a00409,0xc0a004050280a,0x280600c0a00409,0xc0a0040a00409,0x4010600a02801,0x28010280100401,0x280100c010140a,0x601800c010240a,0x149a0040126803,0xc05014050144a,0x40100c0302409,0xc1800c1800c18,0x14010140300c03,0x24090041900c01,0x4030140500c01,0x40a0040a0280a,0x2801028010180a,0x4060040a00401,0x40a0040a0040a,0x180a004060280a,0x28010180a02801,0x180a028010180a,0x28010180102801,0x180a0280101801,0x28010180a02801,0x180a028010180a,0x18060180602801,0x580502c0100414,0x24070140501405,0x18010040601c09,0x18060180601806,0x4050180601806,0x24010640700405,0x14050140500409,0x4250080a00402,0x28010080106002,0x28010040104001,0x4050080a02801,0x4170080a00402,0x8180080a00402,0x8100040100818,0x80a0040a0040c,0x14020080d0080b,0x60170081700802,0x4060081800401,0x8180080a0040a,0x60180600206018,0x40a0041000418,0x1401008060040a,0x5c170041005c01,0x80a0040500801,0x4070080a00406,0x80a004090080a,0x94250300500805,0x702709c1c09c0c,0x9c100401004027,0x8880609c0a88406,0x100d6440d0100a,0x3004088220100d,0x30250940c09425,0x940c0301003010,0x100b0940c0300b,0x10040380d0340d,0x40100400408822,0x10040101004010,0x10040340d01004,0x10040882201004,0x141003c1004010,0x100d0340401810,0x10100882204004,0x180d0140d01004,0x242201c0401004,0x100401c0402422,0x28000180201004,0x30020280201800,0x14020082700000,0x14000000201402,0x20020080200802,0x8050140001402,0xc00a2300006,0xd0000c00006,0x100c0080b00004,0x140c008050000d,0x240001c0201000,0x201c0002402,0xc0080e,0x30020000c0000f,0x68050300201400,0x208000080000800,0x14050088200000,0x878020081e002,0x1e0000e0050000c,0x8001dc0800077,0x140609c0800808,0xe0060800a0140a,0x800b09c0b0800c,0x4020014050140c,0x18200102003420,0x1405014050106b,0x242001c7801820,0x143801c780250e,0x14270142001427,0x1405014200150d,0x150e0147801405,0x80380803809c20,0x14051dc6b43420,0x1e038438781ac27,0x800f0800f08020,0x1ac050140501420,0x146b1e02043878,0x434201dc7808005,0x1478014781e077]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_17 : List (List Nat) := [[w97,w126,w152,w183,w185,w225,w231],[w9,w97,w126,w152,w185,w225],[w97,w120,w126,w152,w185,w225,w232],[w97,w126,w152,w154,w185,w225,w232],[w97,w103,w126,w152,w185,w225,w232],[w97,w126,w152,w158,w185,w225,w232],[w97,w126,w152,w185,w225,w236],[w30,w97,w126,w152,w183,w185,w225],[w4,w30,w97,w126,w152,w185,w225],[w97,w99,w126,w152,w185,w225,w232],[w4,w97,w99,w126,w152,w185,w225],[w4,w96,w97,w126,w152,w185,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_17 : LevelN true n109_T 8 n109_d8_17 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 1024 6 [0x4200040000475,0x4780047800476,0x4790040100401,0x1e00101c0100479,0x201dc0101c01,0x780007800075,0x1dc780000100400,0x1dc00000781e400,0x94001e0011e001,0x4201e0781e078,0x1e0791e47808001,0x1e0011e0011dc78,0x1e00f1e0781dc78,0x1e0781e0781e479,0x1e0791e00f1e224,0x1e478010011e001,0x2405014091e078,0x1e0091e0091e009,0x2478040091e009,0x1e0050140904078,0x14090140901409,0x14090140901409,0x304380140501405,0x403803c3809c38,0x8c1a0140570023,0x14230400f03c10,0x8c050142308c05,0x18020280201802,0x8020300202802,0x14020140200825,0x8020140201402,0x20020300200838,0x8050140201402,0x300c0082503006,0x80b0740400806,0x100c0080d0740c,0x140c008050080d,0x300801c0201002,0x30080240206409,0x8250300204007,0x81d030020300c,0x1402030020400c,0x8020680503002,0x40080300204008,0x1405008100741d,0x878020081e002,0x1e00c008050e005,0x8780400802010,0x94050e00800808,0x9c270142709c05,0x740a0140609c05,0x74050400a01406,0x140509c0501405,0xe005040051e027,0x740c0e0250e025,0xe00b0940c0740b,0x15c1074100741d,0xe0101e01d09c05,0x40100140501478,0x141d040100741d,0x40780740501405,0x3c1d0341d1e010,0x181d0101d0181d,0x101d0140501405,0x24100241d01c78,0x74050141d01c78,0x1e0100401d04078,0x28010147801478,0x3802028010080a,0x4020041800801,0x3c01028010040a,0x4020040500801,0x801008010080a,0x40b0080a0040c,0x80a004060080a,0x4060040a00418,0x80a0040f0040a,0x4060080a00405,0x80a004070080a,0x8180080a00409,0x8bf0040100818,0x802014020080d,0x4010601700817,0x60020601800818,0x40d0081806018,0x41f05c0101405,0x8050080105c17,0x800c09c0e03005,0x7c060802009c27,0x4100a0800607c0a,0x340d0110408020,0x80040882201004,0x7c0c080200300e,0x300b0800c0300b,0x340d0110408020,0x88220100407c0d,0x80200100408004,0x10200800f0800f,0x8820010040800d,0x14200182001020,0x10200402003c20,0x1004018200140d,0x24200242201c20,0x800d0800401c04,0x801f0882007c04,0x5c090100401004,0x5c0905c0905c09,0x5c0905c0905c09,0x24090240905c09,0x3c0c0380c0380c,0x340d034040400c,0x1009024040100e,0x34040400f03c10,0x1009024040100d,0x40040100d03404,0x24040101002409,0x7c0101c0101009,0x100101c0101001,0x7c000100107c00,0x100107c2001001,0x98040100407c20,0x1004074781e001,0x4200040000473,0x404004780041c,0x40010040f00401,0x20004780041d,0x40007800073,0x101d0000100400,0x10780001f1e000,0x401040201e020,0x74781e0200800f,0x1e0781e02301004,0x1e0780040407478,0x89023088081e00f,0x80880100408,0x80080880802000,0x20080200401004,0x4170040900408,0x230040900417,0x41f000230041f,0x80230041f08023,0x8c0803c230041f,0x80010000102023,0x4010040107001,0x200108c0102001,0x4010000002000,0x7c080002302000,0x800103c0108000,0x20080802302010,0x8c0f0742300423,0x4090280a02801,0x28010280a0040a,0x409004010600a,0x28010280a00401,0x40a028010140a,0x28010240a0280a,0x4090280a00409,0x280a004060280a,0x4090040a00418,0x280a004060040a,0x4050280a00405,0x28010180a0280a,0x2801064090280a,0x4100601806018,0x14052c40504001,0x24090240701405,0x4180041804007,0x60180601806018,0x60180601806018,0x40070040500405,0x14050040902401,0x4090240901405,0x24090240902409,0x24090243b02409,0x1a0090242102468,0xf43d0241002409,0x24090240900409,0x46805c0102401,0x2401004091a017,0x43d05c0100401,0x2409004090f417,0x5c010240905c01,0x246805c0102468,0x5c010240105c01,0x243d05c0102401,0x5c010243d05c01,0x4101a02109468,0xf43d7fc2204001,0x4210046808826,0x88680f46804010,0x24090043d00422,0x2409024090e409,0x24090240902409,0x1c070e40902439,0xe4090240902407,0x5c090243902409,0x243905c0902439,0x5c390243905c39,0x243905c0902439,0x5c090243905c09,0x243905c0902439,0xe43905c090e409,0x24390e4090e417,0x243905c090e409,0x9439024090e417,0x4010040100e43b,0x883b07c1f0ec22,0x40100e42104039,0x40220883907c39,0x8810]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8_18 : List (List Nat) := [[w4,w97,w125,w126,w152,w185,w225],[w97,w100,w126,w152,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l8_18 : LevelN true n109_T 8 n109_d8_18 :=
  levelStep_fast (nl := 278) (nx := n109_x7) (hintWords 256 8 [0x825100809080908,0x1008100908250809,0x808081010101008,0x809091717090808,0x908090917090817,0x817091709170917,0x2408090908080917,0x1008252521082525,0x230810100f080f10,0x250823081f081f08,0x810100825210825,0x25081f0825081010,0x101021101008261f,0x6262080862620810,0x20a01020a0a0108,0xa01020118020109,0x5020109010a0101,0x20a01020a010201,0x9020a0109020109,0x18020a0106020a01,0x9010a0109010a01,0x6020a0105020a01,0x9020a0106020a01,0x102180218020a01,0x20502020d02bf01,0x1801011807020902,0x1818181802181802,0x901780701050102,0x50205020109]) n109_cfg n109_l7 n109_len7 rfl (by decide +kernel)
def n109_d8 : List (List Nat) := ((((n109_d8_0 ++ n109_d8_1) ++ (n109_d8_2 ++ n109_d8_3)) ++ ((n109_d8_4 ++ n109_d8_5) ++ (n109_d8_6 ++ (n109_d8_7 ++ n109_d8_8)))) ++ (((n109_d8_9 ++ n109_d8_10) ++ (n109_d8_11 ++ (n109_d8_12 ++ n109_d8_13))) ++ ((n109_d8_14 ++ n109_d8_15) ++ (n109_d8_16 ++ (n109_d8_17 ++ n109_d8_18)))))
theorem n109_l8 : LevelN true n109_T 8 n109_d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n109_l8_0 n109_l8_1) (LevelN_append n109_l8_2 n109_l8_3)) (LevelN_append (LevelN_append n109_l8_4 n109_l8_5) (LevelN_append n109_l8_6 (LevelN_append n109_l8_7 n109_l8_8)))) (LevelN_append (LevelN_append (LevelN_append n109_l8_9 n109_l8_10) (LevelN_append n109_l8_11 (LevelN_append n109_l8_12 n109_l8_13))) (LevelN_append (LevelN_append n109_l8_14 n109_l8_15) (LevelN_append n109_l8_16 (LevelN_append n109_l8_17 n109_l8_18)))))
def n109_x8 := toC16 n109_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len8 : 218 = n109_d8.length := by decide +kernel
def n109_d9_0 : List (List Nat) := [[w82,w97,w126,w152,w185,w225,w232],[w66,w97,w126,w152,w185,w225,w232],[w89,w97,w126,w152,w185,w225,w232],[w97,w126,w152,w170,w185,w225,w232],[w35,w97,w126,w152,w185,w225,w232],[w68,w97,w126,w152,w185,w225,w232],[w93,w97,w126,w152,w185,w225,w232],[w97,w126,w152,w185,w203,w225,w232],[w20,w97,w126,w152,w185,w225,w232],[w72,w97,w126,w152,w185,w225,w232],[w95,w97,w126,w152,w185,w225,w232],[w97,w126,w152,w185,w225,w229,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l9_0 : LevelN true n109_T 9 n109_d9_0 :=
  levelStep_fast (nl := 218) (nx := n109_x8) (hintWords 512 7 [0x182411060381c06,0x4c0c110344c0c13,0x7022068a0702006,0x440c1a060340c10,0x642207080181a0c,0x6c2011038640d15,0x44180e03038220e,0x1a2c06030182206,0x300c38030700c1c,0x301c06038180e06,0x54181c060381806,0x541815060322e1a,0x1a3006038241207,0x240c0c030e00c1c,0x1c18381c0300e06,0x240e078c824121b,0x44180e070280e09,0x4814150c04c1411,0x282a12080282618,0x540a0d050402412,0x5c200a06814240a,0x4418100b8641419,0x54300e088381c0a,0x4414118d028300a,0x282e0a028280a0a,0x46c1815070601417,0x54180e060381818,0x5c2e0c060540a05,0x14311d0c470300e,0x3036180b8601818,0x5c2e1b0d8300a05,0x180a1702830371e,0x38260b098182213,0x47c2a130584c0c1b,0x4c38100304c2606,0x40261c0981a4320,0x48c3413138340d22,0x1a480d0989c2606,0x640d250c84c0e10,0x6022060d8402607,0x182611030543006,0x600c180304c0c13,0x183011030683006,0x18160b030600c18,0x2c2a1505854161c,0x1c12090382c2a27,0x183813034982606,0x1c0c090309c0c27,0x264e070d09c4e1c,0x1c12090381c4209,0x4c2206050181406,0x4c260a098282206,0x181406050181406,0x540c0a030280c0a,0x281c0a948180d28,0x565615950380c12,0x582b2e028165b2c,0x182211030542e17,0x9c0c05034c00d2f,0x282006108182e06,0x340c10054c80d31,0x181a0a0d018340a,0x401419030641410,0x5e6a169a0140b33,0x142e050b05a6c17,0x3830110304c2606,0x43c22060a8601c06,0x6022069b8602006,0x440c1a0c0340c10,0x183218080181a18,0x600c18030403019,0x4c2206088182606,0x1830060c0183006,0x540c18030600c18,0x5438150a8700c15,0x240e150a89c4e15,0x4e80d399c0180e09,0x240c270309c0c1c,0x1c3427138700e06,0x240e079e024133b,0x4c150f098280e09,0x1a7a0b098281c0b,0x2a7c13080282613,0x680a0d050402613,0x5c200a06814260a,0x4580c100b8641419,0x2826068d0280c0a,0x181406098440c13,0x2a80069f8280c0a,0x2c1606050181406,0x512860ba102e8206,0x5c2e2105d140a05,0x140c130304c0c0b,0x51826060b8184e06,0x5c2f4810d1c0a05,0x180a17028844221,0x181c10080182210,0x5240c10030542010,0x402010098182006,0x4020060d0401a06,0x400c10038400c0d,0x182206128182007,0x182011080180c06,0x9c0c1f030402010,0x544a06038180e06,0x54ee10080402006,0x241207128543e1f,0x7c0c10030400c07,0x400e06048184e06,0x241210038402010,0x700e090481c0e10,0x28300a0c028380a,0x401411078402210,0x280a0a02840200a,0x5282a180505c1417,0x52c38100783c2018,0x5301c1c090281c0a,0x5c2015a70140b4d,0x40314f078602017,0x4c15310504c3150,0x62a41802862a218,0x402211078403017,0x5c2f530803c0a05,0x14340a068141f54,0x6c21550b834141a,0x2aae19ab05c320a,0x400c050b8142010,0x380c0e088440c10,0x1ab006098182a11,0x1a20110784c0c11,0x440d590d0444e0d,0x1c2006ad0342227,0x440e190356c3211,0x182206088183610,0x441e10030180c06,0x9c0c27030402210,0x542a06038180e06,0x542a100783c2006,0x2412070a8544e27,0x9c0c100303c0c07,0x400e06048184e06,0x24135c0383c200f,0x280e090481c0f5d,0x281c100802a2010,0x403010055782010,0x4c20180802ac15f,0x141a0a080402161,0x40140d02840141a,0x702017080282017,0x28300a0c0284a0a,0x402210080282010,0x5c1417050141405,0x402018b1094300a,0x5900a05b19dc2010,0x4030100b85c2025,0x600a18080403165,0x1420100c05c3077,0x402e17080402005,0x340c050b8142010,0x340c0e028340c11,0x1acc06068181c05,0x59c0a0d0304c0c0d,0x341a05080141a06,0x141a060c8141a06,0x180c05030140c10,0x140a06028180c06,0x181a05068181a11,0x18180e030140c05,0x141a043b8301c0c,0x1c1209038101c05,0x180a063b81ad006,0x140807030240c04,0x5a81209b481c0805,0x287005048140e07,0x283418050384e0e,0x284e0a0fcfc1418,0x341411028342205,0x282e0a0b8341a0a,0xe01c380c0e01c18,0x34340502dac1a1f,0x281c0ab686ad838,0x5cf01b0d0387012,0x603e18b7060f017,0x4c316f068603405,0x62e01809828340a,0x140b71069e03017,0x28340a0807c1a1a,0x5c2f733c5c83e10,0x14f01108814f026,0x5c320a0805c0a17,0x401419]) n109_cfg n109_l8 n109_len8 rfl (by decide +kernel)
def n109_d9_1 : List (List Nat) := [[w12,w97,w126,w152,w185,w225,w232],[w76,w97,w126,w152,w185,w225,w232],[w97,w126,w152,w185,w225,w232,w239],[w2,w97,w126,w152,w185,w225,w232],[w97,w111,w126,w152,w185,w225,w232],[w37,w97,w126,w152,w185,w225,w232],[w97,w114,w126,w152,w185,w225,w232],[w23,w97,w126,w152,w185,w225,w232],[w97,w118,w126,w152,w185,w225,w232],[w97,w118,w126,w152,w185,w232],[w13,w97,w126,w152,w185,w225,w232],[w13,w97,w126,w152,w185,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l9_1 : LevelN true n109_T 9 n109_d9_1 :=
  levelStep_fast (nl := 218) (nx := n109_x8) (hintWords 512 7 [0x387011030341a06,0x1826060a8e01c06,0x400c13030440d74,0x14201f0881aea1f,0x183207080183411,0x181c05030400e19,0x180c06088180a0e,0x340c05030140d40,0x140c0d088142205,0xe00c38070180a06,0x140a150687c700e,0x180e090481c1a15,0x340c050307c0d76,0x140a0d038181206,0x1c4c0904ddc0e0d,0x681a0a028240a07,0x341a0a070341a0a,0x34141a0c034140e,0x28340d068282618,0x281a0d028401a0d,0x402e0d050642e0d,0x6014180509c140c,0x340a0a138284e0a,0x282e0d088141a0a,0x30300c070601417,0x140a0d021dc180e,0x6008170b810080e,0x6034050c1dc3178,0x1008180b8601a04,0x5e408040d0140a0d,0x5c0a04025e82e17,0x28300a038280e05,0x1414070501c1418,0x1c2011038280a0a,0x602010050401419,0x403219080604215,0x1c4426028143622,0x6c0e15038243209,0x601c070c828320a,0x8830050c0403019,0x6042070c0641218,0x843019050641413,0x243207110140a22,0x6414100381c3209,0x240a070c81c200a,0x341419050340a05,0x400c190c81c3405,0x640c0e0c8640c10,0x1842060c8182a19,0x6432100304c0c19,0x881a06080403206,0x640e0d110640c1a,0x180c170305c0c19,0x182e060b8180c06,0x640e100305c0c17,0x182a15030402207,0x9c2a22080643210,0x1c1209038882a27,0x184e06080183206,0x644407030240c22,0x6412090c81c4410,0x4c0c07048240e07,0x1826060881af606,0x180c06030600c18,0x1830060c0183006,0x4c1618030600c18,0x4c20060984c0c1b,0x340c100984c0d7c,0x181a0c09818340c,0x402619030642610,0x4c0c130584c1c0b,0x2c360c05830160c,0x2c180b0602c360c,0x187006098182606,0xe018130304c0c0c,0x8442210d8841838,0x441838060e01821,0x2c220b09032fa0b,0x40180e0702c2613,0x30200bbf832fc0b,0x34161a06068160d,0x2c320c0c82c200c,0x46c180b0d82c1810,0x56941505856500b,0x842a0c1c0e01962,0x2c1c0b0982c3615,0x30160c05830260e,0x2c360c05e07001b,0x608160b0602c181b,0x2c180b1c02f060b,0x307038060841621,0x30378410884361b,0x6142010060e01838,0x944a0c080302210,0x4021410e4a8380c,0x4018381c0302010,0x303610060402010,0x4c2010066182010,0x68180d060402010,0x40200c06830200c,0x941810080401810,0x401810070404a0c,0x6c180c0d8302010,0x40201006040180c,0x4018381c0302010,0x307038060402010,0x302010080402010,0x61c4a11060e01838,0x40200c08894240c,0x96fe0cc4094260c,0x301a0c070381e13,0x40180d06068181a,0x40320cc50671219,0x304a250606c201b,0x3c1e10a10565615,0x64200c1c0e01810,0x304a0c128302019,0x30200e080381e10,0x64180c0d830181b,0x30200f07840200c,0x403219080307038,0x3c3610060e0700c,0xe018380603f1610,0x371a0dc60341a04,0x68180d026381a11,0x565815060381c0e,0x3408770ad30ef43,0x101a040a836d60d,0x101c0d068104422,0x4c1a0d0263c1a0d,0x341a04c80341a04,0x101a04068340810,0x34080d02644320d,0x600180e070303610,0x381a7706038180e,0x340992068381a0d,0x6532677020884404,0x6581b95068340877,0x100822110101a04,0x34099806e5c1a0d,0x100999110883604,0x6c080d0206c080d,0x541b9c0ae6f340d,0x4b42a150d8381d17,0x56c615a68568815,0x3437920706c2a1b,0x6801b9f06e781b9d,0x6c361b06e84360d,0x38360ec086c360e,0x6881c1b0706c1c1b,0x6c361b0de9749a3,0x1437a60d86c361b,0x380a12028380a11,0x384e13028341a0d,0x7c20050989c3405,0x380a100f8680a0e,0x640a193c0400a0e,0x9c0a27028302078,0x144e050f8144e05,0x142a050d0141c05,0x38180513814f00e,0x343e0c070304e0c,0x381a0e02e481a0e,0x69c3e7806038f00d,0x143405070343e27,0x1e04e263c0381a1a,0x3434050d0141c0d,0x1e04c1f0f86cf00e,0x141c780d0141c78,0x6481c0e0d0382a1a,0x38340e0d038341b,0x541c1a070681c1a,0x5142b2e0a8541c0e,0x544c15b20569c15,0x38360e0d838361b,0x6a01c260706c1c1b,0x6c4c260deaf55a9,0x37ac13098361b]) n109_cfg n109_l8 n109_len8 rfl (by decide +kernel)
def n109_d9_2 : List (List Nat) := [[w97,w126,w146,w152,w185,w225,w232],[w97,w126,w152,w185,w220,w225,w232],[w26,w97,w126,w152,w185,w225,w232],[w42,w97,w126,w152,w185,w225,w232],[w97,w126,w150,w152,w185,w225,w232],[w97,w126,w152,w185,w225,w230,w232],[w14,w97,w126,w152,w185,w225,w232],[w47,w97,w126,w152,w185,w225,w232],[w97,w126,w152,w185,w225,w232,w241],[w3,w97,w126,w152,w185,w225,w232],[w97,w126,w152,w181,w185,w225,w232],[w97,w126,w152,w185,w225,w231,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l9_2 : LevelN true n109_T 9 n109_d9_2 :=
  levelStep_fast (nl := 218) (nx := n109_x8) (hintWords 512 7 [0x1820060c0183006,0x180c10030440dad,0x1830060c0180c06,0x600c18030600c18,0x1b5c0b0702c2006,0x2c20060582c0c10,0x6a03e0bd11dc1610,0x400c0b0802c200b,0x401a06080402013,0x400c0d080400c1a,0x402010080182010,0x182010080182013,0x400c100309c0c1f,0x402010080402010,0x402010080402010,0x4be4c138e0783d18,0x3e9e0f0804e7338,0x3e620f08ebeca10,0x5e2ed6eb46c76011,0x6083c13080643210,0x6cf64100783c2013,0x64c1c1ebf83c1c0f,0x64201ed4e9c3da3,0x4c1e10098402019,0x6d02610080402010,0x3c20190c8436a13,0x401e10078402613,0x6e043b7080841fb6,0x6b741a07837720f,0x3c3610dd8401a0f,0x401fbd0cef03219,0x182606080643210,0x4c0c110304c0dbe,0x1b7e0b098181c0b,0x340d110983c2010,0x181a27098183427,0x640dc00c84c3210,0x1830060d8402610,0x1a74060304c0c18,0x1830060c0183006,0x2c0c18030600c18,0x650160f058400c0b,0x2c200bd509c17a4,0x40260f080181619,0x184e06138182013,0x3c200f080400c19,0x401e210803f8210,0x7082010080403219,0x402010088402010,0x4021c308040200e,0x401a10080402111,0x40200d08040201a,0x702010080402010,0x4c39300e4744a25,0x1dc2010085402010,0x402010081dc3e1f,0x40201012e0c4a13,0x97561f0fe94ee10,0x402010080402010,0x7c3e770804c2010,0x402010080402077,0x402010080402010,0x402010087102010,0x340c18030600c10,0x181a060881b8a06,0x600c18030180c06,0x1830060c0183006,0x381a0e068340c18,0x300c0b058181a06,0x341a0d0202c180b,0x18082205810080e,0x1b8c0d06818260d,0x181a0d020401a0d,0x40080d03064080d,0x34260d3b8182606,0x184406068101a06,0x71c0804068340804,0x100804020844422,0x144e05138147004,0x140a270287c0a27,0x440a1a028143405,0x1e03405088143405,0x9c700e1c0144e05,0x172a0d0f8e01c38,0x380bc81c0343405,0xe01c78070e03405,0x4c1a1f13ed03e78,0x341a0d0684c0a0d,0x141a7813884f00d,0x1434050807c1a05,0x7c3fca3c7243e10,0x14f01309814f026,0x1e03205081e00a78,0x680c13030400a19,0x2c2606088182606,0x4c16130306c1c13,0x400c0d0681b99cb,0x14201f0981b9a1f,0x183278080183413,0x600c1803040f019,0x183006030180c06,0x600c18030600c18,0xe00c0b058183006,0x140b960682c700b,0x18f038059e01a1a,0x4c0a0d0307c0c13,0x1e00c1303034260d,0x7f9c78068140a0d,0x14f0053c1e0421f,0x13a1cf068341a04,0x3409d1088341a0d,0x341c0d068101c0d,0x13a40d06810340d,0x101a0d020401a0d,0x40080d02064080d,0x9c4e270609c1c0c,0x34087713d484e27,0x884404068101b6f,0x381827060381804,0x381a0d06810ee0c,0x6d44e04110880804,0x341a0d06810ee27,0x100822110101a13,0x8845d3020101a0d,0x2408040201009d4,0x5c12170485c1217,0x242e090b8242e09,0x6c12090c8241217,0x2432090c8242209,0x6420131088427d5,0x984c260d8882019,0x6c3210048242022,0x401c190c8243209,0x882621110403219,0x402019048402610,0x882019110402010,0x402019048243210,0x643210048641210,0x241a22110241222,0x64121a110341219,0x640dd6030640c19,0x181c0b0c8182206,0x1820100306c1619,0x402019030643210,0x8832060d0881a06,0x1830060c864120d,0x600c06030180c18,0x1830060c0183006,0x18160b030600c18,0x2c3622058641610,0x2c12090802c4c27,0x184e06080183206,0x4c2019048400c22,0x642022080644410,0x241222080641209,0x4cc380c128941822,0x37ae0d068128c1c,0x402010080340811,0x101a0406dc41a04,0x941825060104422,0x101c0d070341a04,0x34081006040180d,0x884404020381a0d,0x4c1bd8068340804,0x102010080401a04,0x104422020101a0d,0x101a0d020401a0d,0x40080d02040080d,0x34080d06834200d,0x100810110882004,0x144e051c0100804,0x3c0a100289c0a27,0x440a05028140a05,0x1e03405088143405,0x9c700e1c0143205,0x172e0d080e01e38,0x380bd91c0343405,0xe03278070e03405,0x141a100783c2078,0x1434050989c1a05,0x1e032193c7684e13,0x341a1002834200d,0x401fdb3c0341a0d,0x14f01008014f026,0x1436100d1e00a78,0x400bdc0c868f019]) n109_cfg n109_l8 n109_len8 rfl (by decide +kernel)
def n109_d9_3 : List (List Nat) := [[w15,w97,w126,w152,w185,w225,w232],[w30,w97,w126,w152,w185,w225,w232],[w97,w126,w152,w183,w185,w225],[w97,w126,w152,w185,w225,w232,w242],[w4,w97,w126,w152,w185,w225,w232],[w4,w97,w126,w152,w185,w225],[w97,w126,w152,w185,w225,w232,w243],[w8,w97,w126,w152,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l9_3 : LevelN true n109_T 9 n109_d9_3 :=
  levelStep_fast (nl := 218) (nx := n109_x8) (hintWords 512 7 [0x1420050d0142005,0x400a0e1c0400a11,0x17bc1008017ba38,0x141a0d0684c2010,0x142078080143410,0x144a051c040f010,0x400a100289c0a27,0x680a050d0140a05,0xe04a38028400a78,0x6601a101c0407025,0xe02078068680a05,0x141a10080402078,0x34f010081e01a05,0x1e01a10068400a0d,0x14f078080402010,0x13be0d068100a78,0x381a0d020441a0d,0x341a04070341a04,0x341a130683409e0,0x101a0406834081a,0x34080d02784320d,0x68180e070303610,0x401e0f0851c3534,0x884404020341a04,0x3c180e060381804,0x381a0d06810200c,0x3c2004110880804,0x10080d06810200f,0x341a0d020104422,0x8845e202034200d,0x6c08040201009e3,0x52277359386c361b,0x572a6100806c3610,0x6c3779bbdced210,0x40201b0d840361b,0x6c361b0d840361b,0x40201b0d840361b,0x74f9dcae384383b6,0x6c201b084483610,0x242e09f1043b610,0x5c12170485c1217,0x242e090b8242e09,0x641210048241209,0x844a21080243209,0x6c44100783c2025,0x241210110983e1f,0x641219048402010,0x401e21078402010,0x2420220f87c4410,0x243209080402009,0x88200f110402019,0x401e10048402010,0x88120911040200f,0x881a090c8241a22,0x401312080401210,0x24220908027c809,0x6c2010048382010,0x402009108402009,0x881a09080402013,0x40120d11040121a,0x5c12170485c1210,0x242e090b8242e09,0x6412100485c1217,0x844a21080243209,0x6c4410080402025,0x242010110983e1f,0x402010080641219,0x7c3e22080402021,0x641219048402022,0x404410080882010,0x4020100486c2010,0x641219048404410,0x43cc10f28402022,0x8420210879c201b,0x9820260806c3610,0x4f26c218f06c3719,0x9ad410aed502021,0x4043840d886f426,0x984da6cc843161b,0x4043b8db84037ac,0x9821d41089843c4,0x240a0902827c610,0x141205048141205,0x240a09028140a05,0x640a19028440a05,0xe04e38070e03405,0x140a1b020407019,0x1e01219049e0081a,0x640a190286c080e,0x1020190c8401c04,0x1e012093c0100a05,0x1032050c8142604,0x64f004028140821,0x1420043c0641209,0x34f019020400a19,0x400a10028341210,0x241a09068341210,0x3412110483413e8,0x241c78068241c78,0x4cf00d04884f00d,0x1e01a090c9e01a09,0x641a0906834f010,0x242e090b8242e09,0x5c12170485c1217,0x301209048242e09,0x40181906038180e,0x1e0080e3c1e01a04,0x403219081e01209,0x241278021e0f004,0x64f0043c1e00878,0x241a783c0641209,0x8034f00d]) n109_cfg n109_l8 n109_len8 rfl (by decide +kernel)
def n109_d9 : List (List Nat) := ((n109_d9_0 ++ n109_d9_1) ++ (n109_d9_2 ++ n109_d9_3))
theorem n109_l9 : LevelN true n109_T 9 n109_d9 := (LevelN_append (LevelN_append n109_l9_0 n109_l9_1) (LevelN_append n109_l9_2 n109_l9_3))
def n109_x9 := toC16 n109_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len9 : 44 = n109_d9.length := by decide +kernel
def n109_d10_0 : List (List Nat) := [[w97,w126,w152,w185,w225,w232]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l10_0 : LevelN true n109_T 10 n109_d10_0 :=
  levelStep_fast (nl := 44) (nx := n109_x9) (hintWords 512 7 [0x44e25118806c370f,0x46a33188bc5a2b14,0x47c371e8e86e391b,0x6e441b9086e401b,0x6c37269286e4923,0x4aa53289386c361b,0x4c25e1b974b6592b,0x4d4373499cca621b,0x4ea721b0dce26f36,27]) n109_cfg n109_l9 n109_len9 rfl (by decide +kernel)
def n109_d10 : List (List Nat) := n109_d10_0
theorem n109_l10 : LevelN true n109_T 10 n109_d10 := n109_l10_0
def n109_x10 := toC16 n109_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len10 : 1 = n109_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_L : LowN true n109_R n109_T 11 :=
  lowSearch n109_B n109_l10 (by decide +kernel)


def raw : Nat := 17069663656077424551
def wit : Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [15, 14]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 12]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n109_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 12) (p3 := 44)
    (by decide +kernel) (by decide +kernel) n109_B n109_L h hlt

end PEqualNP.Outside.V_meta_127886__k13

theorem PEqualNP.Outside.V_meta_127886__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17069663656077424551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17069663656077424551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127886__k13.upper, PEqualNP.Outside.V_meta_127886__k13.lower⟩
