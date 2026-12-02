import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127859__k13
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

def A : Nat := 0xcccc
def B : Nat := 0x8888cccc
def C : Nat := 0x88ff8888
def D : Nat := 0xaaaaaaaa
def E : Nat := 0xcc00cccc
def F : Nat := 0xcccccccc
def G : Nat := 0xfafafafa
def H : Nat := 0xff00ff00
def I : Nat := 0xffaaffaa
def J : Nat := 0xffff0000
def K : Nat := 0xffff8888
def L : Nat := 0xffffaaaa
def M : Nat := 0xfffff0f0
def N : Nat := 0xffffff00
def O : Nat := 0x444400004444
def P : Nat := 0x4444cccccccc
def Q : Nat := 0x777700000000
def R : Nat := 0xaaaa0000aaaa
def S : Nat := 0xcccc00000000
def T : Nat := 0xcccc00008888
def U : Nat := 0xcccc0000cccc
def V : Nat := 0xcccc4444cccc
def X : Nat := 0xcccccccccccc
def Y : Nat := 0xfccc0000f000
def Z : Nat := 0xff000000ff00
def AA : Nat := 0xffff00000000
def AB : Nat := 0xffff00008888
def AC : Nat := 0xffff0000aa00
def AD : Nat := 0xffff0000aaaa
def AE : Nat := 0xffff0000cc00
def AF : Nat := 0xaa00aa00aa00aa
def AG : Nat := 0xcc00cc00cc00cc
def AH : Nat := 0xcc00cccccccccc
def AI : Nat := 0xcccccc00cccccc
def AJ : Nat := 0xf000f000f000f0
def AK : Nat := 0xff000000ff0000
def AL : Nat := 0xff008800ff0088
def AM : Nat := 0xff00f000ff00f0
def AN : Nat := 0xff00ff00000000
def AO : Nat := 0xff00ff00880088
def AP : Nat := 0xff00ff00f000f0
def AQ : Nat := 0xffffff00000000
def AR : Nat := 0x8880ccc08880ccc
def AS : Nat := 0x8880fff00000000
def AT : Nat := 0xa0a0a0a0a0a0a0a
def AU : Nat := 0xc0c0c0c0c0c0c0c
def AV : Nat := 0xf000f000f000f00
def AW : Nat := 0xf0a0f0a0f0a0f0a
def AX : Nat := 0xf0c0f0c0f0c0f0c
def AY : Nat := 0xf0f00000f0f0000
def AZ : Nat := 0xf0f0f000f0f0f00
def BA : Nat := 0xf0f0f0f00000000
def BB : Nat := 0xf0f0f0f0f000f00
def BC : Nat := 0x2222222222222222
def BD : Nat := 0x3030303030303030
def BE : Nat := 0x30303030f0f0f0f0
def BF : Nat := 0x3300330033003300
def BG : Nat := 0x3300330077007700
def BH : Nat := 0x3333000033330000
def BI : Nat := 0x33330000ffff8888
def BJ : Nat := 0x3333ffff00000000
def BK : Nat := 0x33ff33ff00000000
def BL : Nat := 0x4400444444004444
def BM : Nat := 0x4444444444444444
def BN : Nat := 0x4444444488888888
def BO : Nat := 0x4c4c4c4c4c4c4c4c
def BP : Nat := 0x5050505050505050
def BQ : Nat := 0x50f050f050f050f0
def BR : Nat := 0x5500550055005500
def BS : Nat := 0x5555000055550000
def BT : Nat := 0x5555555500000000
def BU : Nat := 0x55555555aaaaaaaa
def BV : Nat := 0x5555ffff00000000
def BW : Nat := 0x55ff55ff00000000
def BX : Nat := 0x7444744470007000
def BY : Nat := 0x7700770077007700
def BZ : Nat := 0x7700ffff77007700
def CA : Nat := 0x7777000077770000
def CB : Nat := 0x7777770077777700
def CC : Nat := 0x7777777700000000
def CD : Nat := 0x7777777777007700
def CE : Nat := 0x7777777777770000
def CF : Nat := 0x8080f0f08080f0f0
def CG : Nat := 0x8800888888008888
def CH : Nat := 0x8888888888888888
def CI : Nat := 0x88888888cccccccc
def CJ : Nat := 0x88888888ffff8888
def CK : Nat := 0x8888cccc88888888
def CL : Nat := 0x8888cccc8888cccc
def CM : Nat := 0x8888ffff00000000
def CN : Nat := 0x8888ffff88888888
def CO : Nat := 0x88cc888888cc8888
def CP : Nat := 0x88cc88cc88cc88cc
def CQ : Nat := 0x88ff888888ff8888
def CR : Nat := 0x88ff88ff88888888
def CS : Nat := 0xa0a0a0a0a0a0a0a0
def CT : Nat := 0xa0aaa0aaa0aaa0aa
def CU : Nat := 0xa2a2a2a2a2a2a2a2
def CV : Nat := 0xaa00aa00aa00aa00
def CW : Nat := 0xaa00aaaaaa00aaaa
def CX : Nat := 0xaaaa0000aaaa0000
def CY : Nat := 0xaaaaaaaa00000000
def CZ : Nat := 0xaaaaaaaaaaaaaaaa
def DA : Nat := 0xaaaaffff00000000
def DB : Nat := 0xaafaaafaaafaaafa
def DC : Nat := 0xaaff8888aaff8888
def DD : Nat := 0xaaffaaaaaaffaaaa
def DE : Nat := 0xaaffaaff00000000
def DF : Nat := 0xaaffaaff000088cc
def DG : Nat := 0xafafaaaaafafaaaa
def DH : Nat := 0xb0b0b0b0b0b0b0b0
def DI : Nat := 0xbbaabbaabbaabbaa
def DJ : Nat := 0xc0c0c0c0c0c0c0c0
def DK : Nat := 0xcc00cc0088008800
def DL : Nat := 0xcc00cc00cc00cc00
def DM : Nat := 0xcc00cc00cccccccc
def DN : Nat := 0xcc00cc44cc00cc44
def DO : Nat := 0xcc00cccccc00cccc
def DP : Nat := 0xcc88cc88cc88cc88
def DQ : Nat := 0xcccc0000cccc0000
def DR : Nat := 0xcccc0000cccccccc
def DS : Nat := 0xcccc8888cccc8888
def DT : Nat := 0xcccccc00cccccc00
def DU : Nat := 0xcccccccc00000000
def DV : Nat := 0xcccccccc00004444
def DW : Nat := 0xcccccccc0000cccc
def DX : Nat := 0xcccccccc00cc00cc
def DY : Nat := 0xcccccccc44004444
def DZ : Nat := 0xcccccccc88888888
def EA : Nat := 0xccccccccc444c000
def EB : Nat := 0xcccccccccc00cc00
def EC : Nat := 0xcccccccccccc0000
def ED : Nat := 0xcccccccccccc8888
def EE : Nat := 0xcccccccccccccccc
def EF : Nat := 0xccffccccccffcccc
def EG : Nat := 0xdcdcdcdcdcdcdcdc
def EH : Nat := 0xe0e0e0e0e0e0e0e0
def EI : Nat := 0xeaeaeaeaeaeaeaea
def EJ : Nat := 0xeeeeeeeeeeeeeeee
def EK : Nat := 0xf000f000f000f000
def EL : Nat := 0xf0f0f0f0f0f0f0f0
def EM : Nat := 0xf0f0ffff00000000
def EN : Nat := 0xf0faf0faf0faf0fa
def EO : Nat := 0xf0fcf0fcf0fcf0fc
def EP : Nat := 0xf0fff0f0f0fff0f0
def EQ : Nat := 0xf0fff0fff0f0f0f0
def ER : Nat := 0xf2f2f2f2f2f2f2f2
def ES : Nat := 0xf5f5f0f0f5f5f0f0
def ET : Nat := 0xf5f5f5f500000000
def EU : Nat := 0xf700f000f700f000
def EV : Nat := 0xf777f000f777f000
def EW : Nat := 0xf7f7f0f0f7f7f0f0
def EX : Nat := 0xfafa0000fafa0000
def EY : Nat := 0xfafafafa00000000
def EZ : Nat := 0xfafafafafafafafa
def FA : Nat := 0xfcccfcccf000f000
def FB : Nat := 0xfcccfcccf888f888
def FC : Nat := 0xfcfcfcfcf0f0f0f0
def FD : Nat := 0xff000000ff000000
def FE : Nat := 0xff008800ffff8888
def FF : Nat := 0xff00f000f000f000
def FG : Nat := 0xff00f000ff00f000
def FH : Nat := 0xff00ff0000000000
def FI : Nat := 0xff00ff00f000f000
def FJ : Nat := 0xff00ff00ff00ff00
def FK : Nat := 0xff00ffff00000000
def FL : Nat := 0xff00ffff88008888
def FM : Nat := 0xff33ff3300000000
def FN : Nat := 0xff55ff5500000000
def FO : Nat := 0xff88ff88ff88ff88
def FP : Nat := 0xffa0ffa0ffa0ffa0
def FQ : Nat := 0xffaaffaa00000000
def FR : Nat := 0xffaaffaaffaaffaa
def FS : Nat := 0xffcc0000ffcc0000
def FT : Nat := 0xffccffccffccffcc
def FU : Nat := 0xfff0fff0fff0fff0
def FV : Nat := 0xffff000000000000
def FW : Nat := 0xffff000088880000
def FX : Nat := 0xffff0000ffff0000
def FY : Nat := 0xffff0000ffffaaaa
def FZ : Nat := 0xffff0000ffffcccc
def GA : Nat := 0xffff0000ffffff00
def GB : Nat := 0xffff333300000000
def GC : Nat := 0xffff5500ffff5500
def GD : Nat := 0xffff555500000000
def GE : Nat := 0xffff5555ffff0000
def GF : Nat := 0xffff7700ffff7700
def GG : Nat := 0xffff7777ffff0000
def GH : Nat := 0xffff888800000000
def GI : Nat := 0xffff888888888888
def GJ : Nat := 0xffff8888ff008800
def GK : Nat := 0xffff8888ffff8888
def GM : Nat := 0xffffaa00ffffaa00
def GN : Nat := 0xffffaaaa00000000
def GO : Nat := 0xffffaaaacc008800
def GP : Nat := 0xffffaaaaffff0000
def GQ : Nat := 0xffffaaaaffffaaaa
def GR : Nat := 0xffffbbbb00000000
def GS : Nat := 0xffffbbbb88888888
def GT : Nat := 0xffffcc00ffff8800
def GU : Nat := 0xffffcc00ffffcc00
def GV : Nat := 0xffffccccffff0000
def GW : Nat := 0xffffccccffff8888
def GX : Nat := 0xfffff0f000000000
def GY : Nat := 0xfffff0f0f0f0f0f0
def GZ : Nat := 0xfffff0f0fffff0f0
def HA : Nat := 0xfffff888f000f000
def HB : Nat := 0xfffffcccf777f000
def HC : Nat := 0xfffffcccfffff000
def HD : Nat := 0xffffff0000000000
def HE : Nat := 0xffffff00ffff0000
def HF : Nat := 0xffffff00ffffff00
def HG : Nat := 0xffffff88ffffff88
def HH : Nat := 0xffffffff00000000
def HI : Nat := 0xffffffff0000aaaa
def HJ : Nat := 0xffffffff0000cccc
def HK : Nat := 0xffffffff00aa00aa
def HL : Nat := 0xffffffff00cc00cc
def HM : Nat := 0xffffffff00ff0000
def HN : Nat := 0xffffffff0a0a0a0a
def HO : Nat := 0xffffffff0f0f0000
def HP : Nat := 0xffffffff55005500
def HQ : Nat := 0xffffffff55550000
def HR : Nat := 0xffffffff77007700
def HS : Nat := 0xffffffff77770000
def HT : Nat := 0xffffffff88008888
def HU : Nat := 0xffffffff88888888
def HV : Nat := 0xffffffff88cc8888
def HW : Nat := 0xffffffff88ff8888
def HX : Nat := 0xffffffffaa00aa00
def HY : Nat := 0xffffffffaaaa0000
def HZ : Nat := 0xffffffffaaaaaaaa
def IA : Nat := 0xffffffffcc00cc00
def IB : Nat := 0xffffffffcccc0000
def IC : Nat := 0xfffffffff0f0f0f0
def ID : Nat := 0xfffffffff777f000
def IE : Nat := 0xffffffffff000000
def IF : Nat := 0xffffffffff00ff00
def IG : Nat := 0xffffffffffff0000
def IH : Nat := 0xffffffffffff8888
def n0_T : Nat := 0x2c2c2c2c2c2c2c2c
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [4,8,32]
def n0_QM : List Nat := [1,2,16,64,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 31 3 5 32 0x421 0x7fff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[EE,EH],[EG,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 2 = n0_d1.length := by decide +kernel
def n0_d2 := [[EE,EJ,EL],[BC,EE,EL],[CS,EE,EL],[BP,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 2) (nx := n0_x1) (hintWords 2 512 [2]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 4 = n0_d2.length := by decide +kernel
def n0_d3 := [[CZ,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 4) (nx := n0_x2) (hintWords 4 256 [0xe4]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0xa8eca8eca8eca8ec
def n1_R : List Nat := [0,1,2,3]
def n1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [4,8,32,64,0x80,0x800,0x2000,0x8000]
def n1_QM : List Nat := [1,2,16,0x100,0x200,0x400,0x1000,0x4000]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d3 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3 : LevelN true n1_T 3 n1_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_x3 := toC16 n1_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len3 : 1 = n1_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 :=
  lowSearch n1_B n1_l3 (by decide +kernel)
def n2_T : Nat := 0xbcbcbcbcbcbcbcbc
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [4,8,16,32,0x80]
def n2_QM : List Nat := [1,2,64]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 7 5 3 8 0x1249 0x7fff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := []
def n2_d1 := [[BO,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l1 : LevelN true n2_T 1 n2_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 0) rfl rfl (by decide +kernel)
def n2_x1 := toC16 n2_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len1 : 1 = n2_d1.length := by decide +kernel
def n2_d2 := [[CH,EE,EL],[BM,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 1) (nx := n2_x1) (hintWords 2 512 [1]) n2_cfg n2_l1 n2_len1 rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 2 = n2_d2.length := by decide +kernel
def n2_d3 := [[CZ,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3 : LevelN true n2_T 3 n2_d3 :=
  levelStep_fast (nl := 2) (nx := n2_x2) (hintWords 4 256 [0xe4]) n2_cfg n2_l2 n2_len2 rfl (by decide +kernel)
def n2_x3 := toC16 n2_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len3 : 1 = n2_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 :=
  lowSearch n2_B n2_l3 (by decide +kernel)
def n3_T : Nat := 0xbebebebebebebebe
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,16,32,0x80]
def n3_QM : List Nat := [1,64]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 3 6 2 4 0x555 0xfff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := []
def n3_d1 := [[BM,EZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l1 : LevelN true n3_T 1 n3_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n3_cfg (LevelN_nil true n3_T 0) rfl rfl (by decide +kernel)
def n3_x1 := toC16 n3_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len1 : 1 = n3_d1.length := by decide +kernel
def n3_d2 := [[CZ,EE,EZ],[BM,CZ,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2 : LevelN true n3_T 2 n3_d2 :=
  levelStep_fast (nl := 1) (nx := n3_x1) (hintWords 2 512 [0]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 2 = n3_d2.length := by decide +kernel
def n3_d3 := [[CZ,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3 : LevelN true n3_T 3 n3_d3 :=
  levelStep_fast (nl := 2) (nx := n3_x2) (hintWords 4 256 [0xc6]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 1 = n3_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 :=
  lowSearch n3_B n3_l3 (by decide +kernel)
def n4_T : Nat := 0xaff8aff8aff8aff8
def n4_R : List Nat := [0,1,2,3]
def n4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_s0 : SliceProp true n4_R n4_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n4_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_s1 : SliceProp true n4_R n4_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n4_B n3_B n3_L (by decide +kernel)
def n4_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n4_s0
  · exact n4_s1
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2),(2,1,3)]),(0,[(0,0,1)]),(1,[(1,0,1)]),(0,[(3,0,1)]),(1,[(3,0,1)])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[2]],[3,4,5,6,7,8,9,10,11,13,15],[0,1,2,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000]
def n4_QM : List Nat := [1,2,4,0x1000,0x4000]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 7 7 31 11 5 32 0x4210842108421 0x7fffffffffffff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := [0,1,2,3,4,5,6]
def n4_d3 := [[CZ,EE,EL,FP],[BQ,CZ,EE,FJ],[CZ,EE,EK,FU],[DB,EE,EL,FJ],[CT,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3 : LevelN true n4_T 3 n4_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [2]) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_x3 := toC16 n4_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len3 : 5 = n4_d3.length := by decide +kernel
def n4_d4 := [[CS,CZ,EE,EL,FJ],[CZ,EE,EL,EZ,FJ],[AF,CZ,EE,EL,FJ],[BP,CZ,EE,EL,FJ],[CZ,EE,EK,EL,FJ],[CZ,EE,EL,FJ,FU],[AJ,CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l4 : LevelN true n4_T 4 n4_d4 :=
  levelStep_fast (nl := 5) (nx := n4_x3) (hintWords 32 102 [0x60a48029004c5004200808369c01]) n4_cfg n4_l3 n4_len3 rfl (by decide +kernel)
def n4_x4 := toC16 n4_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len4 : 7 = n4_d4.length := by decide +kernel
def n4_d5 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l5 : LevelN true n4_T 5 n4_d5 :=
  levelStep_fast (nl := 7) (nx := n4_x4) (hintWords 32 102 [0x28d62c000040000001002297b95041c0100000]) n4_cfg n4_l4 n4_len4 rfl (by decide +kernel)
def n4_x5 := toC16 n4_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len5 : 1 = n4_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 6 :=
  lowSearch n4_B n4_l5 (by decide +kernel)
def n5_T : Nat := 0xacacacacacacacac
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [4,8,32,0x80]
def n5_QM : List Nat := [1,2,16,64]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 15 4 4 16 0x1111 0xffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := []
def n5_d2 := [[CZ,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2 : LevelN true n5_T 2 n5_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n5_cfg (LevelN_nil true n5_T 1) rfl rfl (by decide +kernel)
def n5_x2 := toC16 n5_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len2 : 1 = n5_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 3 :=
  lowSearch n5_B n5_l2 (by decide +kernel)
def n6_T : Nat := 0xacf0acf0acf0acf0
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s0 : SliceProp true n6_R n6_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n6_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s1 : SliceProp true n6_R n6_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n6_B n5_B n5_L (by decide +kernel)
def n6_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n6_s0
  · exact n6_s1
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(3,0,1)]),(1,[]),(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n6_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := [2,3,0,1]
def n6_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l4 : LevelN true n6_T 4 n6_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xafa4]) n6_cfg (LevelN_nil true n6_T 3) rfl rfl (by decide +kernel)
def n6_x4 := toC16 n6_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len4 : 1 = n6_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 5 :=
  lowSearch n6_B n6_l4 (by decide +kernel)
def n7_T : Nat := 0xaefaaefaaefaaefa
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n7_B n0_B n0_L (by decide +kernel)
def n7_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n7_s0
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[1,3,4,5,6,7,9,10,11,13,15],[0,2,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n7_QM : List Nat := [1,4,0x100,0x1000,0x4000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := [0,1,2,3,4]
def n7_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l4 : LevelN true n7_T 4 n7_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n7_cfg (LevelN_nil true n7_T 3) rfl rfl (by decide +kernel)
def n7_x4 := toC16 n7_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len4 : 1 = n7_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 5 :=
  lowSearch n7_B n7_l4 (by decide +kernel)
def n8_T : Nat := 0xaaecaaecaaecaaec
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n8_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x4000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := []
def n8_d3 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3 : LevelN true n8_T 3 n8_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)
def n9_T : Nat := 0xaaecffa0aaecffa0
def n9_R : List Nat := [0,1,2,3,4]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n9_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0x33333333,4,[0,3,2,4],false) :=
  mkSlice (w := 0) n9_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s2 : SliceProp true n9_R n9_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n9_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s3 : SliceProp true n9_R n9_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n9_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s4 : SliceProp true n9_R n9_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n9_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s5 : SliceProp true n9_R n9_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n9_B n8_B n8_L (by decide +kernel)
def n9_Z : List SliceD := [(0x5050505,4,[1,3,4],false),(0x33333333,4,[0,3,2,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n9_s0
  · exact n9_s1
  · exact n9_s2
  · exact n9_s3
  · exact n9_s4
  · exact n9_s5
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(0,[]),(3,[]),(5,[]),(2,[]),(2,[(0,2,3)]),(2,[(3,2,3)])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[5,7,8,9,10,11,12,13,14,15,18,19,21,22,23,25,27,29,31],[0,1,2,3,4,6,16,17,20,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n9_QM : List Nat := [1,2,4,8,16,64,0x10000,0x20000,0x100000,0x1000000,0x4000000,0x10000000,0x40000000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 8 8 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := [0,1,2,5,4,3,6,7]
def n9_d6 := [[CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l6 : LevelN true n9_T 6 n9_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xf260000c002d329b4da41054892480018291]) n9_cfg (LevelN_nil true n9_T 5) rfl rfl (by decide +kernel)
def n9_x6 := toC16 n9_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len6 : 1 = n9_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 7 :=
  lowSearch n9_B n9_l6 (by decide +kernel)
def n10_T : Nat := 0x1a1a1a1a1a1a1a1a
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,8,16]
def n10_QM : List Nat := [1,4,32,64,0x80]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 31 3 5 32 0x421 0x7fff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := []
def n10_d1 := [[CZ,DH],[EI,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l1 : LevelN true n10_T 1 n10_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n10_cfg (LevelN_nil true n10_T 0) rfl rfl (by decide +kernel)
def n10_x1 := toC16 n10_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len1 : 2 = n10_d1.length := by decide +kernel
def n10_d2 := [[CZ,EJ,EL],[BM,CZ,EL],[CZ,DJ,EL],[BD,CZ,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2 : LevelN true n10_T 2 n10_d2 :=
  levelStep_fast (nl := 2) (nx := n10_x1) (hintWords 2 512 [2]) n10_cfg n10_l1 n10_len1 rfl (by decide +kernel)
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 4 = n10_d2.length := by decide +kernel
def n10_d3 := [[CZ,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3 : LevelN true n10_T 3 n10_d3 :=
  levelStep_fast (nl := 4) (nx := n10_x2) (hintWords 4 256 [0xe4]) n10_cfg n10_l2 n10_len2 rfl (by decide +kernel)
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)
def n11_T : Nat := 0x6a6a6a6a6a6a6a6a
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,8,32,64]
def n11_QM : List Nat := [1,4,16,0x80]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 15 4 4 16 0x1111 0xffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := []
def n11_d1 := [[CZ,DJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l1 : LevelN true n11_T 1 n11_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n11_cfg (LevelN_nil true n11_T 0) rfl rfl (by decide +kernel)
def n11_x1 := toC16 n11_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len1 : 1 = n11_d1.length := by decide +kernel
def n11_d2 := [[CZ,DJ,EE],[CZ,DJ],[AU,CZ,EE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2 : LevelN true n11_T 2 n11_d2 :=
  levelStep_fast (nl := 1) (nx := n11_x1) (hintWords 2 512 [0]) n11_cfg n11_l1 n11_len1 rfl (by decide +kernel)
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 3 = n11_d2.length := by decide +kernel
def n11_d3 := [[CZ,EE,EL]]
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
def n12_T : Nat := 0x788078807880788
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n12_B n10_B n10_L (by decide +kernel)
def n12_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n12_s0
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [8,0x80,0x100,0x200,0x400]
def n12_QM : List Nat := [1,2,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := [0,1,2]
def n12_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4 : LevelN true n12_T 4 n12_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_x4 := toC16 n12_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len4 : 1 = n12_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 :=
  lowSearch n12_B n12_l4 (by decide +kernel)
def n13_T : Nat := 0xa8cca8cca8cca8cc
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [4,8,64,0x80,0x800,0x2000,0x8000]
def n13_QM : List Nat := [1,2,16,32,0x100,0x200,0x400,0x1000,0x4000]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := []
def n13_d3 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3 : LevelN true n13_T 3 n13_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)
def n14_T : Nat := 0x2e2e2e2e2e2e2e2e
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,4,8,32]
def n14_QM : List Nat := [1,16,64,0x80]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 15 4 4 16 0x1111 0xffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d2 := [[CZ,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 1) rfl rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 1 = n14_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 3 :=
  lowSearch n14_B n14_l2 (by decide +kernel)
def n15_T : Nat := 0x3e3e3e3e3e3e3e3e
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,16,32]
def n15_QM : List Nat := [1,64,0x80]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 7 5 3 8 0x1249 0x7fff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := []
def n15_d1 := [[EE,ER]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l1 : LevelN true n15_T 1 n15_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n15_cfg (LevelN_nil true n15_T 0) rfl rfl (by decide +kernel)
def n15_x1 := toC16 n15_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len1 : 1 = n15_d1.length := by decide +kernel
def n15_d2 := [[EE,EJ,EL],[AT,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2 : LevelN true n15_T 2 n15_d2 :=
  levelStep_fast (nl := 1) (nx := n15_x1) (hintWords 2 512 [1]) n15_cfg n15_l1 n15_len1 rfl (by decide +kernel)
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 2 = n15_d2.length := by decide +kernel
def n15_d3 := [[CZ,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 2) (nx := n15_x2) (hintWords 4 256 [0x6c]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)
def n16_T : Nat := 0x3ee03ee03ee03ee
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n16_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s1 : SliceProp true n16_R n16_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n16_B n15_B n15_L (by decide +kernel)
def n16_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n16_s0
  · exact n16_s1
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200]
def n16_QM : List Nat := [1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0,3,1,2]
def n16_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4 : LevelN true n16_T 4 n16_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xf090]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)
def n17_T : Nat := 0x8fa08fa08fa08fa
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,16,32,64,0x80,0x800]
def n17_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := []
def n17_d3 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3 : LevelN true n17_T 3 n17_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)
def n18_T : Nat := 0x3ce03ce03ce03ce
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n18_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n18_B n15_B n15_L (by decide +kernel)
def n18_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xf0f,4,[0,1,3],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n18_s0
  · exact n18_s1
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,1)]),(1,[]),(1,[(2,0,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,8,64,0x80,0x100,0x200]
def n18_QM : List Nat := [1,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [0,2,1,3]
def n18_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4 : LevelN true n18_T 4 n18_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xac84]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 1 = n18_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 5 :=
  lowSearch n18_B n18_l4 (by decide +kernel)
def n19_T : Nat := 0x3eee3eee3eee3eee
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n19_B n15_B n15_L (by decide +kernel)
def n19_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n19_s0
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n19_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0,1,2]
def n19_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4 : LevelN true n19_T 4 n19_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 1 = n19_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 :=
  lowSearch n19_B n19_l4 (by decide +kernel)
def n20_T : Nat := 0x3fc8ea003fc8ea
def n20_R : List Nat := [0,1,2,3,4]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n20_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s1 : SliceProp true n20_R n20_T (0xaaaaaaaa,4,[4,3,2,1],true) :=
  mkSlice (w := 1) n20_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s2 : SliceProp true n20_R n20_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n20_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s3 : SliceProp true n20_R n20_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n20_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s4 : SliceProp true n20_R n20_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n20_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s5 : SliceProp true n20_R n20_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n20_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s6 : SliceProp true n20_R n20_T (0xffff,4,[1,0,2,3],false) :=
  mkSlice (w := 0) n20_B n1_B n1_L (by decide +kernel)
def n20_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,4,[4,3,2,1],true),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,4,3],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[0,4,1,2],false),(0xffff,4,[1,0,2,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n20_s0
  · exact n20_s1
  · exact n20_s2
  · exact n20_s3
  · exact n20_s4
  · exact n20_s5
  · exact n20_s6
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(0,[]),(2,[(1,0,3)]),(5,[(1,0,1)]),(1,[]),(2,[]),(5,[]),(4,[]),(3,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[1,3,5,6,7,11,14,15,16,17,18,19,20,21],[0,2,4,8,9,10,12,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,8,32,64,0x80,0x800,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n20_QM : List Nat := [1,4,16,0x100,0x200,0x400,0x1000,0x2000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 9 9 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [1,5,0,6,2,3,4,7,8]
def n20_d5 := [[EE,EL,FJ,FX,GQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5 : LevelN true n20_T 5 n20_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x223412]) n20_cfg (LevelN_nil true n20_T 4) rfl rfl (by decide +kernel)
def n20_x5 := toC16 n20_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len5 : 1 = n20_d5.length := by decide +kernel
def n20_d6 := [[CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l6 : LevelN true n20_T 6 n20_d6 :=
  levelStep_fast (nl := 1) (nx := n20_x5) (hintWords 16 128 [0x6600870666605505555555555011910111111111111]) n20_cfg n20_l5 n20_len5 rfl (by decide +kernel)
def n20_x6 := toC16 n20_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len6 : 1 = n20_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 7 :=
  lowSearch n20_B n20_l6 (by decide +kernel)
def n21_T : Nat := 0x1e1e1e1e1e1e1e1e
def n21_R : List Nat := [0,1,2]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,8,16]
def n21_QM : List Nat := [1,32,64,0x80]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 15 4 4 16 0x1111 0xffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := []
def n21_d1 := [[EJ,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l1 : LevelN true n21_T 1 n21_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n21_cfg (LevelN_nil true n21_T 0) rfl rfl (by decide +kernel)
def n21_x1 := toC16 n21_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len1 : 1 = n21_d1.length := by decide +kernel
def n21_d2 := [[CZ,EJ,EL],[EJ,EL],[BC,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l2 : LevelN true n21_T 2 n21_d2 :=
  levelStep_fast (nl := 1) (nx := n21_x1) (hintWords 2 512 [0]) n21_cfg n21_l1 n21_len1 rfl (by decide +kernel)
def n21_x2 := toC16 n21_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len2 : 3 = n21_d2.length := by decide +kernel
def n21_d3 := [[CZ,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3 : LevelN true n21_T 3 n21_d3 :=
  levelStep_fast (nl := 3) (nx := n21_x2) (hintWords 8 170 [0x5458]) n21_cfg n21_l2 n21_len2 rfl (by decide +kernel)
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)
def n22_T : Nat := 0x7f807f807f807f8
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n22_B n21_B n21_L (by decide +kernel)
def n22_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400]
def n22_QM : List Nat := [1,2,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,1,2]
def n22_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x24000]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)
def n23_T : Nat := 0x3fe03fe03fe03fe
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n23_B n15_B n15_L (by decide +kernel)
def n23_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200]
def n23_QM : List Nat := [1,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0,1,2,3,4]
def n23_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4 : LevelN true n23_T 4 n23_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)
def n24_T : Nat := 0xbfc0bfc0bfc0bfc
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n24_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s1 : SliceProp true n24_R n24_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n24_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s2 : SliceProp true n24_R n24_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n24_B n2_B n2_L (by decide +kernel)
def n24_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n24_s0
  · exact n24_s1
  · exact n24_s2
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(1,0,2)]),(1,[(2,0,2),(1,1,3)]),(1,[(2,0,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x800]
def n24_QM : List Nat := [1,2,0x400,0x1000,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,2,1,4,3,5]
def n24_d3 := [[CZ,EE,EO,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3 : LevelN true n24_T 3 n24_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
def n24_d4 := [[CZ,DL,EE,EL,FJ],[CZ,EE,EL,FJ,FT],[AG,CZ,EE,EL,FJ],[BF,CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 1) (nx := n24_x3) (hintWords 8 170 [0x22ac402c1]) n24_cfg n24_l3 n24_len3 rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 4 = n24_d4.length := by decide +kernel
def n24_d5 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5 : LevelN true n24_T 5 n24_d5 :=
  levelStep_fast (nl := 4) (nx := n24_x4) (hintWords 16 128 [0x22229876222222000010010000000010]) n24_cfg n24_l4 n24_len4 rfl (by decide +kernel)
def n24_x5 := toC16 n24_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len5 : 1 = n24_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 6 :=
  lowSearch n24_B n24_l5 (by decide +kernel)
def n25_T : Nat := 0x3de03de03de03de
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n25_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n25_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s2 : SliceProp true n25_R n25_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n25_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s3 : SliceProp true n25_R n25_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n25_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s4 : SliceProp true n25_R n25_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n25_B n3_B n3_L (by decide +kernel)
def n25_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,3,[3,2,1],true),(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0xff,4,[1,0,2],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n25_s0
  · exact n25_s1
  · exact n25_s2
  · exact n25_s3
  · exact n25_s4
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(0,[]),(2,[]),(4,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,2,3,4,6,7,8,9],[0,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,4,8,16,64,0x80,0x100,0x200]
def n25_QM : List Nat := [1,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [1,2,0,3,4]
def n25_d5 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5 : LevelN true n25_T 5 n25_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x925b6c92c90940810424c2]) n25_cfg (LevelN_nil true n25_T 4) rfl rfl (by decide +kernel)
def n25_x5 := toC16 n25_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len5 : 1 = n25_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 6 :=
  lowSearch n25_B n25_l5 (by decide +kernel)
def n26_T : Nat := 0x3fddea003fddea
def n26_R : List Nat := [0,1,2,3,4]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n26_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0xaaaaaaaa,4,[4,3,2,1],true) :=
  mkSlice (w := 1) n26_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s2 : SliceProp true n26_R n26_T (0x3030303,4,[0,4,3],false) :=
  mkSlice (w := 0) n26_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s3 : SliceProp true n26_R n26_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n26_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s4 : SliceProp true n26_R n26_T (0xf0f0f0f,6,[1,0,4,3],false) :=
  mkSlice (w := 0) n26_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s5 : SliceProp true n26_R n26_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n26_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s6 : SliceProp true n26_R n26_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n26_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s7 : SliceProp true n26_R n26_T (0xffff,6,[1,2,0,3],false) :=
  mkSlice (w := 0) n26_B n4_B n4_L (by decide +kernel)
def n26_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,4,[4,3,2,1],true),(0x3030303,4,[0,4,3],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,6,[1,0,4,3],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff,5,[0,4,1,2],false),(0xffff,6,[1,2,0,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n26_s0
  · exact n26_s1
  · exact n26_s2
  · exact n26_s3
  · exact n26_s4
  · exact n26_s5
  · exact n26_s6
  · exact n26_s7
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(6,[]),(2,[]),(5,[]),(3,[(1,0,2)]),(4,[(1,1,3)]),(5,[(1,0,2)]),(7,[]),(7,[(1,2,3)]),(4,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[1,3,5,6,7,8,10,11,12,14,15,16,17,18,19,20,21],[0,2,4,9,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,8,32,64,0x80,0x100,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n26_QM : List Nat := [1,4,16,0x200,0x2000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 12 12 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [3,4,0,2,1,5,9,6,11,7,8,10]
def n26_d6 := [[CZ,EE,EL,FJ,FR,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6 : LevelN true n26_T 6 n26_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x2a29235224330204871233323366]) n26_cfg (LevelN_nil true n26_T 5) rfl rfl (by decide +kernel)
def n26_x6 := toC16 n26_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len6 : 1 = n26_d6.length := by decide +kernel
def n26_d7 := [[CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7 : LevelN true n26_T 7 n26_d7 :=
  levelStep_fast (nl := 1) (nx := n26_x6) (hintWords 16 128 [0x939354543b4553040404030540b499199131c341514001]) n26_cfg n26_l6 n26_len6 rfl (by decide +kernel)
def n26_x7 := toC16 n26_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len7 : 1 = n26_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 8 :=
  lowSearch n26_B n26_l7 (by decide +kernel)
def n27_T : Nat := 0x2828282828282828
def n27_R : List Nat := [0,1,2]
def n27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [8,32]
def n27_QM : List Nat := [1,2,4,16,64,0x80]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 63 2 6 64 65 0xfff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := []
def n27_d1 := [[CH,CS],[AT,BC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l1 : LevelN true n27_T 1 n27_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n27_cfg (LevelN_nil true n27_T 0) rfl rfl (by decide +kernel)
def n27_x1 := toC16 n27_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len1 : 2 = n27_d1.length := by decide +kernel
def n27_d2 := [[CH,CZ,EL],[AT,CZ,EE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2 : LevelN true n27_T 2 n27_d2 :=
  levelStep_fast (nl := 2) (nx := n27_x1) (hintWords 2 512 [2]) n27_cfg n27_l1 n27_len1 rfl (by decide +kernel)
def n27_x2 := toC16 n27_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len2 : 2 = n27_d2.length := by decide +kernel
def n27_d3 := [[CZ,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3 : LevelN true n27_T 3 n27_d3 :=
  levelStep_fast (nl := 2) (nx := n27_x2) (hintWords 4 256 [0x6c]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 1 = n27_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 :=
  lowSearch n27_B n27_l3 (by decide +kernel)
def n28_T : Nat := 0x2ec02ec02ec02ec
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n28_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n28_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s2 : SliceProp true n28_R n28_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n28_B n0_B n0_L (by decide +kernel)
def n28_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n28_s0
  · exact n28_s1
  · exact n28_s2
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [4,8,32,64,0x80,0x200]
def n28_QM : List Nat := [1,2,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,2,1]
def n28_d5 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5 : LevelN true n28_T 5 n28_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xaa55a9a00000100]) n28_cfg (LevelN_nil true n28_T 4) rfl rfl (by decide +kernel)
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 1 = n28_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 :=
  lowSearch n28_B n28_l5 (by decide +kernel)
def n29_T : Nat := 0x2eea2eea2eea2eea
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n29_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n29_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s2 : SliceProp true n29_R n29_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n29_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s3 : SliceProp true n29_R n29_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n29_B n14_B n14_L (by decide +kernel)
def n29_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n29_s0
  · exact n29_s1
  · exact n29_s2
  · exact n29_s3
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n29_QM : List Nat := [1,4,16,0x100,0x1000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0,1,2,3]
def n29_d4 := [[CZ,EE,EK,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [1]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
def n29_d5 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5 : LevelN true n29_T 5 n29_d5 :=
  levelStep_fast (nl := 1) (nx := n29_x4) (hintWords 8 170 [0x28c01200024069364b000]) n29_cfg n29_l4 n29_len4 rfl (by decide +kernel)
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
  mkSlice (w := 1) n30_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n30_B n5_B n5_L (by decide +kernel)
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [0,1]
def n30_d3 := [[CH,EE,EL,FJ],[AJ,CZ,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3 : LevelN true n30_T 3 n30_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 2 = n30_d3.length := by decide +kernel
def n30_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4 : LevelN true n30_T 4 n30_d4 :=
  levelStep_fast (nl := 2) (nx := n30_x3) (hintWords 4 256 [0xd2]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 1 = n30_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 :=
  lowSearch n30_B n30_l4 (by decide +kernel)
def n31_T : Nat := 0x8b8fccc08b8fccc
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,8,12),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x55555555,6,[2,1,3,4],false) :=
  mkSlice (w := 0) n31_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n31_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n31_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n31_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s4 : SliceProp true n31_R n31_T (0xff00ff,5,[0,2,1,4],false) :=
  mkSlice (w := 0) n31_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s5 : SliceProp true n31_R n31_T (0xff00ff00,4,[1,0,2,4],false) :=
  mkSlice (w := 8) n31_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s6 : SliceProp true n31_R n31_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n31_B n30_B n30_L (by decide +kernel)
def n31_Z : List SliceD := [(0x55555555,6,[2,1,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x11111111,4,[2,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff,5,[0,2,1,4],false),(0xff00ff00,4,[1,0,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
  · exact n31_s4
  · exact n31_s5
  · exact n31_s6
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(0,[]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(1,[]),(2,[]),(3,[]),(0,[(1,1,2)]),(1,[(1,0,2)]),(3,[(1,1,2)]),(6,[]),(1,[(3,0,3)]),(3,[(3,1,3)]),(0,[(3,2,3)]),(3,[(3,2,3)]),(1,[(3,2,3)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[2,3,6,7,10,11,12,13,14,15,19,20,21,23,27],[0,1,4,5,8,9,16,17,18,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000]
def n31_QM : List Nat := [1,2,16,32,0x100,0x200,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 18 18 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [1,2,0,8,12,7,6,5,14,9,15,11,10,13,4,3,16,17]
def n31_d5 := [[CZ,EE,EL,FJ,FS,FX],[CZ,EE,EF,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5 : LevelN true n31_T 5 n31_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xcb2]) n31_cfg (LevelN_nil true n31_T 4) rfl rfl (by decide +kernel)
def n31_x5 := toC16 n31_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len5 : 2 = n31_d5.length := by decide +kernel
def n31_d6 := [[CZ,EE,EL,FJ,FT,FX],[BH,CZ,EE,EL,FJ,FX],[AK,CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6 : LevelN true n31_T 6 n31_d6 :=
  levelStep_fast (nl := 2) (nx := n31_x5) (hintWords 32 102 [0x1084200058f8bc0108601404e198441785ce63187614e519c01081c84388c108a5315a20b032080214042b08020084203ad493052108822080e9]) n31_cfg n31_l5 n31_len5 rfl (by decide +kernel)
def n31_x6 := toC16 n31_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len6 : 3 = n31_d6.length := by decide +kernel
def n31_d7 := [[CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l7 : LevelN true n31_T 7 n31_d7 :=
  levelStep_fast (nl := 3) (nx := n31_x6) (hintWords 32 102 [0x2806010c62008421009b18701e4041d07308421080210042108c210842]) n31_cfg n31_l6 n31_len6 rfl (by decide +kernel)
def n31_x7 := toC16 n31_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len7 : 1 = n31_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 8 :=
  lowSearch n31_B n31_l7 (by decide +kernel)
def n32_T : Nat := 0x1aea1aea1aea1aea
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n32_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n32_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n32_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n32_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s4 : SliceProp true n32_R n32_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n32_B n10_B n10_L (by decide +kernel)
def n32_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
  · exact n32_s4
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(1,[]),(0,[]),(3,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x1000]
def n32_QM : List Nat := [1,4,16,0x100,0x400,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [1,4,0,2,3]
def n32_d5 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5 : LevelN true n32_T 5 n32_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x92610418209092649120c2]) n32_cfg (LevelN_nil true n32_T 4) rfl rfl (by decide +kernel)
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 1 = n32_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 6 :=
  lowSearch n32_B n32_l5 (by decide +kernel)
def n33_T : Nat := 0x88f088f088f088f0
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n33_B n5_B n5_L (by decide +kernel)
def n33_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n33_s0
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [16,32,64,0x80,0x800,0x8000]
def n33_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0]
def n33_d3 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3 : LevelN true n33_T 3 n33_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n33_cfg (LevelN_nil true n33_T 2) rfl rfl (by decide +kernel)
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 1 = n33_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 4 :=
  lowSearch n33_B n33_l3 (by decide +kernel)
def n34_T : Nat := 0xaba0aba0aba0aba
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,8,16,32,0x80,0x200,0x800]
def n34_QM : List Nat := [1,4,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := []
def n34_d3 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3 : LevelN true n34_T 3 n34_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)
def n35_T : Nat := 0xefe0efe0efe0efe
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n35_B n14_B n14_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n35_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0]
def n35_d3 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)
def n36_T : Nat := 0x3eefeee03eefeee
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n36_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n36_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n36_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n36_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s4 : SliceProp true n36_R n36_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n36_B n16_B n16_L (by decide +kernel)
def n36_Z : List SliceD := [(0x33333333,6,[0,3,2,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
  · exact n36_s4
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(3,[]),(4,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,4,8,16,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n36_QM : List Nat := [1,16,0x100,0x10000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 5 5 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [3,1,0,4,2]
def n36_d6 := [[CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6 : LevelN true n36_T 6 n36_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x6db6c10582099246db24206491b6c8052492]) n36_cfg (LevelN_nil true n36_T 5) rfl rfl (by decide +kernel)
def n36_x6 := toC16 n36_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len6 : 1 = n36_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 7 :=
  lowSearch n36_B n36_l6 (by decide +kernel)
def n37_T : Nat := 0x6ac06ac06ac06ac0
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,4,[3,1,2],false) :=
  mkSlice (w := 1) n37_B n11_B n11_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,4,[3,1,2],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n37_s0
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[6,7,9,11,13,14],[0,1,2,3,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000]
def n37_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x8000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [0,1,2,3]
def n37_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4 : LevelN true n37_T 4 n37_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe5400]) n37_cfg (LevelN_nil true n37_T 3) rfl rfl (by decide +kernel)
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 1 = n37_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 5 :=
  lowSearch n37_B n37_l4 (by decide +kernel)
def n38_T : Nat := 0x8f808f808f808f8
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n38_B n14_B n14_L (by decide +kernel)
def n38_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n38_s0
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [8,16,32,64,0x80,0x800]
def n38_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [0]
def n38_d3 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3 : LevelN true n38_T 3 n38_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 4 :=
  lowSearch n38_B n38_l3 (by decide +kernel)
def n39_T : Nat := 0x3eeefaaa3eeefaaa
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n39_B n37_B n37_L (by decide +kernel)
def n39_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,3)]),(0,[(0,1,2)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,3,5,7,9,11,12,13,14,15,17,18,19,21,22,23,25,26,27,28,29],[0,2,4,6,8,10,16,20,24,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000]
def n39_QM : List Nat := [1,4,16,64,0x100,0x400,0x10000,0x100000,0x1000000,0x40000000,0x80000000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 6 6 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,1,2,3,4,5]
def n39_d5 := [[CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5 : LevelN true n39_T 5 n39_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x2c24b400]) n39_cfg (LevelN_nil true n39_T 4) rfl rfl (by decide +kernel)
def n39_x5 := toC16 n39_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len5 : 1 = n39_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 6 :=
  lowSearch n39_B n39_l5 (by decide +kernel)
def n40_T : Nat := 0xefa0efa0efa0efa
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n40_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n40_B n15_B n15_L (by decide +kernel)
def n40_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n40_s0
  · exact n40_s1
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n40_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,1,2,3]
def n40_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4 : LevelN true n40_T 4 n40_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x14e4]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)
def n41_T : Nat := 0x6e6e6e6e6e6e6e6e
def n41_R : List Nat := [0,1,2]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,4,8,32,64]
def n41_QM : List Nat := [1,16,0x80]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 7 5 3 8 0x1249 0x7fff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := []
def n41_d1 := [[CU,EE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l1 : LevelN true n41_T 1 n41_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n41_cfg (LevelN_nil true n41_T 0) rfl rfl (by decide +kernel)
def n41_x1 := toC16 n41_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len1 : 1 = n41_d1.length := by decide +kernel
def n41_d2 := [[CS,CZ,EE],[AT,CZ,EE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2 : LevelN true n41_T 2 n41_d2 :=
  levelStep_fast (nl := 1) (nx := n41_x1) (hintWords 2 512 [1]) n41_cfg n41_l1 n41_len1 rfl (by decide +kernel)
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 2 = n41_d2.length := by decide +kernel
def n41_d3 := [[CZ,EE,EL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3 : LevelN true n41_T 3 n41_d3 :=
  levelStep_fast (nl := 2) (nx := n41_x2) (hintWords 4 256 [0xe4]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)
def n42_T : Nat := 0x6aea6aea6aea6aea
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n42_B n41_B n41_L (by decide +kernel)
def n42_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def n42_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x8000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [0,1,2,3,4]
def n42_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4 : LevelN true n42_T 4 n42_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 1 = n42_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 5 :=
  lowSearch n42_B n42_l4 (by decide +kernel)
def n43_T : Nat := 0xa8ecec00a8ecec
def n43_R : List Nat := [0,1,2,3,4]
def n43_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,19,27),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
def n43_Z : List SliceD := []
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by simp [n43_Z]
def n43_C : List (Nat × List (Nat × Nat × Nat)) := []
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[2,3,5,6,7,10,11,13,14,15,19,21,23],[0,1,4,8,9,12,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000]
def n43_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 0 0 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := []
def n43_d4 := [[CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 5 :=
  lowSearch n43_B n43_l4 (by decide +kernel)
def n44_T : Nat := 0x1afa1afa1afa1afa
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n44_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n44_B n14_B n14_L (by decide +kernel)
def n44_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n44_s0
  · exact n44_s1
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n44_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [0,1,2,3]
def n44_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4 : LevelN true n44_T 4 n44_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe114]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 :=
  lowSearch n44_B n44_l4 (by decide +kernel)
def n45_T : Nat := 0x1aba1aba1aba1aba
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n45_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n45_B n5_B n5_L (by decide +kernel)
def n45_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n45_s0
  · exact n45_s1
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,8,16,32,0x80,0x200,0x800,0x1000]
def n45_QM : List Nat := [1,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [3,0,1,2]
def n45_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff90]) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 1 = n45_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 5 :=
  lowSearch n45_B n45_l4 (by decide +kernel)
def n46_T : Nat := 0x8a808a808a808a8
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
def n46_Z : List SliceD := []
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by simp [n46_Z]
def n46_C : List (Nat × List (Nat × Nat × Nat)) := []
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [8,32,0x80,0x800]
def n46_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := []
def n46_d3 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3 : LevelN true n46_T 3 n46_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n46_cfg (LevelN_nil true n46_T 2) rfl rfl (by decide +kernel)
def n46_x3 := toC16 n46_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len3 : 1 = n46_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 4 :=
  lowSearch n46_B n46_l3 (by decide +kernel)
def n47_T : Nat := 0x788af880788af88
def n47_R : List Nat := [0,1,2,3,4]
def n47_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,11,27)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n47_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n47_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xf0f0f0f,5,[3,0,1,4],false) :=
  mkSlice (w := 0) n47_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n47_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s4 : SliceProp true n47_R n47_T (0xff00ff00,4,[4,2,1,0],true) :=
  mkSlice (w := 8) n47_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s5 : SliceProp true n47_R n47_T (0xffff,4,[0,3,1,2],false) :=
  mkSlice (w := 0) n47_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s6 : SliceProp true n47_R n47_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n47_B n12_B n12_L (by decide +kernel)
def n47_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[3,0,1,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,4,[4,2,1,0],true),(0xffff,4,[0,3,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
  · exact n47_s4
  · exact n47_s5
  · exact n47_s6
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(5,[]),(0,[(0,1,2)]),(3,[]),(0,[(2,2,3)]),(2,[]),(1,[]),(4,[]),(6,[]),(0,[(3,1,2)]),(6,[(3,2,3)]),(0,[(0,2,3)]),(2,[(0,0,3)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[]],[3,7,8,9,10,11,13,15,19,23,24,25,26],[0,1,2,4,5,6,12,14,16,17,18,20,21,22,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [8,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x80000,0x800000,0x1000000,0x2000000,0x4000000]
def n47_QM : List Nat := [1,2,4,16,32,64,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 13 13 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [0,3,1,9,5,8,7,11,6,2,10,12,4]
def n47_d5 := [[AV,CZ,EE,FJ,FX],[CZ,EE,EL,FD,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5 : LevelN true n47_T 5 n47_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x417cb1bba799999923]) n47_cfg (LevelN_nil true n47_T 4) rfl rfl (by decide +kernel)
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 2 = n47_d5.length := by decide +kernel
def n47_d6 := [[CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6 : LevelN true n47_T 6 n47_d6 :=
  levelStep_fast (nl := 2) (nx := n47_x5) (hintWords 16 128 [0x1888e13531d3535518816776533510000100000330000000]) n47_cfg n47_l5 n47_len5 rfl (by decide +kernel)
def n47_x6 := toC16 n47_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len6 : 1 = n47_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 7 :=
  lowSearch n47_B n47_l6 (by decide +kernel)
def n48_T : Nat := 0xada0ada0ada0ada
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n48_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n48_B n14_B n14_L (by decide +kernel)
def n48_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xcccc,3,[0,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n48_s0
  · exact n48_s1
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,3,4,6,7,9,11],[0,2,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,8,16,64,0x80,0x200,0x800]
def n48_QM : List Nat := [1,4,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [0,1,2,3]
def n48_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4 : LevelN true n48_T 4 n48_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe144]) n48_cfg (LevelN_nil true n48_T 3) rfl rfl (by decide +kernel)
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 1 = n48_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 5 :=
  lowSearch n48_B n48_l4 (by decide +kernel)
def n49_T : Nat := 0xbee0bee0bee0bee
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n49_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n49_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n49_B n3_B n3_L (by decide +kernel)
def n49_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,1,2)]),(0,[(3,1,2)]),(2,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[]],[1,2,3,5,6,7,8,9,11],[0,4,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x800]
def n49_QM : List Nat := [1,16,0x400,0x1000,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [0,4,1,3,2]
def n49_d3 := [[AX,CZ,EE,FJ],[DI,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3 : LevelN true n49_T 3 n49_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 2 = n49_d3.length := by decide +kernel
def n49_d4 := [[CZ,EE,EL,FJ,FT],[BF,CZ,EE,EL,FJ],[AV,CZ,EE,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4 : LevelN true n49_T 4 n49_d4 :=
  levelStep_fast (nl := 2) (nx := n49_x3) (hintWords 8 170 [0x6d41ac]) n49_cfg n49_l3 n49_len3 rfl (by decide +kernel)
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 3 = n49_d4.length := by decide +kernel
def n49_d5 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5 : LevelN true n49_T 5 n49_d5 :=
  levelStep_fast (nl := 3) (nx := n49_x4) (hintWords 8 170 [0xf24931a61840000001001]) n49_cfg n49_l4 n49_len4 rfl (by decide +kernel)
def n49_x5 := toC16 n49_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len5 : 1 = n49_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 6 :=
  lowSearch n49_B n49_l5 (by decide +kernel)
def n50_T : Nat := 0xaff8f800aff8f8
def n50_R : List Nat := [0,1,2,3,4]
def n50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xaaaaaaaa,4,[1,2,4,3],false) :=
  mkSlice (w := 1) n50_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0x33333333,5,[2,0,4,3],false) :=
  mkSlice (w := 0) n50_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s2 : SliceProp true n50_R n50_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n50_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s3 : SliceProp true n50_R n50_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n50_B n38_B n38_L (by decide +kernel)
def n50_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,4,3],false),(0x33333333,5,[2,0,4,3],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,4,3],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n50_s0
  · exact n50_s1
  · exact n50_s2
  · exact n50_s3
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(2,[(2,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(0,0,3)]),(2,[(2,0,3)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(2,[(1,1,3)]),(2,[(3,1,3)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[3,4,5,6,7,11,12,13,14,15,16,17,18,19,21,23],[0,1,2,8,9,10,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000]
def n50_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n50_C16 := toC16 n50_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 17 17 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n50_PM n50_QM n50_C16 [] := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_h : List Nat := [2,0,1,3,13,16,4,5,6,7,8,9,10,11,12,14,15]
def n50_d6 := [[CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6 : LevelN true n50_T 6 n50_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [0x841ee6b581585414844210c4210842088431040801c06014040040310042]) n50_cfg (LevelN_nil true n50_T 5) rfl rfl (by decide +kernel)
def n50_x6 := toC16 n50_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len6 : 1 = n50_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 7 :=
  lowSearch n50_B n50_l6 (by decide +kernel)
def n51_T : Nat := 0x7fa07fa07fa07fa
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n51_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n51_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n51_B n41_B n41_L (by decide +kernel)
def n51_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,0,2)]),(0,[(2,0,2),(1,1,3)]),(0,[(2,0,2)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x200,0x400]
def n51_QM : List Nat := [1,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n51_PM n51_QM n51_C16 [] := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_h : List Nat := [0,1,2,4,3,5]
def n51_d3 := [[CZ,EE,EN,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3 : LevelN true n51_T 3 n51_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 1 = n51_d3.length := by decide +kernel
def n51_d4 := [[CV,CZ,EE,EL,FJ],[CZ,EE,EL,FJ,FR],[AF,CZ,EE,EL,FJ],[BR,CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4 : LevelN true n51_T 4 n51_d4 :=
  levelStep_fast (nl := 1) (nx := n51_x3) (hintWords 8 170 [0x2a8c522d1]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 4 = n51_d4.length := by decide +kernel
def n51_d5 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5 : LevelN true n51_T 5 n51_d5 :=
  levelStep_fast (nl := 4) (nx := n51_x4) (hintWords 16 128 [0x2111110000009876000000121111]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_x5 := toC16 n51_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len5 : 1 = n51_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 6 :=
  lowSearch n51_B n51_l5 (by decide +kernel)
def n52_T : Nat := 0x7aa07aa07aa07aa
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n52_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n52_B n41_B n41_L (by decide +kernel)
def n52_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,3,1],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n52_s0
  · exact n52_s1
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(1,[]),(1,[(2,1,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x400]
def n52_QM : List Nat := [1,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n52_PM n52_QM n52_C16 [] := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_h : List Nat := [0,2,1,3]
def n52_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4 : LevelN true n52_T 4 n52_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xac24]) n52_cfg (LevelN_nil true n52_T 3) rfl rfl (by decide +kernel)
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 1 = n52_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 5 :=
  lowSearch n52_B n52_l4 (by decide +kernel)
def n53_T : Nat := 0x7aafaaa07aafaaa
def n53_R : List Nat := [0,1,2,3,4]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,8,12),(3,4,12),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x11111111,4,[3,2,4],false) :=
  mkSlice (w := 0) n53_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n53_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n53_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s3 : SliceProp true n53_R n53_T (0xf0f0f0f,5,[0,3,4,1],false) :=
  mkSlice (w := 0) n53_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s4 : SliceProp true n53_R n53_T (0x30303030,3,[0,3,4],false) :=
  mkSlice (w := 4) n53_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s5 : SliceProp true n53_R n53_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n53_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s6 : SliceProp true n53_R n53_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n53_B n52_B n52_L (by decide +kernel)
def n53_Z : List SliceD := [(0x11111111,4,[3,2,4],false),(0x33333333,6,[0,3,2,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,5,[0,3,4,1],false),(0x30303030,3,[0,3,4],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n53_s0
  · exact n53_s1
  · exact n53_s2
  · exact n53_s3
  · exact n53_s4
  · exact n53_s5
  · exact n53_s6
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[]),(5,[]),(6,[]),(0,[]),(1,[]),(2,[]),(5,[(1,0,2)]),(2,[(1,0,1)]),(2,[(3,0,3)]),(5,[(3,0,3)]),(5,[(3,2,3)]),(2,[(3,1,3)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[[]],[1,3,5,7,9,11,12,13,14,15,17,19,21,23,24,25,26],[0,2,4,6,8,10,16,18,20,22,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000,0x4000000]
def n53_QM : List Nat := [1,4,16,64,0x100,0x400,0x10000,0x40000,0x100000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n53_C16 := toC16 n53_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 13 13 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n53_PM n53_QM n53_C16 [] := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_h : List Nat := [0,2,4,3,1,6,10,7,5,11,8,9,12]
def n53_d5 := [[CZ,EE,EL,EX,FJ,FX],[CZ,DG,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5 : LevelN true n53_T 5 n53_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xc30]) n53_cfg (LevelN_nil true n53_T 4) rfl rfl (by decide +kernel)
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 2 = n53_d5.length := by decide +kernel
def n53_d6 := [[CZ,EE,EL,EZ,FJ,FX],[BS,CZ,EE,EL,FJ,FX],[AY,CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l6 : LevelN true n53_T 6 n53_d6 :=
  levelStep_fast (nl := 2) (nx := n53_x5) (hintWords 16 128 [0x3b10000130b00010c010b020000600040040e03aaa33aa4933344434a22a1001404464903377030d0207010100807060000400008007701000140]) n53_cfg n53_l5 n53_len5 rfl (by decide +kernel)
def n53_x6 := toC16 n53_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len6 : 3 = n53_d6.length := by decide +kernel
def n53_d7 := [[CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l7 : LevelN true n53_T 7 n53_d7 :=
  levelStep_fast (nl := 3) (nx := n53_x6) (hintWords 16 128 [0x223322f131221221653354222222154651e334222214d1464454]) n53_cfg n53_l6 n53_len6 rfl (by decide +kernel)
def n53_x7 := toC16 n53_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len7 : 1 = n53_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 8 :=
  lowSearch n53_B n53_l7 (by decide +kernel)
def n54_T : Nat := 0xefafeaa0efafeaa
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,2,10),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n54_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0xcccccccc,5,[0,3,2,4],false) :=
  mkSlice (w := 2) n54_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0x30303030,4,[0,3,4],false) :=
  mkSlice (w := 4) n54_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n54_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s4 : SliceProp true n54_R n54_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n54_B n40_B n40_L (by decide +kernel)
def n54_Z : List SliceD := [(0x33333333,6,[0,2,3,4],false),(0xcccccccc,5,[0,3,2,4],false),(0x30303030,4,[0,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
  · exact n54_s4
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(2,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(4,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,3,5,7,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27],[0,2,4,6,8,16,18,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,8,32,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n54_QM : List Nat := [1,4,16,64,0x100,0x10000,0x40000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n54_C16 := toC16 n54_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 6 6 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 [] := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_h : List Nat := [0,5,2,1,3,4]
def n54_d6 := [[CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6 : LevelN true n54_T 6 n54_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x34db6d55128000025008002db612d2490000]) n54_cfg (LevelN_nil true n54_T 5) rfl rfl (by decide +kernel)
def n54_x6 := toC16 n54_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len6 : 1 = n54_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 7 :=
  lowSearch n54_B n54_l6 (by decide +kernel)
def n55_T : Nat := 0x1eee1eee1eee1eee
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n55_B n21_B n21_L (by decide +kernel)
def n55_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n55_s0
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000]
def n55_QM : List Nat := [1,16,0x100,0x2000,0x4000,0x8000]
def n55_C16 := toC16 n55_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n55_PM n55_QM n55_C16 [] := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_h : List Nat := [1,0,2,3]
def n55_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4 : LevelN true n55_T 4 n55_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x55780]) n55_cfg (LevelN_nil true n55_T 3) rfl rfl (by decide +kernel)
def n55_x4 := toC16 n55_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len4 : 1 = n55_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 5 :=
  lowSearch n55_B n55_l4 (by decide +kernel)
def n56_T : Nat := 0x2ac02ac02ac02ac0
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n56_B n0_B n0_L (by decide +kernel)
def n56_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n56_s0
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n56_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n56_C16 := toC16 n56_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n56_PM n56_QM n56_C16 [] := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_h : List Nat := [0,1,2]
def n56_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4 : LevelN true n56_T 4 n56_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n56_cfg (LevelN_nil true n56_T 3) rfl rfl (by decide +kernel)
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 1 = n56_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 5 :=
  lowSearch n56_B n56_l4 (by decide +kernel)
def n57_T : Nat := 0x1aaa1aaa1aaa1aaa
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n57_B n10_B n10_L (by decide +kernel)
def n57_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n57_s0
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[1,3,5,7,9,11,12],[0,2,4,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x1000]
def n57_QM : List Nat := [1,4,16,64,0x100,0x400,0x2000,0x4000,0x8000]
def n57_C16 := toC16 n57_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n57_PM n57_QM n57_C16 [] := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_h : List Nat := [0,1,2,3,4]
def n57_d4 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4 : LevelN true n57_T 4 n57_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23011]) n57_cfg (LevelN_nil true n57_T 3) rfl rfl (by decide +kernel)
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 1 = n57_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 5 :=
  lowSearch n57_B n57_l4 (by decide +kernel)
def n58_T : Nat := 0x7a807a807a807a8
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n58_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s1 : SliceProp true n58_R n58_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n58_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s2 : SliceProp true n58_R n58_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n58_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s3 : SliceProp true n58_R n58_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n58_B n11_B n11_L (by decide +kernel)
def n58_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n58_s0
  · exact n58_s1
  · exact n58_s2
  · exact n58_s3
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [8,32,0x80,0x100,0x200,0x400]
def n58_QM : List Nat := [1,2,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n58_C16 := toC16 n58_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n58_PM n58_QM n58_C16 [] := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_h : List Nat := [0,1,3,2]
def n58_d5 := [[CZ,EE,EL,FJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l5 : LevelN true n58_T 5 n58_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff002005555004]) n58_cfg (LevelN_nil true n58_T 4) rfl rfl (by decide +kernel)
def n58_x5 := toC16 n58_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len5 : 1 = n58_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 6 :=
  lowSearch n58_B n58_l5 (by decide +kernel)
def n59_T : Nat := 0x7a8a8a807a8a8a8
def n59_R : List Nat := [0,1,2,3,4]
def n59_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,16,24),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n59_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s1 : SliceProp true n59_R n59_T (0x33333333,5,[0,3,4,2],false) :=
  mkSlice (w := 0) n59_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s2 : SliceProp true n59_R n59_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n59_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s3 : SliceProp true n59_R n59_T (0xf0f0f0f,5,[0,3,4,1],false) :=
  mkSlice (w := 0) n59_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s4 : SliceProp true n59_R n59_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n59_B n58_B n58_L (by decide +kernel)
def n59_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,3,4,2],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,3,4,1],false),(0xff00ff00,6,[0,1,2,4],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n59_s0
  · exact n59_s1
  · exact n59_s2
  · exact n59_s3
  · exact n59_s4
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[3,5,7,11,13,15,19,21,23,24,25,26],[0,1,2,4,6,8,9,10,12,14,16,17,18,20,22,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [8,32,0x80,0x800,0x2000,0x8000,0x80000,0x200000,0x800000,0x1000000,0x2000000,0x4000000]
def n59_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n59_C16 := toC16 n59_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 5 5 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n59_PM n59_QM n59_C16 [] := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_h : List Nat := [0,1,4,3,2]
def n59_d6 := [[CZ,EE,EL,FJ,FX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l6 : LevelN true n59_T 6 n59_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x49249246db6db24924924a240000000000000]) n59_cfg (LevelN_nil true n59_T 5) rfl rfl (by decide +kernel)
def n59_x6 := toC16 n59_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len6 : 1 = n59_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 7 :=
  lowSearch n59_B n59_l6 (by decide +kernel)
def n60_T : Nat := 0x770074447fff7888
def n60_R : List Nat := [0,1,2,3,4,5]
def n60_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,0,16),(5,2,34)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0x5555555555555555,7,[3,1,2,4,5],false) :=
  mkSlice (w := 0) n60_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s1 : SliceProp true n60_R n60_T (0xaaaaaaaaaaaaaaaa,7,[4,3,2,5,1],false) :=
  mkSlice (w := 1) n60_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s2 : SliceProp true n60_R n60_T (0x1111111111111111,4,[3,4,2,5],false) :=
  mkSlice (w := 0) n60_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s3 : SliceProp true n60_R n60_T (0xcccccccccccccccc,8,[4,3,2,5,0],false) :=
  mkSlice (w := 2) n60_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s4 : SliceProp true n60_R n60_T (0xf0f0f0f0f0f0f0f,8,[3,4,1,0,5],false) :=
  mkSlice (w := 0) n60_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s5 : SliceProp true n60_R n60_T (0xf000f000f000f,6,[1,4,0,5],false) :=
  mkSlice (w := 0) n60_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s6 : SliceProp true n60_R n60_T (0xff00ff00ff00ff00,7,[4,2,5,1,0],false) :=
  mkSlice (w := 8) n60_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s7 : SliceProp true n60_R n60_T (0xffffffff,6,[4,0,2,3,1],false) :=
  mkSlice (w := 0) n60_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s8 : SliceProp true n60_R n60_T (0x2222222222222222,4,[3,4,2,5],false) :=
  mkSlice (w := 1) n60_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s9 : SliceProp true n60_R n60_T (0x4444444444444444,6,[3,2,4,5],false) :=
  mkSlice (w := 2) n60_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s10 : SliceProp true n60_R n60_T (0x505050505050505,5,[3,1,4,5],false) :=
  mkSlice (w := 0) n60_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s11 : SliceProp true n60_R n60_T (0xa0a0a0a0a0a0a0a,4,[4,3,1,5],false) :=
  mkSlice (w := 1) n60_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s12 : SliceProp true n60_R n60_T (0x5050505050505050,5,[3,1,4,5],false) :=
  mkSlice (w := 4) n60_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s13 : SliceProp true n60_R n60_T (0xa0a0a0a0a0a0a0a0,5,[4,3,5,1],false) :=
  mkSlice (w := 5) n60_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s14 : SliceProp true n60_R n60_T (0x5000500050005,4,[1,4,5],false) :=
  mkSlice (w := 0) n60_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s15 : SliceProp true n60_R n60_T (0xaa00aa00aa00aa00,5,[4,2,5,1],false) :=
  mkSlice (w := 9) n60_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s16 : SliceProp true n60_R n60_T (0xaaaa0000aaaa,5,[2,3,5,1],false) :=
  mkSlice (w := 1) n60_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s17 : SliceProp true n60_R n60_T (0xaaaa0000aaaa0000,4,[1,5,2,3],true) :=
  mkSlice (w := 17) n60_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s18 : SliceProp true n60_R n60_T (0xaaaaaaaa55555555,5,[3,4,2,1,0],false) :=
  mkEqSlice (src := 0) (dst := 5) n60_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s19 : SliceProp true n60_R n60_T (0xaaaaaaaa,5,[4,1,2,3],false) :=
  mkSlice (w := 1) n60_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s20 : SliceProp true n60_R n60_T (0x5555555500000000,4,[3,1,2,4],false) :=
  mkSlice (w := 32) n60_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s21 : SliceProp true n60_R n60_T (0xc0c0c0c0c0c0c0c,6,[3,4,0,5],false) :=
  mkSlice (w := 2) n60_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s22 : SliceProp true n60_R n60_T (0xc0c0c0c0c0c0c0c0,6,[4,3,5,0],false) :=
  mkSlice (w := 6) n60_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s23 : SliceProp true n60_R n60_T (0xc000c000c000c,4,[0,4,5],false) :=
  mkSlice (w := 2) n60_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s24 : SliceProp true n60_R n60_T (0xcc00cc00cc00cc00,5,[4,2,5,0],false) :=
  mkSlice (w := 10) n60_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s25 : SliceProp true n60_R n60_T (0xcccc3333cccc3333,7,[3,2,5,1,0],false) :=
  mkEqSlice (src := 1) (dst := 4) n60_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s26 : SliceProp true n60_R n60_T (0xcccc0000cccc,5,[2,3,5,0],false) :=
  mkSlice (w := 2) n60_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s27 : SliceProp true n60_R n60_T (0xcccc0000cccc0000,4,[0,5,2,3],true) :=
  mkSlice (w := 18) n60_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s28 : SliceProp true n60_R n60_T (0xcccccccc33333333,7,[3,2,4,0,1],false) :=
  mkEqSlice (src := 1) (dst := 5) n60_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s29 : SliceProp true n60_R n60_T (0xcccccccc,5,[4,0,2,3],false) :=
  mkSlice (w := 2) n60_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s30 : SliceProp true n60_R n60_T (0xf000f000f000f0,6,[1,4,0,5],false) :=
  mkSlice (w := 4) n60_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s31 : SliceProp true n60_R n60_T (0xf000f000f000f00,6,[4,1,0,5],false) :=
  mkSlice (w := 8) n60_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s32 : SliceProp true n60_R n60_T (0xf0000000f,4,[1,0,5],false) :=
  mkSlice (w := 0) n60_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s33 : SliceProp true n60_R n60_T (0xf0f00000f0f0,6,[3,5,1,0],false) :=
  mkSlice (w := 4) n60_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s34 : SliceProp true n60_R n60_T (0xf0f00000f0f00000,4,[0,1,5,3],true) :=
  mkSlice (w := 20) n60_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s35 : SliceProp true n60_R n60_T (0xf0f0f0f0,5,[4,3,0,1],false) :=
  mkSlice (w := 4) n60_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s36 : SliceProp true n60_R n60_T (0xf0f0f0f00000000,5,[3,4,1,0],false) :=
  mkSlice (w := 32) n60_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s37 : SliceProp true n60_R n60_T (0xf0f0f0f000000000,4,[3,4,1,0],false) :=
  mkSlice (w := 36) n60_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s38 : SliceProp true n60_R n60_T (0xff0000ffff0000ff,8,[3,2,5,1,0],false) :=
  mkEqSlice (src := 3) (dst := 4) n60_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s39 : SliceProp true n60_R n60_T (0xff000000ff00,6,[2,5,1,0],false) :=
  mkSlice (w := 8) n60_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s40 : SliceProp true n60_R n60_T (0xff00ff0000ff00ff,7,[4,2,1,3,0],false) :=
  mkEqSlice (src := 3) (dst := 5) n60_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s41 : SliceProp true n60_R n60_T (0xff00ff00,5,[4,2,0,1],false) :=
  mkSlice (w := 8) n60_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s42 : SliceProp true n60_R n60_T (0xff00ff0000000000,4,[2,4,1,0],false) :=
  mkSlice (w := 40) n60_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s43 : SliceProp true n60_R n60_T (0xffff00000000ffff,7,[3,2,4,0,1],false) :=
  mkEqSlice (src := 4) (dst := 5) n60_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s44 : SliceProp true n60_R n60_T (0xffff,5,[0,2,3,1],false) :=
  mkSlice (w := 0) n60_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s45 : SliceProp true n60_R n60_T (0xffff00000000,4,[2,3,1,0],false) :=
  mkSlice (w := 32) n60_B n38_B n38_L (by decide +kernel)
def n60_Z : List SliceD := [(0x5555555555555555,7,[3,1,2,4,5],false),(0xaaaaaaaaaaaaaaaa,7,[4,3,2,5,1],false),(0x1111111111111111,4,[3,4,2,5],false),(0xcccccccccccccccc,8,[4,3,2,5,0],false),(0xf0f0f0f0f0f0f0f,8,[3,4,1,0,5],false),(0xf000f000f000f,6,[1,4,0,5],false),(0xff00ff00ff00ff00,7,[4,2,5,1,0],false),(0xffffffff,6,[4,0,2,3,1],false),(0x2222222222222222,4,[3,4,2,5],false),(0x4444444444444444,6,[3,2,4,5],false),(0x505050505050505,5,[3,1,4,5],false),(0xa0a0a0a0a0a0a0a,4,[4,3,1,5],false),(0x5050505050505050,5,[3,1,4,5],false),(0xa0a0a0a0a0a0a0a0,5,[4,3,5,1],false),(0x5000500050005,4,[1,4,5],false),(0xaa00aa00aa00aa00,5,[4,2,5,1],false),(0xaaaa0000aaaa,5,[2,3,5,1],false),(0xaaaa0000aaaa0000,4,[1,5,2,3],true),(0xaaaaaaaa55555555,5,[3,4,2,1,0],false),(0xaaaaaaaa,5,[4,1,2,3],false),(0x5555555500000000,4,[3,1,2,4],false),(0xc0c0c0c0c0c0c0c,6,[3,4,0,5],false),(0xc0c0c0c0c0c0c0c0,6,[4,3,5,0],false),(0xc000c000c000c,4,[0,4,5],false),(0xcc00cc00cc00cc00,5,[4,2,5,0],false),(0xcccc3333cccc3333,7,[3,2,5,1,0],false),(0xcccc0000cccc,5,[2,3,5,0],false),(0xcccc0000cccc0000,4,[0,5,2,3],true),(0xcccccccc33333333,7,[3,2,4,0,1],false),(0xcccccccc,5,[4,0,2,3],false),(0xf000f000f000f0,6,[1,4,0,5],false),(0xf000f000f000f00,6,[4,1,0,5],false),(0xf0000000f,4,[1,0,5],false),(0xf0f00000f0f0,6,[3,5,1,0],false),(0xf0f00000f0f00000,4,[0,1,5,3],true),(0xf0f0f0f0,5,[4,3,0,1],false),(0xf0f0f0f00000000,5,[3,4,1,0],false),(0xf0f0f0f000000000,4,[3,4,1,0],false),(0xff0000ffff0000ff,8,[3,2,5,1,0],false),(0xff000000ff00,6,[2,5,1,0],false),(0xff00ff0000ff00ff,7,[4,2,1,3,0],false),(0xff00ff00,5,[4,2,0,1],false),(0xff00ff0000000000,4,[2,4,1,0],false),(0xffff00000000ffff,7,[3,2,4,0,1],false),(0xffff,5,[0,2,3,1],false),(0xffff00000000,4,[2,3,1,0],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n60_s0
  · exact n60_s1
  · exact n60_s2
  · exact n60_s3
  · exact n60_s4
  · exact n60_s5
  · exact n60_s6
  · exact n60_s7
  · exact n60_s8
  · exact n60_s9
  · exact n60_s10
  · exact n60_s11
  · exact n60_s12
  · exact n60_s13
  · exact n60_s14
  · exact n60_s15
  · exact n60_s16
  · exact n60_s17
  · exact n60_s18
  · exact n60_s19
  · exact n60_s20
  · exact n60_s21
  · exact n60_s22
  · exact n60_s23
  · exact n60_s24
  · exact n60_s25
  · exact n60_s26
  · exact n60_s27
  · exact n60_s28
  · exact n60_s29
  · exact n60_s30
  · exact n60_s31
  · exact n60_s32
  · exact n60_s33
  · exact n60_s34
  · exact n60_s35
  · exact n60_s36
  · exact n60_s37
  · exact n60_s38
  · exact n60_s39
  · exact n60_s40
  · exact n60_s41
  · exact n60_s42
  · exact n60_s43
  · exact n60_s44
  · exact n60_s45
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(42,[]),(34,[]),(12,[]),(15,[]),(8,[]),(45,[]),(7,[]),(0,[]),(22,[]),(10,[]),(24,[]),(16,[]),(26,[]),(29,[]),(5,[]),(35,[]),(41,[]),(44,[]),(3,[]),(9,[]),(30,[]),(6,[]),(1,[]),(33,[]),(4,[]),(32,[]),(20,[]),(3,[(1,0,3)]),(5,[(1,1,3)]),(28,[]),(36,[]),(19,[]),(23,[(1,0,1)]),(5,[(0,0,2),(1,1,4)]),(17,[]),(24,[(1,0,3)]),(15,[(1,0,3)]),(19,[(1,0,1)]),(34,[(0,0,1)]),(10,[(2,1,2)]),(39,[(0,2,3)]),(33,[(0,2,3)]),(14,[(2,0,1)]),(27,[]),(14,[]),(22,[(1,0,3)]),(9,[(0,0,1)]),(26,[(0,0,1)]),(16,[(0,0,1)]),(11,[]),(10,[(0,0,2)]),(19,[(0,2,3),(1,0,1)]),(10,[(3,0,2)]),(7,[(0,2,3)]),(16,[(3,0,1)]),(7,[(3,2,3)]),(1,[(1,0,4)]),(0,[(0,0,3)]),(12,[(3,0,2)]),(29,[(1,0,1)]),(0,[(0,3,4)]),(0,[(3,3,4)]),(10,[(3,0,3)]),(19,[(1,0,1),(0,2,3)]),(31,[(0,1,2),(1,0,4)]),(12,[(1,0,3)]),(12,[(3,0,3)]),(9,[(2,2,3)]),(39,[]),(22,[(1,2,3)]),(37,[]),(41,[(0,2,3)]),(19,[(0,2,3)]),(44,[(0,0,3),(0,1,2)]),(5,[(2,0,2),(0,0,2)]),(9,[(2,0,1)]),(35,[(0,2,3)]),(44,[(3,1,2),(0,0,3)]),(19,[(3,2,3)]),(7,[(0,1,4)]),(44,[(0,0,3)]),(21,[]),(5,[(0,0,2)]),(23,[]),(12,[(1,0,2)]),(5,[(2,0,1),(0,0,2)]),(5,[(1,1,2)]),(0,[(1,1,3)]),(5,[(2,0,1),(1,1,2)]),(29,[(0,2,3)]),(36,[(0,2,3)]),(29,[(3,2,3)]),(12,[(2,1,2)]),(0,[(2,1,3)]),(25,[(0,3,4)]),(25,[(0,3,4),(0,0,1)]),(26,[(3,0,1)]),(12,[(0,1,3)]),(0,[(0,1,4)]),(10,[(0,1,3)]),(14,[(0,0,2)]),(7,[(0,1,4),(0,2,3)]),(7,[(0,1,4),(1,0,5)]),(7,[(0,2,3),(0,1,4)]),(7,[(3,2,3),(0,1,4)]),(5,[(2,0,1)]),(12,[(1,1,2)]),(0,[(0,1,4),(1,3,5)]),(12,[(1,1,2),(0,3,4)]),(16,[(0,2,3)]),(24,[(1,1,2)]),(15,[(0,2,3),(1,1,4)]),(15,[(0,2,3)]),(39,[(0,2,3),(0,1,2)]),(12,[(3,1,3)]),(33,[(0,2,3),(0,1,2)]),(45,[(0,0,1)]),(44,[(0,1,2)]),(5,[(3,1,3)]),(44,[(3,1,2)]),(0,[(1,0,3)]),(30,[(0,0,2)]),(0,[(3,0,3)]),(30,[(0,0,2),(1,1,4)]),(30,[(2,0,1)]),(0,[(3,0,4)]),(5,[(0,1,3)]),(5,[(0,1,3),(2,0,4)]),(9,[(1,2,3)]),(22,[(1,0,2)]),(5,[(2,1,3),(2,0,4)]),(5,[(2,1,3)]),(5,[(2,0,2)]),(15,[(3,2,3)]),(32,[(0,0,1)]),(41,[(0,2,3),(1,0,4)]),(5,[(1,1,2),(0,0,4)]),(10,[(1,1,2)]),(24,[(1,0,2)]),(44,[(0,1,2),(0,0,3)]),(24,[(1,0,3),(1,1,2)]),(5,[(0,0,2),(2,0,1)]),(5,[(2,0,1),(0,2,4)]),(5,[(2,0,1),(3,2,4)]),(5,[(0,0,2),(0,0,3)]),(32,[(0,0,1),(0,0,2)]),(0,[(2,1,3),(2,4,5)]),(7,[(0,1,4),(2,0,5)]),(35,[(0,2,3),(1,0,4)]),(0,[(1,1,3),(0,4,5)]),(24,[(1,1,2),(1,0,3)]),(0,[(0,1,4),(0,3,4)]),(16,[(3,2,3)]),(29,[(0,2,3),(1,0,1)]),(24,[(2,0,3)]),(29,[(2,0,1)]),(36,[(2,2,3)]),(15,[(2,0,3)]),(0,[(3,1,4)]),(41,[(0,2,3),(2,0,4)]),(10,[(0,1,3),(3,0,3)]),(10,[(3,0,3),(0,1,3)]),(19,[(0,2,3),(2,0,1)]),(0,[(0,1,4),(3,0,4)]),(0,[(0,3,4),(0,1,4)]),(29,[(1,0,1),(0,2,3)]),(5,[(0,0,2),(2,1,4)]),(30,[(0,0,2),(2,1,4)]),(35,[(0,2,3),(2,0,4)]),(15,[(2,0,3),(1,1,4)]),(24,[(2,0,3),(1,1,4)]),(24,[(2,0,3),(1,1,2)]),(19,[(2,0,1),(0,2,3)]),(44,[(0,0,3),(3,1,2)]),(9,[(0,0,1),(1,2,4)]),(39,[(3,0,2),(0,2,3)]),(39,[(0,2,3),(1,0,1)]),(22,[(2,0,3)]),(28,[(0,3,4)]),(10,[(3,1,3)]),(24,[(2,1,2)]),(9,[(0,0,1),(1,3,4)]),(25,[(0,0,1),(0,3,4)]),(26,[(2,1,2)]),(21,[(1,1,3)]),(41,[(0,2,3),(1,0,1)]),(21,[(3,1,3)]),(32,[(0,0,2),(0,0,1)]),(16,[(0,2,3),(0,0,1)]),(21,[(3,0,3)]),(7,[(0,1,4),(3,2,3)]),(5,[(0,0,3),(0,0,2)]),(39,[(0,1,2),(0,2,3)]),(0,[(3,0,4),(0,1,4)]),(21,[(3,0,1),(1,2,4)]),(21,[(3,0,1)]),(10,[(0,0,3)]),(0,[(2,0,3)]),(30,[(2,0,1),(0,0,2)]),(30,[(0,0,2),(2,0,1)]),(0,[(0,0,4)]),(30,[(0,0,3),(0,0,2)]),(30,[(0,0,2),(0,0,3)]),(41,[(3,2,3)]),(44,[(3,0,3)]),(22,[(2,0,2)]),(13,[]),(39,[(2,2,3)]),(9,[(2,0,2)]),(9,[(2,0,3)]),(44,[(3,0,3),(0,1,2)]),(7,[(0,2,3),(3,1,4)]),(7,[(3,1,4),(0,2,3)]),(35,[(3,2,3)]),(33,[(2,2,3)]),(7,[(3,1,4)]),(30,[(2,0,2)]),(30,[(2,0,2),(2,0,1)]),(5,[(2,0,2),(2,0,1)]),(5,[(2,0,2),(2,0,3)]),(32,[(2,0,1)]),(5,[(2,2,3)]),(5,[(1,2,3)]),(9,[(3,2,3)]),(5,[(2,0,3)]),(39,[(3,1,2)]),(25,[]),(12,[(3,0,1)]),(5,[(3,1,2)]),(23,[(2,0,1)]),(4,[(1,1,3)]),(21,[(1,1,2)]),(25,[(0,0,1)]),(39,[(3,1,3)]),(22,[(3,0,3)]),(5,[(2,1,2),(2,0,4)]),(33,[(3,1,2)]),(5,[(2,1,2)]),(18,[]),(5,[(1,2,3),(0,0,4)]),(39,[(1,1,3),(0,2,4)]),(22,[(3,2,3),(1,0,4)]),(9,[(3,0,2),(0,0,1)]),(22,[(3,2,3)]),(9,[(1,0,2)]),(9,[(3,0,2)]),(21,[(3,2,3)]),(4,[(3,3,4),(1,1,5)]),(4,[(3,3,4)]),(5,[(3,2,3)]),(24,[(2,0,2)]),(5,[(1,0,3)]),(5,[(0,0,3)]),(41,[(1,0,1)]),(39,[(0,1,2),(1,0,4)]),(39,[(0,1,2)]),(31,[]),(33,[(0,1,2)]),(9,[(1,0,3)]),(36,[(3,0,1)]),(9,[(3,0,3),(0,0,1)]),(30,[(2,0,3)]),(9,[(3,0,3)]),(9,[(0,2,3)]),(4,[(3,1,4)]),(43,[(0,0,1)]),(31,[(1,0,3)]),(43,[(2,0,1)]),(5,[(0,0,1)]),(30,[(0,0,1)]),(38,[]),(30,[(2,0,1),(0,2,4)]),(30,[(2,0,1),(3,2,4)]),(40,[]),(30,[(0,0,3)]),(43,[])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[[]],[3,7,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,34,38,42,44,45,46,56,57,58,60,61,62],[0,1,2,4,5,6,8,9,10,15,31,32,33,35,36,37,39,40,41,43,47,48,49,50,51,52,53,54,55,59,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [8,0x80,0x800,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x400000000,0x4000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def n60_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x8000,0x80000000,0x100000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x8000000000,0x10000000000,0x20000000000,0x80000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x800000000000000,0x8000000000000000]
def n60_C16 := toC16 n60_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 277 277 2147483647 33 31 2147483648 0x100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001000000020000000400000008000000100000002000000040000000800000010000000200000004000000080000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n60_PM n60_QM n60_C16 [] := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_h : List Nat := [4,3,0,11,1,12,7,2,14,5,15,32,10,6,80,17,16,13,81,36,39,72,9,27,18,8,49,21,54,83,37]
def n60_d3 := [[K,BY,FA,GK],[AN,BX,FA,GK],[CH,FA,FE,GK],[AN,CH,EA,EV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l3 : LevelN true n60_T 3 n60_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n60_cfg (LevelN_nil true n60_T 2) rfl rfl (by decide +kernel)
def n60_x3 := toC16 n60_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len3 : 4 = n60_d3.length := by decide +kernel
def n60_d4 := [[BY,EK,GK,GV,HH],[BY,FA,FX,GK,HH],[BY,EC,EK,GK,HH],[BY,EK,GK,GW,HH],[BY,FA,GK,HH],[K,BY,DU,EK,GK],[P,BY,EK,GK,HH],[BY,EE,GK,HA,HH],[BY,ED,EK,GK,HH],[BY,DV,EK,GK,HH],[J,CH,FA,FJ,GK],[BX,FA,FJ,GK,HH],[AN,CH,FA,GK],[K,CH,FA,FJ,GK],[CH,DU,EK,FE,GK],[CH,EV,FJ,HB,HH],[CH,EA,EV,FJ,HH],[AN,CH,FA,FB,FX],[AN,BX,CH,FA,FX],[CH,CR,FA,FX],[CH,CJ,FA,FJ,FX],[CQ,DY,EK,FX,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l4 : LevelN true n60_T 4 n60_d4 :=
  levelStep_fast (nl := 4) (nx := n60_x3) (hintWords 512 56 [0x7025248944a25288d0688b28a30ab2512895178aa5d18a38b28a2e341a0d142348b25d11158aa211a6444085108c122204a8837a30488b]) n60_cfg n60_l3 n60_len3 rfl (by decide +kernel)
def n60_x4 := toC16 n60_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len4 : 22 = n60_d4.length := by decide +kernel
def n60_d5_0 := [[K,CL,EL,FJ,GK,HH],[CZ,EE,EK,FE,GK,HH],[CZ,EE,FJ,GK,HA,HH],[CH,EK,FJ,FX,GW,HH],[J,CH,CZ,FA,FJ,FX],[CH,EL,FJ,FX,GV,HR],[U,BY,EK,GK,HH],[O,BY,EK,FX,GK,HH],[BY,EL,FJ,GK,GV,HH],[BY,DU,EK,FX,GK,HH],[BY,EE,EK,GK,HH,IG],[AA,BY,EE,EK,GK,HH],[BY,EC,EL,FJ,GK,HH],[CQ,EE,EK,GK,HH],[O,BY,EK,GK,HH],[BY,EL,FJ,GK,GW,HH],[BY,DU,EK,GK,HH],[K,BY,DU,EL,FJ,GK],[BY,EE,EK,GH,GK,HH],[BY,EE,EK,GK,HH,IH],[K,BY,EE,EK,GK,HH],[Q,BY,EE,EK,GK,HH],[BY,DN,EL,GK,HH],[BY,EB,EL,GK,HH],[BY,EE,EL,GJ,GK,HH],[P,BY,EL,FJ,GK,HH],[BY,ED,EL,FJ,GK,HH],[BY,DV,EL,FJ,GK,HH],[BY,CH,EK,FX,GV,HH],[BY,CH,FA,FX,HH],[BY,CH,EC,EK,FX,HH],[BZ,CH,EE,EK,FX,HH],[CA,DV,EL,FJ,GK,HH],[CH,EK,FJ,GK,GV,HH],[CH,FA,FJ,FX,GK,HH],[K,AV,CH,DU,FJ,FX],[CE,EE,EK,FJ,GK,HH],[CH,EC,EK,FJ,GK,HH],[CN,EE,EK,FJ,GK,HH],[AV,CE,EE,FJ,GK,HH],[AV,CH,EC,FJ,GK,HH],[AV,CN,EE,FJ,GK,HH],[CK,CN,EL,FJ,GK,HH],[K,CH,DU,FC,FJ,GK],[BE,CH,FJ,GK,GW,HH],[K,BE,CH,DU,FJ,GK],[CH,EK,FJ,GK,GW,HH],[CH,EL,FJ,GH,GW],[CH,FA,FJ,GK,HH],[AN,CH,DU,EK,GK],[K,CH,DU,EK,FJ,GK],[K,AV,CH,DU,FJ,GK],[CD,DU,EL,FJ,GK],[CH,DU,EL,FJ,GJ,GK],[CH,DU,EL,FE,FJ,GK],[CR,EE,EK,GK,HH],[CH,EE,EK,FE,GK,HH],[P,CH,EK,FJ,GK,HH],[CH,EE,FJ,GK,HA,HH],[CH,ED,EK,FJ,GK,HH],[CH,DV,EK,FJ,GK,HH],[P,AV,CH,FJ,GK,HH],[AV,CH,ED,FJ,GK,HH],[AV,CH,DV,FJ,GK,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l5_0 : LevelN true n60_T 5 n60_d5_0 :=
  levelStep_fast (nl := 22) (nx := n60_x4) (hintWords 512 56 [0x128a04a251a8d46a35122204a241a8906231128922e244408849174622111158b02d18248aa2c0831450a05028140c06288440944828140c0606e381984a02,0x8a998951e8ec6c482511092351e120923a244602a38888d892351a44220c8643209048258c22111193222110214423048888c0945028140a04a31440944825,0x13a511088122204a318c19cce51138884b174616ccd1f44128de914412919161219916318ac5cb492241bcc84832190c9198b190cc6624244cc4a251bcde0b,0x919b8482444220486e9146848a25110081215110118a3918d142401a0d142349122242344ba5c688832a34c888322314119441911088901904e673389c4e88,0x47a3a03444723723128c54c3f1f8fc68241a0904a241f8906224]) n60_cfg n60_l4 n60_len4 rfl (by decide +kernel)
def n60_d5_1 := [[CH,DU,EV,FJ,HH],[CA,CH,FA,FJ,HH],[AR,CH,EV,FJ,HH],[CH,EE,EV,FJ,HH,ID],[AS,CH,EE,EV,FJ,HH],[CH,FA,FJ,FX,HU],[CQ,EE,EK,FX,HH,HU],[CH,EE,EK,FL,FX,HH],[CH,FA,FB,FJ,FX,HH],[BX,CH,FA,FJ,FX,HH],[CH,FA,FJ,FX,HC,HH],[Y,CH,FA,FJ,FX,HH],[AN,CH,FA,FX],[J,CH,FA,FJ,FX],[CH,CR,DU,EK,FX],[CQ,EE,EK,FX,HH,HW],[C,CQ,EE,EK,FX,HH],[CQ,DY,EL,FJ,FX,HH],[CH,CN,EL,FJ,GW,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l5_1 : LevelN true n60_T 5 n60_d5_1 :=
  levelStep_fast (nl := 22) (nx := n60_x4) (hintWords 512 56 [0x55c95602b180ac5028140a0944a158c156ab550a094ad562b15aac32280c8645012940a02512894884612894ab55929244a2512956ab254911864321915464,0x344a0d068462eccc6448998b6665d128de4d5d2e64e3290198c92633190c86405810d04a251bc90703816c904a5b190d06832190c8482515556ab252acaab1,0x94288ccbd5ea85424a51289446834120948c8faf0906633128e06f3812094b9464a4944a25129188c46485188c93a8a4ca225198cc6633198cc6633198d068,0x95120623595010160425288cc66]) n60_cfg n60_l4 n60_len4 rfl (by decide +kernel)
def n60_d5 : List (List Nat) := (n60_d5_0 ++ n60_d5_1)
theorem n60_l5 : LevelN true n60_T 5 n60_d5 := (LevelN_append n60_l5_0 n60_l5_1)
def n60_x5 := toC16 n60_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len5 : 83 = n60_d5.length := by decide +kernel
def n60_d6_0 := [[CL,EL,FJ,GK,HH],[K,BS,EE,EL,FJ,GK,HH],[AK,CZ,EE,EK,GK,HH],[CZ,EE,EK,FJ,GK,HH,IG],[AA,CZ,EE,EK,FJ,GK,HH],[CZ,DO,EL,FJ,GK,HH],[DC,EE,EL,FJ,GK,HH],[K,BR,EE,EL,FJ,GK,HH],[AL,CZ,EE,EK,GK,HH],[AN,CZ,EE,EK,GK,HH],[CZ,EE,EK,FJ,GH,GK,HH],[CZ,EE,EK,FJ,GK,HH,IH],[K,CZ,EE,EK,FJ,GK,HH],[Q,CZ,EE,EK,FJ,GK,HH],[AV,CZ,EE,FJ,GH,GK,HH],[K,AV,CZ,EE,FJ,GK,HH],[CZ,DN,EL,FJ,GK,HH],[CZ,EB,EL,FJ,GK,HH],[CZ,EE,EL,FJ,GJ,GK,HH],[CZ,EE,EL,FE,FJ,GK,HH],[BM,CH,EK,FJ,FX,HH,IG],[AV,BM,CH,FJ,FX,HH,IG],[U,CH,EL,FJ,FX,HH,HP],[L,U,CH,EL,FJ,FX,HH],[L,AV,CH,EE,FJ,FX,HH],[U,CH,EK,FJ,FX,HH,HZ],[U,AV,CH,FJ,FX,HH,HZ],[CH,DZ,EL,FJ,FX,GW,HH],[CH,EL,FJ,FX,GW,HH],[CH,DZ,EK,FJ,FX,HH],[AV,CH,DZ,FJ,FX,HH],[AD,CH,EE,EK,FJ,FX,HH],[AD,AV,CH,EE,FJ,FX,HH],[CH,EE,EK,FJ,FX,GE,HH],[AV,CH,EE,FJ,FX,GE,HH],[U,BT,CH,EK,FJ,FX,HH],[U,AV,BT,CH,FJ,FX,HH],[CH,CZ,EK,FJ,FX,GV,HH],[AV,CH,CZ,FJ,FX,GV,HH],[CH,CZ,FA,FJ,FX,HH],[CQ,CZ,EE,EK,FX,HH],[CR,CZ,EE,EK,FX,HH],[CH,CZ,EC,EK,FJ,FX,HH],[CN,CZ,EE,EK,FJ,FX,HH],[AV,CH,CZ,EC,FJ,FX,HH],[AV,CN,CZ,EE,FJ,FX,HH],[CH,DU,EL,FJ,FX,GF,HH],[U,CH,EL,FJ,FX,HH,HR],[CH,DU,EL,FJ,FX,HR],[AA,CH,EE,EL,FJ,FX,HR],[U,BY,EL,FJ,GK,HH],[O,BY,EL,FJ,FX,GK,HH],[BY,DU,EL,FJ,FX,GK,HH],[BY,EE,EK,FX,GK,HH],[BY,EE,EL,FJ,GK,HH,IG],[AA,BY,EE,EL,FJ,GK,HH],[CQ,EE,EL,FJ,GK,HH],[O,BY,EL,FJ,GK,HH],[BY,DU,EL,FJ,GK,HH],[BY,EE,EK,GK,HH],[AL,BY,EE,EL,GK,HH],[BY,EE,EL,GK,HH,IF],[BY,EE,EL,FJ,GH,GK,HH],[BY,EE,EL,FJ,GK,HH,IH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l6_0 : LevelN true n60_T 6 n60_d6_0 :=
  levelStep_fast (nl := 83) (nx := n60_x5) (hintZip n60_h 669 (hintWords 32 102 [0x3d3ffbfe39fdef7a73ffe734a42210bde489221089ff7b9efcfdfffffe9fa7ff7fc73fbdef7e9fa7fdff7fd4a7e9fa7e94a53f4f53fff8a2228a8288bc2f8a82,0x1d4a7c42f529fa14b4bb845fd07fffffffa44b5893f003ff07d2248bde4892210bde48922108ffff83effbdf9fbc1f7d9ffffff9ffd3f4ffeffbfef7bfffffd3,0x3ff380030007ffffffffebfffffffffffffffffd7fffffffffff5fffe0a7ea0fd3ff06b54a6803ffff4a7ffffffe0fffe0d57fffffffffffffffffffc1ffd28e,0x2bffb9d5adeb5fd6a3fdeffbc455bba81004070fc800809ffffff1ffff1fc7fffc1f0000000f9cffffff8fffd7c75d6be307c150681a07c1f000030007ce7f5f,0x273ffe73fcff3ffa6528442f4c5ffce7fffe7f97ffff842c6318c6319fffc1ffcfffffff3fb183f8c1ad7ffffebfffffe397c05ffffffffffffe2510bfff4e31,0x3f3fffff6318c6318c6318cfcff3ffe7fffe7f9b18c9b3ffffffffcfff0858cfce7fffe7ffcfffffffffce7effffffffff9085ff7bfef7fdff1442ffa7ef7bde,0x13ffe7f9cbf3607fffce779fe7364d9ffcc5f98a73fcfd39fe7ff4e77fcd8c9ce7f14e62]) (hintWords 512 56 [0x33c60c256181809e4f27938964a8b1044422110d22e401f8fc7e341a4587e351a8d46a34198ec7622110d46a351a8d067158a8985626158a04c2a148a04c28,0x24924cc4932124944937924926424990926432190c849379b49249330dcc069349a4d262311a4d26233198c86432188c46633182306432198cc6432190d068,0x148a442211446c422844220dc6e8d1c50c75248fc7e3f3319892291f998cc3f1f9d4ea3f239a06a351a8d46a351a9d46a751ac649249331c0e06625124c866,0x444951064922211088442204288108864628440ec77221aa2240224408a3f219021e3e8710c7a382144c6d0e21108844230110884422112223c888ec70b021,0x8a512f1149d112e96908852c4408910229588a55299449c42219288646211088444221108a4422110884422114991088442204288])) n60_cfg n60_l5 n60_len5 rfl (by decide +kernel)
def n60_d6_1 := [[K,BY,EE,EL,FJ,GK,HH],[Q,BY,EE,EL,FJ,GK,HH],[U,BY,CH,EK,FX,HH],[BY,CH,EL,FJ,FX,GV,HH],[BY,CH,DU,EK,FX,HH],[BY,CH,DU,EL,FX,IF],[BY,CH,EE,EK,FX,HH,IG],[AA,BY,CH,EE,EK,FX,HH],[BY,CH,EB,EL,FX,HH],[BY,CH,EC,EL,FJ,FX,HH],[BZ,CH,EE,EL,FJ,FX,HH],[K,CA,EE,EL,FJ,GK,HH],[K,U,CH,EL,FJ,FX,HH],[CH,EL,FJ,GB,GK,HH],[U,CH,EK,FJ,GK,HH],[U,AV,CH,FJ,GK,HH],[U,CH,EL,FJ,GH,GK,HH],[K,U,CH,EL,FJ,GK,HH],[O,CH,EK,FJ,FX,GK,HH],[K,O,CH,EL,FJ,FX,HH],[CH,EL,FJ,GK,GV,HH],[CH,DU,EK,FJ,FX,GK,HH],[AV,CH,DU,FJ,FX,GK,HH],[CH,DU,EL,FJ,FV,GK],[J,CH,DU,EL,FJ,GK],[K,CH,DU,EL,FJ,FX,GK],[K,CH,DU,EL,FJ,FX],[AK,CH,EE,EK,GK,HH],[CH,EE,EK,FJ,GK,HH,IG],[AA,CH,EE,EK,FJ,GK,HH],[AV,CH,EE,FJ,GK,HH,IG],[AA,AV,CH,EE,FJ,GK,HH],[AV,CH,EE,FJ,FX,HH,IH],[K,AV,CH,EE,FJ,FX,HH],[CB,EE,EL,FJ,GK,HH],[CH,DO,EL,FJ,GK,HH],[X,CH,EL,FJ,GK,HH],[CE,EE,EL,FJ,GK,HH],[CH,EC,EL,FJ,GK,HH],[CH,DW,EL,FJ,GK,HH],[CN,EE,EL,FJ,GK,HH],[P,CH,EL,FJ,FX,GK,HH],[CH,DV,EL,FJ,FX,GK,HH],[CH,EL,FJ,GK,GR,HH],[O,CH,EK,FJ,GK,HH],[O,AV,CH,FJ,GK,HH],[K,O,CH,EL,FJ,GK,HH],[CH,DU,FC,FJ,GK,HH],[BE,CH,DU,FJ,GK,HH],[CH,DU,EL,FJ,GK,GW,HH],[CH,EL,FJ,GK,GW,HH],[BI,CH,DU,EL,FJ,GK,HH],[CH,DU,EK,FJ,GK,HH],[AV,CH,DU,FJ,GK,HH],[CH,DU,EL,FJ,GK,IF],[AN,CH,DU,EL,FJ,GK],[CH,DU,EL,FJ,GH,GK],[K,CH,DU,EL,FJ,GK],[AL,CH,EE,EK,GK,HH],[AN,CH,EE,EK,GK,HH],[CH,EE,EK,FJ,GH,GK,HH],[CH,EE,EK,FJ,GK,HH,IH],[K,CH,EE,EK,FJ,GK,HH],[Q,CH,EE,EK,FJ,GK,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l6_1 : LevelN true n60_T 6 n60_d6_1 :=
  levelStep_fast (nl := 83) (nx := n60_x5) (hintWords 512 56 [0x251889a0b0582e631d28468a227140a05028140a23687140a0505a2d0c462271402c16482402c162814011202814238612a1109048251109253261206e6024,0x90198164829cd017338f928945a0582c164824120361b05a44e27149120906432190160b244c4904899190904832190c9258f190c86402190cc6624244cc4a,0x180a23621140a050884402c4a24058c06028140a04a29140c000001389d2a8828a50ce93442204e0000030a3159a8326804004ce420e0d800012c148000004,0x609c4e2728c74d82700038082b128c4631c05a2860278a80078281389c000d1309cba212e8a04e951389c4e271389c4e2a2e89c522b148ac5028140a04e27,0x4b19cce67339b928674c2211138349d12a271389c4e4e2d998e4882502d22882519a30889b4dd191e1389d2c671389c4e502809c00001389d162713cd81827,0x1a892705b1389ca2512886d321b2819c3650389c4a22c371444e271389ca25033944e87228944dc6e4c144482428944a21b0d99cce243399d2a883399cce27,0x180001380193c160b0200c4e279f00c493d9e480062212091113b0189044249d4e63e351a8d46a24440944835120c4622512a684833120d44824120904922,0x2c28cf272512889c4e000186ca20028800a22a1483000870019c00001380000241219c0000138300024000000000000905824120911027138000600,0x33a4c18944422000270009e6a510009c0027160f27d3b3399c4e270180044220009c72009f8a85267000004e0c0021c0000000b0a33d9d19c0000139440121,0x4f151e09cba252e8944e951389c4e2a2e89c4a34128ac5028140a04e2718a7a4625140944a88128904a251289450291409400001389c4e274aa20ce93,0x609c182706490d81b3399c014113946846733a20ce00005040000288011000000012a880018a806733a20c48833800002700220c40000000a20044000c400,0x4ad1d11461a090483444195106432190c462120904b43442228a6444220c88c504951064442204a643386cce271389d2c671389c4f443389c00001289c4f43,0xa599c48673399cce673399d486712528ce67120904824122211088a489036241214536240d89049484a89048731209c4e6231138c48831188c46231220c462,0xa0144a3260d88c366733890482c16144361b3399c486733a55106713d104e673389d2c673399cce514a19d30884419d4a241251848953399cce6728a504824,0x1a0928c3412094483f12231362512a68494d120fc4824125307e241a8d46a35122204a241a890529b128953424198906a24120904824910d44948a389c4f42,0x25422120904b3ba3ca44424a8890482212542732812268154f445384927530fc7e3f]) n60_cfg n60_l5 n60_len5 rfl (by decide +kernel)
def n60_d6_2 := [[AV,CH,EE,FJ,GH,GK,HH],[AV,CH,EE,FJ,GK,HH,IH],[K,AV,CH,EE,FJ,GK,HH],[Q,AV,CH,EE,FJ,GK,HH],[CH,DN,EL,FJ,GK,HH],[CD,EE,EL,FJ,GK,HH],[CH,EB,EL,FJ,GK,HH],[CH,EE,EL,FJ,GJ,GK,HH],[CR,EE,EL,FJ,GK,HH],[CH,EE,EL,FE,FJ,GK,HH],[P,CH,EL,FJ,GK,HH],[CH,ED,EL,FJ,GK,HH],[CH,DV,EL,FJ,GK,HH],[CA,CH,EE,EU,HH],[CA,CH,DU,EK,FJ,HH],[AV,CA,CH,DU,FJ,HH],[CH,EE,EV,FJ,HH],[T,CH,EL,FJ,FX,HH,HU],[U,CH,EK,FJ,FX,HH,HU],[U,AV,CH,FJ,FX,HH,HU],[CH,DU,FC,FJ,FX,HU],[BE,CH,DU,FJ,FX,HU],[CH,DU,EK,FJ,FX,HU],[AV,CH,DU,FJ,FX,HU],[AB,CH,DU,EL,FJ,FX,HU],[CH,EL,FJ,FX,GW,HH,HU],[AV,CH,DZ,FJ,FX,HH,HU],[AB,CH,DZ,EL,FJ,FX,HH],[AK,CH,EE,EK,FX,HH,HU],[AB,CH,EE,EK,FJ,FX,HH],[AB,AV,CH,EE,FJ,FX,HH],[CQ,EE,EL,FJ,FX,HH,HU],[CH,DO,EL,FJ,FX,HH,HU],[CH,EE,EL,FJ,FL,FX,HH],[V,CH,EL,FJ,FX,HH,HU],[CH,EE,EK,FJ,FX,GG,HH],[AV,CH,EE,FJ,FX,GG,HH],[U,CC,CH,EK,FJ,FX,HH],[U,AV,CC,CH,FJ,FX,HH],[CH,EL,FJ,FX,GS,HH],[U,CH,EK,FH,FX,HH],[U,CH,CN,EL,FJ,FX,HH],[CH,DZ,FC,FJ,FX,HH],[BE,CH,DZ,FJ,FX,HH],[CH,EK,FJ,FX,GV,HH],[AV,CH,FJ,FX,GV,HH],[CH,FA,FJ,FX,HH],[AN,CH,DU,EK,FX],[CD,CH,DU,EL,FJ,FX],[CH,CR,DU,EL,FJ,FX],[CH,DU,EL,FJ,FX,GI],[CH,CJ,DU,EL,FJ,FX],[CH,CQ,EE,EK,FX,HH],[CQ,EE,EK,FX,HH],[CH,CR,EE,EK,FX,HH],[CE,CH,EE,EK,FJ,FX,HH],[CH,EC,EK,FJ,FX,HH],[CH,CN,EE,EK,FJ,FX,HH],[AV,CE,CH,EE,FJ,FX,HH],[AV,CH,EC,FJ,FX,HH],[AV,CH,CN,EE,FJ,FX,HH],[CQ,EE,EL,FJ,FX,HH,HW],[C,CQ,EE,EL,FJ,FX,HH],[CH,CK,CN,EL,FJ,FX,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l6_2 : LevelN true n60_T 6 n60_d6_2 :=
  levelStep_fast (nl := 83) (nx := n60_x5) (hintWords 512 56 [0x120000000000000000120904824a4a204825120901800018004800128904867000004e29004ac4800000000000000004e279f522a8241254e7895a90900641,0x54a9c0000144012e0019c000013800014da589400240600078241209298241f99c486712094480c1200c0000005280024060025a241219c0000138a4012c,0x180c06030180c06310180c9431250c46630188b46031180c06230180c4063001d52a267000004e00004d4013000000002c1654ea067000004e0c004bc0000,0x312b894ad4da6d5aa032188c49b4da814156322814064322813c6425281404a2512aaa64252809488460b494a7168b4944a250c0604a2529c5a30180c14e03,0x558b54eaf55abd575557aad56ab55aaeaeaf57aad5e0a2a828aa0a0515414ab2a828aa0a2aabc140a4da6ce69b31188c462272a5524e31138c46250188c4a9,0x341a0c86432120a2515aad5680028000000026920006228944de6f31120e60000120c4002800000002709c165625180a22955a9d562d53d650f584395460ab,0x5810915c0256c4e27001a4c46913940a027061b89c4e389c4e64d349a4c46231188906231134944a05920e2712d920946432190c862312d0904824568c848,0x2d0accc660582cb430472380849001404e2726920a05028140a29324120d22705968cc66058dc084a058c4a200ae140000005802b60b021404e2729810cc60,0x464da6248280000051280000000000009a4800188004d28120c448280000027001bcc4002800000003100000000009ca2000582c62312d158945613959182b,0x24578c95d3209c4e0b3489c4e273489c4e274589c6e272709c4e272409ccc4a05998906625198906633198cc4825120908b4592890b9252e494b91389c6318,0x3458cd0683358890482419ac26637998906f37998cc4837920de4a241bccc4829120cc4ab057c944d331bc904834122b448345591864a2cdd1932241bc906f,0x371b8a05024120e2712512894be25128cc6633198cc663319ac2be33198cc8c462328c8c4628944a2511a0d06834128cc6633198ccbe33198cc6633198d068,0x37144dc98371c4e24d24140a05028140a05028144dc514c1b8160bb182c9a5028140a06e371c4e25028145847138940a00b05920901b0dd24e41b389c49048,0x5998cc31110d462351a81016481ad6c9030188d46b22180d462351a8d46a040201008043a1c8a2512819c3650389c4a251289b8a21b37248365b0d944a26e,0x61b0c9030188d586301882c160b0592016311802c160b1882d860b0582c1648b2d909022188d64430188d586c31a81008040582c16351a8d46a0b240c01635,0x33120945b464ea66c10201272030212816042d0fc7e3f3302ec666058a4163f05998cc31188fc7e66330fc7f4c148fc7e3f02010086834120624a18b0c9035,0x16713cfc4f6524030f7660259016040189c093e27138d2691389c9d3d02010945b9e00c16040194c0866024ec944a2d168944a2516c945b5716ccc66]) n60_cfg n60_l5 n60_len5 rfl (by decide +kernel)
def n60_d6_3 := [[CZ,DF,EE,EL,FJ,FX,HH],[L,CZ,EE,EL,FJ,GU,HH],[CZ,EE,EL,FJ,FX,GO,HH],[CZ,EE,EK,FJ,FZ,GQ,HH],[CL,CZ,EL,FJ,FZ,HH],[BN,DZ,EL,FJ,FX,HH],[CZ,DL,EL,FJ,FX,GW,HH],[U,CZ,DZ,EK,FJ,FX,HH],[U,AV,CZ,DZ,FJ,FX,HH],[CZ,EE,EK,FJ,FX,GW,HH],[CZ,DZ,EL,FJ,GT,HH],[CZ,DK,EL,FJ,FX,GW,HH],[BG,CZ,EL,FJ,FX,GW,HH],[T,BG,CZ,EL,FJ,FX,HH],[CZ,DZ,EK,FJ,FX,GW,HH],[AV,CZ,DZ,FJ,FX,GW,HH],[T,CZ,DZ,EK,FJ,FX,HH],[T,AV,CZ,DZ,FJ,FX,HH],[U,CI,CZ,EK,FJ,FX,HH],[U,AV,CI,CZ,FJ,FX,HH],[CZ,EE,FA,FJ,FX,HC,HH],[Y,CZ,EE,FA,FJ,FX,HH],[AN,CZ,EE,FA,FX],[CO,EE,EL,FJ,GK,HH],[CO,EE,EL,FJ,FX,HH,HV],[CG,DO,EL,FJ,GK,HH],[CG,DO,EL,FJ,FX,HH,HT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l6_3 : LevelN true n60_T 6 n60_d6_3 :=
  levelStep_fast (nl := 83) (nx := n60_x5) (hintWords 512 56 [0x93c08621380492017809408648c000022c030944a050000000360083c4a0101c604e0105bc00201031349050001200050000000006033b5c400000000001,0x249c0924938584de49249d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c765dd806cfd7e8d83e367f1d8de107f2e6be271c168163613adde001,0x160000090482400000d60c000900000000800000120904c000009018000180000003b1d8ec76379bcde6f379bcde6f38124e04938124e049]) n60_cfg n60_l5 n60_len5 rfl (by decide +kernel)
def n60_d6 : List (List Nat) := ((n60_d6_0 ++ n60_d6_1) ++ (n60_d6_2 ++ n60_d6_3))
theorem n60_l6 : LevelN true n60_T 6 n60_d6 := (LevelN_append (LevelN_append n60_l6_0 n60_l6_1) (LevelN_append n60_l6_2 n60_l6_3))
def n60_x6 := toC16 n60_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len6 : 219 = n60_d6.length := by decide +kernel
def n60_d7_0 := [[BR,EE,EL,FJ,FX,GK,HH],[BS,EE,EL,FJ,GK,HH],[CZ,EE,EK,FJ,FX,GK,HH],[AV,CZ,EE,FJ,FX,GK,HH],[CZ,EE,EL,FJ,GK,HF,HH],[AK,CZ,EE,EL,FJ,GK,HH],[CZ,EE,EL,FJ,FV,GK,HH],[CZ,EE,EL,FJ,GK,HH,IG],[J,CZ,EE,EL,FJ,GK,HH],[AA,CZ,EE,EL,FJ,GK,HH],[CZ,EE,EL,FJ,FX,GH,GK,HH],[K,CZ,EE,EL,FJ,FX,GK,HH],[BR,EE,EL,FJ,GK,HH],[CZ,EE,EK,FJ,GK,HH],[AV,CZ,EE,FJ,GK,HH],[CZ,EE,EL,FJ,GK,HG,HH],[AL,CZ,EE,EL,FJ,GK,HH],[CZ,EE,EL,FJ,GK,HH,IF],[AN,CZ,EE,EL,FJ,GK,HH],[CZ,EE,EL,FJ,GH,GK,HH],[CZ,EE,EL,FJ,GK,HH,IH],[K,CZ,EE,EL,FJ,GK,HH],[Q,CZ,EE,EL,FJ,GK,HH],[AV,CZ,EE,FJ,FX,HH,HU],[AB,CZ,EE,EL,FJ,FX,HH],[BM,CH,EK,FJ,FX,HH],[AV,BM,CH,FJ,FX,HH],[BM,CH,EL,FJ,FX,HH,IG],[CH,EE,EL,FJ,FX,GC,HH],[CH,EE,EL,FJ,FX,HH,HP],[U,BR,CH,EL,FJ,FX,HH],[BR,CH,EE,EL,FJ,FX,HH,IG],[U,CH,EL,FJ,FX,GQ,HH],[CH,EE,EK,FJ,FX,GQ,HH],[AV,CH,EE,FJ,FX,GQ,HH],[L,CH,EE,EL,FJ,FX,HH],[CH,CL,EL,FJ,FX,HH],[CH,EE,EL,FJ,FX,HH,HQ],[U,CH,EL,FJ,FX,HH,HZ],[CH,DZ,EL,FJ,FX,HH],[CH,EE,EK,FJ,FX,HH,HZ],[AV,CH,EE,FJ,FX,HH,HZ],[AD,CH,EE,EL,FJ,FX,HH],[CH,EE,EL,FJ,FX,GE,HH],[U,BT,CH,EL,FJ,FX,HH],[BT,CH,EE,EK,FJ,FX,HH],[AV,BT,CH,EE,FJ,FX,HH],[U,CH,CZ,EK,FJ,FX,HH],[U,AV,CH,CZ,FJ,FX,HH],[CH,CZ,EL,FJ,FX,GV,HH],[CH,CZ,DU,EK,FJ,FX,HH],[AV,CH,CZ,DU,FJ,FX,HH],[CH,CZ,DU,EL,FJ,FX,IF],[J,CH,CZ,DU,EL,FJ,FX],[AK,CH,CZ,EE,EK,FX,HH],[AN,CH,CZ,EE,EK,FX,HH],[CH,CZ,EE,EK,FJ,FX,HH,IG],[AA,CH,CZ,EE,EK,FJ,FX,HH],[AV,CH,CZ,EE,FJ,FX,HH,IG],[AA,AV,CH,CZ,EE,FJ,FX,HH],[CQ,CZ,EE,EL,FJ,FX,HH],[CH,CZ,DO,EL,FJ,FX,HH],[CD,CZ,EE,EL,FJ,FX,HH],[CH,CZ,EB,EL,FJ,FX,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l7_0 : LevelN true n60_T 7 n60_d7_0 :=
  levelStep_fast (nl := 219) (nx := n60_x6) (hintZip n60_h 2840 (hintWords 32 102 [0x3c73fcec3fce739fe7f1fecfa7e92a4e9fa7c9624e9fa7e90843ff27df4c58989d3f8c5298a629f97e54a484f7fc50b025ffd292a6691fca5294a92fca9087e5,0xe139c270fce139ce1f87e139ce739ce761f84273ffffc21ffc1f2288afabfaf7fdfd7d8c67d9f6318c39f401827f9ffe00806c0fffe0f981fb3ec3fcfff7fdf,0x3dff1cec678e13fbdf17bdf9f8411793f4f847b9fe7388e139cfe39cfe09ce73b0e739cfe988e2f9d22484e239fdef4ce43fcff3fce721ceaf1cfff9ce099cff,0x424a44729ce2398e739cc7f1cff39ce73ffe7988e717ce9124e239ff7ffc8439ee5f7fc53b0ac094e5fffff28a622fd22488bf2ffdefffdeffbfe9fbde9ffd7,0x2c4853f4a53f49ce73dfe6288e539c87388a72b0e8f90e739fe73fffff94e139ce738be7f1ce739c47988474fd27118dffde25b96e5b9cff2ffde2b0e7288b3,0x18c604219fe7f9fa7f9fbd39b26cf07c1ff83e607fe0f981f07c1ff83e607fffffdff7fdff7c2c0fc2c0b3e1f07ecfa6692a6699a7c99a429fa7e9ffd33fa421,0x122484e239fdef4cff3ffdff7fc73fe7f9fe673fe7ef4c21087e139c21f8421087e10842109c2739ce760421384e1384ffffffff7fdffffdff7fec6318c6318c,0x3d317bfe14e7ff24490f85e9fbde99fc7f7ffef7fdff4fdef4ffebfbfe39d8cf1c27f7be2f7bf3f0822f27e9f08f73fce73f8e73f82739cec39ce73fa6238be7,0x3df3b3ec0fcfffffff28a62fffff48922fffffffbdefffdeffbf3ffa7ef7a7ff7ce7f7bcc678e13fbc2f4c411793f4f85eb9fc7ffbdef7fc1f1fc76799fffbdf,0xe739c47988223a7e938be73ffffbfffffdff7fdce7ffffef5d873b04598849488f739ce7f9fc73fce739cfff9e623fce2f9d22484e239ff7ffcfff9ce7bffdf,0x18000c0021cffffda221ce769c8739ce711da212522210e43fc842109f2100401084f93e42048121081f842721c81f9ce73fce7ffffff9ce7f9fc7,0x21f80000000007c00000000802108421084200842108421087fafe800003e000000d019ffb19f66bec668210fc2c0b3416302c004000fc2c0d40000000003e0,0x2f7001c5fb92900801f942c097ffef56b28862a50a2188bf000a5595652941f07c3f0ffffb8be22fe52288a0289cea5105fffff0000000000084210842108421,0x13f4ad290244948bf44a5204a469fc93f4a2fffa5284fd254d12217d344a52b495294a4491252b2fcabbb8400dd616057fff7ab5ac435ac4b4ad69ffd6218977,0x3f3a7e93007ff084200802108420083e0f8420f8c00003a00034c63000631810ffe30000007e7fffe6c6019fd319af818000009fa50210d29fd129a53e94d129,0x512c4438c4511005f17c4b17c512c45f8fe22f8802f8be20004bfffeb4ad69ffd77bdc004a5c20956005d610b16258d6b588575881f07c2100000ffc60a0280,0xa34a7f44a7fffa5294c529127e9139254a5294b848094a0b8160005815ffeb5ac435ac4b5ca4b17c4bbcae002cb2283e0582202ffff5ffff2ffe0fffee58a2e,0x18c084601801f07fffffd8c07f9c63180001c5939d50381f015dffbbfff97ff07fff73857708bf17fe2f8802f8be27385770be517fe2f8802f8be27384215129,0xbf000bfffd6ba50bf001c20b9292801f2842c10c742fc54120a2087e007c00000601801f07fffffc01ffc210042108401087e007c600001d0001f069800318c,0x3fffb3e42318c000010fc1f000000300c07c1f1801f603ff4a4422a689fa469fa6894a5c92a5294a449724422a1ce72520f80a1604bffb9c52886528a9428be2,0x3fad7ffffffffffffffffff18fffffffafff5ffffff18fff18ffffffe007c1ffe80007fffffc8408401087e0f8000003e0f8c00f8400084210ffe0d7d8c6043f,0x3ffffea0203e0f8ddf5b96efbbe2156bffb96b70169a51325a68ba264baafeba53e52cbeb47fffffe94fffe3fffffffffffffffa7e9fffc7f07e9ffd3ff07fff,0x3e3fffffffffffffffffffffffff07ffffffff213ffffc80ffffffffffffffffffffffffffd7ffffffffffffffffffffffffffffffe3fd7ffffc1f07fe0ffc84,0x3f8340f80000000000004ffc04fffff5afffffff5fdffffddcbfbbf727fe873bff5ffffffff7ffdceffffffad6bffffffdff2fffffffff772feebfef7bfc9f,0x3ff07c1f07c1f07c0000c00e109cfffffffffffffff00003f8340f801f07c1c013ff013ffd7c75d6be307c150681a07c1f00003001e423f5fd6bfafffffffc00,0x27fb42438be73fc402000010869001200887ff9fff0800109fe71fc01007ff39c3f3fffffbfa0ffc200043cff01d1fc01007ff2103fffc9ffffff1fffff8fe3,0x2001c217d22489224892248922488021084213c4413442f944200882f8be210840108421001ff801f07c752941f05405014000001f07c0000c0019884334a2,0x708434892248922489224892200842108422085ff88422084200842100031fc7705c0000062210cd39da22103f39fe20104110d29]) (hintWords 512 56 [0x130e4702a150886e2e150885d1914c605229168a45b17110b44432190bc5e30148c0442f8b0985a26168985429130b058261308845151308c46221108c4421,0x1347046261109846221308844261309a3623110844516134644c3e130f04439150a47a22114605c391188c5822150a478261e0f4783b1dc5c6a261d4685c39,0x1310c871e1f8984d281cc9c4c42210ba4c391d8ee3a351308a4a2e1c8987324918884422170b85c2a110ba45219047e3c221688a3a22168885e2f178a4442f,0x1b8e08c382309a44261f0987826110e44c2692484882311c5a3844130984426114805c391c88c462c130984c22130984c2691c7c7826130984c3c130f44c3c,0x249245e29178bc34579615852592c08c58562b4ac502c2110a5654160b0aa551608c9632194aa52231193c6f2a1b9349849949249232248c892321787c462c,0x2fcc6606532188c6633198cc4622b0a25f2e2f8a8b62c15974505d2e8a0ba2a2e974522814174bd152f178ba5d164b4b72c224b4b84f278b85c1a1b96cb449,0x3319a705a2d0c26c5a3319a73382b0a059379b0b0582c9acd0582c2fcd4c3332313c9f2f230e0713418126642f249265c2f2d1949a6231190c5333118a6464,0x2e974ba61148ac5028140a0ba5d9c0a25c28180a052282b0a05028140a05028351a85028141249230180a05028300c05030349a6725c30cdcb86934998cc5a,0x32124944924924c84932198924933124c864321909249371b8dd3b9d1b0d8239c9765e5d30974ac5d2e8dcba5d2e9a8ba5d2e8a0ba5d2e93c9e6b2e974ba61,0x3113cc469311889e6234988c462311889e6231188c46224988c44f31188c462391249266389c4cc4a24990c86431188924924ce892499e190926624924cc49,0x269b8dc6e371b8e271371b8dc6e371b8e26e389c4e271389c4e271389c4e271389c4e271269c4e271389c4e274279c4e2732793e76693113cd24f3113cc44f,0x1f99892661f9287e3f3b1d87e3f8f0a47e761f8fc7e3f248fccc669f0fc6a351a8d46a351a9d62e353a8d46a351a9246b3d1a9d0e46e371b8dc6e371b8dc6e,0x24c29148c8646b8d1a8fa3b1dcf46a7b3e088f6321913cf04f27d0a832a3c1e092768c9dc9249a04fe52763b4603a491f8fc7e66249989229])) n60_cfg n60_l6 n60_len6 rfl (by decide +kernel)
def n60_d7_1 := [[CR,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,GI,HH],[X,CH,CZ,EL,FJ,FX,HH],[CH,CZ,EC,EL,FJ,FX,HH],[CJ,CZ,EE,EL,FJ,FX,HH],[CH,CZ,DW,EL,FJ,FX,HH],[CN,CZ,EE,EL,FJ,FX,HH],[CH,EE,EK,FO,FX,HH],[CH,EE,EL,FJ,FX,GF,HH],[CH,EE,EL,FJ,FX,HH,HR],[BY,EE,EL,FJ,FX,GK,HH],[BY,EE,EL,FJ,GK,HH],[U,BY,CH,EL,FJ,FX,HH],[BY,CH,DU,EL,FJ,FX,HH],[BY,CH,EE,EK,FX,HH],[BY,CH,EE,EL,FX,HH,IF],[BY,CH,EE,EL,FJ,FX,HH,IG],[AA,BY,CH,EE,EL,FJ,FX,HH],[CA,EE,EL,FJ,GK,HH],[U,CH,EL,FJ,FX,GK,HH],[U,CH,EL,FJ,GK,HH],[O,CH,EL,FJ,FX,GK,HH],[CH,DU,EL,FJ,FX,GK,HH],[CH,EE,EK,FJ,FX,GK,HH],[AV,CH,EE,FJ,FX,GK,HH],[CH,EE,EL,FJ,GK,HF,HH],[AK,CH,EE,EL,FJ,GK,HH],[CH,EE,EL,FJ,FV,GK,HH],[CH,EE,EL,FJ,GK,HH,IG],[J,CH,EE,EL,FJ,GK,HH],[AA,CH,EE,EL,FJ,GK,HH],[CH,EE,EL,FJ,FX,GH,GK,HH],[CH,EE,EL,FJ,FX,HH,IH],[K,CH,EE,EL,FJ,FX,GK,HH],[K,CH,EE,EL,FJ,FX,HH],[O,CH,EL,FJ,GK,HH],[CH,DU,EL,FJ,GK,HH],[CH,EE,EK,FJ,GK,HH],[AV,CH,EE,FJ,GK,HH],[CH,EE,EL,FJ,GK,HG,HH],[AL,CH,EE,EL,FJ,GK,HH],[CH,EE,EL,FJ,GK,HH,IF],[AN,CH,EE,EL,FJ,GK,HH],[CH,EE,EL,FJ,GH,GK,HH],[CH,EE,EL,FJ,GK,HH,IH],[K,CH,EE,EL,FJ,GK,HH],[Q,CH,EE,EL,FJ,GK,HH],[CH,EE,EL,FJ,FX,HH,HS],[U,CA,CH,EL,FJ,HH],[CA,CH,EE,EL,FJ,HH,IG],[AA,CA,CH,EE,EL,FJ,HH],[CA,CH,CL,EL,FJ,HH],[CA,CH,EE,EW,FJ,HH],[CA,CF,CH,EE,FJ,HH],[CA,CH,EE,EL,FJ,HH,HS],[CA,CH,CM,EE,EL,FJ,HH],[CA,CH,DU,EL,FJ,HH],[CA,CH,EE,EK,FJ,HH],[AV,CA,CH,EE,FJ,HH],[U,CH,EL,FJ,FX,HH,HU],[CH,DU,EL,FJ,FX,HH,HU],[CH,DU,EL,FJ,FX,HU],[CH,DZ,EL,FJ,FX,HH,HU],[CH,EE,EK,FJ,FX,HH,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l7_1 : LevelN true n60_T 7 n60_d7_1 :=
  levelStep_fast (nl := 219) (nx := n60_x6) (hintZip n60_h 3307 (hintWords 32 102 [0x4230847110c5588a40fced2288a3fcffffdc872da2309ce724490a045297e542c0007c1f70dcbf8dcef80000000019844334e76848417ce7f88861092e48443,0x14425fe73fc44288492a422bfffffb8425a449124491244912449100421084211042388420084217fe9124491244912449124461344217c4213842f880210842,0x2d69ced13484534e7f88ed6804d125a9089bffb842fa4491244912449124491004210842111a210be2f88420084217cbffde37294a5b96e5b9887134a209eed,0x54a0c4017ffffd7ffa8c0307c6300c1f1b2ac632ac6318c6042118c63a8c7f18c63180031b06318ea16058c0b1811b06c0b020001adffdad6b5ad6b5686888d,0x3e0ffe7ffffff9ffff1c460297ffffcbf087e5bdfe5f97f770801bf42c0b3ffef4771880bb8ab7fd7fff8c4015ef7bfeeebfddff80400ffa16059fff7bff8c40,0x3f3ffff3ffe7f9ffe1605816059f0b261ffd8cfcff3ffe7fffe7f9fe73fce610b3ffffffffcfff0842c0859ffce7fffffff843fffc00fcff3f858167d9ffb3ff,0x75fd475afebf18ebfad6b5afffffffe310c40fb9d5afebf74bff9085ffffe2ad4431fffffffffffffff8c43123ff416942885fa53e31d6a3183ffffc5117fff,0x2a3f8c42bdfffb8003eb9c007ffffb18c6318c6318c67c7f1ffe3fffe3f8d8c60d8c0b02c6303ffb1816302c607ec67fbdeffbfef7bde84216319d18fa318ff5,0x1819058167c2c0fd92947f2914a52c7f1ffe3f8b021648b228421fc4b1f962c0c425fc6312c7f12ffeeff463af5df77c7ffcbff922e3b8c6c1b3ff18be310c7f,0x282fc451f8a34f8be3a0a2288a82a0a22f8bff88854fd1148d22210e94fc6948d294a5294a53f42c69114682ffe5405043a505fa52948c692ffe52ffe5ffffe1,0x25294a4290bff2fe9fa2e85a14420529ff5285a5294a5294a7e852d0a2a0bff95074a7e948c694fd3fffffffa53f4fd3f4a529fa7e9fffc5f14631ffc5ff8be2,0x18c631810ffe307c03f8ff3ffffffcfec67d9ffb02c0ffec633ec77e5f939d2ffe5297ff210a5f1fc7fffff2fffffffff2ffe5293a82fd24297e82fd24294a5f,0x530cc5ffce7ef7fffffffff8420e83b3fcffff8c1400e83fcff4ffe93ffc3ff84210fc3f08421084210b03fffffffffe10ffe3f83a0effbffcff3fffec6318c,0x452fc5f17fe52ce7ffce7f9fe7ff4ca59cfdefcef3fce736326108673f8a73fce6208a73ffe629de7f9fc530cc339ce7f986619859367ff39cff314c54a7e7f,0x3f39dd810b3e2bcff3b8857b8bf777c5f0a02efbbf3fcfe16059fffe5314ff214a54a7e5717e4294bf7fffffffeff9fe7f0b3ec0fc3fffffffffe5fcfff17ff3,0x7ff8a52a5252bffff77efff8ae1fb0325a3ffffe5ffffffffff4a4bffffffff843ffffe2fce7f6043f17e749fc5417fffffc4e77ff2bfe512c4a5fdca5ffff7,0x3e2ffe9e178541505fffc5fffffffcaff97fffbdef7fdfff77c410dcbd002ec0858b15ca31dc422dc5ffffffffffffbbe20dffffdfffffc1f0742c0b3ff1c862,0x3fffffffffffffffffffc5ff8be2f8bff17fe2ffc5fb8a5297fe2ffc5f17c5f10be2153f4ffbfeffa94fd3f4fd294a7e9ea7fff17c45297ff17be2f8a82ffc5f,0x21084210ffffffe7f9ffff9fe7ffb18c6318c6318c60421fcff3ffe7fffe7f9ce739b18c9b181607ec67fec6059360581607ec67ff7bfffffffffffffffffff,0x27ffcc53bcff3fce739fe619866164d9ffce73fcc531529f9ffff9cfdefffff9fe7f9fe7ffcff3ffe7fffe7f9ce7308421f843f084210fc21084210842160421,0x3f39ce7f986619859367ff39fe7314ff314e7ffcfd3fcee298662ffff3bce7ef7e739fff39fe7f9ffd3ffff3fce7ef7e779fe739b193084339fc539fe7310453,0x3ffbfe7f9fc2cfb03f0fffffffffffff3ffc5ffcc5ffcbff17c5ffffff9ce7ffce7f9fff3ffe7e9cbf39fbdf9fe7f9ce6c64c210ce629cc4114e7ffcc53bfe73,0x21f8bf3a4fe2a7ffffffffffef7fdffffdeffbfeffbffffffe73bb02167c579fe7710af717effffffffcff3f858167ffffcc53ffc5fbd29ffdff7fdffffffff,0x3f1f97f18ca428c8511445f17c4228a2214631297ee120320fcbf282e094ae16065ff8e4310d7214a529485f14af2b94bffffffffff4a4bffffffffffff9cfec,0x25ffc8a5fffff6043f14bfffc85f17fe297ca5fdff20b032ffe52f8bf290a5290ae22965273a5294bf297ff2ffff2fffffffe42f8be2f8be2f8a45916258963f,0x210942191645fc4bf8942c0c6258c4a18865ffcbfffcbfffffff9485190a2288be2f8a42f8be2f8be2f88a5148b22c4b12c7ff8fcb18c7ff8c7ffffca5ffe52,0x3ff94a518ca5f8c7f20b02c0b0252964c64bec6318c6318c0b18191645f96258c4b1895916042197ff208421084210ffe10ca518ca5f8c7e1084210842108421,0x3f2fca4294a42fca5fffffff94bffffec087e297fff90bfff94bf17c5f2fcb294bff97e452feff94ae16065ffca5f17e5214a5215c52b94bfffcbf2ca5295e52,0x18c0b3e160581fb19ffffffffffffb18c67d9f633fffffff67d92fffffffffffffffffff297fe2f8a5f14be297c5f90be2f8be2f88a217c42fca5297e5ffca52,0x1085fffffffffffffffffff0842108421f843fffffffffffffffff87e108421604210842108421087e10fffffffec6318c60421fffffffffffffec633ec60581,0x242ffc5f1545f17c421084214a5293a5270ea3abab577ffffbbff77ebffb9ce749ce739ce709c295dcebb842a16851fc7fa7e9fffd0840902ffe5290a3ff89ce,0x18cfffe1f858c633ec10be5b941707ffffffff739ce17dc2ffdce7384e15eee77e52bca43adc75fd7f597ffffffff97ff5fffffffe4290aa2a8bff17fe2739df,0x43ffffe3f83a0effbffffec6318c6318108ea300ffffd7ffaffff]) (hintWords 512 56 [0x21514a9442a214582c160b0aa551650cf22c1188c52292d0c05342a00c8542935a0d0626150a46432371ba833f150a5006b1e8c8642a148f67c3f149f86432,0x10d38422110884442211088454d110884422108884422a621e9687110a4522211088454a11086934810a268e87108844221108884422110884421160b28c42,0xac992b0633198e9f493198e8a9148d0cc86231190ac292b0a2ae56141791f4743978ad44140a1205e47a3aad55aa54c4422a908aa22211088455011084434f,0x2c580582d148a4582c168a8522c160b0582c1108a2a2cae5328d5fadd7a962c16108855dad0a6a429ae21eb6872a152b254ab950a854a85290a5a2d0c1255a,0x44188c86232188c862b5daa625fb498e926331da05767a4178b166b28a45629158a4562814590516314178bd472f178bc5db117cbc582f454bd612b0a50e5e,0x175905c2e171845461110b8b45b2d96ae429b88a4522d148b6e030110b4602217daace2f17d8c522f178bc5e30148c2942217dbedc67b6db0ce7248a451065,0x1e0f0443c1e0f0782a1499c796c338f079791e0b8783c1ea1c7a3b1ddc06a881e0eaf02ea69ec782c16154aa88bb9e4589b2e5daea5cba0aae62a110885d6b,0x1e0f2e9723399d394c1f0984c3c1e0f0782c1e088783c1717c783cbe8f8782a14db50e2c160f4457c170b0782c160b05822b9dc45d7bbd0b29623118f0783c,0x1c9605d152f0e4782c160f2ec5bb7912c2444e8b0583c160b0582cb75a0896622580797f160b0582c1e0f059752d85c582c1188c583c160f2fc2cb28f0782c,0x4a988ce6232188c98a31220c5893227c5c67c40e70f86442230a95c2188c66731d3cc68831988c46331e0c4c2b130ac5026c160450262f538bc5e2ee004c26,0xcb6544422110885c2ec50bb042e170b85422176532792c8e40442d1163c442d110bc5f8917e045e2f178a6a0221799f1d8d33e30ce88c5a20ce8832a20ca67,0x130f08643c80fccf8c33a6c799e16674fc2cce0f084421766f1688cd0a53752160ec778f1aa20529ba89ec7822cc8ba9a7b1e0b058552aa22ee791626f3197,0x170b0783c1e0b0782c1608b2d92170b3402c165e8582caa08c463c1e0f0583c1e0f0443c1e0f07995c899c798d338f04c3ccf8f05c3c1e0f5383c1ed4c7a26,0x14174ba5e14175389c4e0a8b62c1e0b0783ccc650ce674e5587c26130f0782c1e088783c170e6fa3e1e0f0582c1e65f278e2260c8960aa910582c1e0f045a1,0x140a0ba5e2f178ba5d14174bb152f0a852944a271389c1e29d369b4e27136944da51383e4e26d362a14a6d362c158a4ba282e8a8ba282e8a4505e2f178ba5d,0x150a5289453a6d369c4e26d289b4a2707c9c1f271389c4e0f1369b150a5369b4e271389c538b54ea716a9d5029d10b550a8540a456292e8a0ba2a2e8a0ba29,0x178a460291829c609b4d8c14fa5148a4609b17a6c60294a280e4a04a25152624a690c4a03168cc8945028152624a18cc6a031188c6944a28140623118d3829,0xd3978bc5fd317936a74da9d649b5926f48b24da6d369b590a8c22a30a9d369b538a8c29b5926cc22a150a536a74d8b54e2f4d8bd37a317a6d369b4da6d369b,0x2d1693bb032988c862326bcb663d36bb5a6532988c86232188c862d6188c5ab322cd66b3d513752623198cc66331188c44d311349a6226acd66562b0a051a8,0xd90c0b6302d96cb45ad88b6645b1796f562fd38bcb45a])) n60_cfg n60_l6 n60_len6 rfl (by decide +kernel)
def n60_d7_2 := [[AV,CH,EE,FJ,FX,HH,HU],[CH,EE,EL,FJ,FX,HF,HH,HU],[AK,CH,EE,EL,FJ,FX,HH,HU],[AO,CH,EE,EL,FJ,FX,HH,HU],[CH,EE,EL,FJ,FW,FX,HH,HU],[AB,CH,EE,EL,FJ,FX,HH,HU],[AB,CH,EE,EL,FJ,FX,HH],[CH,EE,EL,FJ,FX,GG,HH],[U,CC,CH,EL,FJ,FX,HH],[CC,CH,DU,EL,FJ,FX],[CC,CH,EE,EK,FJ,FX,HH],[AV,CC,CH,EE,FJ,FX,HH],[S,CH,EL,FJ,FX,HH],[CH,EL,FJ,FX,GB,HH],[U,CH,EK,FJ,FX,HH],[U,AV,CH,FJ,FX,HH],[U,CH,EL,FH,FJ,FX,HH],[H,U,CH,EL,FJ,FX,HH],[U,CH,EL,FJ,FX,HH,IG],[U,AA,CH,EL,FJ,FX,HH],[CH,DU,DZ,EL,FJ,FX,HH],[CH,DU,FC,FJ,FX,HH],[BE,CH,DU,FJ,FX,HH],[CH,EL,FJ,FX,GV,HH],[CH,DU,EK,FJ,FX,HH],[AV,CH,DU,FJ,FX,HH],[Z,CH,DU,EL,FJ,FX,HH],[CH,DU,EL,FJ,FX,IF],[AN,CH,DU,EL,FJ,FX],[CH,DU,EL,FJ,FV,FX],[J,CH,DU,EL,FJ,FX],[CH,EE,EK,FD,FX,HH],[AK,CH,EE,EK,FX,HH],[CH,EE,EK,FH,FX,HH],[AN,CH,EE,EK,FX,HH],[CH,EE,EK,FJ,FX,HH,IG],[AA,CH,EE,EK,FJ,FX,HH],[AV,CH,EE,FJ,FX,HH,IG],[AA,AV,CH,EE,FJ,FX,HH],[AI,CH,EL,FJ,FX,HH],[CH,EE,EL,FJ,FX,HH,IE],[CB,CH,EE,EL,FJ,FX,HH],[N,CH,EE,EL,FJ,FX,HH],[CH,CQ,EE,EL,FJ,FX,HH],[CQ,EE,EL,FJ,FX,HH],[CH,DO,EL,FJ,FX,HH],[CH,EE,EL,FJ,FX,HH,HM],[CH,EE,EL,FJ,FX,HE,HH],[CD,CH,EE,EL,FJ,FX,HH],[CH,EB,EL,FJ,FX,HH],[CH,DX,EL,FJ,FX,HH],[CH,EE,EL,FJ,FX,GA,HH],[CH,CR,EE,EL,FJ,FX,HH],[CH,EE,EL,FJ,FX,GI,HH],[X,CH,EL,FJ,FX,HH],[CE,CH,EE,EL,FJ,FX,HH],[CH,EC,EL,FJ,FX,HH],[CH,CJ,EE,EL,FJ,FX,HH],[CH,DW,EL,FJ,FX,HH],[CH,CN,EE,EL,FJ,FX,HH],[BM,CZ,EE,EK,FJ,FX,HH,IG],[AV,BM,CZ,EE,FJ,FX,HH,IG],[BM,EE,EK,FD,FX,HH],[AK,BM,EE,EK,FX,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l7_2 : LevelN true n60_T 7 n60_d7_2 :=
  levelStep_fast (nl := 219) (nx := n60_x6) (hintZip n60_h 3449 (hintWords 32 102 [0x1cea0fe2a09c815ff2ffcaef96ff9165f45c1f182bd607e3057e0b8181fa03f05c1f0742c182a10fffff83a0e8fe300ffffffffffffff87e108421f842108581,0x3e812052f8845a50bf18d1fa511f439c842d6e72051738422a1ce739c0f82416065ffb9c340c432c854a485f14beb5dffffca54a7ffffb84177ffd003ec08582,0x21fffffa8c1f07fff67d9ff8c7f1801f67eb5ad7fffffffffebf709c2709c27384e70a5217e42a8aa2f8be21384e10a4e739ce739c3739ce7384e739c2fb9df,0x2a2a8be2a09ce749d47384e709d413a821385f10bffffffff843f0843f0843fffff5003ff18fe3003e1ffc210843ffd7ff631810fff5fffff67fe1f858c657ff,0x1d2739ce749ce739ce739cead6b5739ce739ceffffffffffafdce739ce77dce94a5f94ab5ad7ffffe92751ce739cead295a3a8ea5294fd3f4afdc270a5217e82,0x3f418e9fa0e9f053ffa5294a7fffffc7f1ffff1fc7fffffffffffffffffdadffffffffffffffff1fc7ffffffaffffafc631ffe3f8ffffffffffc1ffffee739ce,0x285423f4a7c5ff8aa2afeb1a886840c632d285fa3ffffff4fd112fa05f139c31a05110174fd3e3f8fe3a53ffffffffd3f4fffe3fda96a5294a7edffd3f4ffe9f,0x2542d294fd074a5294153e273a94a52945ba94151d4150b4a5288a0e9495254a5294a53f215052a4a94151d4149d4a5294a49031a3fffffff73863ffc1f18cb4,0x1ce155c2fb9ce70bee14a42fc8551545f17c4e10be2149ceafeae7085f70a4290aa218be2f89c228a42a8802ffc42ffc42109ce108421084e1084e10914a529f,0x2ae756b5ab9ce73852709c2709ce17dc29485f90aa2a89c217c42739ceffffffffffafddf70bff13a4e739ce73aae756b5ab9ce77fffffffffd7ee739ce149c2,0x3ffa8ea3afffff83f5fd7eea4a54b3a4e75252a3a4e73a8ead5d5a5255ad2b4953f475294a5294a7e95a7fee949c5953f494a54fd25fad7ffa53ee939ce739ce,0x2bf1fc1ffffffffffffffffffebfffffffffffffffffd6b5fffe3fd463ffea3a8ff5afebfaffffffffffffe31feb5ffebfafc7fad6bfffeb5fd7f5fd7fffffff,0x25f1fc7f1ffffbbab574aa31d463956a31d295ad7f2f83ee756bfafdc31d65ffffe2ad442ffc5fffffff8fff18fe3a8ea31fffffffffffc7ffffffffffffffff,0x25297e521ffe3fffff739ce939ce7386e739ce739ce739ce739cefb9c31fff21b9cef8fe318fff18ffffc863ffc631d475755c377dd5fbabf77c7f1fc7f95fff,0x1cefffff739ce73bffffebf739ce939ce739ceb39ce739ce739ce739d2fcbf2fb9cefb9d5ad6bffffee739df1fc7ffffe318ffff8fe3739ce739ce739ce739ce,0x3fffebfffebbafffbafffffd6b5f957ff97ffffd7ffffe4e949d5755d2fba5f74bf2fcbffad6ffffeee949ce73a43f8ebf97fff94a5297ff2fc9cefd6bf739c3,0x75ffebfd7fffd7ffff8000f8c03183a3d7c6318c0318063183ff18c1fd7f5ffebffd0c7aefffdeffbaff7ba0ebfdeebe3f8fffd7fff1eb5def47a1f7bd1ffff,0x3fffffffffffdfffbfff7bf0fffdffffff8fff1ffff1ffff1fc7dffc7ffffffffffffffffffffffffffffff5d7f5faffffaff5ffff4318c751ebe318f43f8c63,0x3fffd6bffffff0fc3fffffffffffffffffffffffffffffe318fff1fc7f18c631fc6318ffffffffffffffffff0001f1ffe3f8c7ff8c63f8fe31ffe3ffffff8c7f,0x3f0ffffffc3f0ffffffffffd7fffffffffffffffffffebffffffff6bf00c1ffb3ffffc63f8ebff87ff0ffffffffff8fe0e83bfeffffffd9f67ffffffe3f8fe3,0xa2fc45d10c5d1744e90a2e1162218c5d10c5d1744200ba217fffffff4a7ffffffffffff5003ff18e83ffe81ffc21ffc3fffffffffe0e83a3f8fe3ffffffd29f,0x2f770bfff843f100016042c10c02000a570105295df04af20b03295fbd1c8621ca42ade5594a5215c5794ae52c8b228fa3917a32cbbd917bd2f7a31f7b217c51,0x26042c0080018c62afff589631fc7e518003fffff00000057e000c631d6a3f8ef70000077ea570003a842ca8aa318c6215ea218fff18c75f8ffffffe00000e,0xa01806018c032d7ffafcbfffca318c00f8fe318c63a8cb118c651800318c63afff5f963f8946000fffffc000006318c63ffc63f8fe3ac46ebddc5f8821f9420,0x1606a318c6310eb510eb21d45714ae0054b228060180602d7ffa97ff28c6000c6e1886e1162218c431004310c5517c5128bf110c4017c5f1000210c43154b2,0x4218c63fd47f1def7bfff70000015eee2ffe5138016042c10c6300040001c5439ce7381f04bf20b032fffbd7386218bf4453f217c52fad60038a8294a0181c0,0x2b5156a240aa2ffc5ff8bb515462e8ba20085d10917ba00300c0300d17ba3ffffc630006370c437087f10c62188021886240ae2ffc5ff8be310c02f8be200843,0x6273bfffffe000000739c303ab5afc0e022b50d42cefeb5ad475a087418a94f8aa2fffff456a818ea31a0751d515aa3bdef6b518eb570c5570ab517ea2a8862,0x2221a0481204812042009021384172102b943f0941d0742c0b3ff723ee4380510d031450e739d12c7e5ffca540c63f8fee1fdc3f8dc20b8bff9420009810b04e,0x42f885fffff294a5294a5f95ff71164e13be8086570024c0864218e4300a5f938a873908716352b9087163f2fff5fffee1205128bf117c5517c5f139c243845,0x21b97a005d810b00229463b8af7896f72feffb94a52a252949089491294a489491294a5fffffffb9029384870a5214852148521205214a42fc85f17c5f17c40,0x3e2fb9dffffff5adce4164545ee82c62545ee82c625fffffffdc815dc22c44340a2288a2288902b8a2517e22f8be2f8be20085110bffffe57fca318baff13be2,0x3fffeb5afeb5ad6bfad0fe3feb5ad6b5ad0fe3fe81a0681a0681a0681a0775a00401ffce7003e06019ff9080423ff73be87082e087fffdc5d003ac08582739c3,0x6b5ad7fffffffad6bfad0c631eb5ad0c6318000000000000000c00f80000034007c00000000000000000d6b5afeb5ad680007fff]) (hintWords 512 56 [0x31988c463ddee8bc561417859b9dc0b0582cd9ec87c2c1188c582c1617c59b0d6e9859b72dec76db5da21f6661ba9849b33d79189a46d61348da823170b846,0x2e134d25cdd970b84f30973725c2e170d2692e168cc6625168cc5a3316b745a2d168b449248c0b5b82d198b45a33168b45a33198b462269889a4d31134c44d,0x140a46028b18a451572b0a45028140a05030300c0c030470c11c2829148a430140a16e29180a09a4d269349a4d269349bbcb11349a4d269349a4d2f9342e69,0x30984ac562b6ecbba82e8a8c3642e958ba5d29158ba5d26984c24d471745461148c052301495b7a56181586056291485052290a0a430141490e282b6e851a7,0x269349a4d26934c44d311349a62269889a4dd4e10c462df934c64d317009bbf310a4adbe14958ac2b15958568e5c0ac50282b0ad1c562b15b7a562b0a0562b,0x33148946429148944d26934cc66e0998cc663370ca466346acd1a346193136a46564c86432190d1323413785c15ccc6d358362e4d9aac2f009a4d269349a4d,0x34934d269269a4c5ac269a7484e3162ad66231188d26299934d24d5f9889a4d5f934c44d311349abf269889a4d5f988c46231198e466e2198cc6633128cc52,0x269349bc6389c4e271389c49a91269c4e271269378a7138b0716c1ad1c4e2c026934ca65329c9226431188c8c0329a4e84d26934d269269a4d24d269a7844d,0x3a1349a722d9b89a4d375b4dcbc2d9349a6e371b89a6e37720dc6e371b89a4d371349a4d26934dd6c3771c9a4d26934e271269349a4d389c7884dc61c4e24d,0x620c060c41aec46035b80c06a351a8d4b4c4e5724944a2d128945a250cc943319928604a250c0603019a30662d460c0662d180cc5a33198cc666e371b89a6e,0x33168b4662531494662d168cc6633168cc66de968b45a33168cc5a2d168d05a2d1a05a8c628b45a8c2d1a0b42d2d1a18ac562b149249249298835623106035,0x2d198b4be2d1997c4a1faf97c4a3319b8866330a57c682d168d029460ff2029460fc7e3f1f968cc30331997c66331a3966833168b466330c0b4662d168cc5a,0x2d168b45a2d2ecb45a33168cc5ae70c0605a2d168605a18128945a2d128945b2d96cb65b2da08b64a2df3494b914ae4b65be616c5371ad8a53b2933168b466,0x2e744b84d30984b85c2e184b8612720ba04e411349bcfba8aae68295209045b2d968605a2d198cc4a2d2ed76bb2e134cc6614969765a14dcab84924968b45b,0x111f0f8221d8ef9235111ecf7b4a69ec447c3e088588716154aa873c8b2ee2c3c8b14e2c3c8b05a2d2e184b85c349a455742793cb44d2e171045c2e1709a5c,0x168b458cc119505a2d168b5969165a44be2914e6c535d6032b8a29cd0a4582c160b09a4d45a2c582c473211cc8dade0acc7111f0f8223e1f394c3e9f48454d,0x14f20583c4396fa0822da0b9a5bbdd79825b4105d389ce7f32f4cd4e0b09a2a269345287bca1d0e4d1e8a853c71ea1c7bcb1ff18522c161f8fd9d149f8582c,0x188cc42b1188cc62125884942b4d0a8542b4d0a851834d0a85951e10b293b7479dbe1f0b05817ea0f8597d160f854ce2db38525bbe21c525b670f0782a])) n60_cfg n60_l6 n60_len6 rfl (by decide +kernel)
def n60_d7_3 := [[BM,EE,EK,FH,FX,HH],[AN,BM,EE,EK,FX,HH],[BM,EE,EK,FJ,FX,HH,IG],[AA,BM,EE,EK,FJ,FX,HH],[AV,BM,EE,FJ,FX,HH,IG],[AA,AV,BM,EE,FJ,FX,HH],[BM,EE,EL,FJ,FX,HH,IE],[N,BM,EE,EL,FJ,FX,HH],[BM,DO,EL,FJ,FX,HH],[BM,EE,EL,FJ,FX,HH,HM],[BM,EE,EL,FJ,FX,HE,HH],[BM,EE,EL,FJ,FX,GA,HH],[BM,DM,EL,FJ,FX,HH],[AC,CZ,EE,EL,FJ,FX,HH],[U,CP,CZ,EL,FJ,FX,HH],[CP,CZ,EE,EL,FJ,FX,HH,IG],[F,CZ,EE,EL,FJ,FX,GC,HH],[U,CZ,EE,EL,FJ,FX,HH,HP],[BR,CZ,EE,EL,FJ,FX,HH,HJ],[CZ,EE,EL,FJ,GQ,GU,HH],[CZ,EE,EL,FJ,FX,GQ,HH,IA],[L,CZ,DL,EE,EL,FJ,FX,HH],[L,U,CZ,EE,EL,FJ,FX,HH],[CZ,DS,EE,EK,FJ,FX,HH],[AV,CZ,DS,EE,FJ,FX,HH],[H,CZ,DS,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FZ,GQ,HH],[F,CZ,EE,EK,FJ,FX,GQ,HH],[F,AV,CZ,EE,FJ,FX,GQ,HH],[L,AV,CZ,EE,FJ,FX,HH],[AV,CZ,EE,FJ,FX,HH,HI],[F,CL,CZ,EL,FJ,FX,HH],[B,CL,CZ,EL,FJ,FX,HH],[BS,CZ,EE,EL,FJ,FZ,HH],[CZ,EE,EK,FJ,FX,GP,HH],[AV,CZ,EE,FJ,FX,GP,HH],[BU,EE,EL,FJ,FX,HH],[CY,DZ,EL,FJ,FX,HH],[CZ,DL,DZ,EL,FJ,FX,HH],[AD,CZ,DL,EE,EL,FJ,FX,HH],[U,CZ,DZ,EL,FJ,FX,HH],[U,CZ,EE,EK,FJ,FX,HH,HZ],[U,AV,CZ,EE,FJ,FX,HH,HZ],[BG,CZ,DZ,EE,EL,FJ,FX,HH],[CZ,DZ,EE,EL,FJ,FX,GW,HH],[CZ,EE,EL,FJ,FX,GW,HH],[CZ,DZ,EE,EK,FJ,FX,HH],[AV,CZ,DZ,EE,FJ,FX,HH],[Z,CZ,DZ,EE,EL,FJ,FX,HH],[CZ,DK,DZ,EL,FJ,FX,HH],[BG,CZ,DZ,EL,FJ,FX,HH],[CZ,DZ,EL,FJ,FX,GW,HH],[T,CZ,DZ,EL,FJ,FX,HH],[CZ,DZ,EK,FJ,FX,HH],[AV,CZ,DZ,FJ,FX,HH],[Z,CZ,DZ,EL,FJ,FX,HH],[AD,CZ,EE,EK,FJ,FX,HH],[AD,AV,CZ,EE,FJ,FX,HH],[CZ,EE,EK,FJ,FX,FY,HH],[AV,CZ,EE,FJ,FX,FY,HH],[D,AK,CZ,EE,EK,FX,HH],[D,CZ,DO,EL,FJ,FX,HH],[U,CI,CZ,EL,FJ,FX,HH],[CI,CZ,EE,EK,FJ,FX,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l7_3 : LevelN true n60_T 7 n60_d7_3 :=
  levelStep_fast (nl := 219) (nx := n60_x6) (hintZip n60_h 2169 (hintWords 32 102 [0xf80000000000c00f83fa07c00ffc00003e007c1f07fffffc00febfffebffffffffffffffffffffffffffff8fe3ffffff8fe3ffc1fffc1f07c1fffc1f07fff,0x3ffffffffeb5ffffff0001fffffffffe3f83ff06b5ffff5fd03e0f83ffffffad7fffffffffffe3f8fff07c1fffffffffffffffffffffffc7ffffe318c6318c7f,0x452fc05014bff83fff87e1ffffff8c43147e5114452c8bffffffffffffffff003fff8fe0ffc01ffc3fffffffffe0f83e3f8fff07c1fffc3f0ffffd7f5ffeb5f,0x4010c05294a0000000001ffffe5294a00000000c43114451004010c431004010040100401004010c221004017fe00000318c0007fff2fc0007c21f886310800,0x40104420085f003fffffe0f817ff87e1ffffff8c4317c5f157ff297fffffe0f83fff87e1ffffff8c4317feb12c4b5a16007ca5294a0003e0007e1f800310c40,0x4b1144a10be01084210802110e7003ed110e73b4e439ce7388ed1092917d6bffc00f800007d6bffffff80000001f12c4310c401004310c5f100401004010040,0x1f000201fc3f4a444589bf111624913f487e9108274a7c749fc94884911c494a7c94a43f4913f588824a486288e2188b811c48ffc49125a210be210a22,0xe24fd29b8062f888f17ff339e7f213ff99c27ffc04200e707c0000000f8001007e107fe7f9c1f06bffffc1fffe7ffcfffe109cd4c2c67f402101ffffe0003e0,0xff39c842106427c9ff9081207e109c87204e727c0407c9f39fe739084213e4f93e4010e4f9c9ff9ce4f9c9ff93ff2009affc044a5273884149cff109294a522,0x129208494fc49489296b7edffc496884210842688ad10bed10be200be2f8842108426b7edffc496884210842689a217da217c4017c5f10842108423084239ce4,0x17f0fd6bfad1f390ff3fce721cef3bc673ffe709ce1387e139ce739de7e109ce739ce700f23c9ffbf4ffe9ef67fecffd8738fe3fffe0200210fd8d6ffe948849,0x1cdffdbff9095fb844134521544417c5f139ce689c270882709c2f8842709a4234842108f234c4219b00b601211f0310866a10d410884042837c9f6fd7f5fc9f,0x9ff93ff68842f892210a22138441145f1105f17c4210802108421086211da20005f108827088268be200be2f88421004212442108421348469084212a46b884,0x38100fe1390e7318e72884439d5e39ce739fe7688e0388e238bff3a44909c49494bff97eb688a2109a212445ffc421081feafe2010441247fffce438fe3fffe4,0x3ff01080f909ff9cff010802101f0001f07fff07c200fc20fffffffcff383e0d7ffff83ff213fafff402101fffffc2139afff402101ffffe4203e000000ffc00,0x3e24a4a5ffca007fe411040a83eb77c9f27dcdffda217ffff909f17d204804000be21104e110456885ff884017c5f108491084210840f8c4840847f8be427fff,0x3fff8004254000000021000000000001f07fed1085f1244217c427088228be220be2f88421084277c9f22ddff944227c9ff7bfffffff6b5a268bff2c8054893f,0x842100407c84ffffff80840000427fe0f83e0213e007c1fffc84ffffff83e0fffffffffff909a01084f900401340ffc9f27ffaffffa07c1f213fafff402101f,0x3e03fce439ce0390ff3fce1380e739ce4203ffffffaf9ce0003fc213842681f2009f06bfafe87af87800b48468000a83ee211c4235bffffe2ffc424a45f213e4,0x9f27c9f27c83200802109f2108721fe439ce439d4339fff384e709c3f09ce73fcfc213842109ff83e4f915f57fff633fffb18738ffffffe0e00210fd84380e0,0x35ffebe0f9004003fffff9c09000187fff892d1084810851108c228842108c211084108421244d134441105f17c421084213c9ff9004203e427c9f210842109f,0x7380d7ffff821ce7fffffc000001fe109c]) (hintWords 512 56 [0x6ab55a8d46a92492d56a925aa496a925aa4942925aa8569a150a8569925aa4942925aad524925aa5a2d35492496a968b4d424b5092496a125a849249689249,0x24924924924b4d0a8569a1492494e8c93a324ea753a9d412753ab917a74b7296a92492d524b5492be24b557cd342af97cd36a92492496ab51a8496ab55aabe,0x6613cb84f2793c9e4f6b0dc6e4f2793c6e4f1ba150a8241130988295209049d4e92492d56a92576bb5d93dac5a24a7492856612492491912576492d1249249,0x6c361b0236688d9a3266b59ac8542a2d16d86c0c998cc6db6998cc11b6046cc6c33064d86c08d9a85668c99acd42a150acd278dc9e372e13c92d61b8dd044f,0x748bdd02f178c9d0e8190c05e2f9675bafd6eacacd46a3539058d86c361b0d86c359b8d666b61b0d86c33198cc11b6198cc660c90a236633046cc11b61b0d8,0x760c8ba8676b8bb2ec19174704c260e06e4f9691c704f278e09e5c2e0dcb4867096bb057ec380584f278e07037170dcc22e1733d9ecf24ba1d0e87433c9249,0x970c1d2dfeef70d4f01918bb623191889a62269889a4d31769deef77bbddeef77bbddeef1c0e0f05c261d8ec763b0c8ec76179d8b45a17bb5c5d9433b5c5d9,0x1c0dc6e5c314cc8c621c1199ecf3133cc4cf679243e1f0f87d9e4924f705e320f87c64e9ef0c83e1f1916a642f17f7859db988b03f30161943fdd97984d5dc,0xf8ca65e6f2f88bef0191883e231189846f0310c8c432f278fc3e03188e6330f1784caf00fbc0462319188c43231bc3c1df118c8c4652293c9e37ee9186e38,0x749946462310c846f1278dc9e4f1bf9bc83726988c4623118a6662279886e62679899ecf3133cc46231188c4492487c921f2487c641f0fb3c9249f2f8c641f,0x7b968645af479cd47d3a8d46a751a9d4ea351abcc9238263c89e4924924ea493a9d4ea49249246449248bc5e2f24cd470371b924ea750f87c3f343a9d43e32,0x169eef77bf9cb4f72d168b4e92d168b45a])) n60_cfg n60_l6 n60_len6 rfl (by decide +kernel)
def n60_d7_4 := [[AV,CI,CZ,EE,FJ,FX,HH],[Z,CI,CZ,EE,EL,FJ,FX,HH],[CZ,DL,EE,EL,FJ,FX,GE,HH],[CZ,EE,EK,FJ,FX,GE,HH],[AV,CZ,EE,FJ,FX,GE,HH],[U,BT,CZ,EE,EK,FJ,FX,HH],[U,AV,BT,CZ,EE,FJ,FX,HH],[CZ,EE,EL,FJ,GU,HH,IG],[AE,CZ,EE,EL,FJ,FX,HH],[AV,CZ,EE,FJ,FX,HH,HJ],[A,AV,CZ,EE,FJ,FX,HH],[U,CZ,EE,EK,FH,FX,HH],[CZ,EE,EK,FJ,FX,GV,HH],[AV,CZ,EE,FJ,FX,GV,HH],[CZ,EE,FA,FJ,FX,HH],[AN,CZ,DU,EE,EK,FX],[CZ,EE,EK,FJ,FX,FZ,HH],[AV,CZ,EE,FJ,FX,FZ,HH],[F,CZ,EE,EK,FD,FX,HH],[F,AK,CZ,EE,EK,FX,HH],[F,AN,CZ,EE,EK,FX],[F,DD,EE,EL,FJ,FX,HH],[F,CZ,DO,EL,FJ,FX,HH],[AQ,CZ,EE,EK,FX,HH],[CZ,EE,EK,FK,FX,HH],[CZ,EC,EE,EK,FJ,FX,HH],[CZ,DR,EE,EK,FJ,FX,HH],[AV,CZ,EC,EE,FJ,FX,HH],[AV,CZ,DR,EE,FJ,FX,HH],[CO,EE,EL,FJ,FX,HH],[CG,CZ,DO,EL,FJ,FX,HH],[CG,DO,EL,FJ,FX,HH],[BL,DO,EL,FJ,FX,HH],[E,CZ,DO,EL,FJ,FX,HH],[CZ,EE,FF,FX,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l7_4 : LevelN true n60_T 7 n60_d7_4 :=
  levelStep_fast (nl := 219) (nx := n60_x6) (hintZip n60_h 1478 (hintWords 32 102 [0x707ce739c07e109ce739ce70002009ad001a7ff5ffeb5f39f5f1e8012040007ca2388a700c4740bfffffe000000ffc84ffce7f808407fe1200010fc1081fe7,0x3e4f80840ffff390e4f90e718c6d110e73b4e439ce7388ed1092911fe7118e739cc73fce73fc424a7ffffc7f3fcfff8fe0e7ffc390ff3fce721ce0f9cff01ce1,0x3e73e883fffe00803ffffffffc63d6bffffcfff8c7ffffffff084e0c7ce7c9f27f9ffffffffc00f9cfff90e439ce4390ff384e039ce739ce721fe73908427c84,0x3fcffffffffefffffffffffffffff9c8738fe739fe739c873bfe7f9cff3fc07387e7ffffff9ce739cef3f09f20f8fe7f8fe739c03c8f27fef7bffffbffffffff,0x3fffffffffffffffe3fff9ce73fce739cff39ce739ce739ce739ce739cfbdefe7f9fe3fffe71ff7ffefff1ff7f3ffffc30e7defff3ffff3fffffffffffffff9f,0xeaf9cff3fc07387e7ffce739fe7e0c9f273e4f93e427fe0f93e457d5ffffffffffff9cfae0ffff80200ffffffffffffe318c6318c7ce739ce739fff39c1f39f,0x6420c6420c84f93e421084213e4f93e4f9064f900401084f9084ffffffffe427ffffffff1fffffffffffffafffffffffffffeffffe0f9c6439fe721ce739c87,0x84225294a442225a96a489227e9fa5294a529fffffffc6318c6318ffffffffffc7f1fc63f8c83193e318c8327c9f27c9f27fe4ffc9ce73e4f907f213ef27fe4,0x3eafff9ffff9cffffffffffe7fffe73fad7f5fd7ffafebffe73faffffcfff9c57f9fe7f9fe7f846908421042108441344d1104417c5f10842308421084223484,0x9ffffff213fffffe00803fd109cff384d13e4e7f9c27c9cffffffff9c27c9ce109cffc7fe109c1fc7fe109cfe81fe109c07c1ff83e0ffffafff9fe73eaff3ff,0xfff90873fc84ffce7fa884f9cfffffff00401fffe7f9fffe73ffffffffc39cfff8427344febe423ffffff9cffc01007ffffffffffffffc84fff842735c7e944,0x42109659140302c030157ffacbff9463000635ac43588b110c62188021886258be28945f8886200be2f880017ffff9cff213ff39fff211e73ffe00803f840ff,0x3ffa97ff28c6000c63188751162218c431004310c5517c5128bf110c4017c5f100020006217d224892248922489224880210842788822b442f944200882f8be2,0x842084210882689a220882f8be210842108a52940000000003ffffca5294000000018862288a2008021886200802008020080200802180552c8a018060180b5,0x39aff15c5295c5694a56b9fff35ffebeafab81d7341d0741d06da0eac123484]) (hintWords 512 56 [0x35314b47662b1504823c0e0706130984c24723bed168b45a2e73e81c18671e77d3a460381c0dc6f377c0c9f0f874cd87038f4170b85c1c0e06e371c0e0b85c,0x294f16c381c22c6e783c13d0482e120a76763b1d8ec8b459d97276192e4ec765c9d972762492572b9e0ae6745a351d8d46a2d1d8b45ade968565a180c18a6a,0x38f1092493b2f9ffeb379bcde6f379d8de523b7abd276379bcb46f379bca46f3b1bcde6f379bc3e6f2912492495b124ec493792492b624ad8a449291bc93c3,0x3a9d470372e171da5c2e168b45a18168b45a3a968ea753a9683e1f2d168641f0f968b45a71760b45a3b1d8ecbe3b1dbd6be38924e24938924e249249c49249,0x2d1683e5a2d1690c5a3a9d60875821d4ea35820d4b4753a968ea753a9d4ec753ab84eae13a9d4ea30181d4ea753a9d4ea753a9d4b4753a9d46675709d4ea33,0x3a9d4b45a3a968b45a2d124ea753a9d4924924924b4493a9d4ea753a9d4ea753a9d4ea6a3e8c99e1f3b3843e1f3b21a0a863b2183e8670a190c300fa190c5a,0x3b07cec1f3c07cec763b0c8ec1f3b2e573cd5ccfcea753a9d602763a9da02763ac04ea5a3a968b4753a92492492496892753a9d4ea753a9d8ea763b1d4b475,0x44b3cc25c1c0e070381b8dcb85c2e168b8783c0e070371b9e10482e820a82760f9e104302d1d4ea5a5daed765c74968b45a2d2ecb4322d168ec762d168ec76,0x1d8b45a18168b45a351f5989088b311f1047c43dfee47c40d71a351f512cf44b3fdbec])) n60_cfg n60_l6 n60_len6 rfl (by decide +kernel)
def n60_d7 : List (List Nat) := ((n60_d7_0 ++ n60_d7_1) ++ (n60_d7_2 ++ (n60_d7_3 ++ n60_d7_4)))
theorem n60_l7 : LevelN true n60_T 7 n60_d7 := (LevelN_append (LevelN_append n60_l7_0 n60_l7_1) (LevelN_append n60_l7_2 (LevelN_append n60_l7_3 n60_l7_4)))
def n60_x7 := toC16 n60_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len7 : 291 = n60_d7.length := by decide +kernel
def n60_d8_0 := [[AV,CZ,EE,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HH,IG],[AA,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,GK,HH],[CZ,EE,EL,FJ,GK,HH],[CA,CZ,EE,EL,FJ,HH],[CZ,EE,EL,FJ,FX,HH,HU],[CC,CZ,EE,EL,FJ,FX,HH],[BM,CH,EL,FJ,FX,HH],[CH,EE,EL,FJ,FR,FX,HH],[BR,CH,EE,EL,FJ,FX,HH],[CH,EE,EL,FJ,FX,GQ,HH],[BS,CH,EE,EL,FJ,FX,HH],[CH,EE,EL,FJ,FX,HH,HZ],[BT,CH,EE,EL,FJ,FX,HH],[U,CH,CZ,EL,FJ,FX,HH],[CH,CZ,DU,EL,FJ,FX,HH],[CH,CZ,EE,EK,FJ,FX,HH],[AV,CH,CZ,EE,FJ,FX,HH],[CH,CZ,EE,EL,FJ,FX,HF,HH],[AK,CH,CZ,EE,EL,FJ,FX,HH],[CH,CZ,EE,EL,FJ,FX,HH,IF],[AN,CH,CZ,EE,EL,FJ,FX,HH],[CH,CZ,EE,EL,FJ,FV,FX,HH],[CH,CZ,EE,EL,FJ,FX,HH,IG],[J,CH,CZ,EE,EL,FJ,FX,HH],[AA,CH,CZ,EE,EL,FJ,FX,HH],[CH,EE,EL,FJ,FO,FX,HH],[BY,CH,EE,EL,FJ,FX,HH],[CH,EE,EL,FJ,FX,GK,HH],[CH,EE,EL,FJ,GK,HH],[CA,CH,EE,EL,FJ,FX,HH],[CA,CH,EE,EL,FJ,HH],[CH,EE,EL,FJ,FX,HH,HU],[CC,CH,EE,EL,FJ,FX,HH],[U,CH,EL,FJ,FX,HH],[CH,DU,EL,FJ,FX,HH],[CH,EE,EK,FJ,FX,HH],[AV,CH,EE,FJ,FX,HH],[CH,EE,EL,FD,FJ,FX,HH],[CH,EE,EL,FJ,FX,HF,HH],[Z,CH,EE,EL,FJ,FX,HH],[AK,CH,EE,EL,FJ,FX,HH],[CH,EE,EL,FH,FJ,FX,HH],[CH,EE,EL,FJ,FX,HH,IF],[H,CH,EE,EL,FJ,FX,HH],[AN,CH,EE,EL,FJ,FX,HH],[CH,EE,EL,FJ,FV,FX,HH],[CH,EE,EL,FJ,FX,HH,IG],[J,CH,EE,EL,FJ,FX,HH],[AA,CH,EE,EL,FJ,FX,HH],[BM,CZ,EE,EK,FJ,FX,HH],[AV,BM,CZ,EE,FJ,FX,HH],[Z,BM,CZ,EE,EL,FJ,FX,HH],[H,BM,CZ,EE,EL,FJ,FX,HH],[BM,CZ,EE,EL,FJ,FX,HH,IG],[BM,EE,EK,FJ,FX,HH],[AV,BM,EE,FJ,FX,HH],[BM,EE,EL,FD,FJ,FX,HH],[BM,EE,EL,FJ,FX,HF,HH],[Z,BM,EE,EL,FJ,FX,HH],[AK,BM,EE,EL,FJ,FX,HH],[BM,EE,EL,FH,FJ,FX,HH],[BM,EE,EL,FJ,FX,HH,IF]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l8_0 : LevelN true n60_T 8 n60_d8_0 :=
  levelStep_fast (nl := 291) (nx := n60_x7) (hintZip n60_h 6694 (hintWords 32 102 [0xe76a084fa0e7f80a1380e1c1884334e769484b94e7bfca82fef0ffe007820050143b0e03b0ec300060080200802008036004160c0300a82a0a94a5046108421,0xc66e0c77b4c7034c781cc709cc7434c71b4c70b4c7034c72948631cc7290c56808a380f821084210e7684ec384f839c8731ce73fce43ffe347ce33e306210cd,0x2701f39087f1c9427c9e210fca12e42139c3f284b9098ad31ccd335a669ced3b4e639ce781e077c0cd699a73b508421073a0cd699a73b4ab2aca73ad655950b,0x32131ffff9cdff9fe5f9fe5084fffffe0fa8e03abff2fcff3fca761d813b0e13b0e13b0e13b0ff3b0ff67ffff94a038cffffcbf3fcff2fffffb0e7614250c405,0x21087e509721c1705f97e5fb03f097f12fe25c84bf287ffffffffffffffc2c0b02c0b3e1607ecfffffffffffffff6042cc8721fe439c87f90e72108421fe439,0x1665808327ffffad7f2117f5b7e86a084fa021620cb09004cfc2142c24220216856d5908108421fac2bc871ffe02c0e3e1607ecc7e388fe3f6042c284a1284a1,0x168098c6298c6c18c6798c6018c6818c6098c6418c6198c6c84c631806318c1093ed293e42b5a42340451004510842109f234216102467c2422dac0b7e1213ec,0x39c872100421087eb02fe02fc1f280000018108336c98c6318c633def798c630601840300be06418c6321084210842021418c1318c632c2b0ac2b084210ad61,0x211a429f8d831840118d6b48d692fd231a4691a4691a469024690a569ca7254e7291e5231a4034852148009597e507c0b07c050b02b0b025f8401fb161c8725,0x1392e53ffe729e8120024290a4004a17d4fd684c4bd4fcbd484216302908589fa4691a7a918d2b2fca34fd634a1634fca34c4a018160180a10842c0ac2c096c3,0x3e900d3f4fcbf4fffffa7e9025890a569ca6314fcb92a73f2a7f9483e90a4290012b2fca0e8160e80a160561604bd0803d62d691ad25fa7e348d2048d214ad39,0x121087a01a460ea7ec8b029b0621627f18a469b0e298a7314a13f5fd285acbf2842107c0b183a91a7a007c050b02b085890a58c0b025f8401fb16b4fd691a7e0,0xcb4dcc9c9539ca729024290a4004acb2283e05822028581585812fc200fd8b5a62b4c4b14c6314c5204b1214ad394c4b14fe398a729024290a4004a1714fd68,0x1091b9234fd0e4e5090843f2c53f4c4ab2dca3075234f400b8160f80a10b1214b18160561604bf0803f65be34fd234ffff4ad6942d25fa7e84a1204a1214a109,0x5ffc4427150e7200e07c057202e0b025f8401fb1ce4a1c92fd2842509025090a5c84a109c9539ca729024290a4004842e89509f9509e8069181096202908509,0x3ffffffff97ffffffffa7e2fa7e28a7e2fa622fa7e2fa7e2fa7e2b27e2f8be22fca2ffca2ffc5ff8be2f8a3112e228ac5fb7e2288be2f8a22f83e20445f11440,0x3eb12c4b12d625fc4e4ac4b4b84b4fc4b4c84b4d44b4fc4b4fc4b4fc5f7004b12c027096e5897f58bf217fe2f8aa2f8be200962fafe212d02f97e5fffff2ffe5,0xc0b00c0b00c0ffe000c23001ec607ec787ff63181ffd8c6054a63001f81806058c6058c6040000c6177d6b5b96e5fd6eafeb272feeffff2ffebfffd6b72d62,0x210842c0842108421084210842108421087fffffe0e83fdf83a0ff58c6318c6318c630210fc7f1ffe3fffe3f8c0018d8c60d9f0303f0303f0303f0303d00c23,0xfffffc1d0741d076c3b0ff61fed61d86000fe1087e1087e1087e1087a108461087f608421184300843f0843ff84210ffe10842a08420084200842108421,0x11101702c1d00000280200802c033ff0007518802f8c1f057e048402181210081f044000001f0740000c007908ff83e13880700402f97e7f9fe50108051cea,0x1ff801f07c752941f05405014000001f0740000c007908f2b4a5f97ed0108056f6a00003582e0280006300108400f8800b0c0208803483e90044008800013ff,0x200b00cffc00b006207c0258feb1fc7f0242010c0908040b8100b82e000000b82e00006007c1709040200201188437db7bfff76a8172008002a10b800019400,0xe07c120000007c1d00003000c421b18ffffffe004201508280000d60283e00018c00421000401882200d2efa4011382201804ffc0611017f80050000058020,0x1cb294bf28ac5189cb2b8a52950e484a2f9521708b52fcbf2fca52a0a5335a62b4a5f97ed334a128be5f99a2fbdfffc21f294a858000ffc00f83ee1adcbf8dcb,0x3f212d7fffe490fc5ffa432122f744bff97effbfeffbffe5420b8c5c2717cf70e046210d86dcff3ddbf212ff39ee52a1052acab294a0e80a161581284bffb90b,0x2e5b96e52950529884315a52fcb76fc84bfe10b94a545ca52f4002b0212fc452d865104458a4bf49422284452949fb9422214ab5acab282e0e858167ff690c43,0x17f5fd6b2a165335a6c37e7f9fedfbdfff9cff29568296ebe800b6042b12d6e1ac4e089684bbe95844e089a659fff69847594a5ffd77fae25296e5414a5296e5,0x2cb0c2118021f8d83184600fc6c18c631d463f8c6318c6300c0318c6000c63084750e439c873908fa318c21184210842000165597ff73be872d6e5fd725d57f,0x321ce721fff3908c2118c2108421fe728ef7bfea3b1ef7bfef7a10858c08421633fd18c63ef4631d7ffa8c1f18c0818c1f18c11183e318060180610842c0d42c,0x3fffffffffffffffff6042cc87218c63f8e6210c421fe439c8421087f9cfffff8fbdf8fa3e8fa1605816059d0b061ff58cf8fe3ffc7fffc7f1fc63e8c610b321,0x3fce7f90e72108421fe728ffffffa3ffffe3fffe21087ffffc7fefc7fefff1ffffffc42c0b021630216302163021633e1607ecfffffffc7ffffffb7c7ffffff,0x21084a52a2512fe4828421ec4651c7a5fb22c086c188585fc631196c38c625cc63ffffffffffffffe1605816059f0b03f67fffffffffffffffffffb02166439,0x3f1fc7f1fb03f0b3f18fe31cff3f944bf944b2ffe512fe3f8c4a1606410b1810b0bf0b03f64a518ca512fe318fe318c4b18c62c085920e431087f1cc421c8721,0x2e347fffffd1f423fffa11fffd1f47d1f4042c4210840428087390e721c872108421fe73ffffe16059f0b03f67e3f8fff1fc7ec085990e4390e4210843fce7f1,0x16b085d1421df421dd40dc3421cc405c10a1c84586e70d1f439d9420210fff1bfef1fa2f740ffdb8efdfa2f747ffff842c6042c605814058167c2c0fd96f8d1f,0x3fffffffb7ff1fc7ffb5a31fc7f1b47f1ffff1fb90873908757f5939017058197c350fd8e72108fb90e47d0842108421010a1010a10176641ce4390d4210842b,0x3f5757f593bff77fff97ff5ffff6b3a5f77e4eabaaeffddffbbeefffeefcbfffcbf5afffffffeefffeefc7f1fffff8fff1b7edf8fed1fdbf6fffffffff1ffff1,0x2c1b06c1fdbbf08c210843ffffff1f47fefc7d1ffbffb3ff67fecffd96b77e3f8fff1ffff1fc6318c7fffc6cfb3ecffd9ffb3fd1fc6c6318cfffeefca5f77dd5,0xb18c46518c63197fd8f6dd18fa51f47d97ff28963f897a31f7a50f7fd097bdef4a52fffff8fa3e8fa3ed8761fec3fdac3b0c631fc3f0ffe1ffc3d08c36fdac1,0x3e318c630006318c75ffebf184030047f8ffff88c001f7ffe8000916451f472197bd88c68974bf920a3197bdecbbd917bd2f7bd18ffdef4256743d6164388e52,0x631f7bd6743f0f59fffc6318fbf0f7bfff43f183e318103ac7f51f460180631806018e231d7bfad86118c0107c6c1fffffffa31800318c631d46318c0300c63,0x3e318c60b0c631832118c60ffc63083f1fc47d1f62318c7def7bdef7ffef7a31f7bf1fc7ff8ffff8fe318c63e8fbffffff8ffff8f463ef7bdeffff477bfff51f,0x1752c8a01807118c60196bdfd7e5effe518c6007c7f18c631d46588c6328c0018c631d7ffac4b1fc4a30007dfffa000103183e3183a328c60fb063082c118c60,0x10318fa390c6e8a10efa10eea10e421dfefe5dff463ff7bd0b9880a10e739037387f4206818c631b90818d0e1a0687210efcbfffcba31f50e0a3e80bbbfff56b,0x2c308c60083e360fe8bfee8ff7fd18c0018ec318c60183e318c6318c7fa8c63f8c6318c0018c631fc6100c011a2f747ff7ffeff180601f6ffb80007210e1b908,0x6318c7d1f517ba3ffbfff7ef47f1dfb7edffff8c638d7b7fd7b74210ca86e1ab2fffd6a31d8751f6e1af6ffa86e3e8fe31806088d17ba06300c031a06300c03,0x10efcbfffc86000fbfff4000206e88c6ef8c6e18c1f60c617582318dc318dc318dc118ddf185c8bdd0818c634207d1f517ba3bdef7bd18fbda8d03aa07fffc7f,0x2c81a10e42108421087210e8963f8950e0a3e80bbf5affffffca52b908720631806e00c034391f43bfdfc8631801f1fc6e70c63fb86e1fc6318c6000c6318dc8,0x3fff8648bdd1f97fff97effbfeffbffff439054450843a282b9087163528ddd40d08739087163f285df431164050877ff5fffee72108fb90e2c5084146efa108,0x65b0e2889437897f709631921084223244503977e3ff648bdd12ffe41933e1fb248bdd12ffe5fffffffda4347fe347e5f9490844908fffe8923e8fa3e8ffe41,0x101722288c90545ee82c62545ee82c625fffffffe488a11f945058c6282a2288a2288a2f7444b7fc4bfbfeffbfee5297f192105ec4651c7a5644250c585fc631,0x1c843abfac9c843bfffcbffaffff739087391f4210842108421087210efcbfffcbf5affffffd6b5a10efa11d40dc3421cc405c1421c84586e70d1f439c1421df,0x3ff1ff5f1e8000007f1fc00f8000f8000f8000f80000000000000f8000f80600001ff800f0001f0001f0001f00000000000000c0001f0000c00000022284210e,0x2308400fd82180000f8000f8000f8000000000000008420003e1f87e1f841f07c230fc200803f080010fc010ff5fd000007c000001a07ffffffffd7fffd03e0,0xe700000028e70740002fff580002fc21f88631645f02400483e2f8040500ff07c023fffff80000000007ec3ffec3f80000001f0801f0801f0801f0800008000,0x3e0f8c00ffc06210cd07da02100a0401700000017ff2817f087e218c5917c0900120f8be01014023c0f00880000a0003e0f80a028000003e0f8c00ffc0f07c05,0xa5283e0f87e1fffe310c402a73f100a9cfc4559565294a5f97e5f97e8297ff2e30501c5f3940511884334e76fc842fce72dca5280005800058160f83e000000,0x1f07c0000016fdadfb7edfb7ff6ffc63f83ff07fffffc1f07fff07c1fffffffffffffffffdadf1fc7f1fc7f180031fc7ff83e0f83e000000f83e0fffe52acab,0x3fff94a52ffff003ffffca5f97e5294711fca52946000ca5894652947f1fca0280a028000000a5000a5000a0283a52fffff83e0f83e0f8ec3b0ec3b0c001fc1f,0x1f07c1f2ffff280000000318c630000000c0518ca00000318c60000000000000000000000000000003000a52941f07c00294a002ca52fca528000f94bf,0xa300063f8fff07c05014000001f07c1dffd7ffffff5fc00014a5ffffffffffffc6318fff003ffffc00003e000160f97e507c000000000000000a007ffffd81f,0x300160003e0000a000000ffc00002df00000f8c00002c300000f8000003e000000f97e507c1f28000014bffffe5ffcbff801ff8fe3f97e3,0x17f1a068180035fd0b1ad7f1a068f817f58160000005fc005ac1f5816042d65294a00000500000003ffffca52fca50000007c1f00c63194a52800000c6318000,0xb18c6358c631800000c6318000000000000000000000000000000c00fad7f07d6b58000f83e007cab5ffeb2ffeb5fd6bffffffffff003ffffd7ffafeb5ffeb,0x7c1f000000140bffd600000000160000000581f0000007c1f07d7fffd7ffffe00000000c0000003]) (hintWords 512 56 [0x170505a14170b62d210a07e401f8fc7a3b1c8d8a45a29168a45b1a16c645b188b8b0282c0a050582e0a0b8282c0a0b05b168a850301f0e8783a1d0e0703418,0x970502e170a4b43e2d23cb03e170f8503e1e0a0505a1f0a0b48a1822850282d0a0b434180c060281895caa5328938b64c2d928b6482d91c885c14170505c14,0x16cfa7a140a4f02e149d8505a2a14c5a74529cce02e2c168b26f361605c2814174d42814170b058181615caf34999524315994c4a829168b4a429980b45b2f,0x1188cba282e8a0ba282ed14ba282ed1051412f4ecbc5e9acccbc292f148bc5e2f178bc5e119a8bc5e35174ba58118a0ba172f9782e5e16d0e8541a005e7e17,0xa58b45e2fa38be882f178be853d14cda5c2f0f91435228b85a954932988c46431520c462a39928c623198c9a630b98cc6633198cc4620b98c4623148ac522b,0x2155292290bd4c8b26148ec774b1a9ecf51a3dd482f513d954aa233c85c587a0d1e434798c9e6a02aa78aa9145a1cf8553797cb0301a91c629c29a68a6982d,0xbd669f4dac08c46171605c582c164d0525b414c1021f8e0743a2a14d5c2e3d268f6363dab0f4fe7f3f9fc8643a60fc527e269f8fd27149f85217aa9f85242,0xb3d7c296643d950f64b1950a9622a584a8542a152c15f42d7aba54148a45a2d1694ab829a8538462c1f1347c3e8f0f8ee773b9dc2f5b1f0a8534a8ea11095a,0xba8b2e973165cae22cb80a45a29168a4582c16dbc5a2cb70b05b6db60505814165ac282c0bda8282c0a0b0282c170b2d3680a0b02814170b0282c16050582d,0x14e2b13880a59f0f86168a45a29150a70a14b3e10a539c1e0b0380bf8b6fc2dbe8b6f82dbdde8282e0a0baf214175e02814170505a14170b6cf600a0b2ef76,0x2fce4bc2dd067f3d9dce05f379abae67302dcb8b72c2dcae5028149e64c28140a05325910a64028140a0505a14148b4522dc7e382814c6850282d0a633162d,0xcf18f2591c698ef36bb118ca44d2698c2e639e6a751a714e9853a5148a4a45229690a5a329674bd902f614bd69b4584bc292f148bc5ed117f425f2f97ca417,0x14edf6db5da148a45229148a45229148a5ad2968ca45229148a852cfe531c29bd5b2c75c294b85fb3d96c761af269349a5226eb89a4dd694b43acd5937544d,0x2a0b0522c160b0a82c160b05a2cdf8b0f4523d1e8587a160a4f396df0a4596e161e8f5bdda6f0742d168b7762add0ab5da4d06571e2abddb65e522a6e453b8,0x14df853643d7109a4d26edb4a2d648b45a2d26934f47a3d1eb6ac43de5ede7a3d70ca5c2e0f00582c160b0a854d7950522c2a0b05ac616b185a2c168b10a2d,0x268a50fb2e5dc394871ea1c9a4d1e9e89a4ddbafb6229149fafe29269345252e4e98a8542a0b45a2d168b50a2d2a7238e54168a4a47a3d1e8f5c6d80a78a29,0x670a4b7b3b921c525b670739fce160b0582c160b0582cdd208b682dc16c382ce68734e2c0e0a438822df30597516618597116594525b41072608126948544d,0x24948923229148925219148a4cf248bc922f2a0c85e2f178bc5e85970bc3e2f178bc584d16137764d26ee577a8c38b2e62cb30f9764d268f839a1e80a99c5b,0x16a150a2d2a3484623190c99885428b45a85428b4a8d111b40643211a1446141193c6fd21b93c9e371b930984c264bc984c2613d9e3767b3d9ecf67b3c93d1,0xebb43ac85eaa17a885e9a14a45242948a485291490a52292150a5229148a454428bc5e2f17a145e52970bc4685190cba5d111b3502814127660810f8743a2d,0x66215b2cc679490ad911b64468566f6d0acd42a159a8542a17a68542a150acf66a150bda6bf65ae8542a150a4c26130992f67b3d9ecf29214a8cf67b3fb0d0,0x42b3fba170a08c468542a150a854288c468542a150a542a08d0a8568b450a85169510a8511b410a2342a159e2367a150a232a0b10a234288c2823ee3304685,0x4eb3ca4856ca15b2d96ca15b2856c361b08566b61b1df6c215b0d86b215accd42b590bd542a150ad842b3db0d86c361b0d86c361b0cc42b6598d9ea313bc52,0x215a09d])) n60_cfg n60_l7 n60_len7 rfl (by decide +kernel)
def n60_d8_1 := [[H,BM,EE,EL,FJ,FX,HH],[AN,BM,EE,EL,FJ,FX,HH],[BM,EE,EL,FJ,FV,FX,HH],[BM,EE,EL,FJ,FX,HH,IG],[J,BM,EE,EL,FJ,FX,HH],[AA,BM,EE,EL,FJ,FX,HH],[CZ,EE,EL,EY,FJ,FX,HH],[G,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HH,HN],[CZ,EE,EL,ET,FJ,FX,HH],[CZ,EE,EL,FJ,FX,GM,HH],[CZ,EE,EL,FJ,FX,HH,HX],[BW,CZ,EE,EL,FJ,FX,HH],[CV,EE,EL,FJ,FX,GQ,HH],[CV,CZ,EE,EL,FJ,FX,HH,IG],[AA,CV,CZ,EE,EL,FJ,FX,HH],[CZ,DP,EE,EL,FJ,FX,HH],[F,CZ,EE,EL,FJ,FR,FX,HH],[AW,CZ,EE,FJ,FX,HH],[CZ,EE,EL,FJ,FQ,FX,HH],[I,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EN,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HH,HK],[CZ,EE,EL,FJ,FN,FX,HH],[CP,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,GC,HH],[CZ,EE,EL,FJ,FX,HH,HP],[CZ,DE,EE,EL,FJ,FX,HH],[R,BR,EE,EL,FJ,FX,HH],[U,BR,CZ,EE,EL,FJ,FX,HH],[F,BR,CZ,EE,EL,FJ,FX,HH],[BR,CZ,EE,EL,FJ,FX,HH,IG],[CZ,EE,EL,FJ,FX,HH,HY],[BV,CZ,EE,EL,FJ,FX,HH],[CZ,DL,EE,EL,FJ,FX,GQ,HH],[U,CZ,EE,EL,FJ,FX,GQ,HH],[CZ,DS,EE,EL,FJ,FX,HH],[F,CZ,EE,EL,FJ,FX,GQ,HH],[CZ,EE,EK,FJ,FX,GQ,HH],[AV,CZ,EE,FJ,FX,GQ,HH],[H,CZ,EE,EL,FJ,FX,GQ,HH],[CZ,EE,EL,FJ,FX,GQ,HH,IG],[CZ,EE,EL,FJ,FX,GN,HH],[L,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HH,HI],[CZ,EE,EL,FJ,FX,GD,HH],[R,CZ,EE,EK,FJ,FX,HH],[R,AV,CZ,EE,FJ,FX,HH],[R,CZ,EE,EL,FJ,FX,HH,IG],[R,AA,CZ,EE,EL,FJ,FX,HH],[CL,CZ,EE,EL,FJ,FX,HH],[CL,CZ,EL,FJ,FX,HH],[CZ,EE,ES,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HH,HQ],[CZ,DA,EE,EL,FJ,FX,HH],[F,BS,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,GP,HH],[CY,EE,EL,FJ,FX,HH,HZ],[CY,CZ,EE,EK,FJ,FX,HH],[AV,CY,CZ,EE,FJ,FX,HH],[CZ,DL,EE,EL,FJ,FX,HH,HZ],[U,CZ,EE,EL,FJ,FX,HH,HZ],[CZ,DZ,EE,EL,FJ,FX,HH],[CZ,DZ,EL,FJ,FX,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l8_1 : LevelN true n60_T 8 n60_d8_1 :=
  levelStep_fast (nl := 291) (nx := n60_x7) (hintZip n60_h 6324 (hintWords 32 102 [0x17ffad600000b583e0fafff5fffffffe007feb40d63f8fe300063f8feb02c1f07c000001f07c1dffc00017fffffe5fad6bffffffffffffc6318fff003ffffc00,0x17f5fd7ffffff0000007c1f07c6b5afe318c600000318c7f003e000000000000000300160f9400ffc00f8000ffc0007edf0001ff8c0007ec30001f0001f0001f,0x1ff94052ffeb5fca5294bff97e5b17e52ffffffffffa16b5fca5294bf414652fd0842108423e52fca5294bf014a507ca5294a5295052fd6bfac000001f00000,0x17ffacbff97fffffffffd7ffacbff97fffffff1a3ff1a3ff5a10b2fd0547d1f47d1fffc05ffc0559565294a5f97e5f97e5fffe5f94ab29565f94a5fad7f294a5,0x3fffffff5c5088aca52951144511444a5294a5294a5294a5296252fca5294bf280a0294bf294bf294b1294a3294a0294a5280a52956b5ad652aca507fff07fff,0x3ffffffffad7f2a1054210842108f957f294a5595655956542d652ffeb5fd60f816bffd6bffd6bfa16bf8d6bf80abfad60faca5294a55ffeb294a55ffeb294a5,0xc6098c1804b00802f818d0304c6318c6315082a000418c830cc632021418c6018c00802008026304c0318c10842b004080aca55acbffad7f2ffe5fad7f2ffe5,0x21800040102d081a0210210842b0040c084242b5845b4a4590040118432c24086045ac645ad843040400024318c6318c603c05318c5318d8318cf318c0318c6,0x2426e0387c832420b2116db59bf213f008606584802042b090810b42b6ac84084210d9615e42d211a421084f91a1090245b6016c0242320b2116db59bf213f0,0x1084210831906198c640428304c63196158561584c609806318210856b0ad01084906949f215ad211a0228802408421084f91a10c08121961090245b7f0805b0,0xa00000c39d8008020004e03842009ce108020084e70800106426318c6318cf7bde6318a631b06319e631806318c6304c60c030806017c0c681826318c631908,0x408401210216840d010810842100020c84c7f8007300e5394213800000000380e0000073800761d81380e13b0e139c27380e03801ffffe3000e03fc1f29fe7,0xc630cc6304c6300c630424fb404010ad6908d310040100420084010802342101024600212048b6b02d004840006001004f817f213eb6ffed010806042c30024,0x3e1318c6300c631800000c6304c60c03000401000c8318c6421080000040428304c63180100401004210840008101318c5318d8318c0318c0318d0318c1318c8,0xbf39eff422e42000002cbf284210000000000000000002c0ac200802c09401004005ffeb00000f83e5fffe5000006042c004010000000405080000842100020,0xe7694bf39fff423eb794b75bc005b02158963108001044d300e0034c2394ab5acab282e05058167fe310c4010057f94842fee0c0027100e00e046210cd39da5,0x60100021886232fe218cc2297e218ca218c220006218c2208d82000491244912443489231244917c601080218860104401646112cab2bdff595eb2afe66b4cd,0x12d21042b26094fd3f210894a52248929488824a4892a7e942520488094fd2222489fa4294a5294a565f940302c030157dfacbdf9463000635ac43588bf10c62,0x8021805014c609004318042000b02d605810b597e503c0b028055d86b2d86518003004010040100401b0020b0561804a1d854a08141d84610842127d244913f,0x815b08b58c8b5fc865808000486210c6310a431b04318c42008423c85311e4010c4310862c20531a04090c6840847c0c4218a8194c6410643186420c681a0c6,0x108421b0020c85a4234042008423c8d5908b6ffed7bc847bd6422dbf1b46420c7f1fc002008b6940d0108002c0b58160fac00215bf22da5218812008f22d61,0x1ef5908b6fc6d190831842c300240102100484085a10340420421087e00832187ff003c100280a0c0300b02c50401530761c0761d86000c610b0010040100401,0xc321063085060908630020098c12008630084084210ac0102021091ed293e42b5a42340479004310042008423c8d08584091ef0908b6b02d784847bc63f9064,0xa25280200022628220fd82000411006200b21f88c4218c621486360863188401084791e623c8021886210c18060634081218d00908f8188430d03418c820c86,0xe72940507cab2fca050160500ab57d6557caaf800a52d621ac45f8be31286202843f8be312449127e2fa449188691244917fe010802f88cbf8bff308a5f8bff,0xa5f9cc5394e5000e050160004e0394a051ce529d47584ec384e5394e7f9cea380ea52fff594bf38ce5294e72fc0057ce7500a028001380e12800701ca000000,0xc4090045908a211642288d0ad840916b5ac9f22daafb55f2114a5afe41916b5fc845adbffb5442295ffa8000900432c002008b6940d0108002c0b58160facc7,0xc8318c62a1054000842108318c5318d8318cf318c0318d0318c1318c8318c3318c631806300a028000001605ac0b02166304c0318c00116d293e42b56d27c8d,0x200fd8bffd65294bf003ec0858501405280a50042128420f9405280a128400014010002108425284b9094a5318d8318cf318c603c05318d0318b081610001f0,0x122ffca94a7e92a46248929fa5284fd2549d2217d274fc494c5291252b4fd254a9204fd214a52902529ca5204a7e91452902445294a0f8160280a160561284bf,0x3e7280a9c18a4f90a669cedb97e7397e541484fffffffd694a7e9209224a5064a7e44a5a9fa442fa609125224a5692a7e952409fa4294a5294a4094fd2242520,0x3e1213ec1e3e4193185908b6e30d8909f6042c314240102128484085a12b4a420421087e50972129565594a507c0a0fc3fffc691a521484a5214852ff18280e9,0x210856509501319a5699b8699af698c0698d0698c1698c8698c3698c1698c0698c1090cd013042b5a5210ad0114401304210842608d08584093180908b6e02d,0x120488094a92229529f9d29027e93a5294a522889204a4094a53f4a5a56b4cd335a66bded335a66c02d806017c0cd699a843508421010a0c16b4c6684ad284a1,0xe7fc529127e911d294fd294a447127e94fd295a6298a5204880948522f9d3f4812749d294c529481294a7e9408404a41f4a540024491253ffa52902569fa469,0x3ff17c4017c5f1197f17fe6117e508b39ffca257c020014267c220fd8200049124514893117d224fc491245ff804200be28804110059f8449fa50210d29f9d29,0x129fc129fffeb4a529124494a52913449fa52b4a129024404a7e9114a94fce94fd204fd274a5294a52b2fca0f8160f80abffd65ffcbff801ffad62fac5f2fc5f,0xd03ffffffff800000180febfffe81f07ffff8c000001f07f5ffff400001ffffe00000000000003e00000000000000000001f027e44a5064ffe217fe4,0x6001c07f83ff3fcff000000040100000004ff084000800100020f87e7f9fe709c0709ce739c1f07cff384e13801f0000f07f5fd018000000f83e00000000140,0x84302e000164010100014000c00fffed6b40d00000f800f03c09201205008539ca05fce7fa7ff48529080ff000f001fe7f8427000000000701c0001ce0fffff,0xc6300a028000001605ac0b02167298e909ce03a70739fe439f0639ce7394e7380e7c10e7f9ca739ce739ce739ff849d2839fe5380e93a70709da739ca5f97e6,0x3e432c0400024318c631b06318c5360c6318c6318cf300c6301e0298c6318d0304c6316102c20003e06418c6318c830cc6315082a00042108418c6018c6304c0,0x1a4f91a421084f91ab2116dffdbff909ffafe422d6dffdbf213fffffe0010045b4a068084001605ac0b07d60010cd0916d29164010045116b0902b6116b1916b,0x1a4291a0214802288421084291a109481230a12116d285bf0909f60ca52149f2afe427d6d295bf213ec085862848020425090810b4256948408421094a12e42b,0x1e6018c6294a5318c631a06098c609425806017c0c8318c631906198c6294a54210840428304c6318c609806318a1284a128421084a5095010848569480219a5,0x3faf801f6318c00401f80000303f0040c080200fc010302fd303fd3c200014ad6801f83406059a6059a607fa1847a6058c098c6318c5318c6298a6318c6318c6,0x21f84210842709ce739d81084e1384e13c0213fc21380275042700427f84271842708421384e1384ffd7f5f07c1ffe81f06b4c6318c6334c63341087fffff5f,0x30739ce7fe047114e011c2711ca7396e5f94e709c4039cc7114c73948739ce5390e739ce5394ed39fe7f83e0f80e7fffffffce7ffc00f84210fc2109c21f8421,0x3ec1000208811100590c44539ce7f9ca7397e5f94e73fce039ce7388ff1044739407118c7395a739ce5394e739ce5394ed398e709c4539cc711ca739ce5380e7,0x3e007feb5fc518ac4589622fc63128a3100800f8a31f8bfff892248931145224892248922fc40288802fc7e232fe28c4c2c9625888718844a880400284c88441,0x20084210d8010582b2e0a0f8160f80abffd65ffcbff801ff8160583e5f80a000000f83ebfc57f2c7f12c400fc7fffc7e007feb2e0a0f8160880abffd658fcbf,0x8b5ac845b7186c484fc7fff800120086580040116d281a0210005816b02c1f5acb8283605836028601587612a8200ab6bb45658c4bb0037b087600802008020,0x10d3186d318c6681a66940d0000002c0b5816042cc60b40d31800219a1260856b4a4215a02288022c8021004213046856c2048b5ac845b7186ffe427feb5fc83,0x1a94fd204fd214a5294a5204a7e9121290244d2b5a6698cd034cd781a66b4cd841b08000f819ad335086a00042108418cd2b4cdc34cd7b4c6034c6834c60b4c6,0xf8c20a741ca87a3e839d86094c0284e03842509ce109425084e70fca12e42d6fdbffb5294a52d124494b5244885f4913ffa5368253f125284a4494b5256a53f,0x1a8211080851f598c6319a6334c4218c631906318c631ca5c1cc631ca7318c6399ef301ea380f8c17e73e0a781cc13b0e13e0e139c273fcef3fd86420c347ce3,0x3f0040c0801cfbdfcfbdfc7bc1c001fc63dfc63dfcffc7c1fdfc63c21311a4235a423484210842108f2342422cc4219b00b601211f05ad6427d685988433508,0x21f8c21f8421f843f08421784210842108421f8421087fc7bf9ce3c1ce3c0f07defe3d8fe33ec633e10879fff3fffffe003fecfb01c785e0000200802008020,0x910129524464912d4fd204fd214a5294a448125294a53f843ff803e0781ffffffffffff001e1f84300842108421087e108421007ff087ff087ef087e0087ff,0x1251a53f3a53fffe294893f489a94a7e94a52240929fa5314a40910129fa446491254fd244fd214a5294a52217d298812907d29500034a449fa449fa52448d29,0x3e2fa0a2fa002003e2fa3e2fa3e232c22ffcc2297e2ffca257c020014267c220fd82000484892812449124491244917fe017c4017fff120c208802cfc22108e9,0x165f941f02c1f0157ffacbff97ff003ff5ffeb2ffe5f801fffffff8160fac05014000001f07fe0f83ff597e507c0b07c055ffeb2ffe5ffc00ffd6bf8be8588a5]) (hintWords 1024 51 [0x1e1360d8360d82749d2148521485214852148521485214851505421485348d2214850b45433085215e033085214cc33c8533ccc21485150cc2148521485050cc,0xd8360d8214d8360d836052214cf360d7358cc358d0374d8360d8360d8360d8360d8360d8360d9360d6214d6335d62f8d8360d8360d8360d036052214d833cd8,0xcf3348508c23214cd2749d08c2333ccd2142333c23214cd2749d08c23764822748275c9d07023070cd08cd007082274143341408c812049d2081c4c081360d8,0x1e37cdf378de378d8360d808ccc360d808cd6768d6330d6760bb360d8360d83601c214d836085360cf360d8360d83609d2749d274d73389d338d02741c21485,0xe207ce108c1e0c84533ccf1141e0b4170f83e1dc77380770741d06881074810681408414084140842115de20501f050141501f0b0140b014050541501f37c1f,0x1f7985411c474c81f33de50b0e30b02c4c5e433ccf33de3150cf33c1405c17150540781f150e31505433c5407c1e050140601837847114473782d07c1e06099,0x1f0782d050230c8320741d4d01f07c1d7909926486218e13841407de5384230c81e1a86a1a9337986a78de70c8e3394e539414398e53941407c1f33c4711c1e,0x2c3a0cf0b02c7b4cf7b0e80b02e38c140b82c0b02c0b01e07c2c0b8140b02c0b02c05c1405c14050147ac6a114e30b0144d42e15dea15c14051e97a03215c18,0xcf33ccf07c4911449058e71243239ce7124e71143239c1a33c497c02f125ec0bc450bc2f0c8e80bc320693607c9926486218e1385f17c014079ef15c320b1ee,0x2d07cea07c477c84707c1f07deb110447a81f11c4707d380781f074450b01a0b1ee084210b4320c82c0b1f20dc3713df10b84f7b42e0dc2e0dc1a4dc4f33ccf,0x3e0b0e50b0450b0370dce5394373ac4c3ac4c0dc37394e5068e5131f313045114453942d394e50bc2f0bc2f0bc2f394e5068e50bc1f0582f7cc1f0501f0502d,0x1e0684711c1f4e81a0681a33c1a33c1833c450681805ccf33df506014068cf33c1a05d391781a068cf33c1833c45069f40501a33ccf33c1a05d391781e33c45,0x380e038130380e0380e0380e0761d8761685a1682f168761685a1682f069f70bc5a169fa7e42d7e1f70502d050863b4e23841f385f47d8ee0c81e0604707c1f,0x1f07c1f38e028060007ccf05c1418d3c050630506a1a9ff7f9fd0513b38cdf0c9fc37dfb050230c8380e0380e0381705c0e05c1305c1e05c0e04c0e01a0e1f8,0x1f07e0c07ccf07ccf82ccf8281f0781f8260881e0607ccf33c1f05dfa33ccf05c634f06307c1f8141f33c1f33e0433e0307c1e07dfd050147ec1f33ccf])) n60_cfg n60_l7 n60_len7 rfl (by decide +kernel)
def n60_d8_2 := [[CZ,EE,EK,FJ,FX,HH,HZ],[AV,CZ,EE,FJ,FX,HH,HZ],[Z,CZ,EE,EL,FJ,FX,HH,HZ],[AD,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,FY,HH],[D,BT,EE,EL,FJ,FX,HH],[D,CZ,EE,EK,FJ,FX,HH],[D,AV,CZ,EE,FJ,FX,HH],[D,CZ,EE,EL,FJ,FX,HF,HH],[D,AK,CZ,EE,EL,FJ,FX,HH],[CI,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,GE,HH],[BT,CZ,DL,EE,EL,FJ,FX,HH],[U,BT,CZ,EE,EL,FJ,FX,HH],[BT,CZ,EE,EK,FJ,FX,HH],[AV,BT,CZ,EE,FJ,FX,HH],[Z,BT,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,GU,HH],[CZ,EE,EL,FJ,FX,HH,IA],[BK,CZ,EE,EL,FJ,FX,HH],[U,CZ,DL,EL,FJ,FX,HH],[CZ,DL,EE,EL,FJ,FX,HH,IG],[AA,CZ,DL,EE,EL,FJ,FX,HH],[CZ,EE,EO,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HH,HL],[CZ,EE,EL,FJ,FM,FX,HH],[CZ,EE,EL,FJ,FX,HH,IB],[BJ,CZ,EE,EL,FJ,FX,HH],[S,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HH,HJ],[A,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,GB,HH],[U,CZ,EE,EK,FJ,FX,HH],[U,AV,CZ,EE,FJ,FX,HH],[U,CZ,EE,EL,FH,FJ,FX,HH],[H,U,CZ,EE,EL,FJ,FX,HH],[U,CZ,EE,EL,FJ,FX,HH,IG],[U,AA,CZ,EE,EL,FJ,FX,HH],[F,CZ,DU,EL,FJ,FX,HH],[CZ,DU,EE,FC,FJ,FX,HH],[CZ,EE,FC,FJ,FX,HH],[BE,CZ,DU,EE,FJ,FX,HH],[CZ,EE,EL,FJ,FX,GV,HH],[CZ,DU,EE,EK,FJ,FX,HH],[AV,CZ,DU,EE,FJ,FX,HH],[Z,CZ,DU,EE,EL,FJ,FX,HH],[CZ,DU,EE,EL,FJ,FX,IF],[AN,CZ,DU,EE,EL,FJ,FX],[CZ,DU,EE,EL,FJ,FV,FX],[J,CZ,DU,EE,EL,FJ,FX],[CZ,EE,EL,FJ,FX,FZ,HH],[F,CZ,EE,EK,FJ,FX,HH],[F,AV,CZ,EE,FJ,FX,HH],[F,CZ,EE,EL,FD,FJ,FX,HH],[F,CZ,EE,EL,FJ,FX,HF,HH],[F,Z,CZ,EE,EL,FJ,FX,HH],[F,AK,CZ,EE,EL,FJ,FX,HH],[F,CZ,EE,EL,FJ,FX,IF],[F,AN,CZ,EE,EL,FJ,FX],[F,CZ,EE,EL,FJ,FV,FX],[F,J,CZ,EE,EL,FJ,FX],[CZ,EE,EK,FD,FX,HH],[AK,CZ,EE,EK,FX,HH],[CZ,EE,EK,FH,FX,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l8_2 : LevelN true n60_T 8 n60_d8_2 :=
  levelStep_fast (nl := 291) (nx := n60_x7) (hintZip n60_h 6165 (hintWords 32 102 [0x20080228002008427c802009a07c002008c07fe4f93ffd7fffd03e0f806001004f83e0f909fd7ffa01080fffff000000008f00000000042000000000003e0,0x802108421004058030008027c1f07c84ffffff808400000000248042008020210200041f0fc01200810fc840fc3f083e0f87e1084210309f0008027c1f2135f,0x3e70b4c70342707ce0397e00000a001a4234e03a800f806007c1f000007801ff83e049c090280731086211adf843f4a1090a5210849f0008027c1f213e020080,0x272b7e7681ad5b4e769da759ce73fce03ffeb6b56d39dbf003ff39fe06b4a069c0768000000e72940507ca6684e5698e001cad01c0d51ca709c2761cad19cad,0x1ab3b4213adad581ab380ea6b4e769da7584eb384ec39ce73fcec3fd8b6b5636aceb3fdbf69fe76fffffb0e7615ad081a6380e16b427385a50942139c2b284b9,0x8f785a4234842108f234c4219b00b601211f0310866a10d4108840428318cdf9be6f93e6f9be837cc6f98046fdbf27c9f0fc3f5afeb47fe65fcc75b407334eb,0x3e4f93e4ffd9f2309f6318c630210fc84fffffffc84fb18c63c00011e1004010108100401f80206040027fec27fec2295f2009f07c8c233ec233ec27fe320fec,0x9f27fe427ffffffe427e010848108421084840fc2108421210210842c08421084210840127c2127c21228812008127c2120c21204210842408424f909ff9084,0x8451364f9064010042048259081208842109f21084690240908c233ff2110220880210022081f21164204e201c81208a73908421147393e419004f909f21084,0xc810d06114bf12105121001000a121011050c118c208808100590a04d2108df909f27c802101f21084690846308408484f8884fa0820888458082211a469084,0x9c0709400380e50000001ce5280a0f94c5418c80181f014c8418bf817f0003ff31848308bf1210240802409024a04848922489224892248be80084012046,0x1224a44a124c948d2930929498e52e0e6318e5398c631ccf0180051c0729407394f03982761c2729ce739fe701fff32106297e719ca529ce54001f41cff31406,0x4549d3f48d3f49d3f125314a449499284953f4813f485294a52949929fa4514a4c91000942520499284953f4813f485294a049125294a5221453f481204a93f,0x3fa0401cfff9afff400001ffffef0000007000000000000000000003e07839f0039f00380003800038c0039f0039f0038300380003ff2a5294250248929fa522,0x20007e008020080200041f0843ff801ff801f0001f0001ff801f1801f0001f0c3ff0c02080201f84210841f086000ff9a7f39c0039c00000d01fc7fdfcfebff,0x63f9cea18c6318c00014007800007de029ce00000051ce0f8060000cf79800017e10fd2842429484c902807f83e649fff87fe007c00003fffffffffc0000201,0x6339867fc7e788d4718c6300c6701c6318ce718cea3a82719c2761d473a8e719c6718c6318ca301c6718c6339c6318c6319ce3fffff00c2701c23ffcff3fc63,0x1a620c8020c841908321064684632048c1a9045110d57da3190831986020c8318c6420c6d18da32106318c6018480204682110dbfda32106affee318c63198ff,0x6318c66198c630c6318c6318c63198c632d6b5ad6b5ad6b5ad6b58d66318a631b06318663180631a0631826318663186631826318063187f27da520c856b484,0x63ffc62188a31886328bff18c431244912449124491244910be217c511444318fff0081118be2f88a200be38884210846318c6198c630c63198c6818d084203,0x6369847125228fd08445110280afabeaffc6218bff410881e07f388671e30231086c37e7f9fed423e73fc8448922ffcb72dff1fc47f1fc7f1ffffffffffffff,0x3b50401528761c0761d86000c610ec01004010040100421086c0082c1445087bfe843d08335a669ced423e73fd0f420bf2fd08fa1e002148fa0431894269867,0x8423c8d0bd84091ef410886ffed7bc847bcc3f90647bc7f211e86fc6d190831fc7f000240102f010886dc0d0108007c17f8060fde1ffc00f0400a028300c03b,0xd08420634081218d08108f81904218c340d0632083218c32106340d06210c05816630480218c0210005816b02c08580047b4a4f90ad6908d011e4010c401080,0x1b8c37ff213ff323e41931847c84c21b84350427d1f47c05090040e0a4221a52b4a425cbf2dfe5417f73108631885218d8218c621004211e47988f2008621884,0xab2acab2ad655950b319a5699b8699af698c0698d0698c1698c8698c3698c1698c0698c5290cd293042b5a5210ad0114401304210842608d0e1840931841088,0x16217d0b118c6c18ea798c617c063184a818e616c26398483082230802309a56b4cd335a66bded335a66c20d842107c0c86b4c66a10d4210842108335a6694ad,0x10d4109147d1105c2401037410886de2df9097ffff78c5088dcf831cc6318c679cef398e639ce781e077c0c23090238902409023892248922489224892248962,0x8841d4400804f89870882760b18104401004117fe48b4a4190cd8b491234045100451084210912343f6102467d04221b1fb7ff213ff320a41923147c848a1b1,0x106318c6304c0318cb5ad6b5ad6b5ad6b5ad6bfa16b3c4878b484210873b4e43a0e739fe721fff40882688e240882408e248922489224892248922f8842f8a3f,0x6afb3fffffecfffff67c1f07d9f318c631b06318c5360c6318c6318cf300c633def798c6318d0304c6342108421083e06418c6318c830cc6321084210842108,0xf6384fffffff1fc7fffc7f1ffffffffffffffffff6b7c7f1ffe318c7fffc631fc63f8fffffffffffff18ffffffffffc63fffff7ffffffdff18c6a57fe01fc1f,0xff3fc7f1fc673fc761dac318cffffc631fc7ffffff39fff18ff6b5863fdbf6b1ec739ce7fdbff38cf63d8f0ffcfffc0e319d5f01c0351edff87e0383e1384f6,0xa739508f9cff10c6212522789eaf91f17fc441a10318ca7397e8ffffff9fe742063c23e310c491244847d1f3108618d44228c647c82892263095082918f801f,0x307188f8388e839fff48922ffffffe0e7f9c4339cc7160c73c48739cff390e739ced3fce53a06347fed18dbffffffffcc42186352be4793ea5420a6b6e005c63,0x4b120e739fe741ce8fa11f47ca739fe719ce739fe239e2338849488c639e2d39ce7f9de739ce769fe729cc73fce289ce6388e539ce741c673e0f839ce739cff,0x5f42c461044b1184dc10866988479084791a6210cd841b08108f818c6688c230882318463092248922489224892248842108c82344d1104412048128c812c42,0x365857609b06318c6319e633def798c6342108421083e0631846419024090240902408c6360c6160c613cc613cc612a06320c24892248922489224892258962,0x1625885f42c4612c4b11846318d0842108420f8090816cd03092911b1836ccfdbccfdbf06804c1d870a0bc2ad9908322c8c21e8da021d982b32c2b0ac2b08421,0xff32d6602c2701c385aceb3e16f5fd673ffebfa17ffffe6c18c6318c6798cf7bde6318464190240902408c6360c6160c613cc613cc6120c2489224892248922,0x3ff1ffffffc1c67c1f7f0c72e3183d8d8318f8c1cd8318c733de603d4701f187bcef3e0f03982761c27c1ce739fe779fff321062a3e719f1847ce7c610f47d07,0x1fcff07c78c7ce3c6f1fdefe3fefe7fffffff08407c7fde318fe3f8c6318fe3f8c7cfbdfcfbdfc7bc1c00dfc531ef7f3ff7bdfcfbffcfff9ffffff1fdfffffff,0x3f0fc0631d87f18c6318fff843ff843ef803e01c3f687fffffffffffe3fbedfb0fffb7ec0f87e0f87f0fc210fc21083e1080c7087d500c3f08403f87ff0e7def,0x3e332fe6c3c6378c787bc6f78c6329ce57800f529e7d9deffbffffffe0f81e633dff7fcc31bf1f843e218c4613d4f3fdff308e24a45ffc210f8ff018fe378de3,0xc6318c630c7ffe06631be3f8c63ffc6387e1818fff18c63f8fe318c631ffe318c631bc6f33cc319be333e0f36f6f8186f1fffffffffc7fffffe1ff8fe31ffe3,0x21080c63fffe380c6318c7ff8c6318cc631866318c6318c631b70318c331bebfaffffffebfad7f5afff1ad66318d8318c630cc6318c6318c631866318c631946,0xc6fc21f318c631a10841f0fa11f318c630cc64210842108318c6c18c6318c6b18c6318c6318c6318c831bffffcc631bebfafebfad7f5afff42d66318df1fc70,0x310ffe0f87fffc23e87a2288223fc1b1833ccf36206c40d1c23fffffefffff0ffe3f8a3ff8fe265fcc631b03f8dffc7e1fc0fe347f18c7ffffe0c6fbdff318c3,0xe86b5006a0e03a9ad39da769d013a0e13b0e739cff3fcfffa1ad415a638ce86b5073a1a84210839d086b500684e0385bf69fe76ffffffce7fa1084211fc3fff,0x6323fe3f8fe321063f8fff213fffffff213ffffffff8c7ff8c64fffe4fffe452be4013e0f914467fe4ffd847bfecf8080fb0863d90868ce6434e88b5074351f,0x2c31dad6f92c4fda1687ffff8c70b42d018c9fffc9fffc8a200802289087c3f0101f0903fb12df093ff213ffffc6420c9f27c9f27ffff93e4fffffffff6ffde3,0x9f6ffffffdbf835a36b5a21892248a316b5ad6b54d034ad6fda2435a56894dfb5edfb40dffc84ffc6420c8427c9f80c63243e3b0ec32107f213fffffff213f6,0x48fa3e7113e421104211e4f90842108d25890213e4fffe42106420c441244910c642208401c40393e4114e721084228e720c9f2008d68da46b4886b49f235a4,0x13f490442348d210842289b20c9f20080213e4120840105188c6d211bffbc637ffe837c9f27cc4235bf843e218c424a443194e72a800528e753dff003e83a3ff,0x3edf909fffff71fc7f18d434108320c8d234834108320c88d936820de3413e423484690846fc84f93e41908319064210642348427fe425a0427c442206417c44,0x6418c831906320c6418c9f27c882208321083222044208631904f906823464245a31908323463210636ffed18c8418c631906418da31b46420c6318fe427db7,0x1084210dffdadffdbf7ffff87fe8fa3e84362d435a84350d4350d434c6321bf690641c3f0c0c63213e3f8c6318c6420c6318ffffe3e427ff0ffc7f1fc6388c83,0x3f1ba10d20c83213e4f923119071413e4f910d892286908421104413184209f20c9125a28212286b62f68da81a1ad8c1ad421086fe0f87fed421a36a0686a108,0x15afab4afa94afab4a52b4ad294ad7ffffebffd694ad294a56bfafeb5ad6b5ad695a57f5fd7fe4891ad8fdbff909ffb6286a0848a3e88b7ff6fc84bffffbc7e8,0x3eae7ffcfffffe7ffcfabeafffffffdfafebef57feffe95ffe87f1bf5f1e87f1a81f03c1a0681f02be0183fffbc0ff814ad7ffff8c1f183e007c00febfafff5f,0x1cfff9f573ffe7d5c5714a5715f5295f5714a5739fff3fffff9fff3ea]) (hintWords 1024 51 [0x4508c320ca0e0684f0de0b8104f13c377fc460dd3e33c4f0dccf33ccf33e0d068490584907c1f1241f1241f0c81f07ccf14a0a80c49125fe0bc3207c1f0c93d,0x4905849124490bc49124ef3bcef3bcef3bcef3bcef3bcef3bcef3bcef3bdf93be1083c14050140b0140b02d07e0e8341f0b1fc0b01f4fce3378161520c8142d,0x3b844351ee12050f637855154793d44f13cde3784f13cf4130f4130de3784c06a101304912449126113782d37849124491242f0bc2f0bcde3782f0684983c49,0x380dc5c0e0383e4f90c8f93e45a16a1a1685a3dc5a0c94206a183e61486e1a5046a1aa133e83238c230ca173ea19860f838e173e140858f7856143de1305ce3,0x1607a1d11de911c4707c1a870230b4230b41a08de808c230b6160c832114230e0370e0380e0381705c0e03786c5c0dc3850c3806838864380e038854380e038,0x5406018068771dc3e1dc1d1dc840741d0741d0681a0788b8708b0741d0701c0681a1a86a1a86a1a86a1a86a1a86a1a86a1a86a1a86a1a86a1786a1a86a1a86a,0x303a4300bda287c1f07c1c0701e0781e0784711c478784707c1f0784779c1f11c47684160604707c1f0781e0684707c470701c07cfc11c1e0785411cfc11c54,0x6a148520681a0c06a1a8541aa1a0bdfe0bc300bc450c06a1a86a0bc521a8520bc5268c525102f0c01f3a41f0c0e90c06a058301a86a14852148301a81a06830,0x6a068611a86a86c4c7fc4c184611a86a691451486a1506187e1e1846a068611846111430114301146a8806a0c06a0c06a148521a8521486a148301a8520686a,0x1a6a0231a8e31dc23078450b01a08c2369c2c08c1e074231a86a1a86a15054698540ac6a2e06a1a86a0786a1a86a8806a1a86a1a9a50ace3324c9184611a86a,0x5a14876150fd06a2188c5207c5a124491242f12476124491242f124fd14849148496b45251c2f1244988a212e41e38c1c208812041c071ac07146205ab6a845,0x38408380e0380e05c1e03806838888380e0381703813c4f0e04f1304f1e04f13c4f13dae5203813c4f0e0380e0384043813c4f402241d852148763f45214876,0x711c4711c5b11c4711c4711c4713f4711c4711c4711c4711c4711c4711c5031c4711c4711c4711c4fd1c4716c1491c4e1150546bc54194c6400fd3f4fd114fd,0x6e1b8441b86e07c6e1b9b35286e1b86e1b86e1b86e1b86e1b86e1b86e1b86e1b86e1b86e1b86e1b86e1b86e1b86e6c8711c4711c6241c4711c4711c4711c471,0xe107c1f384520bc520bc1a1681f8945a07c5a0585a1681f07c5a1685a1681e8981f8941f7d9ef08ce008ce008c1f1b86e1b86e4090007c6e1b86e1b86e1b86e,0x1f07ce11501a1721f8985c0685c1705c1705c1681f3885a8a45a16a28386273841f1681f1681f07ce107c1f3841f3845a1485207ce11685a3882f7c02f384e1,0xe138454150e107ce1384e1318c6078e13841e07ce107ce1419060787907ce1384e189ce1384e1078e10e85c3b4ed170e13845c1705c3b44c7c44c384e11705c,0x992649926499420992641f26499264e18a41f219072188621886218e12188621886218e111c86218862188621847218862188641a284101f3862b0522a1ec1e,0x16404160581605816058761da2c1d876058761d87689c301d8300c02d1d9d30c1b40b4473b44707c1f11c992649926447264992644711c99264993b4e207c99,0x1d876058181d8761d8761685a16a20168761685a1685a124491242d12476124491244975449168496d82d1d901405014050106a280c0c484501751b552e2d])) n60_cfg n60_l7 n60_len7 rfl (by decide +kernel)
def n60_d8_3 := [[AN,CZ,EE,EK,FX,HH],[CZ,EE,EK,FJ,FX,HH,IG],[AA,CZ,EE,EK,FJ,FX,HH],[AV,CZ,EE,FJ,FX,HH,IG],[AA,AV,CZ,EE,FJ,FX,HH],[CZ,EE,EL,FG,FX,HH],[AM,CZ,EE,EL,FX,HH],[CZ,EE,EL,FJ,FX,GX,HH],[M,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HH,HO],[CZ,EE,EL,EM,FJ,FX,HH],[CZ,EE,EL,FI,FX,HH],[AP,CZ,EE,EL,FX,HH],[AI,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HH,IE],[AQ,CZ,EE,EL,FJ,FX,HH],[CZ,DT,EE,EL,FJ,FX,HH],[AZ,CZ,EE,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HD,HH],[N,CZ,EE,EL,FJ,FX,HH],[DD,EE,EL,FJ,FX,HH],[CW,EE,EL,FJ,FX,HH],[CZ,DO,EE,EL,FJ,FX,HH],[CZ,DO,EL,FJ,FX,HH],[CZ,EE,EP,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HH,HM],[CZ,EE,EL,FJ,FK,FX,HH],[AH,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HE,HH],[CZ,EE,EL,FH,FX,HH,IF],[CZ,EB,EE,EL,FJ,FX,HH],[BB,CZ,EE,FJ,FX,HH],[CZ,DX,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,GA,HH],[CZ,DM,EE,EL,FJ,FX,HH],[CZ,EE,EQ,FJ,FX,HH],[X,CZ,EE,EL,FJ,FX,HH],[CZ,EE,FJ,FX,GY,HH],[CZ,EE,EL,FJ,FV,HH,IG],[CZ,EC,EE,EL,FJ,FX,HH],[AA,CZ,EE,EL,FJ,HH,IG],[CZ,DW,EE,EL,FJ,FX,HH],[CZ,DR,EE,EL,FJ,FX,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l8_3 : LevelN true n60_T 8 n60_d8_3 :=
  levelStep_fast (nl := 291) (nx := n60_x7) (hintZip n60_h 4213 (hintWords 32 102 [0x3ffffc1f6100467de423ffffffe427fffffffffffffe7ffcff15fff3ff57fffe7fe3ff07f1fc7f1ab9f0701f07c1f02be0183ff52b9fff3ffe7fff1f07c0701c,0x1fcfbdfcffc7c1fdfc67c1c07dfcffc8f7bdeff91ff7ffe02288022bea27c8427c9f27c9ffffec27c8cffde4f91ffffffffffff1ffe4193ff7908fffffff909f,0x3fff9fe7f9fe77fdef7bf9ce3dfce3def7fdefe3fefe7fffffff08439fff3fffffeffbffffff9fff3fffffeffbfffffffffffff7bf9f7bd4f7bc1cf81ef7f18f,0x2709e0781c27ffc9081e07f921f8008a380ea21084210e7f8fff38cfffc08487ce7ffc84f83e1380e1fc08487ce7ffc84ffffffffff384ff384f0390e739cff,0x21506df0fec187e103c3ff843ef39dfffffff39fff7fdfffffff39fff7fdfffffffffcf039ce73be1081fe781fe7843ff81df001c1081fff19c7f81c3f01c1f,0x10040108421b0020b060078140d836a0ec20180600800187ff0829505294a5282a86c30d8541529415054a85bf0fdbf65294a56c2152a01f87e1f87e1f843b,0xc681b66098c60c030806017c0c8318c631906198c6421084210840428318c631826018c65856158561084215ac2b4061ffc0300c02a0a8761c0761d8610a801,0x3f6fc84084210dbe1fd821090cd6120d2920401004510d0090218121019070f902101010090c6318c6c18c6314d8318c6318c633cc0318cf7bde6318c6098c6,0x9084084837186fc84fc021800a120081094840b42569484084210d8a12d830693e469084213e4684240920d805b00909b843e42420db59bf213f0086102102d,0x6d319010a0cd699a12b4a1284c60b40d3182108565095010848669498215ad290856808a2009021084213046843020486804240920dc42016c02426e0387c83,0x14a507615403f0fc3f0fc3f084210dbe1fd82d2b5a6699ad335ef698cd2b4cdc34cd7b4c6034c6319a1699b00b601805f031a0d0b4c6335a66a10d421083190d,0x2018054150fe380ec3b0c215002008020084210d8010583003c1b06c1b5076100c03004000c3ff82a0a52a0a5295b0c02a8054ad854a0a82a543ff87edfb294a,0x14a2a9431a94310c4528865128621a84310c491244912449124491245114442fc7e2363e28c4c22962218c025280200d42628220a982294411004010450ffe01,0x3046870c20498c61e4511edc61aaf908a50f1f20c98c3fe4261edc61aa2114affd402848020705f90987b4a569484b97e5bfcb72fef82e0a350f0550cb852b05,0x1084196d698cd295a5595655956b2aca8598cd2b4cdc34cd7b4c6034c6834c60b4c6434c61b4c60b4c6034c62948668098215ad290856988a200982114426084,0x6510c601000310c611046c1000248922489224892248922188421880208802089a56b4cd33dad319af7b4c66c1a66c20d8421087df08190d698cd421a842108,0x1802008020080200d801058300c02a0ec2a5040a0ec23084210be3f78060180601bfff7fffff8c6000c6310c43f886310c020004310c461fc43198451a843,0x1e479884318d020486342108420423e0641086318c820c8630d0340c8418d0341884318c1200863016058084001605ac0b02170ffe007820050143b0e03b0ec3,0x63f8fe0211edb81a021000f82ff00c1fb8004335447b4a431004011e47bc240bd847bc6418fe40bc04000243188631304318c526086318840108623c8021884,0x1e0583e02afff597ff2ffe007febf8d6588ca300063f8fe058160280a000000f83ff00c1ffbda4f91a021004211e46bc847b7ff6bde423de3f908f7b7e368c84,0x49124491245f180431005f1fc5f18041100591844f2e0a0781e0f80a1605e1604bf0803f60fe37962328c0018c21600200802008020084210fc010642b2e0a0,0x3ff7970500c0300c057ffef2ffe518c0018c63f8863788a588863288630080018863f8863f88c3f8863308a58886328863008001886308823608001244912449,0x36a1d8702c465180031843b00401004010040108421b0020b05e5c140f03c1f015fffbcbff97ff003ff1fc6f2c465180031fc7f07c0f014050000007c1ff8060,0x2f610247bde423db8c35ef211ef18fe4191ef1908f6e06d190831fc7f000240102f0108f6940d0108007c17f8060fde05c140f0400a014300c02a09541d802a,0x2431a108109f7c206210cd40da632083218c32106340d06210cd281a630480218c0210005816b02c0858004334a4c10ad694842b40479004310042008423c8d,0x1224892240842408c440864308a8f89082890400804f890808828608c61044010041134a4219a6310a433704334c42008423c8d311e4010c4310866c20d31a04,0x1083a0f84108a41cea3108602c2701c3859cf85908a59ceafad0bffcc42186420c84228983108682a1854084528c6110c21886240c4450862189224892248922,0xc340d0021006210cd581a6210c05816b02c08598e5260e6218e4398c631c842100451c07c108a39f18390e609d8709f0781cf039d4721d4a310861a3e719f18,0x6308823608001244912449124491244910c4310be3f880208802089e6234846b4846fde6218c42188d84204229f081884336106988430c84198843350369884,0x1b0020b060180761d854a08141d84610842147fe800c0300c0347fe8fffff18c0018c7f10c621fc4318860100021886230fe218cc228fe218ca218cc200062,0x1ef308af78bef289ef008033094c7bc22d85ef78bef1244912449124491244917c5f10bfff88020880208a1ffc00f0400a0287f1c0761d86000c010040100401,0x6d79c67fb5a73b5ef7bfe73a9ed6bc0d09c070b5a73b5ef7bfe73abfffffff43de818de31a06f1bd0f7a14a529ef18def1bc4f18862189e310de21886230c02,0x6c118c248922489224892248922f8c02100431004110041118ef680e669ded79daf51ded6bc0d31c077b5af39ded3b4ef09de709d8751cea39de779def7b5af,0x21d98203002008020084210d80105826420c6180c018066420d0fc30318003198c219843f886310c020004310c4632043198451fc43194431804000c4318441,0x49124491244812042fa3e2319021a0c2296221a0a24200202142420220a182318411004010446c60c6780c050306804c1d870a0ec0156d4640cc3b0f0300063,0x3fdab65dbca6420c8087658a0a87a366094c1084250942509436284b6098a8319083162f29908316302fe0f87fe630906114a2414484091f120481244912449,0x1a633484210842108623604240c4219a6318cd840847c104220c4219a63350422108420a422cc4219a6334a422cab2ad655950b3402631706d842533de6dbd41,0x318fffffffd1816102460584090240902408c828b18308a830b182895800818c099808838c0bf81244912449124491244917c5f10bfff880208802088a627f06,0xe72108421ce739c87340e43be0839d06210c82110839d0b39d66210cb2116b39d6b5ad685ab06398cd69c8739ce769da769da746318c2118c2318c6118c2318,0x3fffffff47c51408a5120a28a048f8a28123e2323e28c4c2296221a0c25440204542644220c582294491244912449124491245114442fc7e20082200822c1884,0x1a6137e24204812048120466a043698456fc48694484004042848404414304630922489224892248922489021090200822008224170547fe82c62547fe82c625,0x362d6a1a66b4cdfbda66b4cdfc1bf83e1ff98c2]) (hintWords 1024 51 [0x1f07c1d1d8761d845114760741d0741f07c1d75dd12e4b96e14d1d8764050107d011d901404768a45a890451d8be124451d901759b7530181d8760590105816,0x5a125b95381f059098bc5a168491241f07c1f068161d8761d8761d81d1d87607c7607c7607c1f07c760741f07c760601f0747607e2e1d876114b91d81d0741d,0x1d765d2208826e94f4050107c1f074822090b42d0a1d909114761dd09068761685a16845168761685a168bb1687712449124451247612449125091247776049,0x380e05c17038170781705c0e04f13c3813c7813c4f7684f1704f6ed500e05c13c38062311705c13c4f0681a0681a1e07887e301e0781e01d074781e0781e01d,0x1db6f5bc0b41e07c1f07c1f07c1f07c54150cf33ccf33ccf33ccf0781d0741f2101f2108433ccf33ccf0781a0601a060541505433ccf33ccf33ccf33d0c0e038,0x16058140505715ccf15ccf058cf058578a8cf15ccf33c178c81707c8411c1f0684721047771bf0781a0602c4350e4382c0b10d0681e8b0470781f11c4707c47,0x1e1141e38dc65511238ddf7102d38c1e8b41e11c1d11dde70c6a1a87d1a87d0586a0586a8d87d1aa121f46a8d6348cc6a1f46a1f62b1f46a079dd7095205ce5,0x2302081f20a2e07c1e0701c7341c561148dc181141a069cb55ce1114e37841a0b023780230b0237202d1501e1505471c540b41f07c1f07c1f3f51344cfd44cfd,0x2c0b2318bcbb38c1e07c1f07c1f060ce07cce1141f0781a07c1e73d5a])) n60_cfg n60_l7 n60_len7 rfl (by decide +kernel)
def n60_d8 : List (List Nat) := ((n60_d8_0 ++ n60_d8_1) ++ (n60_d8_2 ++ n60_d8_3))
theorem n60_l8 : LevelN true n60_T 8 n60_d8 := (LevelN_append (LevelN_append n60_l8_0 n60_l8_1) (LevelN_append n60_l8_2 n60_l8_3))
def n60_x8 := toC16 n60_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len8 : 235 = n60_d8.length := by decide +kernel
def n60_d9 := [[CH,CZ,EE,EL,FJ,FX,HH],[CH,EE,EL,FJ,FX,HH],[BM,CZ,EE,EL,FJ,FX,HH],[BM,EE,EL,FJ,FX,HH],[CZ,EE,EL,EZ,FJ,FX,HH],[AT,CZ,EE,EL,FJ,FX,HH],[CV,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FR,FX,HH],[AF,CZ,EE,EL,FJ,FX,HH],[BR,CZ,EE,EL,FJ,FX,HH],[CX,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,GQ,HH],[R,CZ,EE,EL,FJ,FX,HH],[BS,CZ,EE,EL,FJ,FX,HH],[CY,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HH,HZ],[D,CZ,EE,EL,FJ,FX,HH],[BT,CZ,EE,EL,FJ,FX,HH],[AU,CZ,EE,EL,FJ,FX,HH],[CZ,DL,EE,EL,FJ,FX,HH],[AG,CZ,EE,EL,FJ,FX,HH],[CZ,DQ,EE,EL,FJ,FX,HH],[U,CZ,EE,EL,FJ,FX,HH],[CZ,DU,EE,EL,FJ,FX,HH],[F,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EK,FJ,FX,HH],[CZ,EE,EL,FJ,FU,FX,HH],[AV,CZ,EE,EL,FJ,FX,HH],[AV,CZ,EE,FJ,FX,HH],[CZ,EE,EL,FJ,FX,GZ,HH],[AY,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HH,IC],[BA,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FD,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HF,HH],[Z,CZ,EE,EL,FJ,FX,HH],[AK,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FH,FJ,FX,HH],[CZ,EE,EL,FJ,FX,HH,IF],[H,CZ,EE,EL,FJ,FX,HH],[AN,CZ,EE,EL,FJ,FX,HH],[CZ,EE,EL,FJ,FV,FX,HH],[CZ,EE,EL,FJ,FX,HH,IG],[J,CZ,EE,EL,FJ,FX,HH],[AA,CZ,EE,EL,FJ,FX,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l9 : LevelN true n60_T 9 n60_d9 :=
  levelStep_fast (nl := 235) (nx := n60_x8) (hintZip n60_h 4762 (hintWords 32 102 [0x2dfb7ff6ffff6ffff6fb02167f390ff390ff390ff390ff390ff390fc390d8390fff9ce436ce7f9c87f9c87ffce721fff39c8559c87f950541d8761507f9ce721,0x140ce736b03ffffffffffffffedfb7edfb7ff6fdbfffdbf6ffedfffedfb7edfb5ad6fe7f9fff3ffe7f9fe7f9b67ffffffffffffffffff85816058167c2c0fd9f,0xabffd65ffcbff801ffaff6597f62d800fdbffb7c1f5fc1f5fc1f2fc1f2fc1f07c1f07c16fd81ffdb39b03ffce7ebf83ebf83e5f83e5f8140f83e05015fd837f,0x2c0040100401004015282a0ec2ac86c0082c1fffffffffffffffb7edfb7edffdbf6ffedfb7edfb7edfb7ed6b5bffffffffffffffff6b7ffffacbf283e0583e0,0x3fdec2a56c3bda83bd86dbd86dbd854a0acbf28140581402ec3f5ec3f5ec3f2ec3f2a83b06c2a00601585812ec200ed9bd8576b2cb6b154002accd8761b3181,0x14a0282a0a82a0fc0a0d80a0e54187ff082b70dab6a0c0300fd9b0b3616076c85ad0b5ad656f6a6042c807e1f87e1f87e15643b0a836f87f90fe1b0fe1b0ff7b,0x140c8159003e0ffc0307f3ffffe05014050141605816058a0802a67fffffffffa800530216002008321f802a0282ac8021087e008321f8141f8141f8141f8141,0x790d8790a941597e5f83ebf83ebf83e5f83e503c0b02805ce40b57d6557cbffefea06c1ffabfff801f52fe3597e32d87f07c1f18c0018fe350160580a02a940,0x3ea03fff781e078140505817858167c200fd83f8de3f8fe30006308580080200802ac832050421087e008321fbf21fbf21fe721fe721fe41f5643b0ff790a83f,0x3e50280b028055abeb2abe557c005297ffacbff95400295ffa80b02c1f2fc055640a02800f83ff0641fcfd6a07d6a07caa07caa0294057d4057d40fa940b2940,0x3ffc17ff28581c05812fc2c0fd98fc7058c4b1fc7ec08585094392e43fc94a128421087e509721fe321fe321fe4aace43fca82a0ec3b0a83f8e4368e439c8565,0x339283e05fc0a07c0a003e02afff5efea06c0af97ff2ffe007febffd76ffc1607fff2ffff2fc00ffffff81605ffe0f8325fe4bf0001f003e0ffc1907f382e0b8,0x1812fc2c0fd9ffffe5ffcbffffec085850943fc9725c87e50972108421f9425c87e5c87e5c87f92a8b90fcaa0a83b0ec2a0fcb90d8b90e721f83ebf83eb597e5,0x3e58fe258801f8ffff02c0bfe4bf064a000000f83ff0441fcfd7f07d7f06725503e0f8140fabffd83fbffd40ffff1b03f6fc7e0ffc1f2fcbffffe5ffca160581,0x3087a3e8085993643fcad615856158421087eb0af21fe4dfc64dfc64ca7e4df7a8ca0ecdb0a8df464d6464d9c8565c141f02c1f0157ffacbff97ff003ff5fe2b,0x3ff597ff2ffe007ffffdbff0581ffffebffd65ffcbf003ffffffff83e0caff9580a028000003e0ffc1907f26c60c67bccffbf06804c16071f0bc3f61908323e8,0x32bcaf21585615856108421fac2bc87f95fd790fd790a9790fd6a0a83b0ec2a0fd790d9790e721ce57f2fc1f07cab2fcbf0281f02800f8160f80bbfa81b02beb,0x19300a02800000200ffc0807f39c9be5f9be5f9940f9be051950d9b7051be8b1ac8f9bff02fff5afff5fffff85815858167c2c0fd8bffd7fffffffffec0859f,0x3e1f87e1f8421086df0fec1fc361fc361fef61fef6152b61ded41dec2a52b21d87e1d84c5c18cf0181f014d0818bf817f0003ff321062fd054001f4411ffe57f,0x6a57c6a5294350d4a50d4afa87fffffffffea18d4a5295ff8c7ffa9591fc6a543ff8415b86d5b50601807ead855b0a83b542df87edfb2b7b52acad854a807e1,0x60fffeff83eff83fff83fff83ff07d5f56c1fdff6a02943c83e0f8320fffff1a86a1a86a5294a5294a528635287f1fc7fffc7f50d435586350d5f1a95f1a95f,0x365dd945ffe25f9705294a5f97e5b17ff2c4bfffcb92fcb92bfff781e07814053d5b7ed5b57d4007d43f8de3f8feab0fe050c7b1a81f03c1f07c000001b02be0,0x3fffc7ffb5a2a8ffff8abea8eedb8abfffc731ffff1cff05c171ffe0bff971fb60bfb17f6fdbffc7e38b17f1fda31fc7f1b46dfc7cbfc7cb6b155ff97ff5155f,0x3ebc2debfae0bffd7f42ffffffe6cafebc9bf1fc7ffffe3ffc6dfb7e3fb47f6fdbff8fe3ffda368fe3f8fe3ffc6d1b7ffffc7ff8ffffffed6fffff8c7ffffff1,0x10afffe8ca3fffa33f37f18f9be67fde67fdf83420687e18fc1f0ffec6fa3f6423e8c21e8fa208b5ac6fe3e6fe3e653fe6fbd46fabf0d9bfbfc146ffd065accb,0x15fffffffa3ffffd1f47fff47ffffa3ff45bf6ffedfb7ffffa2c8fa11f47d1f47d1647d1ffa3fffffffffff6b7fff423ffb591f47fff47fea47fff42bea46ffb,0x143180031842a004010040150761d85410040108421b0020b07fffffff57feaffd5ffabff57feaffd5ffabff57fffffffffabff52bff57fffffffffabff52bff,0x3f0507f0507ea507ea5054a52941b2941b2941c8541f854187ff0d8550d8550d854ad854a03c100280a52801806015055f5282a0a80a528761c0761d943d8761,0x3eafabeafabff5595657d5f543ff8414a8294a56c2a86c2a86c2a56c2a5294a507ea52a16fc3f6fd94a5294ad876152a01f87e1f87e1f8541d8761506df0fec1,0x36a85ad0b6f61d86dbb5ad656f6a56c21b2a01f87e1d8761c87e1f87e1f843b087e1b7c3fb07fffffeafabeafaadfb7edfb7d5ffabfffffffffd5ffabffb5bff,0x36284b60fe1b0fe1b0a94552b61ded41dec36dec36dec390ec3f0ec3b0fe1b0fe10ffe0a52a0adc3fbded41d87fb52b7b56f6a0fe1b0c37b0ec2a57d4ad8541,0x15bdaaca0ec2af8761d8721807e1f87e1f87e108421b7c3fb0605c160adc36556f650c030fa95b0a8bb0a83b542d1816312ab7b5282151425094250942508421,0x14fd9b6f51b7b0d91b3591b3643b37c3b32950fef61d87fb87ff0fef7b50761fed4adc15bdc36adab7b0ec2a87d500fd5b0ab615076ab6f61d86db87ff0b5ad6,0xaa2a945c97e5514aa2abe5897ff36306d99fb799ea7e3ea86c2a30541c6c2f0ed46420c8b23087a148085460accb0ac2b0ac2108436585760a946fe366fe366,0x1f0000006c0af8060fff05c170a5614552bea57f0a2ff0a2fd455295852b05528aa5294afa94a5154a52945c7e382c6255294a517eab29455294a2fcb8294a5,0x14a57d4a57c1f7fc1f7bfff7a94a03c0fffc1f0295f529eadbfffded40d83ff52b7b56f6afa800fa87f1bec3f83e0f8c7f1fc6000c7b1a81f03fe0c83e0c801f,0x3e0c83ffffd4a52bea5294a5294a5294a5294a5295fffffffffea5294a5295fffffffffea5294a5295ffffffffd4a57d4a57d4a5294a5294a5295f5295652959,0x15b7ecaadecbf57c00fffea1fc6f2c465180031ec6a07c0f014050000006c0af8060fffeff83eff814a2ffe0fabead83fbfed40fffe3f83f6f8fe0fe7e0f83ff,0x3f85194a79a1034150c2a0a7c3ea5294654150518c84191f4610f42946fa2c851910428cb5997f5e16f5a946cafeb519705abeb42fff7970503c0ffa95f028af,0x140d83ff52b6f56f6fdab6afa800faac3f83e0f8c7ff8fef1fc7f180031ec6af8320f832007c0f07c1f0000006c0af8060ffcd8c194653fea7bd4fc7d46fe146,0x3ea7bd4a5294fffdfffffea7bd4a5295ffffffffd4ffbd4afbd4a529ea7a94a7a95f7a9567a9597a95f7a94a53ffff83e0ffdfffbfff07c0a7fd4f0280afff7b,0x6a32c0607c18000000400af8060ffd4a37f1f37f1f37fe0fabf0d9bfbfc146f8fe6b0fe6c83e6f83267ffeffa9ea7a9ef53d4f529ea5294a53dea53fff7ffff,0x3e62c505b1be8b23e643d1f4411f32ca6294a5f9b25f97262bcbf2c0bff9505ffcd8c1bea7fc0a30140c6cd0dc0d05431f87c00fffea37d03f987f1e06000c70,0x318fff1fffffffffffc67fffe718fff18fff1ffffffffffffffffffcdf2fff8ffcdff94cf798bf797e653fef518d0818bf81766ffd50fff7051bf07c3ff37d08,0x3fffff1ff955ff97ff5155fd977f517f1b16d1f9725f97e5c97ffc7ff8fe3f8fff1fc2bfffab18fff18fff1bc2bfbfab18fff18fff1fffffffdb1ffdbffc63ff,0x3ffc29ff37dea32a1b36e0a37d163591f3657f37d7937ff8fe3e5c7ff82ffe5c7ff82ffe5ffffffff1ffc7f82c6258fe3f8fe3f2fcb8294a52fcbf2fcbff9625,0x3ffc7f1f319ef33fefc1a10343f0c7e0f87fe6420c8fa3087a3e8823e65accbfaf0b7afeb82fff5a17ffffe6]) (hintWords 512 56 [0x984e6f369acd2673298cc0a4138e8525f2e96cb2562d950b6522d940b64f260a0524a14920502814168505b2391486411f8f14a3a148e46e34188cc602c14,0xb8502e140b8502e140b8502ecf0a33e3a140a05c28170a05c28170b0599ecfa3d1a8b44a1d0a83409fcfa7b3c29148a4529d94a74520984e72139c04c2613,0xaad52a752a8d429e5229148a54e29534a4130984c2613098502e140b8502e140b8502e140b8502e138e852994ba51499e5267d259f4829050281467b3c2e14,0xb33c2d66228582d6567b3d9e178f59035630d15028540a15028540a5882961b0062be140c06030cf67b3d9ecf67b3ebd5d0c060315cad860315aacd62af56,0x67b3d9f732a5c8a8cf67dc42ecf6785e3f70b7862dccf67db42c45228582c140a050296cb58608a160cda828450b5a42d680b1142c1867b3ece16678642ccf,0xb0588ae767b3d9e1867df19f7b73de828140bde42e14bc0502814bb8519ecf7385c2e170c05ec4cf6785e402d228b4341822850282d0c052ed750b8582974,0xbc871617c505c2c160c85d9f890bb3f11870b84c2e170b85f0d85228b48a2d1691709830a05028140a0505a140a0b431710a60b02170b0502f800bdfefd7d,0xbe502f930b87c3f920a053221f67b3c3e170b85f1ccf6785e442dc863c282dc70502e18c6858281a0d0699e1a678619e450d63028140d33d9e1a0c05d9ecf,0xb8582d9f0b85c2e1f0f87c3f9e16e745b9ccd87c3e140a050282d0a0505b9a0a05c31990b05330170b8603e160b07f2ecf6787d9e1f67e599f950f84c2e14,0xd484c261ad469c31a60b6845b91168685b771684c28131685c301829150a85467b3d9ecf67b3d9e5229148a417d2be749a37ce8b42f9cd05d9e17918602fa0,0xd786034160b06834130c05028140a04c26140b85c8a450b05826452285828140a04c2614d705b5a160c0582c450b0582c160c85b58160b05f561ad50682613,0x22ea427a20a6482814bc5c828450a14828130a04e70139205369b371ecb62e30b38c2ce32906030177185c281a22868341a0d06034450d04c30182286b6018,0xe371789c3e114b83c0296ec26130986363bf0c0582c19df6f77813dd85028140984e7213928502e17dd6e48bb822edc8a4529148a5b6296d4a41309b8c3013,0xe707f9bcce5f283e1f0f87f921fe407c3c1edd84c26130987c3e1fc6052f414b9852cc140f87c26140985031b30f71c301e0b0782c1e0f07827bb0b8782e1e,0xeb117aa160b753a6160b74832190c86432450c8662a1929720a5c0296d4a4450b058a452d1e6f2b8f22e0ef6450b0583219a6d20a4529d49ba21f0ff439e1f,0xc0582c160b72783b60c0582da4ce65b2018c25f030160b53a933b93c0603018086433018086830192a150a8cf67b3d9ecf67b3e030180c042e1a0c457ae45,0xf185ba5caf10b42f4f9e0b432180c05c30180f87fc3e00c8603e1f0bb3d9ecf67b3d9ecf0c77fbc17eef703418edf6832186785d9ecf67b3c32cf67f6431d8,0xe11508a540d6945b97168685a4516d4694542a4f85a45228588a170b7a02de70d1142c160b063cc160c8582c16e58582de52286b3a170b11435509eca031e4,0x957c82c18f8f536ff01685ea74016c3c2c160b74c2d01e6e7aa53f94fbc2dee0b0582c190b7b42decf58582c130b05bd4160b7a42e16228688a1a879539854,0xf87ca9b82a0683e1f0d0b6fa2daad2ca854a10b42c18fb7d42e450b0582c180b07c3e160b05be5f40b0642c160b0582df3e707f86452285c2c1f22916a941,0xd0582c1a0c863f4180c11435d0e2fe4301a0d05c2e1a0d55e892c890582c16ea85a03cfe21148b56a1cac3016228582c160c85bf016fb8582c160b87c3f12,0xf87c3e18ec0603e18eb07f661f0fff03e1fdc870384522ea83e180c07c2e1f0b87c3e1fc2dfae84522d8c3e180c07eb14c0e0728b2d0c063f6188b8603018,0xf87c34180d07c34450ff443fc622868301f0f91434180fd668d2e8b06030180d0582c1a0f87ffc180b85c3018fec5ffa18fd8602c1f0b07c3e1f229143e1f,0x1148a7f430450c767af09dd6ae1386b2426b547978603116fe8582dffd885c2f148a060301f0f868341f])) n60_cfg n60_l8 n60_len8 rfl (by decide +kernel)
def n60_x9 := toC16 n60_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len9 : 45 = n60_d9.length := by decide +kernel
def n60_d10 := [[CZ,EE,EL,FJ,FX,HH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l10 : LevelN true n60_T 10 n60_d10 :=
  levelStep_fast (nl := 45) (nx := n60_x9) (hintWords 512 56 [0x9cce26f369a866681999866641998cc0332f97064272d09cb0272b09ca8272909ca02727098664d259248e45219047e3d1d8e46c331a8c86631170984e2d15,0xa0d027f3e9ecf2773a]) n60_cfg n60_l9 n60_len9 rfl (by decide +kernel)
def n60_x10 := toC16 n60_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len10 : 1 = n60_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 11 :=
  lowSearch n60_B n60_l10 (by decide +kernel)

def raw : Nat := 9871762545642080119
def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [3]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n60_T) (V := 13) (p0 := 0) (p1 := 16) (p2 := 48) (p3 := 56)
    (by decide +kernel) (by decide +kernel) n60_B n60_L h hlt
end PEqualNP.Outside.V_meta_127859__k13
theorem PEqualNP.Outside.V_meta_127859__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871762545642080119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9871762545642080119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127859__k13.upper, PEqualNP.Outside.V_meta_127859__k13.lower⟩
