import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127818__k13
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

def A : Nat := 0xddddcccc
def B : Nat := 0xf0f0f0f0
def C : Nat := 0xfafafafa
def D : Nat := 0xff00ff00
def E : Nat := 0xffff0000
def F : Nat := 0xaaaa0000aaaa
def G : Nat := 0xcccc0000cccc
def H : Nat := 0xeeee0000eeee
def I : Nat := 0xf0f00000f0f0
def J : Nat := 0xfafa0000fafa
def K : Nat := 0xfcfc0000fcfc
def L : Nat := 0xff000000ff00
def M : Nat := 0xffff00000000
def N : Nat := 0x55005555550000
def O : Nat := 0xaa00aa00aa00aa
def P : Nat := 0xaaaaaa00aaaaaa
def Q : Nat := 0xaf00aaafafaaaa
def R : Nat := 0xcc00cc00cc00cc
def S : Nat := 0xdd00ccddddcccc
def T : Nat := 0xeeeeee00eeeeee
def U : Nat := 0xf000f000f000f0
def V : Nat := 0xf0f0f000f0f0f0
def X : Nat := 0xf500f0f5f5f0f0
def Y : Nat := 0xfc00fc00fc00fc
def Z : Nat := 0xfcfcfc00fcfcfc
def AA : Nat := 0xff000000ff0000
def AB : Nat := 0xff0000ffff0000
def AC : Nat := 0xff00ff00000000
def AD : Nat := 0xff00ff00aa00aa
def AE : Nat := 0xff00ff00cc00cc
def AF : Nat := 0xff00ff00f000f0
def AG : Nat := 0xff00ff00ff0000
def AH : Nat := 0xff00ffffff0000
def AI : Nat := 0x505000005050000
def AJ : Nat := 0x505000055550000
def AK : Nat := 0x5050000ffff0000
def AL : Nat := 0x505050500000000
def AM : Nat := 0x505050505050000
def AN : Nat := 0x505555500000000
def AO : Nat := 0x505fafa0505fafa
def AP : Nat := 0xa0a0a0a0a0a0a0a
def AQ : Nat := 0xaaa0aaa0aaa0aaa
def AR : Nat := 0xc0c0c0c0c0c0c0c
def AS : Nat := 0xccc0ccc0ccc0ccc
def AT : Nat := 0xd0d0c0c0d0d0c0c
def AU : Nat := 0xd0d0c0cddddcccc
def AV : Nat := 0xd0d0d0d0c0c0c0c
def AW : Nat := 0xd0ddddd0c0ccccc
def AX : Nat := 0xe0eeeee0e0eeeee
def AY : Nat := 0xeee0eee0eee0eee
def AZ : Nat := 0xf000f000f000f00
def BA : Nat := 0xf0a0f0a0a0a0a0a
def BB : Nat := 0xf0a0f0a0f0a0f0a
def BC : Nat := 0xf0c0f0c0f0c0f0c
def BD : Nat := 0xf0f00000f0f0000
def BE : Nat := 0xf0f0000ffff0000
def BF : Nat := 0xf0f0a0a0f0f0a0a
def BG : Nat := 0xf0f0a0affffaaaa
def BH : Nat := 0xf0f0c0c0f0f0c0c
def BI : Nat := 0xf0f0f000f0f0f00
def BJ : Nat := 0xf0f0f0f00000000
def BK : Nat := 0xf0f0f0f05050000
def BL : Nat := 0xf0f0f0f0a0a0a0a
def BM : Nat := 0xf0f0f0f0c0c0c0c
def BN : Nat := 0xf0f0f0f0f0f0000
def BO : Nat := 0xf0f0f0ff0f0f0f0
def BP : Nat := 0xfff0ccc0fff0ccc
def BQ : Nat := 0x2222222222222222
def BR : Nat := 0x2222aaaa2222aaaa
def BS : Nat := 0x22aa22aa22aa22aa
def BT : Nat := 0x2a2a2a2a2a2a2a2a
def BU : Nat := 0x2f2f00003f3f0000
def BV : Nat := 0x3030303030303030
def BW : Nat := 0x30f030f030f030f0
def BX : Nat := 0x3232323232323232
def BY : Nat := 0x3300330033003300
def BZ : Nat := 0x3330333033303330
def CA : Nat := 0x3333303033333030
def CB : Nat := 0x3333330033333300
def CC : Nat := 0x3333333300000000
def CD : Nat := 0x3333333330303030
def CE : Nat := 0x3333333333330000
def CF : Nat := 0x4444444444444444
def CG : Nat := 0x44cc44cc44cc44cc
def CH : Nat := 0x4c4c4c4c4c4c4c4c
def CI : Nat := 0x50500000f0f0f0f0
def CJ : Nat := 0x5050505050505050
def CK : Nat := 0x5050505055555050
def CL : Nat := 0x5050555500000000
def CM : Nat := 0x5050555550500000
def CN : Nat := 0x5050555550505050
def CO : Nat := 0x5050f0f05050f0f0
def CP : Nat := 0x5050ffff50505050
def CQ : Nat := 0x50f050f050f050f0
def CR : Nat := 0x5454fcfc5454fcfc
def CS : Nat := 0x54fc54fc54fc54fc
def CT : Nat := 0x5555000055550000
def CU : Nat := 0x5555505055550000
def CV : Nat := 0x5555505055555050
def CW : Nat := 0x5555555500000000
def CX : Nat := 0x5555555550505050
def CY : Nat := 0x5555555555550000
def CZ : Nat := 0x55ff44cc55ff44cc
def DA : Nat := 0x55ff50f055ff50f0
def DB : Nat := 0x5f5f4c4c5f5f4c4c
def DC : Nat := 0x7070707070707070
def DD : Nat := 0x8080808080808080
def DE : Nat := 0x8888888888888888
def DF : Nat := 0xa0a0a0a0a0a0a0a0
def DG : Nat := 0xa0a0a0a0f0f0f0f0
def DH : Nat := 0xa0a0f0f0a0a0f0f0
def DI : Nat := 0xa0aaa0aaa0aaa0aa
def DJ : Nat := 0xa2a2a2a2a2a2a2a2
def DK : Nat := 0xaa00aa00aa00aa00
def DL : Nat := 0xaa00faf0aa00faf0
def DM : Nat := 0xaa22aa22aa22aa22
def DN : Nat := 0xaaaa0000aaaa0000
def DO : Nat := 0xaaaa0202aaaa0202
def DP : Nat := 0xaaaa0a0aaaaa0a0a
def DQ : Nat := 0xaaaa2222aaaa2222
def DR : Nat := 0xaaaaaaaaaaaaaaaa
def DS : Nat := 0xaaaaaaaafafafafa
def DT : Nat := 0xaaaaaaaaffffaaaa
def DU : Nat := 0xaaaafafaaaaafafa
def DV : Nat := 0xaaaafefeaaaafefe
def DW : Nat := 0xaaaaffff00000000
def DX : Nat := 0xaaaaffffaaaaaaaa
def DY : Nat := 0xaaeeaaeeaaeeaaee
def DZ : Nat := 0xafaf0000afaf0000
def EA : Nat := 0xafafaaaaafafaaaa
def EB : Nat := 0xafafaaaaffffaaaa
def EC : Nat := 0xafafaeaeafafaeae
def ED : Nat := 0xafafafaf00000000
def EE : Nat := 0xafafafafaaaaaaaa
def EF : Nat := 0xafafafafafaf0000
def EG : Nat := 0xafafafafafafaaaa
def EH : Nat := 0xb0b0b0b0b0b0b0b0
def EI : Nat := 0xc0c0c0c0c0c0c0c0
def EJ : Nat := 0xc0c0c0c0f0f0f0f0
def EK : Nat := 0xc0ccc0ccc0ccc0cc
def EL : Nat := 0xc4c4c4c4c4c4c4c4
def EM : Nat := 0xcc00cc00cc00cc00
def EN : Nat := 0xcc44cc44cc44cc44
def EO : Nat := 0xcccc0000cccc0000
def EP : Nat := 0xcccc4444cccc4444
def EQ : Nat := 0xccccaaaaccccaaaa
def ER : Nat := 0xcccccccccccccccc
def ES : Nat := 0xccccccccfcfcfcfc
def ET : Nat := 0xccccfcfcccccfcfc
def EU : Nat := 0xccccffffcccccccc
def EV : Nat := 0xccfcccfcccfcccfc
def EW : Nat := 0xccffccffcccccccc
def EX : Nat := 0xcdcdccccddddcccc
def EY : Nat := 0xcdcdcdcdcccccccc
def EZ : Nat := 0xcdcdddddcccccccc
def FA : Nat := 0xcfcfcfcfcccccccc
def FB : Nat := 0xd0d0c0c0d0d0c0c0
def FC : Nat := 0xd0d0d0d0c0c0c0c0
def FD : Nat := 0xdcdcdcdcdcdcdcdc
def FE : Nat := 0xdcdcddddcccccccc
def FF : Nat := 0xddddcccc00000000
def FG : Nat := 0xddddccccddddcccc
def FH : Nat := 0xddddddddcccccccc
def FI : Nat := 0xddddddddddddcccc
def FJ : Nat := 0xe0e0e0e0e0e0e0e0
def FK : Nat := 0xeaeaeaeaeaeaeaea
def FL : Nat := 0xee00eeeeee00eeee
def FM : Nat := 0xee0eee0eee0eee0e
def FN : Nat := 0xeeaaeeaaeeaaeeaa
def FO : Nat := 0xeeee0e0eeeee0e0e
def FP : Nat := 0xeeeeaaaaeeeeaaaa
def FQ : Nat := 0xeeeececeeeeecece
def FR : Nat := 0xeeeeeeeeeeeeeeee
def FS : Nat := 0xf000f000f000f000
def FT : Nat := 0xf000f000f0f0f0f0
def FU : Nat := 0xf000f0f0f000f0f0
def FV : Nat := 0xf0a0f0a0f0a0f0a0
def FW : Nat := 0xf0c0f0c0f0c0f0c0
def FX : Nat := 0xf0f00000f0f00000
def FY : Nat := 0xf0f00000f0f0f0f0
def FZ : Nat := 0xf0f0a0a0f0f0a0a0
def GA : Nat := 0xf0f0c0c0f0f0c0c0
def GB : Nat := 0xf0f0f000f0f0f000
def GC : Nat := 0xf0f0f0f000000000
def GD : Nat := 0xf0f0f0f00000f0f0
def GE : Nat := 0xf0f0f0f050500000
def GF : Nat := 0xf0f0f0f0a0a0a0a0
def GG : Nat := 0xf0f0f0f0c0c0c0c0
def GH : Nat := 0xf0f0f0f0f0f00000
def GI : Nat := 0xf0f0f0f0f0f0f0f0
def GJ : Nat := 0xf0f0f0f0fffff0f0
def GK : Nat := 0xf0f0fffff0f0f0f0
def GM : Nat := 0xf0fff0f0f0fff0f0
def GN : Nat := 0xf0fff0fff0f0f0f0
def GO : Nat := 0xf2f2f2f2f2f2f2f2
def GP : Nat := 0xf3f3f3f3f0f0f0f0
def GQ : Nat := 0xf5f5f0f055550000
def GR : Nat := 0xf5f5f0f0f5f5f0f0
def GS : Nat := 0xf5f5f5f5f0f0f0f0
def GT : Nat := 0xf8f8f8f8f8f8f8f8
def GU : Nat := 0xfafa0000fafa0000
def GV : Nat := 0xfafa0000fafafafa
def GW : Nat := 0xfafaaaaafafaaaaa
def GX : Nat := 0xfafaaaaafafafafa
def GY : Nat := 0xfafafafa00000000
def GZ : Nat := 0xfafafafaaaaaaaaa
def HA : Nat := 0xfafafafaaaaafafa
def HB : Nat := 0xfafafafafafa0000
def HC : Nat := 0xfafafafafafaaaaa
def HD : Nat := 0xfafafafafafafafa
def HE : Nat := 0xfafafffff0f0f0f0
def HF : Nat := 0xfafafffffafafafa
def HG : Nat := 0xfc00fc00fc00fc00
def HH : Nat := 0xfc00fcfcfc00fcfc
def HI : Nat := 0xfc54fc54fc54fc54
def HJ : Nat := 0xfcccfcccfcccfccc
def HK : Nat := 0xfcf0fcf0fcf0fcf0
def HL : Nat := 0xfcfc5454fcfc5454
def HM : Nat := 0xfcfcececfcfcecec
def HN : Nat := 0xfcfcfcfccccccccc
def HO : Nat := 0xfcfcfcfcecececec
def HP : Nat := 0xfcfcfcfcfcfccccc
def HQ : Nat := 0xfcfcfcfcfcfcfcfc
def HR : Nat := 0xff000000ff000000
def HS : Nat := 0xff000f00ff000f00
def HT : Nat := 0xff00ff0000000000
def HU : Nat := 0xff00ff000f000f00
def HV : Nat := 0xff00ff00ff00ff00
def HW : Nat := 0xff00ff00fff0fff0
def HX : Nat := 0xff00ff00ffffff00
def HY : Nat := 0xff00ffaaff00ffaa
def HZ : Nat := 0xff00fff0ff00fff0
def IA : Nat := 0xff00ffff00000000
def IB : Nat := 0xff0fcc0cff0fcc0c
def IC : Nat := 0xff0fff000f0f0000
def ID : Nat := 0xff50ff5050505050
def IE : Nat := 0xff55cc44ff55cc44
def IF : Nat := 0xffa0ffa0ffa0ffa0
def IG : Nat := 0xffaaff00ffaaff00
def IH : Nat := 0xffaaffaaaaaaaaaa
def II : Nat := 0xffaaffaaffaaffaa
def IJ : Nat := 0xffafffaaafafaaaa
def IK : Nat := 0xffccffcccccccccc
def IL : Nat := 0xffccffccffccffcc
def IM : Nat := 0xfff0ff00fff0ff00
def IN : Nat := 0xfff0fff0fff0fff0
def IO : Nat := 0xffff000000000000
def IP : Nat := 0xffff0000ffff0000
def IQ : Nat := 0xffff00aaffff00aa
def IR : Nat := 0xffff00f0ffff00f0
def IS : Nat := 0xffff4444ffff4444
def IT : Nat := 0xffff5050ffff5050
def IU : Nat := 0xffff50f0ffff50f0
def IV : Nat := 0xffff8888ffff8888
def IW : Nat := 0xffffa0a0ffffa0a0
def IX : Nat := 0xffffaa00ffffaa00
def IY : Nat := 0xffffaaaaffffaaaa
def IZ : Nat := 0xffffccccffffcccc
def JA : Nat := 0xfffff000fffff000
def JB : Nat := 0xfffff0f0ffff0000
def JC : Nat := 0xfffff0f0fffff0f0
def JD : Nat := 0xfffffafaffff0000
def JE : Nat := 0xfffffafaffffaaaa
def JF : Nat := 0xfffffafafffffafa
def JG : Nat := 0xffffff00ffffff00
def JH : Nat := 0xffffffff00000000
def JI : Nat := 0xffffffff00ff0000
def JJ : Nat := 0xffffffff50505050
def JK : Nat := 0xffffffff55550000
def JL : Nat := 0xffffffffaaaaaaaa
def JM : Nat := 0xffffffffcccccccc
def JN : Nat := 0xfffffffff0f0f0f0
def JO : Nat := 0xfffffffffafafafa
def JP : Nat := 0xffffffffff00ff00
def JQ : Nat := 0xffffffffffff0000
def n0_T : Nat := 0x6a6a6a6a6a6a6a6a
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,8,32,64]
def n0_QM : List Nat := [1,4,16,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 15 4 4 16 0x1111 0xffff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[DR,EI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 1 = n0_d1.length := by decide +kernel
def n0_d2 := [[DR,EI,ER],[DR,EI],[AR,DR,ER]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 1) (nx := n0_x1) (hintWords 2 512 [0]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 3 = n0_d2.length := by decide +kernel
def n0_d3 := [[DR,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 3) (nx := n0_x2) (hintWords 8 170 [0x5458]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0x9898989898989898
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [8,16,0x80]
def n1_QM : List Nat := [1,2,4,32,64]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 31 3 5 32 0x421 0x7fff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d1 := [[BX,DR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 1 = n1_d1.length := by decide +kernel
def n1_d2 := [[DR,ER,HD],[BV,DR,ER]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 1) (nx := n1_x1) (hintWords 2 512 [0]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 2 = n1_d2.length := by decide +kernel
def n1_d3 := [[DR,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3 : LevelN true n1_T 3 n1_d3 :=
  levelStep_fast (nl := 2) (nx := n1_x2) (hintWords 4 256 [0x6c]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_x3 := toC16 n1_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len3 : 1 = n1_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 :=
  lowSearch n1_B n1_l3 (by decide +kernel)
def n2_T : Nat := 0x2e2e2e2e2e2e2e2e
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,8,32]
def n2_QM : List Nat := [1,16,64,0x80]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := []
def n2_d2 := [[DR,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 1) rfl rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 1 = n2_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 3 :=
  lowSearch n2_B n2_l2 (by decide +kernel)
def n3_T : Nat := 0xacacacacacacacac
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,32,0x80]
def n3_QM : List Nat := [1,2,16,64]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 15 4 4 16 0x1111 0xffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := []
def n3_d2 := [[DR,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2 : LevelN true n3_T 2 n3_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n3_cfg (LevelN_nil true n3_T 1) rfl rfl (by decide +kernel)
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 1 = n3_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 3 :=
  lowSearch n3_B n3_l2 (by decide +kernel)
def n4_T : Nat := 0x2c2c2c2c2c2c2c2c
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [4,8,32]
def n4_QM : List Nat := [1,2,16,64,0x80]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 31 3 5 32 0x421 0x7fff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := []
def n4_d1 := [[ER,FJ],[FD,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1 : LevelN true n4_T 1 n4_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 2 = n4_d1.length := by decide +kernel
def n4_d2 := [[ER,FR,GI],[BQ,ER,GI],[DF,ER,GI],[CJ,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 2) (nx := n4_x1) (hintWords 2 512 [2]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 4 = n4_d2.length := by decide +kernel
def n4_d3 := [[DR,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3 : LevelN true n4_T 3 n4_d3 :=
  levelStep_fast (nl := 4) (nx := n4_x2) (hintWords 4 256 [0xe4]) n4_cfg n4_l2 n4_len2 rfl (by decide +kernel)
def n4_x3 := toC16 n4_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len3 : 1 = n4_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 :=
  lowSearch n4_B n4_l3 (by decide +kernel)
def n5_T : Nat := 0x2ce42ce42ce42ce4
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n5_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s1 : SliceProp true n5_R n5_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n5_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s2 : SliceProp true n5_R n5_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n5_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s3 : SliceProp true n5_R n5_T (0xff,3,[2,1,0],false) :=
  mkSlice (w := 0) n5_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s4 : SliceProp true n5_R n5_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n5_B n4_B n4_L (by decide +kernel)
def n5_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0xcccc,4,[2,3,0],true),(0xf0f0,3,[0,1,3],false),(0xff,3,[2,1,0],false),(0xff00,4,[0,1,2],false)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n5_s0
  · exact n5_s1
  · exact n5_s2
  · exact n5_s3
  · exact n5_s4
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(2,[]),(4,[]),(1,[(3,0,2)]),(4,[(0,0,2)]),(0,[(0,1,2)]),(1,[(1,0,2)]),(1,[(3,1,2)]),(4,[(2,0,1)]),(1,[(1,1,2)]),(4,[(1,0,1)]),(0,[(2,1,2)])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[]],[2,5,6,7,10,11,13],[0,1,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [4,32,64,0x80,0x400,0x800,0x2000]
def n5_QM : List Nat := [1,2,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [0,1,3,4,2,7,5,9,6,10,12,11,13,8]
def n5_d3 := [[CH,DR,EM,GI],[DR,EL,EM,GI],[BS,EM,EN,GI],[BS,BW,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3 : LevelN true n5_T 3 n5_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [12]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_x3 := toC16 n5_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len3 : 4 = n5_d3.length := by decide +kernel
def n5_d4 := [[DD,DR,ER,GI,HV],[DC,DR,ER,GI,HV],[DE,DF,ER,GI,HV],[CH,DR,ER,GI,HV],[DF,DR,EI,ER,HV],[AR,DF,DR,ER,HV],[DF,DR,EM,ER,GI],[R,DF,DR,ER,GI],[DF,DR,ER,FS,HV],[AZ,DF,DR,ER,HV],[DR,EL,ER,GI,HV],[AP,DR,EI,ER,HV],[AP,DR,EM,ER,GI],[R,AP,DR,ER,GI],[AP,DR,ER,FS,HV],[CG,DR,ER,GI,HV],[CQ,DR,ER,GI,HV],[EI,ER,FK,GI,HV],[BT,DR,ER,GI,HV],[BT,EI,ER,GI,HV],[BT,ER,GI,HV],[DJ,DR,ER,GI,HV],[BS,DR,ER,GI,HV],[BS,ER,GI,HV],[BW,DR,ER,GI,HV],[EM,ER,FN,GI],[BS,DR,EM,ER,GI],[BS,EM,ER,GI],[DR,EM,ER,GI,HK],[BW,DR,EM,ER,GI],[AQ,DR,ER,GI,HV],[AS,DR,ER,GI,HV],[DI,DR,ER,GI,HV],[DI,ER,GI,HV],[DR,EK,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 4) (nx := n5_x3) (hintWords 32 102 [0x118cc00062088120824073a4e409cec59c0b001404800a52549010a5414012bc227944621dc10b865]) n5_cfg n5_l3 n5_len3 rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 35 = n5_d4.length := by decide +kernel
def n5_d5 := [[DE,DR,ER,GI,HV],[DF,DR,ER,GI,HV],[AP,DR,ER,GI,HV],[DK,DR,ER,GI,HV],[DR,EI,ER,GI,HV],[AR,DR,ER,GI,HV],[DR,EM,ER,GI,HV],[DR,EM,ER,GI],[R,DR,ER,GI],[DR,ER,FS,GI,HV],[AZ,DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l5 : LevelN true n5_T 5 n5_d5 :=
  levelStep_fast (nl := 35) (nx := n5_x4) (hintZip n5_h 262 (hintWords 16 128 [0x2e02322212e24211122103301122ee4eee4e4e3030000300e220e010302eee2e242266023222e21242eeeeee8842244e033044e11e22114e41110330e22e1411,0x2e0222e212ee22442220022230300e1030ee0e401111cece1111333313133331111e0e01315e5e5111110eee50033003010100e220100330510e0e4040112122,0x22230]) (hintWords 64 85 [0x5f0beeb5c5ac6d5aea694a689e69644e36528a181f39e75c6da6585d65544d24113903ce])) n5_cfg n5_l4 n5_len4 rfl (by decide +kernel)
def n5_x5 := toC16 n5_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len5 : 11 = n5_d5.length := by decide +kernel
def n5_d6 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l6 : LevelN true n5_T 6 n5_d6 :=
  levelStep_fast (nl := 11) (nx := n5_x5) (hintWords 32 102 [0x30425c36206b40cc32110911404f1042e]) n5_cfg n5_l5 n5_len5 rfl (by decide +kernel)
def n5_x6 := toC16 n5_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len6 : 1 = n5_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 7 :=
  lowSearch n5_B n5_l6 (by decide +kernel)
def n6_T : Nat := 0x8780878087808780
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s0 : SliceProp true n6_R n6_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n6_B n1_B n1_L (by decide +kernel)
def n6_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n6_s0
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000]
def n6_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := [0,1,2]
def n6_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l4 : LevelN true n6_T 4 n6_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n6_cfg (LevelN_nil true n6_T 3) rfl rfl (by decide +kernel)
def n6_x4 := toC16 n6_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len4 : 1 = n6_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 5 :=
  lowSearch n6_B n6_l4 (by decide +kernel)
def n7_T : Nat := 0x2eee2eee2eee2eee
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n7_B n2_B n2_L (by decide +kernel)
def n7_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n7_s0
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n7_QM : List Nat := [1,16,0x100,0x1000,0x4000,0x8000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := [0]
def n7_d3 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)
def n8_T : Nat := 0x88fa88fa88fa88fa
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n8_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := []
def n8_d3 := [[DR,ER,GI,HV]]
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
def n9_T : Nat := 0xefe0efe0efe0efe
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n9_B n2_B n2_L (by decide +kernel)
def n9_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n9_s0
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n9_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := [0]
def n9_d3 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3 : LevelN true n9_T 3 n9_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)
def n10_T : Nat := 0xaafcaafcaafcaafc
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n10_B n3_B n3_L (by decide +kernel)
def n10_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n10_s0
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n10_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := [0]
def n10_d3 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3 : LevelN true n10_T 3 n10_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)
def n11_T : Nat := 0xef20ef20ef20ef2
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n11_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s1 : SliceProp true n11_R n11_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n11_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s2 : SliceProp true n11_R n11_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n11_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s3 : SliceProp true n11_R n11_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n11_B n3_B n3_L (by decide +kernel)
def n11_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[3,0,1],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n11_s0
  · exact n11_s1
  · exact n11_s2
  · exact n11_s3
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(1,[(1,0,2)]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,3)]),(1,[(1,0,2),(3,1,3)]),(1,[(1,1,2)]),(0,[(3,0,2)])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[1,4,5,6,7,9,10,11],[0,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,16,32,64,0x80,0x200,0x400,0x800]
def n11_QM : List Nat := [1,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := [0,2,1,3,6,7,4,5,8,9]
def n11_d3 := [[DR,ER,GI,HG],[Y,DR,ER,GI],[DR,GI,HG,HQ],[Y,DR,GI,HQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3 : LevelN true n11_T 3 n11_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xfbe]) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 4 = n11_d3.length := by decide +kernel
def n11_d4 := [[DR,ER,GI,HQ,HV],[DR,GI,HQ,HV],[AR,DR,GI,HV],[DR,ER,GI,HV,IL],[BY,DR,ER,GI,HV],[DR,ER,GI,HV,IN],[AZ,DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4 : LevelN true n11_T 4 n11_d4 :=
  levelStep_fast (nl := 4) (nx := n11_x3) (hintWords 16 128 [0x98111000dc005411ba03254]) n11_cfg n11_l3 n11_len3 rfl (by decide +kernel)
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 7 = n11_d4.length := by decide +kernel
def n11_d5 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l5 : LevelN true n11_T 5 n11_d5 :=
  levelStep_fast (nl := 7) (nx := n11_x4) (hintWords 32 102 [0x201785c06802c02d401084208c421040310840]) n11_cfg n11_l4 n11_len4 rfl (by decide +kernel)
def n11_x5 := toC16 n11_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len5 : 1 = n11_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 6 :=
  lowSearch n11_B n11_l5 (by decide +kernel)
def n12_T : Nat := 0xef2fe320ef2fe32
def n12_R : List Nat := [0,1,2,3,4]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s0 : SliceProp true n12_R n12_T (0x55555555,7,[1,2,3,4],false) :=
  mkSlice (w := 0) n12_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s1 : SliceProp true n12_R n12_T (0xaaaaaaaa,5,[2,4,3,1],true) :=
  mkSlice (w := 1) n12_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s2 : SliceProp true n12_R n12_T (0x44444444,4,[3,2,4],false) :=
  mkSlice (w := 2) n12_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s3 : SliceProp true n12_R n12_T (0x50505050,4,[3,4,1],true) :=
  mkSlice (w := 4) n12_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_s4 : SliceProp true n12_R n12_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n12_B n11_B n11_L (by decide +kernel)
def n12_Z : List SliceD := [(0x55555555,7,[1,2,3,4],false),(0xaaaaaaaa,5,[2,4,3,1],true),(0x44444444,4,[3,2,4],false),(0x50505050,4,[3,4,1],true),(0xffff0000,6,[0,1,2,3],false)]
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n12_s0
  · exact n12_s1
  · exact n12_s2
  · exact n12_s3
  · exact n12_s4
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(2,[]),(0,[]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(4,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,3)])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,4,5,9,10,11,12,13,14,15,17,20,21,22,23,25,26,27],[0,2,3,6,7,8,16,18,19,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,16,32,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def n12_QM : List Nat := [1,4,8,64,0x80,0x100,0x10000,0x40000,0x80000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 11 11 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := [1,7,0,2,3,4,5,6,8,9,10]
def n12_d7 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l7 : LevelN true n12_T 7 n12_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x77771771a7191827272625211401010101031301031301]) n12_cfg (LevelN_nil true n12_T 6) rfl rfl (by decide +kernel)
def n12_x7 := toC16 n12_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len7 : 1 = n12_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 8 :=
  lowSearch n12_B n12_l7 (by decide +kernel)
def n13_T : Nat := 0x28a028a028a028a
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,8,0x80,0x200]
def n13_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := []
def n13_d3 := [[DR,ER,GI,HV]]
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
def n14_T : Nat := 0x1a1a1a1a1a1a1a1a
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,16]
def n14_QM : List Nat := [1,4,32,64,0x80]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 31 3 5 32 0x421 0x7fff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d1 := [[DR,EH],[FK,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1 : LevelN true n14_T 1 n14_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 2 = n14_d1.length := by decide +kernel
def n14_d2 := [[DR,FR,GI],[CF,DR,GI],[DR,EI,GI],[BV,DR,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 2) (nx := n14_x1) (hintWords 2 512 [2]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 4 = n14_d2.length := by decide +kernel
def n14_d3 := [[DR,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 4) (nx := n14_x2) (hintWords 4 256 [0xe4]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)
def n15_T : Nat := 0x788078807880788
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n15_B n14_B n14_L (by decide +kernel)
def n15_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n15_s0
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,0x80,0x100,0x200,0x400]
def n15_QM : List Nat := [1,2,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [0,1,2]
def n15_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4 : LevelN true n15_T 4 n15_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 1 = n15_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 :=
  lowSearch n15_B n15_l4 (by decide +kernel)
def n16_T : Nat := 0xaadcaadcaadcaadc
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n16_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s1 : SliceProp true n16_R n16_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n16_B n3_B n3_L (by decide +kernel)
def n16_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n16_s0
  · exact n16_s1
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(0,[]),(0,[(1,1,2)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[2,3,4,6,7,9,11,13,15],[0,1,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def n16_QM : List Nat := [1,2,32,0x100,0x400,0x1000,0x4000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [1,2,0,3]
def n16_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4 : LevelN true n16_T 4 n16_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x7a64]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)
def n17_T : Nat := 0xac00ac00ac00ac
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [4,8,32,0x80]
def n17_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := []
def n17_d3 := [[DR,ER,GI,HV]]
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
def n18_T : Nat := 0x2cc02cc02cc02cc
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n18_B n14_B n14_L (by decide +kernel)
def n18_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n18_s0
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [4,8,64,0x80,0x200]
def n18_QM : List Nat := [1,2,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [0,1,2,3,4]
def n18_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4 : LevelN true n18_T 4 n18_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 1 = n18_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 5 :=
  lowSearch n18_B n18_l4 (by decide +kernel)
def n19_T : Nat := 0x2e002e002e002e
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,32]
def n19_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := []
def n19_d3 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3 : LevelN true n19_T 3 n19_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)
def n20_T : Nat := 0x2ec0c4002ec0c4
def n20_R : List Nat := [0,1,2,3,4]
def n20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,2,10),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n20_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s1 : SliceProp true n20_R n20_T (0xcccccccc,5,[4,3,0,2],true) :=
  mkSlice (w := 2) n20_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s2 : SliceProp true n20_R n20_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n20_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s3 : SliceProp true n20_R n20_T (0xff00ff,7,[0,1,4,2],false) :=
  mkSlice (w := 0) n20_B n5_B n5_L (by decide +kernel)
def n20_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,5,[4,3,0,2],true),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,7,[0,1,4,2],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n20_s0
  · exact n20_s1
  · exact n20_s2
  · exact n20_s3
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(3,[(0,0,1)]),(3,[(0,0,3)]),(3,[(0,0,2)]),(3,[(2,0,2)]),(3,[(0,1,3)]),(3,[(2,1,3)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(3,[(0,2,3)]),(3,[(3,2,3)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[2,6,7,14,15,17,18,19,21],[0,1,3,4,5,8,9,10,11,12,13,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,64,0x80,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n20_QM : List Nat := [1,2,8,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 14 14 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [1,0,2,3,8,4,5,6,7,9,10,11,12,13]
def n20_d7 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l7 : LevelN true n20_T 7 n20_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x11113d3c31312b2a2121293288070601110103050204]) n20_cfg (LevelN_nil true n20_T 6) rfl rfl (by decide +kernel)
def n20_x7 := toC16 n20_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len7 : 1 = n20_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 8 :=
  lowSearch n20_B n20_l7 (by decide +kernel)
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
def n21_d1 := [[FR,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l1 : LevelN true n21_T 1 n21_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n21_cfg (LevelN_nil true n21_T 0) rfl rfl (by decide +kernel)
def n21_x1 := toC16 n21_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len1 : 1 = n21_d1.length := by decide +kernel
def n21_d2 := [[DR,FR,GI],[FR,GI],[BQ,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l2 : LevelN true n21_T 2 n21_d2 :=
  levelStep_fast (nl := 1) (nx := n21_x1) (hintWords 2 512 [0]) n21_cfg n21_l1 n21_len1 rfl (by decide +kernel)
def n21_x2 := toC16 n21_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len2 : 3 = n21_d2.length := by decide +kernel
def n21_d3 := [[DR,ER,GI]]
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
def n22_T : Nat := 0xa9a8a9a8a9a8a9a8
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n22_B n1_B n1_L (by decide +kernel)
def n22_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[3,5,7,8,11,13,15],[0,1,2,4,6,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,32,0x80,0x100,0x800,0x2000,0x8000]
def n22_QM : List Nat := [1,2,4,16,64,0x200,0x400,0x1000,0x4000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,1,2,3,4]
def n22_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)
def n23_T : Nat := 0x7f807f807f807f8
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n23_B n21_B n21_L (by decide +kernel)
def n23_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400]
def n23_QM : List Nat := [1,2,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0,1,2]
def n23_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4 : LevelN true n23_T 4 n23_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x24000]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)
def n24_T : Nat := 0xa999a888a999a888
def n24_R : List Nat := [0,1,2,3,4]
def n24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n24_B n22_B n22_L (by decide +kernel)
def n24_Z : List SliceD := [(0xf0f0f0f0,5,[0,1,3,4],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(3,1,3)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[3,7,11,13,15,16,19,20,23,24,27,29,31],[0,1,2,4,5,6,8,9,10,12,14,17,18,21,22,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [8,0x80,0x800,0x2000,0x8000,0x10000,0x80000,0x100000,0x800000,0x1000000,0x8000000,0x20000000,0x80000000]
def n24_QM : List Nat := [1,2,4,16,32,64,0x100,0x200,0x400,0x1000,0x4000,0x20000,0x40000,0x200000,0x400000,0x2000000,0x4000000,0x10000000,0x40000000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 7 7 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,1,2,3,4,5,6]
def n24_d5 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5 : LevelN true n24_T 5 n24_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xd63011]) n24_cfg (LevelN_nil true n24_T 4) rfl rfl (by decide +kernel)
def n24_x5 := toC16 n24_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len5 : 1 = n24_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 6 :=
  lowSearch n24_B n24_l5 (by decide +kernel)
def n25_T : Nat := 0x88ba88ba88ba88ba
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,8,16,32,0x80,0x800,0x8000]
def n25_QM : List Nat := [1,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := []
def n25_d3 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3 : LevelN true n25_T 3 n25_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)
def n26_T : Nat := 0xeac0eaeeeac0eaee
def n26_R : List Nat := [0,1,2,3,4]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xcccccccc,4,[4,3,0,2],true) :=
  mkSlice (w := 2) n26_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0xff00ff,4,[1,2,0,4],false) :=
  mkSlice (w := 0) n26_B n8_B n8_L (by decide +kernel)
def n26_Z : List SliceD := [(0xcccccccc,4,[4,3,0,2],true),(0xff00ff,4,[1,2,0,4],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n26_s0
  · exact n26_s1
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,2,3,5,6,7,9,11,13,14,15,22,23,25,27,29,30,31],[0,4,8,10,12,16,17,18,19,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n26_QM : List Nat := [1,16,0x100,0x400,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x4000000,0x10000000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 2 2 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [0,1]
def n26_d5 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5 : LevelN true n26_T 5 n26_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [12]) n26_cfg (LevelN_nil true n26_T 4) rfl rfl (by decide +kernel)
def n26_x5 := toC16 n26_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len5 : 1 = n26_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 6 :=
  lowSearch n26_B n26_l5 (by decide +kernel)
def n27_T : Nat := 0xefe00000efe
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n27_B n19_B n19_L (by decide +kernel)
def n27_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n27_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 1 1 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0]
def n27_d4 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4 : LevelN true n27_T 4 n27_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)
def n28_T : Nat := 0xae20ae20ae20ae2
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n28_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n28_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s2 : SliceProp true n28_R n28_T (0xff,3,[2,0,1],false) :=
  mkSlice (w := 0) n28_B n3_B n3_L (by decide +kernel)
def n28_Z : List SliceD := [(0xaaaa,4,[2,3,1],true),(0xcccc,4,[0,2,3],false),(0xff,3,[2,0,1],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n28_s0
  · exact n28_s1
  · exact n28_s2
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(3,1,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[1,5,6,7,9,11],[0,2,3,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,32,64,0x80,0x200,0x800]
def n28_QM : List Nat := [1,4,8,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [1,0,2,3]
def n28_d3 := [[R,DM,GI,HV],[R,U,DR,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3 : LevelN true n28_T 3 n28_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 2 = n28_d3.length := by decide +kernel
def n28_d4 := [[R,DR,GI,HV],[DR,ER,GI,HV,IN],[U,DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4 : LevelN true n28_T 4 n28_d4 :=
  levelStep_fast (nl := 2) (nx := n28_x3) (hintWords 8 170 [0x5a180a3]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 3 = n28_d4.length := by decide +kernel
def n28_d5 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5 : LevelN true n28_T 5 n28_d5 :=
  levelStep_fast (nl := 3) (nx := n28_x4) (hintWords 8 170 [0x6a04490492048249249]) n28_cfg n28_l4 n28_len4 rfl (by decide +kernel)
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 1 = n28_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 :=
  lowSearch n28_B n28_l5 (by decide +kernel)
def n29_T : Nat := 0x98ba98ba98ba98ba
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x3333,3,[2,0,3],false) :=
  mkSlice (w := 0) n29_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n29_B n1_B n1_L (by decide +kernel)
def n29_Z : List SliceD := [(0x3333,3,[2,0,3],false),(0xff00,4,[0,1,2],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n29_s0
  · exact n29_s1
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[]),(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[1,3,4,5,7,11,12,15],[0,2,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,16,32,0x80,0x800,0x1000,0x8000]
def n29_QM : List Nat := [1,4,64,0x100,0x200,0x400,0x2000,0x4000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [3,2,0,1]
def n29_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xffa4]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)
def n30_T : Nat := 0xaee0aee0aee0aee
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800]
def n30_QM : List Nat := [1,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := []
def n30_d3 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3 : LevelN true n30_T 3 n30_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 :=
  lowSearch n30_B n30_l3 (by decide +kernel)
def n31_T : Nat := 0xaafe0e00aafe0e
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x55555555,4,[3,1,2,4],false) :=
  mkSlice (w := 0) n31_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0x22222222,4,[3,4,2],true) :=
  mkSlice (w := 1) n31_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n31_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s3 : SliceProp true n31_R n31_T (0xcccccccc,5,[4,3,2,0],true) :=
  mkSlice (w := 2) n31_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s4 : SliceProp true n31_R n31_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n31_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s5 : SliceProp true n31_R n31_T (0x30303030,4,[0,3,4],false) :=
  mkSlice (w := 4) n31_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s6 : SliceProp true n31_R n31_T (0xff00ff,4,[0,4,1,2],false) :=
  mkSlice (w := 0) n31_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s7 : SliceProp true n31_R n31_T (0xffff,4,[3,0,1,2],false) :=
  mkSlice (w := 0) n31_B n10_B n10_L (by decide +kernel)
def n31_Z : List SliceD := [(0x55555555,4,[3,1,2,4],false),(0x22222222,4,[3,4,2],true),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,5,[4,3,2,0],true),(0xf0f0f0f,4,[0,1,3,4],false),(0x30303030,4,[0,3,4],false),(0xff00ff,4,[0,4,1,2],false),(0xffff,4,[3,0,1,2],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
  · exact n31_s3
  · exact n31_s4
  · exact n31_s5
  · exact n31_s6
  · exact n31_s7
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(7,[]),(3,[]),(1,[]),(6,[]),(5,[]),(2,[(2,1,3)]),(2,[(1,2,3)]),(3,[(3,1,3)]),(3,[(1,1,3)]),(7,[(1,1,2)]),(5,[(2,0,1)]),(3,[(3,1,3),(3,1,2)]),(3,[(0,0,3)]),(5,[(0,0,2)]),(3,[(3,0,2)]),(1,[(3,1,2)]),(3,[(3,1,2)]),(1,[(1,1,2)]),(3,[(1,0,2)]),(2,[]),(1,[(3,0,2)]),(3,[(1,1,2)]),(3,[(1,0,2),(3,1,4)]),(5,[(3,0,2)]),(3,[(2,0,3)]),(2,[(2,1,3),(2,0,4)]),(2,[(2,1,3),(2,2,3)]),(2,[(0,2,3)]),(2,[(0,2,3),(2,0,4)]),(2,[(0,2,3),(2,1,4)]),(2,[(2,2,3)]),(2,[(3,2,3),(2,1,4)]),(2,[(3,2,3)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[1,2,3,9,10,11,12,13,14,15,17,19,21,23],[0,4,5,6,7,8,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000]
def n31_QM : List Nat := [1,16,32,64,0x80,0x100,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 35 35 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [1,0,4,3,6,2,17,16,5,11,19,20,7,15,9,18,22,8,12,14,27,32,21,13,24,29,34,25,26,10,23]
def n31_d2 := [[K,P,U]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l2 : LevelN true n31_T 2 n31_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n31_cfg (LevelN_nil true n31_T 1) rfl rfl (by decide +kernel)
def n31_x2 := toC16 n31_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len2 : 1 = n31_d2.length := by decide +kernel
def n31_d3 := [[H,I,O,HV],[H,L,O,GI],[H,I,DP,HV],[H,V,DR,HV],[K,DR,HV,IR],[AA,DR,HQ,IR],[K,U,DR,HR],[P,U,HQ,IP],[K,P,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3 : LevelN true n31_T 3 n31_d3 :=
  levelStep_fast (nl := 1) (nx := n31_x2) (hintWords 64 85 [0x8e38cb]) n31_cfg n31_l2 n31_len2 rfl (by decide +kernel)
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 9 = n31_d3.length := by decide +kernel
def n31_d4 := [[H,O,GI,HV,IP],[O,FR,FS,GI,IP],[O,U,FR,GI,IP],[O,FR,HV,IP,JC],[I,O,FR,HV,IP],[O,FR,GI,IP,JG],[L,O,FR,GI,IP],[FR,GI,HV,IG,IP],[H,DR,FX,GI,HV],[H,DR,HV,IP,JC],[H,I,DR,GI,HV],[H,I,DR,HV,IP],[H,I,DR,HV],[H,DR,GI,HR,HV],[H,L,DR,GI,HV],[AY,DR,GI,HV,IP],[DR,FM,GI,HV,IP],[AX,DR,GI,HV,IP],[DR,FO,GI,HV,IP],[I,DP,FR,HV,IP],[I,DR,FO,HV,IP],[T,DR,GI,HV,IP],[V,DR,FR,HV,IP],[DR,FL,GI,HV,IP],[DR,FR,FU,HV,IP],[DB,DR,GI,HV,IP],[DR,ER,HV,IP,IU],[CQ,DR,HV,IP,IZ],[CS,DR,GI,HV,IP],[U,DK,DR,HQ,IP],[CZ,DR,GI,HV,IP],[DA,DR,ER,HV,IP],[DL,DR,ER,HV,IP],[I,DR,ER,HV,IQ],[DR,GI,HI,HV,IP],[O,U,DR,HQ,IP],[DR,GI,HV,IE,IP],[CR,DR,GI,HV,IP],[K,DN,DR,GI,HV],[DR,GI,HL,HV,IP],[F,K,DR,GI,HV],[DR,HQ,HV,IP,IR],[K,U,DR,HV,IP],[U,DR,HQ,HR,IP],[U,AA,DR,HQ,IP],[DR,HQ,HV,HZ,IP],[K,DV,GI,HV,IP],[K,DO,GI,HV,IP],[K,DR,GI,HR,HV],[K,L,DR,GI,HV],[P,GI,HQ,HV,IP],[Z,DR,GI,HV,IP],[DR,GI,HH,HV,IP],[AQ,GI,HV,IP,IZ],[BP,DR,GI,HV,IP],[DR,GI,HV,IB,IP],[DP,GI,HV,IP,IZ],[I,DU,HV,IP,IZ],[I,DP,HV,IP,IZ],[AA,DR,ER,GI,IR],[P,U,ER,GI,IP],[DU,ER,HV,HZ,IP],[I,DP,FQ,HV,IP],[DR,ET,HV,HZ,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4 : LevelN true n31_T 4 n31_d4 :=
  levelStep_fast (nl := 9) (nx := n31_x3) (hintWords 64 85 [0x3eaa04aeaa46acf699468629aa99d66289c318434b98646592612346544b44640b2c60d02d090b2e32cd3248cb]) n31_cfg n31_l3 n31_len3 rfl (by decide +kernel)
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 64 = n31_d4.length := by decide +kernel
def n31_d5_0 := [[O,FR,GI,HV,IP],[DN,FR,GI,HV,IP],[H,DR,GI,HV,IP],[DR,FR,FS,GI,HV,IP],[U,DR,FR,GI,HV,IP],[DR,FR,FX,GI,HV,IP],[DR,FR,HV,IP,JC],[I,DR,FR,GI,HV,IP],[I,DR,FR,HV,IP],[DR,FR,GI,HR,HV,IP],[DR,FR,GI,HV,IP,JG],[L,DR,FR,GI,HV,IP],[AA,DR,FR,GI,HV,IP],[DR,ER,GI,HV,IF,IP],[DR,ER,GI,HV,IP,IW],[DF,DR,GI,HV,IP,IZ],[CQ,DR,ER,HV,IP],[DR,ER,GI,HV,IP,IX],[DK,DR,GI,HQ,HV,IP],[DK,DR,GI,HV,IP,IZ],[U,DK,DR,ER,GI,IP],[DK,DR,ER,HV,IP,JC],[I,DK,DR,ER,HV,IP],[DK,DR,ER,GI,IP,JG],[DR,ER,GI,HV,IP,IQ],[O,DR,GI,HQ,HV,IP],[O,DR,GI,HV,IP,IZ],[O,DR,ER,FS,GI,IP],[O,U,DR,ER,GI,IP],[O,DR,ER,HV,IP,JC],[I,O,DR,ER,HV,IP],[O,DR,ER,GI,IP,JG],[L,O,DR,ER,GI,IP],[CO,DR,ER,HV,IP],[DR,ER,GI,HV,IG,IP],[DN,DR,GI,HQ,HV,IP],[DR,ER,GI,HV,HY,IP],[F,DR,GI,HQ,HV,IP],[F,DR,GI,HV,IP,IZ],[F,DR,ER,HV,IP,JC],[F,I,DR,ER,HV,IP],[U,DR,HQ,HV,IP],[I,DR,HQ,HV,IP],[K,DR,GI,HV,IP],[DR,GI,HQ,HR,HV,IP],[DR,GI,HQ,HV,IP,JG],[L,DR,GI,HQ,HV,IP],[AA,DR,GI,HQ,HV,IP],[DR,FS,GI,HV,IP,IZ],[U,DR,GI,HV,IP,IZ],[DR,HV,IP,IZ,JC],[I,DR,GI,HV,IP,IZ],[I,DR,HV,IP,IZ],[DR,GI,HV,IP,IZ,JG],[L,DR,GI,HV,IP,IZ],[AQ,ER,GI,HV,IP],[DR,ER,GI,HV,IP,JA],[AA,DR,ER,FS,GI,IP],[DR,ER,GI,HV,IP,IR],[U,DR,ER,GI,HR,IP],[U,AA,DR,ER,GI,IP],[DR,ER,GI,HV,IM,IP],[DR,ER,HV,IP,JC,JG],[L,DR,ER,HV,IP,JC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 :=
  levelStep_fast (nl := 64) (nx := n31_x4) (hintWords 128 73 [0x6162d313284c82b680c925660c332069000462c17ae5ab158b08105a3080c1860c2c204081058b162c78e160002a000070052a13a64a9118918245801400480,0x602182032cf800002f4081780c101080dd86740c58062a400408014390cc1c0300117ae204080b169c890225033720d88865a188350600206201830628b0a13,0x11204ca04080e5ca0724748060432a0408000020808100054a80409382884482626523164a10224131c1c613141c4080c890030e1062652006820df0680fc181,0x5a07641d8093eb83021aa010c04353ac0e7010d54254a6183860c1a68697241830844207a410204a21c8112050081a040081033e74d251a01624066170248091,0x53ef060d3af86bc08084073030504042030230658020400020088900e40106bb703100c101db084ca0604501060c4ca12]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
def n31_d5_1 := [[DP,ER,GI,HV,IP],[DR,ER,GI,HV,HZ,IP],[I,DU,ER,HV,IP],[I,DP,DR,ER,HV,IP],[I,DP,ER,HV,IP],[I,DR,ET,HV,IP],[I,DR,ER,HV,HZ,IP],[I,DR,ER,HS,HV,IP],[I,DR,ER,HV,IP,JG],[I,L,DR,ER,HV,IP],[P,ER,GI,HV,IP],[V,DR,ER,HV,IP],[DR,ER,FU,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_1 : LevelN true n31_T 5 n31_d5_1 :=
  levelStep_fast (nl := 64) (nx := n31_x4) (hintWords 128 73 [0x3902080810408102be141023d54000398b00720448140207110020409bba6f08f0204091026db1120448dc224489126040e00204881034008f1f6c0810000000,0x1040810102040a1760811f]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
def n31_d5 : List (List Nat) := (n31_d5_0 ++ n31_d5_1)
theorem n31_l5 : LevelN true n31_T 5 n31_d5 := (LevelN_append n31_l5_0 n31_l5_1)
def n31_x5 := toC16 n31_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len5 : 77 = n31_d5.length := by decide +kernel
def n31_d6 := [[DR,FR,GI,HV,IP],[DF,DR,ER,GI,HV,IP],[DK,DR,ER,GI,HV,IP],[O,DR,ER,GI,HV,IP],[DN,DR,ER,GI,HV,IP],[F,DR,ER,GI,HV,IP],[DR,GI,HQ,HV,IP],[DR,GI,HV,IP,IZ],[DR,ER,FS,GI,HV,IP],[U,DR,ER,GI,HV,IP],[DR,ER,FX,GI,HV,IP],[DR,ER,HV,IP,JC],[I,DR,ER,GI,HV,IP],[I,DR,ER,HV,IP],[DR,ER,GI,HR,HV,IP],[DR,ER,GI,HV,IP,JG],[L,DR,ER,GI,HV,IP],[AA,DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6 : LevelN true n31_T 6 n31_d6 :=
  levelStep_fast (nl := 77) (nx := n31_x5) (hintZip n31_h 727 (hintWords 32 102 [0x280fc01090810884108c610842020be000420084250fc280fc200884108c610843ffffe4fffe4f93e4f8fe318c6318c6320c631884117c22f84420882208c43,0xa528be1094211043f984a1407e1f8021210211082118c21087fffffff17c5f0890108422087ee0943f088200902210423184210a3ffffd02f8be10a0210943f,0x9f10c6318cbf1145f17c4417fffffc7f18c6318c6327c042009f0108018862f8be2f8be218c631808207fe2f8be508421104220a03f080240884108c6108425,0x1000009f003e07ffe0813e507c040000210003180010083f400800200507c0800004f80001004300c1f403e008802093e310c6318cbff948318c632ffff2149f,0x3e00004200063003e1000420048c2108421085ffcab2288b5148afacab52d4a22885fa8aafabe452feb500050140807c0c000a50000200860180011049fffc04,0xa4014a51144328cb9f97e5088a20e7e5ffca561be729cc7317e629be6fb0c7f9cc4213e0f818607ce0ffc1f300a0210002008027c0c01be0380043009f20100,0x3e52c4bf014a421402114a3194a128825420bffd7f5ffd15fc5052810400863405020a105295054100407fe310c51fc7e20883ffc7e5295052a0a52fd05f9404,0x5414a52ffe52ebfa]) (hintWords 128 73 [0x27bb72dd37d69359b15eb55a94e4bd6cca951a13e74d992233c6b2e549911e3248b121c28301fbe7af11bb74e5c376cd5a3364c582f5cb562b54a54274c95223,0xbf7292fdfb3159a30d76bc36284274b6f6e9fb566cd75e5c172af569d19f365ad35564c78b0d59501c29c0a2fdea931fb7])) n31_cfg n31_l5 n31_len5 rfl (by decide +kernel)
def n31_x6 := toC16 n31_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len6 : 18 = n31_d6.length := by decide +kernel
def n31_d7 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l7 : LevelN true n31_T 7 n31_d7 :=
  levelStep_fast (nl := 18) (nx := n31_x6) (hintWords 64 85 [0xd33cb11b0bee1ad1ac1ab0d512a0c40c40c40d51290c41281271261251061245440e30c4]) n31_cfg n31_l6 n31_len6 rfl (by decide +kernel)
def n31_x7 := toC16 n31_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len7 : 1 = n31_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 8 :=
  lowSearch n31_B n31_l7 (by decide +kernel)
def n32_T : Nat := 0x2ee02ee02ee02ee
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n32_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := []
def n32_d3 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3 : LevelN true n32_T 3 n32_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 :=
  lowSearch n32_B n32_l3 (by decide +kernel)
def n33_T : Nat := 0x3ec03ec03ec03ec
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n33_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n33_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n33_B n4_B n4_L (by decide +kernel)
def n33_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n33_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0,2,1,4,3,5]
def n33_d3 := [[DR,GI,HJ,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3 : LevelN true n33_T 3 n33_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n33_cfg (LevelN_nil true n33_T 2) rfl rfl (by decide +kernel)
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 1 = n33_d3.length := by decide +kernel
def n33_d4 := [[DR,ER,FS,GI,HV],[DR,ER,GI,HV,IN],[U,DR,ER,GI,HV],[AZ,DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 1) (nx := n33_x3) (hintWords 8 170 [0xa09042cc1]) n33_cfg n33_l3 n33_len3 rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 4 = n33_d4.length := by decide +kernel
def n33_d5 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5 : LevelN true n33_T 5 n33_d5 :=
  levelStep_fast (nl := 4) (nx := n33_x4) (hintWords 16 128 [0x98762222222222000100100000000100]) n33_cfg n33_l4 n33_len4 rfl (by decide +kernel)
def n33_x5 := toC16 n33_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len5 : 1 = n33_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 :=
  lowSearch n33_B n33_l5 (by decide +kernel)
def n34_T : Nat := 0xa8aca8aca8aca8ac
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x8000]
def n34_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := []
def n34_d3 := [[DR,ER,GI,HV]]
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
def n35_T : Nat := 0x2eeaee002eeaee
def n35_R : List Nat := [0,1,2,3,4]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n35_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xcccccccc,4,[4,3,2,0],true) :=
  mkSlice (w := 2) n35_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n35_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s3 : SliceProp true n35_R n35_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n35_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s4 : SliceProp true n35_R n35_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n35_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s5 : SliceProp true n35_R n35_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n35_B n19_B n19_L (by decide +kernel)
def n35_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xcccccccc,4,[4,3,2,0],true),(0xf0f0f0f,4,[0,1,4,3],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
  · exact n35_s3
  · exact n35_s4
  · exact n35_s5
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[]),(4,[]),(5,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[1,2,3,5,6,7,9,11,13,14,15,17,18,19,21],[0,4,8,10,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n35_QM : List Nat := [1,16,0x100,0x400,0x1000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 6 6 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0,2,1,3,4,5]
def n35_d3 := [[DY,EI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
def n35_d4 := [[CF,DR,EI,HV,IP],[R,DR,EI,HV,IP],[DY,ER,GI,HV,IP],[ER,FP,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4 : LevelN true n35_T 4 n35_d4 :=
  levelStep_fast (nl := 1) (nx := n35_x3) (hintWords 8 170 [54]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 4 = n35_d4.length := by decide +kernel
def n35_d5 := [[CF,DR,ER,GI,HV,IP],[DR,ER,GI,HV,II,IP],[CT,DR,ER,GI,HV,IP],[DR,EI,ER,HV,IP],[AR,DR,ER,HV,IP],[R,DR,ER,GI,HV,IP],[DR,EO,ER,GI,HV,IP],[AA,DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5 : LevelN true n35_T 5 n35_d5 :=
  levelStep_fast (nl := 4) (nx := n35_x4) (hintWords 16 128 [0x297280073001063006]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 8 = n35_d5.length := by decide +kernel
def n35_d6 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6 : LevelN true n35_T 6 n35_d6 :=
  levelStep_fast (nl := 8) (nx := n35_x5) (hintWords 16 128 [0xd45410101010355c4b340a11908252427202126232]) n35_cfg n35_l5 n35_len5 rfl (by decide +kernel)
def n35_x6 := toC16 n35_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len6 : 1 = n35_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 7 :=
  lowSearch n35_B n35_l6 (by decide +kernel)
def n36_T : Nat := 0x3feac0003feac0
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n36_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n36_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n36_B n33_B n33_L (by decide +kernel)
def n36_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(2,[(0,1,3)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(2,[(3,1,3)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[6,7,9,11,13,14,15,16,17,18,19,20,21],[0,1,2,3,4,5,8,10,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n36_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 15 15 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [0,2,1,3,4,5,6,7,8,9,10,11,12,13,14]
def n36_d6 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6 : LevelN true n36_T 6 n36_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xedcba98765432222222222222222200010010000000000000]) n36_cfg (LevelN_nil true n36_T 5) rfl rfl (by decide +kernel)
def n36_x6 := toC16 n36_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len6 : 1 = n36_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 7 :=
  lowSearch n36_B n36_l6 (by decide +kernel)
def n37_T : Nat := 0x2fc02fc02fc02fc
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n37_B n21_B n21_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n37_s0
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [4,8,16,32,64,0x80,0x200]
def n37_QM : List Nat := [1,2,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [1,0,2,3]
def n37_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4 : LevelN true n37_T 4 n37_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x380555]) n37_cfg (LevelN_nil true n37_T 3) rfl rfl (by decide +kernel)
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 1 = n37_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 5 :=
  lowSearch n37_B n37_l4 (by decide +kernel)
def n38_T : Nat := 0x2effc4002effc4
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n38_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0x3030303,4,[0,3,4],false) :=
  mkSlice (w := 0) n38_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xcccccccc,5,[4,2,3,0],true) :=
  mkSlice (w := 2) n38_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s3 : SliceProp true n38_R n38_T (0xf0f0f0f,6,[1,0,3,4],false) :=
  mkSlice (w := 0) n38_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s4 : SliceProp true n38_R n38_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n38_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s5 : SliceProp true n38_R n38_T (0xff00ff,7,[0,1,4,2],false) :=
  mkSlice (w := 0) n38_B n5_B n5_L (by decide +kernel)
def n38_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0x3030303,4,[0,3,4],false),(0xcccccccc,5,[4,2,3,0],true),(0xf0f0f0f,6,[1,0,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,7,[0,1,4,2],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
  · exact n38_s3
  · exact n38_s4
  · exact n38_s5
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(0,[]),(1,[]),(5,[]),(5,[(0,0,2)]),(5,[(2,0,2)]),(3,[]),(5,[(2,1,3)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[2,6,7,8,9,10,11,12,13,14,15,17,18,19,21],[0,1,3,4,5,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [4,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n38_QM : List Nat := [1,2,8,16,32,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 9 9 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [3,4,0,1,2,7,5,6,8]
def n38_d7 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l7 : LevelN true n38_T 7 n38_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x444413131734130303043403081073262524442421132003]) n38_cfg (LevelN_nil true n38_T 6) rfl rfl (by decide +kernel)
def n38_x7 := toC16 n38_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len7 : 1 = n38_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 8 :=
  lowSearch n38_B n38_l7 (by decide +kernel)
def n39_T : Nat := 0xef00ef00ef00ef0
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n39_B n4_B n4_L (by decide +kernel)
def n39_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n39_s0
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800]
def n39_QM : List Nat := [1,2,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,1,2,3,4]
def n39_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4 : LevelN true n39_T 4 n39_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n39_cfg (LevelN_nil true n39_T 3) rfl rfl (by decide +kernel)
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 1 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 5 :=
  lowSearch n39_B n39_l4 (by decide +kernel)
def n40_T : Nat := 0xac00ac00ac00ac0
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n40_B n4_B n4_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,4,[1,3,2],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [64,0x80,0x200,0x800]
def n40_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,1,2,3,4]
def n40_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4 : LevelN true n40_T 4 n40_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)
def n41_T : Nat := 0xaea0aea0aea0aea
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n41_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := []
def n41_d3 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3 : LevelN true n41_T 3 n41_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)
def n42_T : Nat := 0xa8eca8eca8eca8ec
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
def n42_Z : List SliceD := []
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by simp [n42_Z]
def n42_C : List (Nat × List (Nat × Nat × Nat)) := []
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [4,8,32,64,0x80,0x800,0x2000,0x8000]
def n42_QM : List Nat := [1,2,16,0x100,0x200,0x400,0x1000,0x4000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := []
def n42_d3 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3 : LevelN true n42_T 3 n42_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 1 = n42_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 4 :=
  lowSearch n42_B n42_l3 (by decide +kernel)
def n43_T : Nat := 0xeefa0a00eefa0a
def n43_R : List Nat := [0,1,2,3,4]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,1,5),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n43_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0x22222222,4,[3,4,2],true) :=
  mkSlice (w := 1) n43_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s2 : SliceProp true n43_R n43_T (0x33333333,6,[0,2,3,4],false) :=
  mkSlice (w := 0) n43_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s3 : SliceProp true n43_R n43_T (0xcccccccc,6,[0,2,4,3],false) :=
  mkSlice (w := 2) n43_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s4 : SliceProp true n43_R n43_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n43_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s5 : SliceProp true n43_R n43_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n43_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s6 : SliceProp true n43_R n43_T (0xff00ff,4,[4,0,1,2],false) :=
  mkSlice (w := 0) n43_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s7 : SliceProp true n43_R n43_T (0x3333,3,[3,0,2],false) :=
  mkSlice (w := 0) n43_B n3_B n3_L (by decide +kernel)
def n43_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x22222222,4,[3,4,2],true),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,6,[0,2,4,3],false),(0xf0f0f0f,4,[0,1,4,3],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,4,[4,0,1,2],false),(0x3333,3,[3,0,2],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n43_s0
  · exact n43_s1
  · exact n43_s2
  · exact n43_s3
  · exact n43_s4
  · exact n43_s5
  · exact n43_s6
  · exact n43_s7
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(7,[]),(6,[]),(4,[]),(1,[]),(3,[]),(5,[]),(3,[(2,1,2)]),(3,[(1,2,3)]),(2,[]),(3,[(0,1,3)]),(2,[(0,1,2)]),(0,[(0,1,2)]),(3,[(2,1,3)]),(2,[(2,1,2)]),(1,[(3,0,2)]),(3,[(0,1,2)]),(1,[(1,1,2)]),(3,[(1,1,2)]),(0,[(1,1,3)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(1,[(3,1,2)]),(0,[(2,1,3)]),(3,[(2,1,2),(1,0,4)]),(3,[(2,1,2),(2,0,4)]),(2,[(2,1,3),(2,0,4)]),(2,[(2,1,3),(2,2,3)]),(3,[(0,2,3)]),(3,[(0,2,3),(2,1,4)]),(2,[(1,2,3)]),(3,[(3,2,3)]),(2,[(2,2,3)]),(3,[(2,2,3),(2,1,4)]),(3,[(2,2,3)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[]],[1,3,9,11,12,13,14,15,17,18,19,21,22,23],[0,2,4,5,6,7,8,10,16,20,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,8,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000]
def n43_QM : List Nat := [1,4,16,32,64,0x80,0x100,0x400,0x10000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 35 35 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [1,2,3,6,4,5,0,7,23,22,18,17,19,21,8,30,13,14,20,9,24,25,26,33,10,11,16,31,32,34,27]
def n43_d4 := [[AA,DR,ER,GI,IR],[DU,ER,HV,HZ,IP],[DP,ER,HS,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 3 = n43_d4.length := by decide +kernel
def n43_d5 := [[DR,ER,GI,HV,IP,JA],[AA,DR,ER,FS,GI,IP],[DR,ER,GI,HV,IP,IR],[U,DR,ER,GI,HR,IP],[U,AA,DR,ER,GI,IP],[DR,ER,GI,HV,IM,IP],[DR,ER,HV,IP,JC,JG],[L,DR,ER,HV,IP,JC],[DR,ER,GI,HV,HZ,IP],[I,DU,ER,HV,IP],[I,DP,ER,HV,IP],[I,DR,ER,HV,HZ,IP],[I,DR,ER,HS,HV,IP],[I,DR,ER,HV,IP,JG],[I,L,DR,ER,HV,IP],[V,DR,ER,HV,IP],[DR,ER,FU,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5 : LevelN true n43_T 5 n43_d5 :=
  levelStep_fast (nl := 3) (nx := n43_x4) (hintWords 64 85 [0x410410610430c306104108205d0416c11c70411e504791969a6575d30e50c30d70d85966165910c39030d70c10450414920631861a3043141182043141]) n43_cfg n43_l4 n43_len4 rfl (by decide +kernel)
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 17 = n43_d5.length := by decide +kernel
def n43_d6 := [[DR,ER,FS,GI,HV,IP],[U,DR,ER,GI,HV,IP],[DR,ER,FX,GI,HV,IP],[DR,ER,HV,IP,JC],[I,DR,ER,GI,HV,IP],[I,DR,ER,HV,IP],[DR,ER,GI,HR,HV,IP],[DR,ER,GI,HV,IP,JG],[L,DR,ER,GI,HV,IP],[AA,DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l6 : LevelN true n43_T 6 n43_d6 :=
  levelStep_fast (nl := 17) (nx := n43_x5) (hintZip n43_h 389 (hintWords 32 102 [0x14b000001000107c271000006800000062001affc43088418463017e3000be018821008a030882f844308422007e108441c642109020284a1f88260988120738,0xe0fa05f4880218c40188623b5a7100601212269c6208be100080108a5100c6108841086718c6318c60ffc0318063028000480a9014a02d8b6018b02d8b6480c,0x3e57140523c0e7bdc4310cf70420080210801f087e110c23080010848101420084c131024083e0ffc070000d01da039c00424094250d020e900c63f8be268047,0x200801ff8000e83a10b81f10003180002800020006010000843ffef810f36e0842208c24004252842609021080000802310c5f]) (hintWords 64 85 [0x27933c6ac299b2731c2fbadb2baa9a2798f9648cc])) n43_cfg n43_l5 n43_len5 rfl (by decide +kernel)
def n43_x6 := toC16 n43_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len6 : 10 = n43_d6.length := by decide +kernel
def n43_d7 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l7 : LevelN true n43_T 7 n43_d7 :=
  levelStep_fast (nl := 10) (nx := n43_x6) (hintWords 64 85 [0xb2baa91a89e61a51a41a3145105244149105144144184100100100100100100244005100]) n43_cfg n43_l6 n43_len6 rfl (by decide +kernel)
def n43_x7 := toC16 n43_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len7 : 1 = n43_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 8 :=
  lowSearch n43_B n43_l7 (by decide +kernel)
def n44_T : Nat := 0x6e6e6e6e6e6e6e6e
def n44_R : List Nat := [0,1,2]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,8,32,64]
def n44_QM : List Nat := [1,16,0x80]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 0 7 5 3 8 0x1249 0x7fff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := []
def n44_d1 := [[DJ,ER]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l1 : LevelN true n44_T 1 n44_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n44_cfg (LevelN_nil true n44_T 0) rfl rfl (by decide +kernel)
def n44_x1 := toC16 n44_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len1 : 1 = n44_d1.length := by decide +kernel
def n44_d2 := [[DF,DR,ER],[AP,DR,ER]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l2 : LevelN true n44_T 2 n44_d2 :=
  levelStep_fast (nl := 1) (nx := n44_x1) (hintWords 2 512 [1]) n44_cfg n44_l1 n44_len1 rfl (by decide +kernel)
def n44_x2 := toC16 n44_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len2 : 2 = n44_d2.length := by decide +kernel
def n44_d3 := [[DR,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3 : LevelN true n44_T 3 n44_d3 :=
  levelStep_fast (nl := 2) (nx := n44_x2) (hintWords 4 256 [0xe4]) n44_cfg n44_l2 n44_len2 rfl (by decide +kernel)
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 1 = n44_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 4 :=
  lowSearch n44_B n44_l3 (by decide +kernel)
def n45_T : Nat := 0x78a078a078a078a
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n45_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n45_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n45_B n44_B n44_L (by decide +kernel)
def n45_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,2)]),(2,[])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,8,0x80,0x100,0x200,0x400]
def n45_QM : List Nat := [1,4,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [3,0,1,2]
def n45_d3 := [[DE,DR,GT,HV],[O,DE,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3 : LevelN true n45_T 3 n45_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 2 = n45_d3.length := by decide +kernel
def n45_d4 := [[DE,DR,GI,HV],[DK,DR,ER,GI,HV],[O,DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 2) (nx := n45_x3) (hintWords 8 170 [0x5a10501]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 3 = n45_d4.length := by decide +kernel
def n45_d5 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5 : LevelN true n45_T 5 n45_d5 :=
  levelStep_fast (nl := 3) (nx := n45_x4) (hintWords 8 170 [0x1b6c925b6c61430c1221]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 1 = n45_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 6 :=
  lowSearch n45_B n45_l5 (by decide +kernel)
def n46_T : Nat := 0x3fc0c4003fc0c4
def n46_R : List Nat := [0,1,2,3,4]
def n46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n46_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n46_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xcccccccc,5,[4,3,0,2],true) :=
  mkSlice (w := 2) n46_B n16_B n16_L (by decide +kernel)
def n46_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,5,[4,3,0,2],true)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[2,6,7,14,15,16,17,18,19,20,21],[0,1,3,4,5,8,9,10,11,12,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [4,64,0x80,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n46_QM : List Nat := [1,2,8,16,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 15 15 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
def n46_d6 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l6 : LevelN true n46_T 6 n46_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xedcba987654311111111111111020000020000020000000010]) n46_cfg (LevelN_nil true n46_T 5) rfl rfl (by decide +kernel)
def n46_x6 := toC16 n46_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len6 : 1 = n46_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 7 :=
  lowSearch n46_B n46_l6 (by decide +kernel)
def n47_T : Nat := 0x606060606060606
def n47_R : List Nat := [0,1,2]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
def n47_Z : List SliceD := []
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by simp [n47_Z]
def n47_C : List (Nat × List (Nat × Nat × Nat)) := []
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,4]
def n47_QM : List Nat := [1,8,16,32,64,0x80]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 0 0 63 2 6 64 65 0xfff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := []
def n47_d1 := [[HD,HQ],[AP,AR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l1 : LevelN true n47_T 1 n47_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n47_cfg (LevelN_nil true n47_T 0) rfl rfl (by decide +kernel)
def n47_x1 := toC16 n47_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len1 : 2 = n47_d1.length := by decide +kernel
def n47_d2 := [[DR,GI,HQ],[AP,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l2 : LevelN true n47_T 2 n47_d2 :=
  levelStep_fast (nl := 2) (nx := n47_x1) (hintWords 2 512 [2]) n47_cfg n47_l1 n47_len1 rfl (by decide +kernel)
def n47_x2 := toC16 n47_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len2 : 2 = n47_d2.length := by decide +kernel
def n47_d3 := [[DR,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3 : LevelN true n47_T 3 n47_d3 :=
  levelStep_fast (nl := 2) (nx := n47_x2) (hintWords 4 256 [0xc6]) n47_cfg n47_l2 n47_len2 rfl (by decide +kernel)
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 1 = n47_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 4 :=
  lowSearch n47_B n47_l3 (by decide +kernel)
def n48_T : Nat := 0x3e3e3e3e3e3e3e3e
def n48_R : List Nat := [0,1,2]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
def n48_Z : List SliceD := []
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by simp [n48_Z]
def n48_C : List (Nat × List (Nat × Nat × Nat)) := []
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,8,16,32]
def n48_QM : List Nat := [1,64,0x80]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 0 0 7 5 3 8 0x1249 0x7fff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := []
def n48_d1 := [[ER,GO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l1 : LevelN true n48_T 1 n48_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n48_cfg (LevelN_nil true n48_T 0) rfl rfl (by decide +kernel)
def n48_x1 := toC16 n48_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len1 : 1 = n48_d1.length := by decide +kernel
def n48_d2 := [[ER,FR,GI],[AP,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l2 : LevelN true n48_T 2 n48_d2 :=
  levelStep_fast (nl := 1) (nx := n48_x1) (hintWords 2 512 [1]) n48_cfg n48_l1 n48_len1 rfl (by decide +kernel)
def n48_x2 := toC16 n48_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len2 : 2 = n48_d2.length := by decide +kernel
def n48_d3 := [[DR,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3 : LevelN true n48_T 3 n48_d3 :=
  levelStep_fast (nl := 2) (nx := n48_x2) (hintWords 4 256 [0x6c]) n48_cfg n48_l2 n48_len2 rfl (by decide +kernel)
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 1 = n48_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 4 :=
  lowSearch n48_B n48_l3 (by decide +kernel)
def n49_T : Nat := 0x2828282828282828
def n49_R : List Nat := [0,1,2]
def n49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
def n49_Z : List SliceD := []
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by simp [n49_Z]
def n49_C : List (Nat × List (Nat × Nat × Nat)) := []
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [8,32]
def n49_QM : List Nat := [1,2,4,16,64,0x80]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 0 0 63 2 6 64 65 0xfff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := []
def n49_d1 := [[DE,DF],[AP,BQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l1 : LevelN true n49_T 1 n49_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n49_cfg (LevelN_nil true n49_T 0) rfl rfl (by decide +kernel)
def n49_x1 := toC16 n49_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len1 : 2 = n49_d1.length := by decide +kernel
def n49_d2 := [[DE,DR,GI],[AP,DR,ER]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l2 : LevelN true n49_T 2 n49_d2 :=
  levelStep_fast (nl := 2) (nx := n49_x1) (hintWords 2 512 [2]) n49_cfg n49_l1 n49_len1 rfl (by decide +kernel)
def n49_x2 := toC16 n49_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len2 : 2 = n49_d2.length := by decide +kernel
def n49_d3 := [[DR,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3 : LevelN true n49_T 3 n49_d3 :=
  levelStep_fast (nl := 2) (nx := n49_x2) (hintWords 4 256 [0x6c]) n49_cfg n49_l2 n49_len2 rfl (by decide +kernel)
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 1 = n49_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 4 :=
  lowSearch n49_B n49_l3 (by decide +kernel)
def n50_T : Nat := 0x9a9a9a9a9a9a9a9a
def n50_R : List Nat := [0,1,2]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
def n50_Z : List SliceD := []
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by simp [n50_Z]
def n50_C : List (Nat × List (Nat × Nat × Nat)) := []
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,8,16,0x80]
def n50_QM : List Nat := [1,4,32,64]
def n50_C16 := toC16 n50_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 0 0 15 4 4 16 0x1111 0xffff n50_PM n50_QM n50_C16 [] := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_h : List Nat := []
def n50_d1 := [[BV,DR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l1 : LevelN true n50_T 1 n50_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n50_cfg (LevelN_nil true n50_T 0) rfl rfl (by decide +kernel)
def n50_x1 := toC16 n50_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len1 : 1 = n50_d1.length := by decide +kernel
def n50_d2 := [[DR,EI,GI],[DR,ER,HQ],[BV,DR,ER],[BV,DR,GI],[BV,DR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l2 : LevelN true n50_T 2 n50_d2 :=
  levelStep_fast (nl := 1) (nx := n50_x1) (hintWords 2 512 [0]) n50_cfg n50_l1 n50_len1 rfl (by decide +kernel)
def n50_x2 := toC16 n50_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len2 : 5 = n50_d2.length := by decide +kernel
def n50_d3 := [[DR,ER,GI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3 : LevelN true n50_T 3 n50_d3 :=
  levelStep_fast (nl := 5) (nx := n50_x2) (hintWords 8 170 [0x4688]) n50_cfg n50_l2 n50_len2 rfl (by decide +kernel)
def n50_x3 := toC16 n50_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len3 : 1 = n50_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 4 :=
  lowSearch n50_B n50_l3 (by decide +kernel)
def n51_T : Nat := 0xa9aca9aca9aca9ac
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n51_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n51_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0xf0f,4,[1,0,3],false) :=
  mkSlice (w := 0) n51_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n51_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s4 : SliceProp true n51_R n51_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n51_B n21_B n21_L (by decide +kernel)
def n51_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[1,0,3],false),(0xff,3,[0,1,2],false),(0xff00,4,[1,2,0],true)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
  · exact n51_s4
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[2,3,5,7,8,11,13,15],[0,1,4,6,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [4,8,32,0x80,0x100,0x800,0x2000,0x8000]
def n51_QM : List Nat := [1,2,16,64,0x200,0x400,0x1000,0x4000]
def n51_C16 := toC16 n51_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n51_PM n51_QM n51_C16 [] := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_h : List Nat := [0,2,1,4,3]
def n51_d5 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5 : LevelN true n51_T 5 n51_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x19921291493481001000000]) n51_cfg (LevelN_nil true n51_T 4) rfl rfl (by decide +kernel)
def n51_x5 := toC16 n51_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len5 : 1 = n51_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 6 :=
  lowSearch n51_B n51_l5 (by decide +kernel)
def n52_T : Nat := 0xae40ae40ae40ae4
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n52_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0xcccc,4,[3,2,0],true) :=
  mkSlice (w := 2) n52_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n52_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s3 : SliceProp true n52_R n52_T (0xff,3,[2,1,0],false) :=
  mkSlice (w := 0) n52_B n3_B n3_L (by decide +kernel)
def n52_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,4,[3,2,0],true),(0xf0f,4,[0,3,1],false),(0xff,3,[2,1,0],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
  · exact n52_s3
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[]),(1,[(3,1,2)]),(0,[(2,0,1)]),(0,[(2,0,2),(2,0,1)]),(0,[(2,0,2)])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[[]],[2,5,6,7,9,11],[0,1,3,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [4,32,64,0x80,0x200,0x800]
def n52_QM : List Nat := [1,2,8,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n52_PM n52_QM n52_C16 [] := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_h : List Nat := [0,2,4,1,5,3,6,7]
def n52_d3 := [[AP,ER,HV,II],[O,AP,ER,HV],[BB,DR,ER,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3 : LevelN true n52_T 3 n52_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1a4]) n52_cfg (LevelN_nil true n52_T 2) rfl rfl (by decide +kernel)
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 3 = n52_d3.length := by decide +kernel
def n52_d4 := [[AP,DR,ER,HV],[DR,ER,GI,HV,II],[O,DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4 : LevelN true n52_T 4 n52_d4 :=
  levelStep_fast (nl := 3) (nx := n52_x3) (hintWords 16 128 [0x7923a02385498554545400]) n52_cfg n52_l3 n52_len3 rfl (by decide +kernel)
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 3 = n52_d4.length := by decide +kernel
def n52_d5 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5 : LevelN true n52_T 5 n52_d5 :=
  levelStep_fast (nl := 3) (nx := n52_x4) (hintWords 16 128 [0x100112232100001a91080000222322]) n52_cfg n52_l4 n52_len4 rfl (by decide +kernel)
def n52_x5 := toC16 n52_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len5 : 1 = n52_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 6 :=
  lowSearch n52_B n52_l5 (by decide +kernel)
def n53_T : Nat := 0x2ec02ec02ec02ec
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n53_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n53_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n53_B n4_B n4_L (by decide +kernel)
def n53_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n53_s0
  · exact n53_s1
  · exact n53_s2
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [4,8,32,64,0x80,0x200]
def n53_QM : List Nat := [1,2,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n53_PM n53_QM n53_C16 [] := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_h : List Nat := [0,2,1]
def n53_d5 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5 : LevelN true n53_T 5 n53_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xaa55a9a00000100]) n53_cfg (LevelN_nil true n53_T 4) rfl rfl (by decide +kernel)
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 1 = n53_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 6 :=
  lowSearch n53_B n53_l5 (by decide +kernel)
def n54_T : Nat := 0xeac2eac2eac2eac2
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n54_B n47_B n47_L (by decide +kernel)
def n54_Z : List SliceD := [(0xaaaa,4,[1,2,3],true)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,6,7,9,11,13,14,15],[0,2,3,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n54_QM : List Nat := [1,4,8,16,32,0x100,0x400,0x1000]
def n54_C16 := toC16 n54_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n54_PM n54_QM n54_C16 [] := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_h : List Nat := [0]
def n54_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4 : LevelN true n54_T 4 n54_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 1 = n54_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 5 :=
  lowSearch n54_B n54_l4 (by decide +kernel)
def n55_T : Nat := 0x2eeac4002eeac4
def n55_R : List Nat := [0,1,2,3,4]
def n55_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n55_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n55_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0x3030303,4,[0,3,4],false) :=
  mkSlice (w := 0) n55_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s3 : SliceProp true n55_R n55_T (0xcccccccc,6,[4,3,2,0],true) :=
  mkSlice (w := 2) n55_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s4 : SliceProp true n55_R n55_T (0xf0f0f0f,6,[0,1,4,3],false) :=
  mkSlice (w := 0) n55_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s5 : SliceProp true n55_R n55_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n55_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s6 : SliceProp true n55_R n55_T (0xff00ff,7,[0,1,4,2],false) :=
  mkSlice (w := 0) n55_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s7 : SliceProp true n55_R n55_T (0xffff,5,[1,0,3,2],false) :=
  mkSlice (w := 0) n55_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s8 : SliceProp true n55_R n55_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n55_B n19_B n19_L (by decide +kernel)
def n55_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x3030303,4,[0,3,4],false),(0xcccccccc,6,[4,3,2,0],true),(0xf0f0f0f,6,[0,1,4,3],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff,7,[0,1,4,2],false),(0xffff,5,[1,0,3,2],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n55_s0
  · exact n55_s1
  · exact n55_s2
  · exact n55_s3
  · exact n55_s4
  · exact n55_s5
  · exact n55_s6
  · exact n55_s7
  · exact n55_s8
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[(0,0,3)]),(7,[(2,0,3)]),(0,[]),(5,[(1,0,1)]),(5,[(3,0,1)]),(5,[]),(8,[]),(7,[]),(2,[]),(1,[]),(3,[]),(6,[]),(6,[(2,0,2)]),(4,[]),(5,[(0,0,1)]),(6,[(0,0,1)]),(6,[(0,0,1),(1,2,4)]),(6,[(3,0,1)]),(3,[(3,0,3)]),(6,[(3,0,1),(1,2,4)]),(1,[(0,0,1)]),(6,[(0,1,3),(3,0,1)]),(6,[(3,0,1),(0,1,3)]),(6,[(0,0,2)]),(5,[(0,0,3)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(6,[(0,1,3),(0,0,2)]),(6,[(0,1,3)]),(2,[(0,0,2)]),(3,[(0,0,3)]),(6,[(0,0,2),(0,1,3)]),(5,[(2,0,3)]),(6,[(2,1,3),(0,0,2)]),(6,[(2,1,3)]),(1,[(2,0,1)]),(3,[(1,0,3)]),(5,[(1,0,3)]),(6,[(1,0,2)]),(4,[(1,0,2)]),(6,[(0,1,3),(1,0,2)]),(6,[(2,1,3),(1,0,2)]),(4,[(2,0,2),(1,1,4)]),(6,[(0,1,3),(2,0,2)]),(6,[(2,0,2),(0,1,3)]),(2,[(2,0,2)]),(6,[(2,1,3),(2,0,2)]),(6,[(2,0,2),(2,1,3)]),(6,[(2,0,2),(0,1,2)]),(6,[(2,0,2),(2,1,2)]),(6,[(3,0,2)]),(5,[(3,0,3)]),(4,[(3,0,2)]),(6,[(0,1,3),(3,0,2)]),(3,[(2,0,3)]),(6,[(3,0,2),(0,1,3)]),(6,[(2,1,3),(3,0,2)]),(5,[(0,1,3),(1,0,4)]),(6,[(0,1,2),(2,0,4)]),(5,[(0,1,3),(2,0,4)]),(5,[(0,1,3)]),(6,[(0,1,2)]),(6,[(2,1,2),(2,0,4)]),(5,[(2,1,3),(2,0,4)]),(5,[(2,1,3)]),(6,[(2,1,2)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[[]],[2,6,7,9,11,13,14,15,17,18,19,21],[0,1,3,4,5,8,10,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [4,64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def n55_QM : List Nat := [1,2,8,16,32,0x100,0x400,0x1000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n55_C16 := toC16 n55_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 66 66 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n55_PM n55_QM n55_C16 [] := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_h : List Nat := [7,8,9,2,6,20,5,10,0,1,11,45,13,32,26,37,18,28,35,34,4,25,29,12,24,51,39,52,14,64,36]
def n55_d5 := [[F,DR,EI,EP,HV,IP],[F,DR,EQ,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l5 : LevelN true n55_T 5 n55_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 85 [0x752a]) n55_cfg (LevelN_nil true n55_T 4) rfl rfl (by decide +kernel)
def n55_x5 := toC16 n55_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len5 : 2 = n55_d5.length := by decide +kernel
def n55_d6 := [[DR,ER,GI,HV,IP,IV],[DR,ER,GI,HV,IP,IS],[CF,DR,EI,HV,IP],[DN,DR,EI,ER,HV,IP],[AR,DN,DR,ER,HV,IP],[G,DN,DR,ER,GI,HV],[DR,EI,ER,HV,IP,IY],[AR,DR,ER,HV,IP,IY],[F,DR,EP,ER,GI,HV,IP],[F,DR,EI,ER,HV,IP],[F,AR,DR,ER,HV,IP],[F,DR,EO,ER,GI,HV],[F,G,DR,ER,GI,HV],[CT,DR,EI,ER,HV,IP],[AR,CT,DR,ER,HV,IP],[ER,FP,GI,HV,IP],[BR,DR,ER,GI,HV,IP],[BR,ER,GI,HV,IP],[DQ,DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6 : LevelN true n55_T 6 n55_d6 :=
  levelStep_fast (nl := 2) (nx := n55_x5) (hintZip n55_h 583 (hintWords 32 102 [0x3fff84210842108425294a5294a5094a5294a5294a5f94a5350c5294a5213e4228c42048100c81204300844320c4408863f908a31081010822042100c8318c21,0xa1d69ef42105417e52f8a52e8b6fdac0b1096b0002102d64a529925334fd2149d2d4a708c24d84d91ffd915aa708420a52d6a84451f4042841ce8405154391f,0x29499ad32d7f82d6e735a82951ff9610815ce2963ffc421f9ce78042e7050827c8018c4319e4dfca533ca414a5324cbf2f49e6798af7bcaef94b1394a1ffb45,0x3fbda7282a1052eca84451f405074051b4150b82d7ffad6b200842088422c80210822116b58084ffd6b0004012d60f800b5a6524fff0835ae6b5af94fff984e7,0x7f1fc611fc61184601906a1fc61198611fc63180000000007c3f080400000210842ffc4000001084210ffe108842126494a5334fd210a5273a52f4a3293653f,0x108c83f84601906a1fc61198601fc63180000000007c3f08000004210843ff84201807f1fc611fc611846108060]) (hintWords 128 73 [0x1fbe06eddbb76e9d3b74e9dba06e5cb972e5cb86ed9ab162c18435ebd72e58b162b570a12952a14283c84f9e3658b162c54990])) n55_cfg n55_l5 n55_len5 rfl (by decide +kernel)
def n55_x6 := toC16 n55_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len6 : 19 = n55_d6.length := by decide +kernel
def n55_d7 := [[DE,DR,ER,GI,HV,IP],[CF,DR,ER,GI,HV,IP],[DN,DR,ER,GI,HV,IP],[DR,ER,GI,HV,IP,IY],[F,DR,ER,GI,HV,IP],[CT,DR,ER,GI,HV,IP],[DR,EI,ER,HV,IP],[AR,DR,ER,HV,IP],[DR,EO,ER,GI,HV,IP],[G,DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l7 : LevelN true n55_T 7 n55_d7 :=
  levelStep_fast (nl := 19) (nx := n55_x6) (hintZip n55_h 717 (hintWords 32 102 [0x5f1004a1085f1084111a86a08411084217fffff03c0f03c08421084210843ce042218862188621f062104611080108fe100d4108fe108c2130cdc08c4211c23,0xc020086218878188621800050003f800308003300030800338003b807fffff40d0340d02108421084e108421a53e1084421084210854a08221084210042,0x4450804200cf110c408804201fa7e8e21104408804203dff7f5f7bffa00000008801005f1084213de217842108000001500000c571507c00003ffffebfc63f5,0x10000700002000042000e211c06b9ae07c84f821785ddf6b7ee0080220062b8ee21886d18a038086211157b8ef750c2e30ccd08c3f38cf008c0018ae4f8844,0xf109ce1605816302c604c637ffffc6318fc2739c216318c080000000006779d800007ffffeff9cff60100000004210859c8842108000280007c000040001800,0x3e10800050000f8000080003000008000f800007ffff87ff084210801f07c1f0080004e7399c2709c270fffffce73984e7098c6318c6330c6318c68c631384e1,0x2101d0f420080240002109c21087bd0841f213e0fffff0f7a1084213848a0849f0848109886e8480003e1110410900000000003e1f840000001004210843f,0x84]) (hintWords 128 73 [0x13a3c183060c1a8f1e3c78f66bd7af5ebc794e951a1324c69f2e44588d993665427b29d3664b949932693213473c5cf178d14b9122448c4864478f1e3e10f])) n55_cfg n55_l6 n55_len6 rfl (by decide +kernel)
def n55_x7 := toC16 n55_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len7 : 10 = n55_d7.length := by decide +kernel
def n55_d8 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l8 : LevelN true n55_T 8 n55_d8 :=
  levelStep_fast (nl := 10) (nx := n55_x7) (hintWords 128 73 [0x58b162c28d0a3428d0a3454b152850b142c6c90a1640d8f1a2c4162c58b1a1428d8628542]) n55_cfg n55_l7 n55_len7 rfl (by decide +kernel)
def n55_x8 := toC16 n55_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len8 : 1 = n55_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 9 :=
  lowSearch n55_B n55_l8 (by decide +kernel)
def n56_T : Nat := 0x388038803880388
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n56_B n14_B n14_L (by decide +kernel)
def n56_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n56_s0
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [8,0x80,0x100,0x200]
def n56_QM : List Nat := [1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n56_C16 := toC16 n56_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n56_PM n56_QM n56_C16 [] := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_h : List Nat := [0,1,2,3,4]
def n56_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4 : LevelN true n56_T 4 n56_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n56_cfg (LevelN_nil true n56_T 3) rfl rfl (by decide +kernel)
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 1 = n56_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 5 :=
  lowSearch n56_B n56_l4 (by decide +kernel)
def n57_T : Nat := 0x3ee03ee03ee03ee
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n57_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s1 : SliceProp true n57_R n57_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n57_B n48_B n48_L (by decide +kernel)
def n57_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n57_s0
  · exact n57_s1
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200]
def n57_QM : List Nat := [1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n57_C16 := toC16 n57_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n57_PM n57_QM n57_C16 [] := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_h : List Nat := [0,3,1,2]
def n57_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4 : LevelN true n57_T 4 n57_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xf090]) n57_cfg (LevelN_nil true n57_T 3) rfl rfl (by decide +kernel)
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 1 = n57_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 5 :=
  lowSearch n57_B n57_l4 (by decide +kernel)
def n58_T : Nat := 0x3efe3efe3efe3efe
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n58_B n44_B n44_L (by decide +kernel)
def n58_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n58_s0
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n58_QM : List Nat := [1,0x100,0x4000,0x8000]
def n58_C16 := toC16 n58_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 5 5 15 12 4 16 0x111111111111 0xffffffffffff n58_PM n58_QM n58_C16 [] := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_h : List Nat := [0,1,2,3,4]
def n58_d4 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4 : LevelN true n58_T 4 n58_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n58_cfg (LevelN_nil true n58_T 3) rfl rfl (by decide +kernel)
def n58_x4 := toC16 n58_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len4 : 1 = n58_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 5 :=
  lowSearch n58_B n58_l4 (by decide +kernel)
def n59_T : Nat := 0x3feaee003feaee
def n59_R : List Nat := [0,1,2,3,4]
def n59_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n59_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s1 : SliceProp true n59_R n59_T (0x3030303,3,[0,4,3],false) :=
  mkSlice (w := 0) n59_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s2 : SliceProp true n59_R n59_T (0xcccccccc,4,[4,3,2,0],true) :=
  mkSlice (w := 2) n59_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s3 : SliceProp true n59_R n59_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n59_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s4 : SliceProp true n59_R n59_T (0xff00ff,5,[0,1,4,2],false) :=
  mkSlice (w := 0) n59_B n58_B n58_L (by decide +kernel)
def n59_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0x3030303,3,[0,4,3],false),(0xcccccccc,4,[4,3,2,0],true),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[0,1,4,2],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n59_s0
  · exact n59_s1
  · exact n59_s2
  · exact n59_s3
  · exact n59_s4
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(4,[]),(0,[]),(0,[(0,0,1)])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[1,2,3,5,6,7,9,11,13,14,15,16,17,18,19,20,21],[0,4,8,10,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n59_QM : List Nat := [1,16,0x100,0x400,0x1000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n59_C16 := toC16 n59_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 6 6 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n59_PM n59_QM n59_C16 [] := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_h : List Nat := [0,3,2,4,1,5]
def n59_d6 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l6 : LevelN true n59_T 6 n59_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x6db410410208618080a249246db090048]) n59_cfg (LevelN_nil true n59_T 5) rfl rfl (by decide +kernel)
def n59_x6 := toC16 n59_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len6 : 1 = n59_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 7 :=
  lowSearch n59_B n59_l6 (by decide +kernel)
def n60_T : Nat := 0x3aa03aa03aa03aa
def n60_R : List Nat := [0,1,2,3]
def n60_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n60_B n2_B n2_L (by decide +kernel)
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n60_PM n60_QM n60_C16 [] := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_h : List Nat := [0]
def n60_d3 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l3 : LevelN true n60_T 3 n60_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n60_cfg (LevelN_nil true n60_T 2) rfl rfl (by decide +kernel)
def n60_x3 := toC16 n60_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len3 : 1 = n60_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 4 :=
  lowSearch n60_B n60_l3 (by decide +kernel)
def n61_T : Nat := 0x2ce02ce02ce02ce
def n61_R : List Nat := [0,1,2,3]
def n61_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n61_B n3_B n3_L (by decide +kernel)
def n61_Z : List SliceD := [(0xaaaa,3,[3,2,1],true)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n61_s0
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [2,4,8,64,0x80,0x200]
def n61_QM : List Nat := [1,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n61_C16 := toC16 n61_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n61_PM n61_QM n61_C16 [] := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_h : List Nat := [0]
def n61_d3 := [[DR,ER,GI,HV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l3 : LevelN true n61_T 3 n61_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n61_cfg (LevelN_nil true n61_T 2) rfl rfl (by decide +kernel)
def n61_x3 := toC16 n61_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len3 : 1 = n61_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 4 :=
  lowSearch n61_B n61_l3 (by decide +kernel)
def n62_T : Nat := 0xfa2a2000fa2a2
def n62_R : List Nat := [0,1,2,3,4]
def n62_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,16,24),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n62_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n62_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xf0f0f0f,4,[0,4,1,3],false) :=
  mkSlice (w := 0) n62_B n61_B n61_L (by decide +kernel)
def n62_Z : List SliceD := [(0x33333333,4,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,4,[0,4,1,3],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,3)]),(1,[(2,0,3)]),(2,[]),(1,[(0,2,3)]),(1,[(3,2,3)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[],[1,5,7,9,13,15,16,17,18,19],[0,2,3,4,6,8,10,11,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [2,32,0x80,0x200,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000]
def n62_QM : List Nat := [1,4,8,16,64,0x100,0x400,0x800,0x1000,0x4000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n62_C16 := toC16 n62_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 7 7 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n62_PM n62_QM n62_C16 [] := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_h : List Nat := [0,4,1,2,3,5,6]
def n62_d5 := [[DR,ER,GI,HV,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5 : LevelN true n62_T 5 n62_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xd64044688]) n62_cfg (LevelN_nil true n62_T 4) rfl rfl (by decide +kernel)
def n62_x5 := toC16 n62_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len5 : 1 = n62_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 6 :=
  lowSearch n62_B n62_l5 (by decide +kernel)
def n63_T : Nat := 0xf580f5d58584c4c
def n63_R : List Nat := [0,1,2,3,4,5]
def n63_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,33,41),(4,2,18),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x5555555555555555,8,[1,4,5,2,3],false) :=
  mkSlice (w := 0) n63_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0x3333333333333333,8,[4,5,3,0,2],false) :=
  mkSlice (w := 0) n63_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0xcccccccccccccccc,6,[2,0,3,5,4],true) :=
  mkSlice (w := 2) n63_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s3 : SliceProp true n63_R n63_T (0xf0f0f0f0f0f0f0f,6,[1,5,3,0,4],false) :=
  mkSlice (w := 0) n63_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s4 : SliceProp true n63_R n63_T (0xf0f0f0f0f0f0f0f0,5,[1,4,5,3,0],false) :=
  mkSlice (w := 4) n63_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s5 : SliceProp true n63_R n63_T (0xff00ff00ff00ff,8,[1,5,4,2,0],false) :=
  mkSlice (w := 0) n63_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s6 : SliceProp true n63_R n63_T (0xffff0000ffff,7,[1,5,3,0,2],false) :=
  mkSlice (w := 0) n63_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s7 : SliceProp true n63_R n63_T (0xffff0000ffff0000,7,[1,3,5,0,2],false) :=
  mkSlice (w := 16) n63_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s8 : SliceProp true n63_R n63_T (0xff00ff,6,[1,4,2,0],false) :=
  mkSlice (w := 0) n63_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s9 : SliceProp true n63_R n63_T (0x9999999999999999,8,[4,5,3,0,2],false) :=
  mkEqSlice (src := 0) (dst := 1) n63_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s10 : SliceProp true n63_R n63_T (0x1111111111111111,7,[4,5,2,3],false) :=
  mkSlice (w := 0) n63_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s11 : SliceProp true n63_R n63_T (0x4444444444444444,5,[3,5,2,4],true) :=
  mkSlice (w := 2) n63_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s12 : SliceProp true n63_R n63_T (0x505050505050505,4,[5,3,1,4],false) :=
  mkSlice (w := 0) n63_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s13 : SliceProp true n63_R n63_T (0x5050505050505050,4,[1,4,5,3],false) :=
  mkSlice (w := 4) n63_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s14 : SliceProp true n63_R n63_T (0x55005500550055,4,[2,1,5,4],false) :=
  mkSlice (w := 0) n63_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s15 : SliceProp true n63_R n63_T (0x5500550055005500,6,[1,4,5,2],false) :=
  mkSlice (w := 8) n63_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s16 : SliceProp true n63_R n63_T (0xaaaa5555aaaa5555,7,[1,5,3,0,2],false) :=
  mkEqSlice (src := 0) (dst := 4) n63_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s17 : SliceProp true n63_R n63_T (0x555500005555,4,[1,5,2,3],false) :=
  mkSlice (w := 0) n63_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s18 : SliceProp true n63_R n63_T (0x1111000011110000,4,[2,3,5],false) :=
  mkSlice (w := 16) n63_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s19 : SliceProp true n63_R n63_T (0xaaaaaaaa55555555,8,[1,3,4,2,0],false) :=
  mkEqSlice (src := 0) (dst := 5) n63_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s20 : SliceProp true n63_R n63_T (0x550055,3,[2,1,4],false) :=
  mkSlice (w := 0) n63_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s21 : SliceProp true n63_R n63_T (0x1111111100000000,4,[2,3,4],true) :=
  mkSlice (w := 32) n63_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s22 : SliceProp true n63_R n63_T (0xc3c3c3c3c3c3c3c3,7,[4,5,3,0,1],false) :=
  mkEqSlice (src := 1) (dst := 2) n63_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s23 : SliceProp true n63_R n63_T (0x3030303030303030,4,[4,5,3,0],false) :=
  mkSlice (w := 4) n63_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s24 : SliceProp true n63_R n63_T (0x33003300330033,4,[2,5,4,0],false) :=
  mkSlice (w := 0) n63_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s25 : SliceProp true n63_R n63_T (0xcc00cc,4,[0,2,4],true) :=
  mkSlice (w := 2) n63_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s26 : SliceProp true n63_R n63_T (0x3300330033003300,5,[4,5,0,2],false) :=
  mkSlice (w := 8) n63_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s27 : SliceProp true n63_R n63_T (0xcc00cc00cc00cc00,5,[2,0,5,4],true) :=
  mkSlice (w := 10) n63_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s28 : SliceProp true n63_R n63_T (0xcccc3333cccc3333,9,[1,5,3,0,2],false) :=
  mkEqSlice (src := 1) (dst := 4) n63_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s29 : SliceProp true n63_R n63_T (0x333300003333,4,[5,3,0,2],false) :=
  mkSlice (w := 0) n63_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s30 : SliceProp true n63_R n63_T (0x3333000033330000,5,[3,5,0,2],false) :=
  mkSlice (w := 16) n63_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s31 : SliceProp true n63_R n63_T (0xcccc0000cccc0000,5,[3,5,0,2],false) :=
  mkSlice (w := 18) n63_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s32 : SliceProp true n63_R n63_T (0x3333333300000000,5,[2,0,4,3],true) :=
  mkSlice (w := 32) n63_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s33 : SliceProp true n63_R n63_T (0xcccccccc00000000,5,[2,0,3,4],true) :=
  mkSlice (w := 34) n63_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s34 : SliceProp true n63_R n63_T (0xf000f000f000f,4,[1,0,5,4],false) :=
  mkSlice (w := 0) n63_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s35 : SliceProp true n63_R n63_T (0xf0f00f0ff0f00f0f,7,[1,5,3,0,2],false) :=
  mkEqSlice (src := 2) (dst := 4) n63_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s36 : SliceProp true n63_R n63_T (0xf0f00000f0f0,4,[1,5,3,0],false) :=
  mkSlice (w := 4) n63_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s37 : SliceProp true n63_R n63_T (0xf0f0f0f00f0f0f0f,6,[1,4,0,3,2],false) :=
  mkEqSlice (src := 2) (dst := 5) n63_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s38 : SliceProp true n63_R n63_T (0xf0f0f0f00000000,4,[4,0,1,3],true) :=
  mkSlice (w := 32) n63_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s39 : SliceProp true n63_R n63_T (0xff000000ff,4,[1,5,2,0],false) :=
  mkSlice (w := 0) n63_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s40 : SliceProp true n63_R n63_T (0xff000000ff00,4,[1,5,0,2],false) :=
  mkSlice (w := 8) n63_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s41 : SliceProp true n63_R n63_T (0xff0000,4,[1,2,0],false) :=
  mkSlice (w := 16) n63_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s42 : SliceProp true n63_R n63_T (0xff000000ff000000,6,[1,5,0,2],false) :=
  mkSlice (w := 24) n63_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s43 : SliceProp true n63_R n63_T (0xff00ff00,6,[1,4,2,0],false) :=
  mkSlice (w := 8) n63_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s44 : SliceProp true n63_R n63_T (0xff00ff00000000,5,[0,2,4,1],true) :=
  mkSlice (w := 32) n63_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s45 : SliceProp true n63_R n63_T (0xffff00000000,4,[2,0,3,1],true) :=
  mkSlice (w := 32) n63_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s46 : SliceProp true n63_R n63_T (0xffff000000000000,6,[1,3,0,2],false) :=
  mkSlice (w := 48) n63_B n33_B n33_L (by decide +kernel)
def n63_Z : List SliceD := [(0x5555555555555555,8,[1,4,5,2,3],false),(0x3333333333333333,8,[4,5,3,0,2],false),(0xcccccccccccccccc,6,[2,0,3,5,4],true),(0xf0f0f0f0f0f0f0f,6,[1,5,3,0,4],false),(0xf0f0f0f0f0f0f0f0,5,[1,4,5,3,0],false),(0xff00ff00ff00ff,8,[1,5,4,2,0],false),(0xffff0000ffff,7,[1,5,3,0,2],false),(0xffff0000ffff0000,7,[1,3,5,0,2],false),(0xff00ff,6,[1,4,2,0],false),(0x9999999999999999,8,[4,5,3,0,2],false),(0x1111111111111111,7,[4,5,2,3],false),(0x4444444444444444,5,[3,5,2,4],true),(0x505050505050505,4,[5,3,1,4],false),(0x5050505050505050,4,[1,4,5,3],false),(0x55005500550055,4,[2,1,5,4],false),(0x5500550055005500,6,[1,4,5,2],false),(0xaaaa5555aaaa5555,7,[1,5,3,0,2],false),(0x555500005555,4,[1,5,2,3],false),(0x1111000011110000,4,[2,3,5],false),(0xaaaaaaaa55555555,8,[1,3,4,2,0],false),(0x550055,3,[2,1,4],false),(0x1111111100000000,4,[2,3,4],true),(0xc3c3c3c3c3c3c3c3,7,[4,5,3,0,1],false),(0x3030303030303030,4,[4,5,3,0],false),(0x33003300330033,4,[2,5,4,0],false),(0xcc00cc,4,[0,2,4],true),(0x3300330033003300,5,[4,5,0,2],false),(0xcc00cc00cc00cc00,5,[2,0,5,4],true),(0xcccc3333cccc3333,9,[1,5,3,0,2],false),(0x333300003333,4,[5,3,0,2],false),(0x3333000033330000,5,[3,5,0,2],false),(0xcccc0000cccc0000,5,[3,5,0,2],false),(0x3333333300000000,5,[2,0,4,3],true),(0xcccccccc00000000,5,[2,0,3,4],true),(0xf000f000f000f,4,[1,0,5,4],false),(0xf0f00f0ff0f00f0f,7,[1,5,3,0,2],false),(0xf0f00000f0f0,4,[1,5,3,0],false),(0xf0f0f0f00f0f0f0f,6,[1,4,0,3,2],false),(0xf0f0f0f00000000,4,[4,0,1,3],true),(0xff000000ff,4,[1,5,2,0],false),(0xff000000ff00,4,[1,5,0,2],false),(0xff0000,4,[1,2,0],false),(0xff000000ff000000,6,[1,5,0,2],false),(0xff00ff00,6,[1,4,2,0],false),(0xff00ff00000000,5,[0,2,4,1],true),(0xffff00000000,4,[2,0,3,1],true),(0xffff000000000000,6,[1,3,0,2],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
  · exact n63_s3
  · exact n63_s4
  · exact n63_s5
  · exact n63_s6
  · exact n63_s7
  · exact n63_s8
  · exact n63_s9
  · exact n63_s10
  · exact n63_s11
  · exact n63_s12
  · exact n63_s13
  · exact n63_s14
  · exact n63_s15
  · exact n63_s16
  · exact n63_s17
  · exact n63_s18
  · exact n63_s19
  · exact n63_s20
  · exact n63_s21
  · exact n63_s22
  · exact n63_s23
  · exact n63_s24
  · exact n63_s25
  · exact n63_s26
  · exact n63_s27
  · exact n63_s28
  · exact n63_s29
  · exact n63_s30
  · exact n63_s31
  · exact n63_s32
  · exact n63_s33
  · exact n63_s34
  · exact n63_s35
  · exact n63_s36
  · exact n63_s37
  · exact n63_s38
  · exact n63_s39
  · exact n63_s40
  · exact n63_s41
  · exact n63_s42
  · exact n63_s43
  · exact n63_s44
  · exact n63_s45
  · exact n63_s46
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(12,[]),(14,[]),(38,[]),(2,[]),(23,[]),(4,[]),(17,[]),(30,[]),(7,[]),(20,[]),(24,[]),(29,[]),(39,[]),(32,[]),(40,[]),(27,[]),(11,[]),(15,[]),(3,[]),(44,[]),(6,[]),(21,[]),(25,[]),(46,[]),(42,[]),(0,[]),(9,[]),(19,[]),(1,[]),(8,[]),(5,[]),(7,[(3,1,2)]),(6,[(2,1,2)]),(10,[]),(13,[]),(34,[]),(36,[]),(10,[(0,1,3)]),(1,[(1,3,4)]),(5,[(1,3,4)]),(28,[(1,3,4)]),(18,[]),(42,[(1,2,3)]),(8,[(1,2,3)]),(28,[(1,3,4),(0,1,2)]),(46,[(2,2,3)]),(7,[(0,1,2)]),(28,[(2,1,2),(1,3,4)]),(42,[(2,2,3)]),(46,[(1,2,3)]),(7,[(1,3,4)]),(0,[(0,1,3)]),(41,[]),(45,[]),(30,[(0,0,1)]),(30,[(3,0,1)]),(7,[(0,2,4),(1,0,5)]),(6,[(0,1,4),(1,0,5)]),(33,[]),(33,[(1,0,3)]),(42,[(0,1,3)]),(7,[(0,2,4)]),(6,[(0,1,4)]),(42,[(1,1,3)]),(42,[(3,1,3)]),(7,[(3,2,4)]),(37,[]),(42,[(2,1,3),(1,2,4)]),(42,[(2,1,3)]),(21,[(1,0,2)]),(0,[(2,1,3)]),(18,[(0,1,2)]),(18,[(3,1,2)]),(31,[]),(15,[(0,2,3)]),(19,[(2,3,4)]),(0,[(2,2,3)]),(15,[(1,2,3)]),(15,[(3,2,3)]),(15,[(2,2,3)]),(0,[(0,2,4)]),(6,[(0,1,2)]),(5,[(1,3,4),(1,1,2)]),(7,[(1,3,4),(0,1,2)]),(11,[(0,0,1)]),(7,[(0,1,2),(2,3,4)]),(5,[(1,1,2),(1,3,4)]),(7,[(0,1,2),(1,3,4)]),(7,[(0,1,2),(3,3,4)]),(10,[(2,1,3)]),(6,[(3,3,4)]),(7,[(2,3,4)]),(7,[(3,3,4)]),(1,[(3,3,4)]),(5,[(2,3,4)]),(42,[(3,2,3)]),(46,[(3,2,3)]),(8,[(2,2,3)]),(10,[(2,0,2)]),(46,[(0,2,3)]),(42,[(0,2,3)]),(5,[(1,1,2),(2,3,4)]),(5,[(2,3,4),(1,1,2)]),(7,[(3,3,4),(0,1,2)]),(26,[]),(43,[]),(1,[(1,0,3)]),(28,[(1,0,3)]),(28,[(1,0,3),(3,4,5)]),(21,[(3,0,2)]),(7,[(1,0,4)]),(5,[(1,2,4)]),(27,[(1,1,3)]),(25,[(1,0,2)]),(13,[(1,0,1)]),(11,[(3,2,3)]),(46,[(1,0,3)]),(42,[(1,0,3)]),(33,[(1,1,3)]),(2,[(1,1,4)]),(10,[(0,0,2)]),(0,[(0,2,3)]),(7,[(2,2,4)]),(28,[]),(5,[(2,2,4),(1,3,5)]),(2,[(0,2,3)]),(7,[(2,3,4),(0,1,2)]),(2,[(3,2,3)]),(7,[(0,3,4)]),(7,[(0,3,4),(0,1,2)]),(16,[]),(1,[(2,0,3)]),(5,[(2,2,4)]),(28,[(1,0,4)]),(1,[(0,1,4)]),(2,[(3,1,4)]),(27,[(3,1,3)]),(33,[(3,1,3)]),(25,[(3,0,2)]),(1,[(2,1,4)]),(28,[(0,1,2)]),(1,[(0,1,2)]),(5,[(2,2,4),(1,1,2)]),(44,[(3,0,2)]),(31,[(0,0,1)]),(8,[(2,1,3)]),(28,[(2,1,2)]),(1,[(2,1,2)]),(32,[(3,1,2)]),(0,[(1,0,1)]),(11,[(1,2,3)]),(7,[(3,0,3)]),(15,[(1,0,1),(1,1,3)]),(7,[(3,0,3),(0,1,2)]),(46,[(3,0,2)]),(11,[(1,2,3),(0,0,1)]),(7,[(3,1,2),(3,0,3)]),(42,[(3,0,2)]),(15,[(1,0,1)]),(27,[(1,0,3),(3,1,4)]),(11,[(3,0,1)]),(5,[(2,2,4),(1,0,5)]),(0,[(1,0,1),(0,2,3)]),(0,[(1,0,1),(2,2,3)]),(0,[(2,2,3),(1,0,1)]),(0,[(1,0,1),(0,2,4)]),(15,[(1,1,3)]),(5,[(2,2,4),(2,3,5)]),(15,[(3,1,3)]),(15,[(1,1,2)]),(5,[(2,2,4),(1,1,5)]),(15,[(3,1,2)]),(10,[(0,1,2)]),(15,[(0,2,3),(1,1,4)]),(19,[(2,2,4)]),(10,[(2,1,2)]),(5,[(1,1,4)]),(19,[(0,1,4)]),(0,[(1,0,2)]),(14,[(1,1,2)]),(7,[(2,2,3),(1,0,5)]),(2,[(1,0,4)]),(2,[(0,2,3),(1,0,4)]),(27,[(3,0,3)]),(33,[(3,0,3)]),(11,[(0,0,1),(3,2,3)]),(25,[(3,1,2)]),(11,[(3,2,3),(0,0,1)]),(2,[(3,0,4),(0,2,3)]),(0,[(1,0,2),(0,1,3)]),(6,[(2,1,3),(1,0,5)]),(41,[(2,0,1)]),(46,[(3,0,2),(1,3,4)]),(10,[(0,1,3),(0,0,2)]),(10,[(0,0,2),(0,1,3)]),(42,[(2,0,1)]),(0,[(1,0,2),(2,1,3)]),(2,[(3,0,4)]),(10,[(0,1,3),(2,0,2)]),(10,[(2,0,2),(0,1,3)]),(0,[(1,0,2),(0,2,4)]),(1,[(0,0,4)]),(6,[(2,1,3)]),(7,[(2,2,3)]),(42,[(2,1,2)]),(6,[(0,1,2),(2,1,3)]),(0,[(0,2,4),(0,1,3)]),(6,[(2,1,3),(0,1,2)]),(7,[(2,2,3),(0,1,2)]),(1,[(2,0,4)]),(0,[(0,2,4),(2,1,3)]),(22,[]),(4,[(1,0,1)]),(44,[(1,1,3)]),(7,[(1,0,4),(0,1,2)]),(31,[(3,0,1)]),(6,[(3,0,4)]),(22,[(0,1,2)]),(22,[(2,1,2)]),(0,[(2,1,3),(1,0,1)]),(5,[(1,0,1)]),(0,[(0,2,4),(1,0,2)]),(6,[(3,0,1)]),(6,[(0,1,2),(3,0,1)]),(6,[(3,0,1),(0,1,2)]),(32,[(3,0,2)]),(15,[(0,1,3)]),(5,[(0,2,3),(1,4,5)]),(2,[(1,0,4),(3,1,5)]),(35,[]),(0,[(0,1,3),(0,2,4)]),(5,[(0,2,3)]),(28,[(1,0,4),(3,3,5)]),(1,[(0,0,4),(0,1,2)]),(10,[(2,1,3),(0,0,2)]),(1,[(2,1,2),(0,0,4)]),(1,[(2,0,4),(1,3,5)]),(15,[(2,1,3)]),(5,[(2,2,3),(1,4,5)]),(0,[(2,1,3),(0,2,3)]),(0,[(2,1,3),(0,2,4)]),(30,[(3,2,3),(0,0,1)]),(10,[(2,1,3),(2,0,2)]),(30,[(3,2,3)]),(27,[(1,2,3)]),(5,[(2,2,3)]),(1,[(2,0,4),(0,1,4)]),(1,[(2,0,4),(0,1,2)]),(5,[(1,1,2),(2,2,3)]),(5,[(2,2,3),(1,1,2)]),(2,[(0,2,3),(3,0,4)]),(27,[(3,0,3),(1,1,2)]),(44,[(3,1,2)]),(1,[(2,1,2),(2,0,4)]),(10,[(0,1,2),(2,0,4)]),(0,[(0,2,3),(2,1,5)]),(1,[(0,1,4),(2,0,5)]),(7,[(2,1,4)]),(46,[(2,1,3)]),(7,[(0,1,4)]),(7,[(2,1,2)]),(5,[(1,1,2)]),(44,[(2,0,3)]),(5,[(1,1,2),(3,4,5)]),(0,[(0,1,2)]),(1,[(0,0,1)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[[]],[2,3,6,10,11,14,19,20,22,27,28,30,32,34,35,36,38,40,41,42,43,51,52,54,56,57,58,59],[0,1,4,5,7,8,9,12,13,15,16,17,18,21,23,24,25,26,29,31,33,37,39,44,45,46,47,48,49,50,53,55,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [4,8,64,0x400,0x800,0x4000,0x80000,0x100000,0x400000,0x8000000,0x10000000,0x40000000,0x100000000,0x400000000,0x800000000,0x1000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x8000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000]
def n63_QM : List Nat := [1,2,16,32,0x80,0x100,0x200,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x200000,0x800000,0x1000000,0x2000000,0x4000000,0x20000000,0x80000000,0x200000000,0x2000000000,0x8000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x20000000000000,0x80000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n63_C16 := toC16 n63_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 266 266 68719476735 28 36 68719476736 0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 [] := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_h : List Nat := [0,15,34,21,5,7,3,2,13,36,24,23,9,22,8,20,4,19,58,16,17,12,73,6,18,54,0x7d,53,41,14,29]
def n63_d4 := [[AW,CT,DR,GI,HT],[CT,EZ,GI,GW,HT],[CT,EA,FE,GI,HT],[Q,ER,GI,IH,JQ],[EA,GI,IH,IK,JQ],[BA,EA,ER,HT,JQ],[CY,ER,GI,HT,IJ],[Q,CY,ER,GI,HT],[CY,EA,GI,HT,IK],[BD,CY,GI,IH,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4 : LevelN true n63_T 4 n63_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 64 [0xfb]) n63_cfg (LevelN_nil true n63_T 3) rfl rfl (by decide +kernel)
def n63_x4 := toC16 n63_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len4 : 10 = n63_d4.length := by decide +kernel
def n63_d5 := [[EA,ER,GI,HD,HT,JQ],[CY,ER,GI,HT,ID,IP],[N,CJ,ER,GI,HT,IP],[CJ,CY,GI,HT,IK,IP],[AB,CJ,CY,ER,GI,HT],[AU,DR,GI,GR,HV,JH],[DR,FG,GI,GR,HU,JH],[FG,GI,GR,HV,IH,JH],[S,DR,GI,GR,HV,JH],[X,DR,FG,GI,HV,JH],[FG,GI,GR,HT,IH,JH],[S,DR,GI,GR,HT,JH],[X,DR,FG,GI,HT,JH],[CT,EC,FG,GI,HT,JH],[AC,CT,EC,FG,GI,JH],[AV,DR,FC,GI,HT,IP],[BU,DR,FC,FH,GI,HT],[BU,DR,FH,GI,HT],[AW,DR,GI,HT,IP],[AW,DR,FX,GI,HT,IP],[BD,DR,FH,FX,GI,HT],[DR,EZ,GI,GW,HT,IP],[DR,EA,FE,GI,HT,IP],[EA,ER,GI,HT,IH,JQ],[CY,EA,ER,GI,HT],[DR,ER,GI,HT,IJ,JQ],[Q,DR,ER,GI,HT,JQ],[CM,DR,EA,ER,GI,HT],[DR,EA,GI,HT,IK,JQ],[AH,DR,EA,ER,GI,HT],[CY,DR,ER,GI,HT,IC],[BD,DR,FI,GI,HT],[BD,CY,ER,GI,HT,IH],[BD,CY,DR,GI,HT,IK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5 : LevelN true n63_T 5 n63_d5 :=
  levelStep_fast (nl := 10) (nx := n63_x4) (hintWords 512 56 [0x5cc41740e89439763588c346d1036c4a2310071b4da6d0743e1d0d04c30130b5e2ccfabf4842920bf5f9a0d0ba5e2ed74ba5d2e572b6482cd3e942391c8e47,0x1135e448051336aea20ba5e2ed74bc5e2e974b61b3e9f4b9]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_x5 := toC16 n63_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len5 : 34 = n63_d5.length := by decide +kernel
def n63_d6 := [[M,CJ,ER,GI,HD,HT,IP],[EA,ER,GI,HD,HT,IP,JH],[AC,EA,ER,GI,HD,IP,JH],[EA,ER,GI,HD,HV,JH,JQ],[BD,DR,ER,GI,HD,HT,JQ],[AO,DR,ER,GI,HV,JH],[AI,DR,ER,GI,HD,HT,JQ],[CJ,CY,ER,GI,HT,IP],[BF,DR,GI,HM,HV,JH],[DR,GI,GR,HN,HV,IP,JH],[CN,CT,ER,GI,HV,JH],[DR,FG,FS,GI,GR,HV,JH],[DR,FG,GC,GI,GR,HV,JH],[B,DR,FG,GI,GR,HV,JH],[DR,FG,GI,GR,HT,HV,JH],[DR,FG,GI,GR,HT,JH],[D,DR,FG,GI,GR,HV,JH],[AC,DR,FG,GI,GR,JH],[CT,DR,FB,FG,GI,HT,JH],[AC,CT,DR,FB,FG,GI,JH],[CT,EC,FG,GI,HV,JH],[AT,CT,DR,FG,GI,HT,JH],[AC,AT,CT,DR,FG,GI,JH],[AU,CT,DR,GI,HV,JH],[CT,CX,FG,GI,HV,JH],[CT,DR,GI,GR,HN,HV,JH],[BO,CT,DR,ER,GI,HV],[AV,DR,FC,GI,HV,IP,JH],[BU,DR,FC,FH,GI,HV,JH],[BU,DR,FH,GI,HV,JH],[DR,FC,FH,GI,HT,IP],[AV,DR,FH,GI,HT,IP],[AW,DR,GI,HV,IP,JH],[DR,FH,FX,GI,HT,IP],[BD,DR,FH,GI,HT,IP],[CV,ER,GI,GW,HV,JH],[DR,EZ,GI,GW,HV,IP,JH],[AN,DR,ER,GI,GW,HT,IP],[DR,EA,FE,GI,HV,IP,JH],[CL,DR,EA,ER,GI,HT,IP],[EA,ER,GI,GZ,HV,IP,JH],[DR,EA,GI,HN,HV,IP,JH],[DR,EA,ER,GI,HT,JQ],[CY,EA,ER,GI,HV,JH],[CM,DR,EA,ER,GI,HV,JH],[BD,CY,DR,ER,GI,HT],[BD,CE,DR,ER,GI,HT],[BD,DR,FI,GI,HV,JH],[AJ,DR,EX,GI,GZ,HV,JH],[DR,FI,GI,HT,IP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6 : LevelN true n63_T 6 n63_d6 :=
  levelStep_fast (nl := 34) (nx := n63_x5) (hintWords 512 56 [0x1d4e872001c8007300000000039000010e3380804158699c2b0c0a8082a150a80804360100a1602010d804021b0d88b0a150c40000060da150a01428020c,0x72502a48242753848241453051102622c4706031369b8a91d28152391c8e4723c5134992391d3113394492c7288c41303e1ac3d2c0e1a8d44822120904822,0x912c89449c8e49412090488a4502e1e710582c160b0592141184a038a84745224a9174a0323117059c8e40b0582d2e720582ce448070551489238302a0e,0xb2ccfa7d3ec6566542a2cc2c900b1f4fb193e9f636908d24120904824166160b2ccfa7d3ec64a8542a058a8b32a2cd6eb78dae16e7339c696b19248244824,0x8f2cc683459a4120904830d207d8e475207d481f520c2480d068c159b0566c06047180bf5f1242c90481f42c7d3e9f4fb192a150a8162a1f52090482416616,0x33c800435900257c096780a3e028f8257c2a18801c8344824120908f2f178c34831d20341a2423cb31a0d1669048240fa7d482cd8cc6598d1211e482412090,0x67ca06c36369b6446d679b59a6d36c94e635369b6446d2f9b4da6793aecce6d931624a582c49246361b488ce6d3399cdb2136c29e2f10603000390301412cf,0x3e9f4fa7d249c56eb794ae16ec562ad40ec5629cce6365e2ed740e1b00804bc1b2e974b61b0d9f4b95cbe86c6d959b65402010d86c0e369b579295e1b40402,0x2c991b2646d0694a646c991b2660c160b418fa7d3e9f4fa7d3e858fa7d3e9f4fa7d3e9f4a8991b2646c9983150a8162a418a8542a150fa7d]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_x6 := toC16 n63_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len6 : 50 = n63_d6.length := by decide +kernel
def n63_d7_0 := [[CJ,ER,GI,HD,HT,IP,JH],[AC,CJ,ER,GI,HD,IP,JH],[M,CJ,ER,GI,HD,HV,IP,JH],[DR,ER,FX,GI,HD,HT,IP,JH],[AC,DR,ER,FX,GI,HD,IP,JH],[CV,ER,GI,HD,HV,IP,JH],[EA,ER,GI,HD,HV,IP,JH],[BD,DR,ER,GI,HD,HT,IP,JH],[AC,BD,DR,ER,GI,HD,IP,JH],[BD,DR,ER,GI,HD,HV,JH,JQ],[DR,GI,HD,HN,HV,IP,JH],[DR,ER,GI,HD,HV,JB,JH],[BE,DR,ER,GI,HD,HV,JH],[CX,ER,GI,HD,HV,IP,JH],[EE,ER,GI,HD,HV,IP,JH],[DR,ER,GI,GU,HV,JF,JH],[DR,ER,GI,GU,HD,HT,IP,JH],[AC,DR,ER,GI,GU,HD,IP,JH],[J,AI,DR,ER,GI,HV,JH],[AI,DR,ER,GI,GY,HV,IP,JH],[AI,DR,ER,GI,HD,HT,IP,JH],[AC,AI,DR,ER,GI,HD,IP,JH],[AI,DR,ER,GI,HD,HV,JH,JQ],[DR,ER,GI,HD,HV,JD,JH],[AK,DR,ER,GI,HD,HV,JH],[DR,ER,GI,GY,HV,IP,JO],[DR,EY,GI,HD,HV,IP,JH],[DR,ER,GI,HD,HT,IP,JQ],[M,DR,ER,GI,HD,HT,IP],[DR,ER,GI,HB,HV,IP,JH],[AM,DR,ER,GI,HV,IP,JH],[DR,ER,GI,HF,HV,IP,JH],[DR,ER,GI,GV,HV,IP,JH],[CJ,DR,DZ,ER,GI,HT,IP,JH],[AC,CJ,DR,DZ,ER,GI,IP,JH],[BD,CJ,DR,ER,GI,HT,IP,JH],[AC,BD,CJ,DR,ER,GI,IP,JH],[CJ,DR,ER,GI,HT,IP,JQ],[M,CJ,DR,ER,GI,HT,IP],[DR,EF,ER,GI,HV,IP,JH],[CJ,CY,ER,GI,HV,IP,JH],[CP,DR,ER,GI,HV,IP,JH],[BF,DR,ER,FX,GI,HV,JH],[DR,GI,HM,HV,IP,JH],[DR,FZ,GI,HM,HV,IY,JH],[DR,GI,HM,HV,IY,JH],[BF,DR,ER,FZ,GI,HV,JH],[DR,GI,HN,HV,IY,JH],[BG,DR,ER,GI,HV,JH],[DR,ER,GC,GI,GR,HV,IP,JH],[DR,ER,GI,GR,HT,IP,JH],[AC,DR,ER,GI,GR,IP,JH],[DH,DR,ER,GI,HT,IP,JH],[AC,DH,DR,ER,GI,IP,JH],[CT,DR,GI,HN,HV,IP,JH],[CT,DR,ER,GI,HT,JQ],[M,CT,DR,ER,GI,HT],[CT,DR,ER,GH,GI,HV,JH],[BN,CT,DR,ER,GI,HV,JH],[CT,DR,ER,GI,GK,HV,JH],[CT,DR,ER,FY,GI,HV,JH],[DR,FG,GI,GR,HV,JH],[CT,DR,FB,FG,GI,HV,JH],[AT,CT,DR,FG,GI,HV,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l7_0 : LevelN true n63_T 7 n63_d7_0 :=
  levelStep_fast (nl := 50) (nx := n63_x6) (hintZip n63_h 1865 (hintWords 32 102 [0x13fffc84b90842121024002210c411084127fff93e92108a2108424210200462088420884effe3fd7ff1fc7ffb06708ce739fff39ffffffe33fcfff9fe819ce7,0x3e90000000000ba40007fec01c1f0140c02800000bf000000000007fec01c1f07c0c004080181300000000000001f00365fffbfeffa3ffff5f8ff5cfc7f,0x3ffbfd636ffe421080201242020007c80efff5ffc79ffc8407fe40108420204000073908727c842108620884208633908422484240c4110841109ffa40902409,0x901088221082213e4000042100007fe90240902400003e90000000000ba40007ffffb01f07c050300a000002d800000000001f000bffffbff8fffffebf1e7e3,0x2b9cd6bffd58cffe59967ffffffffb3ecffff4db36cfffffffffffffe73fff5fe739fd6bffd7ff1ffff1fe599647f1fc7f39ce338fff2488c224892048c21204,0x9def640118449004e93e4240848084410c6211084100872008927c9d21085810868108220c6401c04000a5003e0e800020080040c00000000000003ff,0xe7fd3fffff6cdb0ff3ffff39fe71ffe719ce3f8fe719ce739cffa9cf9c9cf53fce73e4f23fce73fce73fcff39fe7f9ce7cef6c010040141f074040100081800,0x80118500088039ce7f9ffff9cff19c8418c6739ce539ce5390e5288e7008e2008e2f88e201080808e21084220040fffffffffffb3ecae735afff563332967ff,0x2e10dcc739ae635cc6318e03831707ca008020300c0900e09dc1fb8020080c0300000014b2008007c80003e080080010850108039f7b10840130451005d17c04,0x3f72feffffff72fefffffff07c1fb83e507c1f0141f04c1f07e77983e09cc1f98000003fff8000b83e0f83e0fdc1f07c0528000b82c000000000b73dc2139e41,0xfbbee067fecfb18cfb3ecfb19ffb3fffcd9ffb180f82c0f8180f8260f8180602d39b00c04c1f000000296200800f800007c1f00000008a010005b96fffffff,0xffc8ebffffffafebfad7fffffffd7f5fffffffffffcffff027fb87d6c6316c603e0603e067fec67fec07fe0601806018000000f83e065ff765ff705fe0fdff7,0x3e73ffffa9ce7f9ffff9fffffcff39ce71d4e7c9fff3ffe73fcfaffcfffffec39d9d3ffe3effbfeffbdfffffffffffb3e7fffffffe3d8f7ffffffffffec39d9f,0x2bfad7ffafff51e6bffd739cb3ff67fff67d9f9fe7f0581f05bf3030e76000c0859c9fcc634e60ffc1fff4e73ffe7f9ce738fa73fce739fe7f9d87f9cff3f627,0x3eccb3ecafebfad7f5fd7f9afff5ce735fb3ecaed9b667ecfe58cfb3ec60ffbfffffce7f5ffebfce7f9cd479ffebfcff23fe7f9fd463f8ea318c79fff3ffeebf,0x7f108a2124494892017c5f1744217c5f100420004910c60f881f07c1d0000500060fcc1f0000000000003e000b80f807f016bffd6bfcfff5fe7f9afd9f657ec,0x39cff3ffe739fe7f9fe7f9ffffffe7ffcffffffff7b60180103e0e800007fe00000006c02d837b0177b1004c1745f13042f885ff8840108093a4420244948923,0x3bf4ffff9dffffcff7b8ffffbeffffffffffff4ffffffebfeffffffff79dfffe73ffffdffbf3ffbcfffffffffff9fe7f9fe7fffffffffbdffff3fcff3fcf8fff,0x1ffa7e9ffe69fffff9fffcfffff9ffffffebf]) (hintWords 512 56 [0x188ac543122c3c862b1582c5431190ec562b1c8e21d0d0f87c6f0c870b8562e00c2e1b0c858c854311887c602f170ac5a2c8508e14231188c46231288c4623,0x2991ca65329948a4532b95ca3102b958ad0e29954a8532914ca652158ac962b1582c5431190c88a32881161a2a1b9205f0c880c456471642c642a18c3c5437,0x3091cce473091e14613095e146733950ce4733998cc672a19a226733144ca5732184c637308040201008aca62b1591c56472991c570a2c4288e532994ca654,0x381dcee6d891ccea703b1c0e871381dcec773b1dcee703b9c0e276891b8e2703b9d8dc703b9d4e8743a9c4ed12389c0dc6e369b003112f97cb85c00984ce47,0x3e11c022d2891c5a511691cf80a0511c5a511691cf82e008048e472dc4cda3c369b4da71369c4da6d1e8f07a6d389d8ec743a1c0e0763b9dc7077381dcec38,0x1188c8e231191ca2631188c8e010088c020a050045c01229146037100c04020181fc6e7f1b880601f1b920905118080607e2291c8a7e100c0a22d008b4a201,0x170b91c8f170b91c8e2a0b91c8944a245c2e17239128917144a247289448e5128a2512893a1d1108843a1c72381c0e473131c0e04064240dc6e7f0f88d0223,0x4b9c8e472391c8e49639258e40105a1c028705c5128940082d0e944a00416871f0f87c914891d2290482408e912391d205123944a25128a405c51171505c47,0x4502d120b0582d0e0b0582c160b0582c160b0582c160b05c6d311a4c4663072391c8e4728b9ca2c724c1ca2a724b2592c964b1c8e496391c8e472391c8e472,0x2411f45228160b0582c160b391c8160b0582d140b4482c160b0582c160b05c78160b3902ce51d8e229148a4502c160b])) n63_cfg n63_l6 n63_len6 rfl (by decide +kernel)
def n63_d7_1 := [[CT,DR,FF,FG,GI,HV,JH],[A,CT,DR,FG,GI,HV,JH],[CT,DR,FG,GC,GI,HV,JH],[CT,DR,FG,GI,HV,JH,JN],[B,CT,DR,FG,GI,HV,JH],[BJ,CT,DR,FG,GI,HV,JH],[CT,DR,FG,GI,HT,JH],[AC,CT,DR,FG,GI,JH],[CT,DR,ER,GC,GI,GR,HV,JH],[B,CT,DR,ER,GI,GR,HV,JH],[CT,DR,ER,GI,GR,HT,JH],[AC,CT,DR,ER,GI,GR,JH],[CT,DH,DR,ER,GI,HT,JH],[AC,CT,DH,DR,ER,GI,JH],[CT,DR,ER,GE,GI,HV,JH],[BK,CT,DR,ER,GI,HV,JH],[CT,DR,ER,GI,HT,JK],[CT,DR,ER,GI,HE,HV,JH],[CI,CT,DR,ER,GI,HV,JH],[CT,DR,DW,ER,GI,HT],[DR,ER,GI,GQ,HV,JH],[CT,DR,GI,HN,HV,JH],[CT,DR,ER,GC,GI,HV,JN],[CT,CX,ER,GI,HV,JH],[B,BJ,CT,DR,ER,GI,HV],[DR,GI,HO,HV,IP,JH],[DR,FC,FH,GI,HV,IP,JH],[AV,DR,FH,GI,HV,IP,JH],[DR,FH,FX,GI,HV,IP,JH],[BD,DR,FH,GI,HV,IP,JH],[DR,FH,GI,HT,IP],[CW,DR,ER,FX,GI,HT,IP],[BD,CW,DR,ER,GI,HT,IP],[BD,DR,GI,HQ,HV,IZ,JH],[DR,GI,HQ,HT,IP,JM],[DR,ER,FX,GI,HQ,HT,IP,JH],[AC,DR,ER,FX,GI,HQ,IP,JH],[BD,DR,ER,GI,HQ,HT,IP,JH],[AC,BD,DR,ER,GI,HQ,IP,JH],[BD,BV,DR,ER,GI,HT,IP,JH],[AC,BD,BV,DR,ER,GI,IP,JH],[CC,DR,ER,FX,GI,HT,IP],[BD,CC,DR,ER,GI,HT,IP],[DR,ER,GI,GW,HV,JC,JH],[BJ,DR,ER,GI,GW,HV,IP,JH],[AN,DR,ER,GI,GW,HV,IP,JH],[DR,ER,GI,GW,HT,IP,JH],[AC,DR,ER,GI,GW,IP,JH],[CV,DR,ER,FX,GI,HV,JH],[CL,DR,EA,ER,GI,HV,IP,JH],[DR,EA,ER,GC,GI,HV,IP,JH],[DR,EA,ER,GI,HT,IP,JH],[AC,DR,EA,ER,GI,IP,JH],[DR,EA,ER,GI,HV,JH,JQ],[BD,DR,ER,GI,GZ,HV,IP,JH],[BD,DR,GI,HN,HV,IP,JH],[BD,DR,ER,GI,HT,JQ],[BD,CY,DR,ER,GI,HV,JH],[BD,CE,DR,ER,GI,HV,JH],[DR,ER,GI,GZ,HV,IP,JN],[DR,ER,GI,GZ,HV,JE,JH],[AJ,DR,ER,GI,GZ,HV,IP,JH],[AJ,DR,ER,GI,GZ,HV,JH],[CU,DR,ER,GI,HV,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l7_1 : LevelN true n63_T 7 n63_d7_1 :=
  levelStep_fast (nl := 50) (nx := n63_x6) (hintWords 512 56 [0x50830160b4f038160b4502c480b0582c0c0b080180c0b0581912890582d120b4382c180b0702d120b1202c160b0581912060582c16290582c160605818ec0b,0x60381c0c44a25148a43c85140b082290e0b4501944061f459141445018528a1f0182a15388f912894482c160b05a2416894482c160b058a4160b3b02d0e0b,0x44a2452354481848894f0901c2412284480c44a2448241209112244382c480b910902a061204048060aa24480612018e4724a090ec24452284889448904824,0x388911424060901c241209016244382c0c24518180c241201912894489048891ac5d28943b0d4482450831120e4f039120c4522416874382c0c890a8182806,0x44a95125406294a8a1528314a5452950a88944950a23506145120c0614418a106030a25106464a20c0a8542a9a28945148a4489048241222914a4391c82a24,0x100382a150aa74402028a79149e072781c88072201ca0072781c0e070381c204f229148944a2818a150830a8894495112890628514a144831131f44c714a15,0x2891c185106144a319239445a518b9f14c3e000006a2991890531645225128a44225108944481111d0aa2512a04f2813ca05022110a01a839120e100801d1b,0x70801c201046c902018080a2a6478391e0e1012040a604a512809009f08e01060308e47239f1129444a508e47239f02e01170048e47289148e45289448e47,0x5391c8e094a250120123a9c020c0625112894a0045c1700944a25123944184706144a2632891ca2094a250120e0722128884a060121f049209045229204048,0x3e000004429000f800151f0007c48240252894048381c944422128090f8601220071201c2010190404810145508f0723c1c205411c8e475391c8e47,0x120904424000892822008881c22110881622438880022110000022120882a150025044004a00002000700000004a00000150002c2000438000000000000000,0xa855282e4a05418150aaa82a0c0a8542a154a22512940a9446a0c288308e0c06144a20c2394418154a030a28906054a2150a8552822112504422110884822,0x48884487110881622114504422000882022000906a2411088002411090482212055548f0aa512815062a9540c2a25128544a25018154a2a9120c44a511294,0x61442a0c28a2818150a8d42e51288d46a09000006a351a8006a090008800010003800000002c0087000000000000880035000d46a22000881222070880222,0x60308e1548a28188a0aa282a0c0c024a209060d41235048d4a8092a0d4120c2382522090611c1247048541215048b8120923824120c288308e0c061441851,0x482400450002400ad000f80029000248a45048248a8a04a28524514a288a0022a280009000240009000240008148000e2d000000000001140045000312291,0x440002000438001200048001200048002000438000000000001289448241288440245210438410e10000e64600081242091048241291048248a45048245229,0x1108848154a09244891201c2a22040884822110880124110000000000004400000000000120900024488241209488241289438241288438241200448001200,0x24822000551e944a0551e224a0882a22268891e944a25128894a22528891108928224a0882a220a8891e2211088442244889283512250488f121344824,0x180c06030480c0609010000400248009200048001e00018000600048000400080400010080001200048000600018000000000004824000900022000000000,0x8040120f07ca0740f01c940603048341a09939264cb424ad092490483c1e090180c0725080402009080241202010241e09010087409078241e09048080409,0x483c1e095a2d0924901ca97c490192406495f1257c095e8241e0f948e81e040192406030180e4a100804006090683412495a2d092090783c12030180e4a09,0x64150a87d3e95170b84d26a589a1a2d092b45f3158abe248241a0d049257c090783c12b45a1240603248257cc404a69352b4d0d17cb45a124120d0682492be,0xb3341215668541234484ad2034010083a3448075201696241212b0b0743a163ea40fa903e8742cc83e858fb293eca190c82a32120540b320a8b1589519054,0xb41a00d1d0e81a0167b48021604b342a150ab3412cf0bb3da0d00bb3d9e01678d002d0680d0683a0ab3c1a16678e81acf0b8d068cf00b3802361b0383015,0x902da8d46a02da8d46a1c8e4d439315a8d46a351a8d46a350e4cf0bb402ed067ae974341a33c2e341a1b46c2e1b1b41c181a24258901a0d46acf678059e34,0xb1f4fa7d3e9f40402011f404900124004d501058047d069f4a87d011f4047d2a150a8542a151aa542a058a8d53e9f4fa7d2a1f404542a00804025bae1a8d4,0x72dc1a0e3f8381a7f5c0b818905c0581a0d061f4140d3e8dc1a7f0b0346c02069f5ac7d011f4047d3e858fa164835520906a9f4fa02011f4fa7d3e9f4fa7d,0x700d86c904838014e01a0286c361a240fa0d70028fa903e829c0901a0d1c009608246c36070601a7d480241adf0682404024830804021b80804020b0086c1f,0x3812036480d9c0bc5e0d120e0480d068e11b0b86ce1070606a354831d20e005380680a1b0d8147d3e82812e063024fa09480341a0d6f825c090,0x6138cfa0a3e829cc3128830a23106399c60201008052f0000012ca010a65c02110084800028080a00010a862000139444000000044000000000b5968880000,0x48082a023f8dcfe3710038402a0700804020114454130704c1c5329880545118858132f01034043104830a201170d8620c00b8dc601288c402020a8098431,0x1108812ca031705330010d4301700114000000001d0004b05c00000c0140a00004b40000001240a05728004400000140a0901008120e100243e3715038402a,0x4cc4040d011801202288045c363003002ee77004042e1b004147d3e829e06028830a260063c1dcf085b1de00c06018b829998007a001105c003e7788a6531,0x4808040901080121f1b97c1c020f8dc04373f9fc6e2007080be0e76c31e4ed07038a25f1017c260e09838ce6d9a1b4ce202f944c06028b1cc0513031ddc16,0x68e070001cccc0006038d400050b814013203018b85c369b6686d2f80000732e1726c5c2e02412f47a01c0f352e1b4b85c36c35e6f31a8d4da6d2f880405f,0x36c3804365c2e06c2e288d41851063e0180c1b0d86c36062e0186d2883268510600804743a3158a38000e00049248e49209010081200000241e0f049240603,0x102412ca0c01c0e6d36cd4daca36b28da6d173e5f80201008040c013e405381b0085c021b031f2367cae018021b2e00537170085c0217031f26d7cbe41802,0x440000000001d0000000005bade70e15b8080406010000002013140eb50381d8a7339b140e6d36cdcda180100804020381c0c0200000dac59cb14da02,0x1a0006800188000e150b0d01209188241200048002831000240009000000031000000000000000e490002400ae188000009000000000110884400000004400,0x2480012452282412180c0240029148005207248a492070381c0e0904890000900030000e00000000000000000005a280009000001200000000007000c5fd3a,0xc02412090b82412002280012000c0001207248241207248240007248001200048001200048000000000000e00]) n63_cfg n63_l6 n63_len6 rfl (by decide +kernel)
def n63_d7_2 := [[DR,EB,ER,GI,HV,JH],[BO,DR,ER,GI,HV,IP],[BJ,DR,DS,ER,GI,HV,IP],[CY,DR,ER,GI,HT,IP],[CE,DR,ER,GI,HT,IP],[DR,DX,ER,GI,HT,IP],[DR,ER,EU,GI,HT,IP],[DR,FI,GI,HV,IP,JH],[DR,ER,GI,HC,HV,IP,JH],[DR,GI,HP,HV,IP,JH],[DR,EG,ER,GI,HV,IP,JH],[CK,DR,ER,GI,HV,IP,JH],[DR,ER,GI,HA,HV,IP,JH],[CN,DR,ER,GI,HV,IP,JH],[DR,ER,GI,GX,HV,IP,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l7_2 : LevelN true n63_T 7 n63_d7_2 :=
  levelStep_fast (nl := 50) (nx := n63_x6) (hintZip n63_h 798 (hintWords 32 102 [0x8407d205ac11078002101004809f9d27f9e202101091e00f9c1f6319f6301f0301f033ff633ff603ff032ffbb2ffb82ff07effbb00c0300c0000007c1f03df7,0x243cfe59966591ff39fe7f9fc463f8e3f18c631e7329673fcff39c8ff1f8c6388c6318f3a97f4396739c80000000000040100498ad24010040100984a1284a00,0x3ecce58dce739cff39ce7316b63aceb5ad6b3ad6b5ad6b5fce739cc7ff6fe3fffffad6b5ad6b3ad6b5aceb5ad6b5ad6b5ad675afff3fcc7ffcff3f8fff1ce739,0x35fce739cffff6ffffffff9d6b5ad6b5ad675edb3f966f39db3de66739cb3f9f7d9fcff3fde599fe58cfb3ec66d9b6674cd6d9fde59fcff2c67d9f633ecfb32c,0x3ff2fcbf08421318c6318c6318c6318c631a4844a7f2fcbf084219ce73318c6319b9ce739ce7396b5add675ad6b59d6b5ad6b5ad675ad6b59d6b5ad675ad6b5a,0xc701c18f83e500401018c03181201c13f83e500401018060000000c6401c04000a5003e0e800001004280008180000000000054164108421fc8210842192112,0x800412000000000e73884217c8411c401005711c5f0108011c50210e7008e2008e2f88e2014822005011c42110441108539e4109cf208421098e7318c6318c6,0xffd8020080283e0e8080200103000000000ffffffa4421109010802608a200ba2f8084008c2810831900903ee001000f812000080]) (hintWords 512 56 [0x23ac48e47484e0a8542a150a8542a1520e2e174dc5c2e1741e0f07170b85c2e83c445c2e1741e77242110884341a1b4686d369b4e26d389b46860369c4da6d,0x150c4026d2e17cc114008048601009b8dc6e3700677394ba5d2e974ba5ca8542a150a8542a150a8541711d20904811c5c475891c5c2e])) n63_cfg n63_l6 n63_len6 rfl (by decide +kernel)
def n63_d7 : List (List Nat) := (n63_d7_0 ++ (n63_d7_1 ++ n63_d7_2))
theorem n63_l7 : LevelN true n63_T 7 n63_d7 := (LevelN_append n63_l7_0 (LevelN_append n63_l7_1 n63_l7_2))
def n63_x7 := toC16 n63_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len7 : 143 = n63_d7.length := by decide +kernel
def n63_d8_0 := [[AC,DR,ER,GI,IP,JH],[CJ,ER,GI,HD,HV,IP,JH],[DR,ER,FX,GI,HD,HV,IP,JH],[DR,ER,GI,HD,HV,IP,JC,JH],[I,DR,ER,GI,HD,HV,IP,JH],[BD,DR,ER,GI,HD,HV,IP,JH],[DR,ER,GC,GI,HD,HV,IP,JH],[DR,ER,GI,HD,HV,IP,JH,JN],[B,DR,ER,GI,HD,HV,IP,JH],[BJ,DR,ER,GI,HD,HV,IP,JH],[DR,ER,GI,GU,HD,HV,IP,JH],[DR,ER,GI,HD,HV,IP,JF,JH],[J,DR,ER,GI,HD,HV,IP,JH],[AI,DR,ER,GI,HD,HV,IP,JH],[DR,ER,GI,GY,HD,HV,IP,JH],[DR,ER,GI,HD,HV,IP,JH,JO],[C,DR,ER,GI,HD,HV,IP,JH],[AL,DR,ER,GI,HD,HV,IP,JH],[DR,ER,GI,HD,HT,IP,JH],[AC,DR,ER,GI,HD,IP,JH],[DR,ER,GI,HD,HV,IO,IP,JH],[DR,ER,GI,HD,HV,IP,JH,JQ],[E,DR,ER,GI,HD,HV,IP,JH],[M,DR,ER,GI,HD,HV,IP,JH],[CJ,DR,ER,GI,HV,IP,IT,JH],[CJ,DR,DZ,ER,GI,HV,IP,JH],[CJ,DR,ER,GI,HV,IP,JH,JJ],[CJ,DR,ED,ER,GI,HV,IP,JH],[CJ,DR,ER,GI,HV,IP,JC,JH],[BD,CJ,DR,ER,GI,HV,IP,JH],[CJ,DR,ER,GI,HV,IP,JH,JN],[BJ,CJ,DR,ER,GI,HV,IP,JH],[CJ,DR,ER,GI,HT,IP,JH],[AC,CJ,DR,ER,GI,IP,JH],[CJ,DR,ER,GI,HV,IO,IP,JH],[CJ,DR,ER,GI,HV,IP,JH,JQ],[E,CJ,DR,ER,GI,HV,IP,JH],[M,CJ,DR,ER,GI,HV,IP,JH],[DR,ER,FV,GI,HV,IP,JH],[BB,DR,ER,GI,HV,IP,JH],[CT,ER,GI,HV,IY,JH],[DR,ER,FX,GI,HV,IY,JH],[BD,DR,ER,GI,HV,IY,JH],[DR,ER,FZ,GI,HV,IP,JH],[BF,DR,ER,GI,HV,IP,JH],[DR,ER,FZ,GI,HV,IY,JH],[BF,DR,ER,GI,HV,IY,JH],[DR,ER,GC,GI,HV,IY,JH],[BJ,DR,ER,GI,HV,IY,JH],[DR,ER,GI,HT,IY,JH],[AC,DR,ER,GI,IY,JH],[DR,ER,GI,GR,HV,IP,JH],[DH,DR,ER,GI,HV,IP,JH],[CT,DR,ER,GI,HV,JC,JH],[I,CT,DR,ER,GI,HV,JH],[CT,DR,ER,GC,GI,HV,IP,JH],[BJ,CT,DR,ER,GI,HV,IP,JH],[CT,DR,ER,GI,HT,IP,JH],[AC,CT,DR,ER,GI,IP,JH],[CT,DR,ER,GI,HV,JH,JQ],[M,CT,DR,ER,GI,HV,JH],[CT,DR,FG,GI,HV,JH],[CT,DR,ER,GI,GR,HV,JH],[CT,DH,DR,ER,GI,HV,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l8_0 : LevelN true n63_T 8 n63_d8_0 :=
  levelStep_fast (nl := 143) (nx := n63_x7) (hintZip n63_h 5413 (hintWords 32 102 [0xf04c3f0fc290010800108010040100401004075300c60020081f421ad421bffffe140501405014050342074ffd5f1d0741a02142d5188621886210842188621,0x1207dc80724804812020124003e018084f83e0e0000003e9003e087c1300000000000000007d274fe873ffe9fd124010040100401004010040100401014c13f0,0x9010890241f00000801200000020c9f4fc80fffe427c8b27de4214842908f210854908f4908a27c8421124212042421081090f9044250801088221082ffd20,0x847dc84e92a9210842421021202110442105f20c8027c9f23884790852126421090240940109f1109ffa40903d24015240240902484000004a4000000000009,0x20424204243e411094200421088221082ffd80383e0f8180f808019000213e9003ff003e0f80600000044803003e087c13000000000000000027fff9364f91c9,0x1107c03210000011200000000000108907c1ff8014f801f0000080260000002012422684f909f27c63690882110425084220e4278642248927c912108419084,0x84c0000000000000001ff9167211ac21124493e460c8421090212048084211044210402248927c9f22c84690882126421090240940109f110831fc0706c1f,0x3e9f901ffd09f213e4f9164fbc8421524fa484513ff21084212042421081090f9042110442105ffa40903ee407d2448120f8060213e0f80a00108001004003e9,0x210810901088221082f9064013e4f90a427084fc084fc084f889ffa40907d242a48048120210000252000000000004812021120481e000084040090000001064,0x204243e4108441108417fed6101f193e0f8180f8084fa400ffc00f83e04000420004010001b40084c00000000000000000027fff9364ffd2423ee42749521084,0x1072036058220f80840000890000000000000021120f83ff0029f001a0000840401300000010092113427c84f93e31b484220e4f8c8449124f923f2108481090,0x3e81fc7f1fc63f8c7ff8fff1ffe3ffc7ffffff18fe318c631ffff1908d610892249f2308481090108822108201124493e4f910420c84fc084fc084f88831fc64,0x3f4a7ffffc681fc681fd3f4f8ff418ff41ffe3f8ff4a53fffffff6fd0340dbfffffffffff8ffffffe3ff8c7fffffffffff18c7f18fe31fc7f1ffe3ffc72fa072,0x2a401017ba61384be9fa7e907c09fa6e9bfc63fb7e81a06dffffffffffffc63ffffff8c6318c63f8fe30fd030fd03f8fe318c63a5074f8ff4a7e831d06318c63,0x3ff18fe3ffffff90a7014e4ffc0339c6fdfca52ff7152a240101ff8ff387e122c8a307c03f9ce719c6948d3f4a53ffa7ff4a50965d29bb6e45a40b491b7027a9,0x42021f9c01fe00694a4634fd2748df74a5c94dd3d4d529bde5f4fd2349d374dfe94a7ff4a69f4a7e04a097f912805c04202099c00918129fffe91a69ffffff,0x2000131087cf88020084210842c0b0f108452831f00b02c0842b08a210d3f4ffffffd88433652ed8a5318c91645e7ffffb38c4a7ffffffff8365233e4d940c,0x42120e0c1c02388e2388e2108e2388473ffe007fff11c4007c5f1004200c53108421084200802d8b18f8058b805d154421605f28842108e2f9ce007fff10be2,0x20421ce00000711c4711c401080711c421084210842008183804d3804711c4711c4211c47408421001f10bf417c42f8be738802000131086200802108421084d,0x1c500b1700ba2a8842b0a0427c471001f17c4210c53100420704211c5f39c00fffe217c42103e098843e7c40100422088216058f884229402c2402c0b0210ac2,0x471084711c401080310800f885fa0be217c5f39c42100e098843100401084220882f884241c02c1c0238922388e2108e2810873ffff0081ff884411042d8b02,0x3ff1fffff8c7ff8ce318c6d3a0e83b4ffffcffffcf1ffcfffc4e319d0391e5f41ffff9ce700802388421104410be7009a7008e2488e23884238a042000711c47,0x3e718ce8184e1fa0f4fd3f4a7ffff9ff438ff418ff41c4e1fc6813ffe7f9ff4a53fffffff39ce7f9fe7f9fe7f8cff38fe3f8fff1ffff38fe7f8cff38fff1ffe3,0x7fffc1f026e9bb10865ca5bb6e2c7c0bf89b7057bdadeff94be94fce7f9ce73fcff38ce71fc7f19c7f38ce71d283a7c7418ff419c6318da741d0769ffff9fff,0xff39cffa1fe73fcff39fe7fffe2008073cce71fce301e8700fe719cff388a7014e2c1c0739cefd9ce529cf13a8e7394f23fcff39ffff9cffffffff880204c73,0x21007f9fc1fe0300d944cf8b65030ff39ce7ffce718d374dce739df739dc53dea7e9ef7f9e5f4a4e7f9fff39e9f39c021006799c07183003a057f88e805ce7,0x21030e7607e1ffc21f83e101805f982503007051405281f07c1800280044130501307c0101fe7ffffffff9fe33ec6210cd94bb6294c630b2917ffffce7fffff,0x1ac4110c691e9290a97923f0903f890212160621a0524c5125053230e76299f3ffe1f87e701c0ac0318063e100701034e8020ed03f05017180471f08141c7e20,0xa52d8b62d8b62bdef7b9ee7bdef7bdef796cfb15895254cfb3ff4fc3f27c8c51124524810849f640304c030fc03f8109060982a244a50be2f8a822508280822,0x1e073eea7bc0a7bc05282c5b16e52dec5b1405b0260fbca5fbe7628160581cfba80a0000003c1307c1301416015c57294a52d4e295cb5ad6e295ca529562d8a5,0x1c5bd8b62d8422ac4b139f7509421084228ac25bc621bde273eea7bc4a7bc45288a598a7628a6278be2988b72dd4a5296ab94b758160fdc0e281405016f1806f,0x2202941639cb7296ff2d8a02d80607f052ff06b140b01c1fb81d707c0a06000f801804c0f04c05058055ddc5ba94a52d57296e25896271458b8942558b62fee5,0x885b48efdca4715d77122a0902a890a52160621a0524c4f23c53216e7ba9473aff7296eb380f8062e5015c502be0fe00d3a0083b40ec5ca0715d77023f0803f,0xa07c00f800f04c1f04c05058055ddc5ba94a52d57296eb22c8b590ae4949fba88a2295685a1fbc1c5bda168408482c4b17ee275c4a1285f113e41405613568,0x2c514c4f17c53116e5ba94a52d57296eb5816b07ee5015c55280a5016b1806b581dfba94a0294a014a0b16c5b94b7b16c5016c0983ff297ff9d8a05816077eea,0x55ddc5ba94a52d57296eb12c4b595c528bf75094252ac5b17f72b8b7b16c5b08455896277eea1285f10be21145612d6310d6b13bf75294252942294452cc53,0x19f67d9f60c0358d6b07d60603e05fd9f5fd65038abfac1f6280a67c03181831b3fff8d83fb003f8260ffca3ffe7f281806017f5b00c0000007c1307c1300c03,0x18358c62fb162f896b17c4c60c6cfffe360fecf8843fb04b6097f5b04c1084210c4312fec5aca22fd62fb142533e218c451cc53f945317c5f14c4c1fd8b6318b,0x16a52bff5294a50d4a18d4a1ffe3ffd6a52bebfafeb58c6b5ffebffffff8c6b18d7ff8fff1ffe3f8fe3f8c6b18d7f5ffe3ffc7f1fc6318c6c1fd8b6318b67d9f,0x9f7bc9c87e0f4c39f8721f81a0521885840848705f13d22e7c5c17c4e14c8524c5c113841405c17c7f52c635abff50c631abff1fc7f18c631aa8aa0e8318c63,0x1280212d03df849405c26608a4200a620c600549806494130140e04c1f7a79f4fffffffe9ffd2d223e82379321789291ef7a6240fc248f09f27de4e248f7a49f,0x1ef4ade973d2f4bd38488584bcb64fecfb24a52fd274ffe73ffe9ffd290240fc24184e0090241c39f89ffd3ffffe04a41c01c0f4839f07c1f06000e001c0700d,0x12e03dc01a5c09a5c0981c0e01c07b92e10dce12dca5294b529ce1384a709625b9e21284ab16c5995c270865b16c5b084558962e09c270a62509421084228ac2,0x3e0683effdf9ffb417fa3f26cbe8ffd4a5296a4812048120b16c5b16c502520581605014000000282c07a5e97a5e903d3c481e54bec9294ab4b8034b80a4b80a,0x12fb8aa9ea529fa67fba7f77dd2d493894b6e460c6c5afec5b13bda7e0581297dfee281c55bee0af7b5defe3f8e7cfffff9ffe05fd60fdff761cec0019ffb01f,0x3fb6d463ac6bfafeb1affffaffffafd1f1cabf97fe8affff624695ad2c5a7694a44912523fa7eb48969589893a442627e949089fc1296c930fa7e97dd2e489c9,0x3dfaffb1d7e3feff5fa95faaeabafeabded7faafebffeb5ffebf1ed7b1fea3fafe3ad7e3ffebf1fc7f1ed7b1fc7f5fd7f1d6bf1fff5f8fe318c63f37fb45568,0x3fd1ef63ff47f57c7df8fe31ef63f8feafabe3ed07418c631b768ea36de8c7dffffdffffdfa3e30f7e1ffd1dfffff52bfd5755dff55d5747d5747d5763d0f63d,0x3ee1ffe3fa95f995c571465f97e5f97e5f97e51b9c57166e1ffe3f8c7f18c632ffe573f63dffe3dfdfb53fef7ef8fd8cbf7fca52955b1f47bff57bdaffd57d5f,0x18c6719c615966311b46d8cdbd8fdbf6f2edf6294a57b98a6398a6399fdb99fdb9832b9932b9936399c6398376dc3fd1cafb8ae2fdcaf8fe3fffe357fee715c5,0x1ef4f1effffffffffffffffffe7f9fe7f9fe7f9fff3fcff3fcff3fce739cdef7bdef7bdef7fdeffbdff7bd4c5319f5a98cded8c5298c2ed8c2d9962d8ac6318c,0x3ffff043e0c5fe704ae285fe0be2f8be2fbde2e739ce739c9f0629887ce085ce0b82e0b82e0a6270a62e085c10b82e09ef4f1e97a5e9e3d3c4bc4f7a5ef7a7fc,0x9024090739ce739ce01290701c0701c07000e001c0701f48c034f01f4a80a4f00f78069982691826070380981e97a5e97a5ef4f12f03de97bd3c7bf8f4ffff,0x7ffffffe9]) (hintWords 512 56 [0x158ac7c3d1e45a2a32158a84d1489c4a2234158ac5510150c46631190a8622a150c4550f87434562b1502c4c288642e14231188442230f8803e1f100803e1f,0x908c8562a9047e3d1d8e0ac562a130a2202a18c706232150c45427150c6322a2343e371a8c8ac562a058ac5644158aa3042209006427158a8362a138ac7f17,0x12894622b1289c4a25128944a5028140a05018940a02728428a05085140a02b1592c9e2b1509a4918259386427158a8542715c8c9a4c8b8ac57238e8c49522,0x15164b2592c8aa170b280a8542a150a8542a150a8552618c946227138c44e31158ac56518f0b8622e18946342b1389c4e27158ac5711188c61a2b1389c5625,0x1a0c86432190a86432138c85525150a865281949c65201944c645b190c86432188c4622a0582c62312d0a8622b158823e1f1507c54208d8ac5712150aa1c59,0x2f980be232e1708c5c2d17cbc23964acb4623088cbe5c05980be602f88cb85c190a85526188a8650c2e4306432150c85432954a464321882c1632138ac5434,0x1188c4a251298046252f094462528140a0502818046502f140465085140a32b170b8c05111978bc2312942145021170b45f2f08c372e96970b4623088cbe60,0x2e170b85c30180b4232f88cb4602d180b45a0582cbe609717cb25f2c97e16209607c3e5f1016616502f97cbe5f2f97cbe5f981825e602f178465e3008e5a60,0x80402683400402683400402682e170be5f98180be5c860ca185a2e08cb85f11970b85c99970b4600582cb45e1197c685c2e17cbc239797cbe5c991726232,0x231188d38234e2706a3c4de6c33198cc6734311188c469a08c46231188c461c9a8cc46333111a686a358cc0269008040269008040201008040201348040201,0x12940a034281bca050281e8887a1a1e888713d1e8e2711a130687a1a0d0e234260f4783d1a0f478349d0d07a341a1c47a3d389c4d4349c8d0e2791a1e67062,0x4008cc85b2dcf4602d184f0f85b2d8b4602d9d8c0f82d2d8c05a5b1807c3e1f0f87c3e592c87c3e2e170b85c6f170b85c2e1a1bcde34128b85c34129bc4a25,0x46144a22e170b914342222cf43e0582c983e1f0f9148a1a02e8034058f47a343c8f8783e9d8f87c341f2187c3e1e8f50a809f9927c2311a01008011990c823,0x4988124201007c3e1f288804142175045c5110144a251170b8a28442094a22e17095082512894a02e170b85c5042140a05028944a2849f144a33c289451a51,0xa151a8a9447a111e8f4a252828fa250d289447a3d289444a2512894a2511e8f44a25289447a3d1289100803e1f100803e1f2c9643e1f0f87e7e20104f44020,0x2aea853aa2aca748a46aaa63e29aa87c48a46a752531f28f514f2853d5050d3e9d4da62853c9e50d2e949e50d2690954aa793c954ad1d0695])) n63_cfg n63_l7 n63_len7 rfl (by decide +kernel)
def n63_d8_1 := [[CT,DR,ER,GI,HV,JH,JK],[CT,DR,DW,ER,GI,HV,JH],[CT,DR,ER,GC,GI,HV,JH],[CT,DR,ER,GI,HV,JH,JN],[B,CT,DR,ER,GI,HV,JH],[BJ,CT,DR,ER,GI,HV,JH],[CT,DR,ER,GI,HT,JH],[AC,CT,DR,ER,GI,JH],[BJ,DR,ER,GI,HV,IP,JL],[DR,ER,GF,GI,HV,IP,JH],[BL,DR,ER,GI,HV,IP,JH],[DR,ER,GI,HT,IP,JL],[AD,DR,ER,GI,IP,JH],[DR,FH,GI,HV,IP,JH],[DR,ER,GI,GS,HV,IP,JH],[DG,DR,ER,GI,HV,IP,JH],[CW,DR,ER,FX,GI,HV,IP,JH],[BD,CW,DR,ER,GI,HV,IP,JH],[CW,DR,ER,GI,HV,IP,JN],[CW,DR,ER,GI,HT,IP],[BV,DR,GI,HQ,HV,IP,JH],[DR,GI,HQ,HV,IP,IZ,JH],[DR,GI,HQ,HV,IP,JH,JM],[DR,ER,FX,GI,HQ,HV,IP,JH],[BD,DR,ER,GI,HQ,HV,IP,JH],[DR,ER,GI,HQ,HT,IP,JH],[AC,DR,ER,GI,HQ,IP,JH],[BD,BV,DR,ER,GI,HV,IP,JH],[BV,DR,ER,GI,HT,IP,JH],[AC,BV,DR,ER,GI,IP,JH],[DR,ER,FW,GI,HV,IP,JH],[BC,DR,ER,GI,HV,IP,JH],[BD,DR,ER,GI,HV,IZ,JH],[DR,ER,GA,GI,HV,IP,JH],[BH,DR,ER,GI,HV,IP,JH],[DR,ER,GG,GI,HV,IP,JH],[BM,DR,ER,GI,HV,IP,JH],[DR,ER,GI,HT,IP,JM],[AE,DR,ER,GI,IP,JH],[DR,ER,GI,GP,HV,IP,JH],[DR,EJ,ER,GI,HV,IP,JH],[CC,DR,ER,FX,GI,HV,IP,JH],[BD,CC,DR,ER,GI,HV,IP,JH],[CC,DR,ER,GI,HT,IP],[BZ,DR,ER,GI,HV,IP,JH],[DR,ER,EV,GI,HV,IP,JH],[DR,ER,GI,GW,HV,IP,JH],[DR,ER,FX,GI,HV,JC,JH],[BJ,DR,ER,FX,GI,HV,IP,JH],[DR,ER,FX,GI,HT,IP,JH],[AC,DR,ER,FX,GI,IP,JH],[CV,DR,ER,GI,HV,IP,JH],[CA,DR,ER,GI,HV,IP,JH],[DR,DU,ER,GI,HV,IP,JH],[DR,ER,ET,GI,HV,IP,JH],[DR,EA,ER,GI,HV,IP,JH],[BD,DR,ER,GC,GI,HV,IP,JH],[BD,BJ,DR,ER,GI,HV,IP,JH],[BD,DR,ER,GI,HT,IP,JH],[AC,BD,DR,ER,GI,IP,JH],[BD,DR,ER,GI,HV,JH,JQ],[DR,ER,GI,GZ,HV,IP,JH],[DR,ER,GI,HN,HV,IP,JH],[DR,GI,HN,HV,IP,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l8_1 : LevelN true n63_T 8 n63_d8_1 :=
  levelStep_fast (nl := 143) (nx := n63_x7) (hintZip n63_h 6402 (hintWords 32 102 [0x7f1ffff1ffff18fe3ffc63ffc7fffff3f8ff3f8ffffffffffffffffe31cfeefcc631fc7f1fc63f8c631fffff8dfb1ec7f1bf7f7ef8ffbdfbe3f63ffdfff8de3,0x7f67c7f1bdecfb14c5338cfef8cfef8c1ee6c9ec6ce319c6318c6338ce306c1b1cc9b38c9b06fd8f6f6336f63f6fdbc7b7ff631ed6f78c7fa0d5f1fc7ff8fff,0x636307f6007f04c1ff8c7ffcfe30300c0300c0000007c1307c1300c0303063633ff603ff0700ffbfffff3ef07c7fffc6b5afecfb19fffd8cded8cffd8cded8c,0x3fffffffffc42ffc6314c431507310c621fc5f10c421085f17c5c48c4313d3b4fd3f4fd2910923fa7ff48d63fb18cfb3ec1807f1b01f07fecfb140533e018c0c,0x37ff837f00ffffffe358c63fffe3f8c1450fe307c601fe609fc6098060182607ec60e6c6018ff41abe310c5f1ffe3fffe3f8fe21887f1fc62f8bf3f8c5310fff,0x1291093f1a7ff4ad6bffd9f6284a67c431886398a7f18a62f8be2989e9e0b897887fffc7f1fc63f8c1f07c1fffffffffe0ffc0307c1f00c000001f07c1bfff7f,0x7f1fc63f8c7ff8fff1fc7f18c631ffe3f8fffffffffffffffc7fffc6b5afec633ec1fc6317d82f898c18d8c1fd9f1087f60bec1304c1084210c43131234b13f,0xf1121023c85238a6210a62f8c7f18c63f8fe318c63a0e8318c63f8c7fffffff8ffff8d4a57e94a2a8a1aa831aa83faa9fa529f18ffffffff18fe31ffe3ffc7f,0x16b0300c06000f800d04c1f04c080480c39d8b61ceb62d8b60be7160e2388e2388ec39d924490c44987108ed6b3eb12d6267c5e60842109029097e39c47144e2,0x8c39d8b61ceb62d8b660e80230702f00c600c07c0dc1d005a307681efc60a071718c022c0802c88108030e76491243112601120181fc151fc1a450300707d60,0x12c5a4883a087591245a48721d903c13094190942042418238be912d6260982f889f20a02909a741107691e9290a97922709027891082160621a0524c4d27c53,0x2215214188621886210842188621fad1f42d748fd715ae2b4216b5ad71ffe3f421684491244be8fc9124490bf8feb1ad638fc7ffc7e3f8d12921893a56c39d6c,0x3fef34360b5b2937f6b7da10b4d2348d6358c1304df37c7294fff9fed368433fcff3998d35210a5a10b5294a0a0280a0280a0281a103a286a50e83a0d010a16a,0x10418c642a4a47a62408c2488c64190632248927c8d1b48380e0980e0380e0681486216102120310c434886310c4310c532209310c441905010c56949be0fa41,0x63f8c7f00c60180e018c03183e01806000c0018060a0c67401033cc0f1940518c1e88fe102823fc40d180a3300c32826040060980691a46318c634b7e999103,0x3ecffd9ffb3fffae43fa1bf920e0383ebfb3ec002e52debded409480601b7ec1fc6d033fffdbf6ffce719ce318ce71ffffffc783806718300c03e0f806738c63,0x108ffd6bfafe217d7fffd7ffec5b17d6213eff2b8bfbd7bdae084c7e1fb7edf86f6c4219ffb3ff67fe89490cffd8d67c6320c7f6b08b5fd7ffaffffadacfa068,0x3fff8c6b58c6210c711885e1b62b8ae236884b12c5f1466814c4892248922489084814c429886310c62888621084240a4218c6318c7118e231885818d121c908,0x2101030250040c0fc0100400e31a183000604c00f7dbe5b7eb5fdbef35a368dbe1f9a368da3ffc7f58dbf1ffe3f8fe318c631fdbf1b46a6fc6d1b46df8fe3,0xdf4a7e94a429098a994a52998c631a692fca9084213192999a694ce493a42139e414842921c86224892188620080200802008037c9201c13482730040100884,0x2709cc834cc731cd391e4794e739ce6108426318d331e7339a46318c549526f982108641318c64842949926324c64bcc6319264a7e64a4c93264991926324d8,0x120003e0fa7e981926826df0240917c5fb1a47f98e639a473c8c639cc6084273fe4108421098c639fc6318c631cf2318c6318c1318c631cc739b0739ce7b1ec7,0x2a921084242d087d30240842404211082109a4411246902471086210c421484213f0210d021044113ff49d3fba5374f53522524ffda9424846a4292a52949ce9,0x2524225ffffed6b5a84235a923f2d691afa25a469a89691296a5a423e8436489225fffffffb5bf6b7ff94b52d0e5ffffff46a5a427fff9364f91c9211f7213a4,0x3f087e10c90897ffffffff087e1f8c3ffffff0fc3f0c821084210843f0fc2108421087e1f8421087f2449120842d6fdbf6cb484235294b5f94b5f94b4d94b51,0x108120487ed0dc2d771410c5c10ec2b081082b404d81e0007e01842108420087c05842484483f4043f9043ff843ff864844bffffc280fe410fc3ff843f0843f,0x3e7f9fe7f9f5a3e8e8d2348d3512d23e844b483b64791e5ffffffffdbf6b7e7ffce8d69123a0e83c8ff948ff948f1948ed948e841e52d0e523fe5239cfff9410,0x3f0843f09e473cbfffffff3ffe70ffe191c2741c27f8427f8427404e10fc6109fe109e410842109c21387ff08421084e1084213fe4791e41085adfb7ff39ce7,0x10041da07e0a02db008fc200fe2031806f9fe6f9bfffffe607cc601805f9be503407051405581f0041800280060130501307c06048e791ce73fcff3fce70fc3f,0x20d1485448956153e2504541128414046135a82224d23d252152f247e1207f1218c42c0c4340a498a84a0a64b1ced507e7ffc3f0fce03815805b00f8401081a7,0x21ffffffffddffffffffe10fc3ffffe1f87e0e7fff0fc0a58160f840af87df0fbe164c92a0fc3ffa7e1f92446a8892292408424f9bf0f9a0981a1f87e06810c4,0x3fff9be6f981ffe0c60181f2fdf837ca0680e0ffc0e283e00800000300983e0983e0303ebfbbff57fff5ffffffe1f87e0efc31f87e1ffc3f073fff87e10fc3f0,0xa42fdc48b4240862431885818868149317c9f14c85f9fea09cebffca1fb4e03b418f94057140df802d034e8020ed03b1f281c577dc08fc200862031806f9fff,0x20c001f00300983e098100300bf2fd419056df943f692446b4854949f690246b4d0343f0fc0d0340d02189068a42ffc4e289a20884420a02309ad41112691df,0xed584e75c4310c4e8020e05e016c0220081a728107681efc60a071716c023108021880c6018e741906418260981f460c60181f2a3d8318a0180e0fac0bb0220,0x1043ac8922d24390e681e0981a0681a06810c487c6259c5f489761444117c44f90501184d394883b48f494854bc91384813c486310b0310d029262f93e2992c7,0x31084c60c4310fffafebebfc7eb8aff15eb4b5ffeb8fff15fb5a4691afa3fa46be8fe91ffe97affd7f5fff1fffff8fffffa3fad7d1649d2b09ceb8a62149107,0x2068148621606810c480d02420434887610c4110c48220931088414046159086b5086aad651906419064190640d089d15355a749d2683190b5442a428310c431,0xc6281003806300ec0f802000000400c040260181004250940501421360a4a442104421042a4a47a504084248a10441108224892048d31886441068260681a06,0x3bda81290200835988fa0c061ce0b7c0839d0809ce8407e1fa0e03a0180581f0040639d064190609826020c6020e8020e503d05015080450100428018c02a0c0,0x1f7f95c5fdebded70425b7b15be26210cb7d810b0a5298c567fec332c841108f99845afebffca5b310865bec0858529fe7f991f29ac62fd7fb7d9f67ff7296f5,0xc69c0c6f7ffefb7ffffdbef3748d235e47b48d2348fffffffdbeffbdffffff46b4847f5f4690ad791a4691a5af48febe8d7feb5fd7f2d8bfdc370fffebfda10,0x210c8210843094250fc3f00c02681a0681a060c0c6843f03421294a539ce739cc210843f843f031a12818c8818df818c5818c1818c1818c581a1f81a0634270,0x2d6084213190631a46318a631be63182631826318a631be6348c6318df318c6304c6318c631be6318d294a539ce73984210ce739ccc6318d334cc6318d294a41,0x200fe20f83e07dc1ff83e0f826028280703ffff2fffdfffff0c02f0df2801cf83e0f81ef7dc1fbbc1f07c18c030000300e038094a5208421904210865294ad6,0x16707dd84fc1f014a0b40f081090fc2d001080b0310fe2d602c0707c447101f0280021018003e00401607effbffffffff7ffeedfa008fb40f7dca0717f77823f,0x3fff8cfffffe739c090112921d274908c4fd294a4e9fa60d4ca1f3a5693a45f100174a6e749d294ad29fa4ff024e021c8e528e75fdc427c80201d82100401f00,0x2abad4e739ff5f9febfd4ff3f9bf3a0eb47ced3fff58d7e7fd627ffcff59d675d7ffad7ffffea7ffcf23ffe8ffff2fa0ff59d675febf5feb5fffffa9fff3fce3,0x1a741d0769fffeffe759cebefffd3ffe709fff47fff0fd0759cebff7eaff4fff9fe71ffff19ffffffea577bde9faa3c4e1ec7a13abaaeabaaeff67f9ebf52bf5,0x2c5b16c21156b12d62e38a2715c51294252842e0be2116c2b584d121681356e115c5289eee3a220a8228aa62789e2c08a2358c2294a516ce7e9ce73ffbf3fd5f,0x253294a5284210ce109c0c68160631606316063160630606306063160681606818d02c0c62c0c62adce2b94a5296a714ae12c4b138a2fb84a12ac5b17852b8a5,0x121005310601305018015260192502c0b07125038ae281405030000300282c029405294a108432084210c250940b02c03009a06818b031a0681a102c0d084a52,0x125318c694a529a4a52a421086694cca6324c9298a6318c62a4a95294a5a9252a520483e90392048120b16c5494a9b16c5025206a500425a07bb89280ae4b811,0x3f778be2f885f17c42ff05cf89ef11525484210c829085299265f4a4a94a4290992531925319254992549921319213192549925498a6318c9298c6498c6318c9,0x3e0fbefffdffffffffbfff717c5f17fe27dc5f17fffff1f7ffff7ffffcf885c6fd0247da2c3ee5138bfbbc51f8441fc4581384514c45e1846f945f17c4f7bee2,0x8b390892309f2109024082208852110423884690873ad64dec9f07c0423ef82b8b8bd7bdaef7ffff16fe21fc5a1f5ff1817c4c39d80033ff67febc7d129201f,0x3ffafffffffffff9bfda2ab47f6dafff58d7f5fd635fffe8fcab2fa2a3ffebff8ea93ad7b210892109081202108441608fb908e4909527484240902088223584,0x3e3efd4aff7aaef55d5755d5755d5763d0f63d0f7fbfd7ebfeebf52bf5aaeb55ef6bfafffffeb5ffebf5ed7b5febf5feb5fffffaffffffd7b5ed7fafd7fad7ff,0x36dd9ceddfdfb53fe5294bff97efdfdfbdffaadf57bdafeafffffeaf7b5ffbf57fbffffebded7fefd5feffffffffffb768ea36defffdfffe8f87a1fa3a3fffbf,0x18d07fe0ffc0cf83cc035a0c0000c0060181cf3bbe73bbeafa8e7fad5f3b8e7c1ce739fe751fe53b8e5f9ce5f97e5397e7fb8ee3bbe73ffff57cfff9cbff95cf,0x2739ccc6318d3330636798c6799f67d8d620086340f7ffe5038bffbc11604016441e603e307c1f0301f04c0805018030636346d1b06d61805199a50006d03580,0xc6298c6918c6298c6b18c6098c609a4844ad6b5821084a6318c6c18c6918c6918c6b18c6b18c6098c6098c6318df318d83490894e739ce6108433318c634cd3,0x2d2937c1907cd0d82d348d2358d6304c16ca4dfdad86842df98d86ca53ffe7fb4da10ce6634f13fce48448210864108421]) (hintWords 512 56 [0x4a23d2894422451e8f4a252b4aa47d652894ac251288f54aa51e944a25128944a25128894a22528894a22528944a251288f47a5112894a2511e8f4a2251294,0xb0a511e9444a511e4d4a535129148a46c04a262452291452290691afa4514ae3c8f8943ea92447d5e48a45588aa62292291aea4522ab55a29148a48d72b68a,0x4a22528894a251129447a5112944a23c9c8fa9a51134e44a51288448a3d1e794a251288f422451e8f4a2511e4c4a5809a8f4a25128944a251129444a511294,0x28140a08428140a15d48d68a29142145088428d58a35428894a35012a4523624893d148a261309eafa7a28f29148a4514ae2623d289447d89288f272512894,0x580944ab058940a0b028140a04c2613036230e58cf2790d908984c48a44b25948882ae20aa880b220a8964a02010245229142211222512a444a84128944a50,0xb48d068ca65b2d94ca6532994cc65b2c68ca65329943365329920b1a598680b118d046631188c46231188c462316936d167b3596c8b2592c964b2170b960b0,0x375b0dc6eb59b8dcd3370d2d56928140a05058ac4a050170b8a0b158da04ab1269b4db6a1a32d96ca1a2e974ca369b5a234b38d194ca6533196cb6511994ca,0x3f9fcb2a02ca81267f3f9fcfe7f3fa41209017146de90485b6d874468944a5412a40a8542a0944a54129511ab8b85bc696b0e5bada340582c160b0e1e0f0c9,0x2c9fcfe9011a4047714808c46d912894a825481504654119504a5117096e5716c08cc47f3f9fc3e7f105c1aed7b71fcfe7f3a9fcfe7f49964b2a02cb5d4059,0x39988146905028140a349a4140a05028140a34828140a05028140a05028140a05028140a05028140ab935cfe7f3fb68fe592ca80b2d750280b27f3f8803e7f,0x582cf00b119e016c505b1416b75c2dd740b62b1416b85d31416b75d3158a0b62b15a36b5d2e170733102d8ac505ae96eb739988e6db62b15b6ba5c02d74b7,0x2a094a8dc12894a8252a375baaf57abd5eaf57b4da6ac562b0160b0582c160b05988160b05988c40b0588c160b0588c160b1182c160b0582c160b05b4c16d3,0x70b86e8346f3158a346f385c2626f378c4deb98d1bcde0582dbc346f378f00b05b78f0231188c462e480b920dc6e24120906e3711adc46db04a542a094a890,0x155d863751938c5478188c464323c0a854783c0cc6233710a8d068341a046233408c4668340d12090ba241217312894a82548150a854129504a54170b96225,0x74db51a5128a30a251b49445c2e73b99cee773434a251bc145d2e661398888b1a5d8160b1188dca231188d0b7a11dd46432bc8a8622abc38c6432bb8c466e3,0x1007c3e1f100803e1f0f87dd76e49880409210080401f0fb8a1c20105e440eb713a9c451170b84051288b85c2e11944a25128945ce2e175cc5c2e73ba5cee7,0x1f3bf003e1e0f47a3e1f5f0b97f2e5f8be602fdf5dc5c2e182f8e52e17ddc6230180b8622e188be5f315ecc0467717cc44630119da5f23441d84672b96f50f,0x170b8a2f57add0a22e173d5eef57adc5ef6f7bda8a22e173d5e0f57acb5e111783dde0c778144a25128945ea2e170b8a25128946fa51220f47aba5d3d9a381,0x7e1b626b85c3f1f8b85c1b6fe200f87c3e1f100803e1fb93f6e0fd1007c3f2e76c49dafd76bc9da201007c3e1f100804020bf080a22017147042e101445c2e,0x302d3afd027314698d06388c3e186385c00c494793c9e462797e3f1f9827e3f308e15c2e17183369b5f86d])) n63_cfg n63_l7 n63_len7 rfl (by decide +kernel)
def n63_d8_2 := [[DR,ER,GI,HV,JB,JH],[BE,DR,ER,GI,HV,JH],[DR,ER,GC,GI,HV,IP,JN],[CX,DR,ER,GI,HV,IP,JH],[CD,DR,ER,GI,HV,IP,JH],[AF,DR,ER,GI,IP,JH],[DR,DS,ER,GI,HV,IP,JH],[DR,ER,ES,GI,HV,IP,JH],[DR,ER,GI,HW,IP,JH],[B,BJ,DR,ER,GI,HV,IP],[DR,EE,ER,GI,HV,IP,JH],[DR,ER,FA,GI,HV,IP,JH],[CB,DR,ER,GI,HV,IP,JH],[DR,ER,GB,GI,HV,IP,JH],[BI,DR,ER,GI,HV,IP,JH],[DR,ER,GI,GM,HV,IP,JH],[DR,ER,FU,GI,HV,IP,JH],[DR,ER,GI,HV,IP,JI],[DR,ER,GI,HV,IA,IP],[DR,ER,GI,HT,IP,JQ],[M,DR,ER,GI,HT,IP],[DR,ER,EW,GI,HV,IP,JH],[DR,ER,GI,GN,HV,IP,JH],[DR,ER,FT,GI,HV,IP,JH],[AC,DR,ER,EW,GI,IP,JH],[AC,DR,ER,GI,GN,IP,JH],[AC,DR,ER,FT,GI,IP,JH],[CY,DR,ER,GI,HV,IP,JH],[CE,DR,ER,GI,HV,IP,JH],[DR,ER,GH,GI,HV,IP,JH],[BN,DR,ER,GI,HV,IP,JH],[AG,DR,ER,GI,IP,JH],[DR,DT,ER,GI,HV,IP,JH],[DR,ER,GI,GJ,HV,IP,JH],[DR,ER,GD,GI,HV,IP,JH],[DR,ER,GI,HX,IP,JH],[DR,DX,ER,GI,HV,IP,JH],[DR,ER,EU,GI,HV,IP,JH],[DR,ER,GI,GK,HV,IP,JH],[DR,ER,FY,GI,HV,IP,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l8_2 : LevelN true n63_T 8 n63_d8_2 :=
  levelStep_fast (nl := 143) (nx := n63_x7) (hintZip n63_h 4078 (hintWords 32 102 [0x1ab5b5bff371ffe3ed6fdaf7b5af7b70f7e1ed6bdef7fdef2b8ae535ad5b5c52b9b85b5c52b9b8536c5b14a5296c5b16c5b15ab5b7ee2b8ae6a94dc73f82dac5,0x84010040101f5e0f8483180441f02100810904c25094250010800621890044203e902d60883c001080c001f00200903cd6b7cd6e16d6e3cd6b5ad6b5ad6fdb8,0x24892248922421206812102fac6310c631444310862f884840a4814c484204318c451944f1c441184518cc4d10c58114469184542102490895c4845c5315a5ad,0x110342134210844e739ce61084338427031a05818c8818c8818c5818c1818c1818c581a0881a0634110319103186840c71420715c5711204312c4b17c5142108,0x14b4216a529414050140501405034207450d4a1d0741a02142e21428310c4310c421084310c4284210108428084210c110442d0b40300991031a0681a0681a10,0x3e300d0058160883e04210892248922480224018d004226078ca028c608c42008e2068260a00602a0c0348a01a0084006300c6088060c0000181009010802908,0xc8318c5318c5318c8318c1318c1318c5318c831906318c6418c6318c6318c6320c631908422739ce73084219ce73418c631906418c63186840c71420715c571,0xf83e007fff3a908528280ae218862b4230ac2b1108621405014050108421405034207450d4a1c4218e0741a02142108404210a0210842842116b5ac108426,0x3ff17fe267c5e6085f17c42188626b4498ad24010040100984a1284a002101f4816b0441e00084040120248921c87221048120401044483e0fc41f881bf04008,0x27031cc79c20631a7061cecf30e7f33ecfb04711c4711c4711d873b1a368d836b0e211da740907689e7288a778a270882788b0258902988a7308c7289ac11da2,0xe7904273c821084303c0f03c0f03c0e6396063ca06396063da06386063860682e0681606340f281a068183031a10fc0d0818d09c8f23ca739ce73084213c207,0x2b5ad65294aa52d6a10d4c631aa5318d5a84c6354c631a5294a75294b5a84359ce73318c6298d5298d52d4d52d4d50d4d50d4d5298d5298d5318c531aa531ab2,0x1508021034e8020ed03aa5016ae046a1006b10042009ce5a9435a8435014a1280c0294c12816038295038a0a802007000c030098280980a0080b52d421a8655,0x30ac030814842c16258a89138a2a882217084e0a02089ab4110b691c9290a97123509035890212160621a0524c5425053214e7aa8273aeb5ad6a701c15280a5,0x12408424504240c0304c0300c030340a4310b081090f8be27a44af894208a82993e49884420a02088ab4b8a9506a15d535aa48b22c854948920421254300c130,0xe7fa7e14842108129018054992507c0703d2057c1f004000001804c1404c1f0041f7a55f4a82a0fd49f852d223e8237f12152523d312042124544f93ef2248f,0x3ef884310a0280a028084210a0281a1037bfeaf8e210c683a0d010a3e93a54139fff4fc29481207a409c0121005206a500425a07a4a02a6208a4200a62008401,0x23f1fff1f8fe3cca597bfeafb43fffc2df85a1f35fffbdbef35a10b43f0fc3f0fc210843f0fdeffabef6d28d6842da5294f843ffa10f505015c4310c56842dff,0x3f9fe7edf7fde6fffffe7ffcfff9fff3efe7f9fe73fcff39fff3ffe7ffcfff1fff3fcc7f9cffffcff3f8fff1fe73fce739ce65fcfe5996659fff3fcffffcff3f,0xc1318c6f98c6f98c631a46318c6304c6318c637cc6318c63490894e739ce71084210ce739ccc6318d3318c634cdefe7f9fff39fb7de6e739cffd9f7f3fcff3f,0x300c030340a4310b08109088a22a244a50a3112822a0a2489262110828082292112084210fe41084210c90895ad6b0421098c5318d2318c5318df318ca098c6,0xc1282203828a02940880200000088260a0220f80208a629886218c5310a624445048c6242a4a47a62450621092318c49124624491240a82124621090300c130,0x210842108421f842108431086273c62139e310c43189c0788300c0231080380822740107881f1280b1882318840a0c4310042009cf10fc3f0842107c20300b1,0x2108431506310c9089490892bff507e8087f2087ff087ff087ff087ff087e1fc83f0fc3ff843f0843f92112a2beaffe9fa7fe10fc3ff8421fffe1fc82108421,0x210c4310c6318c6288a2318c63f8c63f8c6318c62a52941084310c43f0fc21444214443f0fe318c68a5294aa46318c471a5294f843f8c6310c4318c63108541,0xa5294b139e3139cf13a8ea3c4e83a0f13fe313fe313842709cf10fc3f3fc2709d110850789cf1a294a528f4a1e271c69189fe10fe318c4310a8218c4278c621,0x3ee2b8ae8a95141505294a591645916451a10840c6e295c5715d118e3f18c63194b2914b31a10840c6e715c5295ee1ba3108c238c463f8c63c0fe5194d2f9872,0xc6318c6318c63190842265294a5084219ce73318c6298c6298c6298c6298c6098c6098c6298c6298c6318c5318c5318ce2a0a370e23423e35454e2b8b11a103,0x839ca5294b22c8a0296450181fc14bfc1a4500c0707dc07141102800180030601307c1301412014a528421087e80842108508423e5294a508421314c6318c5,0x10441da4724a42a5c489c2409e2429485818868149317c9f14c8539dca89ceb8b8a589d0041c18714057141107c0d3a0083b40ec38a0715c5702310803f880a5,0xa10956a8854850621286218842108621884a93a55139d71494a9220e821c854948921c87440f04c0b094250814842c06238be9138a28894210c8418a02909a7,0x772ddc51dc778c43708e37c0c77f8c772a0d7348b71a2e845def1dee3b8ef1b8ee3b8ee8bcae845ca82b96842dc52b82509425094250946840e8e2b8aea0e83,0x21281a05218858408480c4713d225fc5117c5f14c9f24c422105014843fdd03b8e2840e2fbc57fb8d081beff5fef1ffe284211744af244912449031a2e544eed,0xa9324a0180e07a40bf8220f800000300983e098100903e93a57139d714c7e969107291a7690a9291e98902709227220e821de4491e921c874208881e0984a12,0x6840deffabe388431a0e8340428fa4e95c4e75c531fa528021207e120c2700481206a4a0425a07bf09280b84b411484014c408401073a1289264892009480c0,0x1c57322c0b02c8b31be33fbc30a5330db2b1ac631ace6cac715c56314c5319c67185659852b3e843d41405710c4315a10b7ffef884310a0280a028084210a028,0xa6318c631a4844a65294a5084219ce73298c6318a6318c629983db8ac5314c67d6a66d856337b66ca5db14a630bb614a52b0b6658b62b5886218d63ddcd9585,0xa268942f8a64f92621108280ac2294a5084210fe41084210c908914a528421098c5318c5318c5318c5318c1318c1318c5318c5318c6314c6298c631826318c6,0x1307c1301416015697152a6ef6b6a4a54b488da08ddb8854948e4c481504916b49b235a42a4a449144694a4b43704c0b0b42d0340a4310b08109068b62fa44e,0x29cfb534e75ff652fda701da0d9405283e0f81a740107681db280a57023f0803f880a5058e7294a52fcb6280b60180529ac50340707f607141f0280000018]) (hintWords 512 56 [0x3440c6903119a203011a4060434810d06902808d1163430130984c301309918b110884422110b198b2110b184e26d862f8b11d830b007fbfe2d007fe2b1315,0x82c145c2e170bb042e170ba0b05c70ba0b05c68b85c2ea08b85c2e82c160b2f928b85c2e170b85c2e170b8d068341a0d02e171a0d104824120904818d04623,0x50280d07f3f9a0fe7f34370fe68341a0d0dc341a0d068170b85c2e172412090485085c2e1711e60479311d2090170b85c2e170b85c2ec80b85d8f170b85c2e,0x1a51251941188c3993a1e4b1d84c6e0e65280d644401f341a0d0683407c4068341a0d0683435dae7f3f9fc3e7f341fcd07f341fcfe7f3f9fcd07f3fa81aea0,0x46231188c462311d184798a2e5e5390c7ca43e1f0f87c3e3d1e8f479963d1e8f444ca8d196cb65b2d98cc])) n63_cfg n63_l7 n63_len7 rfl (by decide +kernel)
def n63_d8 : List (List Nat) := (n63_d8_0 ++ (n63_d8_1 ++ n63_d8_2))
theorem n63_l8 : LevelN true n63_T 8 n63_d8 := (LevelN_append n63_l8_0 (LevelN_append n63_l8_1 n63_l8_2))
def n63_x8 := toC16 n63_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len8 : 168 = n63_d8.length := by decide +kernel
def n63_d9 := [[DR,ER,GI,HD,HV,IP,JH],[CJ,DR,ER,GI,HV,IP,JH],[DR,ER,GI,HV,II,IP,JH],[DR,ER,GI,HV,IP,IY,JH],[DR,ER,GI,HV,IY,JH],[CT,DR,ER,GI,HV,IP,JH],[CT,DR,ER,GI,HV,JH],[DR,ER,GI,HV,IP,JH,JL],[CW,DR,ER,GI,HV,IP,JH],[DR,ER,GI,HQ,HV,IP,JH],[BV,DR,ER,GI,HV,IP,JH],[DR,ER,GI,HV,IL,IP,JH],[DR,ER,GI,HV,IP,IZ,JH],[DR,ER,GI,HV,IP,JH,JM],[CC,DR,ER,GI,HV,IP,JH],[DR,ER,GI,HV,IN,IP,JH],[U,DR,ER,GI,HV,IP,JH],[DR,ER,FX,GI,HV,IP,JH],[DR,ER,GI,HV,IP,JC,JH],[I,DR,ER,GI,HV,IP,JH],[BD,DR,ER,GI,HV,IP,JH],[DR,ER,GC,GI,HV,IP,JH],[DR,ER,GI,HV,IP,JH,JN],[B,DR,ER,GI,HV,IP,JH],[BJ,DR,ER,GI,HV,IP,JH],[DR,ER,GI,HV,IP,JG,JH],[AA,DR,ER,GI,HV,IP,JH],[DR,ER,GI,HT,IP,JH],[DR,ER,GI,HV,IP,JH,JP],[AC,DR,ER,GI,HV,IP,JH],[AC,DR,ER,GI,IP,JH],[DR,ER,GI,HV,IO,IP,JH],[DR,ER,GI,HV,IP,JH,JQ],[E,DR,ER,GI,HV,IP,JH],[M,DR,ER,GI,HV,IP,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l9 : LevelN true n63_T 9 n63_d9 :=
  levelStep_fast (nl := 168) (nx := n63_x8) (hintZip n63_h 3694 (hintWords 32 102 [0x3ffa7e9ffd3f4fffebfaffefbfeefbbefffbeaa2a9effffffffffffe94fd294fffffffffffd29fffffffffffffffffd3f4ffe9ffd294a53ffffff4a7e94fd3f4,0x3f4ffe9fa7ff8fe3f8fe3f8a63fffffffffff4a7f1ffe3f4fd3ffa7ff4a5294fd29ffd31fa7e9efaf0bfff0ffbb0efbf1efab0aa7b14a63fffe3fffe3fffffff,0x14e0bd4a0a83f5054152941f7ffe5294afa941507eafa82a0a83f0fc3f0ffe150541f87e10a8210fc3fa529fa528a5294a5514a5282aa2a94a53e10ffffffff4,0x1ce2b8aa72d6b5fdce2b8bf77dce2b8bf7294a558b62fcae2b8bf2fcae2b8bf2d8b62d8b62ad6b5b9eefbbee715d47294a57f9fe16d62a94a5282b5283e53c2e,0x1ef7bdce7396e5fd4b57fea7395f5afff73bff52bff5afff73bff52bfffffff5ae9fffe8a553f4fd3f4fd1c55b9c55b9c55b9c55b9ce2a94a52d4a738ae2a9ca,0x3eea39effad7f7bfeefb9effa95ffad7c7bfeefb9effa95cff3fcfad7c77ddf77dcf7d14ae7f9fe739ce79ef7adef7bdeff3def53deffbdeffbdefffdef7bfff,0x1741fd635ac71f8ff48fc7f1a25247e9fa7ffffffffa53fffffffa53fffffffa7e94a529fa7e9fa7e9f7fdff7d1ff7fdfffbfff7fffffb9effb9effa96affdef,0x3e3f8d6b1ad6872de8721eb5a10bfad515a148fafd15c56847d7f8ae2b8fd6b42d1f5fd685a16b5ad71a523f42d0b47d1f4216844912449124491242fe358d68,0x63ffbcdfb56df347f1b7eb5fdb4a37c31fc6368da368da368da35fc6b1fc7ff8feb1b4741fc7f18c631d3e378dcd70dedf0d4d50fedf8fedf8fedfffe3f8fff,0x17259bd2799d6719f6f194151bc16ca4dfdadf6842dfffe6fcbe691bf6f9ac60983ff9be6ffffffb6529fff3fda6d0867f9fcdf3527f9fe7f99be69b4636f9be,0x2d6c342169a4691ac6b18260fffff9bf86ca53ffe7fb4da10cf13fce6634fd259972f19f6719d679bc151941f1bffc7fe6a4fe6fcfe6b4a4df8641fb4360b7c6,0x360b54a0b6526aad657d4a328df5342169bf2f9a46f9beaf19465055f09be6fb6529d15355a749a8ca35274685419d2749ccc69da526fc320fda1b05ad949bf,0x24dfb9c671beefb8ae2b9a10b4c5315cf338ce2bbe5304c137cbf315b294fee719c6a3bee2b8ae68433fcff32fcc6f96d2935465c946f49e6759c67d941907ed,0x2d65c4218afc6599685fd0641906f87e609be8f991f9accb3527f1a1689fd735da710863f9fe68f98df438cb938cb91645739c5506415b541719c6504250b9b2,0x219fe7f9a0c647bc87a1c6721e6f0546507c6fa3c6fa3c65acd447cdf47ccb5a1d6799c67dac8437eb5056651bebf05615a03f5fe218863f5accb37d6d421ab,0x2108421f87f4a52945294a5514a0a8345514150554a529f087f6421be0f901ffbcd0d82d6a10dfdadf6842d5fd0b3790641906098264191e1a3e89fff3fda6d,0x1415a9417a9c1729e15283e563e1507e15068a5068a5054a529415a941f29e1729c17a941507ea0a82a5283efffca5294af294a5055f507e1f87e1ffc2a0a83f,0x1efc7d6bfbdeefb9ff52bf8fff0fc51ff7bf1ffffea5294a0a83f5054157b1fc2b0ac2bea505580fc3f0fc3f084210fc3fa5294a294a529410ab14a63e10ffca,0x3ee715c5a3bee2b8ae5294aff3fc2dac573dcffa96affdee73ff85e1ef739df77f0ac79efc2defc3deff3df853df8739df5afef739ff52bf8fff0fc7dff7fdff,0x1ee77cae2fcae2d1ce2fdce2b8ab738ab7156e715ce7154a5296a539c57154e714ae5ad6b73dce738aefb94a52ac5b17e5715c5f97e52b8a5b16c5b16c55ad6b,0x3ef7bfef7be8f7bfef7bcae2b94a5296a714ae5e17877dce2b9cac2b162d8a5294b62d8b62d8ab5ad7f715c57294a5639fc16d62adce2adce2b9c5539c5539c5,0x3fff51bf6b7ee7bfee7fd4b57fef739ff5afeefb9ce7bfea57feb5fdef77dcffa95fffffffad7f7bddf73fea57fffffffffffcf7bd6f7bdef7f9ef7a9ef7b9ce,0x16df35adf37ed5b7cd5e17f5ff0bc371e6fbcdfbfdf737eef2dedf354d537cd5af0d6b5ad5b7ed6b5adfb71e6ffdf6ffdf6f9ad5adbffafebfb7fe6e3ffc7db4,0x16842feb54568523ebf4571421715c5715f96b5ad0bfad6b5ae3ffc7e85a168fa108422489224892248923e35a168a0fe342d03fac6b58e23fc7e3f8d12921ab,0x10bc2f0bc471f8a10844912449124491240d081fd635ac711fe381fc689490b5a1eb721cb7a3fe5c548fa9715a3cbc7d0b47d0b4506b47c6b42d6872de8721eb,0x17f6fbcd6b5ad6adbf6b5ad6fdbff357f5b7ff5fd7f6ffcdffffffb5bff79affb9ae5bdbe6a9aa6f9ab5afedf37edf369ffb7fea356842d71421715c5715fd6b,0x1c5729cb5ad7f7382e0fdce295ca08541284bf0b82e0fc21284a108421284ab5ad747382e0d1d4715c57282155394e14212b56b6f9ad6f9bf6adabfad6bf37eb,0x3f084210fc3ffad7f7bdca73d410aa94a53e10fffe7bde1fadef785ef7b9c1fbde1fbde1f85e1f85e1a3de1a3de17056e7056e2adce2b9ce2a82a0ad4e785c1,0x3dffafebf796bf7d6bffbfff7fcbfafdf5affeffffff7ffffffcbfaffffafebffbfffffffffffffffee7bd4e7a82a0fd4e539c17bfeb5fdee73d410a83f0fc2e,0x1ad421bf5282a0a90b544310c7cd50541f35a84354a52a210c7c150541f04280a0280a021084280a28350541a0c6840e8a1a94388431a0e8340428fad7f5afff,0x3d150541f44310fc3f0ffc150541f043f0fdb18b68a5294aa454150691a5294f843ff2a2f8b82e8bc2a507f1507f1507e1507e150691506915054b439af0b82f,0x1aa537fffffed6fd4b52fcb5fbea57fcb5fbea57ffffffcb5d3ff57d54fd3f4fd3f4fffca5295f57d5f57d545514d8c5ab54541ff95150551505516c62d5294a,0x23f1fc65948ae73deb739ce73def5b5ad5b5ee735ed5b54d7b5ab5b5ee73ded5bd6f7b5aa535ad6b5ae73ded5b56d7b5ad6b5bf6fdab5b5ef72dcf7b56f5bded,0xae2b90b73bee545c5717ee545515211f5aa2a715c58fdce2b8bf72d085fdc5715d152a3f2b8ae2fca82a0a5294b22c8b22c8bf738ae2d1c34207f715c57446a,0x16e8ad085bdee5b9f152a28421124491244912449034206f7b96e1c46a8fc7f1a252439c87bdfff3e2f47d4f8bd1f7bd1f7bd1f43d1f43d141bd1f1bd0e7a1ce,0x16d714ae6a94db16c5294a5b16c5b16c56ad6dfb8ae2b9aa537fcff0b6b15ee739c5539c5539c5fb9c5fb9c5f95c5f95c5a39c5fb9c55b9ce43deb8a10b8bdf1,0x16e738ae729aa6b7eb535c52b9ab]) (hintWords 512 56 [0x8dc6a33188bc5a2b141389e271288c421f0e86c304e271089842261089842261089842210d09842210e09842261089832190c864321985864330b0c8643219,0x2f17a532893c98bc212e884ba212e884ba212e97442190c86432190c86616190c8664b240dc8e445e0e174422110868330b0cc86411f8f4744f1c1389c4e1b,0x109a8426a109a8426a109a833320c86432190c8666d359a4cc421c109aa64190c864d26934cc6601e341a0d068108704268341a4d06897cba5b2c9597a545e,0xc86432190cd2e9484a4d204283a388433320cd1a8b44a1a110942a0d027e84420850621108844219414c832190ccfa7a1c0e1ec433c9d9be75399c4dcde6f,0xc86432190c86c37590dd60361c0e06c37571086c35560f5556154a9d48421c1086c321934864335142541094fa75369884420850621418850621418850619,0xb3d9acad369b4ebc1c1088442210e070395e108843564b1d8ac21c0e07039600e57ebc1caf070381c0e0704221108843421108843821ae8d2b95bad084361b,0x345d6e9730e0844221108844372b886c421ab807adedcb75b4386934872c021108844221592cad96bb5070395f1088442214aa54d369b41a4d26834070d068,0x93436f97b73deaf2e7b9b25cec964d84381c3d9eeb43399b9c6633865e192333c0ccd2690f1a0d068341a0d06834072ee69349a43c68341a0d1760e1a0d068,0x9c9e4f2798806cf387431e70d85c23d7078272bd5eb7468da9ead1b2b46c4d1ad91a68f52349c8d0f233448c6223070f78172d021c1cc05fef37e0e216fb3f,0x45d4a9f429d13099292644c988b260d039952606f299334d38d3120f6483991c863c3d8c349a71c1cc6d729a6994444698cc162c698a43218381cc4e229941,0xf2343c1eb3236c68daed54a150a1ceca01e280783c50951423850469404a50348d06868341a0d0681a0d0d068ce66f35990e1ef3197cb0706993c1de9168b,0x84cb2111e844261185be249276749d912751a24f2571d499643c1ed268d27a20f1a0d068341a0d068d0e80399f8567b3b0a0f0783c1ec25ec3c1ebadbd188d,0x67a8d2f90ec7601cd7eba5d200f6b759ab0e1ef55a90f67751a7c369839a5a2cb63f09])) n63_cfg n63_l8 n63_len8 rfl (by decide +kernel)
def n63_x9 := toC16 n63_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len9 : 35 = n63_d9.length := by decide +kernel
def n63_d10 := [[DR,ER,GI,HV,IP,JH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l10 : LevelN true n63_T 10 n63_d10 :=
  levelStep_fast (nl := 35) (nx := n63_x9) (hintWords 512 56 [0x9287a481e9187a45219047e3d1d8e46c3d1a8c87a301c8b870f61c8b0703c1c8a872281c89872241988866210f0cc3a1a190f06618198586614190e0644219,0x964ae55299449c3d26]) n63_cfg n63_l9 n63_len9 rfl (by decide +kernel)
def n63_x10 := toC16 n63_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len10 : 1 = n63_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 11 :=
  lowSearch n63_B n63_l10 (by decide +kernel)

def raw : Nat := 1105650602108013644
def wit : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n63_T) (V := 13) (p0 := 2) (p1 := 18) (p2 := 19) (p3 := 23)
    (by decide +kernel) (by decide +kernel) n63_B n63_L h hlt
end PEqualNP.Outside.V_meta_127818__k13
theorem PEqualNP.Outside.V_meta_127818__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1105650602108013644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1105650602108013644 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127818__k13.upper, PEqualNP.Outside.V_meta_127818__k13.lower⟩
